import Canon.Lemmas.FurtherNotions.BVBFV.DarbouxBasis
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Hedgehog
import Canon.Lemmas.Supergeometry.LinearHedgehog

/-!
# Hedgehog fibrations of vector spaces and of manifolds

An odd symplectic space with a Darboux basis is a superdomain with Darboux coordinates. A linear map
of such spaces is a hedgehog fibration if and only if the map of the superdomains is one.

## Main results

* `BVBFV.isHedgehog_iff_isHedgehogFibration`
-/

open BVBFV

universe u

noncomputable section

namespace FurtherNotions.OddSymplectic

variable {V V' : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {d e : ι → ℤ} {d' e' : κ → ℤ}
  {x : ∀ i, V (d i)} {ξ : ∀ i, V (e i)} {x' : ∀ j, V' (d' j)} {ξ' : ∀ j, V' (e' j)}

/-- The form in a Darboux basis whose first vectors have even degrees. -/
theorem IsDarbouxBasis.sum_mul_eq (h : IsDarbouxBasis b x ξ fun _ => 1) (hb : IsOddSymplectic b)
    (hd : ∀ i, Even (d i)) {g k : ℤ} (hg : Even g) (v : V g) (w : V k) :
    ∑ i, b g _ v (ξ i) * b k _ w (x i) = b g k v w := by
  have hv : v ∈ Submodule.span ℝ {v : V g | ∃ i, (⟨g, v⟩ : Σ g, V g) = ⟨d i, x i⟩ ∨
    (⟨g, v⟩ : Σ g, V g) = ⟨e i, ξ i⟩} := h.span g ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, hj | hj⟩ := hv
    · obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 hj
      obtain rfl := eq_of_heq hj
      simp [h.pairing, hb.2.2.2.1 k]
    · obtain ⟨r, hr⟩ := hg
      obtain ⟨s, hs⟩ := hd j
      have := h.degree j
      have := congrArg Sigma.fst hj
      simp only at this
      omega
  | zero => simp
  | add v w _ _ hv hw =>
    simp only [map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib, hv, hw]
  | smul a v _ hv =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hv]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- The pairing of a vector of the product with one of the first factor. -/
theorem prodForm_inl {g : ℤ} (v : V g × V' g) (i : ι) :
    prodForm b b' g _ v (sumFamily x x' (Sum.inl i)) = b g _ v.1 (x i) := by
  show b g _ v.1 (x i) + b' g _ v.2 0 = _
  rw [map_zero, add_zero]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- The pairing of a vector of the product with one of the second factor. -/
theorem prodForm_inr {g : ℤ} (v : V g × V' g) (j : κ) :
    prodForm b b' g _ v (sumFamily x x' (Sum.inr j)) = b' g _ v.2 (x' j) := by
  show b g _ v.1 0 + b' g _ v.2 (x' j) = _
  rw [map_zero, zero_add]

/-- The matrices of an isometry in Darboux bases are inverse to each other. -/
theorem IsDarbouxBasis.sum_pairing_mul (h : IsDarbouxBasis b x ξ fun _ => 1)
    (h' : IsDarbouxBasis b' x' ξ' fun _ => 1) (hb : IsOddSymplectic b) (hd : ∀ i, Even (d i))
    (hd' : ∀ j, Even (d' j)) {φ : ∀ g, V g ≃ₗ[ℝ] V' g}
    (hφ : ∀ g k v w, b' g k (φ g v) (φ k w) = b g k v w) (j k : κ) :
    ∑ i, b' _ _ (φ _ (x i)) (ξ' j) * b' _ _ (φ _ (ξ i)) (x' k) = if j = k then 1 else 0 := by
  have h0 : ∀ g k v w, b' g k (φ g v) w = b g k v ((φ k).symm w) := fun g k v w => by
    rw [← hφ, LinearEquiv.apply_symm_apply]
  simp only [h0, hb.2.2.2.1 (d _), hb.2.2.2.1 (e _)]
  simp only [mul_comm (b _ _ _ (x _)), h.sum_mul_eq hb hd (hd' k)]
  rw [← hφ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h'.pairing]
  simp only [eq_comm]

end FurtherNotions.OddSymplectic

namespace BVBFV

open FurtherNotions.OddSymplectic Supermanifold Supermanifold.OddSymplecticManifold

variable {V V' : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ}
  {π : ∀ g, V g →ₗ[ℝ] V' g}

/-- Vectors that do not pair to zero have conjugate degrees. -/
theorem IsOddSymplectic.add_eq (hb : IsOddSymplectic b) {g h : ℤ} {v : V g} {w : V h}
    (hvw : b g h v w ≠ 0) : g + h = -1 :=
  by_contra fun hgh => hvw (by rw [hb.2.2.1 g h hgh]; rfl)

/-- A linear map to an odd symplectic space has an adjoint. -/
theorem IsOddSymplectic.exists_adjoint (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b')
    (π : ∀ g, V g →ₗ[ℝ] V' g) :
    ∃ Φ : ∀ g, V' g →ₗ[ℝ] V g, ∀ g h x v, b g h (Φ g x) v = b' g h x (π h v) := by
  have h1 : ∀ g (x : V' g), ∃ w : V g, ∀ h v, b g h w v = b' g h x (π h v) := fun g x => by
    obtain ⟨w, hw⟩ := hb.exists_pairing_eq (g := -1 - g) (h := g) (by ring) (b' g _ x ∘ₗ π _)
    refine ⟨w, fun h v => ?_⟩
    by_cases hgh : g + h = -1
    · obtain rfl : h = -1 - g := by omega
      rw [hb.2.2.2.1, hw]
      rfl
    · rw [hb.2.2.1 g h hgh, hb'.2.2.1 g h hgh]
      rfl
  choose Φ hΦ using h1
  refine ⟨fun g => { toFun := Φ g, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ },
    fun g h x v => hΦ g x h v⟩ <;> refine sub_eq_zero.1 (hb.2.2.2.2 g _ fun h w => ?_) <;> simp [hΦ]

variable {m m' : ℕ} {d e : Fin m → ℤ} {d' e' : Fin m' → ℤ} {x : ∀ i, V (d i)} {ξ : ∀ i, V (e i)}
  {x' : ∀ j, V' (d' j)} {ξ' : ∀ j, V' (e' j)}

/-- **A linear map is a hedgehog fibration if and only if it is one as a map of odd symplectic
manifolds.** The manifold of a space has the coordinates that are dual to a Darboux basis. -/
theorem isHedgehog_iff_isHedgehogFibration (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b')
    (h : IsDarbouxBasis b x ξ fun _ => 1) (hd : ∀ i, Even (d i))
    (h' : IsDarbouxBasis b' x' ξ' fun _ => 1) (hd' : ∀ j, Even (d' j)) :
    IsHedgehog b b' π ↔ IsHedgehogFibration (Y := darboux d hd) (Y' := darboux d' hd')
      (linearHom (fun j i => b' _ _ (π _ (x i)) (ξ' j)) fun j i => b' _ _ (π _ (ξ i)) (x' j)) := by
  constructor
  · rintro ⟨F, _, _, b'', φ, hb'', hφ, hbφ⟩
    obtain ⟨n, k, k', y, η, hy, hk⟩ := exists_isDarbouxBasis_even hb''
    have hp : IsDarbouxBasis (V := fun g => V' g × F g) (prodForm b' b'') (sumFamily x' y)
        (sumFamily ξ' η) fun _ => 1 := by
      convert h'.prod hy using 1
      exact funext fun j => by rcases j with j | j <;> rfl
    have hdk : ∀ j, Even (Sum.elim d' k j) := by rintro (j | j); exacts [hd' j, hk j]
    have h1 := h.sum_pairing_mul hp hb hd hdk (φ := φ) fun g l v w => (hbφ g l v w).symm
    have h2 := fun i j => (hp.sum_mul_eq (isOddSymplectic_prodForm hb' hb'') hdk (hd i) (φ _ (x i))
      (φ _ (ξ j))).trans ((hbφ _ _ _ _).symm.trans (h.pairing i j))
    have h3 := fun j k => h1 (Sum.inl j) (Sum.inl k)
    have h4 := fun j k => h1 (Sum.inr j) (Sum.inr k)
    have h5 := fun j k => h1 (Sum.inl j) (Sum.inr k)
    have h6 := fun j k => h1 (Sum.inr k) (Sum.inl j)
    simp only [Fintype.sum_sum_type, prodForm_inl, prodForm_inr, hφ, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, if_false] at h2 h3 h4 h5 h6
    refine isHedgehogFibration_linearHom hk h3 h4 h5 (fun j k => ?_) h2 (fun j i hi => ?_)
      (fun j i hi => ?_) (fun j i hi => ?_) fun j i hi => ?_
    · simpa only [mul_comm] using h6 j k
    · linarith [hb'.add_eq hi, h'.degree j]
    · linarith [hb'.add_eq hi, h.degree i]
    · linarith [hb''.add_eq hi, hy.degree j]
    · linarith [hb''.add_eq hi, h.degree i]
  · intro H
    have h0 := H.sum_mul
    obtain ⟨Φ, hΦ⟩ := hb.exists_adjoint hb' π
    have key : ∀ g k x y, Even g → b g k (Φ g x) (Φ k y) = b' g k x y := fun g k v w hg => by
      have e₁ : ∀ i, b g _ (Φ g v) (ξ i) = ∑ j, b' g _ v (ξ' j) * b' _ _ (π _ (ξ i)) (x' j) :=
        fun i => by rw [hΦ, h'.sum_mul_eq hb' hd' hg]
      have e₂ : ∀ i, b k _ (Φ k w) (x i) = ∑ l, b' _ _ (π _ (x i)) (ξ' l) * b' k _ w (x' l) :=
        fun i => by rw [hΦ, hb'.2.2.2.1, h'.sum_mul_eq hb' hd' (hd i)]
      rw [← h.sum_mul_eq hb hd hg, ← h'.sum_mul_eq hb' hd' hg]
      simp only [e₁, e₂, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      have : ∀ l, ∑ i, b' g _ v (ξ' j) * b' _ _ (π _ (ξ i)) (x' j) *
          (b' _ _ (π _ (x i)) (ξ' l) * b' k _ w (x' l)) =
            b' g _ v (ξ' j) * b' k _ w (x' l) * if l = j then 1 else 0 := fun l => by
        rw [← h0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp [this]
    refine (isHedgehog_iff_exists_adjoint hb hb').2 ⟨Φ, fun g k v w => ?_, hΦ⟩
    rcases Int.even_or_odd g with hg | hg
    · exact key g k v w hg
    · by_cases hgk : g + k = -1
      · rw [hb.2.2.2.1, hb'.2.2.2.1]
        refine key k g w v ?_
        obtain ⟨r, hr⟩ := hg
        exact ⟨-1 - r, by omega⟩
      · rw [hb.2.2.1 g k hgk, hb'.2.2.1 g k hgk]
        rfl

end BVBFV
