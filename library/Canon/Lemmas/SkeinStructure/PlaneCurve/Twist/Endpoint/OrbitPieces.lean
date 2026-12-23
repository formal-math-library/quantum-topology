/-
Orbit pieces of nilpotent pairs and families over them.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexFamily
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.DisjointPieces
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Intertwiner
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Weighted
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.PairCoord
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.FinitePairs
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Orbit pieces

The nilpotent pairs split into finitely many conjugation classes, and on pieces of each class a
matrix rational in the pair carries the pair to a fixed one.  A constructible family over such
pieces that is invariant under change of coordinates is therefore a product over each piece.

## Main results

* `SkeinStructure.PlaneCurve.exists_nilpotent_pieces`: the pieces.
* `SkeinStructure.PlaneCurve.chi_eq_sum_mul_fibres`: the Euler characteristic of such a family.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- An intertwiner of a pair to `(a, η)` is invertible and carries the pair to `(a, η)`. -/
theorem isUnit_det_and_pairAct_eq {n : ℕ} {ξ : (Fin n × Fin n) ⊕ Fin n → ℂ}
    {a : End ℂ (Fin n → ℂ)} {η : Dual ℂ (Fin n → ℂ)} {G : Matrix (Fin n) (Fin n) ℂ}
    (h : IsIntertwiner 1 0 (vecMatrix ξ) (ξ ∘ Sum.inr) (LinearMap.toMatrix' a)
      (fun j => η (Pi.single j 1)) G) :
    IsUnit G.det ∧ pairAct G ξ = pairVec a η := by
  obtain ⟨-, -, hS, hv, c, hc⟩ := h
  rw [mul_one] at hS
  rw [vecMul_one] at hv
  have hG : IsUnit G.det := isUnit_iff_ne_zero.2 fun h => hc (by
    rw [show G.submatrix id c = G * (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id c by
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply], det_mul, h, zero_mul])
  refine ⟨hG, funext fun s => ?_⟩
  rcases s with ⟨i, j⟩ | j
  · show (G * vecMatrix ξ * G⁻¹) i j = LinearMap.toMatrix' a i j
    rw [hS, mul_nonsing_inv_cancel_right _ _ hG]
  · show ((ξ ∘ Sum.inr) ᵥ* G⁻¹) j = η (Pi.single j 1)
    rw [← hv, vecMul_vecMul, mul_nonsing_inv G hG, vecMul_one]

/-- Finitely many nilpotent pairs such that every nilpotent pair has an intertwiner to one. -/
theorem exists_finite_nilpotent_intertwiners (n : ℕ) :
    ∃ T : Finset (End ℂ (Fin n → ℂ) × Dual ℂ (Fin n → ℂ)), (∀ t ∈ T, IsNilpotent t.1) ∧
      ∀ ξ : (Fin n × Fin n) ⊕ Fin n → ℂ, IsNilpotent (vecMatrix ξ) →
        ∃ t ∈ T, ∃ G, IsIntertwiner 1 0 (vecMatrix ξ) (ξ ∘ Sum.inr) (LinearMap.toMatrix' t.1)
          (fun j => t.2 (Pi.single j 1)) G := by
  classical
  obtain ⟨T, hT⟩ := exists_finite_pairs_charpoly (ι := Fin n) (Polynomial.X ^ n)
  refine ⟨T.filter fun t => IsNilpotent t.1, fun t ht => (Finset.mem_filter.1 ht).2,
    fun ξ hξ => ?_⟩
  have ha : IsNilpotent (vecMatrix ξ).toLin' := hξ.map Matrix.toLinAlgEquiv'
  obtain ⟨f, t, ht, hta, htη⟩ := hT (vecMatrix ξ).toLin'
    (dotProductEquiv ℂ (Fin n) (ξ ∘ Sum.inr)) (by rw [ha.charpoly_eq_X_pow_finrank]; simp)
  refine ⟨t, Finset.mem_filter.2 ⟨ht, ?_⟩, LinearMap.toMatrix' f.symm.toLinearMap, by rw [mul_one],
    by simp, ?_, ?_, id, ?_⟩
  · obtain ⟨k, hk⟩ := ha
    refine ⟨k, f.conjRingEquiv.injective ?_⟩
    rw [map_pow, map_zero]
    exact (congrArg (· ^ k) hta).symm.trans hk
  · rw [mul_one, ← LinearMap.toMatrix'_toLin' (vecMatrix ξ), hta, ← LinearMap.toMatrix'_comp,
      ← LinearMap.toMatrix'_comp]
    congr 1
    ext v i
    simp
  · rw [vecMul_one]
    funext i
    rw [show (ξ ∘ Sum.inr) i = dotProductEquiv ℂ (Fin n) (ξ ∘ Sum.inr) (Pi.single i 1) by
      simp [dotProduct_single], htη, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← (Pi.basisFun ℂ (Fin n)).sum_repr (f.symm (Pi.single i 1)), map_sum]
    simp [Matrix.vecMul, dotProduct, LinearMap.toMatrix'_apply, mul_comm]
  · rw [submatrix_id_id, LinearMap.det_toMatrix']
    exact f.symm.isUnit_det'.ne_zero

/-- The nilpotent pairs with value one at `ξ₀` in finitely many orbit pieces. -/
theorem exists_nilpotent_pieces {n : ℕ} (ξ₀ : (Fin n × Fin n) ⊕ Fin n → ℂ) :
    ∃ (N : ℕ) (U : Fin N → Set ((Fin n × Fin n) ⊕ Fin n → ℂ))
      (r : Fin N → (Fin n × Fin n) ⊕ Fin n → ℂ)
      (g : Fin N → ((Fin n × Fin n) ⊕ Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ),
      (∀ k, IsConstructible (complexCoord ⁻¹' U k)) ∧
      (Pairwise fun k m => Disjoint (U k) (U m)) ∧
      {ξ | IsNilpotent (vecMatrix ξ) ∧ ξ ⬝ᵥ ξ₀ = 1} = ⋃ k, U k ∧
      (∀ k, r k ∈ U k) ∧
      (∀ k i j, IsRationalOn (fun z => g k (complexCoord z) i j) (complexCoord ⁻¹' U k)) ∧
      ∀ k, ∀ ξ ∈ U k, IsUnit (g k ξ).det ∧ pairAct (g k ξ) ξ = r k := by
  classical
  obtain ⟨T, hTnil, hT⟩ := exists_finite_nilpotent_intertwiners n
  set X : Set (((Fin n × Fin n) ⊕ Fin n) × Bool → ℝ) := {z | complexCoord z ⬝ᵥ ξ₀ = 1} with hXdef
  have hX : IsConstructible X := by
    have hφ : IsRationalOn (fun z => complexCoord z ⬝ᵥ ξ₀ - 1)
        (univ : Set (((Fin n × Fin n) ⊕ Fin n) × Bool → ℝ)) :=
      (IsRationalOn.sum _ fun i _ => (isRationalOn_complexCoord univ i).mul
        (IsRationalOn.const (ξ₀ i) univ)).sub (IsRationalOn.const 1 univ)
    simpa [sub_eq_zero] using hφ.isConstructible_zeros isConstructible_univ
  have hp := fun t : T => exists_intertwiner_pieces hX (fun _ => 1) (fun _ => 0)
    (fun z => vecMatrix (complexCoord z)) (fun z => complexCoord z ∘ Sum.inr)
    (fun i j => IsRationalOn.const _ X) (fun i j => IsRationalOn.const _ X)
    (fun i j => isRationalOn_complexCoord X (Sum.inl (i, j)))
    (fun i => isRationalOn_complexCoord X (Sum.inr i))
    (LinearMap.toMatrix' t.1.1) fun j => t.1.2 (Pi.single j 1)
  choose _hK M W H hW _hWd hKW hH hHi using hp
  obtain ⟨N, D, p, hD, hDd, hDne, hDW, hDcover⟩ :=
    exists_disjoint_nonempty_pieces (W := fun q : (t : T) × Fin (M t) => W q.1 q.2) fun q => hW _ _
  choose x hx using hDne
  have hgood : ∀ k, ∀ z ∈ D k, IsUnit (H (p k).1 (p k).2 z).det ∧
      pairAct (H (p k).1 (p k).2 z) (complexCoord z) = pairVec (p k).1.1.1 (p k).1.1.2 :=
    fun k z hz => isUnit_det_and_pairAct_eq (hHi _ _ z (hDW k hz))
  have hpre : ∀ k, complexCoord ⁻¹' (realCoord ⁻¹' D k) = D k := fun k => by
    ext z
    simp [mem_preimage]
  refine ⟨N, fun k => realCoord ⁻¹' D k, fun k => complexCoord (x k),
    fun k ξ => (H (p k).1 (p k).2 (x k))⁻¹ * H (p k).1 (p k).2 (realCoord ξ),
    fun k => by rw [hpre]; exact hD k, fun k m hkm => (hDd hkm).preimage _,
    Subset.antisymm ?_ ?_, fun k => ?_, fun k i j => ?_, fun k ξ hξ => ?_⟩
  · rintro ξ ⟨hnil, h1⟩
    obtain ⟨t, ht, G, hG⟩ := hT ξ hnil
    obtain ⟨m, hm⟩ := mem_iUnion.1 ((hKW ⟨t, ht⟩).le ⟨show realCoord ξ ∈ X by
      simpa [hXdef] using h1, G, by simpa using hG⟩)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hDcover.le (mem_iUnion_of_mem ⟨⟨t, ht⟩, m⟩ hm))
    exact mem_iUnion_of_mem k hk
  · refine iUnion_subset fun k ξ hξ => ⟨?_, ?_⟩
    · obtain ⟨hu, h⟩ := hgood k _ hξ
      rw [complexCoord_realCoord] at h
      obtain ⟨i, hi⟩ := (hTnil _ (p k).1.2).map LinearMap.toMatrixAlgEquiv'
      refine ⟨i, ?_⟩
      set G := H (p k).1 (p k).2 (realCoord ξ)
      have hconj : ∀ i : ℕ, (G * vecMatrix ξ * G⁻¹) ^ i = G * vecMatrix ξ ^ i * G⁻¹ := by
        intro i
        induction i with
        | zero => simp [mul_nonsing_inv _ hu]
        | succ i ih =>
          rw [pow_succ, ih, pow_succ]
          simp only [← mul_assoc, nonsing_inv_mul_cancel_right _ _ hu]
      have h0 : (G * vecMatrix ξ * G⁻¹) ^ i = 0 := by
        rw [← vecMatrix_pairAct, h, vecMatrix_pairVec]
        exact hi
      rw [hconj] at h0
      simpa [← mul_assoc, nonsing_inv_mul _ hu, nonsing_inv_mul_cancel_right _ _ hu] using
        congrArg (G⁻¹ * · * G) h0
    · simpa [hXdef] using ((hKW _).ge (mem_iUnion_of_mem _ (hDW k hξ))).1
  · show realCoord (complexCoord (x k)) ∈ D k
    rw [realCoord_complexCoord]
    exact hx k
  · rw [hpre]
    simp only [realCoord_complexCoord]
    exact IsRationalOn.matrix_mul (A := fun _ => (H (p k).1 (p k).2 (x k))⁻¹)
      (fun _ _ => IsRationalOn.const _ _) (fun a b => (hH _ _ a b).mono (hDW k)) i j
  · obtain ⟨hu, hξ'⟩ := hgood k _ hξ
    obtain ⟨hu₀, hx'⟩ := hgood k _ (hx k)
    rw [complexCoord_realCoord] at hξ'
    refine ⟨by rw [det_mul]; exact (isUnit_nonsing_inv_det _ hu₀).mul hu, ?_⟩
    rw [pairAct_mul, hξ', ← hx', ← pairAct_mul, nonsing_inv_mul _ hu₀, pairAct_one]

/-- **Families over orbit pieces.**  A constructible family over pieces with a rational frame that
is invariant under the action of the frames has as Euler characteristic the sum of those of the
pieces times those of the fibres over their base points. -/
theorem chi_eq_sum_mul_fibres {κ κ' ι : Type} [Fintype κ] [Fintype κ'] [Fintype ι] [DecidableEq ι]
    {N : ℕ} {U : Fin N → Set (κ → ℂ)} {r : Fin N → κ → ℂ}
    {g : Fin N → (κ → ℂ) → Matrix ι ι ℂ}
    (hU : ∀ k, IsConstructible (complexCoord ⁻¹' U k))
    (hd : Pairwise fun k m => Disjoint (U k) (U m))
    (hg : ∀ k i j, IsRationalOn (fun z => g k (complexCoord z) i j) (complexCoord ⁻¹' U k))
    (hdet : ∀ k, ∀ ξ ∈ U k, IsUnit (g k ξ).det)
    {E : Set (κ' ⊕ κ → ℂ)} (hE : IsConstructible (complexCoord ⁻¹' E))
    (hcover : ∀ z ∈ E, z ∘ Sum.inr ∈ ⋃ k, U k)
    (act : Matrix ι ι ℂ → (κ' → ℂ) → κ' → ℂ) (Valid : Set (κ' → ℂ))
    (hvalid : ∀ z ∈ E, z ∘ Sum.inl ∈ Valid)
    (hrat : ∀ {σ : Type} [Fintype σ] (X : Set (σ → ℝ)) (h : (σ → ℝ) → Matrix ι ι ℂ)
      (u : (σ → ℝ) → κ' → ℂ), (∀ i j, IsRationalOn (fun x => h x i j) X) →
      (∀ x ∈ X, IsUnit (h x).det) → (∀ q, IsRationalOn (fun x => u x q) X) →
      (∀ x ∈ X, u x ∈ Valid) → ∀ q, IsRationalOn (fun x => act (h x) (u x) q) X)
    (hinv : ∀ h u, IsUnit h.det → u ∈ Valid → act h⁻¹ (act h u) = u)
    (hto : ∀ k, ∀ z ∈ E, z ∘ Sum.inr ∈ U k →
      Sum.elim (act (g k (z ∘ Sum.inr)) (z ∘ Sum.inl)) (r k) ∈ E)
    (hfrom : ∀ k u, Sum.elim u (r k) ∈ E → ∀ ξ ∈ U k, Sum.elim (act (g k ξ)⁻¹ u) ξ ∈ E) :
    (∀ k, IsConstructible (complexCoord ⁻¹' {u | Sum.elim u (r k) ∈ E})) ∧
      chi (complexCoord ⁻¹' E) =
        ∑ k, chi (complexCoord ⁻¹' U k) * chi (complexCoord ⁻¹' {u | Sum.elim u (r k) ∈ E}) := by
  classical
  have hF : ∀ k, IsConstructible (complexCoord ⁻¹' {u | Sum.elim u (r k) ∈ E}) := fun k => by
    have h : IsRegularOn (fun w : κ' × Bool → ℝ => realCoord (Sum.elim (complexCoord w) (r k)))
        univ := isRegularOn_realCoord fun
      | .inl i => isRationalOn_complexCoord _ i
      | .inr i => IsRationalOn.const _ _
    simpa [preimage_preimage, Set.preimage] using
      h.isConstructible_preimage isConstructible_univ hE
  refine ⟨hF, ?_⟩
  -- the coordinates of the base and of the fibre
  let s : κ × Bool → (κ' ⊕ κ) × Bool := Prod.map Sum.inr id
  let f : Fin N → ((κ' ⊕ κ) × Bool → ℝ) → (κ × Bool) ⊕ (κ' × Bool) → ℝ := fun k z =>
    Sum.elim (realCoord (complexCoord z ∘ Sum.inr))
      (realCoord (act (g k (complexCoord z ∘ Sum.inr)) (complexCoord z ∘ Sum.inl)))
  let f' : Fin N → ((κ × Bool) ⊕ (κ' × Bool) → ℝ) → (κ' ⊕ κ) × Bool → ℝ := fun k w =>
    realCoord (Sum.elim (act (g k (complexCoord (w ∘ Sum.inl)))⁻¹ (complexCoord (w ∘ Sum.inr)))
      (complexCoord (w ∘ Sum.inl)))
  have hval : ∀ k u, Sum.elim u (r k) ∈ E → u ∈ Valid := fun k u hu => hvalid _ hu
  refine chi_eq_sum_mul_of_trivialisations hE (isRegularOn_coordMap s _) Finset.univ
    (fun k _ => hU k) (fun k _ m _ hkm => (hd hkm).preimage _) (fun z hz => ?_) (fun k _ => hF k)
    f f' (fun k _ => ?_) (fun k _ => ?_) (fun k _ => ⟨fun z hz => ?_, fun w hw => ?_⟩)
    (fun k _ z hz => ?_) (fun k _ w hw => ?_)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover _ hz)
    exact mem_iUnion₂.2 ⟨k, Finset.mem_univ k, hk⟩
  · set Y := complexCoord ⁻¹' E ∩ (fun z => z ∘ s) ⁻¹' (complexCoord ⁻¹' U k)
    have hgY : ∀ i j, IsRationalOn (fun z => g k (complexCoord z ∘ Sum.inr) i j) Y := fun i j =>
      (hg k i j).comp_coordMap s fun z hz => hz.2
    obtain ⟨P, Q, hQ, hP⟩ := exists_denominator (X := Y) (f := fun z => complexCoord z ∘ Sum.inr)
      fun i => isRationalOn_complexCoord Y (Sum.inr i)
    obtain ⟨P', Q', hQ', hP'⟩ := exists_denominator (hrat Y _ (fun z => complexCoord z ∘ Sum.inl)
      hgY (fun z hz => hdet k _ hz.2) (fun q => isRationalOn_complexCoord Y (Sum.inl q))
      fun z hz => hvalid _ hz.1)
    exact isRegularOn_sumElim_of_rational P Q hQ hP P' Q' hQ' hP'
  · set Y := coordProd (complexCoord ⁻¹' U k) (complexCoord ⁻¹' {u | Sum.elim u (r k) ∈ E})
    have hgY : ∀ i j, IsRationalOn (fun w => g k (complexCoord (w ∘ Sum.inl)) i j) Y := fun i j =>
      (hg k i j).comp_coordMap Sum.inl fun w hw => hw.1
    refine isRegularOn_realCoord fun q => ?_
    rcases q with q | q
    · exact hrat Y _ (fun w => complexCoord (w ∘ Sum.inr))
        (fun i j => IsRationalOn.nonsingInv hgY (fun w hw => (hdet k _ hw.1).ne_zero) i j)
        (fun w hw => isUnit_nonsing_inv_det _ (hdet k _ hw.1))
        (fun i => IsRationalOn.coord Y (Sum.inr (i, false)) (Sum.inr (i, true)))
        (fun w hw => hval k _ hw.2) q
    · exact IsRationalOn.coord Y (Sum.inl (q, false)) (Sum.inl (q, true))
  · simp only [f, f', Sum.elim_comp_inl, Sum.elim_comp_inr, complexCoord_realCoord]
    have hu : IsUnit (g k (complexCoord z ∘ Sum.inr)).det := hdet k _ hz.2
    rw [hinv _ _ hu (hvalid _ hz.1)]
    simp [Sum.elim_comp_inl_inr]
  · simp only [f, f', complexCoord_realCoord, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hu := hdet k _ hw.1
    have h := hinv (g k (complexCoord (w ∘ Sum.inl)))⁻¹ (complexCoord (w ∘ Sum.inr))
      (isUnit_nonsing_inv_det _ hu) (hval k _ hw.2)
    rw [nonsing_inv_nonsing_inv _ hu] at h
    rw [h, realCoord_complexCoord, realCoord_complexCoord, Sum.elim_comp_inl_inr]
  · refine ⟨?_, ?_⟩ <;>
      simp only [f, Sum.elim_comp_inl, Sum.elim_comp_inr, mem_preimage, complexCoord_realCoord]
    · exact hz.2
    · exact hto k _ hz.1 hz.2
  · refine ⟨?_, ?_⟩
    · show complexCoord (f' k w) ∈ E
      simp only [f', complexCoord_realCoord]
      exact hfrom k _ hw.2 _ hw.1
    · show complexCoord (f' k w) ∘ Sum.inr ∈ U k
      simp only [f', complexCoord_realCoord, Sum.elim_comp_inr]
      exact hw.1

end SkeinStructure.PlaneCurve

end
