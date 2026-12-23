/-
Frames of Lagrangian subspaces with a common complement.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Berezinian
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.AdaptedBasis
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Lagrangian subspaces with a common complement

Let `L` and `K` be Lagrangian subspaces of the orthogonal of the image of `Φ` which meet in zero.
Then every basis of the source of `Φ` is completed to one of the target by a basis `e` of `L` and
the dual basis `f` of `K`.  If `L'` is a second Lagrangian subspace that meets `K` in zero, then the
parts of the `e` in `L'` along `K` are a basis of `L'` dual to the same `f`, and the change between
the two bases of the target has Berezinian one up to sign.

## Main results

* `Supplements.exists_sub_mem_of_disjoint`: the decomposition along two Lagrangian subspaces.
* `Supplements.exists_isAdapted_of_dual`: every dual family completes a frame.
* `Supplements.exists_isAdapted_pair`: the frames of two Lagrangian subspaces.
-/

open Module BVBFV

noncomputable section

namespace Supplements

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L L' K W : ∀ g, Submodule ℝ (V g)}

/-- A Lagrangian subspace is isotropic. -/
theorem apply_eq_zero_of_isLagrangianIn (hL : IsLagrangianIn b L W) {g h : ℤ} {x : V g} {y : V h}
    (hx : x ∈ L g) (hy : y ∈ L h) : b g h x y = 0 :=
  mem_orthogonal_iff.1 ((hL g).2.ge hx).1 h y hy

/-- A vector orthogonal to a Lagrangian subspace lies in it. -/
theorem mem_of_isLagrangianIn (hL : IsLagrangianIn b L W) {g : ℤ} {x : V g} (hx : x ∈ W g)
    (h : ∀ k, ∀ y ∈ L k, b g k x y = 0) : x ∈ L g :=
  (hL g).2.le ⟨mem_orthogonal_iff.2 h, hx⟩

/-- **The decomposition along two Lagrangian subspaces** which meet in zero. -/
theorem exists_sub_mem_of_disjoint (hb : IsOddSymplectic b) (hL : IsLagrangianIn b L W)
    (hK : IsLagrangianIn b K W) (hLK : ∀ g, Disjoint (L g) (K g)) {g : ℤ} {x : V g}
    (hx : x ∈ W g) : ∃ y ∈ L g, x - y ∈ K g := by
  have hfd : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  have hall {g : ℤ} {M : ∀ g, Submodule ℝ (V g)} {z : V g}
      (hz : ∀ y ∈ M (-1 - g), b g (-1 - g) z y = 0) (k : ℤ) (y : V k) (hy : y ∈ M k) :
      b g k z y = 0 := by
    by_cases hk : g + k = -1
    · obtain rfl : k = -1 - g := by omega
      exact hz y hy
    · rw [hb.2.2.1 g k hk]
      rfl
  let p : L g →ₗ[ℝ] K (-1 - g) →ₗ[ℝ] ℝ :=
    (b g (-1 - g)).compl₁₂ (L g).subtype (K (-1 - g)).subtype
  have hp : p.IsPerfPair := by
    refine .of_injective ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
      ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
    · exact Subtype.ext (Submodule.disjoint_def.1 (hLK g) z.1 z.2 (mem_of_isLagrangianIn hK
        ((hL g).1 z.2) (hall fun y hy => LinearMap.congr_fun hz ⟨y, hy⟩)))
    · refine Subtype.ext (Submodule.disjoint_def.1 (hLK _) z.1 (mem_of_isLagrangianIn hL
        ((hK _).1 z.2) fun k y hy => ?_) z.2)
      by_cases hk : -1 - g + k = -1
      · obtain rfl : k = g := by omega
        rw [hb.2.2.2.1]
        exact LinearMap.congr_fun hz ⟨y, hy⟩
      · rw [hb.2.2.1 _ k hk]
        rfl
  let y := p.toPerfPair.symm ((b g (-1 - g) x).comp (K (-1 - g)).subtype)
  refine ⟨y.1, y.2, mem_of_isLagrangianIn hK (sub_mem hx ((hL g).1 y.2)) (hall fun z hz => ?_)⟩
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact (LinearMap.congr_fun (p.apply_symm_toPerfPair_self
    ((b g (-1 - g) x).comp (K (-1 - g)).subtype)) ⟨z, hz⟩).symm

/-- A vector of a Lagrangian subspace, read in another degree. -/
theorem componentMap_mem {p : Σ g, V g} (hp : p.2 ∈ L p.1) (k : ℤ) :
    componentMap k p.1 p.2 ∈ L k := by
  obtain ⟨g, z⟩ := p
  by_cases hg : g = k
  · subst hg
    simpa using hp
  · simp [componentMap, hg]

/-- A vector of one degree, read in the same one. -/
theorem eq_componentMap (p : Σ g, V g) {k : ℤ} (hp : p.1 = k) :
    p = ⟨k, componentMap k p.1 p.2⟩ := by
  obtain ⟨g, z⟩ := p
  subst hp
  simp

variable {m : ℕ} {u : GradedBasis V₀} {e f f' : Fin m → Σ g, V g} {v : GradedBasis V}

/-- **Every dual family of the orthogonal completes a frame.** -/
theorem exists_isAdapted_of_dual (hb : IsOddSymplectic b)
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (had : IsAdapted b Φ L u e f v)
    (horth : ∀ r, (f' r).2 ∈ orthogonal b (fun k => LinearMap.range (Φ k)) (f' r).1)
    (hdual : ∀ r s, b (e r).1 (f' s).1 (e r).2 (f' s).2 = if r = s then 1 else 0) :
    ∃ v', IsAdapted b Φ L u e f' v' := by
  have hdeg (r : Fin m) : (f' r).1 = (f r).1 := by
    have h1 := had.degree_dual hb.2.2.1 r
    by_contra hne
    have := hdual r r
    rw [hb.2.2.1 _ _ (by omega), LinearMap.zero_apply, LinearMap.zero_apply, if_pos rfl] at this
    exact zero_ne_one this
  let d (k : ℤ) (r : Fin m) : V k :=
    componentMap k (f' r).1 (f' r).2 - componentMap k (f r).1 (f r).2
  have hd (k : ℤ) (r s : Fin m) : b (e r).1 k (e r).2 (d k s) = 0 := by
    rw [hb.2.2.2.1, map_sub, LinearMap.sub_apply, sub_eq_zero]
    by_cases hk : (f s).1 = k
    · rw [IsAdapted.pairing_componentMap _ hk,
        IsAdapted.pairing_componentMap _ ((hdeg s).trans hk), hb.2.2.2.1, hdual, hb.2.2.2.1,
        had.dual]
    · rw [componentMap, componentMap, dif_neg hk, dif_neg (hdeg s ▸ hk), LinearMap.zero_apply,
        LinearMap.zero_apply]
  let N (k : ℤ) : V k →ₗ[ℝ] V k := ∑ r, (b (e r).1 k (e r).2).smulRight (d k r)
  have hN (k : ℤ) (x : V k) : N k x = ∑ r, b (e r).1 k (e r).2 x • d k r := by
    simp [N]
  have hNN (k : ℤ) (x : V k) : N k (N k x) = 0 := by
    rw [hN k x, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_smul, hN]
    simp [hd]
  let A (k : ℤ) : V k ≃ₗ[ℝ] V k := .ofLinearMap (LinearMap.id + N k) (LinearMap.id - N k)
    (LinearMap.ext fun x => by simp [hNN]) (LinearMap.ext fun x => by simp [hNN])
  have hA (k : ℤ) (x : V k) : A k x = x + ∑ r, b (e r).1 k (e r).2 x • d k r := by
    rw [← hN]
    rfl
  have hAΦ (k : ℤ) (x : V₀ k) : A k (Φ k x) = Φ k x := by
    rw [hA, Finset.sum_eq_zero, add_zero]
    intro r _
    rw [mem_orthogonal_iff.1 ((hL _).1 (had.mem r)) k _ ⟨x, rfl⟩, zero_smul]
  have hAe (k : ℤ) (x : V k) (r : Fin m) (hr : e r = ⟨k, x⟩) : A k x = x := by
    rw [hA, Finset.sum_eq_zero, add_zero]
    intro s _
    have hx : x ∈ L k := by
      have := had.mem r
      rwa [hr] at this
    rw [apply_eq_zero_of_isLagrangianIn hL (had.mem s) hx, zero_smul]
  have hAf (k : ℤ) (x : V k) (r : Fin m) (hr : f r = ⟨k, x⟩) :
      f' r = ⟨k, A k x⟩ := by
    have hx (s : Fin m) : b (e s).1 k (e s).2 x = if s = r then 1 else 0 := by
      have := had.dual s r
      rwa [hr] at this
    rw [eq_componentMap (f' r) ((hdeg r).trans (congrArg Sigma.fst hr)), hA]
    simp only [hx, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, d]
    rw [hr]
    simp
  refine ⟨fun k => (v k).map (A k), had.mem, had.span_eq, horth, hdual, fun k x => ?_⟩
  rw [show x ∈ Set.range ((v k).map (A k)) ↔ ∃ y ∈ Set.range (v k), A k y = x by simp]
  simp only [had.range_iff]
  constructor
  · rintro ⟨y, ⟨i, rfl⟩ | ⟨r, hr⟩ | ⟨r, hr⟩, rfl⟩
    · exact Or.inl ⟨i, hAΦ k _⟩
    · exact Or.inr (Or.inl ⟨r, by rw [hAe k y r hr, hr]⟩)
    · exact Or.inr (Or.inr ⟨r, hAf k y r hr⟩)
  · rintro (⟨i, rfl⟩ | ⟨r, hr⟩ | ⟨r, hr⟩)
    · exact ⟨_, Or.inl ⟨i, rfl⟩, hAΦ k _⟩
    · exact ⟨x, Or.inr (Or.inl ⟨r, hr⟩), hAe k x r hr⟩
    · have hk : (f r).1 = k := (hdeg r).symm.trans (congrArg Sigma.fst hr)
      refine ⟨componentMap k (f r).1 (f r).2, Or.inr (Or.inr ⟨r, eq_componentMap _ hk⟩), ?_⟩
      exact eq_of_heq (Sigma.mk.inj ((hAf k _ r (eq_componentMap _ hk)).symm.trans hr)).2

/-- **A frame read from the other side**: a dual family in a Lagrangian subspace that meets the
first one in zero is a basis of it. -/
theorem isAdapted_swap (hb : IsOddSymplectic b)
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (hK : IsLagrangianIn b K (orthogonal b fun k => LinearMap.range (Φ k)))
    (hLK : ∀ g, Disjoint (L g) (K g)) (had : IsAdapted b Φ L u e f v)
    (hf : ∀ r, (f r).2 ∈ K (f r).1) : IsAdapted b Φ K u f e v := by
  refine ⟨hf, fun k => le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_,
    fun r => (hL _).1 (had.mem r), fun r s => ?_, fun k x => ?_⟩
  · rintro x ⟨r, hr⟩
    have := hf r
    rwa [hr] at this
  · set y := ∑ r, b (e r).1 k (e r).2 x • componentMap k (f r).1 (f r).2 with hy
    have hyK : y ∈ K k := Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (componentMap_mem (hf r) k)
    have hey (r : Fin m) : b (e r).1 k (e r).2 y = b (e r).1 k (e r).2 x := by
      have hs (s : Fin m) : b (e s).1 k (e s).2 x •
          b (e r).1 k (e r).2 (componentMap k (f s).1 (f s).2) =
            if s = r then b (e s).1 k (e s).2 x else 0 := by
        by_cases hs : (f s).1 = k
        · rw [hb.2.2.2.1 (e r).1, IsAdapted.pairing_componentMap _ hs, hb.2.2.2.1 (f s).1, had.dual,
            smul_ite, smul_zero, smul_eq_mul, mul_one]
          exact if_congr eq_comm rfl rfl
        · have := had.degree_dual hb.2.2.1 s
          rw [hb.2.2.1 (e s).1 k (by omega), LinearMap.zero_apply, LinearMap.zero_apply, zero_smul,
            ite_self]
      rw [hy, map_sum]
      simp only [map_smul, hs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hxy : x - y ∈ L k := mem_of_isLagrangianIn hL ((hK k).1 (sub_mem hx hyK)) fun j z hz => by
      rw [had.linear_expansion (fun j => b k j (x - y)) hz]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hb.2.2.2.1 k, map_sub, hey, sub_self, smul_zero]
    rw [sub_eq_zero.1 (Submodule.disjoint_def.1 (hLK k) _ hxy (sub_mem hx hyK))]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hr : (f r).1 = k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, eq_componentMap _ hr⟩)
    · rw [componentMap, dif_neg hr, LinearMap.zero_apply, smul_zero]
      exact zero_mem _
  · rw [hb.2.2.2.1, had.dual]
    exact if_congr eq_comm rfl rfl
  · rw [had.range_iff]
    exact or_congr_right or_comm

/-- **The frames of two Lagrangian subspaces** with a common complement: they have one dual family,
their bases differ by vectors of the complement, and the Berezinian between them is one up to
sign. -/
theorem exists_isAdapted_pair (hb : IsOddSymplectic b)
    {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ} (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (hL' : IsLagrangianIn b L' (orthogonal b fun k => LinearMap.range (Φ k)))
    (hK : IsLagrangianIn b K (orthogonal b fun k => LinearMap.range (Φ k)))
    (hLK : ∀ g, Disjoint (L g) (K g)) (hLK' : ∀ g, Disjoint (L' g) (K g)) (u : GradedBasis V₀) :
    ∃ (m : ℕ) (deg : Fin m → ℤ) (e e' : ∀ r, V (deg r)) (f : Fin m → Σ g, V g)
      (v v' : GradedBasis V), IsAdapted b Φ L u (fun r => ⟨deg r, e r⟩) f v ∧
        IsAdapted b Φ L' u (fun r => ⟨deg r, e' r⟩) f v' ∧ (∀ r, e r - e' r ∈ K (deg r)) ∧
        |berezinian v v'| ^ (1 / 2 : ℝ) = 1 := by
  obtain ⟨m, e, f₀, v₀, h₀⟩ := hb.exists_adapted_basis hb₀ hΦ hL u
  -- the parts of the dual family in the complement
  choose y hy hyK using fun r => exists_sub_mem_of_disjoint hb hL hK hLK (h₀.orth r)
  obtain ⟨v, h⟩ := exists_isAdapted_of_dual (f' := fun r => ⟨(f₀ r).1, (f₀ r).2 - y r⟩) hb hL h₀
    (fun r => (hK _).1 (hyK r)) fun r s => by
      rw [map_sub, h₀.dual, apply_eq_zero_of_isLagrangianIn hL (h₀.mem r) (hy s), sub_zero]
  have hK₁ := isAdapted_swap hb hL hK hLK h hyK
  -- the parts of the basis in the second subspace
  choose e' he' heK using fun r => exists_sub_mem_of_disjoint hb hL' hK hLK' ((hL _).1 (h.mem r))
  obtain ⟨v', h'⟩ := exists_isAdapted_of_dual (f' := fun r => ⟨(e r).1, e' r⟩) hb hK hK₁
    (fun r => (hL' _).1 (he' r)) fun r s => by
      have := apply_eq_zero_of_isLagrangianIn hK (hyK r) (heK s)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm.trans (hK₁.dual r s)
  refine ⟨m, fun r => (e r).1, fun r => (e r).2, e', _, v, v', h,
    isAdapted_swap hb hK hL' (fun g => (hLK' g).symm) h' he', heK, ?_⟩
  rw [hK₁.abs_berezinian hb.2.2.1 hb.2.2.2.1
    (fun g k x hx y hy => apply_eq_zero_of_isLagrangianIn hK hx hy)
    (fun g x hx k z => mem_orthogonal_iff.1 ((hK g).1 hx) k _ ⟨z, rfl⟩) h' hb.2.1
    (IsOddSymplectic.injective_of_preserves hb₀ hΦ) fun _ => rfl, berezinian_self hb₀.2.1,
    show (Matrix.of fun t r => b (f₀ r).1 (e t).1 ((f₀ r).2 - y r) (e t).2) =
      (1 : Matrix (Fin m) (Fin m) ℝ) from Matrix.ext fun t r => (hK₁.dual r t).trans
        ((if_congr eq_comm rfl rfl).trans Matrix.one_apply.symm)]
  simp [Matrix.submatrix_one _ Subtype.val_injective]

end Supplements
