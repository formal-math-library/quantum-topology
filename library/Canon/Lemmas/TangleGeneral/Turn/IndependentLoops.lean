import Canon.Lemmas.Manifold.PositiveFramesOrthonormal
import Canon.Lemmas.TangleGeneral.Turn.FrameLoops
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Loops of injective maps

A loop of injective maps from `ℝᵐ` into `ℝᴺ` is the composite of the loop of their Gram–Schmidt
frames and a loop of triangular maps with positive diagonal, and these form a convex set.  So the
loop is null when `m + 2 ≤ N`.  When `N = m + 1` the normal vector, read from determinants, runs
through a loop on a sphere, and the isometries of its contraction push the loop into the maps
without last coordinate.

## Main results

* `TangleGeneral.InjectiveMaps.homotopic`: paths with the same ends are homotopic in
  codimension at least two.
* `TangleGeneral.InjectiveMaps.exists_horizontal_homotopic`: **loops in codimension one are
  pushed into the maps without last coordinate.**
-/

open Function Module InnerProductSpace unitInterval
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral

variable {m N : ℕ}

/-- The injective linear maps between two coordinate spaces. -/
abbrev InjectiveMaps (m N : ℕ) : Type :=
  {f : (Fin m → ℝ) →L[ℝ] (Fin N → ℝ) // Injective f}

namespace InjectiveMaps

/-- A family of injective maps with fixed ends is a homotopy of paths. -/
theorem homotopic_of_family {x y : InjectiveMaps m N} {γ δ : Path x y}
    (H : I → I → (Fin m → ℝ) →L[ℝ] (Fin N → ℝ)) (hc : Continuous ↿H)
    (hinj : ∀ u s, Injective (H u s)) (h0 : ∀ s, H 0 s = (γ s).1) (h1 : ∀ s, H 1 s = (δ s).1)
    (hend : ∀ u, H u 0 = x.1 ∧ H u 1 = y.1) : γ.Homotopic δ :=
  ⟨{  toFun := fun q ↦ ⟨H q.1 q.2, hinj q.1 q.2⟩
      continuous_toFun := hc.subtype_mk fun q ↦ hinj q.1 q.2
      map_zero_left := fun s ↦ Subtype.ext (h0 s)
      map_one_left := fun s ↦ Subtype.ext (h1 s)
      prop' := fun u s hs ↦ by
        rcases hs with rfl | rfl
        · exact Subtype.ext (((hend u).1).trans (congrArg Subtype.val γ.source).symm)
        · exact Subtype.ext (((hend u).2).trans (congrArg Subtype.val γ.target).symm) }⟩

/-- The images of the coordinate vectors are independent. -/
theorem linearIndependent_columns {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : (Fin m → ℝ) →ₗ[ℝ] E} (hf : Injective f) :
    LinearIndependent ℝ fun i ↦ f (Pi.single i 1) :=
  (Pi.linearIndependent_single_one (Fin m) ℝ).map' f (LinearMap.ker_eq_bot.2 hf)

/-- The diagonal of the Gram–Schmidt process is positive. -/
theorem inner_gramSchmidtNormed_self_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin m → E} (hb : LinearIndependent ℝ b) (i : Fin m) :
    0 < ⟪gramSchmidtNormed ℝ b i, b i⟫ := by
  have hne : gramSchmidt ℝ b i ≠ 0 := gramSchmidt_ne_zero i hb
  have h : ⟪gramSchmidt ℝ b i, b i⟫ = ⟪gramSchmidt ℝ b i, gramSchmidt ℝ b i⟫ := by
    conv_lhs => rw [gramSchmidt_def'' ℝ b i]
    rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero]
    intro a ha
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.1 ha).ne', mul_zero]
  rw [gramSchmidtNormed_eq_inv_norm_smul, real_inner_smul_left, h]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) (real_inner_self_pos.2 hne)

/-- Below the diagonal the Gram–Schmidt process vanishes. -/
theorem inner_gramSchmidtNormed_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin m → E) {i a : Fin m} (h : i < a) :
    ⟪gramSchmidtNormed ℝ b a, b i⟫ = 0 := by
  rw [gramSchmidtNormed_eq_inv_norm_smul, real_inner_smul_left,
    gramSchmidt_inv_triangular ℝ b h, mul_zero]

/-- A triangular map with nonzero diagonal is injective. -/
theorem injective_of_triangular {T : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    (h₀ : ∀ i, T (Pi.single i 1) i ≠ 0) (h : ∀ i a, i < a → T (Pi.single i 1) a = 0) :
    Injective T := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hne ↦ ?_
  obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i ↦ v i ≠ 0).exists_max_image id
    (by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
  have hv' : T v i = v i * T (Pi.single i 1) i := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_single i (fun a _ ha ↦ ?_) (by simp)
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [h a i hlt, mul_zero]
    · rw [show v a = 0 from by_contra fun hva ↦ not_lt.2
        (hmax a (Finset.mem_filter.2 ⟨Finset.mem_univ a, hva⟩)) hgt, zero_mul]
  exact mul_ne_zero (Finset.mem_filter.1 hi).2 (h₀ i) (hv'.symm.trans (congrFun hv i))

/-- **A loop of injective maps is null** in codimension at least two. -/
theorem loop_homotopic_refl (hN : m + 2 ≤ N) {x : InjectiveMaps m N} (γ : Path x x) :
    γ.Homotopic (Path.refl x) := by
  let e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) := EuclideanSpace.equiv (Fin N) ℝ
  let g : I → (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    fun s ↦ (e.symm : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)).comp (γ s).1
  have hgc : Continuous g :=
    continuous_const.clm_comp (continuous_subtype_val.comp γ.continuous)
  let b : I → Fin m → EuclideanSpace ℝ (Fin N) := fun s i ↦ g s (Pi.single i 1)
  have hb : ∀ s, LinearIndependent ℝ (b s) := fun s ↦
    linearIndependent_columns (f := (g s).toLinearMap) (e.symm.injective.comp (γ s).2)
  have hbc : Continuous b := continuous_pi fun i ↦ hgc.clm_apply continuous_const
  let q : I → Fin m → EuclideanSpace ℝ (Fin N) := fun s ↦ gramSchmidtNormed ℝ (b s)
  have hqc : Continuous q := continuous_pi fun i ↦
    (continuousOn_gramSchmidtNormed_linearIndependent i).comp_continuous hbc hb
  have hq : ∀ s, Orthonormal ℝ (q s) := fun s ↦ gramSchmidtNormed_orthonormal (hb s)
  have hl : g 0 = g 1 := by simp [g]
  obtain ⟨R, hRc, hRi, hR0, hRe, hR1⟩ := exists_frame_contraction m
    (V := EuclideanSpace ℝ (Fin N)) (by simpa using hN) q hqc hq
    (by simp only [q, b, hl])
  -- the maps in the frames
  let T : I → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun s ↦
    ContinuousLinearMap.pi fun a ↦ (innerSL ℝ (q s a)).comp (g s)
  have hTc : Continuous T := continuous_clm_apply.2 fun v ↦ continuous_pi fun a ↦
    ((continuous_apply a).comp hqc).inner (hgc.clm_apply continuous_const)
  let Q : I → (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun s ↦
    ∑ a, (ContinuousLinearMap.proj a).smulRight (q s a)
  have hQT : ∀ s v, Q s (T s v) = g s v := by
    intro s v
    have hmem : g s v ∈ Submodule.span ℝ (Set.range (q s)) := by
      rw [show q s = gramSchmidtNormed ℝ (b s) from rfl, span_gramSchmidtNormed_range,
        span_gramSchmidt, pi_eq_sum_univ' v, map_sum]
      exact Submodule.sum_mem _ fun i _ ↦ by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    simp only [Q, T, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ← hc, (hq s).inner_right_fintype]
  have hQinj : Injective (Q 0) := fun v w h ↦ funext fun a ↦ by
    have := congrArg (fun z ↦ ⟪q 0 a, z⟫) h
    simpa [Q, (hq 0).inner_right_fintype] using this
  have hdiag : ∀ s i, 0 < T s (Pi.single i 1) i := fun s i ↦
    inner_gramSchmidtNormed_self_pos (hb s) i
  have hT : ∀ s i a, i < a → T s (Pi.single i 1) a = 0 := fun s i a h ↦
    inner_gramSchmidtNormed_of_lt (b s) h
  have hRQ : ∀ s v, R s 1 (Q s v) = Q 0 v := fun s v ↦ by simp [Q, hR1]
  have hRinj : ∀ s u, Injective (R s u) := fun s u ↦
    LeftInverse.injective (g := fun z ↦ star (R s u) z)
      fun z ↦ DFunLike.congr_fun
        ((ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self _).1 (hRi s u)) z
  let M : I → (Fin m → ℝ) →L[ℝ] (Fin N → ℝ) := fun s ↦
    (e : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)).comp ((Q 0).comp (T s))
  have hMc : Continuous M := continuous_const.clm_comp (continuous_const.clm_comp hTc)
  have hM : ∀ s, T s = T 0 → M s = x.1 := fun s h ↦ by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [M, h, hQT, g]
  have hT1 : T 1 = T 0 := by simp only [T, q, b, hl]
  let P : Path x x :=
    { toFun := fun s ↦ ⟨M s, e.injective.comp (hQinj.comp
        (injective_of_triangular (fun i ↦ (hdiag s i).ne') (hT s)))⟩
      continuous_toFun := hMc.subtype_mk _
      source' := Subtype.ext (hM 0 rfl)
      target' := Subtype.ext (hM 1 hT1) }
  refine Path.Homotopic.trans (p₁ := P) ?_ ?_
  · refine homotopic_of_family (fun u s ↦ (e : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)).comp
      ((R s u).comp (g s))) ?_ (fun u s ↦ e.injective.comp ((hRinj s u).comp
        (e.symm.injective.comp (γ s).2))) (fun s ↦ ?_) (fun s ↦ ?_) fun u ↦ ⟨?_, ?_⟩
    · exact continuous_const.clm_comp
        ((hRc.comp continuous_swap).clm_comp (hgc.comp continuous_snd))
    · ext v; simp [hR0, g]
    · refine ContinuousLinearMap.ext fun v ↦ congrArg e ?_
      show R s 1 (g s v) = Q 0 (T s v)
      rw [← hQT s v, hRQ]
    · ext v; simp [(hRe u).1, g]
    · ext v; simp [(hRe u).2, g]
  · let C : I → I → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun u s ↦
      (1 - (u : ℝ)) • T s + (u : ℝ) • T 0
    refine homotopic_of_family (fun u s ↦ (e : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ)).comp
      ((Q 0).comp (C u s))) ?_ (fun u s ↦ e.injective.comp (hQinj.comp
        (injective_of_triangular (fun i ↦ ne_of_gt ?_) fun i a h ↦ ?_)))
      (fun s ↦ ?_) (fun s ↦ ?_) fun u ↦ ⟨?_, ?_⟩
    · refine continuous_const.clm_comp (continuous_const.clm_comp ?_)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hTc.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    · simp only [C, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le u.2.1 with h | h
      · simpa [← h] using hdiag s i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 u.2.2) (hdiag s i).le)
          (mul_pos h (hdiag 0 i))
    · simp [C, hT s i a h, hT 0 i a h]
    · ext v; simp [C, P, M]
    · ext v; simp [C, hQT, g]
    · ext v; simp [C, ← add_smul, hQT, g]
    · ext v; simp [C, hT1, ← add_smul, hQT, g]

/-- **Paths with the same ends are homotopic** in codimension at least two. -/
theorem homotopic (hN : m + 2 ≤ N) {x y : InjectiveMaps m N} (γ δ : Path x y) :
    γ.Homotopic δ := by
  refine Path.Homotopic.Quotient.exact ?_
  have h := Path.Homotopic.Quotient.eq.2 (loop_homotopic_refl hN (γ.trans δ.symm))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h
  have := congrArg (fun z ↦ Path.Homotopic.Quotient.trans z (Path.Homotopic.Quotient.mk δ)) h
  simpa using this

/-- The pairing with the normal vector of `m` vectors of `ℝᵐ⁺¹`. -/
def normalPairing (f : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating (R := ℝ) (n := Fin (m + 1))).toMultilinearMap.toLinearMap
    (Fin.snoc (fun a ↦ f (Pi.single a 1)) 0) (Fin.last m)

/-- It is the determinant with the vector as last row. -/
theorem normalPairing_apply (f : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) (x : Fin (m + 1) → ℝ) :
    normalPairing f x = (Matrix.of (Fin.snoc (fun a ↦ f (Pi.single a 1)) x)).det := by
  simp [normalPairing, Fin.update_snoc_last, Matrix.det]
  rfl

/-- It vanishes on the vectors. -/
theorem normalPairing_map (f : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) (v : Fin m → ℝ) :
    normalPairing f (f v) = 0 := by
  rw [pi_eq_sum_univ' v, map_sum, map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_smul, map_smul, normalPairing_apply,
    Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last a) (funext fun i ↦ by simp), smul_zero]

/-- It is not zero. -/
theorem normalPairing_ne_zero {f : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)} (hf : Injective f) :
    normalPairing f ≠ 0 := fun h ↦ by
  have hli := linearIndependent_columns (f := f.toLinearMap) hf
  obtain ⟨v, hv⟩ := exists_linearIndependent_snoc_of_lt_finrank hli
    (by rw [Module.finrank_fin_fun]; omega)
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of (Fin.snoc (fun a ↦ f (Pi.single a 1)) v)
  refine ((A.isUnit_iff_isUnit_det).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hv)).ne_zero ?_
  exact (normalPairing_apply f v).symm.trans (LinearMap.congr_fun h v)

/-- On maps without last coordinate it reads only the last coordinate. -/
theorem normalPairing_single {f : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)}
    (hf : ∀ v, f v (Fin.last m) = 0) {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :
    normalPairing f (Pi.single i 1) = 0 := by
  rw [normalPairing_apply]
  refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last m) fun r ↦ ?_
  induction r using Fin.lastCases <;> simp [hf, hi.symm]

/-- It is continuous in the map. -/
theorem continuous_normalPairing (z : Fin (m + 1) → ℝ) :
    Continuous fun f : InjectiveMaps m (m + 1) ↦ normalPairing f.1 z := by
  simp only [normalPairing_apply]
  refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
  induction r using Fin.lastCases with
  | last => simpa using continuous_const
  | cast a =>
    have h : Continuous fun f : InjectiveMaps m (m + 1) ↦ f.1 (Pi.single a 1) :=
      continuous_subtype_val.clm_apply continuous_const
    refine ((continuous_apply c).comp h).congr fun f ↦ ?_
    simp

/-- A loop of injective maps in codimension one has a loop of unit normals, which at a start
without last coordinate is vertical. -/
theorem exists_normal_loop {x : InjectiveMaps m (m + 1)} (hx : ∀ v, x.1 v (Fin.last m) = 0)
    (γ : Path x x) :
    ∃ v : I → EuclideanSpace ℝ (Fin (m + 1)), Continuous v ∧ (∀ s, ‖v s‖ = 1) ∧ v 0 = v 1 ∧
      (∀ s w, ⟪v s, (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm ((γ s).1 w)⟫ = 0) ∧
        ∀ y, ⟪v 0, y⟫ = 0 → y (Fin.last m) = 0 := by
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (m + 1)) ℝ
  let ν : I → EuclideanSpace ℝ (Fin (m + 1)) := fun s ↦
    e.symm fun i ↦ normalPairing (γ s).1 (Pi.single i 1)
  have hinner : ∀ s y, ⟪ν s, y⟫ = normalPairing (γ s).1 (e y) := fun s y ↦ by
    conv_rhs => rw [pi_eq_sum_univ' (e y)]
    simp [ν, e, PiLp.inner_apply]
  have hνc : Continuous ν := e.symm.continuous.comp <| continuous_pi fun i ↦
    (continuous_normalPairing (Pi.single i 1)).comp γ.continuous
  have hν : ∀ s, ν s ≠ 0 := fun s h ↦ normalPairing_ne_zero (γ s).2 <| LinearMap.ext fun y ↦ by
    simpa [h] using (hinner s (e.symm y)).symm
  refine ⟨fun s ↦ ‖ν s‖⁻¹ • ν s,
    ((continuous_norm.comp hνc).inv₀ fun s ↦ norm_ne_zero_iff.2 (hν s)).smul hνc,
    fun s ↦ norm_smul_inv_norm (hν s), by simp [ν], fun s w ↦ ?_, fun y hy ↦ ?_⟩
  · rw [real_inner_smul_left, hinner, show e (e.symm ((γ s).1 w)) = (γ s).1 w from
      e.apply_symm_apply _, normalPairing_map, mul_zero]
  · have hs : ∀ z, normalPairing x.1 z = z (Fin.last m) * normalPairing x.1
        (Pi.single (Fin.last m) 1) := fun z ↦ by
      conv_lhs => rw [pi_eq_sum_univ' z, map_sum]
      rw [Finset.sum_eq_single (Fin.last m) (fun i _ hi ↦ by
        rw [map_smul, normalPairing_single hx hi, smul_zero]) (by simp), map_smul, smul_eq_mul]
    rw [real_inner_smul_left, mul_eq_zero, hinner, γ.source, hs] at hy
    refine (mul_eq_zero.1 (hy.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hν 0))))).resolve_right
      fun h ↦ normalPairing_ne_zero x.2 ?_
    exact LinearMap.ext fun z ↦ by simp [hs z, h]

/-- **A loop at a map without last coordinate is homotopic to a loop of such maps**, in
codimension one. -/
theorem exists_horizontal_homotopic (hm : 2 ≤ m) (hN : N = m + 1) {l : Fin N} (hl : (l : ℕ) = m)
    {x : InjectiveMaps m N} (hx : ∀ v, x.1 v l = 0) (γ : Path x x) :
    ∃ δ : Path x x, (∀ s v, (δ s).1 v l = 0) ∧ γ.Homotopic δ := by
  subst hN
  obtain rfl : l = Fin.last m := Fin.ext hl
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (m + 1)) ℝ
  obtain ⟨v, hvc, hvn, hvl, horth, hlast⟩ := exists_normal_loop hx γ
  obtain ⟨h, hhc, hhn, hh0, hh1, hhe⟩ := exists_unit_contraction
    (V := EuclideanSpace ℝ (Fin (m + 1))) (by simp; omega) (v := v)
    hvc hvn hvl
  obtain ⟨L, hLc, hLi, hL1, hLz, hLe⟩ := exists_isometries_map_eq hhc hhn hh1
  let A : I → I → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    fun s u ↦ L s u * star (L s 0)
  have hAi : ∀ s u y z, ⟪A s u y, A s u z⟫ = ⟪y, z⟫ := fun s u y z ↦
    (hLi s u _ _).trans (inner_star_of_inner (hLi s 0) y z)
  have hAinj : ∀ s u, Injective (A s u) := fun s u ↦ (injective_iff_map_eq_zero _).2 fun y hy ↦
    inner_self_eq_zero.1 ((hAi s u y y).symm.trans (by rw [hy, inner_zero_left]))
  have hAc : Continuous ↿A := hLc.mul (continuous_star.comp
    (hLc.comp (continuous_fst.prodMk continuous_const)))
  let H : I → I → (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) := fun u s ↦
    (e : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] (Fin (m + 1) → ℝ)).comp ((A s u).comp
      ((e.symm : (Fin (m + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))).comp (γ s).1))
  have hHc : Continuous ↿H := continuous_const.clm_comp ((hAc.comp continuous_swap).clm_comp
    (continuous_const.clm_comp ((continuous_subtype_val.comp γ.continuous).comp continuous_snd)))
  have hHinj : ∀ u s, Injective (H u s) := fun u s ↦
    e.injective.comp ((hAinj s u).comp (e.symm.injective.comp (γ s).2))
  have hend : ∀ u, H u 0 = x.1 ∧ H u 1 = x.1 := fun u ↦ by
    constructor <;> ext w <;>
      simp [H, A, hLe 0 fun t ↦ (hhe t).1, hLe 1 fun t ↦ (hhe t).2]
  let δ : Path x x :=
    { toFun := fun s ↦ ⟨H 1 s, hHinj 1 s⟩
      continuous_toFun := (hHc.comp ((continuous_const (y := (1 : I))).prodMk
        continuous_id)).subtype_mk fun s ↦ hHinj 1 s
      source' := Subtype.ext (hend 1).1
      target' := Subtype.ext (hend 1).2 }
  have hδ : ∀ s, (δ s).1 = H 1 s := fun s ↦ rfl
  refine ⟨δ, fun s w ↦ ?_,
    homotopic_of_family H hHc hHinj (fun s ↦ ?_) (fun s ↦ (hδ s).symm) hend⟩
  · rw [hδ]
    show e (A s 1 (e.symm ((γ s).1 w))) (Fin.last m) = 0
    refine hlast _ ?_
    have hz : star (L s 0) (v s) = v 0 := by
      rw [← hh0 s, ← hLz s 0]
      exact DFunLike.congr_fun
        ((ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self _).1 (hLi s 0)) (v 0)
    rw [show A s 1 = star (L s 0) by simp [A, hL1], ← hz, inner_star_of_inner (hLi s 0)]
    exact horth s w
  · ext w
    simp [H, A, mul_star_self_of_inner (hLi s 0)]

end InjectiveMaps

end TangleGeneral

end
