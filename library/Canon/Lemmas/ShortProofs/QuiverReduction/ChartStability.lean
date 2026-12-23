/-
Stability under the charts of the open locus of a quiver.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.LocusTwist
import Canon.QuantumGroup.QuantumQuiver.Stability

/-!
# The charts respect stability

A representation given by the matrices `(A, D)` of the loops has the same subrepresentations as the
one with the matrices `(D⁻¹, D (A⁻¹ - 1))`, and the pair `(X, Y)` of an arrow keeps the same
subspaces as `(X, -Y (1 + X Y)⁻¹)`.

## Main results

* `ShortProofs.QuiverReduction.isStablePoint_comp_locusChart`: the chart respects stability.
* `ShortProofs.QuiverReduction.isStablePoint_comp_locusTwist`: the twist respects stability.
-/

noncomputable section

universe u v

open QuantumGroup SourceTargetQuiver QuiverFrobenius

namespace ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The inverse of a matrix keeps the subspaces that the matrix keeps. -/
theorem vecMul_inv_mem {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : IsUnit M.det) {U : Submodule ℂ (n → ℂ)} (h : ∀ u ∈ U, Matrix.vecMul u M ∈ U) {u : n → ℂ}
    (hu : u ∈ U) : Matrix.vecMul u M⁻¹ ∈ U := by
  have hinj : Function.Injective (M.vecMulLinear.restrict h) := fun a b hab => by
    have e : Matrix.vecMul a.1 M = Matrix.vecMul b.1 M := congrArg Subtype.val hab
    have e' := congrArg (fun w => Matrix.vecMul w M⁻¹) e
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM, Matrix.vecMul_one] at e'
    exact Subtype.ext e'
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨u, hu⟩
  have e : Matrix.vecMul w.1 M = u := congrArg Subtype.val hw
  rw [← e, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM, Matrix.vecMul_one]
  exact w.2

/-- The subspaces kept by a pair are kept by the twisted pair. -/
theorem vecMul_twist_mem {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {X : Matrix m n ℂ}
    {Y : Matrix n m ℂ} (h : IsUnit (1 + X * Y).det) {U : Submodule ℂ (m → ℂ)}
    {V : Submodule ℂ (n → ℂ)} (hX : ∀ u ∈ U, Matrix.vecMul u X ∈ V)
    (hY : ∀ u ∈ V, Matrix.vecMul u Y ∈ U) {u : n → ℂ} (hu : u ∈ V) :
    Matrix.vecMul u (Y * -(1 + X * Y)⁻¹) ∈ U := by
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_neg]
  refine U.neg_mem (vecMul_inv_mem h (fun w hw => ?_) (hY u hu))
  rw [Matrix.vecMul_add, Matrix.vecMul_one, ← Matrix.vecMul_vecMul]
  exact U.add_mem hw (hY _ (hX w hw))

/-- The subspaces kept by the matrices `A`, `D` of a loop are those kept by `X`, `Y`. -/
theorem vecMul_chart_mem {r c : Q.I₀} (h : r = c) {A : Matrix (Fin (d r)) (Fin (d c)) ℂ}
    {D : Matrix (Fin (d c)) (Fin (d r)) ℂ}
    (hA : IsUnit (A.submatrix id (Fin.cast (congrArg d h))).det)
    (hD : IsUnit (D.submatrix id (Fin.cast (congrArg d h.symm))).det)
    (U : ∀ v, Submodule ℂ (Fin (d v) → ℂ)) :
    ((∀ u ∈ U r, Matrix.vecMul u A ∈ U c) ∧ ∀ u ∈ U c, Matrix.vecMul u D ∈ U r) ↔
      (∀ u ∈ U r, Matrix.vecMul u (chartFst h D) ∈ U c) ∧
        ∀ u ∈ U c, Matrix.vecMul u (chartSnd h A D) ∈ U r := by
  subst h
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hA hD
  have hA' : IsUnit A⁻¹.det := Matrix.isUnit_nonsing_inv_det _ hA
  have hD' : IsUnit D⁻¹.det := Matrix.isUnit_nonsing_inv_det _ hD
  change _ ↔ (∀ u ∈ U r, Matrix.vecMul u D⁻¹ ∈ U r) ∧
    ∀ u ∈ U r, Matrix.vecMul u (D * (A⁻¹ - 1)) ∈ U r
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun u hu => vecMul_inv_mem hD h₂ hu, fun u hu => ?_⟩
    rw [← Matrix.vecMul_vecMul, Matrix.vecMul_sub, Matrix.vecMul_one]
    exact (U r).sub_mem (vecMul_inv_mem hA h₁ (h₂ u hu)) (h₂ u hu)
  · rintro ⟨h₁, h₂⟩
    have h₃ : ∀ u ∈ U r, Matrix.vecMul u A⁻¹ ∈ U r := fun u hu => by
      have e : A⁻¹ = 1 + D⁻¹ * (D * (A⁻¹ - 1)) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD, Matrix.one_mul, add_sub_cancel]
      rw [e, Matrix.vecMul_add, Matrix.vecMul_one, ← Matrix.vecMul_vecMul]
      exact (U r).add_mem hu (h₂ _ (h₁ u hu))
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · rw [← Matrix.nonsing_inv_nonsing_inv A hA]
      exact vecMul_inv_mem hA' h₃ hu
    · rw [← Matrix.nonsing_inv_nonsing_inv D hD]
      exact vecMul_inv_mem hD' h₁ hu

variable [DecidableEq Q.I₀] [Fintype Q.I₁]

/-- The values of the chart on the coordinates. -/
theorem map_locusChart_gen (x : Q.I₁ ⊕ Q.I₁) :
    (FramedLocusRing.gen ℂ Q d x).map locusChart =
      chartFamily (FramedCoordinateRing.gen ℂ Q d) x :=
  Matrix.ext fun i j =>
    (locusChartAway_algebraMap (MvPolynomial.X ⟨x, (i, j)⟩)).trans (familyEval_X _ _)

variable [Fintype Q.I₀]

/-- The chart respects stability. -/
theorem isStablePoint_comp_locusChart (θ : Q.I₀ → ℤ) (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    FramedCoordinateRing.IsStablePoint θ x ↔
      FramedLocusRing.IsStablePoint θ (x.comp locusChart) := by
  unfold FramedCoordinateRing.IsStablePoint FramedLocusRing.IsStablePoint
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun U => imp_congr_left ?_))
  rw [Sum.forall, Sum.forall, ← forall_and, ← forall_and]
  refine forall_congr' fun e => ?_
  have hv : ∀ a, (FramedLocusRing.gen ℂ Q d a).map (x.comp locusChart) =
      (chartFamily (FramedCoordinateRing.gen ℂ Q d) a).map x := fun a =>
    Matrix.ext fun i j => congrArg x (congrFun (congrFun (map_locusChart_gen a) i) j)
  rw [hv, hv]
  by_cases h : Q.s e = Q.t e
  · obtain ⟨hA, hD⟩ := isUnit_det_factor_gen (Q := Q) (d := d) e
    rw [sourceFactor, dif_pos h] at hA
    rw [targetFactor, dif_pos h] at hD
    obtain ⟨h₁, h₂⟩ := map_chart h x.toRingHom hA hD
    have hA' := hA.map x
    have hD' := hD.map x
    rw [AlgHom.map_det] at hA' hD'
    refine (vecMul_chart_mem h (A := (FramedCoordinateRing.gen ℂ Q d (.inl e)).map x)
      (D := (FramedCoordinateRing.gen ℂ Q d (.inr e)).map x) hA' hD' U).trans ?_
    simp only [chartFamily, dif_pos h]
    exact (congrArg₂ (fun (X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) ℂ)
      (Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) ℂ) =>
        (∀ u ∈ U (Q.s e), Matrix.vecMul u X ∈ U (Q.t e)) ∧
          ∀ u ∈ U (Q.t e), Matrix.vecMul u Y ∈ U (Q.s e)) h₁ h₂).symm.to_iff
  · simp only [chartFamily, dif_neg h]

omit [DecidableEq Q.I₀] in
/-- The twist respects stability. -/
theorem isStablePoint_comp_locusTwist {θ : Q.I₀ → ℤ} {y : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
    (hy : FramedLocusRing.IsStablePoint θ y) :
    FramedLocusRing.IsStablePoint θ (y.comp locusTwist) := by
  refine ⟨hy.1, hy.2.1, fun U hU => hy.2.2 U fun a => ?_⟩
  have hτ : (FramedLocusRing.gen ℂ Q d a).map y =
      (twistFamily (FramedLocusRing.gen ℂ Q d) a).map (y.comp locusTwist) := by
    rw [← map_locusTwist_gen]
    exact Matrix.ext fun i j => congrArg y (locusTwist_locusTwist _).symm
  rw [hτ]
  rcases a with e | e
  · exact hU (.inl e)
  · let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
    let f := (y.comp locusTwist).toRingHom
    have h : IsUnit (1 + X * Y).det := (isUnit_det_locusFactor e).1
    have e' : (Y * -(1 + X * Y)⁻¹).map f = Y.map f * -(1 + X.map f * Y.map f)⁻¹ :=
      map_mul_neg_inv f h
    intro u hu
    refine (congrArg (fun M => Matrix.vecMul u M ∈ U (Q.s e)) e').mpr ?_
    exact vecMul_twist_mem (map_det_one_add_mul f X Y ▸ h.map f) (hU (.inl e)) (hU (.inr e)) hu

end ShortProofs.QuiverReduction

end
