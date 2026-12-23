/-
Orientations of maps into Euclidean space and into spheres, read on one positive frame.
-/
import Canon.Lemmas.Manifold.Orientation.SphereFrame.Core
import Canon.Bordism.HalfLine
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.SphereFrame.Basic
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Sphere.Basic

/-!
# Orientation signs on a frame

A map preserves orientation at a point as soon as it carries one positive frame of the tangent
space to a positive frame.  For maps into Euclidean space and into the unit sphere the latter is a
determinant.

## Main results

* `Manifold.Orientation.preservesAt_euclidean_iff_det_pos`: maps into `ℝⁿ`.
* `Manifold.Orientation.preservesAt_sphere_iff_det_pos`: maps into `Sⁿ`.
* `Manifold.Orientation.exists_basis_halfLine_prod`: a positive frame of a product with the
  half-line.
-/

open scoped Manifold ContDiff
open Module Metric

noncomputable section

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
/-- A map into Euclidean space preserves orientation exactly where it carries a positive frame to
one of positive determinant. -/
theorem preservesAt_euclidean_iff_det_pos {n : ℕ} {o : Orientation I M}
    {f : M → EuclideanSpace ℝ (Fin n)} {x : M} (h : finrank ℝ E = n)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    o.PreservesAt (Orientation.euclidean n) f x ↔
      0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        fun j => (mfderiv I (𝓡 n) f x (b (Fin.cast h.symm j)) : EuclideanSpace ℝ (Fin n)) := by
  have hn : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rw [h]; simp
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let e' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
  have he' : e'.orientation = (Orientation.euclidean n).toFun (f x) :=
    Basis.orientation_reindex _ _
  have key : ∀ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)),
      c.orientation = (Orientation.euclidean n).toFun (f x) ↔
        0 < e.det fun j => c (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm j) := by
    intro c
    rw [← he', eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    rfl
  refine ⟨fun hf => ?_, fun hd => ?_⟩
  · obtain ⟨c, hc, hbc⟩ := hf.exists_basis hn b hb
    refine lt_of_lt_of_eq ((key c).1 hc) (congrArg e.det (funext fun j => ?_))
    exact (hbc (Fin.cast h.symm j)).symm
  · let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n) := fun i =>
      mfderiv I (𝓡 n) f x (b (Fin.cast hn.symm i))
    have hv : IsUnit (e'.det v) := by
      refine isUnit_iff_ne_zero.2 (ne_of_gt ?_)
      rw [Basis.det_reindex]
      exact hd
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det e').2 hv
    let c := Basis.mk hli hsp.ge
    have hcv : ∀ i, c i = v i := Basis.mk_apply hli hsp.ge
    refine preservesAt_of_basis hn b hb c ((key c).2 ?_) fun i => ?_
    · refine lt_of_lt_of_eq hd (congrArg e.det (funext fun j => ?_))
      exact (hcv (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm j)).symm
    · exact (hcv (Fin.cast hn i)).symm

omit [FiniteDimensional ℝ E] in
/-- A map into the unit sphere preserves orientation exactly where it carries a positive frame to
one that, after the point itself, has positive determinant. -/
theorem preservesAt_sphere_iff_det_pos {n : ℕ} {o : Orientation I M}
    {f : M → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} {x : M} (h : finrank ℝ E = n)
    (hf : MDifferentiableAt I (𝓡 n) f x)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    o.PreservesAt (sphereOrientation n) f x ↔
      0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (f x : EuclideanSpace ℝ (Fin (n + 1))) fun j =>
          (mfderiv I (𝓡 (n + 1)) (fun p => (f p : EuclideanSpace ℝ (Fin (n + 1)))) x
            (b (Fin.cast h.symm j)) : EuclideanSpace ℝ (Fin (n + 1)))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hn : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rw [h]; simp
  let ι : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)) :=
    Subtype.val
  have hι : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) ι (f x) :=
    (contMDiff_coe_sphere (f x)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hcomp : ∀ v, (mfderiv I (𝓡 (n + 1)) (ι ∘ f) x v : EuclideanSpace ℝ (Fin (n + 1))) =
      mvfderiv (𝓡 n) ι (f x) (mfderiv I (𝓡 n) f x v) := fun v =>
    congrArg (fun L => L v) (mfderiv_comp x hι hf)
  refine ⟨fun hp => ?_, fun hd => ?_⟩
  · obtain ⟨c, hc, hbc⟩ := hp.exists_basis hn b hb
    have h1 := (basis_orientation_eq_sphereOrientation_iff n (f x) c).1 hc
    convert h1 using 3
    congr 1
    funext j
    refine (hcomp _).trans ?_
    rw [hbc]
    rfl
  · let v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → TangentSpace (𝓡 n) (f x) := fun i =>
      mfderiv I (𝓡 n) f x (b (Fin.cast hn.symm i))
    have hli : LinearIndependent ℝ v := by
      have hu : IsUnit ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
          (Fin.cons (f x : EuclideanSpace ℝ (Fin (n + 1))) fun j =>
            (mfderiv I (𝓡 (n + 1)) (ι ∘ f) x (b (Fin.cast h.symm j)) :
              EuclideanSpace ℝ (Fin (n + 1))))) := isUnit_iff_ne_zero.2 hd.ne'
      have h1 := ((linearIndependent_finCons.1 ((Basis.is_basis_iff_det _).2 hu).1)).1
      let v₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n) := v
      let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
        (mvfderiv (𝓡 n) ι (f x)).toLinearMap
      have hLv : L ∘ v₀ = (fun j : Fin n =>
          (mfderiv I (𝓡 (n + 1)) (ι ∘ f) x (b (Fin.cast h.symm j)) :
            EuclideanSpace ℝ (Fin (n + 1)))) ∘
          Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) :=
        funext fun i => (hcomp _).symm
      have h2 : LinearIndependent ℝ (L ∘ v₀) := by
        rw [hLv]
        exact h1.comp _ (Fin.cast_injective _)
      exact h2.of_comp L
    let v₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n) := v
    have hli₀ : LinearIndependent ℝ v₀ := hli
    have hsp : Submodule.span ℝ (Set.range v₀) = ⊤ :=
      hli₀.span_eq_top_of_card_eq_finrank' (by simp)
    let c₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
      Basis.mk hli₀ hsp.ge
    have hcv : ∀ i, c₀ i = v₀ i := Basis.mk_apply hli₀ hsp.ge
    let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) (f x)) := c₀
    refine preservesAt_of_basis hn b hb c
      ((basis_orientation_eq_sphereOrientation_iff n (f x) c).2 ?_) fun i => ?_
    · refine lt_of_lt_of_eq hd (congrArg (fun w => (EuclideanSpace.basisFun (Fin (n + 1))
        ℝ).toBasis.det (Fin.cons (f x : EuclideanSpace ℝ (Fin (n + 1))) w)) (funext fun j => ?_))
      refine (hcomp _).trans ?_
      exact congrArg (mvfderiv (𝓡 n) ι (f x))
        (hcv (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm j)).symm
    · exact (hcv (Fin.cast hn i)).symm

end Manifold.Orientation

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- A positive frame of a product: a positive frame of the first factor, followed by one of the
second. -/
theorem exists_basis_prod (o : Orientation I M) (o' : Orientation J N) (x : M) (y : N)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x)
    (c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J y)) (hc : c.orientation = o'.toFun y) :
    ∃ B : Basis (Fin (finrank ℝ (E × E'))) ℝ (TangentSpace (I.prod J) (x, y)),
      B.orientation = (o.prod o').toFun (x, y) ∧
        (∀ (i : Fin (finrank ℝ E)) (k : Fin (finrank ℝ (E × E'))),
          (k : ℕ) = i → B k = (b i, 0)) ∧
        ∀ (i : Fin (finrank ℝ E')) (k : Fin (finrank ℝ (E × E'))),
          (k : ℕ) = finrank ℝ E + i → B k = (0, c i) := by
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := b
  let c₀ : Basis (Fin (finrank ℝ E')) ℝ E' := c
  let σ := _root_.Orientation.finSumFinrankEquiv ℝ E E'
  let B₀ : Basis (Fin (finrank ℝ (E × E'))) ℝ (E × E') := (b₀.prod c₀).reindex σ
  refine ⟨B₀, ?_, fun i k hk => ?_, fun i k hk => ?_⟩
  · rw [prod_toFun]
    refine (_root_.Orientation.prod_basis_orientation b₀ c₀).symm.trans ?_
    show _root_.Orientation.prod b₀.orientation c₀.orientation = _
    rw [show b₀.orientation = o.toFun x from hb, show c₀.orientation = o'.toFun y from hc]
  · have hi : σ.symm k = Sum.inl i := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [σ, _root_.Orientation.finSumFinrankEquiv, hk]
    show B₀ k = (b₀ i, 0)
    rw [Basis.reindex_apply, hi, Basis.prod_apply]
    simp
  · have hi : σ.symm k = Sum.inr i := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [σ, _root_.Orientation.finSumFinrankEquiv, hk, Nat.add_comm]
    show B₀ k = (0, c₀ i)
    rw [Basis.reindex_apply, hi, Basis.prod_apply]
    simp

omit [FiniteDimensional ℝ E'] in
/-- A positive frame of `[0, ∞) × M`: the direction into the half-line, followed by a positive
frame of `M`. -/
theorem exists_basis_halfLine_prod (o : Orientation I M) (t : EuclideanHalfSpace 1) (x : M)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    ∃ (B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × E))) ℝ
        (TangentSpace ((𝓡∂ 1).prod I) (t, x)))
      (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × E)),
      B.orientation = (BordismB.halfLine.prod o).toFun (t, x) ∧
        B (Fin.cast h 0) = (EuclideanSpace.single 0 1, 0) ∧
        ∀ i, B (Fin.cast h i.succ) = (0, b i) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr hdim.symm)
  have h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) := by
    rw [finrank_prod, hdim]
    ring
  obtain ⟨B, hB, hl, hr⟩ := exists_basis_prod BordismB.halfLine o t x e rfl b hb
  refine ⟨B, h, hB, (hl ⟨0, by omega⟩ _ rfl).trans ?_,
    fun i => hr i _ (by simp [hdim, Nat.add_comm])⟩
  refine Prod.ext ?_ rfl
  show e _ = _
  simp [e]

end Manifold.Orientation
