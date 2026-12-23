/-
Discs at the marked points of a surface and the surface with parametrised circles they cut out.
-/
import Canon.Bordism.ParametrizedSurface
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.PlanarDomain.PreservesOrientation
import Canon.Lemmas.Skein.SignedHeight.BallChart
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.PlaneMap

/-!
# Discs at the marked points of a marked surface

A disc at a marked point is an open embedding of the plane which preserves orientation
everywhere.  Discs at all marked points, with disjoint closed unit discs, cut out an extended
surface with parametrised circles: the parametrisations are turned by `i`, so that the direction
`-i` of the parametrised surface is the ray of the marked point.

## Main definitions

* `FarTopology.ConformalBlocks.Skein.DiscFamily S`: discs at all marked points.
* `FarTopology.ConformalBlocks.Skein.DiscFamily.parametrized`: the extended surface.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_isMarkedDisc`: discs exist in every neighbourhood.
* `FarTopology.ConformalBlocks.Skein.exists_discFamily`: two glueing discs are part of a family.
-/

open AlgebraicTopology BordismB Set Metric Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {x : S.points} {P : ℂ → S.surface.carrier}

namespace IsMarkedDisc

/-- A disc is continuous. -/
theorem continuous (h : IsMarkedDisc S x P) : Continuous P :=
  continuous_iff_continuousAt.2 fun z => (h.2.1 z).contMDiffAt.continuousAt

/-- A disc is an open embedding. -/
theorem isOpenEmbedding (h : IsMarkedDisc S x P) : Topology.IsOpenEmbedding P :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap h.continuous h.2.2.1
    (show IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ P from h.2.1).isLocalHomeomorph.isOpenMap

/-- A disc after the quarter turn preserves orientation in the topological sense, everywhere. -/
theorem preservesOrientationAt_turn (h : IsMarkedDisc S x P) (z : ℂ) :
    Surface.PreservesOrientationAt S.surface.orientation (fun w => P (Complex.I * w)) z := by
  let T : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I
  have hT : 0 < T.det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [T, LinearMap.toMatrix_apply]
  have hc : Continuous fun w => P (Complex.I * w) :=
    h.continuous.comp (continuous_const.mul continuous_id)
  have hPd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) P (Complex.I * 0) :=
    (h.2.1 _).mdifferentiableAt (by simp)
  have hTd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => Complex.I * w) 0 :=
    T.differentiableAt.mdifferentiableAt
  have h0 : planeOrientation.PreservesAt S.surface.orientation P (Complex.I * 0) := by
    rw [mul_zero]
    exact h.2.2.2.1
  refine BordismPresentation.preservesOrientationAt_of_isPreconnected (φ := fun w =>
    P (Complex.I * w)) (U := univ) (K := univ) (z := 0) (by simp) isOpen_univ hc.continuousOn
    (h.2.2.1.comp (mul_right_injective₀ Complex.I_ne_zero)).injOn isPreconnected_univ
    (subset_univ _) (mem_univ _) ?_ (mem_univ _)
  refine BordismPresentation.OneHoledTorus.preservesOrientationAt_of_preservesAt
    (hPd.comp 0 hTd) (Eventually.of_forall fun w => hc.continuousAt) ?_
  exact h0.comp (preservesAt_plane_of_det_pos (F := fun w => Complex.I * w) T.hasFDerivAt hT)
    hPd hTd

end IsMarkedDisc

namespace Skein

/-- The derivative at the origin of a composite of maps of the plane. -/
private theorem mfderiv_apply_one_of_eq_comp {F M : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {f : ℂ → M} {g : F → M} {h : ℂ → F} (hf : f = g ∘ h) {y v : F} (hy : h 0 = y)
    {A : ℂ →L[ℝ] F} (hh : HasFDerivAt h A 0) (hv : A 1 = v)
    (hg : MDifferentiableAt 𝓘(ℝ, F) (𝓡 2) g y) {w : EuclideanSpace ℝ (Fin 2)}
    (hgy : (mfderiv 𝓘(ℝ, F) (𝓡 2) g y v : EuclideanSpace ℝ (Fin 2)) = w) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) f 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) = w := by
  subst hf hy hv
  rw [mfderiv_comp (I' := 𝓘(ℝ, F)) 0 hg hh.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hh.fderiv]
  exact hgy

/-- **A disc at a marked point in a given neighbourhood.** -/
theorem exists_isMarkedDisc (x : S.points) {U : Set S.surface.carrier} (hU : IsOpen U)
    (hx : (x : S.surface.carrier) ∈ U) :
    ∃ P, IsMarkedDisc S x P ∧ range P ⊆ U := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) (x : S.surface.carrier) with he
  set e₀ := e x with he0
  have hxe : (x : S.surface.carrier) ∈ e.source := mem_chart_source _ _
  have hO : IsOpen (e.target ∩ e.symm ⁻¹'
      (U ∩ ((↑) '' {y : S.points | y ≠ x})ᶜ)) :=
    e.isOpen_inter_preimage_symm
      (hU.inter ((toFinite _).image _).isClosed.isOpen_compl)
  have h0O : e₀ ∈ e.target ∩ e.symm ⁻¹' (U ∩ ((↑) '' {y : S.points | y ≠ x})ᶜ) :=
    ⟨e.map_source hxe, by
      rw [mem_preimage, e.left_inv hxe]
      exact ⟨hx, fun ⟨y, hy, e⟩ => hy (Subtype.ext e)⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO e₀ h0O
  obtain ⟨v, hv, hray⟩ : ∃ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
      rayOfNeZero ℝ v hv = S.ray x := by
    induction S.ray x using Module.Ray.ind with | h v hv => exact ⟨v, hv, rfl⟩
  let L₁ : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have ha : L₁.symm v ≠ 0 := fun h => hv (by simpa using congrArg L₁ h)
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.mul ℝ ℂ (L₁.symm v))
      (ContinuousLinearMap.mul ℝ ℂ (L₁.symm v)⁻¹) (fun w => by simp [ha])
      (fun w => by simp [ha])).trans L₁
  have hL1 : L 1 = v := by simp [L]
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ S.surface.carrier ∞ :=
    { ((L.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
        OpenPartialHomeomorph.univBall e₀ r) ≫ₕ e.symm).toPartialEquiv with
      open_source := ((L.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
        OpenPartialHomeomorph.univBall e₀ r) ≫ₕ e.symm).open_source
      open_target := ((L.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
        OpenPartialHomeomorph.univBall e₀ r) ≫ₕ e.symm).open_target
      contMDiffOn_toFun := contMDiffOn_chart_symm.comp
        ((OpenPartialHomeomorph.contDiff_univBall.comp L.contDiff).contMDiff.contMDiffOn)
        fun z hz => hz.2
      contMDiffOn_invFun := L.symm.contDiff.contMDiff.comp_contMDiffOn
        ((OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
          (contMDiffOn_chart.mono fun y hy => hy.1) fun y hy => by
            have := hy.2
            simp only [mem_preimage, OpenPartialHomeomorph.trans_target] at this
            rw [OpenPartialHomeomorph.univBall_target _ hr] at this
            exact this.1)) }
  have hmem : ∀ w, OpenPartialHomeomorph.univBall e₀ r w ∈ ball e₀ r := fun w => by
    have := (OpenPartialHomeomorph.univBall e₀ r).map_source (x := w) (by simp)
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this
  have hsrc : ∀ z, z ∈ Φ.source := fun z =>
    ⟨⟨mem_univ _, by simp⟩, (hball (hmem (L z))).1⟩
  have hloc : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (Φ : ℂ → S.surface.carrier) z := fun z =>
    Φ.isLocalDiffeomorphAt _ _ _ (hsrc z)
  have hinj : Function.Injective (Φ : ℂ → S.surface.carrier) := fun z w h =>
    Φ.toPartialEquiv.injOn (hsrc z) (hsrc w) h
  have hΦ0 : Φ 0 = (x : S.surface.carrier) := by
    show e.symm (OpenPartialHomeomorph.univBall e₀ r (L 0)) = _
    rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero, he0, e.left_inv hxe]
  have hrange : ∀ z, Φ z ∈ U ∩ ((↑) '' {y : S.points | y ≠ x})ᶜ := fun z =>
    (hball (hmem (L z))).2
  have hd1 : ∃ s > (0 : ℝ), (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) =
      s • v := by
    refine ⟨r, hr, ?_⟩
    have hb : HasFDerivAt (fun z => OpenPartialHomeomorph.univBall e₀ r (L z))
        (r • (L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 := by
      have h1 : HasFDerivAt (OpenPartialHomeomorph.univBall e₀ r)
          (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (L 0) := by
        rw [map_zero]
        exact _root_.Skein.SignedHeight.hasFDerivAt_univBall_zero e₀ hr
      exact (h1.comp 0 L.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun z => rfl)
    have he' : OpenPartialHomeomorph.univBall e₀ r (L 0) = e₀ := by
      rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero]
    have h4 := mfderivWithin_range_extChartAt_symm (I := 𝓡 2)
      (x := (x : S.surface.carrier))
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, mfld_simps] at h4
    exact mfderiv_apply_one_of_eq_comp (f := Φ) (g := e.symm) rfl he' hb (congrArg (r • ·) hL1)
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (e.map_source hxe))
      (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T (r • v)) h4)
  obtain ⟨s, hs, hs1⟩ := hd1
  have hne : s • v ≠ 0 := smul_ne_zero hs.ne' hv
  have key : ∀ f : ℂ → ℂ, (∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z) →
      Function.Injective f → f 0 = 0 → fderiv ℝ f 0 1 = 1 →
      planeOrientation.PreservesAt S.surface.orientation (Φ ∘ f) 0 →
      ∃ P, IsMarkedDisc S x P ∧ range P ⊆ U := by
    intro f hf hfi hf0 hf1 ho
    refine ⟨Φ ∘ f, ⟨(congrArg Φ hf0).trans hΦ0, fun z =>
        (hf z).comp (K := 𝓡 2) (P := S.surface.carrier) (hloc (f z)),
      hinj.comp hfi, ho, ?_, ?_⟩, range_subset_iff.2 fun z => (hrange _).1⟩
    · have e1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (Φ ∘ f) 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) = s • v :=
        mfderiv_apply_one_of_eq_comp rfl hf0
          ((hf 0).mdifferentiableAt (by simp)).differentiableAt.hasFDerivAt hf1
          ((hloc 0).mdifferentiableAt (by simp)) hs1
      refine ⟨e1 ▸ hne, ?_⟩
      rw [← hray]
      exact (ray_eq_iff _ _).2 (e1 ▸ (SameRay.refl v).pos_smul_left hs)
    · rintro y ⟨z, hz⟩
      exact by_contra fun hyx => (hrange _).2 ⟨y, hyx, hz.symm⟩
  rcases Orientation.preservesAt_or_neg planeOrientation S.surface.orientation
    (f := Φ) (x := (0 : ℂ)) (by
      rw [← (hloc 0).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hloc 0).mfderivToContinuousLinearEquiv (by simp)).bijective) with ho | ho
  · exact key id (fun z => (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph z)
      Function.injective_id rfl (by simp) ho
  · refine key Complex.conjCLE (fun z => Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph z)
      Complex.conjCLE.injective (map_zero _) (by
        rw [show fderiv ℝ (⇑Complex.conjCLE) (0 : ℂ) = _ from Complex.conjCLE.fderiv]
        exact map_one (starRingEnd ℂ)) ?_
    have hc : planeOrientation.PreservesAt (-planeOrientation) Complex.conjCLE (0 : ℂ) :=
      Orientation.preservesAt_neg_of_det_mfderiv_neg (o := planeOrientation)
        (o₂ := planeOrientation) rfl rfl (D := (Complex.conjCLE : ℂ →L[ℝ] ℂ))
        (by rw [mfderiv_eq_fderiv]; exact Complex.conjCLE.fderiv) (by
          have := det_conjCLE_comp (ContinuousLinearMap.id ℝ ℂ)
          simp only [ContinuousLinearMap.comp_id] at this
          rw [show LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = _ from this]
          simp [ContinuousLinearMap.det])
    have hn := ho.neg_neg
    rw [show -(-S.surface.orientation) = S.surface.orientation from
      Manifold.Orientation.ext fun y => _root_.neg_neg (S.surface.orientation.toFun y)] at hn
    exact (show (-planeOrientation).PreservesAt S.surface.orientation Φ (Complex.conjCLE 0) by
      rwa [map_zero]).comp hc ((hloc _).mdifferentiableAt (by simp))
      Complex.conjCLE.differentiableAt.mdifferentiableAt

/-- Discs at all marked points of `S`, their closed unit discs pairwise disjoint. -/
structure DiscFamily (S : MarkedSurface) where
  /-- The disc at each marked point. -/
  disc : S.points → ℂ → S.surface.carrier
  /-- It is a disc at that point. -/
  isMarkedDisc : ∀ x, IsMarkedDisc S x (disc x)
  /-- The closed unit discs are disjoint. -/
  disjoint : Pairwise fun x y => Disjoint (disc x '' closedBall 0 1) (disc y '' closedBall 0 1)

/-- The quarter turn keeps the balls about the origin. -/
theorem norm_I_mul (z : ℂ) : ‖Complex.I * z‖ = ‖z‖ := by simp

/-- The extended surface cut out by the discs: the parameter `z` of the circle at `x` is the point
`i z` of the disc, and the subspace is the real span of the Lagrangian subgroup. -/
def DiscFamily.parametrized (D : DiscFamily S) : ParametrizedSurface where
  surface := S.surface
  lagrangian := Submodule.span ℝ (intClassMap S.surface.carrier 1 '' S.lagrangian)
  isLagrangian := isLagrangianB_span_intClassMap S
  index := S.points
  disc x z := D.disc x (Complex.I * z)
  continuousOn_disc x :=
    ((D.isMarkedDisc x).continuous.comp (continuous_const.mul continuous_id)).continuousOn
  injOn_disc x :=
    ((D.isMarkedDisc x).2.2.1.comp (mul_right_injective₀ Complex.I_ne_zero)).injOn
  disjoint_disc _ _ hxy := (D.disjoint hxy).mono
    (by rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem _ (by simpa using hz))
    (by rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem _ (by simpa using hz))
  preserves_disc x z _ := (D.isMarkedDisc x).preservesOrientationAt_turn z

/-- **Glueing discs are part of a family**, whose other discs avoid a given closed set. -/
theorem exists_discFamily {p q : S.points} (hpq : p ≠ q) {P Q : ℂ → S.surface.carrier}
    (hP : IsMarkedDisc S p P) (hQ : IsMarkedDisc S q Q) (hd : Disjoint (range P) (range Q))
    {K : Set S.surface.carrier} (hK : IsClosed K)
    (hKx : ∀ x : S.points, x ≠ p → x ≠ q → (x : S.surface.carrier) ∉ K) :
    ∃ D : DiscFamily S, D.disc p = P ∧ D.disc q = Q ∧
      ∀ x, x ≠ p → x ≠ q → Disjoint (range (D.disc x)) K := by
  classical
  set C := P '' closedBall 0 1 ∪ Q '' closedBall 0 1 ∪ K with hCdef
  have hC : IsClosed C := (((isCompact_closedBall _ _).image hP.continuous).union
    ((isCompact_closedBall _ _).image hQ.continuous)).isClosed.union hK
  obtain ⟨V, hV, hVd⟩ := (toFinite (Subtype.val '' (univ : Set S.points))).t2_separation
  have hmem : ∀ x : S.points, x ≠ p → x ≠ q → (x : S.surface.carrier) ∈ V x ∩ Cᶜ := by
    refine fun x hp hq => ⟨(hV x).1, ?_⟩
    rintro ((⟨z, -, hz⟩ | ⟨z, -, hz⟩) | hx)
    · exact hp (hP.2.2.2.2.2 x ⟨z, hz⟩)
    · exact hq (hQ.2.2.2.2.2 x ⟨z, hz⟩)
    · exact hKx x hp hq hx
  have hex : ∀ x : S.points, ∃ R, IsMarkedDisc S x R ∧ (x = p → R = P) ∧ (x = q → R = Q) ∧
      (x ≠ p → x ≠ q → range R ⊆ V x ∩ Cᶜ) := by
    intro x
    by_cases hp : x = p
    · subst hp
      exact ⟨P, hP, fun _ => rfl, fun h => absurd h hpq, fun h => absurd rfl h⟩
    by_cases hq : x = q
    · subst hq
      exact ⟨Q, hQ, fun h => absurd h hp, fun _ => rfl, fun _ h => absurd rfl h⟩
    obtain ⟨R, hR, hRU⟩ := exists_isMarkedDisc x ((hV x).2.inter hC.isOpen_compl) (hmem x hp hq)
    exact ⟨R, hR, fun h => absurd h hp, fun h => absurd h hq, fun _ _ => hRU⟩
  choose R hR hRp hRq hRo using hex
  have hout : ∀ x, x ≠ p → x ≠ q → ∀ y, y = p ∨ y = q →
      Disjoint (R x '' closedBall 0 1) (R y '' closedBall 0 1) := by
    intro x hp hq y hy
    refine (disjoint_compl_left (α := Set S.surface.carrier) (a := C)).mono
      ((image_subset_range _ _).trans ((hRo x hp hq).trans inter_subset_right)) ?_
    rcases hy with rfl | rfl
    · rw [hRp _ rfl]; exact subset_union_left.trans subset_union_left
    · rw [hRq _ rfl]; exact subset_union_right.trans subset_union_left
  refine ⟨⟨R, hR, fun x y hxy => ?_⟩, hRp p rfl, hRq q rfl, fun x hp hq =>
    (disjoint_compl_left (α := Set S.surface.carrier) (a := C)).mono
      ((hRo x hp hq).trans inter_subset_right) subset_union_right⟩
  by_cases hx : x = p ∨ x = q
  · by_cases hy : y = p ∨ y = q
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · rw [hRp _ rfl, hRq _ rfl]; exact hd.mono (image_subset_range _ _) (image_subset_range _ _)
      · rw [hRp _ rfl, hRq _ rfl]
        exact hd.symm.mono (image_subset_range _ _) (image_subset_range _ _)
      · exact absurd rfl hxy
    · obtain ⟨hy1, hy2⟩ := not_or.1 hy
      exact (hout y hy1 hy2 x hx).symm
  · obtain ⟨hx1, hx2⟩ := not_or.1 hx
    by_cases hy : y = p ∨ y = q
    · exact hout x hx1 hx2 y hy
    · obtain ⟨hy1, hy2⟩ := not_or.1 hy
      refine Disjoint.mono ((image_subset_range _ _).trans ((hRo x hx1 hx2).trans
        inter_subset_left)) ((image_subset_range _ _).trans ((hRo y hy1 hy2).trans
        inter_subset_left)) (hVd ⟨x, mem_univ _, rfl⟩ ⟨y, mem_univ _, rfl⟩
          fun e => hxy (Subtype.ext e))

end Skein

end FarTopology.ConformalBlocks

end
