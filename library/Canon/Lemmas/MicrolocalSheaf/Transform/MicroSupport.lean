/-
The micro-support relation of the transforms of a small profile.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Canon.Lemmas.MicrolocalSheaf.Estimates.ProperImage
import Canon.Lemmas.MicrolocalSheaf.Geometry.CutRelation
import Canon.Lemmas.MicrolocalSheaf.Manifold.MicroSupport
import Canon.Lemmas.MicrolocalSheaf.Transform.Basic

/-!
# The micro-support of the transforms

For a small profile the forward transform moves the covectors of an admissible object by the
transformation of the profile and adds its covariable along the parameters; the backward transform
moves them back.

## Main statements

* `MicrolocalSheaf.Transform.exists_mem_microSupport_forwardCut` and
  `MicrolocalSheaf.Transform.exists_mem_microSupport_backwardCut`: reduction to the cuts.
* `MicrolocalSheaf.Transform.exists_of_forward_decomposition` and
  `MicrolocalSheaf.Transform.exists_of_backward_decomposition`: the covectors of the cuts.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf.Transform

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The covector at `(x, p)` with part `ξ` along the base and `π` along the parameters. -/
def pairCovector (x : E) (p : P) (ξ : E) (π : P →L[ℝ] ℝ) :
    Manifold.CotangentBundle 𝓘(ℝ, E × P) (E × P) :=
  ⟨(x, p), (InnerProductSpace.toDual ℝ E ξ : E →L[ℝ] ℝ).coprod π⟩

omit [FiniteDimensional ℝ P] in
/-- Every covector is given by its two parts. -/
theorem eq_pairCovector (q : Manifold.CotangentBundle 𝓘(ℝ, E × P) (E × P)) :
    q = pairCovector q.proj.1 q.proj.2
      ((InnerProductSpace.toDual ℝ E).symm ((q.2 : E × P →L[ℝ] ℝ).comp (.inl ℝ E P)))
      ((q.2 : E × P →L[ℝ] ℝ).comp (.inr ℝ E P)) := by
  refine cotangent_ext rfl ?_
  change _ = ContinuousLinearMap.coprod _ _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (ContinuousLinearMap.coprod_comp_inl_inr _).symm

omit [FiniteDimensional ℝ P] in
/-- The value of a covector given by its two parts. -/
theorem pairCovector_apply (x : E) (p : P) (ξ : E) (π : P →L[ℝ] ℝ) (dx : E) (dp : P) :
    ((pairCovector x p ξ π).2 : E × P →L[ℝ] ℝ) (dx, dp) = ⟪ξ, dx⟫ + π dp :=
  ContinuousLinearMap.coprod_apply _ _ _

/-- An object none of whose non-zero covectors vanishes along the base. -/
def IsAdmissibleObject (F : DPlus R (base E P)) : Prop :=
  ∀ (x : E) (p : P) (π : P →L[ℝ] ℝ),
    pairCovector x p 0 π ∈ microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F) → π = 0

variable (E P) in
/-- The coordinates `((z - w, p), w)` of a displacement, base point and parameter. -/
def forwardCoord : (E × E × P) ≃L[ℝ] (E × P) × E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ((v.2.1 - v.1, v.2.2), v.1)
      invFun := fun v => (v.2, v.1.1 + v.2, v.1.2)
      map_add' := fun v v' => by ext <;> simp; abel
      map_smul' := fun c v => by ext <;> simp [smul_sub]
      left_inv := fun v => by simp
      right_inv := fun v => by simp }

/-- The inverse of the coordinates `((z - w, p), w)`. -/
theorem forwardCoord_symm_apply (x : E) (p : P) (w : E) :
    (forwardCoord E P).symm ((x, p), w) = (w, x + w, p) := rfl

variable (E P) in
/-- The coordinates `((x + w, p), w)` of a displacement, base point and parameter. -/
def backwardCoord : (E × E × P) ≃L[ℝ] (E × P) × E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ((v.2.1 + v.1, v.2.2), v.1)
      invFun := fun v => (v.2, v.1.1 - v.2, v.1.2)
      map_add' := fun v v' => by ext <;> simp; abel
      map_smul' := fun c v => by ext <;> simp
      left_inv := fun v => by simp
      right_inv := fun v => by simp }

/-- The inverse of the coordinates `((x + w, p), w)`. -/
theorem backwardCoord_symm_apply (z : E) (p : P) (w : E) :
    (backwardCoord E P).symm ((z, p), w) = (w, z - w, p) := rfl

section LinearChange

variable {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A continuous linear equivalence as a map of spaces. -/
def linearMap (g : V ≃L[ℝ] W) : TopCat.of V ⟶ TopCat.of W :=
  TopCat.ofHom ⟨g, g.continuous⟩

/-- Covectors of the inverse image along a linear equivalence. -/
theorem mem_microSupport_of_linearPullback (g : V ≃L[ℝ] W) (H : DPlus R (TopCat.of W))
    {q : Manifold.CotangentBundle 𝓘(ℝ, V) V}
    (hq : q ∈ microSupport 𝓘(ℝ, V)
      (DerivedCategory.Plus.ι.obj ((inverseImagePlus R (linearMap g)).obj H))) :
    (⟨g q.proj, (q.2 : V →L[ℝ] ℝ).comp (g.symm : W →L[ℝ] V)⟩ :
      Manifold.CotangentBundle 𝓘(ℝ, W) W) ∈
      microSupport 𝓘(ℝ, W) (DerivedCategory.Plus.ι.obj H) := by
  have h := (mem_microSupport_derivedInverseImage_iff (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, W)) (r := g.symm)
    g.toHomeomorph.isOpenEmbedding
    (g : V →L[ℝ] W).contDiff.contMDiff (g.symm : W →L[ℝ] V).contDiff.contMDiff.contMDiffOn
    g.symm_apply_apply (DerivedCategory.Plus.ι.obj H) q).1 hq
  have e : covectorTransport 𝓘(ℝ, V) 𝓘(ℝ, W) g g.symm q =
      ⟨g q.proj, (q.2 : V →L[ℝ] ℝ).comp (g.symm : W →L[ℝ] V)⟩ := by
    refine cotangent_ext rfl (congrArg ((q.2 : V →L[ℝ] ℝ).comp) ?_)
    rw [mfderiv_eq_fderiv]
    exact g.symm.fderiv
  exact e ▸ h

end LinearChange

variable (E P) in
/-- The projection forgetting the displacement in the coordinates `((x, p), w)`. -/
def fstMap : TopCat.of ((E × P) × E) ⟶ base E P :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- An object cut to an open set has vanishing stalks of cohomology outside it. -/
theorem isZero_stalk_cutOpenPlus {X : TopCat.{u}} (U : Opens X) (F : DPlus R X) (n : ℤ) {x : X}
    (hx : x ∉ U) : IsZero ((moduleStalk R x).obj
      ((DerivedCategory.Plus.homologyFunctor _ n).obj ((cutOpenPlus R U).obj F))) :=
  (isSupportedIn_cutOpen U _ x hx).of_iso
    ((moduleStalk R x).mapIso (((cutOpen R U).mapDerivedPlusHomologyIso n).app F))

/-- An object cut to a closed set has vanishing stalks of cohomology outside it. -/
theorem isZero_stalk_cutClosedPlus {X : TopCat.{u}} (C : Closeds X) (F : DPlus R X) (n : ℤ) {x : X}
    (hx : x ∉ C) : IsZero ((moduleStalk R x).obj
      ((DerivedCategory.Plus.homologyFunctor _ n).obj ((cutClosedPlus R C).obj F))) :=
  (isSupportedIn_cutClosed C _ x hx).of_iso
    ((moduleStalk R x).mapIso (((cutClosed R C).mapDerivedPlusHomologyIso n).app F))

/-- The covector `(ζ, π)` on base points and parameters read in the coordinates `G` of the space of
displacements. -/
def coordCovector (G : (E × E × P) ≃L[ℝ] (E × P) × E) (ζ : E) (π : P →L[ℝ] ℝ) :
    (E × P) × E →L[ℝ] ℝ :=
  ((InnerProductSpace.toDual ℝ E ζ : E →L[ℝ] ℝ).coprod π).comp
    ((ContinuousLinearMap.snd ℝ E (E × P)).comp (G.symm : (E × P) × E →L[ℝ] E × E × P))

variable {χ : P × E × E → ℝ} (hχ : IsSmallProfile χ) {ψ : C(P × E × E, ℝ)} (hψ : ∀ v, ψ v = χ v)
include hχ hψ

omit [FiniteDimensional ℝ P] in
/-- The profile is at most one. -/
theorem profile_le_one (v : P × E × E) : ψ v ≤ 1 := by
  rw [hψ]
  exact ((le_abs_self _).trans (hχ.abs_le v)).trans (by norm_num)

omit hψ in
/-- The open set below the hypersurface in the coordinates `((x, p), w)`. -/
def belowSurface : Opens (TopCat.of ((E × P) × E)) :=
  ⟨profileEquation χ ⁻¹' Iio 0, isOpen_Iio.preimage hχ.contDiff_profileEquation.continuous⟩

omit hψ in
/-- The closed set below the hypersurface in the coordinates `((x + w, p), w)`. -/
def belowShiftedSurface : Closeds (TopCat.of ((E × P) × E)) :=
  ⟨(fun v : (E × P) × E => profileEquation χ ((v.1.1 - v.2, v.1.2), v.2)) ⁻¹' Iic 0,
    isClosed_Iic.preimage (hχ.contDiff_profileEquation.continuous.comp (by fun_prop))⟩

/-- A covector of the forward transform comes from one of the cut of the pulled back object. -/
theorem exists_mem_microSupport_forwardCut (F : DPlus R (base E P)) {z : E} {p : P} {ζ : E}
    {π' : P →L[ℝ] ℝ} (hq : pairCovector z p ζ π' ∈ microSupport 𝓘(ℝ, E × P)
      (DerivedCategory.Plus.ι.obj ((forwardTransform R ψ).obj F))) :
    ∃ w : E, (⟨((z - w, p), w), coordCovector (forwardCoord E P) ζ π'⟩ :
      Manifold.CotangentBundle 𝓘(ℝ, (E × P) × E) ((E × P) × E)) ∈
      microSupport 𝓘(ℝ, (E × P) × E) (DerivedCategory.Plus.ι.obj
        ((cutOpenPlus R (belowSurface hχ)).obj ((inverseImagePlus R (fstMap E P)).obj F))) := by
  set G : DPlus R (total E P) :=
    (cutOpenPlus R (openRegion ψ)).obj ((inverseImagePlus R (backwardShiftMap E P)).obj F)
  obtain ⟨w, -, hw⟩ := exists_mem_microSupport_of_directImage_snd (V := E) (N := E × P)
    (isCompact_closedBall (0 : E) 2) G (fun n v hv => isZero_stalk_cutOpenPlus _ _ n fun hmem =>
      hv (openRegion_subset (profile_le_one hχ hψ) hmem).1) (q := pairCovector z p ζ π') hq
  have hmap : linearMap (forwardCoord E P) ≫ fstMap E P = backwardShiftMap E P := rfl
  have hU : (Opens.map (linearMap (forwardCoord E P))).obj (belowSurface hχ) = openRegion ψ := by
    refine Opens.ext (Set.ext fun v => ?_)
    show ‖v.1‖ ^ 2 - 1 - χ (v.2.2, v.2.1 - v.1, v.1) < 0 ↔ v ∈ openRegion ψ
    rw [mem_openRegion, hψ]
    constructor <;> intro h <;> linarith
  let e : G ≅ (inverseImagePlus R (linearMap (forwardCoord E P))).obj
      ((cutOpenPlus R (belowSurface hχ)).obj ((inverseImagePlus R (fstMap E P)).obj F)) :=
    ((cutOpenPlus R (openRegion ψ)).mapIso
        ((inverseImagePlusCompIso _ _ ≪≫ inverseImagePlusCongr hmap).app F).symm) ≪≫
      eqToIso (by rw [hU]; rfl) ≪≫
      ((cutOpenPlusPullbackIso (linearMap (forwardCoord E P)) (belowSurface hχ)).app _).symm
  rw [microSupport_congr (DerivedCategory.Plus.ι.mapIso e)] at hw
  exact ⟨w, mem_microSupport_of_linearPullback (forwardCoord E P) _ hw⟩

/-- A covector of the backward transform comes from one of the cut of the pulled back object. -/
theorem exists_mem_microSupport_backwardCut (F : DPlus R (base E P)) {x : E} {p : P} {ξ : E}
    {π' : P →L[ℝ] ℝ} (hq : pairCovector x p ξ π' ∈ microSupport 𝓘(ℝ, E × P)
      (DerivedCategory.Plus.ι.obj ((backwardTransform R ψ).obj F))) :
    ∃ w : E, (⟨((x + w, p), w), coordCovector (backwardCoord E P) ξ π'⟩ :
      Manifold.CotangentBundle 𝓘(ℝ, (E × P) × E) ((E × P) × E)) ∈
      microSupport 𝓘(ℝ, (E × P) × E) (DerivedCategory.Plus.ι.obj
        ((cutClosedPlus R (belowShiftedSurface hχ)).obj
          ((inverseImagePlus R (fstMap E P)).obj F))) := by
  set G : DPlus R (total E P) :=
    (cutClosedPlus R (closedRegion ψ)).obj ((inverseImagePlus R (forwardShiftMap E P)).obj F)
  obtain ⟨w, -, hw⟩ := exists_mem_microSupport_of_directImage_snd (V := E) (N := E × P)
    (isCompact_closedBall (0 : E) 2) G (fun n v hv => isZero_stalk_cutClosedPlus _ _ n fun hmem =>
      hv (closedRegion_subset (profile_le_one hχ hψ) hmem).1) (q := pairCovector x p ξ π') hq
  have hmap : linearMap (backwardCoord E P) ≫ fstMap E P = forwardShiftMap E P := rfl
  have hU : (belowShiftedSurface hχ).preimage (linearMap (backwardCoord E P)).hom.continuous =
      closedRegion ψ := by
    refine Closeds.ext (Set.ext fun v => ?_)
    show ‖v.1‖ ^ 2 - 1 - χ (v.2.2, v.2.1 + v.1 - v.1, v.1) ≤ 0 ↔ v ∈ closedRegion ψ
    rw [mem_closedRegion, hψ, add_sub_cancel_right]
    constructor <;> intro h <;> linarith
  let e : G ≅ (inverseImagePlus R (linearMap (backwardCoord E P))).obj
      ((cutClosedPlus R (belowShiftedSurface hχ)).obj
        ((inverseImagePlus R (fstMap E P)).obj F)) :=
    ((cutClosedPlus R (closedRegion ψ)).mapIso
        ((inverseImagePlusCompIso _ _ ≪≫ inverseImagePlusCongr hmap).app F).symm) ≪≫
      eqToIso (by rw [hU]; rfl) ≪≫
      ((cutClosedPlusPullbackIso (linearMap (backwardCoord E P))
        (belowShiftedSurface hχ)).app _).symm
  rw [microSupport_congr (DerivedCategory.Plus.ι.mapIso e)] at hw
  exact ⟨w, mem_microSupport_of_linearPullback (backwardCoord E P) _ hw⟩

omit hψ in
/-- A covector split along the pulled back covector and the conormal by the forward cut comes from
a transformed covector. -/
theorem exists_of_forward_decomposition {F : DPlus R (base E P)} (hF : IsAdmissibleObject F)
    {z w : E} {p : P} {ζ : E} {π' : P →L[ℝ] ℝ} (hne : ζ ≠ 0 ∨ π' ≠ 0)
    {L : E × P →L[ℝ] ℝ} (hL : L = 0 ∨ (⟨(z - w, p), L⟩ : Manifold.CotangentBundle 𝓘(ℝ, E × P)
      (E × P)) ∈ microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F))
    {a : ℝ} (ha : 0 ≤ a) (haρ : a = 0 ∨ profileEquation χ ((z - w, p), w) = 0)
    (heq : coordCovector (forwardCoord E P) ζ π' = L.comp (ContinuousLinearMap.fst ℝ (E × P) E) +
      a • fderiv ℝ (profileEquation χ) ((z - w, p), w)) :
    ∃ (x ξ : E) (π : P →L[ℝ] ℝ), ξ ≠ 0 ∧
      pairCovector x p ξ π ∈ microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F) ∧
      (z, ζ) = forward χ (p, x, ξ) ∧ π' = π + covariable χ (p, x, ξ) := by
  set x := z - w
  set ξ := (InnerProductSpace.toDual ℝ E).symm (L.comp (.inl ℝ E P))
  set π := L.comp (ContinuousLinearMap.inr ℝ E P)
  have hLapp : ∀ dx dp, L (dx, dp) = ⟪ξ, dx⟫ + π dp := fun dx dp => by
    simp [ξ, π, ← map_add]
  have hmem : L = 0 ∨ pairCovector x p ξ π ∈
      microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F) :=
    hL.imp_right fun h => (eq_pairCovector (⟨(x, p), L⟩ :
      Manifold.CotangentBundle 𝓘(ℝ, E × P) (E × P))) ▸ h
  have hadm : ξ = 0 → π = 0 := fun h0 => hmem.elim (fun h => by simp [π, h])
    fun h => hF x p π (h0 ▸ h)
  have hrel := hχ.forward_relation (p := p) (x := x) (w := w) (ξ := ξ) (ζ := ζ) (π := π)
    (π' := π') ha haρ hadm fun dw dz dp => by
      have h1 := DFunLike.congr_fun heq ((dz - dw, dp), dw)
      simp only [coordCovector, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        forwardCoord_symm_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coprod_apply, sub_add_cancel, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        hLapp] at h1
      exact h1.symm
  rcases hrel with ⟨h1, h2⟩ | ⟨hξ, hfw, hπ⟩
  · exact absurd h2 (hne.resolve_left fun h => h h1)
  refine ⟨x, ξ, π, hξ, hmem.resolve_left fun h => hξ (by simp [ξ, h]), ?_, hπ⟩
  rwa [sub_add_cancel] at hfw

omit hψ in
/-- A covector split along the pulled back covector and the conormal by the backward cut is
transformed to a covector of the object. -/
theorem exists_of_backward_decomposition {F : DPlus R (base E P)} (hF : IsAdmissibleObject F)
    {x w : E} {p : P} {ξ : E} {π' : P →L[ℝ] ℝ} (hne : ξ ≠ 0 ∨ π' ≠ 0)
    {L : E × P →L[ℝ] ℝ} (hL : L = 0 ∨ (⟨(x + w, p), L⟩ : Manifold.CotangentBundle 𝓘(ℝ, E × P)
      (E × P)) ∈ microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F))
    {a : ℝ} (ha : a ≤ 0) (haρ : a = 0 ∨ profileEquation χ ((x, p), w) = 0)
    (heq : ∀ (dz : E) (dp : P) (dw : E), coordCovector (backwardCoord E P) ξ π' ((dz, dp), dw) =
      L (dz, dp) + a * fderiv ℝ (profileEquation χ) ((x, p), w) ((dz - dw, dp), dw)) :
    ∃ π : P →L[ℝ] ℝ, ξ ≠ 0 ∧
      pairCovector (forward χ (p, x, ξ)).1 p (forward χ (p, x, ξ)).2 π ∈
        microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F) ∧
      π' = π - covariable χ (p, x, ξ) := by
  set ζ := (InnerProductSpace.toDual ℝ E).symm (L.comp (.inl ℝ E P))
  set π := L.comp (ContinuousLinearMap.inr ℝ E P)
  have hLapp : ∀ dx dp, L (dx, dp) = ⟪ζ, dx⟫ + π dp := fun dx dp => by
    simp [ζ, π, ← map_add]
  have hmem : L = 0 ∨ pairCovector (x + w) p ζ π ∈
      microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F) :=
    hL.imp_right fun h => (eq_pairCovector (⟨(x + w, p), L⟩ :
      Manifold.CotangentBundle 𝓘(ℝ, E × P) (E × P))) ▸ h
  have hadm : ζ = 0 → π = 0 := fun h0 => hmem.elim (fun h => by simp [π, h])
    fun h => hF (x + w) p π (h0 ▸ h)
  have hrel := hχ.backward_relation (p := p) (x := x) (w := w) (ξ := ξ) (ζ := ζ) (π := π)
    (π' := π') ha haρ hadm fun dw dx dp => by
      have h1 := heq (dx + dw) dp dw
      simp only [coordCovector, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        backwardCoord_symm_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coprod_apply, add_sub_cancel_right,
        InnerProductSpace.toDual_apply_apply, hLapp] at h1
      exact h1.symm
  rcases hrel with ⟨h1, h2⟩ | ⟨hξ, hfw, hπ⟩
  · exact absurd h2 (hne.resolve_left fun h => h h1)
  have hζ : ζ ≠ 0 := by
    rw [show ζ = (forward χ (p, x, ξ)).2 from congrArg Prod.snd hfw]
    exact hχ.forward_ne_zero hξ
  refine ⟨π, hξ, ?_, hπ⟩
  rw [← hfw]
  exact hmem.resolve_left fun h => hζ (by simp [ζ, h])

end MicrolocalSheaf.Transform
