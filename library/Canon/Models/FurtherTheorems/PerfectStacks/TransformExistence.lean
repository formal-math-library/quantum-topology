import Canon.Lemmas.FurtherTheory.IntegralTransform.Formula
import Canon.Lemmas.FurtherTheory.LeftTensored.LocallyCoCartesian
import Canon.Lemmas.FurtherTheory.LeftTensored.SelfTensored
import Canon.Lemmas.InfinityCat.LinearTransform.Families
import Canon.Models.FurtherTheorems.PerfectStacks.PerfectModule

/-!
# Existence of integral transforms between perfect complexes

A linear functor of quasi-coherent sheaves that keeps perfect complexes restricts to an exact linear
functor of perfect complexes.  So the integral transform of quasi-coherent sheaves restricts to one
of perfect complexes, if its values at perfect complexes and perfect kernels are perfect.

## Main results

* `FurtherTheorems.PerfectStacks.exists_isLinearFunctor_restricted`: restriction of one functor.
* `FurtherTheorems.PerfectStacks.exists_isRestrictedFamily_perfKernels`: restriction of transforms.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet Opposite
open InfinityCat DerivedGeometry DerivedGeometry.Prestack
open FurtherTheory.IntegralTransform (underlyingFunctor underlyingFunctor_ι)

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X X' Y : Prestack k} {f : X ⟶ Y} {g : X' ⟶ Y}

/-- An edge of the module of perfect complexes is coCartesian exactly if it is so among sheaves. -/
theorem isCoCartesianEdge_moduleInclusion_iff {S : perfModule f ⟶ qcModule f}
    (hS : IsModuleInclusion f S) (e : (perfModule f) _⦋1⦌) :
    IsCoCartesianEdge (qcActing f ≫ associativeMonoidal (qcProj Y)) (S.app _ e) ↔
      IsCoCartesianEdge (perfActing f ≫ associativeMonoidal (perfProj Y)) e := by
  rw [(isMonoidalFunctor_qcMonoidalPullback
      (isCoCartesianFamily_simplicialModuleFamilyProj k) f).isCoCartesianEdge_module_iff
      (FurtherTheory.SimplicialModules.isDeltaMonoidal_qc _).isCoCartesianFibration
      (FurtherTheory.SimplicialModules.isDeltaMonoidal_qc _).isCoCartesianFibration,
    (isMonoidalFunctor_perfMonoidalPullback f).isCoCartesianEdge_module_iff
      (isDeltaMonoidal_perf _).isCoCartesianFibration
      (isDeltaMonoidal_perf _).isCoCartesianFibration,
    ← isCoCartesianEdge_perfInclusion_iff, ← isCoCartesianEdge_perfInclusion_iff]
  have h₁ := congrArg (fun φ => φ.app (op ⦋1⦌) e) hS.1
  have h₂ := congrArg (fun φ => φ.app (op ⦋1⦌) e) (isModuleInclusion_source hS)
  exact iff_of_eq (congrArg₂ (fun a b => IsCoCartesianEdge _ a ∧ IsCoCartesianEdge _ b) h₁ h₂)

/-- A full inclusion reflects colimit cocones that a composite with it preserves. -/
theorem mapsToColimit_of_comp_isFullInclusion {A B C K : SSet.{u}} {F : A ⟶ B} {i : B ⟶ C}
    (hi : IsFullInclusion i) {p : K ⟶ A} {c : (coconeSpace p) _⦋0⦌} (h : MapsToColimit (F ≫ i) c) :
    MapsToColimit F c := by
  rw [mapsToColimit_iff]
  refine hi.isColimitCocone_of_map ?_
  rw [MapsToColimit, ← Category.assoc] at h
  obtain ⟨c', ha, hl, hc'⟩ := h
  have e : c' = (coconeSpaceMap i (p ≫ F)).app _ ((coconeSpaceMap F p).app _ c) := by
    refine coconeSpace_vertex_ext (hl.trans ?_) (ha.trans ?_)
    · rw [coconeLegs_coconeSpaceMap, coconeLegs_coconeSpaceMap, Functor.map_comp, Functor.map_comp]
      rfl
    · rw [coconeApex_coconeSpaceMap, coconeApex_coconeSpaceMap]
      rfl
  exact e ▸ hc'

/-- A linear functor of sheaves that keeps perfect complexes restricts to a linear functor of
these, and the restriction is right exact if the functor is. -/
theorem exists_isLinearFunctor_restricted {S : perfModule f ⟶ qcModule f}
    {R : perfModule g ⟶ qcModule g} (hS : IsModuleInclusion f S) (hR : IsModuleInclusion g R)
    {F : qcModule f ⟶ qcModule g}
    (hF : IsLinearFunctor (associativeMonoidal (qcProj Y)) (qcActing f) (qcActing g) F)
    (hc : SSet.IsRightExact hF.underlying) {G : perfModule f ⟶ perfModule g} (h : G ≫ R = S ≫ F) :
    ∃ hG : IsLinearFunctor (associativeMonoidal (perfProj Y)) (perfActing f)
      (perfActing g) G, SSet.IsRightExact hG.underlying := by
  have hG : IsLinearFunctor (associativeMonoidal (perfProj Y)) (perfActing f)
      (perfActing g) G := by
    refine ⟨?_, fun e he => ?_⟩
    · rw [← cancel_mono (perfInclusion Y), Category.assoc, ← hR.1, reassoc_of% h, hF.1,
        hS.1]
    · rw [← isCoCartesianEdge_moduleInclusion_iff hR, ← NatTrans.comp_app_apply, h,
        NatTrans.comp_app_apply]
      exact hF.2 _ ((isCoCartesianEdge_moduleInclusion_iff hS e).2 he)
  refine ⟨hG, fun K _ p c hc' => mapsToColimit_of_comp_isFullInclusion
    (isFullInclusion_underlyingInclusion hR) ?_⟩
  have e : hG.underlying ≫ underlyingInclusion hR = underlyingInclusion hS ≫ hF.underlying := by
    have hGι : hG.underlying ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ G := rfl
    have hFι : hF.underlying ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ F := rfl
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, underlyingInclusion_ι, hFι,
      reassoc_of% hGι, reassoc_of% underlyingInclusion_ι hS, h]
  rw [e]
  exact (isRightExact_underlyingInclusion hS K p c hc').comp fun c' hc' => hc K _ c' hc'

/-- A linear functor of sheaves with perfect values at perfect complexes takes every object of the
module of perfect complexes to one with perfect entries. -/
theorem exists_perfInclusion_of_isLinearFunctor {S : perfModule f ⟶ qcModule f}
    (hS : IsModuleInclusion f S) {F : qcModule f ⟶ qcModule g}
    (hF : IsLinearFunctor (associativeMonoidal (qcProj Y)) (qcActing f) (qcActing g) F)
    (h : ∀ m, IsDualisable (qcProj X') ((hF.underlying ≫ qcSheaf g).app (op ⦋0⦌)
      ((underlyingInclusion hS).app _ m))) (m : (perfModule f) _⦋0⦌) :
    (∃ a, (perfInclusion Y).app _ a = (qcActing g).app _ ((S ≫ F).app _ m)) ∧
      ∃ b, (perfInclusion X').app _ b = (qcSource g).app _ ((S ≫ F).app _ m) := by
  have ha : ∀ {Δ} m, (perfInclusion Y).app Δ ((perfActing f).app Δ m) =
      (qcActing g).app Δ ((S ≫ F).app Δ m) := fun {Δ} m =>
    congrArg (fun φ => φ.app Δ m) (hS.1.symm.trans
      ((congrArg (S ≫ ·) hF.1.symm).trans (Category.assoc _ _ _).symm))
  refine ⟨⟨_, ha m⟩, ?_⟩
  obtain ⟨N, hN⟩ := FurtherTheory.LeftTensored.exists_eq_pt
    ((perfActing f ≫ associativeMonoidal (perfProj Y)).app _ m)
  obtain ⟨l, hl₁, hl, hlc⟩ := (FurtherTheory.LeftTensored.isLeftTensored_leftModuleOfFunctor
    (isDeltaMonoidal_perf _) (isDeltaMonoidal_perf X)
    (isMonoidalFunctor_perfMonoidalPullback f)).isCoCartesianFibration.2 m
      (NDelta.lastVertexEdge N).edge ((NDelta.lastVertexEdge N).src_eq.trans hN.symm)
  have hFb : (S ≫ F) ≫ qcActing g ≫ associativeMonoidal (qcProj Y) =
      perfActing f ≫ associativeMonoidal (perfProj Y) := by
    rw [Category.assoc, reassoc_of% hF.1, isModuleInclusion_proj hS]
  refine exists_perfInclusion_source ⟨_, ha m⟩ ((SSet.Edge.mk l hl₁ rfl).map (S ≫ F))
    ((congrArg (fun φ => φ.app (op ⦋1⦌) l) hFb).trans hl)
    (hF.2 _ ((isCoCartesianEdge_moduleInclusion_iff hS l).2 hlc)) ?_
  let y : (perfUnderlying f) _⦋0⦌ := ⟨(perfModule f).δ 0 l, (vertex_mem_fibre_iff _ _ _).2
    ((δ_naturality_apply _ 0 l).trans ((congrArg _ hl).trans (NDelta.lastVertexEdge N).tgt_eq))⟩
  exact (isDualisable_qcSheaf_iff (f := g) (a := hF.underlying.app _
    ((underlyingInclusion hS).app _ y))).1 (h y)

/-- The inclusion of perfect kernels in kernels. -/
noncomputable abbrev perfKernels (f : X ⟶ Y) (g : X' ⟶ Y) :
    (deltaUnderlying 1 (associativeMonoidal
      (perfProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
    (deltaUnderlying 1 (associativeMonoidal
      (qcProj (fibreProduct f g))) : SSet.{u + 1}) :=
  fibreMap (perfInclusion _) (perfInclusion_proj _) (NDelta.corolla 1)

/-- A family of exact linear functors of perfect complexes is a map to the infinity-category of
these. -/
theorem exists_hom_perfFunctors {T : SSet.{u + 1}} (G : perfModule f ⊗ T ⟶ perfModule g)
    (hG : G ≫ perfActing g = fst _ _ ≫ perfActing f)
    (hv : ∀ t : T _⦋0⦌, ∃ h : IsLinearFunctor (associativeMonoidal (perfProj Y))
      (perfActing f) (perfActing g) (lift (𝟙 _) (SSet.const t) ≫ G),
        SSet.IsRightExact h.underlying) :
    ∃ Ψ : T ⟶ (perfFunctors f g : SSet.{u + 1}),
      MonoidalClosed.uncurry (Ψ ≫ (perfFunctors f g).ι) = G :=
  exists_hom_linearFunctorsOn (p := associativeMonoidal (perfProj Y))
    (P := fun F => ∃ h : IsLinearFunctor (associativeMonoidal (perfProj Y)) (perfActing f)
      (perfActing g) F, ∀ K ∈ ({K | K.Finite} : Set SSet.{u + 1}), ∀ (p : K ⟶ perfUnderlying f)
        (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c → MapsToColimit h.underlying c)
    G hG fun t => ⟨(hv t).1, (hv t).1, fun K hK p c h => @(hv t).2 K hK p c h⟩

/-- **Restriction of families.**  A family of linear functors of quasi-coherent sheaves that
preserve small colimits and keep perfect complexes restricts to a family of exact linear functors of
perfect complexes. -/
theorem exists_isRestrictedFamily {T : SSet.{u + 1}} (Φ : T ⟶ (cocontinuousLinearFunctors.{u}
      (associativeMonoidal (qcProj Y)) (qcActing f) (qcActing g) : SSet.{u + 1}))
    {S : perfModule f ⟶ qcModule f} {R : perfModule g ⟶ qcModule g} (hS : IsModuleInclusion f S)
    (hR : IsModuleInclusion g R)
    (h : ∀ m t, IsDualisable (qcProj X') ((underlyingFunctor Φ ≫ qcSheaf g).app (op ⦋0⦌)
      ((underlyingInclusion hS).app _ m, t))) :
    ∃ Ψ : T ⟶ (perfFunctors f g : SSet.{u + 1}), IntegralKernel.IsRestrictedFamily S R Φ Ψ := by
  let ev := MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _)
  have hev : ev ≫ qcActing g = fst _ _ ≫ qcActing f :=
    uncurry_sections_comp (Φ ≫ Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  have hF : ∀ t, ∃ hl : IsLinearFunctor (associativeMonoidal (qcProj Y)) (qcActing f)
      (qcActing g) (lift (𝟙 _) (SSet.const t) ≫ ev),
        SSet.PreservesSmallColimits.{u} hl.underlying := fun t => by
    have h := (vertex_mem_fullSubcomplex_iff _).1 (Φ.app _ t).2.2
    have e := homVertexEquiv_symm_family (Φ ≫ Subcomplex.ι _) t
    exact e ▸ h
  have hSt : ∀ t : T _⦋0⦌, lift (𝟙 _) (SSet.const t) ≫ S ▷ _ ≫ ev =
      S ≫ lift (𝟙 _) (SSet.const t) ≫ ev := fun t => by
    rw [lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const]
  obtain ⟨G, hG⟩ := exists_lift_of_isModuleInclusion hR (S ▷ _ ≫ ev) fun z => by
    obtain ⟨m, t⟩ := z
    obtain ⟨hl, -⟩ := hF t
    have hm : ∀ m, (lift (𝟙 _) (SSet.const t) ≫ ev).app (op ⦋0⦌) m = ev.app _ (m, t) := fun m =>
      congrArg (ev.app (op ⦋0⦌)) (Prod.ext rfl
        (InfinityCat.const_app_vertex (X := qcModule f) t m))
    refine hm (S.app _ m) ▸ exists_perfInclusion_of_isLinearFunctor hS hl (fun a => ?_) m
    exact (congrArg (IsDualisable (qcProj X')) (congrArg ((qcSheaf g).app (op ⦋0⦌))
      (Subtype.ext ((congrArg (fun φ => φ.app (op ⦋0⦌) ((underlyingInclusion hS).app _ a, t))
        (underlyingFunctor_ι Φ)).trans (hm _).symm)))).mp (h a t)
  have hGa : G ≫ perfActing g = fst _ _ ≫ perfActing f := by
    rw [← cancel_mono (perfInclusion Y), Category.assoc, Category.assoc, ← hR.1,
      reassoc_of% hG, hev, whiskerRight_fst_assoc, hS.1]
  obtain ⟨Ψ, hΨ⟩ := exists_hom_perfFunctors G hGa fun t => by
    obtain ⟨hl, hc⟩ := hF t
    exact exists_isLinearFunctor_restricted hS hR hl
      (fun K _ p c h => hc K (fun _ => inferInstance) p c h) (by rw [Category.assoc, hG, hSt])
  refine ⟨Ψ, MonoidalClosed.uncurry_injective ?_⟩
  rw [← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_natural_right, hΨ,
    MonoidalClosed.uncurry_pre_app]
  exact hG

/-- A restricted family is unique. -/
theorem isRestrictedFamily_unique {T : SSet.{u + 1}} {Φ : T ⟶ (cocontinuousLinearFunctors.{u}
      (associativeMonoidal (qcProj Y)) (qcActing f) (qcActing g) : SSet.{u + 1})}
    {S : perfModule f ⟶ qcModule f} {R : perfModule g ⟶ qcModule g} (hR : IsModuleInclusion g R)
    {Ψ Ψ' : T ⟶ (perfFunctors f g : SSet.{u + 1})} (h : IntegralKernel.IsRestrictedFamily S R Φ Ψ)
    (h' : IntegralKernel.IsRestrictedFamily S R Φ Ψ') : Ψ = Ψ' := by
  have := mono_of_isModuleInclusion hR
  refine (cancel_mono (perfFunctors f g).ι).1 (MonoidalClosed.uncurry_injective ?_)
  rw [← cancel_mono R, ← MonoidalClosed.uncurry_natural_right,
    ← MonoidalClosed.uncurry_natural_right]
  exact congrArg MonoidalClosed.uncurry
    ((Category.assoc _ _ _).trans ((h.trans h'.symm).trans (Category.assoc _ _ _).symm))

/-- **Restriction of transforms**: a family of linear functors over all kernels restricts to perfect
complexes if its functors have perfect values at perfect complexes and perfect kernels. -/
theorem exists_isRestrictedFamily_perfKernels
    {Φ : integralKernels f g ⟶ (IntegralKernel.linearQC f g : SSet.{u + 1})}
    {S : perfModule f ⟶ qcModule f} (hS : IsModuleInclusion f S)
    (h : ∀ m K, IsDualisable (qcProj X') ((underlyingFunctor Φ ≫ qcSheaf g).app (op ⦋0⦌)
      ((underlyingInclusion hS).app _ m, (perfKernels f g).app _ K))) :
    ∃ (R : _) (Ψ : _ ⟶ (perfFunctors f g : SSet.{u + 1})), IsModuleInclusion g R ∧
      IntegralKernel.IsRestrictedFamily S R (perfKernels f g ≫ Φ) Ψ := by
  obtain ⟨R, hR⟩ := exists_isModuleInclusion g
  have e : underlyingFunctor (perfKernels f g ≫ Φ) = _ ◁ perfKernels f g ≫ underlyingFunctor Φ :=
    (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).trans
      (MonoidalClosed.uncurry_natural_left _ _)
  obtain ⟨Ψ, hΨ⟩ := exists_isRestrictedFamily (perfKernels f g ≫ Φ) hS hR fun m K => e ▸ h m K
  exact ⟨R, Ψ, hR, hΨ⟩

end FurtherTheorems.PerfectStacks
