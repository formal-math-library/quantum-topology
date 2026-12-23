/-
The class of the moving point of a closed surface is a multiple of the Euler class.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.PointClassValues
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.ClosedFibreValue
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.ClosedPointVanishing
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.DiscModel
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.Marking
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Proofs.CapSpaceMaps
import Canon.Lemmas.StableMappingClass.Recon.Euler.ComplexPoint
import Canon.Lemmas.StableMappingClass.Recon.Euler.Proofs.PushValue

/-!
# The class of the moving point

A degree two class of the moduli, pulled back by a modulus invariant under all conformal maps to
the bundle of the moving point of a capped surface, is a class of the group of the bundle.  Over
any push it comes from the fibre, so when it vanishes on the section and on the group of two
discs, and not on the fibre, it is a non-zero multiple of the Euler class.

## Main results

* `StableMappingClass.Recon.exists_marking_of_eC`: the group isomorphism of the models.
* `StableMappingClass.Recon.exists_groupClass_moduliMap_eq_smul_complexEuler`: the comparison.
* `StableMappingClass.Recon.exists_groupClass_cappedSpaceMap_eq_smul_complexEuler`: the case of
  the cotangent class of the curves with one mark.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord AlgebraicTopology
open StableMappingClass.Classifying
open FundamentalGroup (circleLoop fromPath)
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (SurfaceBundle pointedAct pointedGroup
  formGroup bundleEuler wordTwist)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] (κ : QuantumRep.Capping S X 1) {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  [PreconnectedSpace X] {o' : Manifold.Orientation (𝓡 2) X}
  (hκ : o.Preserves o' κ.map) (hne : (range κ.map)ᶜ.Nonempty) {p : X} (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map) {g : ℕ}

omit [CompactSpace X] in
/-- An isomorphism of the groups of the bundles with the values of the models is a marking of the
loops with the marking of the mapping classes. -/
theorem exists_marking_of_eC [PathConnectedSpace S] {c : C(Circle, S)} (hci : Injective c)
    (hcr : range c = (𝓡∂ 2).boundary S)
    (hκ1 : κ.disc 0 (Surface.circlePlane 1) = κ.map (c 1))
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    (δ : Path p (κ.map (c 1))) (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))))
    (hval : ∀ w φ, eC ⟨inclusionHom κ δ w, φ⟩ =
      ⟨PresentedGroup.mk {surfaceRelator g} (μ w), E φ⟩) :
    ∃ ν : FundamentalGroup X p ≃* surfaceGroup g, ∀ y φ, eC ⟨y, φ⟩ = ⟨ν y, E φ⟩ := by
  obtain ⟨ν, hν⟩ := exists_cappedMarking κ hci hcr hκ1 μ hμ δ
  refine ⟨ν, fun y φ => ?_⟩
  obtain ⟨v, hv⟩ := PresentedGroup.mk_surjective _ (ν y)
  obtain rfl : inclusionHom κ δ (μ.symm v) = y :=
    ν.injective (by rw [hν, μ.apply_symm_apply, hv])
  rw [hval, hν]

variable [PathConnectedSpace X] {Z : Type} [TopologicalSpace Z]
  {F : ∀ g : MetricField X, IsMetric g → X → Z}

/-- **A class of the moving point is a non-zero multiple of the Euler class**: pulled back from a
modulus invariant under all conformal maps, zero on the section and on the group of two discs,
not zero on the fibre. -/
theorem exists_groupClass_moduliMap_eq_smul_complexEuler (hX : Surface.IsOfType X g 0 0)
    (hg : 2 ≤ g) (hT : Closing.TwistKernel g)
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ)
    (hF : IsModulus κ o' id F)
    (hinv : ∀ {g g' : MetricField X} (hm : IsMetric g) (hm' : IsMetric g') (f : X ≃ₜ X),
      IsConformal o' o' g g' f → ∀ y, F g hm y = F g' hm' (f y))
    (hcont : ∀ {P : Type} [TopologicalSpace P] (g : P → MetricField X)
      (hm : ∀ p, IsMetric (g p)),
      (∀ x₀, ContinuousOn (fun w : P × Plane => metricInChart (g w.1) x₀ w.2)
        (univ ×ˢ (extChartAt (𝓡 2) x₀).target)) →
      ∀ c : C(P, X), Continuous fun p => F (g p) (hm p) (c p))
    (η : ComplexCohomology Z) (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (ν : FundamentalGroup X p ≃* surfaceGroup g)
    (eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))))
    (heC : ∀ y φ, eC ⟨y, φ⟩ = ⟨ν y, E φ⟩)
    {fC : (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶
      barSSet (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup}
    (hfC : (cappedPoint κ hg₀ hκ hne hp hcap).lifted.freeQuotient.IsClassifying fC)
    (hbij : ∀ n, Bijective (cohomologyMap ℂ (fC ≫ barMap eC.toMonoidHom) n))
    {fQ : metricOrbits o κ hg₀ ⟶ barSSet (wordStabilizer g)}
    (hfQ : Injective (cohomologyMap ℂ fQ 2))
    (hs : ∀ a, cohomologyMap ℂ ((cappedPoint κ hg₀ hκ hne hp hcap).baseSection ≫
        fC ≫ barMap eC.toMonoidHom) 2 a =
      cohomologyMap ℂ (fQ ≫ barMap SemidirectProduct.inr) 2 a)
    (hsec : cohomologyMap ℂ ((cappedPoint κ hg₀ hκ hne hp hcap).baseSection ≫
        moduliMap κ hg₀ hκ hne (cappedPoint κ hg₀ hκ hne hp hcap) (fun _ _ _ _ => rfl) hF) 2
      (simplicialClass 2 η) = 0)
    {D : SSet.{0}} {fD : D ⟶ barSSet (formGroup g)}
    (hfD : Injective (cohomologyMap ℂ fD 2))
    {d : D ⟶ (cappedPoint κ hg₀ hκ hne hp hcap).total}
    (hd : ∀ a, cohomologyMap ℂ (d ≫ fC ≫ barMap eC.toMonoidHom) 2 a =
      cohomologyMap ℂ (fD ≫ barMap (discBundle g)) 2 a)
    (hdisc : cohomologyMap ℂ (d ≫
        moduliMap κ hg₀ hκ hne (cappedPoint κ hg₀ hκ hne hp hcap) (fun _ _ _ _ => rfl) hF) 2
      (simplicialClass 2 η) = 0)
    {Y : SSet.{0}} {fY : Y ⟶ barSSet (surfaceGroup g)}
    {i : Y ⟶ (cappedPoint κ hg₀ hκ hne hp hcap).total}
    (hi : ∀ a, cohomologyMap ℂ (i ≫ fC ≫ barMap eC.toMonoidHom) 2 a =
      cohomologyMap ℂ (fY ≫ barMap SemidirectProduct.inl) 2 a)
    (hfibre : cohomologyMap ℂ (i ≫
        moduliMap κ hg₀ hκ hne (cappedPoint κ hg₀ hκ hne hp hcap) (fun _ _ _ _ => rfl) hF) 2
      (simplicialClass 2 η) ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ groupClass hbij (moduliMap κ hg₀ hκ hne
        (cappedPoint κ hg₀ hκ hne hp hcap) (fun _ _ _ _ => rfl) hF) 2 η =
      c • complexClass (bundleEuler hT ψ (Kappa.closedAction (MonoidHom.id _))) := by
  obtain ⟨θ, a, hθ, ξ, hξ, hpush⟩ := exists_map_pushBundle_groupClass κ hg₀ hκ hne hp hcap hinv
    hcont hF hX hg ν E eC
    (MonoidHom.ext fun φ => (heC _ φ).trans (SemidirectProduct.ext (map_one ν) rfl))
    (MonoidHom.ext fun y => (heC y _).trans (SemidirectProduct.ext rfl (map_one E)))
    hfC hbij η
  let gT := moduliMap κ hg₀ hκ hne (cappedPoint κ hg₀ hκ hne hp hcap) (fun _ _ _ _ => rfl) hF
  refine exists_eq_smul_complexEuler hg hT (twistKernel (by omega)) hψ _ ?_ ?_ ?_ hθ ξ hξ hpush
  · exact map_groupClass_eq_zero hbij gT hs hfQ hsec
  · exact map_groupClass_eq_zero hbij gT hd hfD hdisc
  · exact map_groupClass_ne_zero hbij gT hi hfibre

/-- **The cotangent class of the curves with one mark on the bundle of the moving point is a
non-zero multiple of the Euler class**, on models of the bundles of a capped surface with one
disc as in `exists_models`, by homeomorphisms with the spaces of stable curves that commute with
relabelling, forgetting and both gluings. -/
theorem exists_groupClass_cappedSpaceMap_eq_smul_complexEuler [PathConnectedSpace S]
    {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    (hPG : PsiGluingFacts M) (hFF : ForgetFacts M)
    (hB : GluingBaseChange M) {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (τ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel τ x) = Moduli.relabelMap g τ (e g n x))
    (hfor : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      e g n (M.forget h x) = Moduli.forgetClass h (e g (n + 1) x))
    (hgs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      e g n (M.glueSep h h' (x, y)) =
        Moduli.glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
    (hgn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      e g n (M.glueNonsep h x) = Moduli.glueNonsepMap h (e g' (n + 2) x))
    (hX : Surface.IsOfType X g 0 0) (hgen : Surface.genus X = g) (hg : 2 ≤ g)
    (hS : Surface.IsOfType S g 1 0) {c : C(Circle, S)} (hci : Injective c)
    (hcr : range c = (𝓡∂ 2).boundary S)
    (hκ1 : κ.disc 0 (Surface.circlePlane 1) = κ.map (c 1))
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    (hx₀ : c 1 ∈ (𝓡∂ 2).boundary S) (δ : Path p (κ.map (c 1)))
    (hδ : ∀ t, δ t ∈ closure (range κ.map)ᶜ) {marks : ℕ → X} (hmarks : Injective marks)
    {Y₁ : Type} [TopologicalSpace Y₁] (a₁ : Y₁ ≃ₜ M.space g 1) (hT : Closing.TwistKernel g)
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx₀ μ φ)
    (eC : (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup ≃*
      SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer g))))
    (hval : ∀ w φ, eC ⟨inclusionHom κ δ w, φ⟩ =
      ⟨PresentedGroup.mk {surfaceRelator g} (μ w), E φ⟩)
    {fQ : metricOrbits o κ hg₀ ⟶ barSSet (Surface.Mod o (∅ : Set S))}
    (hfQ : (metricAction κ hg₀ hκ hne).freeQuotient.IsClassifying fQ)
    (hbQ : Injective (cohomologyMap ℂ (fQ ≫ barMap E.toMonoidHom) 2))
    {fC : (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶
      barSSet (cappedPoint κ hg₀ hκ hne hp hcap).bundleGroup}
    (hfC : (cappedPoint κ hg₀ hκ hne hp hcap).lifted.freeQuotient.IsClassifying fC)
    (hbij : ∀ n, Bijective (cohomologyMap ℂ (fC ≫ barMap eC.toMonoidHom) n)) :
    ∃ t : ℂ, t ≠ 0 ∧ groupClass hbij (cappedSpaceMap e κ hg₀ hκ hne hp hcap hgen hg a₁) 2
        (cohomologyRingTransport ℂ (a₁ : C(Y₁, M.space g 1)) (M.psiClass (0 : Fin 1))) =
      t • complexClass (bundleEuler hT ψ (Kappa.closedAction (MonoidHom.id _))) := by
  obtain ⟨ν, heC⟩ := exists_marking_of_eC κ hg₀ hκ hne hp hcap hci hcr hκ1 μ hμ δ E eC hval
  obtain ⟨S₂, _, _, _, _, _, o₂, Φ, κ₂, hmap, hκ₂, hne₂, d, fD, hd, hfD, hdsq⟩ :=
    exists_twoDiscs_model κ hg₀ hκ hne hp hcap hg hS hci hcr μ hμ hx₀ δ hδ E ℂ hE hval hfC
  obtain ⟨fY, hfY⟩ := (PathCover.action p).freeQuotient.exists_isClassifying
  have hCs : eC.toMonoidHom.comp SemidirectProduct.inr =
      SemidirectProduct.inr.comp E.toMonoidHom :=
    MonoidHom.ext fun φ => (heC _ φ).trans (SemidirectProduct.ext (map_one ν) rfl)
  have hCl : eC.toMonoidHom.comp SemidirectProduct.inl =
      SemidirectProduct.inl.comp ν.toMonoidHom :=
    MonoidHom.ext fun y => (heC y _).trans (SemidirectProduct.ext rfl (map_one E))
  let v : (metricClass g₀).toSSet _⦋0⦌ := ⟨fun x _ => g₀ x, hg₀ _, fun _ _ => rfl⟩
  exact exists_groupClass_moduliMap_eq_smul_complexEuler κ hg₀ hκ hne hp hcap hX hg hT hψ
    (isModulus_onePoint κ hgen (by omega : 3 ≤ 2 * g + 1) (fun _ _ => mem_univ _)
      (copyClass e a₁))
    (fun _ _ f hf _ => congrArg (copyClass e a₁)
      (Subtype.ext (hf.mk_structCurve_eq fun i => by fin_cases i; rfl)))
    (fun _ hm hc σ => (copyClass e a₁).continuous.comp
      ((continuous_mk_structCurve o' hc hm hgen (m := fun p => ![σ p]) (by fun_prop)
        (fun _ => injective_of_subsingleton _) (by omega : 3 ≤ 2 * g + 1)).subtype_mk _))
    _ E ν eC heC hfC hbij hbQ
    (DFunLike.congr_fun (cohomologyMap_model_natural hCs.symm
      ((cappedPoint κ hg₀ hκ hne hp hcap).nonempty_homotopy_baseSection hfC hfQ) 2))
    (cohomologyMap_baseSection_cappedSpaceMap_eq_zero κ hg₀ hκ hne hp hcap hM hr hgs hgn hgen hg
      a₁ δ hδ)
    (hfD 2).injective (DFunLike.congr_fun (hdsq 2))
    (cohomologyMap_centreSection_cappedSpaceMap_eq_zero Φ κ κ₂ hmap hg₀ hκ hne hκ₂ hne₂ hp hcap
      hM hr hgs hgn hgen hg a₁ d hd)
    (DFunLike.congr_fun (cohomologyMap_model_natural hCl.symm
      ((cappedPoint κ hg₀ hκ hne hp hcap).nonempty_homotopy_fibre v hfY hfC) 2))
    (cohomologyMap_fibreInclusion_cappedSpaceMap_ne_zero κ hg₀ hκ hne hp hcap hM hPG hFF hB hg
      hgen hmarks e hr hfor a₁ v)

end StableMappingClass.Recon
