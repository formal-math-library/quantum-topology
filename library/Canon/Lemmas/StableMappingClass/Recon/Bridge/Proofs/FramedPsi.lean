/-
The class `ψ` of one point on framed curves and on smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.SpaceMaps
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmallCopy
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Proofs.CapPath
import Canon.Lemmas.StableMappingClass.Recon.Euler.Proofs.FreeRestriction
import Canon.Lemmas.StableMappingClass.Recon.Gysin.SmoothTransport
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Beta

/-!
# The class `ψ` of one point on framed and on smooth curves

Over families of metrics of a capped surface the centre of the cap, framed by the first vector of
the disc, gives framed curves, and the centre can be pushed inside the cap.  So `ψ` vanishes on
the orbits of the families, hence on framed curves with one point when their classes of degree two
are detected on the orbits.  The bundle of the capped surface maps to smooth curves with one
point, so `ψ` is not zero on these when its class of the group is a non-zero multiple of the
Euler class.

## Main results

* `StableMappingClass.Recon.SmoothModel.map_framedProj_smoothPsi_eq_zero`.
* `StableMappingClass.Recon.smoothPsi_ne_zero`.
-/

open CategoryTheory Opposite Set Filter Topology Function Metric HigherBord AlgebraicTopology
open ModuliIntersectionData StableMappingClass.Classifying StableMappingClass.Moduli
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa
open scoped Manifold ContDiff Simplicial unitInterval

noncomputable section

namespace StableMappingClass.Recon

/-- A class of one degree on the singular simplicial set is the class of its sum. -/
theorem simplicialClass_of {Y : Type} [TopologicalSpace Y] (n : ℕ)
    (x : singularCohomologyB ℂ Y ℂ n) :
    simplicialClass n (ComplexCohomology.of n x) = simplicialClassOfDegree n x :=
  congrArg (simplicialClassOfDegree n) (DirectSum.component.lof_self ℂ n x)

variable {M : ModuliIntersectionData.{1}}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] {κ : QuantumRep.Capping S X 1}
  {o' : Manifold.Orientation (𝓡 2) X} {G : ℕ} {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map)

/-- **`ψ` vanishes on framed curves with one point** when their classes of degree two are
detected on the orbits of families of metrics of a capped surface. -/
theorem SmoothModel.map_framedProj_smoothPsi_eq_zero (E : SmoothModel M)
    (hM : M.IsDeligneMumford)
    (hr : ∀ (g n : ℕ) (τ : Equiv.Perm (Fin n)) (x : M.space g n),
      E.equiv g n (M.relabel τ x) = relabelMap g τ (E.equiv g n x))
    (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      E.equiv g n (M.glueSep h h' (x, y)) =
        glueSepMap h h' (E.equiv g₁ (n₁ + 1) x, E.equiv g₂ (n₂ + 1) y))
    (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      E.equiv g n (M.glueNonsep h x) = glueNonsepMap h (E.equiv g' (n + 2) x))
    (hgen : Surface.genus X = G) (hst : 3 ≤ 2 * G + 1)
    (hc₁ : Continuous (FramedModuli.forget (g := G) (n := 1)))
    {Y : Type} [TopologicalSpace Y] (e : FramedModuli G 1 ≃ₜ Y)
    (hcont : ∀ (l : ℕ) (g : X → ExtSimplex l → PlaneForm) (hg : (metricClass g₀).good l g),
      Continuous (orbitPoint κ o' hgen hst hg))
    (hinj : Function.Injective fun x : singularCohomologyB ℂ Y ℂ 2 => cohomologyMap ℂ
      (orbitsToSing κ hg₀ hκ hgen hst (e : C(FramedModuli G 1, Y)) hcont) 2
        (simplicialClassOfDegree 2 x)) :
    singularCohomologyB.map ℂ ℂ 2 (E.framedProj hc₁) (smoothPsi M G 1 0) = 0 := by
  obtain ⟨Z, iZ, -, -, a, -⟩ := exists_smallCopy hM (g := G) (n := 1) (by omega) (by omega)
  obtain ⟨B, -⟩ := exists_threePointedSphere
  let pt : M.space 0 3 := (E.equiv 0 3).symm (StableNodalCurve.Moduli.mk B)
  set v : Plane := Surface.circlePlane 1
  have hv : ‖v‖ = 1 := Surface.norm_circlePlane 1
  have hin : ∀ t : I, ‖((t : ℝ) / 2) • v‖ < 1 := fun t => by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.1])]
    linarith [t.2.2]
  have hoff : ∀ z : Plane, ‖z‖ < 1 → κ.disc 0 z ∉ range κ.map := fun z hz ⟨y, hy⟩ =>
    hz.not_ge (κ.one_le_norm_of_eq hy)
  have hne : (range κ.map)ᶜ.Nonempty := ⟨_, capMark_notMem_range κ 0⟩
  let γ : C(PUnit × I, X) := ⟨fun q => κ.disc 0 (((q.2 : ℝ) / 2) • v),
    (κ.contMDiff_disc 0).continuous.comp
      (((continuous_subtype_val.comp continuous_snd).div_const 2).smul continuous_const)⟩
  have hq : IsEquivariantPath κ (fun _ : PUnit => hne.some) (fun _ => capMark κ) (0 : Fin (0 + 1))
      γ :=
    { start := fun _ => by simp [γ, capMark]
      finish := fun _ ⟨j, hj⟩ => by
        have hz : ((1 : ℝ) / 2) • v = 0 := κ.injective_disc 0 (show κ.disc 0 (((1 : ℝ) / 2) • v) =
          κ.disc 0 0 from hj.symm.trans (congrArg (capMark κ) (Fin.eq_zero j)))
        exact norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
          ((smul_eq_zero.1 hz).resolve_left (by norm_num))
      continuous_marks := continuous_const
      injective_marks := fun _ => injective_capMark κ
      marks_eq := fun f hf _ _ _ j => hf _ (capMark_notMem_range κ j)
      path_eq := fun f hf _ _ _ t => hf _ (hoff _ (hin t)) }
  let j : C((univ : Set (StableNodalCurve.Moduli G (0 + 1))), Z) :=
    (a.symm : C(M.space G 1, Z)).comp
      (((E.equiv G 1).symm : C(StableNodalCurve.Moduli G 1, M.space G 1)).comp
        ⟨Subtype.val, continuous_subtype_val⟩)
  have hW : ∀ C : StableNodalCurve G (0 + 1), C.nodes = 0 →
      StableNodalCurve.Moduli.mk C ∈ (univ : Set (StableNodalCurve.Moduli G (0 + 1))) :=
    fun _ _ => mem_univ _
  have hG := isModulus_fixedMarks κ (o' := o') (fun _ : PUnit => hne.some) (injective_capMark κ)
    (capMark_notMem_range κ) hgen hst hW j
  have h0 := cohomologyMap_orbitModuliMap_psiClass_eq_zero κ hg₀ hκ hne hgen hst hW j hM hq
    (a := (a : C(Z, M.space G (0 + 1)))) hr hs hn
    (fun x => a.apply_symm_apply _) pt hG
  let F : C(Y, Z) := (a.symm : C(M.space G 1, Z)).comp
    (((smoothInclusion M G 1).comp (E.framedProj hc₁)).comp (e.symm : C(Y, FramedModuli G 1)))
  have hβ : orbitsToSing κ hg₀ hκ hgen hst (e : C(FramedModuli G 1, Y)) hcont ≫
      TopCat.toSSet.map (TopCat.ofHom F) = orbitModuliMap κ hg₀ hκ hne hG := by
    ext d z
    induction z using Quotient.inductionOn with
    | h z =>
      refine congrArg ((TopCat.of Z).toSSetObjEquiv d).symm
        (show F.comp (((e : C(FramedModuli G 1, Y)).comp
            ⟨orbitPoint κ o' hgen hst z.2, hcont _ z.1 z.2⟩).comp
              (HigherCat.stdSimplexIncl d.unop.len)) =
          moduliSimplex κ hG z (.const _ PUnit.unit) from ContinuousMap.ext fun s => ?_)
      refine congrArg a.symm (congrArg (fun b => (E.equiv G 1).symm (FramedModuli.forget b))
        (e.symm_apply_apply _) |>.trans ?_)
      rfl
  refine (bijective_cohomologyTransport (e.symm : Y ≃ₜ FramedModuli G 1) 2).injective
    (hinj ?_)
  show cohomologyMap ℂ _ 2 (simplicialClassOfDegree 2 (cohomologyTransport ℂ
      (e.symm : C(Y, FramedModuli G 1)) 2 _)) =
    cohomologyMap ℂ _ 2 (simplicialClassOfDegree 2 (cohomologyTransport ℂ
      (e.symm : C(Y, FramedModuli G 1)) 2 0))
  rw [map_zero, map_zero, map_zero, smoothPsi, ← cohomologyTransport_eq_map,
    ← cohomologyTransport_eq_map, cohomologyTransport_cohomologyTransport,
    cohomologyTransport_cohomologyTransport, ← simplicialClass_of]
  refine Eq.trans (congrArg (fun u => cohomologyMap ℂ
    (orbitsToSing κ hg₀ hκ hgen hst (e : C(FramedModuli G 1, Y)) hcont) 2 (simplicialClass 2 u))
      (cohomologyRingTransport_of _ 2 (M.psi (0 : Fin 1))).symm) ?_
  refine Eq.trans ?_ ((congrArg (fun u => cohomologyMap ℂ u 2 (simplicialClass 2
    (cohomologyRingTransport ℂ (a : C(Z, M.space G 1)) (M.psiClass (0 : Fin 1))))) hβ).trans h0)
  rw [cohomologyMap_comp, cohomologyMap_simplicialClass, ComplexCohomology.pullback,
    ← cohomologyRingTransport_eq_map, cohomologyRingTransport_cohomologyRingTransport]
  refine congrArg (fun f => cohomologyMap ℂ _ 2 (simplicialClass 2
    (cohomologyRingTransport ℂ f (M.psiClass (0 : Fin 1))))) (ContinuousMap.ext fun y => ?_)
  exact (a.apply_symm_apply _).symm

variable (hne : (range κ.map)ᶜ.Nonempty) {p : X} (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map)

/-- **`ψ` is not zero on the smooth curves with one point** when its class of the group on the
bundle of the capped surface is a non-zero multiple of the Euler class. -/
theorem smoothPsi_ne_zero (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hsm : ∀ C : StableNodalCurve G 1, C.nodes = 0 →
      StableNodalCurve.Moduli.mk C ∈ offBoundary e G 1)
    (hgen : Surface.genus X = G) (hG : 9 ≤ G) {Y₁ : Type} [TopologicalSpace Y₁]
    (a₁ : Y₁ ≃ₜ M.space G 1) (hT : Closing.TwistKernel G)
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup G) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct G).rangeRestrict (wordTwist G) ψ)
    {fC : (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶
      barSSet (SurfaceBundle (Kappa.closedAction (MonoidHom.id (wordStabilizer G))))}
    (hC : ∀ n, Function.Bijective (cohomologyMap ℂ fC n)) {c : ℂ} (hc : c ≠ 0)
    (hclass : groupClass hC (cappedSpaceMap e κ hg₀ hκ hne hp hcap hgen (by omega) a₁) 2
        (cohomologyRingTransport ℂ (a₁ : C(Y₁, M.space G 1)) (M.psiClass (0 : Fin 1))) =
      c • complexClass (bundleEuler hT ψ (Kappa.closedAction (MonoidHom.id _)))) :
    smoothPsi M G 1 0 ≠ 0 := by
  intro h0
  refine map_toClosed_cupPow_complexEuler_ne_zero (n := 0) (by omega) hT hψ hc ?_
  show groupCohomology.map _ _ 2 (c • complexClass _) = 0
  rw [← hclass]
  let Z := {y : Y₁ // a₁ y ∉ M.toModularGluingData.boundary G 1}
  let j : C(offBoundary e G 1, Z) :=
    ⟨fun x => ⟨a₁.symm ((e G 1).symm x.1), (a₁.apply_symm_apply _).symm ▸ x.2⟩,
      ((a₁.symm.continuous.comp (e G 1).symm.continuous).comp
        continuous_subtype_val).subtype_mk _⟩
  let ι : C(Z, Y₁) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(Z, ((M.toModularGluingData.boundary G 1)ᶜ : Set (M.space G 1))) :=
    ⟨fun y => ⟨a₁ y.1, y.2⟩, (a₁.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hv : moduliMap κ hg₀ hκ hne (cappedPoint κ hg₀ hκ hne hp hcap) (fun _ _ _ _ => rfl)
      (isModulus_onePoint κ hgen (by omega : 3 ≤ 2 * G + 1) hsm j) ≫
        TopCat.toSSet.map (TopCat.ofHom ι) =
      cappedSpaceMap e κ hg₀ hκ hne hp hcap hgen (by omega) a₁ :=
    moduliMap_map κ hg₀ hκ hne _ _ _ _ ι fun _ _ _ => rfl
  rw [← hv, ← groupClass_pullback, ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map,
    cohomologyRingTransport_cohomologyRingTransport,
    show (a₁ : C(Y₁, M.space G 1)).comp ι = (smoothInclusion M G 1).comp r from rfl,
    ← cohomologyRingTransport_cohomologyRingTransport,
    show cohomologyRingTransport ℂ (smoothInclusion M G 1) (M.psiClass (0 : Fin 1)) =
        ComplexCohomology.of 2 (smoothPsi M G 1 0) from
      (cohomologyRingTransport_of _ 2 _).trans (by rw [cohomologyTransport_eq_map]; rfl), h0]
  simp only [map_zero]

end StableMappingClass.Recon
