import Canon.Lemmas.MicrolocalSheaf.Assembly.Transport
import Canon.Lemmas.MicrolocalSheaf.Derived.ProperSupport
import Canon.Lemmas.MicrolocalSheaf.Estimates.Propagation
import Canon.Lemmas.MicrolocalSheaf.Estimates.StalkExact
import Canon.Lemmas.MicrolocalSheaf.Geometry.CotangentChart
import Canon.Lemmas.MicrolocalSheaf.LocalModel
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Vanishing of stalks propagates along tubes

Let `g` embed `V × ℝ` openly and relatively compactly in a manifold and `F` be a locally bounded
object whose micro-support pulls back to covectors that vanish on the line. If the cohomology
stalks of `F` vanish at one point of a line `g ({v} × ℝ)` they vanish at all of them. Tubes through
a given point are products of small balls.

## Main results

* `MicrolocalSheaf.isZero_stalk_of_tube`.
* `MicrolocalSheaf.exists_ballEmbedding`.
-/

universe v w u

open CategoryTheory Limits TopologicalSpace Set Topology
open TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ}

/-- At a point where cocycles of sections are locally coboundaries the stalks of the cohomology
sheaves vanish. -/
theorem isZero_stalk_of_relAcyclicAt_bot {x : X} (h : RelAcyclicAt I ⊥ ⊤ x) (n : ℤ) :
    IsZero ((moduleStalk R x).obj
      ((DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Q.obj I))) := by
  have he := (relAcyclicAt_bot_iff x).1 h n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)] at he
  have hex : ((I.sc' (n - 1) n (n + 1)).map (moduleStalk R x)).Exact := he
  exact ((((ShortComplex.exact_iff_isZero_homology _).1 hex).of_iso
    ((I.sc' (n - 1) n (n + 1)).mapHomologyIso (moduleStalk R x)).symm).of_iso
      ((moduleStalk R x).mapIso (((DerivedCategory.homologyFunctorFactors _ n).app I) ≪≫
        I.homologyIsoSc' (n - 1) n (n + 1) (by simp) (by simp))))

end TopCat.SheafComplex

namespace MicrolocalSheaf

open TopCat.SheafComplex TopCat.CohomologicalSystem

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I 1 Z]

/-- The cohomology stalks vanish along a line of a tube when they do at one of its points and no
covector of the pulled back micro-support is nonzero on the line. -/
theorem isZero_stalk_of_tube {g : V × ℝ → Z} (hg : IsSmoothOpenEmbedding 𝓘(ℝ, V × ℝ) I g)
    {C : Set Z} (hC : IsCompact C) (hrange : range g ⊆ C) {F : SheafDerived k (TopCat.of Z)}
    (hF : IsLocallyBounded F)
    (hss : ∀ p ∈ restrictCovectors 𝓘(ℝ, V × ℝ) I g (microSupport I F),
      (p.2 : V × ℝ →L[ℝ] ℝ) (0, 1) = 0)
    {v : V} {s : ℝ} (s' : ℝ)
    (h : ∀ n, IsZero (((DerivedCategory.homologyFunctor _ n).obj F).presheaf.stalk (g (v, s))))
    (n : ℤ) :
    IsZero (((DerivedCategory.homologyFunctor _ n).obj F).presheaf.stalk (g (v, s'))) := by
  let f : TopCat.of (V × ℝ) ⟶ TopCat.of Z := TopCat.ofHom ⟨g, hg.isOpenEmbedding.continuous⟩
  obtain ⟨J, m, hb, hinj, hK, ⟨e⟩⟩ :=
    exists_injective_model (hasBoundedStalks_derivedInverseImage f hF hC hrange)
  have iso : ∀ (z : V × ℝ) (i : ℤ),
      (moduleStalk k (X := TopCat.of (V × ℝ)) z).obj
          ((DerivedCategory.homologyFunctor _ i).obj (DerivedCategory.Q.obj J)) ≅
        (moduleStalk k (X := TopCat.of Z) (g z)).obj ((DerivedCategory.homologyFunctor _ i).obj F) :=
    fun z i => (moduleStalk k z).mapIso ((DerivedCategory.homologyFunctor _ i).mapIso e) ≪≫
      derivedPullbackHomologyStalkIso f z i F
  let B := sectionsSystem J (fun i => isFlasque_of_injective (J.X i)) hb
  have hms : microSupport 𝓘(ℝ, V × ℝ) (DerivedCategory.Q.obj J) =
      restrictCovectors 𝓘(ℝ, V × ℝ) I g (microSupport I F) :=
    (microSupport_congr e).trans (IsSmoothOpenEmbedding.microSupport_derivedPullback (f := f) hg F)
  have hnc : B.IsNonCharacteristic ((1 : ℕ∞) : WithTop ℕ∞)
      {p | p.1.1 ∈ (⊤ : Opens V) ∧ p.1.2 ∈ (⊤ : Opens ℝ) ∧ p.2 (0, 1) ≠ 0} := by
    intro O φ hφ x hxO hφx hd
    exact isNonCharacteristic_sectionsSystem hb O φ hφ x hxO hφx
      fun hp => hd.2.2 (hss _ (hms ▸ hp))
  have hBd : B.IsDeformationInvariant := isDeformationInvariant_sectionsSystem _ hb
  have hBc : B.IsContinuous := isContinuous_sectionsSystem _ hb
  have hJc : ((⊤ : Opens ℝ) : Set ℝ).OrdConnected := by
    rw [Opens.coe_top]
    exact Set.ordConnected_univ
  have hacyc : RelAcyclicAt J ⊥ ⊤ (show TopCat.of (V × ℝ) from (v, s)) :=
    relAcyclicAt_bot_of_isZero_stalk fun i => (h i).of_iso (iso _ i)
  refine IsZero.of_iso (isZero_stalk_of_relAcyclicAt_bot (I := J)
    (x := (show TopCat.of (V × ℝ) from (v, s'))) ?_ n) (iso _ n).symm
  intro i W hxW c hc
  obtain ⟨V', a, W₁, h₁, h₂, -, hxW₁, ha⟩ := propagation_surjective hBd hBc le_rfl hJc hnc
    (Opens.mem_top v) (Opens.mem_top s') (i := i) (W := W ⊓ ⊤) ⟨hxW, True.intro⟩
    (cohomologyClass J ⟨c, hc.1⟩) (V := ⊤) (Opens.mem_top v)
  have hvV' : v ∈ V' := (h₂ hxW₁).1
  obtain ⟨d, rfl⟩ := cohomologyClass_surjective J a
  obtain ⟨W₂, hW₂, hxW₂, hd⟩ := hacyc i (box V' ⊤) ⟨hvV', True.intro⟩
    (TopCat.SheafComplex.res J inf_le_left d.1) ⟨(cocyclesRes J inf_le_left d).2, isRel_bot _⟩
  rw [TopCat.SheafComplex.res_res] at hd
  obtain ⟨V'', hV'', hvV'', hzero⟩ := propagation_injective hBd hBc le_rfl hJc hnc
    (Opens.mem_top v) (Opens.mem_top s) hvV' (cohomologyClass J d)
    (W := W₂ ⊓ ⊤) (inf_le_left.trans hW₂) ⟨hxW₂, True.intro⟩
    ((cohomologyClass_eq_zero_iff J (cocyclesRes J _ d)).2 hd)
  let W₃ : Opens (TopCat.of (V × ℝ)) := W₁ ⊓ box V'' ⊤
  have key : B.res i ((inf_le_left : W₃ ≤ W₁).trans h₁) (cohomologyClass J ⟨c, hc.1⟩) = 0 := by
    refine (B.res_res i (inf_le_left : W₃ ≤ W₁) h₁ _).symm.trans ?_
    rw [← ha]
    refine (B.res_res i (inf_le_left : W₃ ≤ W₁) h₂ _).trans
      ((B.res_res i (inf_le_right : W₃ ≤ box V'' ⊤) hV'' _).symm.trans ?_)
    rw [hzero, map_zero]
  obtain ⟨b, -, hb'⟩ := (cohomologyClass_eq_zero_iff J (cocyclesRes J _ ⟨c, hc.1⟩)).1 key
  refine ⟨W₃, inf_le_left.trans (h₁.trans inf_le_left), ⟨hxW₁, hvV'', True.intro⟩,
    TopCat.SheafComplex.res J (inf_le_left : W₃ ⊓ ⊤ ≤ W₃) b, isRel_bot _, ?_⟩
  rw [← res_diff, hb']
  exact TopCat.SheafComplex.res_res _ _ c

section Tubes

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable (E) in
/-- A model space in the universe of the manifold. -/
abbrev LiftedModel : Type u := ULift.{u} (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))

variable (E) in
/-- The lifted model is the model. -/
def liftedModelEquiv : LiftedModel.{v, u} E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ulift.trans
    (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)))

/-- Small balls: every point has in each of its neighbourhoods a relatively compact smoothly
embedded copy of the model space through it. -/
theorem exists_ballEmbedding (x : M) {O : Set M} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ (c : LiftedModel.{v, u} E → M) (K : Set M),
      IsSmoothOpenEmbedding 𝓘(ℝ, LiftedModel.{v, u} E) 𝓘(ℝ, E) c ∧ c 0 = x ∧
        range c ⊆ K ∧ IsCompact K ∧ K ⊆ O := by
  obtain ⟨e, he, hxe⟩ := exists_isChartOntoModel (E := E) x
  have hcont : Continuous e.symm := by
    simpa [he.target_eq, continuousOn_univ] using e.continuousOn_symm
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (hO.preimage hcont) (e x)
    (by rwa [mem_preimage, e.left_inv hxe])
  let L := liftedModelEquiv.{v, u} E
  let b := OpenPartialHomeomorph.univBall (E := E) (e x) (r / 2)
  have hbt : b.target = Metric.ball (e x) (r / 2) :=
    OpenPartialHomeomorph.univBall_target _ (by linarith)
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  refine ⟨fun w => e.symm (b (L w)), e.symm '' Metric.closedBall (e x) (r / 2), ⟨?_, ?_, ?_⟩, ?_,
    ?_, (isCompact_closedBall _ _).image hcont, ?_⟩
  · exact ((e.symm.isOpenEmbedding (by simp [he.target_eq])).comp
      (b.isOpenEmbedding hbs)).comp L.toHomeomorph.isOpenEmbedding
  · exact (((contMDiffOn_univ.1 (he.target_eq ▸ he.smooth_symm)).comp
      (OpenPartialHomeomorph.contDiff_univBall (c := e x) (r := r / 2)).contMDiff).comp
        L.toContinuousLinearMap.contMDiff).of_le (by simp)
  · intro _
    refine ⟨fun y => L.symm (b.symm (e y)), ?_, fun w => ?_⟩
    · refine (L.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn
        ((OpenPartialHomeomorph.contDiffOn_univBall_symm (c := e x) (r := r / 2)).contMDiffOn.comp
          (he.smooth.mono ?_) ?_)).of_le (by simp)
      · rintro _ ⟨w, rfl⟩
        exact e.map_target (he.target_eq ▸ mem_univ _)
      · rintro _ ⟨w, rfl⟩
        rw [mem_preimage, e.right_inv (he.target_eq ▸ mem_univ _), ← hbt]
        exact b.map_source (hbs ▸ mem_univ _)
    · show L.symm (b.symm (e (e.symm (b (L w))))) = w
      rw [e.right_inv (he.target_eq ▸ mem_univ _), b.left_inv (hbs ▸ mem_univ _),
        L.symm_apply_apply]
  · show e.symm (b (L 0)) = x
    rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero, e.left_inv hxe]
  · rintro _ ⟨w, rfl⟩
    exact ⟨_, Metric.ball_subset_closedBall (hbt ▸ b.map_source (hbs ▸ mem_univ _)), rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hrO (Metric.closedBall_subset_ball (by linarith) hy)

end Tubes

end MicrolocalSheaf
