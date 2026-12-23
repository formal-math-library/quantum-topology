/-
The signed count of the strips of families whose strips of index zero are constant.
-/
import Canon.FloerAnalysis.Naturality.Continuation.Sanity
import Canon.FloerAnalysis.Naturality.LevelMap.Sanity
import Canon.Lemmas.FloerTheory.Naturality.ContinuationGenusZero
import Canon.Lemmas.FloerTheory.StripExamples.MovingShear
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Bounds
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.StatementNotions.SignedPerturbation.PointMaps
import Canon.Models.StatementNotions.SignedPerturbation.ConstantStrips

/-!
# Families whose strips are constant

A family whose strips of index zero are constant gives the identity of the chains over the integers.
So do the constant family at a generic path, on every diagram, and every family on the torus of the
three-sphere, where two different paths are joined.

## Main results

* `StatementNotions.ConstantStrips.isSignedStripCount_id`: a generic path.
* `StatementNotions.ConstantStrips.isSignedStripCount_shear_iff`,
  `StatementNotions.ConstantStrips.exists_bijective_isSignedStripCount_shear`: two different paths.
-/

open scoped Manifold ContDiff Polynomial
open FarFloer.ContactIndependence FloerAnalysis FloerAnalysis.Continuation HeegaardFloer Metric Set
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace StatementNotions.ConstantStrips

variable {X : BasedThreeManifold} {s : X.SpinClass} {D : AnalyticDiagram X.orientation}
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J J' : D.StructurePath} {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}

/-- A family whose strips of index zero are constant gives the identity of the complex. -/
theorem levelMap_signedStripCount_eq_id (o : D.Orientations)
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hconst : ∀ x y : D.Generator,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ c, u c = x.1) (f : Flavour) :
    levelMap (fun x y : D.spinGenerators s => signedStripCount D.basepoint o J K T x.1 y.1)
      f.levels = LinearMap.id := by
  classical
  refine FloerTheory.ContinuationTests.levelMap_eq_id (fun x y n => ?_) _
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have := subsingleton_spinGenerators (s := s) (D := D) (by simpa using hd)
    refine (signedStripCount_of_eq_zero hd _ _ _ o hJ K T x.1 y.1 n).trans ?_
    simp [Subsingleton.elim y x]
  · exact signedStripCount_eq_ite hd o hK hJ (fun x _ y _ => hconst x y) x y n

/-- **The signed count of strips from a generic path to itself** is the identity. -/
theorem isSignedStripCount_id (hJ : J ∈ GenericPaths D) (o : D.Orientations) (f : Flavour) :
    IsSignedStripCount (s := s) (f := f) o J J LinearMap.id := by
  have hH : HasRegularLowDiscs (range ∘ D.lower) (range ∘ D.upper)
      (Subtype.val '' (univ : Set D.Generator)) J := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ φ - - -
    exact hJ.2.2 x y φ
  have hconst : ∀ x y : D.Generator,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (fun r _ => J r)
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ c, u c = x.1 :=
    fun x y φ h0 u hu => eq_of_hasRegularLowDiscs hJ.1 hH (mem_univ x) (mem_univ y) le_rfl h0
      ⟨GenericPaths.isAlmostComplexFamily_const_iff.1 hu.1, hu.2⟩
  have hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ
      J J 0 fun r _ => J r :=
    (NaturalityContinuationSanity.isStripFamily_const_iff
      D.exists_isNearlySymmetric.choose_spec.1).2 ⟨hJ.1, fun _ _ => trivial⟩
  refine isSignedStripCount_iff.2 ⟨0, fun r _ => J r, hK,
    ⟨GenericPaths.isTransverseStripFamily_const_iff.2 hJ.2.2, fun x hx y hy φ h0 => ?_⟩, ?_⟩
  · exact Set.Subsingleton.finite fun u hu v hv => ContinuousMap.ext fun c =>
      (hconst ⟨x, hx⟩ ⟨y, hy⟩ φ h0 u hu c).trans (hconst ⟨x, hx⟩ ⟨y, hy⟩ φ h0 v hv c).symm
  · rw [levelMap_signedStripCount_eq_id o hK hJ.1 hconst]
    exact LevelMapSanity.inducesOnHomology_id

/-- The paths of a family, completed off the strip, join their ends. -/
theorem isPathJoining_familyPaths
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) :
    IsPathJoining (familyPaths K J) J (familyPaths K J (|T| + 1)) (|T| + 1) := by
  have h := isTamedJoining_familyPaths hK
  have hT := le_abs_self T
  refine ⟨fun t => (isPath_familyPaths hK t).1, fun t ht => funext fun s => ?_, h.eq_top,
    h.contDiffOn⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · simp only [familyPaths, if_pos hs]
    exact (hK.2 s hs t).2.1 (by linarith)
  · simp only [familyPaths, if_neg hs]

/-- The strips of a family are those of its paths. -/
theorem mem_discs_familyPaths
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) {x y : D.SymProduct}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x y φ) :
    u ∈ discs (familyPaths K J) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y φ := by
  obtain ⟨-, hW, hφ, hsm, heq⟩ := hu
  refine ⟨(isPathJoining_familyPaths hK).isAlmostComplexFamily, hW, hφ, hsm, fun z hz => ?_⟩
  simp only [familyPaths, if_pos (MultiplicityPositive.stripCoordinate_mem_Icc hz)]
  exact heq z hz

/-- A strip whose class has no domain is constant. -/
theorem eq_const_of_isDomain_zero (hd : 0 < D.genus + 1 - 1)
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun _ => 0)
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) (c : closedBall (0 : ℂ) 1) : u c = x.1 := by
  have : CompactSpace (pointed D hd).Surface := (pointed D hd).isOfType.compactSpace
  have : CompactSpace D.SymProduct :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := D.SymProduct) (E := Fin (D.genus + 1 - 1) → ℂ)
  obtain ⟨F, ⟨-, hoff, -⟩, -⟩ := D.exists_isNearlySymmetric
  obtain ⟨C, hC⟩ := Continuation.exists_energy_le_mul (data D hd) G
    (isPathJoining_familyPaths hK) (isPath_familyPaths hK)
  have hle := hC x y φ u (mem_discs_familyPaths hK hu) 0 fun z hz n hn => by
    have hz' : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun h =>
      disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
    simpa using ((hf z hz' n).1 hn).le
  rw [Nat.cast_zero, mul_zero] at hle
  obtain ⟨-, hW, -, hsm, -⟩ := hu
  have hconst : EqOn (diskExtension u) (fun _ => diskExtension u 0) (closedBall (0 : ℂ) 1) :=
    (show EqOn (diskExtension u) (fun _ => diskExtension u 0) (ball 0 1) from fun w hwb =>
      eq_of_energy_eq_zero isOpen_ball (convex_ball 0 1).isPreconnected (hsm.of_le (by simp))
        (nonpos_iff_eq_zero.1 hle) hwb (mem_ball_self one_pos)).of_subset_closure
      (MultiplicityUnique.continuousOn_diskExtension u) continuousOn_const
      ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
  have hval : ∀ z : closedBall (0 : ℂ) 1, u z = diskExtension u 0 := fun z =>
    (dif_pos z.2).symm.trans (hconst z.2)
  rw [hval c, ← hW.1 StripPath.bottomPoint rfl, hval StripPath.bottomPoint]

section Moving

open FloerTheory.StripExamples
open StabilisationExample (baseSphere)

/-- On the torus of the three-sphere the strips of every family are constant. -/
theorem eq_const_shearDiagram {J J' : shearDiagram.StructurePath} {T : ℝ}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) shearDiagram.SymProduct)}
    {K : StripFamily 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) shearDiagram.SymProduct}
    (hK : IsStripFamily (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper)
      shearDiagram.marked shearDiagram.nearDiagonal shearDiagram.metric U J J' T K)
    {x y : shearDiagram.Generator}
    {φ : WhitneyClass (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper))
      x.1 y.1} {u : C(closedBall (0 : ℂ) 1, shearDiagram.SymProduct)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) K
      (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper)) x.1 y.1 φ)
    (c : closedBall (0 : ℂ) 1) : u c = x.1 := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine eq_const_of_isDomain_zero (X := baseSphere) genus_pos hK (fun p hp n => ?_) hu c
  have := subsingleton_class x y
  obtain rfl : y = x := subsingleton_generator.elim y x
  have hW : IsWhitneyDisk (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper))
      y.1 y.1 (ContinuousMap.const (closedBall (0 : ℂ) 1) y.1) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => y.2.1, fun _ _ _ => y.2.2⟩
  obtain rfl : φ = Quot.mk _ ⟨_, hW⟩ := Subsingleton.elim _ _
  rw [hf p hp n, ← (hf p hp 0).1 (hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff
    (notMem_of_mem_offCurves hp).1 y.2 (CPT.classEquiv_mk_of_forall_eq y.2 hW fun _ => rfl))]

/-- **Between two different paths** the signed count of strips is the identity of the generator. -/
theorem isSignedStripCount_shear_iff (f : Flavour) (s : baseSphere.SpinClass)
    (o : shearDiagram.Orientations)
    (m : shearDiagram.integralHomology o (shearPath 0) f (shearDiagram.spinGenerators s) →ₗ[ℤ[X]]
      shearDiagram.integralHomology o (shearPath 1) f (shearDiagram.spinGenerators s)) :
    IsSignedStripCount (X := baseSphere) o (shearPath 0) (shearPath 1) m ↔
      InducesOnHomology LinearMap.id m := by
  rw [isSignedStripCount_iff]
  constructor
  · rintro ⟨T, K, hK, -, hm⟩
    rwa [levelMap_signedStripCount_eq_id (X := baseSphere) o hK
      (isNearlySymmetricPathFor_shearPath 0) fun x y φ _ u hu => eq_const_shearDiagram hK hu] at hm
  · intro hm
    have hK := NaturalityContinuationSanity.isStripFamily_mono_set isStripFamily_shear
      (subset_univ _)
    refine ⟨1, shearMotion, hK, isRegularStripFamily_shear, ?_⟩
    rwa [levelMap_signedStripCount_eq_id (X := baseSphere) o hK
      (isNearlySymmetricPathFor_shearPath 0) fun x y φ _ u hu => eq_const_shearDiagram hK hu]

/-- Such an isomorphism exists. -/
theorem exists_bijective_isSignedStripCount_shear (f : Flavour) (s : baseSphere.SpinClass)
    (o : shearDiagram.Orientations) :
    ∃ m : shearDiagram.integralHomology o (shearPath 0) f (shearDiagram.spinGenerators s) →ₗ[ℤ[X]]
        shearDiagram.integralHomology o (shearPath 1) f (shearDiagram.spinGenerators s),
      Function.Bijective m ∧
        IsSignedStripCount (X := baseSphere) o (shearPath 0) (shearPath 1) m := by
  have key : ∀ (a b : Fin 1 → Set AngleTorus) (u v : SymmetricProductSpace AngleTorus 1),
      a = TorusModel.meridian (Circle.exp Real.pi) → b = TorusModel.longitude (Circle.exp Real.pi) →
      u ∈ torus a ∩ torus b → v ∈ torus a ∩ torus b → ∀ ψ : WhitneyClass (torus a) (torus b) u v,
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b ψ 1 := by
    rintro _ _ u v rfl rfl hu hv ψ hψ
    exact one_ne_zero ((TorusModel.isMaslovIndex_iff hu hv ψ 1).1 hψ)
  have hzero : ∀ (J : shearDiagram.StructurePath) (x y : shearDiagram.spinGenerators s) (n : ℤ),
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ shearDiagram.lower)
        (range ∘ shearDiagram.upper) shearDiagram.basepoint J x.1.1 y.1.1
        (fun φ O => CoherentOrientation.diskSign (x := x.1) (y := y.1) o J φ O) n = 0 :=
    fun J x y n => by
    unfold AnalyticDiagram.integralHomology.count
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => key _ _ _ _
        TorusSphereMaps.range_lowerCircle TorusSphereMaps.range_upperCircle x.1.2 y.1.2 φ
          ((h.1 1).2 rfl)
  obtain ⟨m, hb, hm⟩ := exists_bijective_inducesOnHomology_id (R := ℤ) (L := f.levels)
    (c := fun x y : shearDiagram.spinGenerators s => AnalyticDiagram.integralHomology.count
      SymmetricProductSpace.mk (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper)
      shearDiagram.basepoint (shearPath 0) x.1.1 y.1.1
        fun φ O => CoherentOrientation.diskSign (x := x.1) (y := y.1) o (shearPath 0) φ O)
    (c' := fun x y : shearDiagram.spinGenerators s => AnalyticDiagram.integralHomology.count
      SymmetricProductSpace.mk (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper)
      shearDiagram.basepoint (shearPath 1) x.1.1 y.1.1
        fun φ O => CoherentOrientation.diskSign (x := x.1) (y := y.1) o (shearPath 1) φ O)
    (funext fun x => funext fun y => funext fun n => (hzero _ x y n).trans (hzero _ x y n).symm)
  exact ⟨m, hb, (isSignedStripCount_shear_iff f s o m).2 hm⟩

end Moving

end StatementNotions.ConstantStrips

end
