/-
Vertices on the torus of the three-sphere before and after the finger moves of its two circles.
-/
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerTheory.TriangleStepTests.CliffordMoves
import Canon.Lemmas.FloerAnalysis.BP.ClassCalculus
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.ConjugateTorus
import Canon.Lemmas.FloerAnalysis.EN.DiscBound
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.Naturality.TorusSphereFree
import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Lemmas.StatementNotions.SignedStepMap.Circles
import Canon.Lemmas.StatementNotions.SignedStepMap.TorusLines

/-!
# The vertices of a finger move

On the torus of the three-sphere the meridian and the longitude cross once, and so do their images
under a twist of the torus, which makes a finger of one of them.  All discs from the crossing to
itself are homotopic, so each holomorphic one is constant, and the diagrams are vertices at their
complex structures.  The fingers are new circles, also up to biholomorphic maps.

## Main definitions and results

* `StatementNotions.FingerVertex.standardVertex`, `StatementNotions.FingerVertex.longitudeVertex`,
  `StatementNotions.FingerVertex.meridianVertex`: the diagrams before and after the moves.
* `StatementNotions.FingerVertex.not_sameCircles_finger`: the fingers are new circles.
-/

open scoped Manifold ContDiff ENNReal Real
open Set Metric HeegaardFloer FloerAnalysis
open CliffordFinger FloerTheory.CliffordMoves StabilisationExample TorusSphereMaps

noncomputable section

namespace StatementNotions.FingerVertex

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- In a diagram with one generator and one class of discs every nearly symmetric path cuts out the
moduli spaces transversally: all discs are constant. -/
theorem isTransverse (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    (h : Subsingleton D.Generator) (hφ : ∀ x y : D.Generator, Subsingleton
      (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y))
    {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J) :
    GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let A := AnalyticBridge.data D hd
  have hs : TR.HasSmoothDiscs A := fun _ _ J _ hv =>
    isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A J.2 hv.1 hv.2
  refine FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs hs (p := 3) (by norm_num)
    (by norm_num) ⟨J, hJ⟩ fun x y u hu hne => ?_
  let P := AnalyticBridge.pointed D hd
  have : CompactSpace P.Surface := P.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace P.Surface P.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace P.Surface P.d)
    (E := Fin P.d → ℂ)
  obtain ⟨-, ⟨-, hB, hdata⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC⟩ := exists_energy_le_mul G
    (fun k => (isCompact_range (P.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed)
    (fun k => (isCompact_range (P.upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed)
    (isChartNull_iUnion fun k => (isChartNull_range (P.lower_isSmoothEmbedding k).contMDiff).union
      (isChartNull_range (P.upper_isSmoothEmbedding k).contMDiff)) A.meetsEveryRegion hdata hJ
  have hm : u ∈ moduliSpace 𝓘(ℝ, Fin P.d → ℂ) J (torus (range ∘ P.lower)) (torus (range ∘ P.upper))
    x.1 y.1 (Quot.mk _ ⟨u, hu.1⟩) := ⟨hJ.1, hu.1, rfl, hu.2⟩
  have he := hC x.1 y.1 _ u hm (EN.energy_ball_ne_top (hs x y _ u hu).1 (hs x y _ u hu).2) 0
    fun z hz n hn => ?_
  · have hc := eq_of_mem_moduliSpace_of_energy_eq_zero G hm
      (le_antisymm (he.trans_eq (by simp)) zero_le)
    obtain ⟨z, z', hz⟩ := hne
    exact absurd ((hc z).trans (hc z').symm) hz
  · have hz' : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun h =>
      disjoint_left.1 hB hz (by rw [iUnion_union_distrib]; exact h)
    obtain rfl : x = y := h.elim x y
    have hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1
        (ContinuousMap.const (closedBall (0 : ℂ) 1) x.1) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
    have key : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1,
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) z φ n →
          n ≤ 0 := fun φ hn => by
      obtain rfl := (hφ x x).elim φ (Quot.mk _ ⟨_, hW⟩)
      obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨_, hW⟩ : WhitneyClass
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1)
      exact (((hf z hz' n).1 hn).trans ((hf z hz' 0).1 (hasClassMultiplicity_refl
        SymmetricProductSpace.mk_eq_mk_iff (notMem_of_mem_offCurves hz').1 x.2
        (CPT.classEquiv_mk_of_forall_eq x.2 hW fun _ => rfl))).symm).le
    exact key _ hn

/-- On the torus the nearly symmetric structures are a neighbourhood of the complex structure as
asked of generic paths: they are contractible and there are no spheres. -/
theorem isNeighbourhood {a b : Fin 1 → Set AngleTorus} {B : Set AngleTorus}
    {V : Set (SymmetricProductSpace AngleTorus 1)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p} (h : ∃ J, IsNearlySymmetric a b B V g J)
    (z : AngleTorus) :
    GenericPaths.IsNeighbourhood SymmetricProductSpace.mk a b z {F | IsNearlySymmetric a b B V g F}
      {F | IsNearlySymmetric a b B V g F} := by
  obtain ⟨J₀, hd, hJ₀⟩ := h
  refine ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩,
    ⟨hd, ComplexStructurePath.isNearlySymmetricPathFor_smul_I hd.2.2.2.1 _⟩, ?_,
    TorusSpheres.isSphereFree _ _ _ _⟩
  have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) |
      IsNearlySymmetric a b B V g F} =
      NearlySymmetricContractible.structures V g)).contractibleSpace

/-- All discs with given ends between the images of the meridian and the longitude under a
homeomorphism of the torus are homotopic. -/
theorem subsingleton_whitneyClass (τ : AngleTorus ≃ₜ AngleTorus) {a b : Fin 1 → Set AngleTorus}
    (ha : a 0 = τ '' {q | q.2 = Circle.exp π}) (hb : b 0 = τ '' {q | q.1 = Circle.exp π})
    (x y : SymmetricProductSpace AngleTorus 1) :
    Subsingleton (WhitneyClass (torus a) (torus b) x y) := by
  let e : SymmetricProductSpace AngleTorus 1 ≃ₜ AngleTorus :=
    (TorusModel.symmDiffeomorph.toHomeomorph.symm.trans
      (Homeomorph.funUnique (Fin 1) AngleTorus)).trans τ.symm
  have he : ∀ p : Fin 1 → AngleTorus, e (SymmetricProductSpace.mk p) = τ.symm (p 0) := fun p =>
    congrArg τ.symm (congrFun (TorusModel.symmDiffeomorph.symm_apply_apply p) 0)
  have h1 : ∀ {γ : Fin 1 → Set AngleTorus} {C : Set AngleTorus}, γ 0 = τ '' C →
      MapsTo e (torus γ) C := by
    rintro γ C h _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := h ▸ hp 0
    rwa [he, ← hqp, τ.symm_apply_apply]
  have h2 : ∀ {γ : Fin 1 → Set AngleTorus} {C : Set AngleTorus}, γ 0 = τ '' C →
      MapsTo e.symm C (torus γ) := by
    intro γ C h q hq
    refine ⟨fun _ => τ q, fun k => ?_, ?_⟩
    · rw [Subsingleton.elim k 0, h]
      exact mem_image_of_mem τ hq
    · rw [Homeomorph.eq_symm_apply, he, τ.symm_apply_apply]
  have := TorusDisk.subsingleton_whitneyClass π π (e x) (e y)
  exact (PlaneModel.whitneyClassEquiv e (h1 ha) (h1 hb) (h2 ha) (h2 hb) rfl rfl).subsingleton

/-- The images of the two circles cross once. -/
theorem subsingleton_inter (τ : AngleTorus ≃ₜ AngleTorus) {a b : Fin 1 → Set AngleTorus}
    (ha : a 0 = τ '' {q | q.2 = Circle.exp π}) (hb : b 0 = τ '' {q | q.1 = Circle.exp π}) :
    (torus a ∩ torus b).Subsingleton := by
  have key : ∀ x ∈ torus a ∩ torus b,
      x = SymmetricProductSpace.mk fun _ => τ (AngleTorus.mk (Circle.exp π) (Circle.exp π)) := by
    rintro _ ⟨⟨p, hp, rfl⟩, p', hp', h⟩
    obtain rfl := TorusModel.mk_injective h
    obtain ⟨q, hq, hqp⟩ := ha ▸ hp 0
    obtain ⟨r, hr, hrp⟩ := hb ▸ hp' 0
    obtain rfl := τ.injective (hqp.trans hrp.symm)
    exact congrArg SymmetricProductSpace.mk (funext fun i => by
      rw [Subsingleton.elim i 0, ← hqp]
      exact congrArg τ (Prod.ext hr hq))
  exact fun x hx y hy => (key x hx).trans (key y hy).symm

/-- The circles as sets. -/
theorem range_comp_circle (τ : AngleTorus ≃ₜ AngleTorus) (i : Fin (1 + 1 - 1)) :
    range (τ ∘ lowerCircle i) = τ '' {q | q.2 = Circle.exp π} ∧
      range (τ ∘ upperCircle i) = τ '' {q | q.1 = Circle.exp π} :=
  ⟨(range_comp _ _).trans (congrArg _ (congrFun range_lowerCircle i)),
    (range_comp _ _).trans (congrArg _ (congrFun range_upperCircle i))⟩

/-- The three-sphere with the basepoint at a point of the torus. -/
abbrev sphereAt (y : AngleTorus) : BasedThreeManifold :=
  { baseSphere with basepoint := torusEmbed y }

/-- The standard diagram as a vertex, with its complex structure. -/
def standardVertex {y : AngleTorus} (hy : (fun _ => y) ∈ awayFromCircles) (f : Flavour)
    (s : (sphereAt y).SpinClass) : FloerVertex (sphereAt y) f s :=
  let D := diagramAt cliffordBase.isDiagram y hy
  { diagram := D
    path := complexStructurePath D.SymProduct
    inclusion_basepoint := rfl
    isAdmissible := ConjugateTorus.isAdmissibleFor_of_marked D rfl f s
    mem_generic :=
      have hN := isNeighbourhood D.exists_isNearlySymmetric y
      have ⟨ha, hb⟩ := range_comp_circle (Homeomorph.refl _) 0
      ⟨hN.2.1.2, ⟨_, hN, fun _ _ => hN.2.1⟩, isTransverse D Nat.one_pos
        ((subsingleton_coe _).2 (subsingleton_inter _ ha hb))
        (fun _ _ => subsingleton_whitneyClass _ ha hb _ _) hN.2.1.2⟩ }

/-- The image of the standard diagram under a homeomorphism of the torus is admissible: the
complement of its circles is connected. -/
theorem isAdmissibleFor_image {y : AngleTorus} {τ : AngleTorus ≃ₜ AngleTorus}
    (h : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => torusEmbed ∘ (τ ∘ lowerCircle i)) (fun i => torusEmbed ∘ (τ ∘ upperCircle i))
      (fun _ => torusEmbed y) torusEmbed) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (diagramOn h).IsAdmissibleFor f s := by
  have hc := isPreconnected_compl_standard.image τ τ.continuous.continuousOn
  rw [image_sdiff τ.injective, image_union, image_univ_of_surjective τ.surjective,
    ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp] at hc
  have hy : y ∈ univ \ (Manifold3.circleSet (fun i => τ ∘ lowerCircle i) ∪
      Manifold3.circleSet fun i => τ ∘ upperCircle i) :=
    ⟨trivial, (AnalyticBridge.pointed (diagramOn h) Nat.one_pos).w_notMem 0⟩
  have key := fun φ hφ => periodicDomain_eq_zero h.complexStructure.isEmbedding
    h.complexStructure.range_eq hy hc (P := φ) hφ
  exact ⟨fun _ φ hφ ⟨y, hy, hne⟩ => absurd (key φ hφ y hy) hne,
    fun _ φ hφ ⟨y, hy, hne⟩ => absurd (key φ hφ y hy) hne⟩

/-- The image of the standard diagram under a homeomorphism of the torus, as a vertex. -/
def imageVertex {y : AngleTorus} {τ : AngleTorus ≃ₜ AngleTorus}
    (h : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => torusEmbed ∘ (τ ∘ lowerCircle i)) (fun i => torusEmbed ∘ (τ ∘ upperCircle i))
      (fun _ => torusEmbed y) torusEmbed) (f : Flavour) (s : (sphereAt y).SpinClass) :
    FloerVertex (sphereAt y) f s :=
  let D := diagramOn h
  { diagram := D
    path := complexStructurePath D.SymProduct
    inclusion_basepoint := rfl
    isAdmissible := isAdmissibleFor_image h f s
    mem_generic :=
      have hN := isNeighbourhood D.exists_isNearlySymmetric y
      have ⟨ha, hb⟩ := range_comp_circle τ 0
      ⟨hN.2.1.2, ⟨_, hN, fun _ _ => hN.2.1⟩, isTransverse D Nat.one_pos
        ((subsingleton_coe _).2 (subsingleton_inter _ ha hb))
        (fun _ _ => subsingleton_whitneyClass _ ha hb _ _) hN.2.1.2⟩ }

/-- The diagram with the finger of the longitude, as a vertex. -/
def longitudeVertex (f : Flavour) (s : (sphereAt point).SpinClass) :
    FloerVertex (sphereAt point) f s :=
  imageVertex (τ := torusTwist) upperImage.isDiagram f s

/-- The diagram with the finger of the meridian, as a vertex. -/
def meridianVertex (f : Flavour) (s : (sphereAt (swap point)).SpinClass) :
    FloerVertex (sphereAt (swap point)) f s :=
  imageVertex (τ := torusTwist') lowerImage.isDiagram f s

/-- The finger of the longitude is a new upper circle, and that of the meridian a new lower one. -/
theorem not_sameCircles_finger (f : Flavour) :
    (∀ s, ¬ SameCircles (standardVertex point_away f s).diagram.upper
      (longitudeVertex f s).diagram.upper) ∧
    ∀ s, ¬ SameCircles (standardVertex swap_point_away f s).diagram.lower
      (meridianVertex f s).diagram.lower := by
  have hι : Function.Injective (image torusEmbed) :=
    image_injective.2 cliffordBase.isDiagram.complexStructure.isEmbedding.injective
  have key : ∀ {γ δ : Fin (1 + 1 - 1) → Circle → AngleTorus},
      ((range fun i => range (torusEmbed ∘ γ i)) = (range fun i => range (torusEmbed ∘ δ i)) ∨
        ∃ e : AngleTorus ≃ₜ AngleTorus, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm ∧
          (range fun i => range (e ∘ γ i)) = range fun i => range (δ i)) →
      ∃ e : AngleTorus → AngleTorus, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ Function.Injective e ∧
        ∃ j, e '' range (γ 0) = range (δ j) := by
    rintro γ δ (h | ⟨e, he, -, h⟩)
    · obtain ⟨j, hj⟩ := h.le ⟨0, rfl⟩
      refine ⟨id, mdifferentiable_id, Function.injective_id, j, hι ?_⟩
      rw [image_id, ← range_comp, ← range_comp]
      exact hj.symm
    · obtain ⟨j, hj⟩ := h.le ⟨0, rfl⟩
      exact ⟨e, he, e.injective, j, (range_comp _ _).symm.trans hj.symm⟩
  refine ⟨fun s h => ?_, fun s h => ?_⟩
  · obtain ⟨e, he, hi, j, h⟩ := key (δ := fun i => torusTwist ∘ upperCircle i) h
    exact TorusLines.image_longitude_ne he hi 0 j (finger_eq j ▸ h)
  · obtain ⟨e, he, hi, j, h⟩ := key (δ := fun i => torusTwist' ∘ lowerCircle i) h
    exact TorusLines.image_meridian_ne he hi 0 j (finger'_eq j ▸ h)

end StatementNotions.FingerVertex

end
