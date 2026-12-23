/-
A Y-clasper beside a circle of the 3-sphere whose surgery changes the manifold.
-/
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.Clasper.FramedSurgeryResult
import Canon.Lemmas.Clasper.NullExample
import Canon.Lemmas.Clasper.TwistedYHomology
import Canon.Manifold3.FiniteType

/-!
# The Y-clasper with twisted leaves beside a circle

The Y-clasper with twisted leaves `Clasper.twistedY`, seen in the complement of a distant circle.
Its leaves lie in a convex slab of space which misses the circle.  Surgery on it turns the pair of
the 3-sphere and the circle into a knot of an integral homology sphere which is not simply
connected.

## Main definitions and results

* `StatementNotions.NullType.twistedFarY`: the clasper.
* `StatementNotions.NullType.isYGraph_twistedFarY`: it is a Y-clasper.
* `StatementNotions.NullType.linkingHomology_eq_one_of_twistedFarY`: a curve in one of its leaves is
  null-homologous in the complement of the circle.
* `StatementNotions.NullType.exists_link_of_isFramedSurgery`: the image of a link under a surgery
  away from it.
* `StatementNotions.NullType.exists_isFramedSurgery_twistedFarY`: surgery on the clasper.
-/

open Clasper Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

/-- The chart domains of the Y-clasper with twisted leaves lie at heights less than `1`. -/
theorem abs_fst_twistedYChart_lt_one (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) : |(twistedYChart c p).1| < 1 := by
  rcases c with k | d | v
  · have hq := abs_fst_lt_one_of_mem_leafDomain (leafTwist_mem (show p ∈ leafDomain from hp)).1
    show |(slotRot k (stdFlip false (leafTwist p))).1| < 1
    simpa [slotRot, stdFlip] using hq
  · exact d.elim0
  · exact abs_fst_lt_one_of_mem_nodeDomain (show p ∈ nodeDomain from hp)

/-- The charts of the Y-clasper with twisted leaves miss the far circle. -/
theorem twistedYChart_notMem (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    modelToSphere (twistedYChart c p) ∉ farKnot.toSphere.carrier :=
  (flatY_avoid (abs_fst_twistedYChart_lt_one c hp)).1

/-- The charts of the Y-clasper with twisted leaves form an atlas in the model space, in the
complement of the far circle. -/
theorem isAtlas_twistedYChart_far :
    IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (modelToSphere ⁻¹' farKnot.toSphere.carrier)
      (fun k : Fin 3 => flatYChart (Sum.inl k) '' (leafTwist '' stdAnnulus))
      (fun d : Fin 0 => d.elim0) (fun _ : Fin 1 => stdDisc)
      (fun k : Fin 3 => slotRot k '' stdBand) flatYEnds (fun _ => false) twistedYChart :=
  (isAtlas_flatY _
    (fun k p hp => (flatY_avoid (p := slotRot k (stdFlip false p))
      (by simpa [slotRot, stdFlip] using abs_fst_lt_one_of_mem_leafDomain hp)).1)
    fun _ hp => (flatY_avoid (abs_fst_lt_one_of_mem_nodeDomain hp)).1).precomp_leaves
    (fun _ hp => (leafTwist_mem hp).1) contMDiffOn_leafTwist injOn_leafTwist
    (fun _ hp => preservesAt_leafTwist hp) fun _ hp => leafTwist_of_mem_stdStrip hp

/-- The Y-clasper with twisted leaves in the complement of the far circle. -/
def twistedFarY : GraphClasper (Manifold.sphereOrientation 3) farKnot.toSphere.carrier :=
  ({ numLeaves := 3
     numDiskLeaves := 0
     numNodes := 1
     numEdges := 3
     leaf := fun k => flatYChart (Sum.inl k) '' (leafTwist '' stdAnnulus)
     diskLeaf := fun d => d.elim0
     node := fun _ => stdDisc
     edge := fun k => slotRot k '' stdBand
     exists_atlas' := ⟨flatYEnds, fun _ => false, twistedYChart, isAtlas_twistedYChart_far⟩ } :
    GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (modelToSphere ⁻¹' farKnot.toSphere.carrier)).map (Manifold.sphereOrientation 3)
    farKnot.toSphere.carrier modelToSphere contMDiff_modelToSphere injective_modelToSphere
    preserves_modelToSphere (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    fun _ => Iff.rfl

/-- Its atlas. -/
theorem isAtlas_twistedFarY :
    IsAtlas (Manifold.sphereOrientation 3) farKnot.toSphere.carrier twistedFarY.leaf
      twistedFarY.diskLeaf twistedFarY.node twistedFarY.edge flatYEnds (fun _ => false)
      (fun c => modelToSphere ∘ twistedYChart c) :=
  isAtlas_twistedYChart_far.map contMDiff_modelToSphere injective_modelToSphere
    preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) fun _ => Iff.rfl

/-- It has the surface of `Clasper.twistedY`. -/
theorem carrier_twistedFarY : twistedFarY.carrier = twistedY.carrier := rfl

/-- It is a Y-clasper. -/
theorem isYGraph_twistedFarY : twistedFarY.IsYGraph :=
  ⟨rfl, rfl, rfl, carrier_twistedFarY ▸ isConnected_twistedY_carrier⟩

/-- A curve of the slab at heights less than `1` is null-homologous in the complement of the far
circle: the slab is convex and misses the circle. -/
theorem linkingHomology_eq_one_of_slab
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h0 : ∀ t, L 0 t = farKnot.toSphere 0 t)
    (h1 : ∀ t, ∃ p : ℝ × ℂ, |p.1| < 1 ∧ L 1 t = modelToSphere p) :
    Manifold3.linkingHomology L (show (0 : Fin 2) ≠ 1 by decide) = 1 := by
  let S : Set (ℝ × ℂ) := {p | |p.1| < 1}
  have hS : Convex ℝ S := by
    have : S = Ioo (-1) 1 ×ˢ univ := by
      ext p
      simp [S, abs_lt]
    rw [this]
    exact (convex_Ioo _ _).prod convex_univ
  have : ContractibleSpace S := hS.contractibleSpace ⟨(0, 0), by simp [S]⟩
  have hav : ∀ x : S, modelToSphere x ∈ (range (L 0))ᶜ := fun x ⟨t, ht⟩ =>
    (flatY_avoid x.2).1 (mem_iUnion.2 ⟨0, t, (h0 t).symm.trans ht⟩)
  let φ : C(S, ↥(range (L 0))ᶜ) := ⟨fun x => ⟨modelToSphere x, hav x⟩,
    (contMDiff_modelToSphere.continuous.comp continuous_subtype_val).subtype_mk _⟩
  choose c hc hLc using h1
  have hcc : Continuous c := by
    rw [isEmbedding_modelToSphere.continuous_iff, show modelToSphere ∘ c = L 1 from
      funext fun t => (hLc t).symm]
    exact (L.contMDiff 1).continuous
  let p : Path (⟨c 0, hc 0⟩ : S) ⟨c 0, hc 0⟩ :=
    { toFun := fun s => ⟨c (2 * Real.pi * s), hc _⟩
      continuous_toFun := (hcc.comp (by fun_prop)).subtype_mk _
      source' := by simp
      target' := by
        refine Subtype.ext (injective_modelToSphere ?_)
        show modelToSphere (c (2 * Real.pi * (1 : unitInterval))) = modelToSphere (c 0)
        rw [← hLc, ← hLc]
        simpa using L.periodic 1 0 }
  have hp : p.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  have hb : Manifold3.linkingBase L (show (0 : Fin 2) ≠ 1 by decide) = φ ⟨c 0, hc 0⟩ :=
    Subtype.ext (hLc 0)
  have heq : Manifold3.componentLoop L (show (0 : Fin 2) ≠ 1 by decide) =
      (p.map φ.continuous).cast hb hb :=
    Path.ext (funext fun _ => Subtype.ext (hLc _))
  have : (Manifold3.componentLoop L (show (0 : Fin 2) ≠ 1 by decide)).Homotopic (Path.refl _) := by
    rw [heq]
    obtain ⟨F⟩ := hp.map φ
    exact ⟨(F.pathCast hb hb).cast rfl (Path.ext (funext fun _ => hb.symm))⟩
  rw [Manifold3.linkingHomology, Path.Homotopic.Quotient.eq.2 this]
  exact map_one _

/-- A curve in a leaf of the Y-clasper with twisted leaves is null-homologous in the complement of
the far circle. -/
theorem linkingHomology_eq_one_of_twistedFarY
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h0 : ∀ t, L 0 t = farKnot.toSphere 0 t) {l : Fin 3} (h1 : ∀ t, L 1 t ∈ twistedFarY.leaf l) :
    Manifold3.linkingHomology L (show (0 : Fin 2) ≠ 1 by decide) = 1 := by
  refine linkingHomology_eq_one_of_slab h0 fun t => ?_
  obtain ⟨p, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hp⟩ := h1 t
  exact ⟨_, abs_fst_twistedYChart_lt_one (Sum.inl l) (show q ∈ leafDomain from
    ⟨Or.inl ⟨by simp [hq.1.1], lt_of_le_of_lt hq.1.2.1 (by norm_num)⟩,
      lt_of_lt_of_le (by norm_num) hq.2⟩), hp.symm⟩

/-- A link in the complement of framed solid tori is carried to a link of the result of the
surgery. -/
theorem exists_link_of_isFramedSurgery {m : ℕ} {ι : Type*} {M N : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
    {κ : ι → ℝ × ℂ → M} {f : M → N} {ν : ι → ℝ × ℂ → N} (h : IsFramedSurgery o κ o' f ν)
    (K : Knot.Link (𝓡 3) M m) (hK : ∀ i t, K i t ∉ GraphClasper.tubeCores κ) :
    ∃ K' : Knot.Link (𝓡 3) N m, ∀ i t, K' i t = f (K i t) := by
  have ho : IsOpen (GraphClasper.tubeCores κ)ᶜ := h.1.isCompact_tubeCores.isClosed.isOpen_compl
  have hf : ∀ i t, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (K i t) := fun i t =>
    (h.2.1 _ (hK i t)).contMDiffAt (ho.mem_nhds (hK i t))
  have hd : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => f (K i t)) t =
      (mfderiv (𝓡 3) (𝓡 3) f (K i t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t) := fun i t =>
    mfderiv_comp t ((hf i t).mdifferentiableAt (by simp))
      ((K.contMDiff i).mdifferentiableAt (by simp))
  refine ⟨{ toFun := fun i t => f (K i t)
            contMDiff' := fun i t => (hf i t).comp t (K.contMDiff i t)
            periodic' := fun i t => congrArg f (K.periodic i t)
            mfderiv_ne_zero' := fun i t h0 => K.mfderiv_ne_zero i t ?_
            injective' := fun i j s t hst => K.injective (h.2.2.1 (hK i s) (hK j t) hst) },
    fun _ _ => rfl⟩
  rw [hd] at h0
  refine ContinuousLinearMap.ext fun v =>
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.1 _ (hK i t))).1 ?_
  exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v) h0).trans (map_zero _).symm

/-- **Surgery on the Y-clasper with twisted leaves** in the complement of the far circle turns the
3-sphere into an integral homology sphere which is not simply connected, and the circle into a knot
of it. -/
theorem exists_isFramedSurgery_twistedFarY :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (K' : Knot.Link (𝓡 3) N.carrier 1)
      (U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (κ : Fin 3 × Bool → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier)
      (ν : Fin 3 × Bool → ℝ × ℂ → N.carrier),
      twistedFarY.IsSurgeryTube U κ ∧ (∀ t, farKnot.toSphere 0 t ∉ U) ∧
        IsFramedSurgery (Manifold.sphereOrientation 3) κ N.orientation f ν ∧
        (∀ t, K' 0 t = f (farKnot.toSphere 0 t)) ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧ ¬ SimplyConnectedSpace N.carrier := by
  obtain ⟨N, c, e, L, T, hT, hs, hr⟩ := exists_isSurgeryResult_twistedY
  obtain ⟨f, ν, hf⟩ := exists_isFramedSurgery_of_isOrientedDehnSurgery hs
  set U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⋃ a, (modelToSphere ∘ twistedYChart a) '' chartDomain a with hU
  set κ : Fin 3 × Bool → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y =>
    placeTube (fun a => modelToSphere ∘ twistedYChart a) discCompress (flatYEnds.symm y) with hκ
  have hκT : (fun y => (T (e.symm y) : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = κ := by
    funext y
    rw [hT, Equiv.apply_symm_apply]
  have hfκ : IsFramedSurgery (Manifold.sphereOrientation 3) κ N.orientation f
      fun y => ν (e.symm y) := hκT ▸ hf.reindex e.symm
  have hKU : ∀ t, farKnot.toSphere 0 t ∉ U := fun t ht => by
    obtain ⟨a, q, hq, hqt⟩ := mem_iUnion.1 ht
    exact twistedYChart_notMem a hq (mem_iUnion.2 ⟨0, t, hqt.symm⟩)
  have hκU : ∀ y q, κ y q ∈ U := fun y q => mem_iUnion.2 ⟨endConstituent (flatYEnds.symm y), _,
    slotRot_stdTube_discMap_mem isDiscCompression_discCompress _ q, rfl⟩
  have htube : twistedFarY.IsSurgeryTube U κ :=
    ⟨flatYEnds, fun _ => false, _, isAtlas_twistedFarY, rfl, fun x t w hw =>
      (congrArg (fun z => placeTube (fun a => modelToSphere ∘ twistedYChart a) discCompress z
        (t, w)) (flatYEnds.symm_apply_apply x)).trans
          (placeTube_of_norm_le_one _ isDiscCompression_discCompress x t hw)⟩
  obtain ⟨K', hK'⟩ := exists_link_of_isFramedSurgery hfκ farKnot.toSphere fun i t ht => by
    obtain ⟨y, s, hs⟩ := mem_iUnion.1 ht
    obtain rfl := Subsingleton.elim i 0
    exact hKU t (hs ▸ hκU y _)
  exact ⟨N, K', U, κ, f, _, htube, hKU, hfκ, hK' 0,
    (hr.isIntegralHomologySphere_iff isConnected_twistedY_carrier isAllowable_twistedY).1
      HomologySphere.isIntegralHomologySphere_unitSphere,
    not_simplyConnectedSpace_of_isOrientedDehnSurgery_twistedY isDiscCompression_discCompress
      hT hs⟩

end StatementNotions.NullType
