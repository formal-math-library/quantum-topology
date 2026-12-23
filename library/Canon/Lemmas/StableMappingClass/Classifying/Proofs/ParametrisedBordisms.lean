/-
The parametrised members of a space of morphisms form a contractible simplicial set.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Homology
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.ParametrisedStructures
import Canon.Lemmas.StableMappingClass.Classifying.StructureExtension

/-!
# The homology of a component of the morphisms of complex lines

The parametrised members are the families of embeddings with a structure of complex lines that is
the fixed one near the boundary; embeddings and structures extend from boundary hyperplanes, so
these form a trivially fibrant simplicial set.  With the free action of the families of
diffeomorphisms this identifies the homology of the component with that of the mapping class
group.

## Main definitions

* `StableMappingClass.Classifying.Marking.structuredClass`: structured families of embeddings.

## Main results

* `StableMappingClass.Classifying.Marking.trivialFibrations_paramSSet`
* `StableMappingClass.Classifying.Marking.exists_isHomologyIso`
-/

open CategoryTheory Bundle Set Filter Topology Function HigherBord CobordismProgram Opposite
open CartesianMonoidalCategory (toUnit)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Classifying

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {l m : ℕ}
  {A B : CobObj ComplexModel ComplexFibre 2 0}

omit [T2Space S] [CompactSpace S] in
/-- An open and closed set of interior points avoiding a neighbourhood of the boundary is empty. -/
theorem eq_empty_of_isClopen [PreconnectedSpace S] (hb : ((𝓡∂ 2).boundary S).Nonempty)
    {N : Set {p : S // p ∉ (𝓡∂ 2).boundary S}} (hN : IsClopen N) {s : ExtSimplex l}
    {O : Set (S × ExtSimplex l)} (hO : IsOpen O)
    (hOb : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, (b, s) ∈ O) (hNO : ∀ p ∈ N, (p.1, s) ∉ O) : N = ∅ := by
  have hbd : IsClosed ((𝓡∂ 2).boundary S) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)
  have hop : IsOpen (Subtype.val '' N : Set S) :=
    hbd.isOpen_compl.isOpenMap_subtype_val N hN.2
  have hcl : IsClosed (Subtype.val '' N : Set S) := by
    refine isClosed_of_closure_subset fun q hq => ?_
    by_cases hqb : q ∈ (𝓡∂ 2).boundary S
    · have hn : {p | (p, s) ∈ O} ∈ 𝓝 q :=
        (hO.preimage (continuous_id.prodMk continuous_const)).mem_nhds (hOb q hqb s)
      obtain ⟨p, hp, p', hp', rfl⟩ := mem_closure_iff_nhds.1 hq _ hn
      exact absurd hp (hNO p' hp')
    · refine ⟨⟨q, hqb⟩, hN.1.closure_subset ?_, rfl⟩
      exact closure_subtype.2 hq
  rcases isClopen_iff.1 ⟨hcl, hop⟩ with h | h
  · exact Set.image_eq_empty.1 h
  · obtain ⟨q, hq⟩ := hb
    obtain ⟨p, -, hp⟩ := h.ge (mem_univ q)
    exact absurd (hp ▸ hq) p.2

/-- The base of the fields is paracompact. -/
theorem paracompactSpace_slabBase :
    SigmaCompactSpace (SlabBase S l) ∧ ParacompactSpace (SlabBase S l) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have : SecondCountableTopology (ExtSimplex l) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology {p : S // p ∉ (𝓡∂ 2).boundary S} :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (SlabBase S l) :=
    inferInstanceAs (SecondCountableTopology ({p : S // p ∉ (𝓡∂ 2).boundary S} × ExtSimplex l))
  have : SigmaCompactSpace (SlabBase S l) := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact ⟨this, paracompact_of_locallyCompact_sigmaCompact⟩

namespace Marking

variable (K : Marking A B S)

variable {K} in
/-- Pullback keeps structured families. -/
theorem IsStructured.comp_map {φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ}
    {T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)} (h : K.IsStructured φ T)
    (f : Fin (m + 1) → Fin (l + 1)) :
    K.IsStructured (fun p s => φ p (ExtSimplex.map f s))
      fun z => T (z.1, ExtSimplex.map f z.2) := by
  refine ⟨h.embedding.comp_map f, h.isStructure.comp_map f, fun b hb s => ?_⟩
  have hc : Continuous fun w : S × ExtSimplex m => (w.1, ExtSimplex.map f w.2) :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)
  filter_upwards [(hc.continuousAt (x := (b, s))).eventually (h.near b hb _)] with w hw z hz
  rw [hw (z.1, ExtSimplex.map f z.2) (by rw [← hz]), K.baseStructure_map f z]

/-- The class of structured families of embeddings, the structure put to zero on the boundary. -/
def structuredClass :
    FamilyClass S (((ℕ → ℝ) × ℝ) × (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ))) where
  good _ g := K.IsStructured (fun p s => (g p s).1) (fun z => (g z.1.1 z.2).2) ∧
    ∀ p ∈ (𝓡∂ 2).boundary S, ∀ s, (g p s).2 = 0
  good_map f _ h := ⟨h.1.comp_map f, fun p hp _ => h.2 p hp _⟩

/-- The fixed member as a structured family. -/
theorem isStructured_base (l : ℕ) :
    K.IsStructured (fun p _ => toInfinity (K.emb.toFun p)) (K.baseStructure l) :=
  ⟨K.emb.isEmbeddingFamily_const, (K.baseStructure_spec l).1,
    fun _ _ _ => Eventually.of_forall fun _ _ _ => rfl⟩

/-- The field of the planes of the surface at the vertex. -/
def baseField : PlaneField {p : S // p ∉ (𝓡∂ 2).boundary S}
    ((Fin K.emb.dim → ℝ) × (Fin 1 → ℝ)) :=
  (K.isSlabEmbedding_refFamily 0).field.pullback
    (h := fun p => ((p, ExtSimplex.vertex 0) : SlabBase S 0))
    (continuous_id.prodMk continuous_const)

omit [T2Space S] [CompactSpace S] in
/-- A structure over an extended simplex is one on the product field. -/
theorem isStructure_baseField {T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hT : K.IsRefStructure T) :
    (K.baseField.constField l).IsStructure fun z => (K.isSlabEmbedding_refFamily l).frameHom T z :=
  ⟨hT.continuous, PlaneField.IsStructure.injective hT, hT.complexJ_mem⟩

omit [T2Space S] [CompactSpace S] in
/-- A structure on the product field gives one over the extended simplex. -/
theorem exists_isRefStructure
    {L : ∀ z : SlabBase S l, (K.baseField.constField l).plane z →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hL : (K.baseField.constField l).IsStructure L) :
    ∃ T, K.IsRefStructure T ∧ ∀ z, (K.isSlabEmbedding_refFamily l).frameHom T z = L z := by
  let T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ) := fun z =>
    L z ∘ₗ (LinearEquiv.ofInjective (slabDifferential (K.refFamily l) z).toLinearMap
      ((K.isSlabEmbedding_refFamily l).injective_slabDifferential z)).toLinearMap
  have e : (K.isSlabEmbedding_refFamily l).frameHom T = L := funext fun z => LinearMap.ext fun v =>
    congrArg (L z) (LinearEquiv.apply_symm_apply _ v)
  refine ⟨T, ?_, congrFun e⟩
  rw [IsRefStructure, e]
  exact ⟨hL.continuous, hL.injective, hL.complexJ_mem⟩

/-- The structure of the fixed member comes from the vertex. -/
theorem baseStructure_eq (z : SlabBase S l) :
    K.baseStructure l z = K.baseStructure 0 (z.1, ExtSimplex.vertex 0) := by
  rw [← K.baseStructure_map (l := 0) (m := l) (fun _ => 0) z]
  exact congrArg (fun s => K.baseStructure 0 (z.1, s)) (Subsingleton.elim _ _)

/-- Where the faces carry the fixed structure, and a cut-off. -/
theorem exists_cutoff
    (g : S → ExtSimplex (l + 1) → ((ℕ → ℝ) × ℝ) × (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)))
    (hg : ∀ j : Fin (l + 2), K.structuredClass.good l fun p s =>
      g p (ExtSimplex.map j.succAbove s)) :
    ∃ (O : Set (S × ExtSimplex (l + 1))) (c : C(S × ExtSimplex (l + 1), ℝ)),
      (IsOpen O ∧ ∀ w ∈ O, ∀ j, w.2.1 j = 0 → ∀ z : SlabBase S (l + 1),
        (z.1.1, z.2) = w → (g z.1.1 z.2).2 = K.baseStructure (l + 1) z) ∧
      (∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, (b, s) ∈ O) ∧
      (∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, c (b, s) = 0) ∧ ∀ w ∉ O, c w = 1 := by
  set T : SlabBase S (l + 1) → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ) :=
    fun z => (g z.1.1 z.2).2 with hT
  set O : Set (S × ExtSimplex (l + 1)) := interior {w | ∀ j, w.2.1 j = 0 →
    ∀ z : SlabBase S (l + 1), (z.1.1, z.2) = w → T z = K.baseStructure (l + 1) z}
  have hOb : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, (b, s) ∈ O := by
    intro b hb' s
    refine mem_interior_iff_mem_nhds.2 (eventually_all.2 fun j => ?_ :
      ∀ᶠ w : S × ExtSimplex (l + 1) in 𝓝 (b, s), ∀ j, w.2.1 j = 0 →
        ∀ z : SlabBase S (l + 1), (z.1.1, z.2) = w → T z = K.baseStructure (l + 1) z)
    by_cases hj : s.1 j = 0
    · have hc : Continuous fun w : S × ExtSimplex (l + 1) => (w.1, ExtSimplex.faceProj j w.2) :=
        continuous_fst.prodMk ((ExtSimplex.continuous_faceProj j).comp continuous_snd)
      filter_upwards [(hc.continuousAt (x := (b, s))).eventually ((hg j).1.near b hb' _)]
        with w hw h0 z hz
      subst hz
      have h1 := hw (z.1, ExtSimplex.faceProj j z.2) rfl
      rw [← K.baseStructure_map j.succAbove] at h1
      simpa only [ExtSimplex.map_faceProj j z.2 h0] using h1
    · have hc : Continuous fun w : S × ExtSimplex (l + 1) => w.2.1 j :=
        (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
      filter_upwards [(hc.continuousAt (x := (b, s))).eventually (isOpen_ne.mem_nhds hj)]
        with w hw h0
      exact absurd h0 hw
  have hbd : IsClosed ((𝓡∂ 2).boundary S) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)
  have : LocallyCompactSpace (ExtSimplex (l + 1)) :=
    (IsClosed.isClosedEmbedding_subtypeVal (isClosed_eq (continuous_finsetSum _ fun i _ =>
      continuous_apply i) continuous_const)).locallyCompactSpace
  obtain ⟨c, hc0, hc1, -⟩ := exists_continuous_zero_one_of_isClosed
    (hbd.prod (isClosed_univ (X := ExtSimplex (l + 1)))) isOpen_interior.isClosed_compl
    (Set.disjoint_left.2 fun w hw hwO => hwO (hOb w.1 hw.1 w.2) :
      Disjoint ((𝓡∂ 2).boundary S ×ˢ univ) Oᶜ)
  exact ⟨O, c, ⟨isOpen_interior, fun w hw j hj z hz => interior_subset hw j hj z hz⟩, hOb,
    fun b hb' s => hc0 ⟨hb', trivial⟩, fun w hw => hc1 hw⟩

variable [PreconnectedSpace S]

/-- **Structured families of embeddings extend from the boundary hyperplanes.** -/
theorem exists_structured_extension (hb : ((𝓡∂ 2).boundary S).Nonempty)
    (g : S → ExtSimplex (l + 1) → ((ℕ → ℝ) × ℝ) × (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)))
    (hg : ∀ j : Fin (l + 2), K.structuredClass.good l fun p s =>
      g p (ExtSimplex.map j.succAbove s)) :
    ∃ G, K.structuredClass.good (l + 1) G ∧
      ∀ (j : Fin (l + 2)) p s, s.1 j = 0 → G p s = g p s := by
  classical
  obtain ⟨Φ, hΦ, hΦg⟩ :=
    K.emb.exists_extension (fun p s => (g p s).1) fun j => (hg j).1.embedding
  set T : SlabBase S (l + 1) → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ) :=
    fun z => (g z.1.1 z.2).2 with hT
  obtain ⟨O, c, hO, hOb, hc0, hc1⟩ := K.exists_cutoff g hg
  obtain ⟨hsig, hpara⟩ := paracompactSpace_slabBase (S := S) (l := l + 1)
  have hcc : Continuous fun z : SlabBase S (l + 1) => c (z.1.1, z.2) :=
    c.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨L', hL', hL'g, hL'0⟩ := PlaneField.exists_isStructure_extension
    (P := K.baseField) (l := l)
    (L₀ := fun p => (K.isSlabEmbedding_refFamily 0).frameHom (K.baseStructure 0)
      (p, ExtSimplex.vertex 0))
    (PlaneField.IsStructure.pullback (h := fun p => ((p, ExtSimplex.vertex 0) : SlabBase S 0))
      (continuous_id.prodMk continuous_const) (K.baseStructure_spec 0).1)
    (L := fun z => (K.isSlabEmbedding_refFamily (l + 1)).frameHom T z)
    (fun j => K.isStructure_baseField (hg j).1.isStructure)
    (U := (fun z : SlabBase S (l + 1) => (z.1.1, z.2)) ⁻¹' O)
    (fun z hz j hj => by
      have e : T z = K.baseStructure 0 (z.1, ExtSimplex.vertex 0) :=
        (hO.2 _ hz j hj z rfl).trans (K.baseStructure_eq z)
      exact congrArg (fun R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ) =>
        R ∘ₗ (LinearEquiv.ofInjective (slabDifferential (K.refFamily (l + 1)) z).toLinearMap
          ((K.isSlabEmbedding_refFamily (l + 1)).injective_slabDifferential z)).symm.toLinearMap) e)
    (fun s N hN hNU => eq_empty_of_isClopen hb hN (s := s) (O := O) hO.1 hOb hNU)
    (χ := fun z => max 0 (2 * c (z.1.1, z.2) - 1))
    (continuous_const.max ((continuous_const.mul hcc).sub continuous_const))
    (fun z hz => by
      simp only [hc1 (z.1.1, z.2) hz]
      norm_num)
  obtain ⟨T', hT', hT'L⟩ := K.exists_isRefStructure hL'
  have hcomp : ∀ z (R R' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)),
      R ∘ₗ (LinearEquiv.ofInjective (slabDifferential (K.refFamily (l + 1)) z).toLinearMap
          ((K.isSlabEmbedding_refFamily (l + 1)).injective_slabDifferential z)).symm.toLinearMap =
        R' ∘ₗ (LinearEquiv.ofInjective (slabDifferential (K.refFamily (l + 1)) z).toLinearMap
          ((K.isSlabEmbedding_refFamily (l + 1)).injective_slabDifferential z)).symm.toLinearMap →
      R = R' := fun z R R' h => LinearMap.ext fun u => by
    simpa using LinearMap.congr_fun h (LinearEquiv.ofInjective
      (slabDifferential (K.refFamily (l + 1)) z).toLinearMap
      ((K.isSlabEmbedding_refFamily (l + 1)).injective_slabDifferential z) u)
  refine ⟨fun p s => (Φ p s, if hp : p ∉ (𝓡∂ 2).boundary S then T' (⟨p, hp⟩, s) else 0),
    ⟨⟨hΦ, ?_, fun b hb' s => ?_⟩, fun p hp s => dif_neg (not_not.2 hp)⟩, fun j p s hs => ?_⟩
  · rw [show (fun z : SlabBase S (l + 1) => if hp : z.1.1 ∉ (𝓡∂ 2).boundary S then
      T' (⟨z.1.1, hp⟩, z.2) else 0) = T' from funext fun z => dif_pos z.1.2]
    exact hT'
  · have hev : ∀ᶠ w : S × ExtSimplex (l + 1) in 𝓝 (b, s), c w < 1 / 2 :=
      c.continuous.continuousAt.eventually_lt continuousAt_const
        (by rw [hc0 b hb' s]; norm_num)
    filter_upwards [hev] with w hw z hz
    subst hz
    have h0 := hL'0 z (max_eq_left (by linarith))
    rw [← hT'L] at h0
    rw [dif_pos z.1.2, K.baseStructure_eq z]
    exact hcomp z _ _ h0
  · refine Prod.ext (hΦg j p s hs) ?_
    by_cases hp : p ∈ (𝓡∂ 2).boundary S
    · have h := (hg j).2 p hp (ExtSimplex.faceProj j s)
      simp only [ExtSimplex.map_faceProj j s hs] at h
      simp [h, hp]
    · have h := hL'g j (⟨p, hp⟩, s) hs
      rw [← hT'L] at h
      simp only [dif_pos hp]
      exact hcomp (⟨p, hp⟩, s) _ _ h

omit [PreconnectedSpace S] in
/-- The structured family of a parametrised member. -/
theorem exists_structuredFamily {D : SimplexCategoryᵒᵖ} (x : K.paramSSet.obj D) :
    ∃ y : K.structuredClass.toSSet.obj D, (∀ p s, (y.1 p s).1 = x.1.1 p s) ∧
      K.openPart x.1.2 = structGraph (fun p s => (y.1 p s).1) fun z => (y.1 z.1.1 z.2).2 := by
  classical
  obtain ⟨T, hT, hTG⟩ := x.2.exists_isStructured
  have e : (fun z : SlabBase S D.unop.len => if hp : z.1.1 ∉ (𝓡∂ 2).boundary S then
      T (⟨z.1.1, hp⟩, z.2) else 0) = T := funext fun z => dif_pos z.1.2
  refine ⟨⟨fun p s => (x.1.1 p s, if hp : p ∉ (𝓡∂ 2).boundary S then T (⟨p, hp⟩, s) else 0),
    ⟨?_, fun p hp s => dif_neg (not_not.2 hp)⟩⟩, fun p s => rfl, ?_⟩
  · show K.IsStructured _ (fun z : SlabBase S D.unop.len => _)
    rw [e]
    exact hT
  · show K.openPart x.1.2 = structGraph x.1.1 (fun z : SlabBase S D.unop.len => _)
    rw [e]
    exact hTG

omit [PreconnectedSpace S] in
/-- A structured family is determined by the embeddings and the graph. -/
theorem structuredFamily_ext {D : SimplexCategoryᵒᵖ} {y y' : K.structuredClass.toSSet.obj D}
    (hφ : ∀ p s, (y.1 p s).1 = (y'.1 p s).1)
    (hG : structGraph (fun p s => (y.1 p s).1) (fun z => (y.1 z.1.1 z.2).2) =
      structGraph (fun p s => (y'.1 p s).1) fun z => (y'.1 z.1.1 z.2).2) : y = y' := by
  have e : (fun p s => (y'.1 p s).1) = fun p s => (y.1 p s).1 :=
    funext fun p => funext fun s => (hφ p s).symm
  rw [e] at hG
  have hT := y.2.1.isStructure.eq_of_structGraph_eq y.2.1.embedding hG
  refine Subtype.ext (funext fun p => funext fun s => Prod.ext (hφ p s) ?_)
  by_cases hp : p ∈ (𝓡∂ 2).boundary S
  · rw [y.2.2 p hp, y'.2.2 p hp]
  · exact congrFun hT (⟨p, hp⟩, s)

omit [PreconnectedSpace S] in
/-- The parametrised member of a structured family. -/
theorem exists_paramMember {D : SimplexCategoryᵒᵖ} (y : K.structuredClass.toSSet.obj D) :
    ∃ x : K.paramSSet.obj D, (∀ p s, x.1.1 p s = (y.1 p s).1) ∧
      K.openPart x.1.2 = structGraph (fun p s => (y.1 p s).1) fun z => (y.1 z.1.1 z.2).2 :=
  y.2.1.exists_isParametrised.elim fun G hG => ⟨⟨(_, G), hG.1⟩, fun _ _ => rfl, hG.2⟩

omit [PreconnectedSpace S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] in
/-- A parametrised member is determined by the embeddings and the part between the ends. -/
theorem paramMember_ext {D : SimplexCategoryᵒᵖ} {x x' : K.paramSSet.obj D}
    (hφ : ∀ p s, x.1.1 p s = x'.1.1 p s) (hG : K.openPart x.1.2 = K.openPart x'.1.2) : x = x' :=
  Subtype.ext (Prod.ext (funext fun p => funext fun s => hφ p s)
    (K.eq_of_openPart_eq x.2.2.1 x'.2.2.1 hG))

/-- **The parametrised members form a trivially fibrant simplicial set.** -/
theorem trivialFibrations_paramSSet (hb : ((𝓡∂ 2).boundary S).Nonempty) :
    SSet.trivialFibrations (toUnit K.paramSSet) := by
  classical
  have hK : SSet.trivialFibrations (toUnit K.structuredClass.toSSet) :=
    FamilyClass.trivialFibrations_toUnit _
      ⟨fun p _ => (toInfinity (K.emb.toFun p), if hp : p ∉ (𝓡∂ 2).boundary S then
        K.baseStructure 0 (⟨p, hp⟩, ExtSimplex.vertex 0) else 0), by
        refine ⟨?_, fun p hp s => dif_neg (not_not.2 hp)⟩
        rw [show (fun z : SlabBase S 0 => if hp : z.1.1 ∉ (𝓡∂ 2).boundary S then
          K.baseStructure 0 (⟨z.1.1, hp⟩, ExtSimplex.vertex 0) else 0) = K.baseStructure 0 from
          funext fun z => (dif_pos z.1.2).trans (K.baseStructure_eq z).symm]
        exact K.isStructured_base 0⟩
      fun l g hg => K.exists_structured_extension hb g hg
  choose y hy₁ hy₂ using fun (D : SimplexCategoryᵒᵖ) (x : K.paramSSet.obj D) =>
    K.exists_structuredFamily x
  choose x hx₁ hx₂ using fun (D : SimplexCategoryᵒᵖ) (y : K.structuredClass.toSSet.obj D) =>
    K.exists_paramMember y
  let fwd : K.paramSSet ⟶ K.structuredClass.toSSet :=
    { app := fun D => ↾fun a => y D a
      naturality := fun {D D'} θ => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        refine K.structuredFamily_ext (fun p s => ?_) ?_
        · exact (hy₁ D' _ p s).trans (hy₁ D a p (ExtSimplex.map θ.unop.toOrderHom s)).symm
        · refine (hy₂ D' _).symm.trans ?_
          refine Eq.trans ?_ (preimage_map_structGraph (fun p s => ((y D a).1 p s).1)
            (fun z => ((y D a).1 z.1.1 z.2).2) θ.unop.toOrderHom)
          rw [← hy₂ D a]
          rfl }
  let back : K.structuredClass.toSSet ⟶ K.paramSSet :=
    { app := fun D => ↾fun a => x D a
      naturality := fun {D D'} θ => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        refine K.paramMember_ext (fun p s => ?_) ?_
        · exact (hx₁ D' _ p s).trans (hx₁ D a p (ExtSimplex.map θ.unop.toOrderHom s)).symm
        · refine (hx₂ D' _).trans ?_
          refine (preimage_map_structGraph (fun p s => (a.1 p s).1)
            (fun z => (a.1 z.1.1 z.2).2) θ.unop.toOrderHom).symm.trans ?_
          rw [← hx₂ D a]
          rfl }
  have hfb : fwd ≫ back = 𝟙 _ := by
    refine NatTrans.ext (funext fun D => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact K.paramMember_ext (fun p s => (hx₁ D _ p s).trans (hy₁ D a p s))
      ((hx₂ D _).trans (hy₂ D a).symm)
  rw [SSet.trivialFibrations_toUnit_iff_boundary] at hK ⊢
  intro n φ
  obtain ⟨z, hz⟩ := hK n (φ ≫ fwd)
  refine ⟨z ≫ back, ?_⟩
  rw [← Category.assoc, hz, Category.assoc, hfb, Category.comp_id]

variable (k : Type) [CommRing k] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **The parametrised members have the homology of the mapping class group, when families of
diffeomorphisms fill.** -/
theorem exists_isHomologyIso (hb : ((𝓡∂ 2).boundary S).Nonempty) (h : FillsDiffeoFamilies o) :
    ∃ f : (K.paramComponent : SSet.{0}) ⟶ barSSet (Surface.Mod o (∅ : Set S)),
      (K.simplicialAction o hb).freeQuotient.IsClassifying f ∧ IsHomologyIso k f :=
  (K.simplicialAction o hb).exists_isHomologyIso k (K.trivialFibrations_paramSSet hb)
    (K.trivialFibrations_kernel hb h)

end Marking

end StableMappingClass.Classifying
