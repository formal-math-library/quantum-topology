/-
Parametrised members as families of embeddings with a structure of complex lines.
-/
import Canon.Lemmas.CobordismProgram.StructuredFamily.Support
import Canon.Lemmas.StableMappingClass.Classifying.BordismParts
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Parametrisations
import Canon.Lemmas.StableMappingClass.Classifying.StructureGraphs
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Parametrised members as structured embeddings

Between the ends a parametrised member of the morphisms in the category of complex lines is the
graph of a unique structure of complex lines on the planes of the surface, which is the one of the
fixed member near the boundary.  Conversely a family of embeddings with such a structure is a
parametrised member.

## Main definitions

* `StableMappingClass.Classifying.Marking.IsRefStructure`: structures on the planes of the surface.
* `StableMappingClass.Classifying.Marking.baseStructure`: that of the fixed member.
* `StableMappingClass.Classifying.Marking.IsStructured`: embeddings with a structure.

## Main results

* `StableMappingClass.Classifying.Marking.IsParametrised.exists_isStructured`
* `StableMappingClass.Classifying.Marking.IsStructured.exists_isParametrised`
-/

open Bundle Set Filter Topology Function HigherBord CobordismProgram
open CobordismProgram.TangentialFibre (vec)
open StableMappingClass.PositiveBoundary (slice slice_preimage_map mem_slice_iff)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {l m : ℕ}

/-- The differential depends on the member near the point alone. -/
theorem infDifferential_congr {φ φ' : S → ExtSimplex l → (ℕ → ℝ) × ℝ} {z : SlabBase S l}
    (h : ∀ᶠ q in 𝓝 z.1.1, φ q z.2 = φ' q z.2) : infDifferential φ z = infDifferential φ' z := by
  funext u
  have key : ∀ F F' : S → ℝ, (∀ᶠ q in 𝓝 z.1.1, F q = F' q) →
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F z.1.1 u = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F' z.1.1 u := fun F F' hF =>
    DFunLike.congr_fun (show F =ᶠ[𝓝 z.1.1] F' from hF).mfderiv_eq u
  refine Prod.ext (funext fun i => ?_) (funext fun _ => ?_)
  · exact key _ _ (h.mono fun q hq => congrArg (fun p => p.1 i) hq)
  · exact key _ _ (h.mono fun q hq => congrArg Prod.snd hq)

namespace Marking

variable [IsManifold (𝓡∂ 2) ∞ S] {A B : CobObj ComplexModel ComplexFibre 2 0}
  (K : Marking A B S)

/-- The fixed embedding as a constant family. -/
def refFamily (l : ℕ) : S → ExtSimplex l → (Fin K.emb.dim → ℝ) × ℝ :=
  fun p _ => K.emb.toFun p

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The fixed embedding is in the slab. -/
theorem isSlabEmbedding_refFamily (l : ℕ) :
    IsSlabEmbedding K.emb.lower K.emb.upper (K.refFamily l) :=
  ⟨IsSmoothFamily.of_map K.emb.contMDiff, fun _ => K.emb.injective, fun _ => K.emb.immersion,
    fun p hp _ => K.emb.mem_Ioo p hp, fun p hp _ => K.notMem_Ioo p hp⟩

/-- A structure of complex lines on the planes of the surface, over an extended simplex. -/
def IsRefStructure (T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)) : Prop :=
  (K.isSlabEmbedding_refFamily l).field.IsStructure ((K.isSlabEmbedding_refFamily l).frameHom T)

variable {K} in
/-- Pullback keeps structures. -/
theorem IsRefStructure.comp_map {T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hT : K.IsRefStructure T) (f : Fin (m + 1) → Fin (l + 1)) :
    K.IsRefStructure fun z => T (z.1, ExtSimplex.map f z.2) :=
  have hc : Continuous fun z : SlabBase S m => ((z.1, ExtSimplex.map f z.2) : SlabBase S l) :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)
  ⟨IsFinitary.comp
      (h := fun x : (K.isSlabEmbedding_refFamily l).field.Point =>
        (K.isSlabEmbedding_refFamily l).frameHom T x.1.1
          ((K.isSlabEmbedding_refFamily l).field.vector x))
      hT.continuous
      (f := fun x : (K.isSlabEmbedding_refFamily m).field.Point =>
        ⟨(((x.1.1.1, ExtSimplex.map f x.1.1.2) : SlabBase S l), x.1.2), x.2⟩)
      (((hc.comp continuous_fst).prodMk continuous_snd).comp continuous_subtype_val
          |>.subtype_mk _),
    fun z => hT.injective (z.1, ExtSimplex.map f z.2),
    fun z v => hT.complexJ_mem (z.1, ExtSimplex.map f z.2) v⟩

variable {K} in
/-- A structure is injective on the tangent planes. -/
theorem IsRefStructure.injective {T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hT : K.IsRefStructure T) (z : SlabBase S l) : Injective (T z) := fun u v h => by
  have e : (⟨slabDifferential (K.refFamily l) z u, ⟨u, rfl⟩⟩ :
      (K.isSlabEmbedding_refFamily l).field.plane z) =
      ⟨slabDifferential (K.refFamily l) z v, ⟨v, rfl⟩⟩ :=
    PlaneField.IsStructure.injective hT z
        (((K.isSlabEmbedding_refFamily l).frameHom_apply T z u).trans
      (h.trans ((K.isSlabEmbedding_refFamily l).frameHom_apply T z v).symm))
  exact (K.isSlabEmbedding_refFamily l).injective_slabDifferential z (congrArg Subtype.val e)

variable {K} in
/-- Each vector is in the graph of a structure. -/
theorem IsRefStructure.exists_mem {T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hT : K.IsRefStructure T) (φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ) (z : SlabBase S l)
    (u : EuclideanSpace ℝ (Fin 2)) : ∃ q : TotalSpace ComplexModel ComplexFibre,
      ((graphPoint φ z, infDifferential φ z u), q) ∈ structGraph φ T ∧ vec q.snd = T z u := by
  have hrank : Module.rank ℝ (LinearMap.range (T z)) = (2 : ℕ) := by
    rw [← Module.finrank_eq_rank, LinearMap.finrank_range_of_inj (hT.injective z),
      finrank_euclideanSpace_fin]
  let c : ComplexLine := ⟨⟨LinearMap.range (T z), hrank⟩, fun v hv => by
    show complexJ v ∈ LinearMap.range (T z)
    replace hv : v ∈ LinearMap.range (T z) := hv
    rw [← (K.isSlabEmbedding_refFamily l).range_frameHom] at hv ⊢
    obtain ⟨w, rfl⟩ := hv
    exact hT.complexJ_mem z w⟩
  let v : ComplexFibre c := LinearEquiv.ofInjective (T z) (hT.injective z) u
  exact ⟨⟨c, v⟩, ⟨z, u, rfl, rfl, rfl⟩, rfl⟩

/-- The part of a set of triples between the two ends. -/
def openPart (G : Set (GraphInf ComplexModel ComplexFibre 1 l)) :
    Set (GraphInf ComplexModel ComplexFibre 1 l) :=
  G ∩ {z | z.1.1.2 ∈ timeSlab (fun _ => K.emb.lower) fun _ => K.emb.upper}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The times of the ends. -/
theorem constObj_time_eq (s : ExtSimplex l) :
    (constObj A l).time s = K.emb.lower ∧ (constObj B l).time s = K.emb.upper := by
  rw [constObj_time, constObj_time, K.lower_eq, K.upper_eq]
  exact ⟨rfl, rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The open slab between the constant ends. -/
theorem timeSlab_eq (l : ℕ) :
    timeSlab (constObj A l).time (constObj B l).time =
      timeSlab (fun _ => K.emb.lower) fun _ => K.emb.upper := by
  rw [show (constObj A l).time = fun _ => K.emb.lower from funext fun s => (K.constObj_time_eq s).1,
    show (constObj B l).time = fun _ => K.emb.upper from funext fun s => (K.constObj_time_eq s).2]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The part between the ends determines a bordism. -/
theorem eq_of_openPart_eq {G G' : Set (GraphInf ComplexModel ComplexFibre 1 l)}
    (h : IsHomGraph A B l G) (h' : IsHomGraph A B l G') (e : K.openPart G = K.openPart G') :
    G = G' := by
  obtain ⟨W, rfl⟩ := h
  obtain ⟨W', rfl⟩ := h'
  refine Set.ext fun z => mem_iff_mem_of_openPart W W' fun hz => ?_
  rw [K.timeSlab_eq] at hz
  exact ⟨fun hW => ((Set.ext_iff.1 e z).1 ⟨hW, hz⟩).1, fun hW => ((Set.ext_iff.1 e z).2 ⟨hW, hz⟩).1⟩

/-- The graph of the fixed member, constant over an extended simplex. -/
def baseGraph (l : ℕ) : Set (GraphInf ComplexModel ComplexFibre 1 l) :=
  GraphInf.map (fun _ => (0 : Fin 1)) ⁻¹' K.base.graph

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The fixed member is parametrised by the fixed embedding. -/
theorem isParametrised_base (l : ℕ) :
    K.IsParametrised l (fun p _ => toInfinity (K.emb.toFun p), K.baseGraph l) :=
  ⟨K.emb.isEmbeddingFamily_const, ⟨K.base.pullback fun _ => 0, rfl⟩, fun s => by
    rw [baseGraph, slice_preimage_map]
    exact K.slice_base _⟩

variable [T2Space S] [CompactSpace S]
  {x : (S → ExtSimplex l → (ℕ → ℝ) × ℝ) × Set (GraphInf ComplexModel ComplexFibre 1 l)}
  {φ φ' : S → ExtSimplex l → (ℕ → ℝ) × ℝ}
  {T T' : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)}

variable {K} in
/-- **Between the ends a parametrised member is the graph of a structure.** -/
theorem IsParametrised.exists_structure (h : K.IsParametrised l x) :
    ∃ T, K.IsRefStructure T ∧ K.openPart x.2 = structGraph x.1 T := by
  obtain ⟨hφ, ⟨W, hW⟩, hslice⟩ := h
  obtain ⟨n₀, hn₀⟩ := hφ.exists_slabModel K.notMem_Ioo
  have hfam : IsStructuredFamily ComplexModel ComplexFibre 2
      (timeSlab (fun _ => K.emb.lower) fun _ => K.emb.upper)
      (W.graph ∩ {z | z.1.1.2 ∈ timeSlab (fun _ => K.emb.lower) fun _ => K.emb.upper}) :=
    K.timeSlab_eq l ▸ W.isFamily
  obtain ⟨g, hg, hφg⟩ := hn₀ n₀ le_rfl
  have hsupp : IsSupportedBelow n₀
      (W.graph ∩ {z | z.1.1.2 ∈ timeSlab (fun _ => K.emb.lower) fun _ => K.emb.upper}) := by
    rintro z ⟨hzW, -⟩ i hi
    rw [hW] at hzW
    have hp : ((z.1.1.1, graphTime z) : (ℕ → ℝ) × ℝ) ∈ slice x.2 (graphParam z) :=
      mem_slice_iff.2 ⟨z, hzW, rfl, rfl, rfl⟩
    rw [hslice] at hp
    obtain ⟨q, hq⟩ := hp
    rw [← show (x.1 q (graphParam z)).1 = z.1.1.1 from congrArg Prod.fst hq, hφg]
    exact dif_neg (Nat.not_lt.2 hi)
  obtain ⟨M, f, -, hf, hfG⟩ :=
    hfam.exists_isFamily_of_support (isOpen_timeSlab continuous_const continuous_const) hsupp
  rw [hW] at hfG
  have hM : M = slabCarrier g := by
    ext y
    rw [← Total.toInf_injective.mem_set_image (s := M), ← image_bundleGraph f, hfG]
    constructor
    · rintro ⟨z, ⟨hzG, hzt⟩, hzy⟩
      have hz2 : z.1.1.2 = y.2 := congrArg Prod.snd hzy
      have hp : ((extendZero _ y.1, y.2.1 0) : (ℕ → ℝ) × ℝ) ∈ slice x.2 y.2.2 :=
        mem_slice_iff.2 ⟨z, hzG, congrArg Prod.fst hzy, congrFun (congrArg Prod.fst hz2) 0,
          congrArg Prod.snd hz2⟩
      rw [hslice] at hp
      obtain ⟨q, hq⟩ := hp
      have hgq : g q y.2.2 = (y.1, y.2.1 0) := toInfinity_injective ((hφg q y.2.2).symm.trans hq)
      refine ⟨(q, y.2.2), fun hb => ?_, ?_⟩
      · refine hg.notMem_Ioo q hb y.2.2 ?_
        rw [hgq]
        have hzt' : y.2 ∈ timeSlab (fun _ : ExtSimplex l => K.emb.lower) fun _ => K.emb.upper :=
          hz2 ▸ hzt
        exact hzt'
      · exact Prod.ext (congrArg (fun v : (Fin n₀ → ℝ) × ℝ => v.1) hgq)
          (Prod.ext (funext fun i => by
            rw [Subsingleton.elim i 0]
            exact congrArg (fun v : (Fin n₀ → ℝ) × ℝ => v.2) hgq) rfl)
    · rintro ⟨⟨q, s⟩, hq, rfl⟩
      have hp : x.1 q s ∈ slice x.2 s := by
        rw [hslice]
        exact mem_range_self q
      obtain ⟨z, hzG, h1, h2, h3⟩ := mem_slice_iff.1 hp
      have hzy : z.1.1 = (slabPoint g (q, s)).toInf := by
        refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) h3)
        · rw [h1, hφg]
          rfl
        · rw [Subsingleton.elim i 0]
          refine h2.trans ?_
          rw [hφg]
          rfl
      refine ⟨z, ⟨hzG, ?_⟩, hzy⟩
      show z.1.1.2 ∈ timeSlab (fun _ : ExtSimplex l => K.emb.lower) fun _ => K.emb.upper
      rw [hzy]
      exact hg.mem_Ioo q hq s
  subst hM
  obtain ⟨T, hT, hTG⟩ := hg.exists_bundleGraph_eq_structGraph hφg hf
  exact ⟨T, (K.isSlabEmbedding_refFamily l).isStructure_frameHom hg hT, hfG.symm.trans hTG⟩

omit [T2Space S] [CompactSpace S] in
variable {K} in
/-- The graph determines the structure at a point. -/
theorem IsRefStructure.eq_of_mem (hT : K.IsRefStructure T) (hφ' : K.emb.IsEmbeddingFamily l φ')
    {z : SlabBase S l} (hpt : φ z.1.1 z.2 = φ' z.1.1 z.2)
    (hdiff : infDifferential φ z = infDifferential φ' z)
    (hmem : ∀ w ∈ structGraph φ T, w.1.1 = graphPoint φ z → w ∈ structGraph φ' T') :
    T z = T' z := by
  obtain ⟨n₀, hn₀⟩ := hφ'.exists_slabModel K.notMem_Ioo
  obtain ⟨g, hg, hφg⟩ := hn₀ n₀ le_rfl
  refine LinearMap.ext fun u => ?_
  obtain ⟨q, hq, hqu⟩ := hT.exists_mem φ z u
  obtain ⟨z', u', h1, -, h3⟩ := hmem _ hq rfl
  have hp : graphPoint φ' z = graphPoint φ' z' :=
    (show graphPoint φ' z = graphPoint φ z by simp only [graphPoint, hpt]).trans
      (congrArg Prod.fst h1)
  obtain rfl := eq_of_graphPoint_eq hφ'.injective hp
  obtain rfl := hg.injective_infDifferential hφg z
    ((congrFun hdiff u).symm.trans (congrArg Prod.snd h1))
  exact hqu.symm.trans h3

omit [T2Space S] [CompactSpace S] in
variable {K} in
/-- The structure of a parametrised member is unique. -/
theorem IsRefStructure.eq_of_structGraph_eq (hT : K.IsRefStructure T)
    (hφ : K.emb.IsEmbeddingFamily l φ) (h : structGraph φ T = structGraph φ T') : T = T' :=
  funext fun _ => hT.eq_of_mem hφ rfl rfl fun _ hw _ => h ▸ hw

/-- **The structure of the fixed member.** -/
def baseStructure (l : ℕ) : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  Classical.choose (K.isParametrised_base l).exists_structure

/-- The structure of the fixed member has its graph. -/
theorem baseStructure_spec (l : ℕ) :
    K.IsRefStructure (K.baseStructure l) ∧ K.openPart (K.baseGraph l) =
      structGraph (fun p _ => toInfinity (K.emb.toFun p)) (K.baseStructure l) :=
  Classical.choose_spec (K.isParametrised_base l).exists_structure

/-- The structure of the fixed member is constant. -/
theorem baseStructure_map (f : Fin (m + 1) → Fin (l + 1)) (z : SlabBase S m) :
    K.baseStructure l (z.1, ExtSimplex.map f z.2) = K.baseStructure m z := by
  refine congrFun (((K.baseStructure_spec l).1.comp_map f).eq_of_structGraph_eq
    K.emb.isEmbeddingFamily_const ?_) z
  refine (preimage_map_structGraph (fun p _ => toInfinity (K.emb.toFun p)) (K.baseStructure l)
    f).symm.trans ?_
  rw [← (K.baseStructure_spec l).2, ← (K.baseStructure_spec m).2]
  ext w
  exact and_congr (Iff.of_eq (congrArg (· ∈ K.base.graph)
    (GraphInf.map_comp f (fun _ => (0 : Fin 1)) w).symm)) Iff.rfl

/-- A family of embeddings with a structure that is the fixed one near the boundary. -/
structure IsStructured (φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ)
    (T : SlabBase S l → EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℕ →₀ ℝ)) : Prop where
  /-- The family is one of embeddings. -/
  embedding : K.emb.IsEmbeddingFamily l φ
  /-- The field is a structure. -/
  isStructure : K.IsRefStructure T
  /-- The structure is the fixed one near the boundary. -/
  near : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s : ExtSimplex l, ∀ᶠ w : S × ExtSimplex l in 𝓝 (b, s),
    ∀ z : SlabBase S l, (z.1.1, z.2) = w → T z = K.baseStructure l z

variable {K} in
/-- **A parametrised member is a structured family of embeddings.** -/
theorem IsParametrised.exists_isStructured (h : K.IsParametrised l x) :
    ∃ T, K.IsStructured x.1 T ∧ K.openPart x.2 = structGraph x.1 T := by
  obtain ⟨T, hT, hTG⟩ := h.exists_structure
  refine ⟨T, ⟨h.1, hT, fun b hb s => ?_⟩, hTG⟩
  obtain ⟨W, hW⟩ := h.2.1
  obtain ⟨W₀, hW₀⟩ := (K.isParametrised_base l).2.1
  replace hW₀ : W₀.graph = K.baseGraph l := hW₀
  obtain ⟨εl, hεl, hεl0, hl⟩ := W.collar_left
  obtain ⟨εr, hεr, hεr0, hr⟩ := W.collar_right
  obtain ⟨δl, hδl, hδl0, hl₀⟩ := W₀.collar_left
  obtain ⟨δr, hδr, hδr0, hr₀⟩ := W₀.collar_right
  have ht : Continuous fun w : S × ExtSimplex l => (K.emb.toFun w.1).2 :=
    continuous_snd.comp (K.emb.contMDiff.continuous.comp continuous_fst)
  -- near each boundary point the two graphs are the same
  have hev : ∀ᶠ w in 𝓝 (b, s), ∀ z : GraphInf ComplexModel ComplexFibre 1 l,
      graphParam z = w.2 → graphTime z = (K.emb.toFun w.1).2 →
      z.1.1.2 ∈ timeSlab (fun _ => K.emb.lower) (fun _ => K.emb.upper) →
      (z ∈ x.2 ↔ z ∈ K.baseGraph l) := by
    rcases K.boundary_time b hb with he | he
    · have h1 : ∀ᶠ w in 𝓝 (b, s), (K.emb.toFun w.1).2 < K.emb.lower + min (εl w.2) (δl w.2) :=
        ht.continuousAt.eventually_lt
          ((continuous_const.add ((hεl.min hδl).comp continuous_snd)).continuousAt)
          (by simp only [he]; linarith [lt_min (hεl0 s) (hδl0 s)])
      filter_upwards [h1] with w hw z hzs hzt hzI
      have e1 := (K.constObj_time_eq (l := l) (graphParam z)).1
      have hge : (constObj A l).time (graphParam z) ≤ graphTime z := e1.symm ▸ hzI.1.le
      have h2 := min_le_left (εl (graphParam z)) (δl (graphParam z))
      have h3 := min_le_right (εl (graphParam z)) (δl (graphParam z))
      rw [← hzs] at hw
      rw [← hW, ← hW₀, hl z hge (by linarith), hl₀ z hge (by linarith)]
    · have h1 : ∀ᶠ w in 𝓝 (b, s), K.emb.upper - min (εr w.2) (δr w.2) < (K.emb.toFun w.1).2 :=
        ((continuous_const.sub ((hεr.min hδr).comp continuous_snd)).continuousAt).eventually_lt
          ht.continuousAt (by
            simp only [Pi.sub_apply, comp_apply, he]; linarith [lt_min (hεr0 s) (hδr0 s)])
      filter_upwards [h1] with w hw z hzs hzt hzI
      have e1 := (K.constObj_time_eq (l := l) (graphParam z)).2
      have hle : graphTime z ≤ (constObj B l).time (graphParam z) := e1.symm ▸ hzI.2.le
      have h2 := min_le_left (εr (graphParam z)) (δr (graphParam z))
      have h3 := min_le_right (εr (graphParam z)) (δr (graphParam z))
      rw [← hzs] at hw
      rw [← hW, ← hW₀, hr z hle (by linarith), hr₀ z hle (by linarith)]
  filter_upwards [eventually_eventually_nhds.2 (h.1.near b hb s), hev] with w hw hwz z hzw
  subst hzw
  have hpt : x.1 z.1.1 z.2 = toInfinity (K.emb.toFun z.1.1) := hw.self_of_nhds
  refine hT.eq_of_mem K.emb.isEmbeddingFamily_const hpt (infDifferential_congr ?_)
      fun v hv hzp => ?_
  · exact (continuous_id.prodMk continuous_const : Continuous fun q : S => (q, z.2)).continuousAt
      (x := z.1.1) |>.eventually hw
  rw [← hTG] at hv
  rw [← (K.baseStructure_spec l).2]
  refine ⟨(hwz v (congrArg (fun y => y.2.2) hzp) ?_ hv.2).1 hv.1, hv.2⟩
  exact (congrFun (congrArg (fun y => y.2.1) hzp) 0).trans (congrArg Prod.snd hpt)

variable {K} in
/-- **A structured family of embeddings is a parametrised member.** -/
theorem IsStructured.exists_isParametrised (h : K.IsStructured φ T) :
    ∃ G, K.IsParametrised l (φ, G) ∧ K.openPart G = structGraph φ T := by
  obtain ⟨n₀, hn₀⟩ := h.embedding.exists_slabModel K.notMem_Ioo
  obtain ⟨g, hg, hφg⟩ := hn₀ n₀ le_rfl
  have hU := hg.isStructuredFamily_structGraph hφg
    (hg.isStructure_frameHom (K.isSlabEmbedding_refFamily l) h.isStructure)
  obtain ⟨hT₀, hG₀⟩ := K.baseStructure_spec l
  obtain ⟨W₀, hW₀⟩ := (K.isParametrised_base l).2.1
  replace hW₀ : W₀.graph = K.baseGraph l := hW₀
  obtain ⟨δl, hδl, hδl0, hl₀⟩ := W₀.collar_left
  obtain ⟨δr, hδr, hδr0, hr₀⟩ := W₀.collar_right
  -- where the family is the fixed one
  set O : Set (S × ExtSimplex l) := interior {w | φ w.1 w.2 = toInfinity (K.emb.toFun w.1) ∧
    ∀ z : SlabBase S l, (z.1.1, z.2) = w → T z = K.baseStructure l z}
    with hO
  have hOb : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, (b, s) ∈ O := fun b hb s =>
    mem_interior_iff_mem_nhds.2 ((h.embedding.near b hb s).and (h.near b hb s))
  set H : S × ExtSimplex l → ℝ := fun w =>
    min (min ((φ w.1 w.2).2 - K.emb.lower) (K.emb.upper - (φ w.1 w.2).2))
      (min ((K.emb.toFun w.1).2 - K.emb.lower) (K.emb.upper - (K.emb.toFun w.1).2)) with hH
  have hHc : Continuous H := by
    have h1 : Continuous fun w : S × ExtSimplex l => (φ w.1 w.2).2 := by
      refine (((continuous_apply (0 : Fin 1)).comp (continuous_fst.comp continuous_snd)).comp
        hg.continuous_slabPoint).congr fun w => ?_
      simp only [hφg]
      rfl
    have h2 : Continuous fun w : S × ExtSimplex l => (K.emb.toFun w.1).2 :=
      continuous_snd.comp (K.emb.contMDiff.continuous.comp continuous_fst)
    exact ((h1.sub continuous_const).min (continuous_const.sub h1)).min
      ((h2.sub continuous_const).min (continuous_const.sub h2))
  have hHpos : ∀ w ∉ O, 0 < H w := fun w hw => by
    have hp : w.1 ∉ (𝓡∂ 2).boundary S := fun hb => hw (hOb w.1 hb w.2)
    have h1 := h.embedding.mem_Ioo w.1 hp w.2
    have h2 := K.emb.mem_Ioo w.1 hp
    exact lt_min (lt_min (sub_pos.2 h1.1) (sub_pos.2 h1.2))
      (lt_min (sub_pos.2 h2.1) (sub_pos.2 h2.2))
  have hLC : LocallyCompactSpace (ExtSimplex l) :=
    (IsClosed.isClosedEmbedding_subtypeVal (isClosed_eq (continuous_finsetSum _ fun i _ =>
      continuous_apply i) continuous_const)).locallyCompactSpace
  obtain ⟨η, hη⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun s : ExtSimplex l => Ioi (0 : ℝ) ∩ ⋂ p, ⋂ (_ : (p, s) ∉ O), Iic (H (p, s)))
    (fun s => (convex_Ioi 0).inter (convex_iInter fun p => convex_iInter fun _ => convex_Iic _))
    fun s₀ => by
      obtain ⟨C, hC, hCn⟩ := exists_compact_mem_nhds s₀
      obtain ⟨c, hc, hle⟩ := IsCompact.exists_forall_le'
        ((isCompact_univ.prod hC).inter_right isOpen_interior.isClosed_compl)
        hHc.continuousOn (fun w hw => hHpos w hw.2)
      refine ⟨c, eventually_of_mem hCn fun s hs => ⟨hc, ?_⟩⟩
      simp only [mem_iInter, mem_Iic]
      exact fun p hp => hle (p, s) ⟨⟨trivial, hs⟩, hp⟩
  simp only [mem_inter_iff, mem_Ioi, mem_iInter, mem_Iic] at hη
  set ε : ExtSimplex l → ℝ := fun s =>
    min (min (η s) (K.emb.upper - K.emb.lower)) (min (δl s) (δr s)) with hε
  have hlt : ∀ s, (constObj A l).time s < (constObj B l).time s := fun s => by
    rw [constObj_time, constObj_time]
    exact K.base.time_lt _
  have hab : K.emb.lower < K.emb.upper := by
    rw [K.lower_eq, K.upper_eq]
    exact K.base.time_lt _
  have hεle : ∀ s, ε s ≤ η s ∧ ε s ≤ K.emb.upper - K.emb.lower ∧ ε s ≤ δl s ∧ ε s ≤ δr s :=
    fun s => ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- near the ends the graph is the fixed one
  have hsame : ∀ w : GraphInf ComplexModel ComplexFibre 1 l,
      graphTime w < K.emb.lower + η (graphParam w) ∨
        K.emb.upper - η (graphParam w) < graphTime w →
      (w ∈ structGraph φ T ↔
        w ∈ structGraph (fun p _ => toInfinity (K.emb.toFun p)) (K.baseStructure l)) := by
    intro w hw
    have key : ∀ (z : SlabBase S l), z.2 = graphParam w →
        ((φ z.1.1 z.2).2 = graphTime w ∨ (K.emb.toFun z.1.1).2 = graphTime w) →
        graphPoint φ z = graphPoint (fun p _ => toInfinity (K.emb.toFun p)) z ∧
          infDifferential φ z = infDifferential (fun p _ => toInfinity (K.emb.toFun p)) z ∧
          T z = K.baseStructure l z := by
      intro z hz2 hzt
      have hmem : (z.1.1, z.2) ∈ O := by
        by_contra hno
        have hH' := (hη z.2).2 z.1.1 hno
        simp only [hH, le_min_iff] at hH'
        rw [hz2] at hzt hH'
        rcases hzt with e | e <;> rw [e] at hH' <;> rcases hw with hw | hw <;>
          linarith [hH'.1.1, hH'.1.2, hH'.2.1, hH'.2.2]
      have hin := mem_interior_iff_mem_nhds.1 hmem
      have hq : ∀ᶠ q in 𝓝 z.1.1, φ q z.2 = toInfinity (K.emb.toFun q) :=
        ((continuous_id.prodMk continuous_const : Continuous fun q : S => (q, z.2)).continuousAt
          (x := z.1.1)).eventually (p := fun v : S × ExtSimplex l =>
            φ v.1 v.2 = toInfinity (K.emb.toFun v.1))
          (eventually_of_mem hin fun v hv => hv.1)
      refine ⟨?_, infDifferential_congr hq, (interior_subset hmem).2 z rfl⟩
      simp only [graphPoint, hq.self_of_nhds]
    constructor
    · rintro ⟨z, u, h1, h2, h3⟩
      obtain ⟨e1, e2, e3⟩ := key z (congrArg (fun y => y.1.2.2) h1).symm
        (Or.inl (congrFun (congrArg (fun y => y.1.2.1) h1) 0).symm)
      exact ⟨z, u, h1.trans (Prod.ext e1 (congrFun e2 u)), by rwa [← e3], by rwa [← e3]⟩
    · rintro ⟨z, u, h1, h2, h3⟩
      obtain ⟨e1, e2, e3⟩ := key z (congrArg (fun y => y.1.2.2) h1).symm
        (Or.inr (congrFun (congrArg (fun y => y.1.2.1) h1) 0).symm)
      exact ⟨z, u, h1.trans (Prod.ext e1.symm (congrFun e2 u).symm), by rwa [e3], by rwa [e3]⟩
  -- the bordism
  obtain ⟨W, hW⟩ := exists_bordism_of_openPart (A := constObj A l) (B := constObj B l) hlt
    (K.timeSlab_eq l ▸ hU)
    (((η.continuous.min continuous_const).min (hδl.min hδr)) : Continuous ε)
    (fun s => lt_min (lt_min (hη s).1 (sub_pos.2 hab)) (lt_min (hδl0 s) (hδr0 s)))
    (fun z h1 h2 => by
      obtain ⟨e1, e2, e3, -⟩ := hεle (graphParam z)
      have ea := (K.constObj_time_eq (l := l) (graphParam z)).1
      rw [hsame z (Or.inl (by linarith)), ← hG₀, ← hl₀ z h1.le (by linarith), hW₀]
      exact ⟨fun hz => hz.1, fun hz => ⟨hz,
        show K.emb.lower < graphTime z ∧ graphTime z < K.emb.upper from
          ⟨by linarith, by linarith⟩⟩⟩)
    (fun z h1 h2 => by
      obtain ⟨e1, e2, -, e4⟩ := hεle (graphParam z)
      have eb := (K.constObj_time_eq (l := l) (graphParam z)).2
      rw [hsame z (Or.inr (by linarith)), ← hG₀, ← hr₀ z h1.le (by linarith), hW₀]
      exact ⟨fun hz => hz.1, fun hz => ⟨hz,
        show K.emb.lower < graphTime z ∧ graphTime z < K.emb.upper from
          ⟨by linarith, by linarith⟩⟩⟩)
  rw [K.timeSlab_eq] at hW
  refine ⟨W.graph, ⟨h.embedding, ⟨W, rfl⟩, fun s => ?_⟩, hW⟩
  -- at the ends it is the fixed member
  have hends : ∀ z : GraphInf ComplexModel ComplexFibre 1 l,
      graphTime z ∉ Ioo K.emb.lower K.emb.upper → (z ∈ W.graph ↔ z ∈ K.baseGraph l) :=
          fun z hz => by
    refine hW₀ ▸ mem_iff_mem_of_openPart W W₀ fun hz' => ?_
    rw [K.timeSlab_eq] at hz'
    exact absurd hz' hz
  ext p
  rw [mem_slice_iff]
  constructor
  · rintro ⟨z, hz, h1, h2, h3⟩
    by_cases hI : graphTime z ∈ Ioo K.emb.lower K.emb.upper
    · obtain ⟨z', u, e, -⟩ := (Set.ext_iff.1 hW z).1 ⟨hz, hI⟩
      refine ⟨z'.1.1, Prod.ext ?_ ?_⟩
      · rw [← h1, ← h3, show graphParam z = z'.2 from congrArg (fun y => y.1.2.2) e]
        exact (congrArg (fun y => y.1.1) e).symm
      · rw [← h2, ← h3, show graphParam z = z'.2 from congrArg (fun y => y.1.2.2) e]
        exact (congrFun (congrArg (fun y => y.1.2.1) e) 0).symm
    · have hp : p ∈ slice (K.baseGraph l) s :=
        mem_slice_iff.2 ⟨z, (hends z hI).1 hz, h1, h2, h3⟩
      rw [(K.isParametrised_base l).2.2 s] at hp
      obtain ⟨q, rfl⟩ := hp
      have hq : q ∈ (𝓡∂ 2).boundary S := by_contra fun hq => hI (h2 ▸ K.emb.mem_Ioo q hq)
      exact ⟨q, (h.embedding.near q hq s).self_of_nhds⟩
  · rintro ⟨q, rfl⟩
    by_cases hq : q ∈ (𝓡∂ 2).boundary S
    · have hp : toInfinity (K.emb.toFun q) ∈ slice (K.baseGraph l) s := by
        rw [(K.isParametrised_base l).2.2 s]
        exact mem_range_self q
      obtain ⟨z, hz, h1, h2, h3⟩ := mem_slice_iff.1 hp
      refine ⟨z, (hends z fun hI => K.notMem_Ioo q hq ?_).2 hz, ?_⟩
      · exact h2 ▸ hI
      · simp only [(h.embedding.near q hq s).self_of_nhds]
        exact ⟨h1, h2, h3⟩
    · obtain ⟨v, hv, -⟩ := h.isStructure.exists_mem φ (⟨q, hq⟩, s) 0
      exact ⟨_, ((Set.ext_iff.1 hW _).2 hv).1, rfl, rfl, rfl⟩

end Marking

end StableMappingClass.Classifying
