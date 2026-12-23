/-
Copies of a manifold indexed by a set.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Bordism.Covering.Charts
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Copies of a manifold

`Manifold.Sheets ι N` is the disjoint union of copies of `N` indexed by `ι`, a manifold over the
model of `N`; its projection to `N` is a local diffeomorphism.

## Main definitions

* `Manifold.Sheets`, `Manifold.Sheets.mk`, `Manifold.Sheets.proj`: the space and its maps.
* `Manifold.Sheets.map`: a map permuting the copies.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Copies of `N` indexed by `ι`. -/
def Sheets (ι N : Type*) : Type _ := Σ _ : ι, N

namespace Sheets

variable {ι κ N N' : Type} [TopologicalSpace N] [TopologicalSpace N']

instance : TopologicalSpace (Sheets ι N) := inferInstanceAs (TopologicalSpace (Σ _ : ι, N))

/-- The point `x` of the copy `i`. -/
def mk (i : ι) (x : N) : Sheets ι N := ⟨i, x⟩

/-- The copy of a point. -/
def index (q : Sheets ι N) : ι := Sigma.fst q

/-- The point of a point of a copy. -/
def proj (q : Sheets ι N) : N := Sigma.snd q

omit [TopologicalSpace N] in
/-- A point is given by its copy and its projection. -/
theorem mk_index_proj (q : Sheets ι N) : mk (index q) (proj q) = q := rfl

/-- A copy is openly embedded. -/
theorem isOpenEmbedding_mk (i : ι) : IsOpenEmbedding (mk i : N → Sheets ι N) :=
  (IsOpenEmbedding.sigmaMk (ι := ι) (σ := fun _ => N) (i := i))

/-- The projection is continuous. -/
theorem continuous_proj : Continuous (proj : Sheets ι N → N) :=
  continuous_sigma fun _ => continuous_id

/-- The copies are open. -/
theorem isOpen_index (i : ι) : IsOpen {q : Sheets ι N | index q = i} := by
  convert (isOpenEmbedding_mk (N := N) i).isOpen_range using 1
  ext q
  exact ⟨fun h => ⟨proj q, by rw [← h]; rfl⟩, fun ⟨x, hx⟩ => hx ▸ rfl⟩

instance [T2Space N] : T2Space (Sheets ι N) := inferInstanceAs (T2Space (Σ _ : ι, N))

instance [Finite ι] [CompactSpace N] : CompactSpace (Sheets ι N) := by
  have := Fintype.ofFinite ι
  exact inferInstanceAs (CompactSpace (Σ _ : ι, N))

instance [Countable ι] [SigmaCompactSpace N] : SigmaCompactSpace (Sheets ι N) :=
  inferInstanceAs (SigmaCompactSpace (Σ _ : ι, N))

instance [Nonempty ι] [Nonempty N] : Nonempty (Sheets ι N) :=
  ⟨mk (Classical.arbitrary ι) (Classical.arbitrary N)⟩

/-- A monoid acting on `N` acts on each copy. -/
instance {G : Type} [Monoid G] [MulAction G N] : MulAction G (Sheets ι N) where
  smul g q := mk (index q) (g • proj q)
  one_smul q := by
    show mk (index q) ((1 : G) • proj q) = q
    rw [one_smul, mk_index_proj]
  mul_smul g h q := by
    show mk (index q) ((g * h) • proj q) = mk (index q) (g • h • proj q)
    rw [mul_smul]

omit [TopologicalSpace N] in
/-- The action on the point `x` of the copy `i`. -/
theorem smul_mk {G : Type} [Monoid G] [MulAction G N] (g : G) (i : ι) (x : N) :
    g • mk i x = mk i (g • x) := rfl

instance {G : Type} [Monoid G] [MulAction G N] [ContinuousConstSMul G N] :
    ContinuousConstSMul G (Sheets ι N) :=
  ⟨fun g => continuous_sigma fun i =>
    (isOpenEmbedding_mk i).continuous.comp (continuous_const_smul g)⟩

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph (proj : Sheets ι N → N) :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun q => by
    refine ⟨{p | index p = index q}, (isOpen_index _).mem_nhds rfl, ?_⟩
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_proj.comp continuous_subtype_val) (fun p p' h => Subtype.ext ?_) fun W hW => ?_
    · rcases p with ⟨⟨i, x⟩, hi⟩
      rcases p' with ⟨⟨i', x'⟩, hi'⟩
      obtain rfl : i = i' := (show i = index q from hi).trans (show i' = index q from hi').symm
      exact congrArg (mk i) (show x = x' from h)
    · convert ((isOpen_index (N := N) (index q)).isOpenMap_subtype_val W hW).preimage
        (isOpenEmbedding_mk (index q)).continuous using 1
      ext x
      constructor
      · rintro ⟨⟨⟨i, y⟩, hi⟩, hp, rfl⟩
        obtain rfl : i = index q := hi
        exact ⟨⟨⟨index q, y⟩, rfl⟩, hp, rfl⟩
      · rintro ⟨p, hp, e⟩
        exact ⟨p, hp, congrArg proj e⟩

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [ChartedSpace H N] [ChartedSpace H N']

/-- The copies are charted by the charts of `N`. -/
instance : ChartedSpace H (Sheets ι N) := isLocalHomeomorph_proj.pullbackChartedSpace

/-- The copies form a manifold. -/
instance [IsManifold I n N] : IsManifold I n (Sheets ι N) :=
  (isLocalHomeomorph_proj (ι := ι) (N := N)).isManifold_pullbackChartedSpace I n

/-- The projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj [IsManifold I n N] :
    IsLocalDiffeomorph I I n (proj : Sheets ι N → N) :=
  (isLocalHomeomorph_proj (ι := ι) (N := N)).isLocalDiffeomorph_pullbackChartedSpace I n

/-- A map with continuous index and smooth projection is smooth. -/
theorem contMDiff_iff_proj [IsManifold I n N] {E' H' M : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] {f : M → Sheets ι N} (hf : Continuous f) :
    ContMDiff J I n f ↔ ContMDiff J I n (proj ∘ f) :=
  (isLocalDiffeomorph_proj.contMDiff_comp_iff_left hf).symm

/-- The copy map is smooth. -/
theorem contMDiff_mk [IsManifold I n N] (i : ι) : ContMDiff I I n (mk i : N → Sheets ι N) :=
  (contMDiff_iff_proj (isOpenEmbedding_mk i).continuous).2 contMDiff_id

/-- A map which permutes the copies and maps each by `f`. -/
def map (p : ι → κ) (f : N → N') (q : Sheets ι N) : Sheets κ N' := mk (p (index q)) (f (proj q))

omit [TopologicalSpace N] [TopologicalSpace N'] in
/-- The projection of such a map. -/
theorem proj_map (p : ι → κ) (f : N → N') (q : Sheets ι N) : proj (map p f q) = f (proj q) := rfl

/-- Such a map is continuous. -/
theorem continuous_map (p : ι → κ) {f : N → N'} (hf : Continuous f) : Continuous (map p f) :=
  continuous_sigma fun i => (isOpenEmbedding_mk (p i)).continuous.comp hf

/-- Such a map is smooth. -/
theorem contMDiff_map [IsManifold I n N] [IsManifold I n N'] (p : ι → κ) {f : N → N'}
    (hf : ContMDiff I I n f) : ContMDiff I I n (map p f) :=
  (contMDiff_iff_proj (continuous_map p hf.continuous)).2
    (hf.comp isLocalDiffeomorph_proj.contMDiff)

end Sheets

end Manifold
