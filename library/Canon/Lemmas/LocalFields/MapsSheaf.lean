/-
Families of continuous maps between two spaces: a sheaf on the smooth manifolds.
-/
import Canon.Geometry.Manifold.StructuredManifold.Site
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Families of continuous maps

The continuous maps from a space `K` to a space `T` come in families with parameters in a smooth
manifold `U`, the continuous maps from `U × K` to `T`.  They form a sheaf on the smooth manifolds.
Maps on two closed pieces of a space that agree where the pieces meet glue, also in families.

## Main definitions and results

* `FurtherNotions.mapsPresheaf K T`: the families of continuous maps from `K` to `T`.
* `FurtherNotions.isSheaf_mapsPresheaf`: they form a sheaf on the smooth manifolds.
* `FurtherNotions.existsUnique_of_isClosedEmbedding`: maps on two closed pieces glue.
* `FurtherNotions.terminalPoint`: the one point of the final smooth manifold.
-/

open CategoryTheory Limits Opposite Topology SmallSmoothManifoldCat SmallSmoothManifoldCat.Sanity
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- **Maps glue in families.**  Two continuous families of maps on the two closed pieces of a space
`Z` that agree where the pieces meet are the restrictions of exactly one family of maps on `Z`. -/
theorem existsUnique_of_isClosedEmbedding {U K₁ K₂ Z T : Type*} [TopologicalSpace U]
    [TopologicalSpace K₁] [TopologicalSpace K₂] [TopologicalSpace Z] [TopologicalSpace T]
    {j₁ : C(K₁, Z)} {j₂ : C(K₂, Z)} (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂)
    (hj : Set.range j₁ ∪ Set.range j₂ = Set.univ) (a : C(U × K₁, T)) (b : C(U × K₂, T))
    (hab : ∀ u w₁ w₂, j₁ w₁ = j₂ w₂ → a (u, w₁) = b (u, w₂)) :
    ∃! c : C(U × Z, T), (∀ u w, c (u, j₁ w) = a (u, w)) ∧ ∀ u w, c (u, j₂ w) = b (u, w) := by
  classical
  have hz (z : Z) (hz : z ∉ Set.range j₁) : ∃ w, j₂ w = z := by
    have h : z ∈ Set.range j₁ ∪ Set.range j₂ := hj ▸ Set.mem_univ z
    exact h.resolve_left hz
  let c (p : U × Z) : T := if h : p.2 ∈ Set.range j₁ then a (p.1, h.choose) else
    b (p.1, (hz p.2 h).choose)
  have hc₁ (u : U) (w : K₁) : c (u, j₁ w) = a (u, w) := by
    have hw : j₁ w ∈ Set.range j₁ := ⟨w, rfl⟩
    simp only [c, hw, dif_pos]
    rw [h₁.injective hw.choose_spec]
  have hc₂ (u : U) (w : K₂) : c (u, j₂ w) = b (u, w) := by
    by_cases hw : j₂ w ∈ Set.range j₁
    · simp only [c, hw, dif_pos]
      exact hab u _ w hw.choose_spec
    · simp only [c, hw, dif_neg, not_false_eq_true]
      rw [h₂.injective (hz _ hw).choose_spec]
  have hcont : Continuous c := by
    have e₁ : IsClosedEmbedding (Prod.map (id : U → U) j₁) := IsClosedEmbedding.id.prodMap h₁
    have e₂ : IsClosedEmbedding (Prod.map (id : U → U) j₂) := IsClosedEmbedding.id.prodMap h₂
    have hr : Set.range (Prod.map (id : U → U) j₁) ∪ Set.range (Prod.map (id : U → U) j₂) =
        Set.univ := by
      rw [Set.range_prodMap, Set.range_prodMap, ← Set.prod_union, hj, Set.range_id,
        Set.univ_prod_univ]
    rw [← continuousOn_univ, ← hr]
    refine ContinuousOn.union_of_isClosed ?_ ?_ e₁.isClosed_range e₂.isClosed_range
    · rw [← Set.image_univ, e₁.isInducing.continuousOn_image_iff, continuousOn_univ]
      exact a.continuous.congr fun p => (hc₁ p.1 p.2).symm
    · rw [← Set.image_univ, e₂.isInducing.continuousOn_image_iff, continuousOn_univ]
      exact b.continuous.congr fun p => (hc₂ p.1 p.2).symm
  refine ⟨⟨c, hcont⟩, ⟨hc₁, hc₂⟩, fun d hd => ContinuousMap.ext fun ⟨u, z⟩ => ?_⟩
  by_cases h : z ∈ Set.range j₁
  · obtain ⟨w, rfl⟩ := h
    exact (hd.1 u w).trans (hc₁ u w).symm
  · obtain ⟨w, rfl⟩ := hz z h
    exact (hd.2 u w).trans (hc₂ u w).symm

/-- The point of the final smooth manifold. -/
def terminalPoint : (⊤_ SmallSmoothManifoldCat : SmallSmoothManifoldCat) :=
  terminal.from point default

/-- The final smooth manifold has one point. -/
theorem eq_terminalPoint (p : (⊤_ SmallSmoothManifoldCat : SmallSmoothManifoldCat)) :
    p = terminalPoint :=
  congrArg (fun φ : point ⟶ ⊤_ SmallSmoothManifoldCat => φ default)
    (Subsingleton.elim (pt p) (terminal.from point))

/-- A smooth map of manifolds as a continuous map. -/
def toContinuousMap {M N : SmallSmoothManifoldCat} (f : M ⟶ N) : C(M, N) :=
  ⟨f, ContMDiffMap.contMDiff (I := 𝓡 M.dim) (I' := 𝓡 N.dim) f |>.continuous⟩

variable (K K' K'' T : Type) [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace K'']
  [TopologicalSpace T]

/-- The families of continuous maps from `K` to `T`: over a smooth manifold `U` these are the
continuous maps from `U × K` to `T`. -/
def mapsPresheaf : SmallSmoothManifoldCatᵒᵖ ⥤ Type where
  obj U := C(U.unop × K, T)
  map f := TypeCat.ofHom fun φ => φ.comp ((toContinuousMap f.unop).prodMap (ContinuousMap.id K))

variable {K K' K''}

section

variable {T}

/-- A family of continuous maps as a continuous map on the product. -/
def toMap {U : SmallSmoothManifoldCat} (φ : (mapsPresheaf K T).obj (op U)) : C(U × K, T) :=
  φ

/-- A continuous map on the product as a family of continuous maps. -/
def ofMap {U : SmallSmoothManifoldCat} (φ : C(U × K, T)) : (mapsPresheaf K T).obj (op U) :=
  φ

/-- **The families of continuous maps form a sheaf on the smooth manifolds.** -/
theorem isSheaf_mapsPresheaf : Presieve.IsSheaf grothendieckTopology (mapsPresheaf K T) := by
  intro M R hR x hx
  have hR := isLocallyOpen_of_mem hR
  have memPt (z : M) : R (pt z) := by
    obtain ⟨N, f, hf, -, a, rfl⟩ := hR z
    exact pt_comp a f ▸ R.downward_closed hf (pt a)
  let val (p : M × K) : T := toMap (x (pt p.1) (memPt p.1)) (default, p.2)
  have agree {N : SmallSmoothManifoldCat} (f : N ⟶ M) (hf : R f) (b : N) (k : K) :
      val (f b, k) = toMap (x f hf) (b, k) := by
    have h := hx (pt b) (𝟙 point) hf (memPt (f b)) (by rw [pt_comp, Category.id_comp])
    exact (congrArg (fun φ => toMap φ (default, k)) h).symm
  have cont : Continuous val := by
    rw [continuous_iff_continuousAt]
    rintro ⟨z, k⟩
    obtain ⟨N, f, hf, hfo, a, rfl⟩ := hR z
    have e : IsOpenEmbedding (Prod.map f (id : K → K)) := hfo.1.prodMap .id
    refine (e.continuousAt_iff (x := (a, k))).1 ?_
    exact ((toMap (x f hf)).continuous.congr fun p => (agree f hf p.1 p.2).symm).continuousAt
  refine ⟨(⟨val, cont⟩ : C(M × K, T)), fun N f hf => ?_, fun t ht => ?_⟩
  · exact ContinuousMap.ext fun p => agree f hf p.1 p.2
  · refine ContinuousMap.ext fun p => ?_
    exact congrArg (fun φ => toMap φ (default, p.2)) (ht (pt p.1) (memPt p.1))

end

/-- The restriction of families of maps along a continuous map. -/
def mapsComap (k : C(K', K)) : mapsPresheaf K T ⟶ mapsPresheaf K' T where
  app U := TypeCat.ofHom fun φ => (toMap φ).comp ((ContinuousMap.id U.unop).prodMap k)

/-- Restriction along a composite is restriction twice. -/
theorem mapsComap_comp (k : C(K', K)) (l : C(K'', K')) :
    mapsComap T k ≫ mapsComap T l = mapsComap T (k.comp l) :=
  rfl

end FurtherNotions
