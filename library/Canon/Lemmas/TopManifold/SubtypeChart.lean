/-
Charts on subspaces, built from maps of the ambient spaces.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Partial homeomorphisms between subspaces

Support for the tests of `Canon/TopManifold`: a partial homeomorphism between two subspaces
`{x // p x}` of `X` and `{y // q y}` of `Y`, or from a subspace of `X` to the whole of `Y`, is
assembled from maps `f : X → Y` and `g : Y → X` of the ambient spaces that are mutually inverse on
explicit relatively open pieces.  Nothing here refers to the notions of `Canon/TopManifold`.
-/

open Set
open scoped Classical

namespace TopManifold

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The partial homeomorphism from the subspace `{x // p x}` to the subspace `{y // q y}` given by
`f` on the part of the first inside the open set `U`, and by `g` on the part of the second inside
the open set `V`.  Outside these parts it takes the base points `b₀`, `a₀`. -/
noncomputable def subtypeChart {p : X → Prop} {q : Y → Prop} (f : X → Y) (g : Y → X) (U : Set X)
    (V : Set Y) (a₀ : {x // p x}) (b₀ : {y // q y}) (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ x, p x → x ∈ U → q (f x) ∧ f x ∈ V) (hg : ∀ y, q y → y ∈ V → p (g y) ∧ g y ∈ U)
    (hgf : ∀ x, p x → x ∈ U → g (f x) = x) (hfg : ∀ y, q y → y ∈ V → f (g y) = y)
    (hfc : ContinuousOn f ({x | p x} ∩ U)) (hgc : ContinuousOn g ({y | q y} ∩ V)) :
    OpenPartialHomeomorph {x // p x} {y // q y} where
  toFun x := if h : (x : X) ∈ U then ⟨f x, (hf x x.2 h).1⟩ else b₀
  invFun y := if h : (y : Y) ∈ V then ⟨g y, (hg y y.2 h).1⟩ else a₀
  source := Subtype.val ⁻¹' U
  target := Subtype.val ⁻¹' V
  map_source' x hx := by
    have hx' : (x : X) ∈ U := hx
    simp only [mem_preimage, dif_pos hx']
    exact (hf x x.2 hx').2
  map_target' y hy := by
    have hy' : (y : Y) ∈ V := hy
    simp only [mem_preimage, dif_pos hy']
    exact (hg y y.2 hy').2
  left_inv' x hx := by
    have hx' : (x : X) ∈ U := hx
    have h2 : f x ∈ V := (hf x x.2 hx').2
    simp only [dif_pos hx', dif_pos h2]
    exact Subtype.ext (hgf x x.2 hx')
  right_inv' y hy := by
    have hy' : (y : Y) ∈ V := hy
    have h2 : g y ∈ U := (hg y y.2 hy').2
    simp only [dif_pos hy', dif_pos h2]
    exact Subtype.ext (hfg y y.2 hy')
  open_source := hU.preimage continuous_subtype_val
  open_target := hV.preimage continuous_subtype_val
  continuousOn_toFun := by
    rw [(Topology.IsInducing.subtypeVal (t := {y | q y})).continuousOn_iff]
    have h1 : ContinuousOn (fun x : {x // p x} => f x) (Subtype.val ⁻¹' U) :=
      hfc.comp continuous_subtype_val.continuousOn (fun x hx => ⟨x.2, hx⟩)
    refine h1.congr (fun x hx => ?_)
    have hx' : (x : X) ∈ U := hx
    simp [dif_pos hx']
  continuousOn_invFun := by
    rw [(Topology.IsInducing.subtypeVal (t := {x | p x})).continuousOn_iff]
    have h1 : ContinuousOn (fun y : {y // q y} => g y) (Subtype.val ⁻¹' V) :=
      hgc.comp continuous_subtype_val.continuousOn (fun y hy => ⟨y.2, hy⟩)
    refine h1.congr (fun y hy => ?_)
    have hy' : (y : Y) ∈ V := hy
    simp [dif_pos hy']

section subtypeChart

variable {p : X → Prop} {q : Y → Prop} {f : X → Y} {g : Y → X} {U : Set X} {V : Set Y}
  {a₀ : {x // p x}} {b₀ : {y // q y}} {hU : IsOpen U} {hV : IsOpen V}
  {hf : ∀ x, p x → x ∈ U → q (f x) ∧ f x ∈ V} {hg : ∀ y, q y → y ∈ V → p (g y) ∧ g y ∈ U}
  {hgf : ∀ x, p x → x ∈ U → g (f x) = x} {hfg : ∀ y, q y → y ∈ V → f (g y) = y}
  {hfc : ContinuousOn f ({x | p x} ∩ U)} {hgc : ContinuousOn g ({y | q y} ∩ V)}

/-- The source of `subtypeChart` is the part of the first subspace inside `U`. -/
theorem subtypeChart_source :
    (subtypeChart f g U V a₀ b₀ hU hV hf hg hgf hfg hfc hgc).source = Subtype.val ⁻¹' U :=
  rfl

/-- The target of `subtypeChart` is the part of the second subspace inside `V`. -/
theorem subtypeChart_target :
    (subtypeChart f g U V a₀ b₀ hU hV hf hg hgf hfg hfc hgc).target = Subtype.val ⁻¹' V :=
  rfl

/-- On its source, `subtypeChart` is the ambient map `f`. -/
theorem subtypeChart_apply {x : {x // p x}} (hx : (x : X) ∈ U) :
    ((subtypeChart f g U V a₀ b₀ hU hV hf hg hgf hfg hfc hgc x : {y // q y}) : Y) = f x := by
  change ((if h : (x : X) ∈ U then (⟨f x, (hf x x.2 h).1⟩ : {y // q y}) else b₀ : {y // q y}) : Y)
    = f x
  rw [dif_pos hx]

/-- On its target, the inverse of `subtypeChart` is the ambient map `g`. -/
theorem subtypeChart_symm_apply {y : {y // q y}} (hy : (y : Y) ∈ V) :
    (((subtypeChart f g U V a₀ b₀ hU hV hf hg hgf hfg hfc hgc).symm y : {x // p x}) : X)
      = g y := by
  change ((if h : (y : Y) ∈ V then (⟨g y, (hg y y.2 h).1⟩ : {x // p x}) else a₀ : {x // p x}) : X)
    = g y
  rw [dif_pos hy]

end subtypeChart

/-- The partial homeomorphism from the subspace `{x // p x}` to the space `Y` given by `f` on the
part of the subspace inside the open set `U`, and by `g` on the open set `V`.  Outside `V` its
inverse takes the base point `a₀`. -/
noncomputable def subtypeChartTo {p : X → Prop} (f : X → Y) (g : Y → X) (U : Set X) (V : Set Y)
    (a₀ : {x // p x}) (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ x, p x → x ∈ U → f x ∈ V) (hg : ∀ y ∈ V, p (g y) ∧ g y ∈ U)
    (hgf : ∀ x, p x → x ∈ U → g (f x) = x) (hfg : ∀ y ∈ V, f (g y) = y)
    (hfc : ContinuousOn f ({x | p x} ∩ U)) (hgc : ContinuousOn g V) :
    OpenPartialHomeomorph {x // p x} Y where
  toFun x := f x
  invFun y := if h : y ∈ V then ⟨g y, (hg y h).1⟩ else a₀
  source := Subtype.val ⁻¹' U
  target := V
  map_source' x hx := hf x x.2 hx
  map_target' y hy := by
    simp only [mem_preimage, dif_pos hy]
    exact (hg y hy).2
  left_inv' x hx := by
    have hx' : (x : X) ∈ U := hx
    have h2 : f x ∈ V := hf x x.2 hx'
    simp only [dif_pos h2]
    exact Subtype.ext (hgf x x.2 hx')
  right_inv' y hy := by
    simp only [dif_pos hy]
    exact hfg y hy
  open_source := hU.preimage continuous_subtype_val
  open_target := hV
  continuousOn_toFun :=
    hfc.comp continuous_subtype_val.continuousOn (fun x hx => ⟨x.2, hx⟩)
  continuousOn_invFun := by
    rw [(Topology.IsInducing.subtypeVal (t := {x | p x})).continuousOn_iff]
    refine hgc.congr (fun y hy => ?_)
    simp [dif_pos hy]

section subtypeChartTo

variable {p : X → Prop} {f : X → Y} {g : Y → X} {U : Set X} {V : Set Y} {a₀ : {x // p x}}
  {hU : IsOpen U} {hV : IsOpen V} {hf : ∀ x, p x → x ∈ U → f x ∈ V}
  {hg : ∀ y ∈ V, p (g y) ∧ g y ∈ U} {hgf : ∀ x, p x → x ∈ U → g (f x) = x}
  {hfg : ∀ y ∈ V, f (g y) = y} {hfc : ContinuousOn f ({x | p x} ∩ U)} {hgc : ContinuousOn g V}

/-- The source of `subtypeChartTo` is the part of the subspace inside `U`. -/
theorem subtypeChartTo_source :
    (subtypeChartTo f g U V a₀ hU hV hf hg hgf hfg hfc hgc).source = Subtype.val ⁻¹' U :=
  rfl

/-- The target of `subtypeChartTo` is `V`. -/
theorem subtypeChartTo_target :
    (subtypeChartTo f g U V a₀ hU hV hf hg hgf hfg hfc hgc).target = V :=
  rfl

/-- `subtypeChartTo` is the ambient map `f`. -/
theorem subtypeChartTo_apply (x : {x // p x}) :
    subtypeChartTo f g U V a₀ hU hV hf hg hgf hfg hfc hgc x = f x :=
  rfl

end subtypeChartTo

/-- If, on the source of a chart `Φ`, membership of `S` amounts to membership of `T` for the image
point, then `Φ` carries the part of `S` in its source onto the part of `T` in its target. -/
theorem image_source_inter_eq_of_mem_iff (Φ : OpenPartialHomeomorph X Y) (S : Set X) (T : Set Y)
    (h : ∀ x ∈ Φ.source, x ∈ S ↔ Φ x ∈ T) : Φ '' (Φ.source ∩ S) = Φ.target ∩ T := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
    exact ⟨Φ.map_source hx, (h x hx).1 hxS⟩
  · rintro ⟨hy, hyT⟩
    refine ⟨Φ.symm y, ⟨Φ.map_target hy, (h _ (Φ.map_target hy)).2 ?_⟩, Φ.right_inv hy⟩
    rwa [Φ.right_inv hy]

/-- If a chart `Φ` carries the part of `S` in its source onto the part of `T` in its target, then
on the source of `Φ` membership of `S` amounts to membership of `T` for the image point. -/
theorem mem_iff_of_image_source_inter_eq (Φ : OpenPartialHomeomorph X Y) {S : Set X} {T : Set Y}
    (h : Φ '' (Φ.source ∩ S) = Φ.target ∩ T) {x : X} (hx : x ∈ Φ.source) : x ∈ S ↔ Φ x ∈ T := by
  constructor
  · intro hxS
    have : Φ x ∈ Φ.target ∩ T := h ▸ mem_image_of_mem Φ ⟨hx, hxS⟩
    exact this.2
  · intro hxT
    have : Φ x ∈ Φ '' (Φ.source ∩ S) := h ▸ ⟨Φ.map_source hx, hxT⟩
    obtain ⟨z, ⟨hz, hzS⟩, hzx⟩ := this
    rwa [← Φ.injOn hz hx hzx]

/-- A chart `Φ` carries the part of `S` in its source onto the part of `T` in its target exactly
when, on the source of `Φ`, membership of `S` amounts to membership of `T` for the image point. -/
theorem image_source_inter_eq_iff (Φ : OpenPartialHomeomorph X Y) (S : Set X) (T : Set Y) :
    Φ '' (Φ.source ∩ S) = Φ.target ∩ T ↔ ∀ x ∈ Φ.source, (x ∈ S ↔ Φ x ∈ T) :=
  ⟨fun h _ hx => mem_iff_of_image_source_inter_eq Φ h hx,
    image_source_inter_eq_of_mem_iff Φ S T⟩

/-- Precomposing a chart `Φ` of `X'` with a homeomorphism `e : X ≃ₜ X'` gives a chart of `X` whose
image of a set `S` is the image under `Φ` of `e '' S`. -/
theorem image_transOpenPartialHomeomorph {X' : Type*} [TopologicalSpace X'] (e : X ≃ₜ X')
    (Φ : OpenPartialHomeomorph X' Y) (S : Set X) :
    (e.transOpenPartialHomeomorph Φ) '' ((e.transOpenPartialHomeomorph Φ).source ∩ S) =
      Φ '' (Φ.source ∩ e '' S) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
    exact ⟨e x, ⟨hx, mem_image_of_mem e hxS⟩, rfl⟩
  · rintro ⟨x', ⟨hx', ⟨x, hxS, rfl⟩⟩, rfl⟩
    exact ⟨x, ⟨hx', hxS⟩, rfl⟩

end TopManifold
