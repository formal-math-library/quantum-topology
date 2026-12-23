/-
The maps between fields are compatible.
-/
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts

/-!
# Compatibility of the maps between fields

In a system of fields, given by functors and maps between them, a field has at most one pull-back
along a map.  So the maps are compatible in the ways that Morrison and Walker list.

## Main results

* `PLBlob.FieldFunctors.bd_map`: boundary values are natural.
* `PLBlob.FieldFunctors.sum_map`, `PLBlob.FieldFunctors.sum_bd`: disjoint unions are compatible with
  homeomorphisms and boundaries.
* `PLBlob.FieldFunctors.map_mem_glue`, `PLBlob.FieldFunctors.bd_mem_glue`,
  `PLBlob.FieldFunctors.sum_mem_glue`: gluing is compatible with homeomorphisms, boundaries and
  disjoint unions.
* `PLBlob.FieldFunctors.eq_of_isGlued`: gluing is strictly associative.
* `PLBlob.FieldFunctors.map_mem_product`, `PLBlob.FieldFunctors.product_mem_glue`,
  `PLBlob.FieldFunctors.mem_product_comp`, `PLBlob.FieldFunctors.restricts_product`: the four
  conditions on product fields.
-/

open CategoryTheory Set

noncomputable section

/-- Two fields that agree on an embedded part have the same pull-backs along all maps to this
part. -/
theorem PLBlob.FieldMaps.Restricts.of_injective {k l m : ℕ} {F : FieldMaps} {X : Manifold k}
    {W : Manifold l} {Z : Manifold m} {g : W → X} {f : Z → X} {x x' : F.Field X} {w : F.Field W}
    {z : F.Field Z} (hg : IsPL g) (hg' : Function.Injective g) (hf : IsPL f)
    (h : range f ⊆ range g) (hx : F.Restricts g x w) (hx' : F.Restricts g x' w)
    (hz : F.Restricts f x z) : F.Restricts f x' z := by
  obtain ⟨c, hc, hcg⟩ := PLTopology.exists_lift hg hg' hf fun p => h (mem_range_self p)
  obtain rfl : g ∘ c = f := funext hcg
  exact hx'.comp (.of_comp hc hx hz)

namespace PLBlob

namespace FieldMaps

variable {k : ℕ} (F : FieldMaps) {X Y Z : Manifold k}

@[simp] theorem map_refl (x : F.Field X) : F.map (.refl _) x = x :=
  ConcreteCategory.congr_hom ((F.fields k).map_id X) x

theorem map_trans (e : X.Homeo Y) (e' : Y.Homeo Z) (x : F.Field X) :
    F.map (e.trans e') x = F.map e' (F.map e x) :=
  ConcreteCategory.congr_hom ((F.fields k).map_comp (X := X) (Y := Y) (Z := Z) e e') x

theorem restricts_id (x : F.Field X) : F.Restricts id x x := by
  have h := FieldMaps.Restricts.map (F := F) (.refl _) x
  rwa [map_refl] at h

theorem restricts_map_symm (e : X.Homeo Y) (x : F.Field X) : F.Restricts e.symm x (F.map e x) := by
  have h := FieldMaps.Restricts.map (F := F) e.symm (F.map e x)
  rwa [← map_trans, show e.trans e.symm = .refl _ from PLHomeo.ext e.symm_apply_apply,
    map_refl] at h

end FieldMaps

namespace FieldFunctors

variable {n k : ℕ} (F : FieldFunctors n)

section homeomorphisms

variable {X Y Z : Manifold k}

/-- The pull-back of a field along a homeomorphism is its image under the inverse. -/
theorem restricts_homeo_iff {e : X.Homeo Y} {x : F.Field X} {y : F.Field Y} :
    F.Restricts e y x ↔ F.map e x = y := by
  refine ⟨fun h => F.restricts_unique (f := e ∘ e.symm) (h.comp (F.restricts_map_symm e x)) ?_,
    fun h => h ▸ .map e x⟩
  rw [show (e ∘ e.symm : Y → Y) = id from funext e.apply_symm_apply]
  exact F.restricts_id y

/-- A field is determined by its pull-back along a surjective map. -/
theorem eq_of_restricts_surjective {f : Z → X} (hf : Function.Surjective f) {x x' : F.Field X}
    {z : F.Field Z} (h : F.Restricts f x z) (h' : F.Restricts f x' z) : x = x' :=
  F.restricts_unique (F.restricts_id x)
    (.of_range (injOn_id _) (by simp [hf.range_eq]) h' h (F.restricts_id x'))

end homeomorphisms

section boundary

variable {X Y : Manifold (k + 1)}

theorem restricts_incl_iff {x : F.Field X} {b : F.Field X.boundary} :
    F.Restricts X.incl x b ↔ F.bd x = b :=
  ⟨fun h => F.restricts_unique (.boundary x) h, fun h => h ▸ .boundary x⟩

/-- The restrictions of a field to a part of the boundary are those of its boundary value. -/
theorem restricts_incl_comp_iff {l : ℕ} {Z : Manifold l} {f : Z → X.boundary} (hf : IsPL f)
    {x : F.Field X} {z : F.Field Z} : F.Restricts (X.incl ∘ f) x z ↔ F.Restricts f (F.bd x) z :=
  ⟨.of_comp hf (.boundary x), (FieldMaps.Restricts.boundary x).comp⟩

/-- Boundary values are natural. -/
theorem bd_map (e : X.Homeo Y) (x : F.Field X) : F.bd (F.map e x) = F.map e.boundary (F.bd x) :=
  ConcreteCategory.congr_hom ((F.boundary k).naturality (X := X) (Y := Y) e) x

end boundary

section sum

variable {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)

theorem sum_eq_iff {z : F.Field Z} {p : F.Field X × F.Field Y} :
    F.sum h z = p ↔ F.Restricts i z p.1 ∧ F.Restricts j z p.2 :=
  ⟨by rintro rfl; exact ⟨.left h z, .right h z⟩, fun hp =>
    Prod.ext (F.restricts_unique (.left h z) hp.1) (F.restricts_unique (.right h z) hp.2)⟩

theorem restricts_sum_symm (p : F.Field X × F.Field Y) :
    F.Restricts i ((F.sum h).symm p) p.1 ∧ F.Restricts j ((F.sum h).symm p) p.2 :=
  (F.sum_eq_iff h).1 ((F.sum h).apply_symm_apply p)

/-- The union of fields is compatible with homeomorphisms. -/
theorem sum_map {X' Y' Z' : Manifold k} {i' : X' → Z'} {j' : Y' → Z'} (h' : Manifold.IsSum i' j')
    {a : X.Homeo X'} {b : Y.Homeo Y'} {e : Z.Homeo Z'} (ha : e ∘ i = i' ∘ a) (hb : e ∘ j = j' ∘ b)
    (z : F.Field Z) : F.sum h' (F.map e z) = (F.map a (F.sum h z).1, F.map b (F.sum h z).2) := by
  refine Prod.ext (F.restricts_homeo_iff.1 (.of_comp a.isPL (.left h' _) ?_)).symm
    (F.restricts_homeo_iff.1 (.of_comp b.isPL (.right h' _) ?_)).symm
  · exact ha ▸ (FieldMaps.Restricts.map e z).comp (.left h z)
  · exact hb ▸ (FieldMaps.Restricts.map e z).comp (.right h z)

end sum

/-- The union of fields is compatible with boundaries. -/
theorem sum_bd {X Y Z : Manifold (k + 1)} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)
    {i' : X.boundary → Z.boundary} {j' : Y.boundary → Z.boundary} (h' : Manifold.IsSum i' j')
    (hi : Z.incl ∘ i' = i ∘ X.incl) (hj : Z.incl ∘ j' = j ∘ Y.incl) (z : F.Field Z) :
    F.sum h' (F.bd z) = (F.bd (F.sum h z).1, F.bd (F.sum h z).2) := by
  refine (F.sum_eq_iff h').2 ⟨.of_comp h'.isPL_left (.boundary z) ?_,
    .of_comp h'.isPL_right (.boundary z) ?_⟩
  · exact hi ▸ (FieldMaps.Restricts.left h z).comp (.boundary _)
  · exact hj ▸ (FieldMaps.Restricts.right h z).comp (.boundary _)

section glue

variable {X W : Manifold (k + 1)} (g : Gluing X W) {x x' : F.Field X} {w : F.Field W}

/-- The glued field is the one that pulls back to the field that is glued. -/
theorem mem_glue_iff : w ∈ F.glue g x ↔ F.Restricts g.proj w x :=
  ⟨.glue g, F.mem_glue g⟩

variable {g}

/-- The gluing maps are injective. -/
theorem eq_of_mem_glue (h : w ∈ F.glue g x) (h' : w ∈ F.glue g x') : x = x' :=
  F.restricts_unique (.glue g h) (.glue g h')

/-- Gluing is compatible with homeomorphisms. -/
theorem map_mem_glue {X' W' : Manifold (k + 1)} (g' : Gluing X' W') {e : X.Homeo X'}
    {e' : W.Homeo W'} (he : e' ∘ g.proj = g'.proj ∘ e) (hw : w ∈ F.glue g x) :
    F.map e' w ∈ F.glue g' (F.map e x) := by
  refine F.mem_glue g' ?_
  have h := ((FieldMaps.Restricts.map e' _).comp (.glue g hw)).comp (F.restricts_map_symm e x)
  rwa [he, Function.comp_assoc, show (e ∘ e.symm : X' → X') = id from funext e.apply_symm_apply,
    Function.comp_id] at h

/-- Gluing is compatible with boundaries: on a part `R` of the boundary that is not glued, the glued
field is the field that is glued. -/
theorem restricts_bd_of_mem_glue {R : Manifold k} {r : R → X.boundary} {r' : R → W.boundary}
    (hr' : IsPL r') (h : W.incl ∘ r' = g.proj ∘ X.incl ∘ r) (hw : w ∈ F.glue g x) {c : F.Field R}
    (hc : F.Restricts r (F.bd x) c) : F.Restricts r' (F.bd w) c :=
  .of_comp hr' (.boundary _) (h ▸ (FieldMaps.Restricts.glue g hw).comp (.comp (.boundary _) hc))

/-- Gluing with corners: the boundary of `W` is glued from the part `r : R → ∂X` of the boundary of
`X`, and the boundary value of a glued field is glued from its restriction to `R`. -/
theorem bd_mem_glue {X W : Manifold (k + 2)} {g : Gluing X W} {x : F.Field X} {w : F.Field W}
    {R : Manifold (k + 1)} (g' : Gluing R W.boundary) {r : R → X.boundary}
    (h : W.incl ∘ g'.proj = g.proj ∘ X.incl ∘ r) (hw : w ∈ F.glue g x) {c : F.Field R}
    (hc : F.Restricts r (F.bd x) c) : F.bd w ∈ F.glue g' c :=
  F.mem_glue g' (F.restricts_bd_of_mem_glue g'.isPL_proj h hw hc)

/-- Gluing is compatible with disjoint unions. -/
theorem sum_mem_glue {Y X' W' : Manifold (k + 1)} (g' : Gluing X' W') {i : X → X'} {j : Y → X'}
    {i' : W → W'} {j' : Y → W'} (h : Manifold.IsSum i j) (h' : Manifold.IsSum i' j')
    (hi : g'.proj ∘ i = i' ∘ g.proj) (hj : g'.proj ∘ j = j') (hw : w ∈ F.glue g x)
    (y : F.Field Y) : (F.sum h').symm (w, y) ∈ F.glue g' ((F.sum h).symm (x, y)) := by
  have hs := F.restricts_sum_symm h (x, y)
  have hs' := F.restricts_sum_symm h' (w, y)
  exact F.mem_glue g' (.of_sum h hs.1 hs.2 (hi ▸ hs'.1.comp (.glue g hw)) (hj ▸ hs'.2))

/-- If two manifolds are glued, then the fields that can be glued form a fibre product. -/
theorem dom_glue_sum_iff {Y Z : Manifold (k + 1)} {i : Y → X} {j : Z → X} (h : Manifold.IsSum i j)
    {a : g.seam → Y.boundary} {b : g.seam → Z.boundary} (ha : IsPL a) (hb : IsPL b)
    (hi : X.incl ∘ g.fst = i ∘ Y.incl ∘ a) (hj : X.incl ∘ g.snd = j ∘ Z.incl ∘ b) :
    (F.glue g x).Dom ↔ ∃ y, F.Restricts a (F.bd (F.sum h x).1) y ∧
      F.Restricts b (F.bd (F.sum h x).2) y := by
  have hl : F.Restricts i x (F.sum h x).1 := .left h x
  have hr : F.Restricts j x (F.sum h x).2 := .right h x
  simp only [F.dom_glue_iff g, ← F.restricts_incl_comp_iff ha, ← F.restricts_incl_comp_iff hb, hi,
    hj]
  exact exists_congr fun y => and_congr ⟨.of_comp (Y.isPL_incl.comp ha) hl, hl.comp⟩
    ⟨.of_comp (Z.isPL_incl.comp hb) hr, hr.comp⟩

end glue

/-- The field `w` on `W` is the result of a sequence of gluings, starting from the field `x`. -/
def IsGlued : ∀ {k : ℕ} {X W : Manifold k}, GluingSequence X W → F.Field X → F.Field W → Prop
  | _, _, _, .homeo e, x, w => F.map e x = w
  | _, _, _, .glue g h, x, w => ∃ z ∈ F.glue g x, IsGlued h z w

variable {F} in
theorem IsGlued.restricts {X W : Manifold k} {h : GluingSequence X W} {x : F.Field X}
    {w : F.Field W} (hw : F.IsGlued h x w) : F.Restricts h.proj w x := by
  induction h with
  | homeo e => exact F.restricts_homeo_iff.2 hw
  | glue g h ih =>
    obtain ⟨z, hz, hw⟩ := hw
    exact (ih hw).comp (.glue g hz)

/-- **Strict associativity**: any two sequences of gluings with the same composite yield the same
field. -/
theorem eq_of_isGlued {X W : Manifold k} {h h' : GluingSequence X W} (hp : h.proj = h'.proj)
    {x : F.Field X} {w w' : F.Field W} (hw : F.IsGlued h x w) (hw' : F.IsGlued h' x w') : w = w' :=
  F.eq_of_restricts_surjective h.proj_surjective hw.restricts (hp ▸ hw'.restricts)

section product

variable {l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y} {hπ : IsProduct π} {y : F.Field Y}
  {x : F.Field E}

/-- Product fields are compatible with restrictions, for instance to boundaries and to summands of
disjoint unions. -/
theorem restricts_product {k' l' : ℕ} {Y' : Manifold k'} {E' : Manifold l'} {π' : E' → Y'}
    {hπ' : IsProduct π'} {e : E' → E} {f : Y' → Y} (he : IsPL e) (h : π ∘ e = f ∘ π')
    (hx : x ∈ F.product hπ y) {y' : F.Field Y'} (hy : F.Restricts f y y') {x' : F.Field E'}
    (hx' : x' ∈ F.product hπ' y') : F.Restricts e x x' :=
  .of_comp he (.product hπ hx) (h ▸ hy.comp (.product hπ' hx'))

/-- Product fields are natural. -/
theorem map_mem_product {Y' : Manifold k} {E' : Manifold l} {π' : E' → Y'} (hπ' : IsProduct π')
    {e : E.Homeo E'} {f : Y.Homeo Y'} (h : π' ∘ e = f ∘ π) (hx : x ∈ F.product hπ y) :
    F.map e x ∈ F.product hπ' (F.map f y) := by
  refine F.mem_product hπ' ?_
  have h' := ((FieldMaps.Restricts.map f y).comp (.product hπ hx)).comp (F.restricts_map_symm e x)
  rwa [← h, Function.comp_assoc, show (e ∘ e.symm : E' → E') = id from funext e.apply_symm_apply,
    Function.comp_id] at h'

/-- Product fields are compatible with gluing: if `E` is glued from pinched products `E₁` over `Y₁`
and `E₂` over `Y₂`, then the product field of `y` is glued from those of its restrictions. -/
theorem product_mem_glue {m : ℕ} {E V E₁ E₂ : Manifold (m + 1)} {π : E → Y} {hπ : IsProduct π}
    {x : F.Field E} (hx : x ∈ F.product hπ y) (g : Gluing V E) {i : E₁ → V} {j : E₂ → V}
    (h : Manifold.IsSum i j) {Y₁ Y₂ : Manifold k} {f₁ : Y₁ → Y} {f₂ : Y₂ → Y} {π₁ : E₁ → Y₁}
    {π₂ : E₂ → Y₂} {h₁ : IsProduct π₁} {h₂ : IsProduct π₂} (hi : π ∘ g.proj ∘ i = f₁ ∘ π₁)
    (hj : π ∘ g.proj ∘ j = f₂ ∘ π₂) {y₁ y₂} (hy₁ : F.Restricts f₁ y y₁) (hy₂ : F.Restricts f₂ y y₂)
    {x₁ x₂} (hx₁ : x₁ ∈ F.product h₁ y₁) (hx₂ : x₂ ∈ F.product h₂ y₂) :
    x ∈ F.glue g ((F.sum h).symm (x₁, x₂)) := by
  have hs := F.restricts_sum_symm h (x₁, x₂)
  exact F.mem_glue g (.of_sum h hs.1 hs.2
    (F.restricts_product (g.isPL_proj.comp h.isPL_left) hi hx hy₁ hx₁)
    (F.restricts_product (g.isPL_proj.comp h.isPL_right) hj hx hy₂ hx₂))

/-- Product fields are associative. -/
theorem mem_product_comp {m : ℕ} {D : Manifold m} {ρ : D → E} {hρ : IsProduct ρ}
    (h : IsProduct (π ∘ ρ)) (hx : x ∈ F.product hπ y) {z : F.Field D} (hz : z ∈ F.product hρ x) :
    z ∈ F.product h y :=
  F.mem_product h ((FieldMaps.Restricts.product hπ hx).comp (.product hρ hz))

/-- At the ends of `Y × I`, a product field is the field on `Y`. -/
theorem restricts_section {s : Y → E} (hs : IsPL s) (h : π ∘ s = id) (hx : x ∈ F.product hπ y) :
    F.Restricts s x y :=
  .of_comp hs (.product hπ hx) (h ▸ F.restricts_id y)

end product

end FieldFunctors

end PLBlob

end
