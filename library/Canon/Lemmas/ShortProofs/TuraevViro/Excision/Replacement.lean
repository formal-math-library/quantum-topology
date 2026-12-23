/-
The map by which a relative complex replaces a part of a surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Transfer

/-!
# Gluing a relative complex onto a part of a surface

A surface `T` contains the first end `S` of a relative complex `W`, and a surface `T'` is `T`
with `S` replaced by the second end `S'`.  The states of `W` act on the triangles of `S` and give a
map of the state spaces of `T` and `T'`.  A relative complex into `T`, followed by `W` glued onto
`S`, has as its map the composite of its map with this one.

## Main definitions

* `TuraevViro.Excision.IsReplacement`: `T'` is `T` with the first end of `W` replaced.
* `TuraevViro.Excision.IsReplacement.partialMap`: the map of the state spaces.
* `TuraevViro.Excision.IsPartialComposite`: a relative complex into `T` glued to `W` along `S`.

## Main results

* `TuraevViro.Excision.IsPartialComposite.partialMap_comp_map`: the map of the partial composite.
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
  RelativeComplex
open scoped TensorProduct

variable {n₀ n₁ n₂ nS nS' mZ mW mM m'' : ℕ} {ι ι' : Type}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι → Fin n₀}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)} {vS : ι' → Fin nS}
  {KS' : PreAbstractSimplicialComplex (Fin nS')} {PS' : Set (Fin 3 → Fin nS')}
  {vS' : ι' → Fin nS'}
  {T₀ : DiscClosure K₀ P₀ v₀} {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LZ : PreAbstractSimplicialComplex (Fin mZ)} {QZ : Set (Fin 4 → Fin mZ)}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {M : PreAbstractSimplicialComplex (Fin mM)}
  {L'' : PreAbstractSimplicialComplex (Fin m'')} {Q'' : Set (Fin 4 → Fin m'')}

/-- The surface `T'` is `T` with its part `S`, embedded by `e`, replaced by `S'`, embedded by
`e'`: both surfaces lie, by `q` and `q'`, in one complex `M`, which is the union of `W`, by `g`,
with either of them along the end of `W` in it, and the discs have the same sides there. -/
structure IsReplacement (W : RelativeComplex S S' LW QW) (T : DiscClosure K₁ P₁ v₁)
    (T' : DiscClosure K₂ P₂ v₂) (M : PreAbstractSimplicialComplex (Fin mM))
    (e : Fin nS → Fin n₁) (e' : Fin nS' → Fin n₂) (q : Fin n₁ → Fin mM) (q' : Fin n₂ → Fin mM)
    (g : Fin mW → Fin mM) : Prop where
  source_pushout : IsPushout KS K₁ LW M e W.source q g
  target_pushout : IsPushout KS' K₂ LW M e' W.target q' g
  disc_sides : ∀ j : ι,
    (StringNet.walk T.toMap (T.base.1 (Sum.inr j))).map (fun d => (q d.1.1, q d.1.2)) =
      (StringNet.walk T'.toMap (T'.base.1 (Sum.inr j))).map fun d => (q' d.1.1, q' d.1.2)

/-- The relative complex `W''` is `Z`, embedded by `f`, glued to `W` along the part `S` of the
second end of `Z`; the complex of the replacement is embedded by `p`. -/
structure IsPartialComposite {W : RelativeComplex S S' LW QW} {e : Fin nS → Fin n₁}
    {e' : Fin nS' → Fin n₂} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM} {g : Fin mW → Fin mM}
    (W'' : RelativeComplex T₀ T' L'' Q'') (Z : RelativeComplex T₀ T LZ QZ)
    (h : IsReplacement W T T' M e e' q q' g) (f : Fin mZ → Fin m'') (p : Fin mM → Fin m'') :
    Prop where
  replacement : IsReplacement W T T' M e e' q q' g := h
  pushout : IsPushout K₁ LZ M L'' Z.target q f p
  source_eq : ∀ x, W''.source x = f (Z.source x)
  target_eq : ∀ x, W''.target x = p (q' x)
  orientation_left : ∀ σ : LZ.OrdTetrahedron, f ∘ σ.toFun ∈ Q'' ↔ σ.toFun ∈ QZ
  orientation_right : ∀ σ : LW.OrdTetrahedron, (p ∘ g) ∘ σ.toFun ∈ Q'' ↔ σ.toFun ∈ QW

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Factors

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {f : α → γ} {g : β → γ}

omit [IsAlgClosed k] in
/-- The factors of the cells of two glued parts multiply: a common cell is on the second end of
the first part and on the first end of the second, and inside exactly when neither part has it
on its other end. -/
theorem prod_cellFactor_eq (hf : Function.Injective f) (hg : Function.Injective g)
    (hcover : ∀ c, c ∈ Set.range f ∨ c ∈ Set.range g) (sA tA : α → Prop) (sB tB : β → Prop)
    (sD tD : γ → Prop) (inner bdry : γ → k)
    (hs : ∀ a, sD (f a) ↔ sA a) (hsr : ∀ b, g b ∉ Set.range f → ¬sD (g b) ∧ ¬sB b)
    (ht : ∀ b, tD (g b) ↔ tB b) (htl : ∀ a, f a ∉ Set.range g → (tD (f a) ↔ tA a))
    (hcommon : ∀ a b, f a = g b → tA a ∧ sB b)
    (hsq : ∀ c, bdry c * bdry c = inner c) :
    ∏ c, cellFactor k (sD c) (tD c) (inner c) (bdry c) =
      (∏ a, cellFactor k (sA a) (tA a) (inner (f a)) (bdry (f a))) *
        ∏ b, cellFactor k (sB b) (tB b) (inner (g b)) (bdry (g b)) := by
  refine prod_eq_mul_of_cover hf hg hcover _ _ _ (fun a b he => ?_) (fun a ha => ?_)
    fun b hb => ?_
  · obtain ⟨hA, hB⟩ := hcommon a b he
    have h₁ := hs a
    have h₂ : tD (f a) ↔ tB b := by rw [he]; exact ht b
    rw [← he]
    by_cases hp : sA a <;> by_cases hq : tB b <;> simp [cellFactor, h₁, h₂, hA, hB, hp, hq, hsq]
  · by_cases hp : sA a <;> by_cases hq : tA a <;> simp [cellFactor, hs a, htl a ha, hp, hq]
  · obtain ⟨hD, hB⟩ := hsr b hb
    by_cases hq : tB b <;> simp [cellFactor, ht b, hD, hB, hq]

end Factors

/-- The map of a labelled state, in coordinates at its restrictions to the ends. -/
theorem stateTerm_eq (W : RelativeComplex S S' LW QW) (Y : ι' → Center C)
    (x : LabelledState k C LW) :
    W.stateTerm k Y x =
      insertAt k S' Y (x.restrict W.target W.target_strictMono W.image_target_mem k) ∘ₗ
        discTransport k (a := S.discSides Y (x.1 ∘ W.sourceEdge))
          (b := S'.discSides Y (x.1 ∘ W.targetEdge)) (W.discSides_eq Y x.1) ∘ₗ
        extractAt k S Y (x.restrict W.source W.source_strictMono W.image_source_mem k) :=
  rfl

variable {W : RelativeComplex S S' LW QW} {e : Fin nS → Fin n₁}
  {e' : Fin nS' → Fin n₂} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM} {g : Fin mW → Fin mM}

namespace IsReplacement

variable (h : IsReplacement W T T' M e e' q q' g)

/-- The restriction of a labelled state to the relative complex. -/
abbrev inner (z : LabelledState k C M) : LabelledState k C LW :=
  z.restrict g h.source_pushout.strictMono_inr h.source_pushout.image_inr_mem k

/-- The restriction of a labelled state to the first surface. -/
abbrev first (z : LabelledState k C M) : LabelledState k C K₁ :=
  z.restrict q h.source_pushout.strictMono_inl h.source_pushout.image_inl_mem k

/-- The restriction of a labelled state to the second surface. -/
abbrev second (z : LabelledState k C M) : LabelledState k C K₂ :=
  z.restrict q' h.target_pushout.strictMono_inl h.target_pushout.image_inl_mem k

/-- The map of state spaces of a replacement: every labelled state carries the discs from its
restriction to the first surface to that to the second, with the weight of its restriction to
the relative complex. -/
def partialMap (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) : T.space k Y →ₗ[k] T'.space k Y :=
  ∑ᶠ z : LabelledState k C M, W.stateWeight k ⟨r.1, r.2.1⟩ D (h.inner k z) •
    transfer k T T' h.source_pushout.strictMono_inl h.target_pushout.strictMono_inl
      h.source_pushout.image_inl_mem h.target_pushout.image_inl_mem Y
      (discSides_mapEdge_eq T T' h.source_pushout.strictMono_inl
        h.target_pushout.strictMono_inl h.source_pushout.image_inl_mem
        h.target_pushout.image_inl_mem Y h.disc_sides) z

end IsReplacement

namespace IsPartialComposite

variable {W'' : RelativeComplex T₀ T' L'' Q''} {Z : RelativeComplex T₀ T LZ QZ}
  {h : IsReplacement W T T' M e e' q q' g} {f : Fin mZ → Fin m''} {p : Fin mM → Fin m''}
  (hc : IsPartialComposite W'' Z h f p)

include hc in
/-- The glued complex is the union of `Z` and `W` along `S`. -/
theorem pushout_inner : IsPushout KS LZ LW L'' (Z.target ∘ e) W.source f (p ∘ g) :=
  hc.pushout.paste h.source_pushout

variable
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

include hc in
/-- A cell of the second end of `Z` outside `W` is a cell of the second end of the composite. -/
theorem exists_second_vertex {x : Fin n₁} (hx : f (Z.target x) ∉ Set.range (p ∘ g)) :
    ∃ y, W''.target y = f (Z.target x) := by
  have hp : f (Z.target x) = p (q x) := hc.pushout.comp_eq x
  rcases h.target_pushout.mem_range_vertex (q x) with ⟨y, hy⟩ | ⟨b, hb⟩
  · exact ⟨y, (hc.target_eq y).trans ((congrArg p hy).trans hp.symm)⟩
  · exact absurd ⟨b, (congrArg p hb).trans hp.symm⟩ hx

include hc in
/-- An edge of the second end of `Z` outside `W` is one of the second end of the composite. -/
theorem exists_second_edge {x : K₁.OrdEdge}
    (hx : hc.pushout_inner.inlEdge (Z.targetEdge x) ∉ Set.range hc.pushout_inner.inrEdge) :
    ∃ y, W''.targetEdge y = hc.pushout_inner.inlEdge (Z.targetEdge x) := by
  have hp : hc.pushout_inner.inlEdge (Z.targetEdge x) =
      hc.pushout.inrEdge (h.source_pushout.inlEdge x) :=
    Subtype.ext (Prod.ext (hc.pushout.comp_eq _) (hc.pushout.comp_eq _))
  rcases h.target_pushout.mem_range_edge (h.source_pushout.inlEdge x) with ⟨y, hy⟩ | ⟨b, hb⟩
  · refine ⟨y, Eq.trans ?_ ((congrArg hc.pushout.inrEdge hy).trans hp.symm)⟩
    exact Subtype.ext (Prod.ext (hc.target_eq _) (hc.target_eq _))
  · exact absurd ⟨b, (congrArg hc.pushout.inrEdge hb).trans hp.symm⟩ hx

include hc in
open Classical in
/-- **The weight of a labelled state of the partial composite is the product of the two
weights.** -/
theorem stateWeight_eq (z : LabelledState k C L'') :
    W''.stateWeight k r D z =
      Z.stateWeight k r D
          (z.restrict f hc.pushout.strictMono_inl hc.pushout.image_inl_mem k) *
        W.stateWeight k r D (h.inner k
          (z.restrict p hc.pushout.strictMono_inr hc.pushout.image_inr_mem k)) := by
  have hi := hc.pushout_inner
  let _ : Fintype LZ.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype LW.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L''.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype LZ.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype LW.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L''.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  have hlw : z.restrict (p ∘ g) hi.strictMono_inr hi.image_inr_mem k =
      h.inner k (z.restrict p hc.pushout.strictMono_inr hc.pushout.image_inr_mem k) :=
    LabelledState.ext' k rfl fun _ => rfl
  rw [← hlw]
  have hV : (∏ x : Fin m'', cellFactor k (x ∈ Set.range W''.source) (x ∈ Set.range W''.target)
        (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹) =
      (∏ x : Fin mZ, cellFactor k (x ∈ Set.range Z.source) (x ∈ Set.range Z.target)
        (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹) *
      ∏ x : Fin mW, cellFactor k (x ∈ Set.range W.source) (x ∈ Set.range W.target)
        (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹ := by
    refine prod_cellFactor_eq k hi.strictMono_inl.injective hi.strictMono_inr.injective
      hi.mem_range_vertex _ _ _ _ _ _
      (fun _ => (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹)
      (fun _ => D.1⁻¹) (fun a => ⟨?_, ?_⟩) (fun b hb => ⟨?_, ?_⟩) (fun b => ⟨?_, ?_⟩)
      (fun a ha => ⟨?_, ?_⟩) (fun a b he => ?_) fun _ => ?_
    · rintro ⟨x, hx⟩
      exact ⟨x, hi.strictMono_inl.injective ((hc.source_eq x).symm.trans hx)⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (hc.source_eq x).trans (congrArg f hx)⟩
    · rintro ⟨x, hx⟩
      exact hb ⟨Z.source x, (hc.source_eq x).symm.trans hx⟩
    · rintro ⟨x, rfl⟩
      exact hb ⟨Z.target (e x), hi.comp_eq x⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, -, hy⟩ := h.target_pushout.exists_eq_of_vertex
        (hc.pushout.strictMono_inr.injective ((hc.target_eq x).symm.trans hx) : q' x = g b)
      exact ⟨y, hy⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e' x, (hc.target_eq _).trans (congrArg p (h.target_pushout.comp_eq x))⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, -⟩ := hc.pushout.exists_eq_of_vertex
        (hx.symm.trans (hc.target_eq x) : f a = p (q' x))
      exact ⟨y, hy⟩
    · rintro ⟨x, rfl⟩
      exact hc.exists_second_vertex ha
    · obtain ⟨x, rfl, rfl⟩ := hi.exists_eq_of_vertex he
      exact ⟨⟨e x, rfl⟩, ⟨x, rfl⟩⟩
    · rw [← mul_inv, ← sq, D.2]
      rfl
  have hE : (∏ c : L''.OrdEdge, cellFactor k (c ∈ Set.range W''.sourceEdge)
        (c ∈ Set.range W''.targetEdge) (PivotalCategoryB.scalarDim k (z.1 c).out) (r.1 (z.1 c))) =
      (∏ c : LZ.OrdEdge, cellFactor k (c ∈ Set.range Z.sourceEdge) (c ∈ Set.range Z.targetEdge)
        (PivotalCategoryB.scalarDim k (z.1 (hi.inlEdge c)).out) (r.1 (z.1 (hi.inlEdge c)))) *
      ∏ c : LW.OrdEdge, cellFactor k (c ∈ Set.range W.sourceEdge) (c ∈ Set.range W.targetEdge)
        (PivotalCategoryB.scalarDim k (z.1 (hi.inrEdge c)).out) (r.1 (z.1 (hi.inrEdge c))) := by
    have hinj := mapEdge_injective f hi.strictMono_inl hi.image_inl_mem
    have hinj' := mapEdge_injective _ hi.strictMono_inr hi.image_inr_mem
    have hsrc : ∀ x, W''.sourceEdge x = hi.inlEdge (Z.sourceEdge x) := fun x =>
      Subtype.ext (Prod.ext (hc.source_eq _) (hc.source_eq _))
    have htgt : ∀ x, W''.targetEdge x = hc.pushout.inrEdge (h.target_pushout.inlEdge x) :=
      fun x => Subtype.ext (Prod.ext (hc.target_eq _) (hc.target_eq _))
    refine prod_cellFactor_eq k hinj hinj' hi.mem_range_edge _ _ _ _ _ _
      (fun c => PivotalCategoryB.scalarDim k (z.1 c).out) (fun c => r.1 (z.1 c))
      (fun a => ⟨?_, ?_⟩) (fun b hb => ⟨?_, ?_⟩) (fun b => ⟨?_, ?_⟩)
      (fun a ha => ⟨?_, ?_⟩) (fun a b he => ?_) fun c => ?_
    · rintro ⟨x, hx⟩
      exact ⟨x, hinj ((hsrc x).symm.trans hx)⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (hsrc x).trans (congrArg hi.inlEdge hx)⟩
    · rintro ⟨x, hx⟩
      exact hb ⟨Z.sourceEdge x, (hsrc x).symm.trans hx⟩
    · rintro ⟨x, rfl⟩
      exact hb ⟨Z.targetEdge (mapEdge e h.source_pushout.strictMono_left
        h.source_pushout.image_left_mem x),
        Subtype.ext (Prod.ext (hi.comp_eq _) (hi.comp_eq _))⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, -, hy⟩ := h.target_pushout.exists_eq_of_edge (x := x) (y := b)
        (mapEdge_injective p hc.pushout.strictMono_inr hc.pushout.image_inr_mem
          ((htgt x).symm.trans hx))
      exact ⟨y, hy⟩
    · rintro ⟨x, rfl⟩
      exact ⟨mapEdge e' h.target_pushout.strictMono_left h.target_pushout.image_left_mem x,
        (htgt _).trans (Subtype.ext (Prod.ext (congrArg p (h.target_pushout.comp_eq _))
          (congrArg p (h.target_pushout.comp_eq _))))⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, -⟩ := hc.pushout.exists_eq_of_edge (x := a)
        (y := h.target_pushout.inlEdge x) (hx.symm.trans (htgt x))
      exact ⟨y, hy⟩
    · rintro ⟨x, rfl⟩
      exact hc.exists_second_edge ha
    · obtain ⟨x, rfl, rfl⟩ := hi.exists_eq_of_edge he
      exact ⟨⟨mapEdge e h.source_pushout.strictMono_left h.source_pushout.image_left_mem x, rfl⟩,
        ⟨x, rfl⟩⟩
    · exact IsComposite.mul_self_eq_scalarDim k r _
  simp only [stateWeight, cellWeight, finprod_eq_prod_of_fintype]
  rw [hV, hE, prod_eq_mul_of_cover (mapTetrahedron_injective f hi.strictMono_inl hi.image_inl_mem)
      (mapTetrahedron_injective _ hi.strictMono_inr hi.image_inr_mem) hi.mem_range_tetrahedron
      (fun σ => _) (fun σ => _) _
      (fun a b he => absurd he (hi.mapTetrahedron_ne S.card_le_three a b))
      (fun a _ => tetrahedronWeight_mapTetrahedron f _ _ k z a (hc.orientation_left a))
      (fun b _ => tetrahedronWeight_mapTetrahedron (p ∘ g) _ _ k z b (hc.orientation_right b))]
  simp only [LabelledState.restrict, Function.comp_apply]
  ring

end IsPartialComposite

namespace IsPartialComposite

variable {W'' : RelativeComplex T₀ T' L'' Q''} {Z : RelativeComplex T₀ T LZ QZ}
  {h : IsReplacement W T T' M e e' q q' g} {f : Fin mZ → Fin m''} {p : Fin mM → Fin m''}

open Classical in
/-- **The map of a complex glued onto a part of the second end is the composite.** -/
theorem partialMap_comp_map (hc : IsPartialComposite W'' Z h f p) (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    h.partialMap k Y r D ∘ₗ Z.map k Y r D = W''.map k Y r D := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite LZ.OrdEdge := Subtype.finite
  have : Finite M.OrdEdge := Subtype.finite
  have : Finite L''.OrdEdge := Subtype.finite
  have : Finite LZ.OrdTriangle := Subtype.finite
  have : Finite M.OrdTriangle := Subtype.finite
  have : Finite L''.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C LZ) := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C M) := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C L'') := Fintype.ofFinite _
  rw [Z.map_eq_sum k Y r D, W''.map_eq_sum k Y r D, IsReplacement.partialMap,
    finsum_eq_sum_of_fintype, sum_smul_comp_sum_smul]
  symm
  refine Fintype.sum_of_injective
    (fun z => (z.restrict p hc.pushout.strictMono_inr hc.pushout.image_inr_mem k,
      z.restrict f hc.pushout.strictMono_inl hc.pushout.image_inl_mem k)) ?_ _ _ ?_ fun z => ?_
  · intro z z' he
    obtain ⟨he', he⟩ := Prod.ext_iff.1 he
    exact hc.pushout.restrict_ext he he'
  · rintro ⟨y, x⟩ hxy
    refine (congrArg (_ • ·) ?_).trans (smul_zero _)
    rw [stateTerm_eq, ← LinearMap.comp_assoc, transfer_comp_insertAt_of_ne, LinearMap.zero_comp]
    intro hm
    obtain ⟨z, rfl, rfl⟩ := hc.pushout.exists_restrict_eq x y hm
    exact hxy ⟨z, rfl⟩
  · set y := z.restrict p hc.pushout.strictMono_inr hc.pushout.image_inr_mem k
    set x := z.restrict f hc.pushout.strictMono_inl hc.pushout.image_inl_mem k
    rw [hc.stateWeight_eq k ⟨r.1, r.2.1⟩ D z, mul_comm]
    refine congrArg (_ • ·) ?_
    have hs : x.restrict Z.source Z.source_strictMono Z.image_source_mem k =
        z.restrict W''.source W''.source_strictMono W''.image_source_mem k :=
      LabelledState.ext' k
        (funext fun _ => congrArg z.1
          (Subtype.ext (Prod.ext (hc.source_eq _).symm (hc.source_eq _).symm)))
        fun _ => congrArg (fun t => (z.2 t).val) (Subtype.ext (Prod.ext (hc.source_eq _).symm
          (Prod.ext (hc.source_eq _).symm (hc.source_eq _).symm)))
    have ht : h.second k y =
        z.restrict W''.target W''.target_strictMono W''.image_target_mem k :=
      LabelledState.ext' k
        (funext fun _ => congrArg z.1
          (Subtype.ext (Prod.ext (hc.target_eq _).symm (hc.target_eq _).symm)))
        fun _ => congrArg (fun t => (z.2 t).val) (Subtype.ext (Prod.ext (hc.target_eq _).symm
          (Prod.ext (hc.target_eq _).symm (hc.target_eq _).symm)))
    rw [stateTerm_eq, stateTerm_eq, ← LinearMap.comp_assoc,
      transfer_comp_insertAt k T T' _ _ _ _ Y _ y (hc.pushout.restrict_restrict_eq z),
      LinearMap.comp_assoc]
    refine (insertAt_comp_extractAt_congr k T₀ T' Y hs ht (fun j =>
      ((T₀.discSides_congr Y (congrArg Sigma.fst hs) j).trans (W''.discSides_eq Y z.1 j)).trans
        (T'.discSides_congr Y (congrArg Sigma.fst ht) j).symm) _).symm.trans ?_
    refine congrArg (insertAt k T' Y (h.second k y) ∘ₗ ·) ?_
    exact (congrArg (· ∘ₗ extractAt k T₀ Y _) (discTransport_comp k _ _)).symm.trans
      (LinearMap.comp_assoc _ _ _)

end IsPartialComposite

end TuraevViro.Excision
