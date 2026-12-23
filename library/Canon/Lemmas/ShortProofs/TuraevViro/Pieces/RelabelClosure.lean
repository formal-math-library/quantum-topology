/-
The states of two triangulated surfaces closed by discs that differ by the names of the cells.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.IteratedBands
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelState

/-!
# Relabelled triangulated surfaces

Two triangulated surfaces closed by discs differ by the names of their cells when a bijection of
the vertices and one of the discs carry the edges, the rotation and the marked sides of the one to
those of the other; the orders of the vertices are free.  The triangles then correspond, and the
states of the one are those of the other.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling`: the bijections.
* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.cells`: the isomorphism of the maps.
* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.relabel`: the isomorphism of the states.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.relabel_tprod`: its value.
* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.relabel_comp_projector`: the operators
  of the cylinders correspond.
* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.colourMap_comp_relabel`: so do morphisms
  of colours.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision
open scoped TensorProduct

variable {n n' : ℕ} {ι ι' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}

/-- The bijections `σ` of vertices and `e` of discs carry the surface `S` to `S'`. -/
structure IsRelabelling (S : DiscClosure K P v) (S' : DiscClosure K' P' v')
    (σ : Fin n ≃ Fin n') (e : ι ≃ ι') : Prop where
  edge_iff : ∀ a b, a ≠ b → (({σ a, σ b} : Finset (Fin n')) ∈ K'.faces ↔ {a, b} ∈ K.faces)
  rot : ∀ (d : K.Dart) (d' : K'.Dart), d'.1 = (σ d.1.1, σ d.1.2) →
    (S'.rot d').1 = (σ (S.rot d).1.1, σ (S.rot d).1.2)
  discBase : ∀ a, (S'.discBase (e a)).1 = (σ (S.discBase a).1.1, σ (S.discBase a).1.2)

/-- A step that commutes with a map commutes with the same number of steps. -/
theorem sameCycle_map {α β : Type*} [Finite α] {p : Equiv.Perm α} {q : Equiv.Perm β} {φ : α → β}
    (h : ∀ x, φ (p x) = q (φ x)) {x y : α} (hxy : p.SameCycle x y) :
    q.SameCycle (φ x) (φ y) := by
  obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
  refine ⟨(i : ℤ), ?_⟩
  rw [zpow_natCast]
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h,
      ih ⟨(i : ℤ), by rw [zpow_natCast]⟩]

namespace IsRelabelling

variable {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
  (h : IsRelabelling S S' σ e)

/-- The darts of the two surfaces. -/
def mapDart : K.Dart ≃ K'.Dart where
  toFun d := ⟨(σ d.1.1, σ d.1.2), fun he => d.2.1 (σ.injective he),
    (h.edge_iff _ _ d.2.1).2 d.2.2⟩
  invFun d := ⟨(σ.symm d.1.1, σ.symm d.1.2), fun he => d.2.1 (σ.symm.injective he),
    (h.edge_iff _ _ fun he => d.2.1 (σ.symm.injective he)).1 (by
      rw [σ.apply_symm_apply, σ.apply_symm_apply]
      exact d.2.2)⟩
  left_inv d := Subtype.ext (Prod.ext (σ.symm_apply_apply _) (σ.symm_apply_apply _))
  right_inv d := Subtype.ext (Prod.ext (σ.apply_symm_apply _) (σ.apply_symm_apply _))

/-- The rotations correspond. -/
theorem mapDart_rot (d : K.Dart) : h.mapDart (S.rot d) = S'.rot (h.mapDart d) :=
  (Subtype.ext (h.rot d (h.mapDart d) rfl)).symm

/-- The next sides correspond. -/
theorem mapDart_next (d : K.Dart) :
    h.mapDart ((S.toMap.rot⁻¹ * S.toMap.flip) d) =
      (S'.toMap.rot⁻¹ * S'.toMap.flip) (h.mapDart d) := by
  apply S'.toMap.rot.injective
  refine ((h.mapDart_rot _).symm).trans ?_
  simp only [DiscClosure.toMap, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  rfl

/-- The edge of a dart of an edge. -/
theorem edge_dart (e₀ : K.OrdEdge) : Dart.edge ⟨e₀.1, e₀.2.1.ne, e₀.2.2⟩ = e₀ := by
  simp [Dart.edge, e₀.2.1]
  rfl

/-- The edges of the two surfaces, as a map. -/
def mapEdgeFun (e₀ : K.OrdEdge) : K'.OrdEdge :=
  (h.mapDart ⟨e₀.1, e₀.2.1.ne, e₀.2.2⟩).edge

/-- The edge of the image of a dart. -/
theorem mapEdgeFun_edge (d : K.Dart) : h.mapEdgeFun d.edge = (h.mapDart d).edge := by
  rcases (Dart.edge_eq_iff ⟨d.edge.1, d.edge.2.1.ne, d.edge.2.2⟩ d).1 (edge_dart d.edge) with
    hd | hd
  · exact congrArg (fun x => (h.mapDart x).edge) hd.symm
  · exact (Dart.edge_eq_iff _ _).2 (Or.inr ((congrArg h.mapDart hd).trans rfl))

/-- They correspond one to one. -/
theorem bijective_mapEdgeFun : Function.Bijective h.mapEdgeFun := by
  refine ⟨fun e₁ e₂ he => ?_, fun e' => ?_⟩
  · rw [← edge_dart e₁, ← edge_dart e₂]
    refine (Dart.edge_eq_iff _ _).2 (((Dart.edge_eq_iff _ _).1 he).imp (fun hd => ?_) fun hd => ?_)
    · exact h.mapDart.injective hd
    · exact h.mapDart.injective (hd.trans rfl)
  · obtain ⟨d', rfl⟩ := Dart.edge_surjective e'
    obtain ⟨d, rfl⟩ := h.mapDart.surjective d'
    exact ⟨d.edge, h.mapEdgeFun_edge d⟩

/-- The 2-cells of the two surfaces, as a map. -/
def mapFaceFun (f : K.OrdTriangle ⊕ ι) : K'.OrdTriangle ⊕ ι' :=
  S'.face (h.mapDart (S.base.1 f))

/-- The 2-cell left of the image of a dart. -/
theorem mapFaceFun_face (d : K.Dart) : h.mapFaceFun (S.face d) = S'.face (h.mapDart d) :=
  (S'.toMap.face_eq_iff _ _).2 (sameCycle_map h.mapDart_next
    ((S.toMap.face_eq_iff _ _).1 (S.base.2 (S.face d))))

/-- A disc goes to its image. -/
theorem mapFaceFun_inr (a : ι) : h.mapFaceFun (Sum.inr a) = Sum.inr (e a) :=
  (congrArg S'.face (Subtype.ext (h.discBase a).symm :
    h.mapDart (S.discBase a) = S'.discBase (e a))).trans (S'.face_discBase _)

/-- They correspond one to one. -/
theorem bijective_mapFaceFun : Function.Bijective h.mapFaceFun := by
  refine ⟨fun f f' hf => ?_, fun f' => ?_⟩
  · have hc := sameCycle_map (φ := h.mapDart.symm) (p := S'.toMap.rot⁻¹ * S'.toMap.flip)
      (q := S.toMap.rot⁻¹ * S.toMap.flip) (fun x => h.mapDart.symm_apply_eq.2 (by
        rw [h.mapDart_next, Equiv.apply_symm_apply])) ((S'.toMap.face_eq_iff _ _).1 hf)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hc
    exact (S.base.2 f).symm.trans (((S.toMap.face_eq_iff _ _).2 hc).trans (S.base.2 f'))
  · obtain ⟨d', rfl⟩ := S'.toMap.face_surjective f'
    exact ⟨S.face (h.mapDart.symm d'),
      (h.mapFaceFun_face _).trans (congrArg S'.face (h.mapDart.apply_symm_apply d'))⟩

/-- A triangle goes to a triangle. -/
theorem exists_mapFaceFun_inl (t : K.OrdTriangle) :
    ∃ t', h.mapFaceFun (Sum.inl t) = Sum.inl t' := by
  cases ht : h.mapFaceFun (Sum.inl t) with
  | inl t' => exact ⟨t', rfl⟩
  | inr a =>
    obtain ⟨a, rfl⟩ := e.surjective a
    exact absurd (h.bijective_mapFaceFun.1 (ht.trans (h.mapFaceFun_inr a).symm)) Sum.inl_ne_inr

/-- The isomorphism of the combinatorial maps. -/
def cells : CellRelabel S.toMap S'.toMap where
  dart := h.mapDart
  vert := σ
  edge := Equiv.ofBijective _ h.bijective_mapEdgeFun
  face := Equiv.ofBijective _ h.bijective_mapFaceFun
  map_rot := h.mapDart_rot
  map_flip _ := rfl
  map_vert _ := rfl
  map_edge := h.mapEdgeFun_edge
  map_face := h.mapFaceFun_face

/-- A disc goes to its image. -/
theorem cells_face_inr (a : ι) : h.cells.face (Sum.inr a) = Sum.inr (e a) :=
  h.mapFaceFun_inr a

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y : ι' → Center C)

/-- The colours of the 2-cells correspond. -/
theorem colours_face (f : K.OrdTriangle ⊕ ι) :
    S.colours (Y ∘ e) f = S'.colours Y (h.cells.face f) := by
  rcases f with t | a
  · obtain ⟨t', ht'⟩ := h.exists_mapFaceFun_inl t
    exact (congrArg (S'.colours Y) ht').symm
  · exact (congrArg (S'.colours Y) (h.cells_face_inr a)).symm

/-- The first sides of the discs correspond. -/
theorem base_face (f : K.OrdTriangle ⊕ ι) (hf : S.colours (Y ∘ e) f ≠ none) :
    h.cells.dart (S.base.1 f) = S'.base.1 (h.cells.face f) := by
  rcases f with t | a
  · exact absurd rfl hf
  · rw [h.cells_face_inr a]
    exact Subtype.ext (h.discBase a).symm

end IsRelabelling

namespace IsRelabelling

variable {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'}
  (h : IsRelabelling S S' σ e) (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : ι' → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- **The states of a surface as states of the relabelled surface.** -/
def relabel : S.space k (Y ∘ e) ≃ₗ[k] S'.space k Y :=
  h.cells.state k (h.colours_face Y) (h.base_face Y) r

/-- **The operators of the cylinders correspond.** -/
theorem relabel_comp_projector :
    (h.relabel k Y r).toLinearMap ∘ₗ S.projector k (Y ∘ e) r =
      S'.projector k Y r ∘ₗ (h.relabel k Y r).toLinearMap :=
  h.cells.state_comp_cylinder k (h.colours_face Y) (h.base_face Y) r

/-- The images of the operators of the cylinders correspond. -/
theorem map_range_relabel :
    (LinearMap.range (S.projector k (Y ∘ e) r)).map (h.relabel k Y r).toLinearMap =
      LinearMap.range (S'.projector k Y r) := by
  rw [← LinearMap.range_comp, h.relabel_comp_projector, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top]

omit [IsSpherical C] in
/-- **The value on the vertices of a labelling**, for any isomorphisms of the representatives. -/
theorem relabel_tprod (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {l : K.OrdEdge → SimpleClass C} {L : K'.OrdEdge → SimpleClass C}
    (hL : ∀ a, reverseLabel k S.toMap S.orientation (h.cells.pullOrientation S'.orientation) l a =
      L (h.cells.edge a))
    (g : ∀ a, reverseColour S.toMap S.orientation (h.cells.pullOrientation S'.orientation)
        (fun a => (l a).out) a ≅
      (reverseLabel k S.toMap S.orientation (h.cells.pullOrientation S'.orientation) l a).out)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (S.colours (Y ∘ e) f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l a).out) f))
    (x : ∀ f', 𝟙_ C ⟶ discWord (S'.colours Y f')
      (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (L a).out) f'))
    (hx : ∀ f, x (h.cells.face f) =
      h.cells.vertexImage k (h.colours_face Y) (h.base_face Y) hL g f (ψ f)) :
    h.relabel k Y r (discLabelIncl k S.toMap S.orientation S.base (S.colours (Y ∘ e)) l
        (PiTensorProduct.tprod k ψ)) =
      discLabelIncl k S'.toMap S'.orientation S'.base (S'.colours Y) L
        (PiTensorProduct.tprod k x) :=
  h.cells.state_tprod k (h.colours_face Y) (h.base_face Y) r hr hL g ψ x hx

omit [IsSpherical C] in
/-- **Morphisms of colours correspond.** -/
theorem colourMap_comp_relabel (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {Y' : ι' → Center C} (g : ∀ a, Y a ⟶ Y' a) :
    S'.colourMap k g ∘ₗ (h.relabel k Y r).toLinearMap =
      (h.relabel k Y' r).toLinearMap ∘ₗ S.colourMap k (Y := Y ∘ e) (Y' := Y' ∘ e)
        fun a => g (e a) := by
  let G : ∀ f, DiscHom (S.colours (Y ∘ e) f) (S.colours (Y' ∘ e) f) :=
    fun f => match f with | .inl _ => PUnit.unit | .inr a => g (e a)
  let G' : ∀ f, DiscHom (S'.colours Y f) (S'.colours Y' f) :=
    fun f => match f with | .inl _ => PUnit.unit | .inr a => g a
  refine (h.cells.state_comp_map k (o := S.orientation) (o' := S'.orientation) (base := S.base)
    (base' := S'.base) (h.colours_face Y) (h.base_face Y) r (h.colours_face Y') (h.base_face Y')
    G G' (fun f W => ?_) hr).symm
  have key : ∀ F (p : S.colours (Y ∘ e) f = S'.colours Y F)
      (p' : S.colours (Y' ∘ e) f = S'.colours Y' F) (_ : h.cells.face f = F),
      discWordMap (G f) W ≫ eqToHom (congrArg (fun y => discWord y W) p') =
        eqToHom (congrArg (fun y => discWord y W) p) ≫ discWordMap (G' F) W := by
    intro F p p' hF
    rcases f with t | a
    · obtain ⟨t', ht'⟩ := h.exists_mapFaceFun_inl t
      obtain rfl : F = Sum.inl t' := hF.symm.trans ht'
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · obtain rfl : F = Sum.inr (e a) := hF.symm.trans (h.cells_face_inr a)
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact key _ (h.colours_face Y f) (h.colours_face Y' f) rfl

end IsRelabelling

end ShortProofs.TuraevViroExtended.Pieces
