/-
The map of string-net spaces that fills in an erased vertex is surjective.
-/
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.StringNet.VertexMoveState
import Canon.Lemmas.StringNet.VertexNet

/-!
# The map of string-net spaces that fills in an erased vertex is surjective

When a vertex of valency two is erased from a cell decomposition of a surface, every coloured
graph dual to the new decomposition comes from a coloured graph dual to the old one: the strand
across the merged edge is made two parallel strands, one with the colour of the strand and one
coloured by the unit object.  Hence the map `StringNet.eraseVertexNetOfCompatible` of string-net
spaces is
surjective (`StringNet.eraseVertexNetOfCompatible_surjective`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Signed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism induced on a signed strand by the inverse of an isomorphism, followed by the
morphism induced by the isomorphism, is the identity. -/
theorem signedHom_symm_comp : ∀ (s : Bool) {X Y : C} (g : X ≅ Y),
    signedHom s g.symm ≫ signedHom s g = 𝟙 (signed s Y)
  | true, _, _, g => g.inv_hom_id
  | false, _, _, g => by
    show (g.hom)ᘁ ≫ (g.inv)ᘁ = 𝟙 _
    rw [← comp_rightAdjointMate, g.inv_hom_id, rightAdjointMate_id]

end Signed

section Net

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- **The map of string-net spaces that fills in an erased vertex is surjective.** -/
theorem eraseVertexNetOfCompatible_surjective (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    Function.Surjective (eraseVertexNetOfCompatible (C := C) k h ho hbase hbase') := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← span_range_mk (k := k) (C := C) (M := M') (o := o') (base := base'), Submodule.span_le]
  rintro _ ⟨⟨X', ψ'⟩, rfl⟩
  obtain ⟨e₀, eA, eB, hAB, hpA, hpB, hne, hps, hsp, hcol₀, hcol⟩ := exists_merge (C := C) h o'
  -- the colours of the graph dual to the old map
  let X : E → C := fun e => if e = eB then 𝟙_ C else X' (h.edgeMap e)
  have hXA : X eA = X' e₀ := by
    show (if eA = eB then 𝟙_ C else X' (h.edgeMap eA)) = X' e₀
    rw [if_neg hAB, hpA]
  have hXB : X eB = 𝟙_ C := if_pos rfl
  have hXo : ∀ e', e' ≠ e₀ → X (M.edge (ι (posDart M' o' e'))) = X' e' := by
    intro e' he'
    have h1 : M.edge (ι (posDart M' o' e')) ≠ eB := fun h2 =>
      he' (by rw [← hps e', h2, hpB])
    show (if M.edge (ι (posDart M' o' e')) = eB then 𝟙_ C
      else X' (h.edgeMap (M.edge (ι (posDart M' o' e'))))) = X' e'
    rw [if_neg h1, hps e']
  -- the colours with the vertex erased are the given colours, up to a unit object
  let g : ∀ e', eraseVertexColour M ι d o' X e' ≅ X' e' := fun e' =>
    if he' : e' = e₀ then
      eqToIso (by rw [he', hcol₀ X, hXA, hXB]) ≪≫ ρ_ (X' e₀) ≪≫ eqToIso (by rw [he'])
    else eqToIso (by rw [hcol X e' he', hXo e' he'])
  let ψ₁ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f :=
    fun f => ψ' f ≫
      listMap (fun x => signedHom (o'.1 x) (g (M'.edge x)).symm) (walk M' (base' f))
  let ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f :=
    Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶ boundaryWord M o base X f)) (firstSideFace h hbase')
      (fun f => ψ₁ f ≫ (wordIso h ho hbase X f).inv)
  refine ⟨mk k M o base X ψ, ?_⟩
  rw [eraseVertexNetOfCompatible_mk, mk_comp_signedHom o' base' g]
  congr 1
  funext f
  have h1 : ψ (M.face (ι (base' f))) = ψ₁ f ≫ (wordIso h ho hbase X f).inv :=
    Equiv.piCongrLeft_apply_apply (fun f : F => (𝟙_ C ⟶ boundaryWord M o base X f))
      (firstSideFace h hbase') (fun f => ψ₁ f ≫ (wordIso h ho hbase X f).inv) f
  have h2 : (fun x => signedHom (o'.1 x) (g (M'.edge x)).symm ≫
      signedHom (o'.1 x) (g (M'.edge x))) = fun x => 𝟙 (leg M' o' X' x) :=
    funext fun x => signedHom_symm_comp _ _
  have h3 : ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom = ψ₁ f := by
    rw [h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc (ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom) ≫
        listMap (fun x => signedHom (o'.1 x) (g (M'.edge x))) (walk M' (base' f))
      = ψ₁ f ≫ listMap (fun x => signedHom (o'.1 x) (g (M'.edge x))) (walk M' (base' f)) := by
        rw [h3]
    _ = ψ' f ≫ listMap (fun x => signedHom (o'.1 x) (g (M'.edge x)).symm) (walk M' (base' f)) ≫
          listMap (fun x => signedHom (o'.1 x) (g (M'.edge x))) (walk M' (base' f)) :=
        Category.assoc _ _ _
    _ = ψ' f := by rw [← listMap_comp, h2, listMap_id, Category.comp_id]

end Net

end StringNet
