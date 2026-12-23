/-
The value of the graph dual to the boundary of a tetrahedron.
-/
import Canon.Lemmas.StateSum.Functional
import Canon.Lemmas.StringNet.Planar.Evaluation
import Canon.Lemmas.StringNet.Planar.Rebase
import Canon.Lemmas.StringNet.SphereErasure
import Canon.Lemmas.StringNet.Walk
import Canon.Lemmas.TuraevViro.Simplicial.TriangleVertex
import Canon.Published3.CombinatorialMap.Tetrahedron

/-!
# The graph dual to the boundary of a tetrahedron

The vertices in the four triangles of the boundary of a tetrahedron, read from the last corner, are
morphisms `B ⟶ A ⊗ D` or `A ⊗ D ⟶ B`.  The evaluation of the graph on the sphere is the trace of the
composite of the four morphisms, a 6j-symbol.

## Main results

* `TuraevViro.graphEvaluation_mirror_tetrahedron`, `TuraevViro.graphEvaluation_tetrahedron`: the
  evaluation for the two orientations.
-/

universe w v u t

noncomputable section

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet PivotalCategoryB StateSum
open Published3.CombinatorialMap (tetrahedron)

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {L : D → C}
  {x y z d : D}

/-- A vertex that is joined along its last leg is the morphism of which it is made. -/
private theorem contractLeg_turnWalk {X : C} {n : 𝟙_ C ⟶ X ⊗ L d} {e : X ⊗ L d ⟶ 𝟙_ C}
    (hne : contractLeg e (turnEquiv X (L d) n) = 𝟙 X) (hx : walk M x = [y, z, d])
    (hd : walk M d = [d, y, z]) (h : M.face x = M.face d) {ψ : 𝟙_ C ⟶ listObj L (walk M x)}
    {g : X ⟶ L y ⊗ L z} (hψ : ψ ≫ (castIso L hx).hom =
      n ≫ g ▷ L d ≫ (α_ (L y) (L z) (L d)).hom ≫ L y ◁ L z ◁ (ρ_ (L d)).inv) :
    contractLeg e (turnWalk M L h ψ ≫ (castIso L hd).hom) = g ≫ L y ◁ (ρ_ (L z)).inv := by
  have h1 : ψ ≫ (castIso L hx).hom ≫ (appIso L [y, z] [d]).hom ≫ _ ◁ (ρ_ (L d)).hom =
      n ≫ ((g ≫ L y ◁ (ρ_ (L z)).inv) ⊗ₘ 𝟙 (L d)) := by
    rw [← Category.assoc, hψ, appIso_cons_hom, appIso_cons_hom, appIso_nil_hom, tensorHom_id]
    monoidal
  rw [turnWalk_last L (A := [y, z]) hx hd h ψ, h1, turnEquiv_comp_tensorHom, id_tensorHom,
    contractLeg_comp_whiskerLeft, hne, Category.id_comp]

/-- The coevaluation turned and paired. -/
private theorem contractLeg_coevaluation (X : C) {e : X ⊗ (Xᘁ : C) ⟶ 𝟙_ C}
    (he : e = pivotalEvaluation X) :
    contractLeg e (turnEquiv X (Xᘁ : C) (η_ X (Xᘁ : C))) = 𝟙 X := by
  have h := turnEquiv_coevaluation_comp (A := X) (𝟙 (Xᘁ : C))
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, id_whiskerRight, Category.comp_id] at h
  rw [he, h, contractLeg_pivotalEvaluation_pivotalCoevaluation]

end Vertex

section Close

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The four vertices of a tetrahedron joined one after the other, for the first orientation. -/
private theorem join_neg {a b c d e f a' b' f' : C} (n : 𝟙_ C ⟶ f ⊗ f') (γ : f ⟶ e ⊗ a)
    (α : e ⟶ d ⊗ c) (δ : c ⟶ b ⊗ a') (β : d ⟶ f ⊗ b') (pa : a' ⊗ a ⟶ 𝟙_ C) (pb : b' ⊗ b ⟶ 𝟙_ C)
    (pf : f ⊗ f' ⟶ 𝟙_ C) :
    (n ≫ γ ▷ f' ≫ (α_ e a f').hom ≫ e ◁ a ◁ (ρ_ f').inv) ≫
      ((α ≫ d ◁ (ρ_ c).inv) ▷ (a ⊗ f' ⊗ 𝟙_ C) ≫ (α_ d (c ⊗ 𝟙_ C) (a ⊗ f' ⊗ 𝟙_ C)).hom ≫
          d ◁ ((α_ c (𝟙_ C) (a ⊗ f' ⊗ 𝟙_ C)).hom ≫ c ◁ (λ_ (a ⊗ f' ⊗ 𝟙_ C)).hom)) ≫
      (d ◁ ((δ ≫ b ◁ (ρ_ a').inv) ▷ (a ⊗ f' ⊗ 𝟙_ C) ≫ (α_ b (a' ⊗ 𝟙_ C) (a ⊗ f' ⊗ 𝟙_ C)).hom ≫
          b ◁ ((α_ a' (𝟙_ C) (a ⊗ f' ⊗ 𝟙_ C)).hom ≫ a' ◁ (λ_ (a ⊗ f' ⊗ 𝟙_ C)).hom))) ≫
      (d ◁ b ◁ ((α_ a' a (f' ⊗ 𝟙_ C)).inv ≫ pa ▷ (f' ⊗ 𝟙_ C) ≫ (λ_ (f' ⊗ 𝟙_ C)).hom)) ≫
      ((β ≫ f ◁ (ρ_ b').inv) ▷ (b ⊗ f' ⊗ 𝟙_ C) ≫ (α_ f (b' ⊗ 𝟙_ C) (b ⊗ f' ⊗ 𝟙_ C)).hom ≫
          f ◁ ((α_ b' (𝟙_ C) (b ⊗ f' ⊗ 𝟙_ C)).hom ≫ b' ◁ (λ_ (b ⊗ f' ⊗ 𝟙_ C)).hom)) ≫
      (f ◁ ((α_ b' b (f' ⊗ 𝟙_ C)).inv ≫ pb ▷ (f' ⊗ 𝟙_ C) ≫ (λ_ (f' ⊗ 𝟙_ C)).hom)) ≫
      ((α_ f f' (𝟙_ C)).inv ≫ pf ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) =
    n ≫ (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ (δ ▷ a ≫ (α_ b a' a).hom ≫ b ◁ pa ≫ (ρ_ b).hom) ≫
      β ▷ b ≫ (α_ f b' b).hom ≫ f ◁ pb ≫ (ρ_ f).hom) ▷ f' ≫ pf := by
  monoidal

/-- The four vertices of a tetrahedron joined one after the other, for the other orientation. -/
private theorem join_pos {a b c d e f a' c' f' : C} (n : 𝟙_ C ⟶ f ⊗ f') (β : f ⟶ d ⊗ b)
    (δ : b ⟶ c ⊗ a) (α : d ⟶ e ⊗ c') (γ : e ⟶ f ⊗ a') (pa : a' ⊗ a ⟶ 𝟙_ C) (pc : c' ⊗ c ⟶ 𝟙_ C)
    (pf : f ⊗ f' ⟶ 𝟙_ C) :
    (n ≫ β ▷ f' ≫ (α_ d b f').hom ≫ d ◁ b ◁ (ρ_ f').inv) ≫
      (d ◁ ((δ ≫ c ◁ (ρ_ a).inv) ▷ (f' ⊗ 𝟙_ C) ≫ (α_ c (a ⊗ 𝟙_ C) (f' ⊗ 𝟙_ C)).hom ≫
          c ◁ ((α_ a (𝟙_ C) (f' ⊗ 𝟙_ C)).hom ≫ a ◁ (λ_ (f' ⊗ 𝟙_ C)).hom))) ≫
      ((α ≫ e ◁ (ρ_ c').inv) ▷ (c ⊗ a ⊗ f' ⊗ 𝟙_ C) ≫
          (α_ e (c' ⊗ 𝟙_ C) (c ⊗ a ⊗ f' ⊗ 𝟙_ C)).hom ≫
          e ◁ ((α_ c' (𝟙_ C) (c ⊗ a ⊗ f' ⊗ 𝟙_ C)).hom ≫ c' ◁ (λ_ (c ⊗ a ⊗ f' ⊗ 𝟙_ C)).hom)) ≫
      (e ◁ ((α_ c' c (a ⊗ f' ⊗ 𝟙_ C)).inv ≫ pc ▷ (a ⊗ f' ⊗ 𝟙_ C) ≫ (λ_ (a ⊗ f' ⊗ 𝟙_ C)).hom)) ≫
      ((γ ≫ f ◁ (ρ_ a').inv) ▷ (a ⊗ f' ⊗ 𝟙_ C) ≫ (α_ f (a' ⊗ 𝟙_ C) (a ⊗ f' ⊗ 𝟙_ C)).hom ≫
          f ◁ ((α_ a' (𝟙_ C) (a ⊗ f' ⊗ 𝟙_ C)).hom ≫ a' ◁ (λ_ (a ⊗ f' ⊗ 𝟙_ C)).hom)) ≫
      (f ◁ ((α_ a' a (f' ⊗ 𝟙_ C)).inv ≫ pa ▷ (f' ⊗ 𝟙_ C) ≫ (λ_ (f' ⊗ 𝟙_ C)).hom)) ≫
      ((α_ f f' (𝟙_ C)).inv ≫ pf ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) =
    n ≫ (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ (α ▷ c ≫ (α_ e c' c).hom ≫ e ◁ pc ≫ (ρ_ e).hom) ▷ a ≫
      γ ▷ a ≫ (α_ f a' a).hom ≫ f ◁ pa ≫ (ρ_ f).hom) ▷ f' ≫ pf := by
  monoidal

end Close

section Graph

/-- A side of the tetrahedron, from one corner to another one. -/
def side (i j : Fin 4) : (⊤ : SimpleGraph (Fin 4)).Dart :=
  if h : i ≠ j then ⟨(i, j), h⟩ else ⟨(0, 1), Fin.zero_ne_one⟩

/-- Six objects `a`, `b`, `c`, `d`, `e`, `f` on the edges `(01)`, `(02)`, `(12)`, `(23)`, `(13)`,
`(03)` of the tetrahedron. -/
def edgeColours {C : Type u} (a b c d e f : C) (x : (⊤ : SimpleGraph (Fin 4)).edgeSet) : C :=
  Sym2.lift ⟨fun i j => ![![a, a, b, f], ![a, a, c, e], ![b, c, a, d], ![f, e, d, a]] i j,
    fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩ x.1

/-- The three sides of a triangle of the mirror image. -/
theorem walk_mirror_tetrahedron (d : (⊤ : SimpleGraph (Fin 4)).Dart) : walk tetrahedron.mirror d =
    List.iterate (⇑(tetrahedron.mirror.rot⁻¹ * tetrahedron.mirror.flip)) d 3 :=
  walk_eq_iterate _ (by decide) (by decide +kernel +revert) (by decide +kernel +revert)

/-- The edges run from the larger to the smaller corner. -/
private def negDownwards : Orientation tetrahedron.mirror :=
  ⟨fun d => decide (d.snd < d.fst), by decide +kernel⟩

/-- First sides from which the vertices can be joined. -/
private def negBase : {b : Fin 4 → (⊤ : SimpleGraph (Fin 4)).Dart //
    ∀ f, tetrahedron.mirror.face (b f) = f} :=
  ⟨![side 1 3, side 2 3, side 3 1, side 1 2], by decide +kernel⟩

private theorem walk13 :
    walk tetrahedron.mirror (side 1 3) = [side 1 3, side 3 2, side 2 1] := walk_mirror_tetrahedron _

private theorem walk23 :
    walk tetrahedron.mirror (side 2 3) = [side 2 3, side 3 0, side 0 2] := walk_mirror_tetrahedron _

private theorem walk12 :
    walk tetrahedron.mirror (side 1 2) = [side 1 2, side 2 0, side 0 1] := walk_mirror_tetrahedron _

/-- The vertices in the triangles joined one after the other. -/
private def negContraction :
    Contraction tetrahedron.mirror negBase.1 [side 3 1, side 1 0, side 0 3] [] :=
  .trans (.join 0 (side 1 3) [side 3 2, side 2 1] [side 1 0, side 0 3] walk13)
  (.trans (.cons (side 3 2) (.join 3 (side 1 2) [side 2 0, side 0 1] [side 1 0, side 0 3] walk12))
  (.trans (.cons (side 3 2) (.cons (side 2 0) (.cap (side 1 0) [side 0 3])))
  (.trans (.join 1 (side 2 3) [side 3 0, side 0 2] [side 2 0, side 0 3] walk23)
  (.trans (.cons (side 3 0) (.cap (side 2 0) [side 0 3])) (.cap (side 0 3) [])))))

/-- The three sides of a triangle of the tetrahedron. -/
theorem walk_tetrahedron (d : (⊤ : SimpleGraph (Fin 4)).Dart) : walk tetrahedron d =
    List.iterate (⇑(tetrahedron.rot⁻¹ * tetrahedron.flip)) d 3 :=
  walk_eq_iterate _ (by decide) (by decide +kernel +revert) (by decide +kernel +revert)

/-- The edges run from the larger to the smaller corner. -/
private def posDownwards : Orientation tetrahedron :=
  ⟨fun d => decide (d.snd < d.fst), by decide +kernel⟩

/-- First sides from which the vertices can be joined. -/
private def posBase :
    {b : Fin 4 → (⊤ : SimpleGraph (Fin 4)).Dart // ∀ f, tetrahedron.face (b f) = f} :=
  ⟨![side 2 3, side 3 2, side 1 3, side 0 2], by decide +kernel⟩

private theorem pos23 : walk tetrahedron (side 2 3) = [side 2 3, side 3 1, side 1 2] :=
  walk_tetrahedron _

private theorem pos02 : walk tetrahedron (side 0 2) = [side 0 2, side 2 1, side 1 0] :=
  walk_tetrahedron _

private theorem pos13 : walk tetrahedron (side 1 3) = [side 1 3, side 3 0, side 0 1] :=
  walk_tetrahedron _

/-- The vertices in the triangles joined one after the other. -/
private def posContraction :
    Contraction tetrahedron posBase.1 [side 3 2, side 2 0, side 0 3] [] :=
  .trans (.cons (side 3 2) (.join 3 (side 0 2) [side 2 1, side 1 0] [side 0 3] pos02))
  (.trans (.join 0 (side 2 3) [side 3 1, side 1 2] [side 2 1, side 1 0, side 0 3] pos23)
  (.trans (.cons (side 3 1) (.cap (side 2 1) [side 1 0, side 0 3]))
  (.trans (.join 2 (side 1 3) [side 3 0, side 0 1] [side 1 0, side 0 3] pos13)
  (.trans (.cons (side 3 0) (.cap (side 1 0) [side 0 3])) (.cap (side 0 3) [])))))

section Eval

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {L : (⊤ : SimpleGraph (Fin 4)).Dart → C}

private theorem eval_posContraction {e : ∀ d, L (tetrahedron.flip d) ⊗ L d ⟶ 𝟙_ C}
    {ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk tetrahedron (posBase.1 f))}
    {j3 : L (side 2 0) ⟶ listObj L [side 2 1, side 1 0]}
    {j0 : L (side 3 2) ⟶ listObj L [side 3 1, side 1 2]}
    {j2 : L (side 3 1) ⟶ listObj L [side 3 0, side 0 1]}
    {pa : L (side 0 1) ⊗ L (side 1 0) ⟶ 𝟙_ C} {pc : L (side 1 2) ⊗ L (side 2 1) ⟶ 𝟙_ C}
    {pf : L (side 3 0) ⊗ L (side 0 3) ⟶ 𝟙_ C}
    (h3 : contractLeg (e (side 0 2)) (ψ 3 ≫ (castIso L pos02).hom) = j3)
    (h0 : contractLeg (e (side 2 3)) (ψ 0 ≫ (castIso L pos23).hom) = j0)
    (h2 : contractLeg (e (side 1 3)) (ψ 2 ≫ (castIso L pos13).hom) = j2)
    (ha : e (side 1 0) = pa) (hc : e (side 2 1) = pc) (hf : e (side 0 3) = pf) :
    posContraction.eval L e ψ = (L (side 3 2) ◁ (j3 ▷ _ ≫ (appIso L _ [side 0 3]).inv)) ≫
      (j0 ▷ _ ≫ (appIso L _ [side 2 1, side 1 0, side 0 3]).inv) ≫
      (L (side 3 1) ◁
        ((α_ _ _ _).inv ≫ pc ▷ (L (side 1 0) ⊗ L (side 0 3) ⊗ 𝟙_ C) ≫ (λ_ _).hom)) ≫
      (j2 ▷ _ ≫ (appIso L _ [side 1 0, side 0 3]).inv) ≫
      (L (side 3 0) ◁ ((α_ _ _ _).inv ≫ pa ▷ (L (side 0 3) ⊗ 𝟙_ C) ≫ (λ_ _).hom)) ≫
      ((α_ _ _ _).inv ≫ pf ▷ 𝟙_ C ≫ (λ_ _).hom) := by
  subst h3 h0 h2 ha hc hf
  rfl

private theorem eval_negContraction {e : ∀ d, L (tetrahedron.mirror.flip d) ⊗ L d ⟶ 𝟙_ C}
    {ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk tetrahedron.mirror (negBase.1 f))}
    {j0 : L (side 3 1) ⟶ listObj L [side 3 2, side 2 1]}
    {j1 : L (side 3 2) ⟶ listObj L [side 3 0, side 0 2]}
    {j3 : L (side 2 1) ⟶ listObj L [side 2 0, side 0 1]}
    {pa : L (side 0 1) ⊗ L (side 1 0) ⟶ 𝟙_ C} {pb : L (side 0 2) ⊗ L (side 2 0) ⟶ 𝟙_ C}
    {pf : L (side 3 0) ⊗ L (side 0 3) ⟶ 𝟙_ C}
    (h0 : contractLeg (e (side 1 3)) (ψ 0 ≫ (castIso L walk13).hom) = j0)
    (h1 : contractLeg (e (side 2 3)) (ψ 1 ≫ (castIso L walk23).hom) = j1)
    (h3 : contractLeg (e (side 1 2)) (ψ 3 ≫ (castIso L walk12).hom) = j3)
    (ha : e (side 1 0) = pa) (hb : e (side 2 0) = pb) (hf : e (side 0 3) = pf) :
    negContraction.eval L e ψ = (j0 ▷ _ ≫ (appIso L _ [side 1 0, side 0 3]).inv) ≫
      (L (side 3 2) ◁ (j3 ▷ _ ≫ (appIso L _ [side 1 0, side 0 3]).inv)) ≫
      (L (side 3 2) ◁ L (side 2 0) ◁
        ((α_ _ _ _).inv ≫ pa ▷ (L (side 0 3) ⊗ 𝟙_ C) ≫ (λ_ _).hom)) ≫
      (j1 ▷ _ ≫ (appIso L _ [side 2 0, side 0 3]).inv) ≫
      (L (side 3 0) ◁ ((α_ _ _ _).inv ≫ pb ▷ (L (side 0 3) ⊗ 𝟙_ C) ≫ (λ_ _).hom)) ≫
      ((α_ _ _ _).inv ≫ pf ▷ 𝟙_ C ≫ (λ_ _).hom) := by
  subst h0 h1 h3 ha hb hf
  rfl

/-- A vertex written with another list of its legs. -/
theorem comp_castIso_eq_of_heq {D : Type t} {L : D → C} {l l' : List D} (h : l = l')
    {ψ : 𝟙_ C ⟶ listObj L l} {φ : 𝟙_ C ⟶ listObj L l'} (hψ : HEq ψ φ) :
    ψ ≫ (castIso L h).hom = φ := by
  subst h
  exact (Category.comp_id ψ).trans (eq_of_heq hψ)

end Eval

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The evaluation on the sphere as the value of a contraction of the vertices, with other first
sides. -/
theorem graphEvaluation_smul_id_turnWalk {D V E F : Type} [Finite D]
    {M : CombinatorialMapB D V E F} (hM : M.HasGenus 0) (o : Orientation M)
    (base base' : {b : F → D // ∀ f, M.face (b f) = f}) {f₀ : F} {l : List D}
    (hl : walk M (base'.1 f₀) = l) (s : Contraction M base'.1 l []) (hs : (f₀ :: s.faces).Nodup)
    (hs' : ∀ f, f ∈ f₀ :: s.faces) (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M hM o base X ψ • 𝟙 (𝟙_ C) =
      (turnWalk M (leg M o X) ((base.2 f₀).trans (base'.2 f₀).symm) (ψ f₀) ≫
        (castIso _ hl).hom) ≫ s.eval (leg M o X) (legPairing o X)
          fun f => turnWalk M (leg M o X) ((base.2 f).trans (base'.2 f).symm) (ψ f) := by
  subst hl
  rw [← graphEvaluation_turnWalk k hM o base base' X ψ,
    Contraction.graphEvaluation_smul_id k hM o base' s hs hs' X, castIso_refl, Iso.refl_hom,
    Category.comp_id]

variable {S : CombinatorialMapB (⊤ : SimpleGraph (Fin 4)).Dart (Fin 4)
    (⊤ : SimpleGraph (Fin 4)).edgeSet (Fin 4)} {hM : S.HasGenus 0} {o : Orientation S}
  (ho : ∀ d, o.1 d = decide (d.snd < d.fst))
  {base : {b : Fin 4 → (⊤ : SimpleGraph (Fin 4)).Dart // ∀ f, S.face (b f) = f}}
  (hbase : ∀ i, (base.1 i).fst = if i = 3 then 2 else 3)
  {X : (⊤ : SimpleGraph (Fin 4)).edgeSet → C} {a b c d e f : C} (hX : X = edgeColours a b c d e f)
  {ψ : ∀ i, 𝟙_ C ⟶ boundaryWord S o base.1 X i}
include ho hbase hX

/-- The evaluation of the graph dual to the boundary of a tetrahedron, seen from inside. -/
theorem graphEvaluation_mirror_tetrahedron (hS : S = tetrahedron.mirror)
    {α : e ⟶ d ⊗ c} {γ : f ⟶ e ⊗ a} {β : d ⊗ b ⟶ f} {δ : c ⊗ a ⟶ b}
    (h0 : HEq (ψ 0) (turnOutgoing k d e c α)) (h1 : HEq (ψ 1) (turnMerging k d f b β))
    (h2 : HEq (ψ 2) (turnOutgoing k e f a γ)) (h3 : HEq (ψ 3) (turnMerging k c b a δ)) :
    graphEvaluation k S hM o base X ψ = negWeight (sphericalTrace k) a b c d e f α γ β δ := by
  subst hS hX
  obtain rfl : o = negDownwards := Subtype.ext (funext ho)
  have hb : base.1 = ![side 3 2, side 3 0, side 3 1, side 2 0] := by
    have key : ∀ (i : Fin 4) (x : (⊤ : SimpleGraph (Fin 4)).Dart), tetrahedron.mirror.face x = i →
        x.fst = (if i = 3 then 2 else 3) →
          x = (![side 3 2, side 3 0, side 3 1, side 2 0] : Fin 4 → _) i := by decide +kernel
    exact funext fun i => key i _ (base.2 i) (hbase i)
  obtain ⟨base, hb'⟩ := base
  obtain rfl : base = _ := hb
  let L := leg tetrahedron.mirror negDownwards (edgeColours a b c d e f)
  have w32 : walk tetrahedron.mirror (side 3 2) = [side 3 2, side 2 1, side 1 3] :=
    walk_mirror_tetrahedron _
  have w30 : walk tetrahedron.mirror (side 3 0) = [side 3 0, side 0 2, side 2 3] :=
    walk_mirror_tetrahedron _
  have w31 : walk tetrahedron.mirror (side 3 1) = [side 3 1, side 1 0, side 0 3] :=
    walk_mirror_tetrahedron _
  have w20 : walk tetrahedron.mirror (side 2 0) = [side 2 0, side 0 1, side 1 2] :=
    walk_mirror_tetrahedron _
  let P := legPairing negDownwards (edgeColours a b c d e f)
  have p13 : P (side 1 3) = pivotalEvaluation e := Category.id_comp _
  have p23 : P (side 2 3) = pivotalEvaluation d := Category.id_comp _
  have p12 : P (side 1 2) = pivotalEvaluation c := Category.id_comp _
  have p10 : P (side 1 0) = ε_ a (aᘁ : C) := Category.id_comp _
  have p20 : P (side 2 0) = ε_ b (bᘁ : C) := Category.id_comp _
  have p03 : P (side 0 3) = pivotalEvaluation f := Category.id_comp _
  have j2 := (congrArg (· ≫ (castIso L w31).hom) (turnWalk_self (M := tetrahedron.mirror)
    (A := L) rfl (ψ 2))).trans (comp_castIso_eq_of_heq w31 h2)
  have j0 := contractLeg_turnWalk (M := tetrahedron.mirror) (L := L) (X := e)
    (x := side 3 2) (y := side 3 2) (z := side 2 1) (d := side 1 3)
    (contractLeg_coevaluation e p13) w32 walk13 rfl (comp_castIso_eq_of_heq w32 h0)
  have j1 := contractLeg_turnWalk (M := tetrahedron.mirror) (L := L) (X := d)
    (x := side 3 0) (y := side 3 0) (z := side 0 2) (d := side 2 3)
    (contractLeg_coevaluation d p23) w30 walk23 rfl (comp_castIso_eq_of_heq w30 h1)
  have j3 := contractLeg_turnWalk (M := tetrahedron.mirror) (L := L) (X := c)
    (x := side 2 0) (y := side 2 0) (z := side 0 1) (d := side 1 2)
    (contractLeg_coevaluation c p12) w20 walk12 rfl (comp_castIso_eq_of_heq w20 h3)
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap
    (IsFusion.unit_end (k := k) (C := C))) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [negWeight, sphericalTrace_smul_id, IsSpherical.leftTrace_eq_rightTrace,
    graphEvaluation_smul_id_turnWalk k hM _ _ negBase (f₀ := 2)
    (l := [side 3 1, side 1 0, side 0 3]) w31 negContraction (by decide) (by decide)]
  refine (congrArg₂ (· ≫ ·) j2 (eval_negContraction j0 j1 j3 p10 p20 p03)).trans ?_
  refine (join_neg _ _ _ _ _ _ _ _).trans ?_
  have hδ := (tensorRightHomEquiv c a (aᘁ : C) b).symm_apply_apply δ
  have hβ := (tensorRightHomEquiv d b (bᘁ : C) f).symm_apply_apply β
  refine (congrArg (η_ f (fᘁ : C) ≫ · ▷ (fᘁ : C) ≫ pivotalEvaluation f)
    (congrArg₂ (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ · ≫ ·) hδ hβ)).trans ?_
  simp only [rightTrace, pivotalEvaluation, comp_whiskerRight, Category.assoc]

/-- The evaluation of the graph dual to the boundary of a tetrahedron, seen from outside. -/
theorem graphEvaluation_tetrahedron (hS : S = tetrahedron)
    {α : d ⊗ c ⟶ e} {γ : e ⊗ a ⟶ f} {β : f ⟶ d ⊗ b} {δ : b ⟶ c ⊗ a}
    (h0 : HEq (ψ 0) (turnMerging k d e c α)) (h1 : HEq (ψ 1) (turnOutgoing k d f b β))
    (h2 : HEq (ψ 2) (turnMerging k e f a γ)) (h3 : HEq (ψ 3) (turnOutgoing k c b a δ)) :
    graphEvaluation k S hM o base X ψ = posWeight (sphericalTrace k) a b c d e f β δ α γ := by
  subst hS hX
  obtain rfl : o = posDownwards := Subtype.ext (funext ho)
  have hb : base.1 = ![side 3 1, side 3 2, side 3 0, side 2 1] := by
    have key : ∀ (i : Fin 4) (x : (⊤ : SimpleGraph (Fin 4)).Dart), tetrahedron.face x = i →
        x.fst = (if i = 3 then 2 else 3) →
          x = (![side 3 1, side 3 2, side 3 0, side 2 1] : Fin 4 → _) i := by decide +kernel
    exact funext fun i => key i _ (base.2 i) (hbase i)
  obtain ⟨base, hb'⟩ := base
  obtain rfl : base = _ := hb
  let L := leg tetrahedron posDownwards (edgeColours a b c d e f)
  have w32 : walk tetrahedron (side 3 2) = [side 3 2, side 2 0, side 0 3] := walk_tetrahedron _
  have w31 : walk tetrahedron (side 3 1) = [side 3 1, side 1 2, side 2 3] := walk_tetrahedron _
  have w30 : walk tetrahedron (side 3 0) = [side 3 0, side 0 1, side 1 3] := walk_tetrahedron _
  have w21 : walk tetrahedron (side 2 1) = [side 2 1, side 1 0, side 0 2] := walk_tetrahedron _
  let P := legPairing posDownwards (edgeColours a b c d e f)
  have p02 : P (side 0 2) = pivotalEvaluation b := Category.id_comp _
  have p23 : P (side 2 3) = pivotalEvaluation d := Category.id_comp _
  have p13 : P (side 1 3) = pivotalEvaluation e := Category.id_comp _
  have p10 : P (side 1 0) = ε_ a (aᘁ : C) := Category.id_comp _
  have p21 : P (side 2 1) = ε_ c (cᘁ : C) := Category.id_comp _
  have p03 : P (side 0 3) = pivotalEvaluation f := Category.id_comp _
  have j1 := (congrArg (· ≫ (castIso L w32).hom) (turnWalk_self (M := tetrahedron)
    (A := L) rfl (ψ 1))).trans (comp_castIso_eq_of_heq w32 h1)
  have j3 := contractLeg_turnWalk (M := tetrahedron) (L := L) (X := b)
    (x := side 2 1) (y := side 2 1) (z := side 1 0) (d := side 0 2)
    (contractLeg_coevaluation b p02) w21 pos02 rfl (comp_castIso_eq_of_heq w21 h3)
  have j0 := contractLeg_turnWalk (M := tetrahedron) (L := L) (X := d)
    (x := side 3 1) (y := side 3 1) (z := side 1 2) (d := side 2 3)
    (contractLeg_coevaluation d p23) w31 pos23 rfl (comp_castIso_eq_of_heq w31 h0)
  have j2 := contractLeg_turnWalk (M := tetrahedron) (L := L) (X := e)
    (x := side 3 0) (y := side 3 0) (z := side 0 1) (d := side 1 3)
    (contractLeg_coevaluation e p13) w30 pos13 rfl (comp_castIso_eq_of_heq w30 h2)
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap
    (IsFusion.unit_end (k := k) (C := C))) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [posWeight, sphericalTrace_smul_id, IsSpherical.leftTrace_eq_rightTrace,
    graphEvaluation_smul_id_turnWalk k hM _ _ posBase (f₀ := 1)
    (l := [side 3 2, side 2 0, side 0 3]) w32 posContraction (by decide) (by decide)]
  refine (congrArg₂ (· ≫ ·) j1 (eval_posContraction j3 j0 j2 p10 p21 p03)).trans ?_
  refine (join_pos _ _ _ _ _ _ _ _).trans ?_
  have hα := (tensorRightHomEquiv d c (cᘁ : C) e).symm_apply_apply α
  have hγ := (tensorRightHomEquiv e a (aᘁ : C) f).symm_apply_apply γ
  refine (congrArg (η_ f (fᘁ : C) ≫ · ▷ (fᘁ : C) ≫ pivotalEvaluation f)
    (congrArg₂ (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ · ▷ a ≫ ·) hα hγ)).trans ?_
  simp only [rightTrace, pivotalEvaluation, comp_whiskerRight, Category.assoc]

end Graph

end TuraevViro
