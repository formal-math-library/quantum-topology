/-
The string-net space does not depend on the orientation of the edges.
-/
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The string-net space for another orientation of the edges

The string-net space `StringNet.space` of a cell decomposition is written with an orientation of
the edges: the strand across an edge is directed from the left to the right of the positive
dart. In a pivotal category the choice does not matter. A graph for the orientation `o` is a
graph for another orientation `o'` once the colour of every strand on whose edge the two
orientations differ is replaced by its dual; at the end of such a strand where it now arrives
as the dual of the dual colour, the pivotal isomorphism is inserted.

## Main results

* `StringNet.reverseColour`: the colours of the strands for the other orientation.
* `StringNet.reorient`: the linear isomorphism of the string-net spaces for two orientations.
* `StringNet.reorient_mk`: its value on the class of a coloured graph.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Signs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A signed strand as a signed strand for another sign: for the signs `b`, `b'` and the flag
`t` that says whether they agree, the strand of colour `Z` and sign `b` is the strand of sign
`b'` of colour `Z` when the signs agree and `Zᘁ` when they differ, by the pivotal isomorphism
`Z ≅ Zᘁᘁ` when the sign changes from `true` to `false`. -/
def reverseLeg : ∀ (b b' t : Bool), (b == b') = t → ∀ Z : C,
    (signed b Z ≅ signed b' (cond t Z (Zᘁ : C)))
  | true, true, true, _, Z => Iso.refl Z
  | false, false, true, _, Z => Iso.refl (Zᘁ : C)
  | true, false, false, _, Z => PivotalCategoryB.pivotalIso Z
  | false, true, false, _, Z => Iso.refl (Zᘁ : C)
  | true, true, false, h, _ => absurd h (by decide)
  | false, false, false, h, _ => absurd h (by decide)
  | true, false, true, h, _ => absurd h (by decide)
  | false, true, true, h, _ => absurd h (by decide)

/-- A morphism `g : Z ⟶ W` as a morphism from the colour of `Z` for another sign to the middle
colour: `W` when the signs agree, `Zᘁ` when they differ. -/
def midHom₁ : ∀ (t : Bool) {Z W : C} (_ : Z ⟶ W), (cond t Z (Zᘁ : C) ⟶ cond t W (Zᘁ : C))
  | true, _, _, g => g
  | false, Z, _, _ => 𝟙 (Zᘁ : C)

/-- A morphism `g : Z ⟶ W` as a morphism from the colour of `W` for another sign to the middle
colour: `W` when the signs agree, `Zᘁ` when they differ. -/
def midHom₂ : ∀ (t : Bool) {Z W : C} (_ : Z ⟶ W), (cond t W (Wᘁ : C) ⟶ cond t W (Zᘁ : C))
  | true, _, W, _ => 𝟙 W
  | false, _, _, g => gᘁ

/-- The strand of the slide relation for `g : Z ⟶ W` and the sign `b`, as the strand of the
slide relation for the other sign between the colour of `Z` and the middle colour. -/
def midIn₁ : ∀ (b b' t : Bool), (b == b') = t → ∀ {Z W : C} (_ : Z ⟶ W),
    (mixed b Z W ⟶ mixed b' (cond t Z (Zᘁ : C)) (cond t W (Zᘁ : C)))
  | true, true, true, _, Z, _, _ => 𝟙 Z
  | false, false, true, _, _, W, _ => 𝟙 (Wᘁ : C)
  | true, false, false, _, Z, _, _ => (PivotalCategoryB.pivotalIso Z).hom
  | false, true, false, _, _, _, g => gᘁ
  | true, true, false, h, _, _, _ => absurd h (by decide)
  | false, false, false, h, _, _, _ => absurd h (by decide)
  | true, false, true, h, _, _, _ => absurd h (by decide)
  | false, true, true, h, _, _, _ => absurd h (by decide)

/-- The strand of the slide relation for `g : Z ⟶ W` and the sign `b`, as the strand of the
slide relation for the other sign between the colour of `W` and the middle colour. -/
def midIn₂ : ∀ (b b' t : Bool), (b == b') = t → ∀ {Z W : C} (_ : Z ⟶ W),
    (mixed b Z W ⟶ mixed b' (cond t W (Wᘁ : C)) (cond t W (Zᘁ : C)))
  | true, true, true, _, _, _, g => g
  | false, false, true, _, _, W, _ => 𝟙 (Wᘁ : C)
  | true, false, false, _, Z, _, _ => (PivotalCategoryB.pivotalIso Z).hom
  | false, true, false, _, _, W, _ => 𝟙 (Wᘁ : C)
  | true, true, false, h, _, _, _ => absurd h (by decide)
  | false, false, false, h, _, _, _ => absurd h (by decide)
  | true, false, true, h, _, _, _ => absurd h (by decide)
  | false, true, true, h, _, _, _ => absurd h (by decide)

/-- Towards the colour of `Z`, the strand of the slide relation for the other sign is the
strand of the slide relation, re-read for the other sign. -/
theorem midIn₁_comp_toSource : ∀ (b b' t : Bool) (h : (b == b') = t) {Z W : C} (g : Z ⟶ W),
    midIn₁ b b' t h g ≫ toSource b' (midHom₁ t g) = toSource b g ≫ (reverseLeg b b' t h Z).hom
  | true, true, true, _, _, _, _ => rfl
  | false, false, true, _, _, _, g => (Category.id_comp _).trans (Category.comp_id _).symm
  | true, false, false, _, Z, _, _ => by
    change (PivotalCategoryB.pivotalIso Z).hom ≫ (𝟙 (Zᘁ : C))ᘁ =
      𝟙 Z ≫ (PivotalCategoryB.pivotalIso Z).hom
    rw [rightAdjointMate_id, Category.comp_id, Category.id_comp]
  | false, true, false, _, _, _, _ => rfl
  | true, true, false, h, _, _, _ => absurd h (by decide)
  | false, false, false, h, _, _, _ => absurd h (by decide)
  | true, false, true, h, _, _, _ => absurd h (by decide)
  | false, true, true, h, _, _, _ => absurd h (by decide)

/-- Towards the colour of `W`, the strand of the slide relation for the other sign is the
strand of the slide relation, re-read for the other sign. -/
theorem midIn₂_comp_toSource : ∀ (b b' t : Bool) (h : (b == b') = t) {Z W : C} (g : Z ⟶ W),
    midIn₂ b b' t h g ≫ toSource b' (midHom₂ t g) = toTarget b g ≫ (reverseLeg b b' t h W).hom
  | true, true, true, _, _, _, _ => rfl
  | false, false, true, _, _, W, _ => by
    change 𝟙 (Wᘁ : C) ≫ (𝟙 W)ᘁ = 𝟙 (Wᘁ : C) ≫ 𝟙 (Wᘁ : C)
    rw [rightAdjointMate_id]
  | true, false, false, _, Z, W, g => by
    change (PivotalCategoryB.pivotalIso Z).hom ≫ (gᘁ)ᘁ = g ≫ (PivotalCategoryB.pivotalIso W).hom
    rw [PivotalCategoryB.pivotalIso_naturality]
  | false, true, false, _, _, _, _ => rfl
  | true, true, false, h, _, _, _ => absurd h (by decide)
  | false, false, false, h, _, _, _ => absurd h (by decide)
  | true, false, true, h, _, _, _ => absurd h (by decide)
  | false, true, true, h, _, _, _ => absurd h (by decide)

/-- Towards the middle colour, the two strands of the slide relation for the other sign
agree. -/
theorem midIn₁_comp_toTarget : ∀ (b b' t : Bool) (h : (b == b') = t) {Z W : C} (g : Z ⟶ W),
    midIn₁ b b' t h g ≫ toTarget b' (midHom₁ t g) = midIn₂ b b' t h g ≫ toTarget b' (midHom₂ t g)
  | true, true, true, _, _, _, g => (Category.id_comp _).trans (Category.comp_id _).symm
  | false, false, true, _, _, _, _ => rfl
  | true, false, false, _, _, _, _ => rfl
  | false, true, false, _, _, _, g => (Category.comp_id _).trans (Category.id_comp _).symm
  | true, true, false, h, _, _, _ => absurd h (by decide)
  | false, false, false, h, _, _, _ => absurd h (by decide)
  | true, false, true, h, _, _, _ => absurd h (by decide)
  | false, true, true, h, _, _, _ => absurd h (by decide)

/-- The colour of a strand after its sign has been changed forth and back is isomorphic to the
colour: equal when the signs agree, the double dual when they differ. -/
def reverseReverseIso : ∀ (t t' : Bool), t' = t → ∀ Z : C,
    (Z ≅ cond t' (cond t Z (Zᘁ : C)) ((cond t Z (Zᘁ : C))ᘁ : C))
  | true, true, _, Z => Iso.refl Z
  | false, false, _, Z => PivotalCategoryB.pivotalIso Z
  | true, false, h, _ => absurd h (by decide)
  | false, true, h, _ => absurd h (by decide)

/-- Changing the sign of a strand forth and back is the isomorphism of the colour with the
colour changed twice. -/
theorem reverseLeg_reverseLeg : ∀ (b b' t t' : Bool) (h : (b == b') = t) (h' : (b' == b) = t')
    (ht : t' = t) (Z : C),
    (reverseLeg b b' t h Z).hom ≫ (reverseLeg b' b t' h' (cond t Z (Zᘁ : C))).hom =
      signedHom b (reverseReverseIso t t' ht Z)
  | true, true, true, true, _, _, _, _ => Category.id_comp _
  | false, false, true, true, _, _, _, Z => by
    change 𝟙 (Zᘁ : C) ≫ 𝟙 (Zᘁ : C) = (𝟙 Z)ᘁ
    rw [rightAdjointMate_id, Category.id_comp]
  | true, false, false, false, _, _, _, _ => Category.comp_id _
  | false, true, false, false, _, _, _, Z => by
    change 𝟙 (Zᘁ : C) ≫ (PivotalCategoryB.pivotalIso (Zᘁ : C)).hom =
      ((PivotalCategoryB.pivotalIso Z).inv)ᘁ
    rw [Category.id_comp, ← Category.comp_id (PivotalCategoryB.pivotalIso (Zᘁ : C)).hom,
      ← rightAdjointMate_id, ← (PivotalCategoryB.pivotalIso Z).inv_hom_id,
      comp_rightAdjointMate, ← Category.assoc,
      PivotalCategoryB.pivotalIso_rightDual_hom_comp, Category.id_comp]
  | true, true, false, _, h, _, _, _ => absurd h (by decide)
  | true, true, true, false, _, h, _, _ => absurd h (by decide)
  | false, false, false, _, h, _, _, _ => absurd h (by decide)
  | false, false, true, false, _, h, _, _ => absurd h (by decide)
  | true, false, true, _, h, _, _, _ => absurd h (by decide)
  | true, false, false, true, _, h, _, _ => absurd h (by decide)
  | false, true, true, _, h, _, _, _ => absurd h (by decide)
  | false, true, false, true, _, h, _, _ => absurd h (by decide)

end Signs

section Space

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)
  (base : F → D)

/-- Whether two orientations agree on an edge: the sign for the second orientation of the dart
that is positive for the first. -/
noncomputable def agree (e : E) : Bool :=
  o'.1 (posDart M o e)

/-- Two orientations agree on the edge of a dart when they give the dart the same sign. -/
theorem beq_eq_agree (d : D) : (o.1 d == o'.1 d) = agree M o o' (M.edge d) := by
  unfold agree
  cases h : o.1 d
  · rw [posDart_edge_of_neg M o h, o'.2]
    cases o'.1 d <;> rfl
  · rw [posDart_edge_of_pos M o h]
    cases o'.1 d <;> rfl

/-- The relation of agreeing on an edge is symmetric. -/
theorem agree_comm (e : E) : agree M o' o e = agree M o o' e := by
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  rw [← beq_eq_agree, ← beq_eq_agree]
  cases o.1 d <;> cases o'.1 d <;> rfl

/-- The colours of the strands of a coloured graph for another orientation of the edges: the
colour of a strand is kept when the two orientations agree on its edge, and replaced by its
dual when they differ. -/
noncomputable def reverseColour (X : E → C) (e : E) : C :=
  cond (agree M o o' e) (X e) ((X e)ᘁ : C)

/-- The strand that leaves a face across a dart, as the strand of the graph for another
orientation of the edges. -/
noncomputable def reverseLegIso (X : E → C) (d : D) :
    leg M o X d ≅ leg M o' (reverseColour M o o' X) d :=
  reverseLeg (o.1 d) (o'.1 d) (agree M o o' (M.edge d)) (beq_eq_agree M o o' d) (X (M.edge d))

/-- The linear map between the string-net spaces for two orientations of the edges that reads a
coloured graph as a graph for the other orientation. -/
noncomputable def reorientMap : space k C M o base →ₗ[k] space k C M o' base :=
  lift
    (fun X ψ => mk k M o' base (reverseColour M o o' X) fun f =>
      ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f)))
    (fun X ψ ψ₁ ψ₂ f h hf => mk_add f
      (fun f' hf' => ⟨by rw [(h f' hf').1], by rw [(h f' hf').2]⟩)
      (by rw [hf, Preadditive.add_comp]))
    (fun X ψ ψ₁ f c h hf => mk_smul f c (fun f' hf' => by rw [h f' hf'])
      (by rw [hf, Linear.smul_comp]))
    (fun X Y g ψ => by
      have s1 := mk_slide (k := k) (M := M) (o := o') (base := base)
        (fun e => midHom₁ (agree M o o' e) (g e))
        (fun f => ψ f ≫ listMap (fun d => midIn₁ (o.1 d) (o'.1 d) (agree M o o' (M.edge d))
          (beq_eq_agree M o o' d) (g (M.edge d))) (walk M (base f)))
      have s2 := mk_slide (k := k) (M := M) (o := o') (base := base)
        (fun e => midHom₂ (agree M o o' e) (g e))
        (fun f => ψ f ≫ listMap (fun d => midIn₂ (o.1 d) (o'.1 d) (agree M o o' (M.edge d))
          (beq_eq_agree M o o' d) (g (M.edge d))) (walk M (base f)))
      simp only [Category.assoc, ← listMap_comp, midIn₁_comp_toSource, midIn₁_comp_toTarget,
        midIn₂_comp_toSource] at s1 s2
      simp only [Category.assoc, ← listMap_comp]
      exact s1.trans s2.symm)

/-- The value of the map between the string-net spaces for two orientations on the class of a
coloured graph. -/
theorem reorientMap_mk (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    reorientMap k M o o' base (mk k M o base X ψ) =
      mk k M o' base (reverseColour M o o' X) fun f =>
        ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f)) :=
  lift_mk ..

/-- Reading a graph for another orientation of the edges and back gives the graph. -/
theorem reorientMap_comp_reorientMap :
    reorientMap k (C := C) M o' o base ∘ₗ reorientMap k M o o' base = LinearMap.id := by
  refine hom_ext fun X ψ => ?_
  rw [LinearMap.comp_apply, reorientMap_mk, reorientMap_mk, LinearMap.id_apply,
    mk_comp_signedHom (k := k) o base (fun e => reverseReverseIso (agree M o o' e)
      (agree M o' o e) (agree_comm M o o' e) (X e)) ψ]
  congr 1
  funext f
  rw [Category.assoc, ← listMap_comp]
  congr 2
  funext d
  exact reverseLeg_reverseLeg (o.1 d) (o'.1 d) (agree M o o' (M.edge d))
    (agree M o' o (M.edge d)) (beq_eq_agree M o o' d) (beq_eq_agree M o' o d)
    (agree_comm M o o' (M.edge d)) (X (M.edge d))

/-- **The string-net space does not depend on the orientation of the edges.** The linear
isomorphism between the string-net spaces for two orientations reads a coloured graph as a
graph for the other orientation. -/
noncomputable def reorient : space k C M o base ≃ₗ[k] space k C M o' base :=
  LinearEquiv.ofLinearMap (reorientMap k M o o' base) (reorientMap k M o' o base)
    (reorientMap_comp_reorientMap k M o' o base) (reorientMap_comp_reorientMap k M o o' base)

/-- The isomorphism between the string-net spaces for two orientations of the edges maps the
class of a coloured graph to the class of the graph with the dual colours on the strands on
whose edges the orientations differ, and the same vertices, re-read. -/
theorem reorient_mk (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    reorient k M o o' base (mk k M o base X ψ) =
      mk k M o' base (reverseColour M o o' X) fun f =>
        ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f)) :=
  reorientMap_mk k M o o' base X ψ

end Space

end StringNet
