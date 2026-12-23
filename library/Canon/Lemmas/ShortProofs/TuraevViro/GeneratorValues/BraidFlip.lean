/-
The flip of an edge of the pants that carries it to the other side of a disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Winding
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.CircleResolution

/-!
# The flip of an edge past a disc

The pants are one 2-cell with the sides `S`, `A`, `K`, `B`, `K`: the edge `K` runs to the disc
with the word `B` and `S` is the word of the other leg.  The edge that runs around `S` first cuts
this 2-cell along a diagonal, and the flip to it adds the diagonal and erases the old edge.  On
the vertices in which strands of the Drinfeld centre run to the discs, summed over `K` with the
dimensions, the flip gives the vertex with the word `S` carried to the other side of `A`, and for
the three discs of the pants this is the braiding of the two legs.

## Main definitions

* `swapLeg`: the mate with the word `S` carried around its strand.
* `loopKink`: the kink that this makes on a strand.

## Main results

* `sum_scalarDim_smul_flipPastDisc`: the flip of the strand.
* `sum_scalarDim_smul_split`: the vertex split along the diagonal.
* `comp_loopKink`: the kink of a leg of a central vertex is a turn and a half-braiding.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet TensorNetwork StateSum

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The mate `R` of two discs with the first of their words carried around the strand `y` to the
end, crossing it by the inverse half-braiding. -/
def swapLeg (y : Center C) {S A : C} (R : y.1 ⟶ S ⊗ A) : y.1 ⟶ A ⊗ S :=
  (λ_ y.1).inv ≫ pivotalCoevaluation S ▷ y.1 ≫ (α_ (Sᘁ : C) S y.1).hom ≫
    (Sᘁ : C) ◁ ((y.2.β S).inv ≫ R ▷ S ≫ (α_ S A S).hom) ≫ (α_ (Sᘁ : C) S (A ⊗ S)).inv ≫
    ε_ S (Sᘁ : C) ▷ (A ⊗ S) ≫ (λ_ (A ⊗ S)).hom

/-- A morphism into a product whose first factor `S` is contracted with the dual `Sᘁ`. -/
def capFirst {S A X Y : C} (f : X ⟶ (S ⊗ A) ⊗ Y) : (Sᘁ : C) ⊗ X ⟶ A ⊗ Y :=
  (Sᘁ : C) ◁ f ≫ (α_ (Sᘁ : C) (S ⊗ A) Y).inv ≫
    ((α_ (Sᘁ : C) S A).inv ≫ ε_ S (Sᘁ : C) ▷ A ≫ (λ_ A).hom) ▷ Y

/-- The vertex of the pants at `S ⊗ L`, with the strand `S` closed around it, is the vertex at
`L` with `S` carried around the strand of the centre. -/
theorem strand_tensor_capFirst (y : Center C) {S A B : C} (R : y.1 ⟶ S ⊗ A)
    (v : 𝟙_ C ⟶ y.1 ⊗ B) (L : C) :
    ((λ_ L).inv ≫ pivotalCoevaluation S ▷ L ≫ (α_ (Sᘁ : C) S L).hom) ≫
        capFirst (strand y R v (S ⊗ L)) ≫ A ◁ (α_ S L B).hom ≫ (α_ A S (L ⊗ B)).inv =
      strand y (swapLeg y R) v L := by
  have hm : (y.2.β (S ⊗ L)).inv =
      (α_ S L y.1).hom ≫ S ◁ (y.2.β L).inv ≫ (α_ S y.1 L).inv ≫
        (y.2.β S).inv ▷ L ≫ (α_ y.1 S L).hom := by
    apply Iso.inv_ext
    rw [y.2.monoidal]
    simp
  calc
    _ = 𝟙 _ ⊗≫ (pivotalCoevaluation S ▷ L ≫ ((Sᘁ : C) ⊗ S) ◁
            ((ρ_ L).inv ≫ L ◁ v ⊗≫ (y.2.β L).inv ▷ B)) ⊗≫
          (Sᘁ : C) ◁ ((y.2.β S).inv ≫ R ▷ S) ▷ (L ⊗ B) ⊗≫
          ε_ S (Sᘁ : C) ▷ (A ⊗ S) ▷ (L ⊗ B) ⊗≫ 𝟙 _ := by
      dsimp only [strand, capFirst]
      rw [hm]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      dsimp only [strand, swapLeg]
      monoidal

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]

omit [IsSpherical C] in
/-- **The flip of an edge of the pants past a disc**: summed over the classes of simple objects
with the dimensions, it is the vertex with the word of that disc carried to the other side. -/
theorem sum_scalarDim_smul_flipPastDisc (hC : IsFusion k C) [Fintype (SimpleClass C)]
    (y : Center C) {S A B : C} (R : y.1 ⟶ S ⊗ A) (v : 𝟙_ C ⟶ y.1 ⊗ B) (L : C)
    {ι : SimpleClass C → Type*} [∀ κ, Fintype (ι κ)]
    (β : ∀ κ, ι κ → ((Sᘁ : C) ⊗ κ.out ⟶ L)) (β' : ∀ κ, ι κ → (L ⟶ (Sᘁ : C) ⊗ κ.out))
    (h : ∀ κ, IsDualPair (tracePairing (scalarTraceForm k) ((Sᘁ : C) ⊗ κ.out) L) (β κ) (β' κ)) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        β' κ t ≫ capFirst (strand y R v κ.out) ≫ A ◁ ((capLeft S κ.out ≫ S ◁ β κ t) ▷ B) ≫
          A ◁ (α_ S L B).hom ≫ (α_ A S (L ⊗ B)).inv =
      strand y (swapLeg y R) v L := by
  let out := fun κ (t : ι κ) => capLeft S κ.out ≫ S ◁ β κ t
  let inn := fun κ (t : ι κ) => S ◁ β' κ t ≫ cupLeft S κ.out
  have hid : ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
      inn κ t ≫ out κ t = 𝟙 (S ⊗ L) :=
    sum_scalarDim_smul_sum_comp k hC _ _ _ fun κ => isDualPair_capLeft_cupLeft k hC (h κ)
  have hinn : ∀ κ t, ((λ_ L).inv ≫ pivotalCoevaluation S ▷ L ≫ (α_ (Sᘁ : C) S L).hom) ≫
      (Sᘁ : C) ◁ inn κ t = β' κ t := fun κ t => by
    have hb : pivotalCoevaluation S ▷ (Sᘁ : C) ⊗≫ (Sᘁ : C) ◁ pivotalEvaluation S = ⊗𝟙.hom :=
      let _ := PivotalCategoryB.leftDualPairing S
      ExactPairing.evaluation_coevaluation'' (Sᘁ : C) S
    calc
      _ = 𝟙 _ ⊗≫ (pivotalCoevaluation S ▷ L ≫ ((Sᘁ : C) ⊗ S) ◁ β' κ t) ⊗≫
            (Sᘁ : C) ◁ pivotalEvaluation S ▷ κ.out ⊗≫ 𝟙 _ := by
        dsimp only [inn, cupLeft]; monoidal
      _ = 𝟙 _ ⊗≫ β' κ t ⊗≫
            (pivotalCoevaluation S ▷ (Sᘁ : C) ⊗≫ (Sᘁ : C) ◁ pivotalEvaluation S) ▷ κ.out ⊗≫
            𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by
        rw [hb]; monoidal
  have key : ∀ κ t, β' κ t ≫ capFirst (strand y R v κ.out) ≫ A ◁ ((out κ t) ▷ B) =
      ((λ_ L).inv ≫ pivotalCoevaluation S ▷ L ≫ (α_ (Sᘁ : C) S L).hom) ≫
        capFirst (strand y R v (S ⊗ L)) ≫ A ◁ ((inn κ t ≫ out κ t) ▷ B) := fun κ t => by
    conv_lhs => rw [← hinn κ t]
    simp only [Category.assoc]
    refine congrArg (_ ≫ pivotalCoevaluation S ▷ L ≫ (α_ (Sᘁ : C) S L).hom ≫ ·) ?_
    dsimp only [capFirst]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, comp_strand, whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, ← whiskerLeft_comp,
      ← comp_whiskerRight]
  rw [← strand_tensor_capFirst y R v L]
  conv_rhs =>
    rw [← Category.id_comp (A ◁ (α_ S L B).hom), ← MonoidalCategory.whiskerLeft_id,
      ← id_whiskerRight, ← hid]
  simp only [out] at key
  simp only [← Category.assoc] at key ⊢
  simp only [key, out, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, whiskerLeft_sum,
    MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul]
  simp only [Category.assoc]

omit [IsSpherical C] in
/-- The vertex of the pants split along the diagonal around `S`: summed over the colours `L` of
the diagonal with the dimensions, the two parts give back the vertex. -/
theorem sum_scalarDim_smul_split (hC : IsFusion k C) [Fintype (SimpleClass C)] {S A Y κ : C}
    (p : κ ⟶ (S ⊗ A) ⊗ Y) {ι : SimpleClass C → Type*} [∀ L, Fintype (ι L)]
    (β : ∀ L, ι L → ((Sᘁ : C) ⊗ κ ⟶ L.out)) (β' : ∀ L, ι L → (L.out ⟶ (Sᘁ : C) ⊗ κ))
    (h : ∀ L, IsDualPair (tracePairing (scalarTraceForm k) ((Sᘁ : C) ⊗ κ) L.out) (β L) (β' L)) :
    ∑ L : SimpleClass C, PivotalCategoryB.scalarDim k L.out • ∑ t,
        (capLeft S κ ≫ S ◁ β L t) ≫ S ◁ (β' L t ≫ capFirst p) ≫ (α_ S A Y).inv = p := by
  have hid : ∑ L : SimpleClass C, PivotalCategoryB.scalarDim k L.out • ∑ t,
      β L t ≫ β' L t = 𝟙 ((Sᘁ : C) ⊗ κ) :=
    sum_scalarDim_smul_sum_comp k hC _ _ _ fun L => isDualPair_tracePairing_symm k (h L)
  have hp : capLeft S κ ≫ S ◁ capFirst p ≫ (α_ S A Y).inv = p := by
    calc
      _ = 𝟙 _ ⊗≫ (η_ S (Sᘁ : C) ▷ κ ≫ (S ⊗ (Sᘁ : C)) ◁ p) ⊗≫
            S ◁ ε_ S (Sᘁ : C) ▷ (A ⊗ Y) ⊗≫ 𝟙 _ := by
        dsimp only [capLeft, capFirst]; monoidal
      _ = 𝟙 _ ⊗≫ p ⊗≫ (η_ S (Sᘁ : C) ▷ S ⊗≫ S ◁ ε_ S (Sᘁ : C)) ▷ (A ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  conv_rhs => rw [← hp, ← Category.id_comp (capFirst p), ← hid]
  simp only [Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_comp]

end Rigid

section Kink

/-- The kink that carrying a strand around itself makes on it. -/
def loopKink (z : Center C) : z.1 ⟶ z.1 :=
  (λ_ z.1).inv ≫ pivotalCoevaluation z.1 ▷ z.1 ≫ (α_ _ _ _).hom ≫
    (z.1ᘁ : C) ◁ (z.2.β z.1).inv ≫ (α_ _ _ _).inv ≫ ε_ z.1 (z.1ᘁ : C) ▷ z.1 ≫ (λ_ z.1).hom

/-- A morphism out of the strand may be applied after its kink or inside the loop. -/
theorem loopKink_comp (z : Center C) {S : C} (a : z.1 ⟶ S) :
    loopKink z ≫ a =
      (λ_ z.1).inv ≫ pivotalCoevaluation S ▷ z.1 ≫ (α_ (Sᘁ : C) S z.1).hom ≫
        (Sᘁ : C) ◁ ((z.2.β S).inv ≫ a ▷ S) ≫ (α_ (Sᘁ : C) S S).inv ≫
        ε_ S (Sᘁ : C) ▷ S ≫ (λ_ S).hom := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation S ▷ z.1 ⊗≫ (Sᘁ : C) ◁ (z.2.β S).inv ⊗≫
          ((Sᘁ : C) ◁ a ≫ ε_ S (Sᘁ : C)) ▷ S ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation S ▷ z.1 ⊗≫
          ((Sᘁ : C) ◁ (z.2.β S).inv ≫ (aᘁ) ▷ (z.1 ⊗ S)) ⊗≫
          ε_ z.1 (z.1ᘁ : C) ▷ S ⊗≫ 𝟙 _ := by
      rw [← rightAdjointMate_comp_evaluation]
      monoidal
    _ = 𝟙 _ ⊗≫ (pivotalCoevaluation S ≫ (aᘁ) ▷ S) ▷ z.1 ⊗≫ (z.1ᘁ : C) ◁ (z.2.β S).inv ⊗≫
          ε_ z.1 (z.1ᘁ : C) ▷ S ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation z.1 ▷ z.1 ⊗≫
          (z.1ᘁ : C) ◁ (a ▷ z.1 ≫ (z.2.β S).inv) ⊗≫ ε_ z.1 (z.1ᘁ : C) ▷ S ⊗≫ 𝟙 _ := by
      rw [pivotalCoevaluation_dinatural]
      monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation z.1 ▷ z.1 ⊗≫ (z.1ᘁ : C) ◁ (z.2.β z.1).inv ⊗≫
          (((z.1ᘁ : C) ⊗ z.1) ◁ a ≫ ε_ z.1 (z.1ᘁ : C) ▷ S) ⊗≫ 𝟙 _ := by
      rw [comp_halfBraiding_inv]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [loopKink]
      monoidal

/-- The word of one strand carried around two strands of the centre is the kink of the strand
followed by the crossing of the other. -/
theorem swapLeg_tensorHom (z x : Center C) {S A : C} (a : z.1 ⟶ S) (b : x.1 ⟶ A) :
    swapLeg (z ⊗ x) (a ⊗ₘ b) =
      loopKink z ▷ x.1 ≫ (x.2.β z.1).inv ≫ (b ⊗ₘ a) := by
  have hm : ((z ⊗ x).2.β S).inv = (α_ S z.1 x.1).inv ≫ (z.2.β S).inv ▷ x.1 ≫
      (α_ z.1 S x.1).hom ≫ z.1 ◁ (x.2.β S).inv ≫ (α_ z.1 x.1 S).inv := by
    apply Iso.inv_ext
    simp
  symm
  calc
    _ = 𝟙 _ ⊗≫ loopKink z ▷ x.1 ⊗≫ ((x.2.β z.1).inv ≫ x.1 ◁ a) ⊗≫ b ▷ S ⊗≫ 𝟙 _ := by
      rw [tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ (loopKink z ≫ a) ▷ x.1 ⊗≫ (x.2.β S).inv ⊗≫ b ▷ S ⊗≫ 𝟙 _ := by
      rw [← comp_halfBraiding_inv]
      monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation S ▷ (z.1 ⊗ x.1) ⊗≫ (Sᘁ : C) ◁ (z.2.β S).inv ▷ x.1 ⊗≫
          (Sᘁ : C) ◁ (a ▷ (S ⊗ x.1)) ⊗≫
          (ε_ S (Sᘁ : C) ▷ (S ⊗ x.1) ≫ (𝟙_ C) ◁ ((x.2.β S).inv ≫ b ▷ S)) ⊗≫ 𝟙 _ := by
      rw [loopKink_comp]
      monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation S ▷ (z.1 ⊗ x.1) ⊗≫ (Sᘁ : C) ◁ (z.2.β S).inv ▷ x.1 ⊗≫
          (Sᘁ : C) ◁ (a ▷ (S ⊗ x.1) ≫ S ◁ (x.2.β S).inv) ⊗≫
          (((Sᘁ : C) ⊗ S) ◁ (b ▷ S) ≫ ε_ S (Sᘁ : C) ▷ (A ⊗ S)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (ε_ S (Sᘁ : C))]
      monoidal
    _ = _ := by
      rw [← whisker_exchange a]
      dsimp only [swapLeg, Center.tensor_fst]
      rw [hm, tensorHom_def]
      monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A vertex of the centre crosses a strand: its first leg by the inverse half-braiding or its
second leg by the half-braiding. -/
theorem whiskerLeft_comp_halfBraiding_inv (z w : Center C) (u : 𝟙_ (Center C) ⟶ z ⊗ w) (U : C)
    (g : 𝟙_ C ⟶ z.1 ⊗ w.1) (hg : g = u.f) :
    U ◁ g ≫ (α_ U z.1 w.1).inv ≫ (z.2.β U).inv ▷ w.1 ≫ (α_ z.1 U w.1).hom =
      (ρ_ U).hom ≫ (λ_ U).inv ≫ g ▷ U ≫ (α_ z.1 w.1 U).hom ≫ z.1 ◁ (w.2.β U).hom := by
  subst hg
  have h := u.comm U
  simp only [Center.tensor_β, Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom] at h
  let g : 𝟙_ C ⟶ z.1 ⊗ w.1 := u.f
  change g ▷ U ≫ (α_ z.1 w.1 U).hom ≫ z.1 ◁ (w.2.β U).hom ≫ (α_ z.1 U w.1).inv ≫
    (z.2.β U).hom ▷ w.1 ≫ (α_ U z.1 w.1).hom =
    ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ g at h
  change U ◁ g ≫ (α_ U z.1 w.1).inv ≫ (z.2.β U).inv ▷ w.1 ≫ (α_ z.1 U w.1).hom =
    (ρ_ U).hom ≫ (λ_ U).inv ≫ g ▷ U ≫ (α_ z.1 w.1 U).hom ≫ z.1 ◁ (w.2.β U).hom
  rw [← cancel_epi ((λ_ U).hom ≫ (ρ_ U).inv)]
  simp only [Category.assoc]
  rw [← reassoc_of% h]
  simp

/-- The kink of the first leg of a central vertex is the turned vertex followed by the
half-braiding of the other legs. -/
theorem comp_loopKink (z w : Center C) (u : 𝟙_ (Center C) ⟶ z ⊗ w) :
    u.f ≫ loopKink z ▷ w.1 = turnEquiv z.1 w.1 u.f ≫ (w.2.β z.1).hom := by
  let g : 𝟙_ C ⟶ z.1 ⊗ w.1 := u.f
  have hu := whiskerLeft_comp_halfBraiding_inv z w u z.1 g rfl
  change g ≫ loopKink z ▷ w.1 = turnEquiv z.1 w.1 g ≫ (w.2.β z.1).hom
  rw [turnEquiv_apply]
  calc
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ g ≫ pivotalCoevaluation z.1 ▷ (z.1 ⊗ w.1)) ⊗≫
          (z.1ᘁ : C) ◁ (z.2.β z.1).inv ▷ w.1 ⊗≫ ε_ z.1 (z.1ᘁ : C) ▷ (z.1 ⊗ w.1) ⊗≫ 𝟙 _ := by
      dsimp only [loopKink]
      monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation z.1 ⊗≫
          (z.1ᘁ : C) ◁ (z.1 ◁ g ≫ (α_ z.1 z.1 w.1).inv ≫ (z.2.β z.1).inv ▷ w.1 ≫
            (α_ z.1 z.1 w.1).hom) ⊗≫ ε_ z.1 (z.1ᘁ : C) ▷ (z.1 ⊗ w.1) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation z.1 ⊗≫ (z.1ᘁ : C) ◁ g ▷ z.1 ⊗≫
          (((z.1ᘁ : C) ⊗ z.1) ◁ (w.2.β z.1).hom ≫ ε_ z.1 (z.1ᘁ : C) ▷ (z.1 ⊗ w.1)) ⊗≫
          𝟙 _ := by
      rw [hu]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [Pivotal.bendLeft]
      monoidal

end Kink

end ShortProofs.TuraevViroExtended
