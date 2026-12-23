/-
A strand of the Drinfeld centre wound once around the tube between two discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Kink
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.CircleVertex
import Canon.Lemmas.StringNet.LoopResolution
import Canon.Lemmas.StringNet.Project

/-!
# The flip of the edge along a tube

The tube between two discs is one 2-cell with the sides `A`, `K`, `B`, `K`, where `K` is the edge
between the two marked points.  The edge that runs once more around the tube cuts this 2-cell
along a diagonal, and the flip to it adds the diagonal and erases the old edge: a vertex
`g : K ⟶ A ⊗ (K ⊗ B)` becomes the sum over a dual pair `β : K ⊗ B ⟶ L`, `β' : L ⟶ K ⊗ B` of the
composites `β' ≫ g ▷ B ≫ A ◁ (β ▷ B)`.  On the vertices in which a strand coloured by an object
of the Drinfeld centre runs from one disc to the other, summed over `K` with the dimensions, the
flip inverts the twist of this object into the strand.

## Main definitions

* `strand`: the vertex of the tube with such a strand.

## Main results

* `coevaluation_comp_strand`: it is the bent `circleVertex`.
* `sum_scalarDim_smul_strand_comp_dualPair`: the flip of the strand.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet TensorNetwork StateSum
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The vertex of the tube, with the edge coloured `K` bent to its source: the vertex `v` of one
disc, whose leg `y` crosses `K` by the inverse half-braiding to the vertex `R` of the other
disc. -/
def strand (y : Center C) {A B : C} (R : y.1 ⟶ A) (v : 𝟙_ C ⟶ y.1 ⊗ B) (K : C) :
    K ⟶ A ⊗ (K ⊗ B) :=
  (ρ_ K).inv ≫ K ◁ v ≫ (α_ K y.1 B).inv ≫ (y.2.β K).inv ▷ B ≫ (α_ y.1 K B).hom ≫ R ▷ (K ⊗ B)

/-- The vertex of the tube with its edge bent back is the vertex of two glued discs. -/
theorem coevaluation_comp_strand [RightRigidCategory C] (y : Center C) {A B : C} (R : y.1 ⟶ A)
    (v : 𝟙_ C ⟶ y.1 ⊗ B) (K : C) :
    η_ K (Kᘁ : C) ≫ strand y R v K ▷ (Kᘁ : C) ≫ (α_ A (K ⊗ B) (Kᘁ : C)).hom ≫
        A ◁ (α_ K B (Kᘁ : C)).hom = circleVertex y R v K := by
  simp only [circleVertex, crossCup, strand]
  monoidal

/-- The inverse half-braiding is natural. -/
theorem comp_halfBraiding_inv (y : Center C) {K K' : C} (h : K ⟶ K') :
    h ▷ y.1 ≫ (y.2.β K').inv = (y.2.β K).inv ≫ y.1 ◁ h := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, y.2.naturality]

/-- The vertex of the tube is natural in the edge. -/
theorem comp_strand (y : Center C) {A B : C} (R : y.1 ⟶ A) (v : 𝟙_ C ⟶ y.1 ⊗ B) {K K' : C}
    (h : K ⟶ K') : h ≫ strand y R v K' = strand y R v K ≫ A ◁ h ▷ B := by
  calc
    _ = 𝟙 _ ⊗≫ (h ▷ (𝟙_ C) ≫ K' ◁ v) ⊗≫ (y.2.β K').inv ▷ B ⊗≫ R ▷ (K' ⊗ B) ⊗≫ 𝟙 _ := by
      dsimp only [strand]; monoidal
    _ = 𝟙 _ ⊗≫ K ◁ v ⊗≫ (h ▷ y.1 ≫ (y.2.β K').inv) ▷ B ⊗≫ R ▷ (K' ⊗ B) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ K ◁ v ⊗≫ (y.2.β K).inv ▷ B ⊗≫ (y.1 ◁ (h ▷ B) ≫ R ▷ (K' ⊗ B)) ⊗≫ 𝟙 _ := by
      rw [comp_halfBraiding_inv]; monoidal
    _ = _ := by
      rw [whisker_exchange]; dsimp only [strand]; monoidal

section Turn

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The vertex of the tube at `L ⊗ Bᘁ`, with the leg `Bᘁ` closed around the vertex of the disc,
is the vertex at `L` with the leg `B` of the disc turned after the half-braiding. -/
theorem strand_tensor_close (y : Center C) {A B : C} (R : y.1 ⟶ A) (v : 𝟙_ C ⟶ y.1 ⊗ B)
    (L : C) :
    ((ρ_ L).inv ≫ L ◁ pivotalCoevaluation B ≫ (α_ L (Bᘁ : C) B).inv) ≫
        strand y R v (L ⊗ (Bᘁ : C)) ▷ B ≫ (α_ A ((L ⊗ (Bᘁ : C)) ⊗ B) B).hom ≫
        A ◁ (((α_ L (Bᘁ : C) B).hom ≫ L ◁ ε_ B (Bᘁ : C) ≫ (ρ_ L).hom) ▷ B) =
      strand y R (turnEquiv B y.1 (v ≫ (y.2.β B).hom)) L := by
  have hm : (y.2.β (L ⊗ (Bᘁ : C))).inv =
      (α_ L (Bᘁ : C) y.1).hom ≫ L ◁ (y.2.β (Bᘁ : C)).inv ≫ (α_ L y.1 (Bᘁ : C)).inv ≫
        (y.2.β L).inv ▷ (Bᘁ : C) ≫ (α_ y.1 L (Bᘁ : C)).hom := by
    apply Iso.inv_ext
    rw [y.2.monoidal]
    simp
  have hε : (ρ_ (Bᘁ : C)).inv ≫ (Bᘁ : C) ◁ (v ≫ (y.2.β B).hom) ⊗≫ ε_ B (Bᘁ : C) ▷ y.1 ⊗≫
        𝟙 y.1 =
      (ρ_ (Bᘁ : C)).inv ≫ (Bᘁ : C) ◁ v ⊗≫ (y.2.β (Bᘁ : C)).inv ▷ B ⊗≫
        y.1 ◁ ε_ B (Bᘁ : C) ⊗≫ 𝟙 y.1 := by
    have hm' : (y.2.β ((Bᘁ : C) ⊗ B)).inv =
        (α_ (Bᘁ : C) B y.1).hom ≫ (Bᘁ : C) ◁ (y.2.β B).inv ≫ (α_ (Bᘁ : C) y.1 B).inv ≫
          (y.2.β (Bᘁ : C)).inv ▷ B ≫ (α_ y.1 (Bᘁ : C) B).hom := by
      apply Iso.inv_ext
      rw [y.2.monoidal]
      simp
    have h1 : (y.2.β (𝟙_ C)).inv = (λ_ y.1).hom ≫ (ρ_ y.1).inv := by
      apply Iso.inv_ext
      rw [HalfBraiding.β_unit_hom]
      simp
    calc
      _ = (ρ_ (Bᘁ : C)).inv ≫ (Bᘁ : C) ◁ (v ≫ (y.2.β B).hom) ⊗≫
            (ε_ B (Bᘁ : C) ▷ y.1 ≫ (y.2.β (𝟙_ C)).inv) ⊗≫ 𝟙 y.1 := by
        rw [h1]; monoidal
      _ = (ρ_ (Bᘁ : C)).inv ≫ (Bᘁ : C) ◁ v ⊗≫ (Bᘁ : C) ◁ ((y.2.β B).hom ≫ (y.2.β B).inv) ⊗≫
            (y.2.β (Bᘁ : C)).inv ▷ B ⊗≫ y.1 ◁ ε_ B (Bᘁ : C) ⊗≫ 𝟙 y.1 := by
        rw [comp_halfBraiding_inv, hm']; monoidal
      _ = _ := by
        rw [Iso.hom_inv_id]; monoidal
  rw [turnEquiv_apply]
  calc
    _ = 𝟙 _ ⊗≫ L ◁ pivotalCoevaluation B ⊗≫ L ◁ ((Bᘁ : C) ◁ v) ▷ B ⊗≫
          L ◁ (y.2.β (Bᘁ : C)).inv ▷ (B ⊗ B) ⊗≫
          (((y.2.β L).inv ≫ R ▷ L) ▷ ((Bᘁ : C) ⊗ B) ≫ (A ⊗ L) ◁ ε_ B (Bᘁ : C)) ▷ B ⊗≫
          𝟙 _ := by
      dsimp only [strand]
      rw [hm]
      monoidal
    _ = 𝟙 _ ⊗≫ L ◁ (pivotalCoevaluation B ≫
            ((ρ_ (Bᘁ : C)).inv ≫ (Bᘁ : C) ◁ v ⊗≫ (y.2.β (Bᘁ : C)).inv ▷ B ⊗≫
              y.1 ◁ ε_ B (Bᘁ : C) ⊗≫ 𝟙 y.1) ▷ B) ⊗≫
          ((y.2.β L).inv ≫ R ▷ L) ▷ B ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [← hε]
      dsimp only [strand, Pivotal.bendLeft]
      monoidal

end Turn

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C]

/-- The flip of the strand of the tube, summed over the classes of simple objects with the
dimensions, is the strand with the leg of the disc turned around after the half-braiding. -/
theorem sum_scalarDim_smul_strand_comp_dualPair_eq_turn (hC : IsFusion k C)
    [Fintype (SimpleClass C)] (y : Center C) {A B : C} (R : y.1 ⟶ A) (v : 𝟙_ C ⟶ y.1 ⊗ B)
    (L : C) {ι : SimpleClass C → Type*} [∀ κ, Fintype (ι κ)]
    (β : ∀ κ, ι κ → (κ.out ⊗ B ⟶ L)) (β' : ∀ κ, ι κ → (L ⟶ κ.out ⊗ B))
    (h : ∀ κ, IsDualPair (tracePairing (scalarTraceForm k) (κ.out ⊗ B) L) (β κ) (β' κ)) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        β' κ t ≫ strand y R v κ.out ▷ B ≫ (α_ A (κ.out ⊗ B) B).hom ≫ A ◁ (β κ t ▷ B) =
      strand y R (turnEquiv B y.1 (v ≫ (y.2.β B).hom)) L := by
  let out := fun κ (t : ι κ) => capRight B κ.out ≫ β κ t ▷ (Bᘁ : C)
  let inn := fun κ (t : ι κ) => β' κ t ▷ (Bᘁ : C) ≫ cupRight B κ.out
  have hp : ∀ κ : SimpleClass C,
      IsDualPair (tracePairing (scalarTraceForm k) κ.out (L ⊗ (Bᘁ : C))) (out κ) (inn κ) :=
    fun κ => by
      have h1 := isDualPair_capRight_cupRight k hC (Iso.refl (Bᘁ : C)) (h κ)
      simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom_id, Category.comp_id,
        Category.id_comp] at h1
      exact h1
  have hid : ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
      inn κ t ≫ out κ t = 𝟙 (L ⊗ (Bᘁ : C)) :=
    sum_scalarDim_smul_sum_comp k hC _ _ _ hp
  have hout : ∀ κ t, (out κ t ▷ B ≫ (α_ L (Bᘁ : C) B).hom ≫ L ◁ ε_ B (Bᘁ : C) ≫
      (ρ_ L).hom) = β κ t := fun κ t => by
    calc
      _ = 𝟙 _ ⊗≫ κ.out ◁ η_ B (Bᘁ : C) ▷ B ⊗≫
            (β κ t ▷ ((Bᘁ : C) ⊗ B) ≫ L ◁ ε_ B (Bᘁ : C)) ⊗≫ 𝟙 _ := by
        dsimp only [out, capRight]; monoidal
      _ = 𝟙 _ ⊗≫ κ.out ◁ (η_ B (Bᘁ : C) ▷ B ⊗≫ B ◁ ε_ B (Bᘁ : C)) ⊗≫ β κ t ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hinn : ∀ κ t, ((ρ_ L).inv ≫ L ◁ pivotalCoevaluation B ≫ (α_ L (Bᘁ : C) B).inv) ≫
      inn κ t ▷ B = β' κ t := fun κ t => by
    have hb : B ◁ pivotalCoevaluation B ⊗≫ pivotalEvaluation B ▷ B = ⊗𝟙.hom :=
      let _ := PivotalCategoryB.leftDualPairing B
      ExactPairing.coevaluation_evaluation'' (Bᘁ : C) B
    calc
      _ = 𝟙 _ ⊗≫ (L ◁ pivotalCoevaluation B ≫ β' κ t ▷ ((Bᘁ : C) ⊗ B)) ⊗≫
            κ.out ◁ pivotalEvaluation B ▷ B ⊗≫ 𝟙 _ := by
        dsimp only [inn, cupRight]; monoidal
      _ = 𝟙 _ ⊗≫ β' κ t ⊗≫ κ.out ◁ (B ◁ pivotalCoevaluation B ⊗≫ pivotalEvaluation B ▷ B) ⊗≫
            𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by
        rw [hb]; monoidal
  have key : ∀ κ t, β' κ t ≫ strand y R v κ.out ▷ B ≫ (α_ A (κ.out ⊗ B) B).hom ≫
        A ◁ (β κ t ▷ B) =
      ((ρ_ L).inv ≫ L ◁ pivotalCoevaluation B ≫ (α_ L (Bᘁ : C) B).inv) ≫
        strand y R v (L ⊗ (Bᘁ : C)) ▷ B ≫ (α_ A ((L ⊗ (Bᘁ : C)) ⊗ B) B).hom ≫
        A ◁ ((inn κ t ≫ out κ t) ▷ B ▷ B) ≫
        A ◁ (((α_ L (Bᘁ : C) B).hom ≫ L ◁ ε_ B (Bᘁ : C) ≫ (ρ_ L).hom) ▷ B) := fun κ t => by
    conv_lhs => rw [← hinn κ t, ← hout κ t]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, comp_strand]
    monoidal
  rw [← strand_tensor_close y R v L]
  conv_rhs =>
    rw [← Category.id_comp (A ◁ (((α_ L (Bᘁ : C) B).hom ≫ L ◁ ε_ B (Bᘁ : C) ≫ (ρ_ L).hom) ▷ B)),
      ← MonoidalCategory.whiskerLeft_id, ← id_whiskerRight, ← id_whiskerRight, ← hid]
  simp only [key, sum_whiskerRight, MonoidalLinear.smul_whiskerRight, whiskerLeft_sum,
    MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul]

/-- **The flip of the strand of the tube**: summed over the classes of simple objects with the
dimensions, it is the strand with the inverse twist. -/
theorem sum_scalarDim_smul_strand_comp_dualPair (hC : IsFusion k C) [Fintype (SimpleClass C)]
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (y : DrinfeldCenter C) {A B : C} (R : (y : Center C).1 ⟶ A)
    (v : 𝟙_ C ⟶ (y : Center C).1 ⊗ B) (L : C) {ι : SimpleClass C → Type*}
    [∀ κ, Fintype (ι κ)] (β : ∀ κ, ι κ → (κ.out ⊗ B ⟶ L)) (β' : ∀ κ, ι κ → (L ⟶ κ.out ⊗ B))
    (h : ∀ κ, IsDualPair (tracePairing (scalarTraceForm k) (κ.out ⊗ B) L) (β κ) (β' κ)) :
    ∑ κ : SimpleClass C, PivotalCategoryB.scalarDim k κ.out • ∑ t,
        β' κ t ≫ strand (y : Center C) R v κ.out ▷ B ≫ (α_ A (κ.out ⊗ B) B).hom ≫
          A ◁ (β κ t ▷ B) =
      strand (y : Center C) R (v ≫ (DrinfeldCenter.forget C).map
        ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app y) ▷ B) L := by
  rw [sum_scalarDim_smul_strand_comp_dualPair_eq_turn k hC (y : Center C) R v L β β' h]
  refine congrArg (fun u => strand (y : Center C) R u L) ?_
  let f := (DrinfeldCenter.forget C).map
    ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app y)
  let f' := (DrinfeldCenter.forget C).map
    ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app y)
  have hf : f' ≫ f = 𝟙 _ := by
    dsimp only [f, f']
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  refine Eq.trans (congrArg (turnEquiv B _) ?_)
    (turnEquiv_turnEquiv ((DrinfeldCenter.forget C).obj y) B (v ≫ f' ▷ B))
  refine ((turnEquiv_eq_twist_comp_halfBraiding hθ y B (v ≫ f' ▷ B)).trans ?_).symm
  refine (Category.assoc _ _ _).trans (congrArg (v ≫ ·) ?_)
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (DrinfeldCenter.halfBraiding y B).hom) (comp_whiskerRight f' f B).symm)).trans ?_
  rw [hf]
  refine (congrArg (· ≫ (DrinfeldCenter.halfBraiding y B).hom) (id_whiskerRight _ _)).trans ?_
  exact Category.id_comp _

end Fusion

end ShortProofs.TuraevViroExtended
