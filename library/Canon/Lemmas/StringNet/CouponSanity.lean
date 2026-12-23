/-
Values of the partial trace of an endomorphism that joins a loop to a strand.
-/
import Canon.Lemmas.StringNet.CouponAt
import Canon.Lemmas.StringNet.CouponTrace
import Canon.Lemmas.StringNet.EdgeContract
import Canon.Lemmas.StringNet.LoopStrandSlide
import Canon.Lemmas.StringNet.NegBlock

/-!
# Values of the partial trace that closes a loop joined to a strand

The partial trace `StringNet.traceLeft` closes the strand of a loop around a vertex that is
joined to a strand of a graph. This file computes it in the two cases that give the relations
of the string-net space of a closed surface their meaning:

* `StringNet.traceLeft_id`, `StringNet.traceLeft_id_eq_smul`: a loop that is not joined to the
  strand is removed for its dimension;
* `StringNet.traceLeft_cupCap`: for a strand `A ⊗ Z`, a loop coloured `A` that is joined to the
  strand by the cap and the cup of `A` is the strand `A` running around the vertex, and closing
  it gives the strand `A ⊗ Z` back.

It also shows that the partial trace is dinatural in the colour of the loop
(`StringNet.traceLeft_dinatural`), so invariant under isomorphisms of the colour
(`StringNet.traceLeft_conj`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The partial trace of the identity: the closed loop next to the strand. -/
theorem traceLeft_id (A Z : C) :
    traceLeft A Z (𝟙 _) =
      (λ_ Z).inv ≫ (η_ A (Aᘁ : C) ≫ pivotalEvaluation A) ▷ Z ≫ (λ_ Z).hom := by
  dsimp only [traceLeft]
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, comp_whiskerRight,
    Category.assoc]

/-- **The partial trace is dinatural in the colour of the loop**: the dual of a morphism
between two colours may be moved from one side of the endomorphism to the other. -/
theorem traceLeft_dinatural {T T' Z : C} (g : T ⟶ T') (θ : (Tᘁ : C) ⊗ Z ⟶ (T'ᘁ : C) ⊗ Z) :
    traceLeft T' Z (gᘁ ▷ Z ≫ θ) = traceLeft T Z (θ ≫ gᘁ ▷ Z) := by
  have h1 : η_ T' (T'ᘁ : C) ▷ Z ≫ (α_ T' (T'ᘁ : C) Z).hom ≫ T' ◁ gᘁ ▷ Z =
      η_ T (Tᘁ : C) ▷ Z ≫ (α_ T (Tᘁ : C) Z).hom ≫ g ▷ ((Tᘁ : C) ⊗ Z) := by
    calc
      _ = (η_ T' (T'ᘁ : C) ≫ T' ◁ gᘁ) ▷ Z ≫ (α_ T' (Tᘁ : C) Z).hom := by monoidal
      _ = (η_ T (Tᘁ : C) ≫ g ▷ (Tᘁ : C)) ▷ Z ≫ (α_ T' (Tᘁ : C) Z).hom := by
        rw [coevaluation_comp_rightAdjointMate]
      _ = _ := by monoidal
  have h2 : g ▷ ((T'ᘁ : C) ⊗ Z) ≫ (α_ T' (T'ᘁ : C) Z).inv ≫ pivotalEvaluation T' ▷ Z =
      T ◁ gᘁ ▷ Z ≫ (α_ T (Tᘁ : C) Z).inv ≫ pivotalEvaluation T ▷ Z := by
    calc
      _ = (α_ T (T'ᘁ : C) Z).inv ≫ (g ▷ (T'ᘁ : C) ≫ pivotalEvaluation T') ▷ Z := by monoidal
      _ = (α_ T (T'ᘁ : C) Z).inv ≫ (T ◁ gᘁ ≫ pivotalEvaluation T) ▷ Z := by
        rw [pivotalEvaluation_dinatural]
      _ = _ := by monoidal
  dsimp only [traceLeft]
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, reassoc_of% h1, ← whisker_exchange_assoc, reassoc_of% h2]

/-- The partial trace does not change when the colour of the loop is replaced by an isomorphic
one. -/
theorem traceLeft_conj {T T' Z : C} (c : T' ≅ T) (θ : (Tᘁ : C) ⊗ Z ⟶ (Tᘁ : C) ⊗ Z) :
    traceLeft T' Z (c.invᘁ ▷ Z ≫ θ ≫ c.homᘁ ▷ Z) = traceLeft T Z θ := by
  rw [traceLeft_dinatural, Category.assoc, ← comp_whiskerRight, ← comp_rightAdjointMate,
    Iso.inv_hom_id, rightAdjointMate_id, id_whiskerRight, Category.comp_id]

/-- **The partial trace is natural in the strand**: morphisms of the strand alone, before and
after the endomorphism, pass through the partial trace. -/
theorem traceLeft_whiskerLeft_comp {T Z Z' : C} (u : Z' ⟶ Z) (v : Z ⟶ Z')
    (φ : (Tᘁ : C) ⊗ Z ⟶ (Tᘁ : C) ⊗ Z) :
    traceLeft T Z' ((Tᘁ : C) ◁ u ≫ φ ≫ (Tᘁ : C) ◁ v) = u ≫ traceLeft T Z φ ≫ v := by
  have h1 : (λ_ Z').inv ≫ η_ T (Tᘁ : C) ▷ Z' ≫ (α_ T (Tᘁ : C) Z').hom ≫ T ◁ (Tᘁ : C) ◁ u =
      u ≫ (λ_ Z).inv ≫ η_ T (Tᘁ : C) ▷ Z ≫ (α_ T (Tᘁ : C) Z).hom := by
    calc
      _ = (λ_ Z').inv ≫ (η_ T (Tᘁ : C) ▷ Z' ≫ (T ⊗ (Tᘁ : C)) ◁ u) ≫ (α_ T (Tᘁ : C) Z).hom := by
        monoidal
      _ = (λ_ Z').inv ≫ ((𝟙_ C) ◁ u ≫ η_ T (Tᘁ : C) ▷ Z) ≫ (α_ T (Tᘁ : C) Z).hom := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  have h2 : T ◁ (Tᘁ : C) ◁ v ≫ (α_ T (Tᘁ : C) Z').inv ≫ pivotalEvaluation T ▷ Z' ≫ (λ_ Z').hom =
      (α_ T (Tᘁ : C) Z).inv ≫ pivotalEvaluation T ▷ Z ≫ (λ_ Z).hom ≫ v := by
    calc
      _ = (α_ T (Tᘁ : C) Z).inv ≫ ((T ⊗ (Tᘁ : C)) ◁ v ≫ pivotalEvaluation T ▷ Z') ≫
          (λ_ Z').hom := by
        monoidal
      _ = (α_ T (Tᘁ : C) Z).inv ≫ (pivotalEvaluation T ▷ Z ≫ (𝟙_ C) ◁ v) ≫ (λ_ Z').hom := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  dsimp only [traceLeft]
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, reassoc_of% h1, h2]
  simp only [Category.assoc]

/-- The endomorphism of `Aᘁ ⊗ (A ⊗ Z)` that joins a loop coloured `A` to a strand coloured
`A ⊗ Z` by the cap and the cup of `A`: the evaluation `Aᘁ ⊗ A ⟶ 𝟙` followed by the
coevaluation `𝟙 ⟶ Aᘁ ⊗ A` of the pivotal structure, next to `Z`. -/
def cupCap (A Z : C) : (Aᘁ : C) ⊗ (A ⊗ Z) ⟶ (Aᘁ : C) ⊗ (A ⊗ Z) :=
  (α_ (Aᘁ : C) A Z).inv ≫ (ε_ A (Aᘁ : C) ≫ pivotalCoevaluation A) ▷ Z ≫ (α_ (Aᘁ : C) A Z).hom

/-- **The strand that runs around the vertex, closed, is the strand itself**: the partial trace
of the cap and the cup of `A` on `Aᘁ ⊗ (A ⊗ Z)` is the identity of `A ⊗ Z`. -/
theorem traceLeft_cupCap (A Z : C) : traceLeft A (A ⊗ Z) (cupCap A Z) = 𝟙 (A ⊗ Z) := by
  have h2 : (ρ_ A).inv ≫ A ◁ pivotalCoevaluation A ≫ (α_ A (Aᘁ : C) A).inv ≫
      pivotalEvaluation A ▷ A ≫ (λ_ A).hom = 𝟙 A :=
    contractLeg_pivotalEvaluation_pivotalCoevaluation A
  calc
    _ = 𝟙 _ ⊗≫ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ▷ Z ⊗≫
        (A ◁ pivotalCoevaluation A ≫ (α_ A (Aᘁ : C) A).inv ≫ pivotalEvaluation A ▷ A) ▷ Z ⊗≫
        𝟙 _ := by
      dsimp only [traceLeft, cupCap]
      monoidal
    _ = ((ρ_ A).inv ≫ A ◁ pivotalCoevaluation A ≫ (α_ A (Aᘁ : C) A).inv ≫
        pivotalEvaluation A ▷ A ≫ (λ_ A).hom) ▷ Z := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal
    _ = _ := by rw [h2, id_whiskerRight]

/-- For a strand `L` identified with a bundle `A ⊗ Z`, the partial trace of the cap and the
cup of `A` is the identity of `L`. -/
theorem traceLeft_cupCap_conj {A Z L : C} (e : L ≅ A ⊗ Z) :
    traceLeft A L ((Aᘁ : C) ◁ e.hom ≫ cupCap A Z ≫ (Aᘁ : C) ◁ e.inv) = 𝟙 L := by
  rw [traceLeft_whiskerLeft_comp, traceLeft_cupCap, Category.id_comp, Iso.hom_inv_id]

end Pivotal

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- In a spherical category whose unit object has only scalar endomorphisms, the partial trace
of the identity is the dimension of the colour of the loop. -/
theorem traceLeft_id_eq_smul [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (A Z : C) :
    traceLeft A Z (𝟙 _) = PivotalCategoryB.scalarDim k A • 𝟙 Z := by
  rw [traceLeft_id, coevaluation_comp_pivotalEvaluation_eq_smul k hunit,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]

end Linear

section Loops

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- The family of endomorphisms of the legs with the identity as its one entry is the family of
identities. -/
theorem legAt_id (X : E → C) (d₀ : D) :
    legAt o X d₀ (𝟙 (leg M o X d₀)) = fun d => 𝟙 (leg M o X d) := by
  classical exact Function.update_eq_self d₀ _

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- The family of endomorphisms of the legs with the loops next to them, with the identity as
its one entry, is the family of identities. -/
theorem couponAt_id (a : V → C) (X : E → C) (d₀ : D) :
    couponAt o a X d₀ (𝟙 _) = fun d =>
      𝟙 (((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))) := by
  funext d
  by_cases hd : d = d₀
  · subst hd
    rw [couponAt_self, id_whiskerRight]
  · rw [couponAt_of_ne o a X hd]

/-- The class of a coloured graph is homogeneous in an endomorphism of one of its strands. -/
theorem mk_comp_listMap_legAt_smul (hbase : ∀ f, M.face (base f) = f)
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (d₀ : D) (c : k)
    (χ : leg M o X d₀ ⟶ leg M o X d₀) :
    mk k M o base X (fun f => ψ f ≫ listMap (legAt o X d₀ (c • χ)) (walk M (base f))) =
      c • mk k M o base X (fun f => ψ f ≫ listMap (legAt o X d₀ χ) (walk M (base f))) := by
  classical
  refine mk_smul (M.face d₀) c (fun f' hf' => ?_) ?_
  · have hnot : d₀ ∉ walk M (base f') := fun hmem =>
      hf' ((mem_walk_base_iff M hbase f' d₀).1 hmem).symm
    dsimp only [legAt]
    rw [listMap_update_of_notMem _ _ hnot, listMap_update_of_notMem _ _ hnot]
  · dsimp only [legAt]
    rw [listMap_update_smul _ _ _ _ (nodup_walk M _) ((mem_walk_base_iff M hbase _ _).2 rfl),
      Linear.comp_smul]

/-- Loops that are joined to a strand by the identity are not joined to it: the class of the
graph is the value of the operator that adds the loops. -/
theorem couponMk_couponAt_id (a : V → C) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (d₀ : D) :
    couponMk k o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X ψ
        (couponAt o a X d₀ (𝟙 _)) = loops k M o base a (mk k M o base X ψ) := by
  rw [couponAt_id, couponMk_id]
  rfl

end Loops

end StringNet
