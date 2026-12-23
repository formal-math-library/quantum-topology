import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.GraphTranslation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairSquares

/-!
# The map to pairs commutes with translation by a family

A family of invertible matrices over an algebra translates graphs on the left and lattices of the
target window. The pair of the lattice and of the action of a graph commutes with this, and the
squares over the diagonal action of the family and over the projection are cartesian.

## Main definitions

* `LanglandsSatake.graphPairTranslation`: `((Γ, V), t) ↦ (C(t) ∘ Γ, V)`.
* `LanglandsSatake.pairTranslation`: `((V, W), t) ↦ (C(t) V, C(t) W)`.

## Main results

* `LanglandsSatake.graphPairTranslation_graphPair`
* `LanglandsSatake.exists_isPullback_graphPair_action`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Category

variable {C : Type*} [Category C]

/-- Cartesian squares over translations. If the translations of the source and of the target have
inverses and the map commutes with them, it is cartesian with them. -/
theorem isPullback_of_translate [HasFiniteProducts C] {A B B' T : C} {f : A ⟶ B} {L L' : A ⨯ T ⟶ A}
    {M M' : B ⨯ T ⟶ B} (hL : prod.lift L prod.snd ≫ L' = prod.fst)
    (hL' : prod.lift L' prod.snd ≫ L = prod.fst) (hM : prod.lift M prod.snd ≫ M' = prod.fst)
    (hM' : prod.lift M' prod.snd ≫ M = prod.fst) (hf : L ≫ f = prod.map f (𝟙 T) ≫ M)
    (e : B ⨯ T ≅ B') {α : B' ⟶ B} (hα : e.hom ≫ α = M) :
    IsPullback L (prod.map f (𝟙 T) ≫ e.hom) f α := by
  have h : ∀ {V : C} (N N' : V ⨯ T ⟶ V), prod.lift N prod.snd ≫ N' = prod.fst →
      prod.lift N prod.snd ≫ prod.lift N' prod.snd = 𝟙 _ := fun N N' hN => by
    rw [prod.comp_lift, hN, prod.lift_snd, prod.lift_fst_snd]
  have : IsIso (prod.lift L prod.snd) := ⟨_, h L L' hL, h L' L hL'⟩
  have : IsIso (prod.lift M prod.snd) := ⟨_, h M M' hM, h M' M hM'⟩
  have sq : IsPullback (prod.lift L prod.snd) (prod.map f (𝟙 T)) (prod.map f (𝟙 T))
      (prod.lift M prod.snd) := IsPullback.of_horiz_isIso ⟨by
    apply Limits.prod.hom_ext <;> simp [hf]⟩
  have sq' := sq.paste_horiz (isPullback_prod_map_left f T)
  rw [prod.lift_fst, prod.lift_fst] at sq'
  exact IsPullback.of_iso sq' (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp)
    (by simp) (by simp [hα])

end Category

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (a b : ℕ) {K : Type u} [CommRing K] [Algebra k K]
  (C : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K) (hC : ∀ j, ∃ D, C j * D = 1)

/-- The translation of the graph, with the lattice kept. -/
abbrev graphPairTranslation :
    (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k) ⨯ baseOver k K ⟶
      graphAmbient ρ a b ⨯ ρ.latticeAmbient a k :=
  prod.lift (prod.lift (prod.snd ≫ translationGraph ρ C hC) (prod.fst ≫ prod.fst) ≫
    graphComp ρ a b b) (prod.fst ≫ prod.snd)

/-- The translation of both lattices of a pair. -/
abbrev pairTranslation :
    (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k) ⨯ baseOver k K ⟶
      ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k :=
  prod.lift
    (prod.lift (prod.snd ≫ translationGraph ρ C hC) (prod.fst ≫ prod.fst) ≫ graphAct ρ b b)
    (prod.lift (prod.snd ≫ translationGraph ρ C hC) (prod.fst ≫ prod.snd) ≫ graphAct ρ b b)

/-- The graphs act on the ambient over the algebra as the family. -/
theorem inv_familySource_lift_familyAction [IsIso (prod.lift (ρ.ambientProjection b K)
      (familyParameter ρ K b))] :
    inv (prod.lift (ρ.ambientProjection b K) (familyParameter ρ K b)) ≫ ρ.familyAction b C hC =
      prod.lift (prod.snd ≫ translationGraph ρ C hC) prod.fst ≫ graphAct ρ b b := by
  rw [IsIso.inv_comp_eq, ← lift_translationGraph_act ρ C hC, prod.comp_lift_assoc,
    prod.lift_snd_assoc, prod.lift_fst]

variable {C}

variable {C' : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K} (hC' : ∀ j, ∃ D, C' j * D = 1)
  (h : ∀ j, C j * C' j = 1) {Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ baseOver k K)

include h in
/-- The graphs of inverse families cancel in composites. -/
theorem lift_graphComp_cancel (g : Z ⟶ graphAmbient ρ a b) :
    prod.lift (p ≫ translationGraph ρ C' hC')
      (prod.lift (p ≫ translationGraph ρ C hC) g ≫ graphComp ρ a b b) ≫
        graphComp ρ a b b = g := by
  have hone : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j b) K, 1 * D = 1 :=
    fun _ => ⟨1, one_mul 1⟩
  have e := congrArg (prod.lift (prod.lift (p ≫ translationGraph ρ C' hC')
    (p ≫ translationGraph ρ C hC)) g ≫ ·) (graphComp_assoc ρ a b b b)
  simp only [prod.lift_map_assoc, Category.comp_id] at e
  rw [← Category.assoc _ (Limits.prod.associator _ _ _).hom, lift_associator_hom,
    prod.lift_map_assoc, Category.comp_id] at e
  rw [← e, ← prod.comp_lift, Category.assoc, lift_translationGraph_comp ρ hC hC'
    fun j => ⟨1, by rw [h j, one_mul]⟩]
  simp only [h]
  exact lift_translationGraph_one ρ hone p g

include h in
/-- The graphs of inverse families cancel in their actions. -/
theorem lift_graphAct_cancel (v : Z ⟶ ρ.latticeAmbient b k) :
    prod.lift (p ≫ translationGraph ρ C' hC')
      (prod.lift (p ≫ translationGraph ρ C hC) v ≫ graphAct ρ b b) ≫
        graphAct ρ b b = v := by
  have hone : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j b) K, 1 * D = 1 :=
    fun _ => ⟨1, one_mul 1⟩
  have e := congrArg (prod.lift (prod.lift (p ≫ translationGraph ρ C' hC')
    (p ≫ translationGraph ρ C hC)) v ≫ ·) (graphComp_act ρ b b b)
  simp only [prod.lift_map_assoc, Category.comp_id] at e
  rw [← Category.assoc _ (Limits.prod.associator _ _ _).hom, lift_associator_hom,
    prod.lift_map_assoc, Category.comp_id] at e
  rw [← e, ← prod.comp_lift, Category.assoc, lift_translationGraph_comp ρ hC hC'
    fun j => ⟨1, by rw [h j, one_mul]⟩]
  simp only [h]
  have := isIso_familySource_lift ρ K b
  let Φ := prod.lift (ρ.ambientProjection b K) (familyParameter ρ K b)
  have e₁ : ρ.familyAction b (fun _ => 1) hone = ρ.ambientProjection b K := rfl
  calc prod.lift (p ≫ translationGraph ρ (fun _ => 1) hone) v ≫ graphAct ρ b b
      = prod.lift v p ≫
          prod.lift (prod.snd ≫ translationGraph ρ (fun _ => 1) hone) prod.fst ≫
            graphAct ρ b b := by
        rw [prod.comp_lift_assoc, prod.lift_snd_assoc, prod.lift_fst]
    _ = prod.lift v p ≫ inv Φ ≫ ρ.ambientProjection b K := by
        rw [← e₁, inv_familySource_lift_familyAction]
    _ = v := by
        rw [show inv Φ ≫ ρ.ambientProjection b K = prod.fst from
          (IsIso.inv_comp_eq Φ).2 (prod.lift_fst _ _).symm, prod.lift_fst]

include h in
/-- The translations of graphs by inverse families cancel. -/
theorem translate_graph_cancel :
    prod.lift (graphPairTranslation ρ a b C hC) prod.snd ≫ graphPairTranslation ρ a b C' hC' =
      prod.fst := by
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, prod.comp_lift_assoc, prod.lift_snd_assoc,
      prod.lift_fst_assoc]
    exact lift_graphComp_cancel ρ a b hC hC' h prod.snd _
  · simp only [Category.assoc, prod.lift_snd, prod.lift_fst_assoc]

include h in
/-- The translations of pairs by inverse families cancel. -/
theorem translate_pair_cancel :
    prod.lift (pairTranslation ρ b C hC) prod.snd ≫ pairTranslation ρ b C' hC' = prod.fst := by
  apply Limits.prod.hom_ext <;>
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd, prod.comp_lift_assoc,
      prod.lift_snd_assoc, prod.lift_fst_assoc] <;>
    exact lift_graphAct_cancel ρ b hC hC' h prod.snd _

/-- The pair of a translated graph is the translated pair. -/
theorem graphPairTranslation_graphPair :
    graphPairTranslation ρ a b C hC ≫ graphPair ρ a b =
      prod.map (graphPair ρ a b) (𝟙 _) ≫ pairTranslation ρ b C hC := by
  apply Limits.prod.hom_ext
  · simp only [graphPair, Category.assoc, prod.lift_fst, prod.lift_fst_assoc,
      prod.comp_lift_assoc, prod.map_snd_assoc, prod.map_fst_assoc, Category.id_comp,
      graphComp_lattice, prod.lift_map_assoc, Category.comp_id]
  · simp only [graphPair, Category.assoc, prod.lift_snd,
      prod.comp_lift_assoc, prod.map_snd_assoc, prod.map_fst_assoc, Category.id_comp]
    have e := congrArg (prod.lift (prod.lift (prod.snd ≫ translationGraph ρ C hC)
      (prod.fst ≫ prod.fst)) ((prod.fst : (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k) ⨯
        baseOver k K ⟶ _) ≫ prod.snd) ≫ ·) (graphComp_act ρ a b b)
    simp only [prod.lift_map_assoc, Category.comp_id] at e
    rw [e, ← Category.assoc _ (Limits.prod.associator _ _ _).hom, lift_associator_hom,
      prod.lift_map_assoc, Category.comp_id, ← prod.comp_lift, prod.lift_fst_snd,
      Category.comp_id]

/-- **The map to pairs commutes with the translations.** Over the diagonal action of a family and
over the projection, the map to pairs is cartesian with the translation of graphs and the
projection. -/
theorem exists_isPullback_graphPair_action
    (α : ρ.latticeAmbient b k ⨯ familySource ρ K b ⟶
      ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k)
    (hα₁ : α ≫ prod.fst = prod.lift prod.fst (prod.snd ≫ familyParameter ρ K b) ≫
      @inv _ _ _ _ (prod.lift (ρ.ambientProjection b K) (familyParameter ρ K b))
        (isIso_familySource_lift ρ K b) ≫ ρ.familyAction b C hC)
    (hα₂ : α ≫ prod.snd = prod.snd ≫ ρ.familyAction b C hC) :
    ∃ f : (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k) ⨯ baseOver k K ⟶
        ρ.latticeAmbient b k ⨯ familySource ρ K b,
      IsPullback (graphPairTranslation ρ a b C hC) f (graphPair ρ a b) α ∧
        IsPullback prod.fst f (graphPair ρ a b)
          (prod.map (𝟙 _) (ρ.ambientProjection b K)) := zeta% clean% by
  have := isIso_familySource_lift ρ K b
  choose D hD using id hC
  have hD' : ∀ j, D j * C j = 1 := fun j => mul_eq_one_comm.1 (hD j)
  have hDi : ∀ j, ∃ E, D j * E = 1 := fun j => ⟨C j, hD' j⟩
  let A := ρ.latticeAmbient b k
  let T := baseOver k K
  let Φ := prod.lift (ρ.ambientProjection b K) (familyParameter ρ K b)
  let e : (A ⨯ A) ⨯ T ≅ A ⨯ familySource ρ K b :=
    Limits.prod.associator A A T ≪≫ prod.mapIso (Iso.refl A) (asIso Φ).symm
  have he₁ : e.hom ≫ prod.fst = prod.fst ≫ prod.fst := by
    simp [e, Limits.prod.associator_hom, prod.lift_fst]
  have he₂ : e.hom ≫ prod.snd = prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ inv Φ := by
    simp [e, Limits.prod.associator_hom, prod.lift_snd_assoc]
    rfl
  have hfst : inv Φ ≫ ρ.ambientProjection b K = prod.fst :=
    (IsIso.inv_comp_eq Φ).2 (prod.lift_fst _ _).symm
  have hsnd : inv Φ ≫ familyParameter ρ K b = prod.snd :=
    (IsIso.inv_comp_eq Φ).2 (prod.lift_snd _ _).symm
  have hβ : ∀ v : (A ⨯ A) ⨯ T ⟶ A,
      prod.lift v prod.snd ≫ inv Φ ≫ ρ.familyAction b C hC =
      prod.lift (prod.snd ≫ translationGraph ρ C hC) v ≫ graphAct ρ b b := fun v => by
    rw [inv_familySource_lift_familyAction, prod.comp_lift_assoc, prod.lift_snd_assoc,
      prod.lift_fst]
  have hparam : e.hom ≫ prod.snd ≫ familyParameter ρ K b = prod.snd := by
    rw [reassoc_of% he₂, hsnd, prod.lift_snd]
  refine ⟨prod.map (graphPair ρ a b) (𝟙 T) ≫ e.hom, ?_, ?_⟩
  · refine isPullback_of_translate (L' := graphPairTranslation ρ a b D hDi)
      (M' := pairTranslation ρ b D hDi)
      ?_ ?_ ?_ ?_ (graphPairTranslation_graphPair ρ a b hC) e ?_
    · exact translate_graph_cancel ρ a b hC hDi hD
    · exact translate_graph_cancel ρ a b hDi hC hD'
    · exact translate_pair_cancel ρ b hC hDi hD
    · exact translate_pair_cancel ρ b hDi hC hD'
    · apply Limits.prod.hom_ext
      · rw [prod.lift_fst, Category.assoc, hα₁, prod.comp_lift_assoc, he₁, hparam, hβ]
      · rw [prod.lift_snd, Category.assoc, hα₂, reassoc_of% he₂, hβ]
  · refine IsPullback.of_iso (isPullback_prod_map_left (graphPair ρ a b) T) (Iso.refl _)
      (Iso.refl _) e (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm) (by simp)
      (by simp) ?_
    rw [Iso.refl_hom, Category.comp_id]
    apply Limits.prod.hom_ext
    · rw [Category.assoc, prod.map_fst, Category.comp_id, he₁]
    · rw [Category.assoc, prod.map_snd, reassoc_of% he₂, hfst, prod.lift_fst]

end SatakePackage.LanglandsSatake

end
