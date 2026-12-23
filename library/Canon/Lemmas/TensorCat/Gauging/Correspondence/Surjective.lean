/-
The equivariantization reaches every braided fusion category containing the representations.
-/
import Canon.TensorCat.Gauging.Correspondence
import Canon.Lemmas.TensorCat.Gauging.Correspondence.EquivalenceContainingRep
import Canon.Lemmas.TensorCat.Gauging.Correspondence.Equivariantization
import Canon.Lemmas.TensorCat.Gauging.FreeEquivariantBraiding
import Canon.Lemmas.TensorCat.Gauging.FreeEquivariantRep
import Canon.Lemmas.TensorCat.Gauging.DeEquivBridge
import Canon.Lemmas.TensorCat.Gauging.DeEquivFusion

/-!
# Essential surjectivity of the equivariantization

For a braided fusion category `Y` containing `Rep(G)` the de-equivariantization `Y_G` is braided
`G`-crossed fusion, and the free modules give a braided tensor equivalence of `Y` with the
equivariantization of `Y_G` that carries the embedded representations to the multiples of the
unit.  So `Y` is equivalent to the equivariantization of its de-equivariantization.

## Main results

* `TensorCat.Gauging.exists_isEquivalence_freeEquivariant`: the braided tensor equivalence.
* `TensorCat.Gauging.exists_isDeEquivariantizationOf_equivalent`: the essential surjectivity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory MonObj

universe w v u

namespace TensorCat.Gauging

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

/-- The free modules over the algebra of a braided full tensor functor from the representations
are a braided tensor equivalence with the equivariant modules, carrying the representations to
the multiples of the unit. -/
theorem exists_isEquivalence_freeEquivariant {k : Type w} [Field k] [CharZero k] {G : Type w}
    [Group G] [Finite G] {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    [IsIdempotentComplete D] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
    [MonoidalLinear k D] (ι : Rep.FinDim k G ⥤ D) [ι.Braided] (hι : IsTensorFunctor k ι)
    {act : GroupAction G (Mod D (centralFunctorOfBraided ι).regularAlgebra.X)}
    [∀ g, (act.F g).Additive] [∀ g, (act.F g).Linear k]
    (hact : act = (centralFunctorOfBraided ι).deEquivAction)
    (b : BraidedCategory (Equivariant act))
    (P : G → Mod D (centralFunctorOfBraided ι).regularAlgebra.X → Prop)
    (hdec : ∀ M, ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → Mod D _) (j : ∀ i, W i ⟶ M)
      (p : ∀ i, M ⟶ W i), (∀ i, P (g i) (W i)) ∧ ∑ i, p i ≫ j i = 𝟙 M)
    (hrule : ∀ (X Y : Equivariant act) (g : G) (W : Mod D _), P g W →
      ∀ j : W ⟶ X.obj, ∃ c : W ⊗ Y.obj ⟶ (act.F g).obj Y.obj ⊗ W,
        proj (centralFunctorOfBraided ι) W Y.obj ≫
            (c ≫ eqToHom (congrArg (fun a => (a.F g).obj Y.obj) hact) ▷ W).hom =
          (β_ W.X Y.obj.X).hom ≫ tproj (centralFunctorOfBraided ι) g Y.obj W ∧
        j ▷ Y.obj ≫ (b.braiding X Y).hom.1 = c ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j) :
    letI := b
    ∃ (F : D ⥤ Equivariant act) (_ : F.Braided),
      F.IsEquivalence ∧ IsTensorFunctor k F ∧ Equivariant.IsRepEmbedding (ι ⋙ F) := by
  subst hact
  classical
  let := Fintype.ofFinite G
  let _ := b
  have := hι.additive
  have := hι.linear
  let T := centralFunctorOfBraided ι
  have : (T.toFunctor ⋙ Center.forget D).Additive := ⟨fun {_ _ _ _} => ι.map_add⟩
  have : (T.toFunctor ⋙ Center.forget D).Linear k := ⟨fun f r => ι.map_smul r f⟩
  have := isCommMonObj_ofBraided ι
  have hr : ∀ (X Y : Equivariant T.deEquivAction) (g : G) (W : Mod D T.regularAlgebra.X),
      P g W → ∀ j : W ⟶ X.obj, ∃ c : W ⊗ Y.obj ⟶ (T.translationFunctor g).obj Y.obj ⊗ W,
        proj T W Y.obj ≫ c.hom = (β_ W.X Y.obj.X).hom ≫ tproj T g Y.obj W ∧
          j ▷ Y.obj ≫ (b.braiding X Y).hom.1 = c ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j := by
    intro X Y g W hW j
    obtain ⟨c, h1, h2⟩ := hrule X Y g W hW j
    rw [eqToHom_refl, id_whiskerRight, Category.comp_id] at h1
    exact ⟨c, h1, h2⟩
  have hβ := centralFunctorOfBraided_regularBraiding ι
  have hG : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let _ : (freeEquivariant T).Braided := freeEquivariantBraided b P hdec hr hβ
  have hE : (freeEquivariant T).IsEquivalence :=
    isEquivalence_freeEquivariant (imageSplitting T (centralFunctorOfBraided_braided ι))
      (one_imageAverage T hG) (sum_translationEnd T hG) hG
  exact ⟨freeEquivariant T, inferInstance, hE,
    ⟨additive_freeEquivariant, linear_freeEquivariant, inferInstance, inferInstance,
      inferInstance⟩, ⟨_, isRepVec_freeEquivariant ι⟩⟩

/-- A decomposition of a grading, as maps summing to the identity. -/
theorem exists_homogeneous_sum {G : Type w} [Group G] {C : Type u} [Category.{v} C]
    [Preadditive C] [MonoidalCategory C] (gr : Grading G C) (M : C) :
    ∃ (n : ℕ) (g : Fin n → G) (W : Fin n → C) (j : ∀ i, W i ⟶ M) (p : ∀ i, M ⟶ W i),
      (∀ i, gr.component (g i) (W i)) ∧ ∑ i, p i ≫ j i = 𝟙 M := by
  obtain ⟨n, g, W, b, hW, ⟨hb⟩, ⟨e⟩⟩ := gr.exists_decomposition M
  refine ⟨n, g, W, fun i => b.ι i ≫ e.inv, fun i => e.hom ≫ b.π i, hW, ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc, ← Preadditive.sum_comp]
  simp [IsBilimit.total hb]

/-- **The equivariantization is essentially surjective.**  Every braided fusion category containing
`Rep(G)` is equivalent to the equivariantization of its de-equivariantization. -/
theorem exists_isDeEquivariantizationOf_equivalent {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {G : Type w} [Group G] [Finite G]
    (Y : BraidedFusionContainingRep.{w, w, max u w} k G) :
    ∃ X : BraidedGCrossedFusion.{w, w, w, max u w} k G,
      X.IsDeEquivariantizationOf Y ∧
        Bicategory.Equivalent _ (equivariantization.obj X) Y := by
  have := Y.embedding_full
  obtain ⟨S, hS⟩ := exists_isModuleCrossed_ofBraided Y.embedding Y.embedding_isTensorFunctor
  have hfus := isFusion_deEquiv Y.embedding Y.embedding_isTensorFunctor
  let X : BraidedGCrossedFusion.{w, w, w, max u w} k G :=
    { carrier := Mod Y.carrier (centralFunctorOfBraided Y.embedding).regularAlgebra.X
      isFusion := hfus
      crossed := S }
  have hid : S.IsEquivalent S :=
    ⟨𝟭 _, inferInstance, (BraidedGCrossed.Hom.id S).map_component,
      (BraidedGCrossed.Hom.id S).η, (BraidedGCrossed.Hom.id S).isTensorFunctor, inferInstance,
      (BraidedGCrossed.Hom.id S).η_monoidal, (BraidedGCrossed.Hom.id S).η_γ,
      (BraidedGCrossed.Hom.id S).map_braiding⟩
  have hX : X.IsDeEquivariantizationOf (viaCenter Y) :=
    ⟨S, hS.isDeEquivariantization Y.embedding_isTensorFunctor, hid⟩
  refine ⟨X, viaCenter_eq Y ▸ hX, ?_⟩
  have : MonoidalPreadditive
      (Mod Y.carrier (centralFunctorOfBraided Y.embedding).regularAlgebra.X) :=
    S.grading.monoidalPreadditive
  have : MonoidalLinear k
      (Mod Y.carrier (centralFunctorOfBraided Y.embedding).regularAlgebra.X) :=
    IsMultitensor.monoidalLinear
  have : HasFiniteBiproducts X.carrier := Equivariantization.hasFiniteBiproducts X
  let _ : (repFunctor (k := k) X.crossed.action).Monoidal :=
    (repFunctorBraided X.crossed).toMonoidal
  let b := S.equivariantBraidedCategory
  obtain ⟨F, hF, hE, hT, hR⟩ := exists_isEquivalence_freeEquivariant Y.embedding
    Y.embedding_isTensorFunctor (act := S.action) hS.action_eq b
    (fun g W => S.grading.component g W) (exists_homogeneous_sum S.grading)
    fun A B g W hW j => ⟨(S.braiding g W hW B.obj).hom, hS.braiding_eq g W hW B.obj,
      S.whiskerRight_comp_equivariantBraiding A B hW j⟩
  obtain ⟨θ, hθ⟩ := hR.exists_iso
    (⟨_, Equivariantization.repFunctor_vec X⟩ :
      Equivariant.IsRepEmbedding (repFunctor (k := k) X.crossed.action))
  let E : Y.carrier ⥤ (equivariantization.obj X).carrier := F
  let _ : E.Braided := hF
  have : E.IsEquivalence := hE
  exact (BraidedFusionContainingRep.equivalent_of_isEquivalence
    (X := Y) (Y := equivariantization.obj X) E hT θ (hθ := hθ)).2

end TensorCat.Gauging

end
