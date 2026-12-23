/-
Tensor products of nets and defects in the homotopy category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.ConformalNets.NetComparisons
import Canon.Lemmas.StatementNotions.ConformalNets.SectorAdjunction
import Canon.StatementNotions.Dicategory.SymmetricMonoidal

/-!
# Tensor products of nets and defects in the homotopy category

In the homotopy category of a dicategory object of conformal nets with spatial tensor products, the
objects of nets have tensor products the objects of their tensor products, compatibly with the
constraints and with tensor products of defects.

## Main results

* `StatementNotions.ConformalNets.exists_tensorComparisons`: the comparisons and their laws.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet FieldTheoryResults FieldTheoryResults.ConformalNets
  FieldTheoryResults.Dicategory FieldTheoryResults.ConcreteTwoCategory
open Functor.LaxMonoidal (ε μ)

noncomputable section

namespace StatementNotions

open HomBicategory HoCat Smc

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

universe u v

/-- Isomorphisms of 0-cells are read in the homotopy category by a strict monoidal functor. -/
instance HoCat.monoidal_companionFunctor (C : Dicategory smc.{u, v}) :
    (companionFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun φ b => (Category.comp_id _).trans
        ((map_companionFunctor_whiskerRight φ b).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun b φ => (Category.comp_id _).trans
        ((map_companionFunctor_whiskerLeft b φ).symm.trans (Category.id_comp _).symm)
      associativity := fun a b c => by
        have h : 𝟙 (⟨a ⊗ b⟩ : HoCat C) ▷ (⟨c⟩ : HoCat C) = 𝟙 (⟨(a ⊗ b) ⊗ c⟩ : HoCat C) :=
          id_whiskerRight _ _
        have h' : (⟨a⟩ : HoCat C) ◁ 𝟙 (⟨b ⊗ c⟩ : HoCat C) = 𝟙 (⟨a ⊗ b ⊗ c⟩ : HoCat C) :=
          whiskerLeft_id _ _
        refine ((congrArg (· ≫ 𝟙 _ ≫ (companionFunctor C).map (α_ a b c).hom) h).trans ?_).trans
          (congrArg ((companionFunctor C).map (α_ a b c).hom ≫ · ≫ 𝟙 _) h').symm
        exact ((Category.id_comp _).trans (Category.id_comp _)).trans
          ((congrArg ((companionFunctor C).map (α_ a b c).hom ≫ ·) (Category.id_comp _)).trans
            (Category.comp_id _)).symm
      left_unitality := fun a => by
        have h : 𝟙 (⟨𝟙_ C.C₀.carrier⟩ : HoCat C) ▷ (⟨a⟩ : HoCat C) =
          𝟙 (⟨𝟙_ C.C₀.carrier ⊗ a⟩ : HoCat C) := id_whiskerRight _ _
        refine Eq.trans ?_ (congrArg (· ≫ 𝟙 _ ≫ (companionFunctor C).map (λ_ a).hom) h).symm
        exact ((Category.id_comp _).trans (Category.id_comp _)).symm
      right_unitality := fun a => by
        have h : (⟨a⟩ : HoCat C) ◁ 𝟙 (⟨𝟙_ C.C₀.carrier⟩ : HoCat C) =
          𝟙 (⟨a ⊗ 𝟙_ C.C₀.carrier⟩ : HoCat C) := whiskerLeft_id _ _
        refine Eq.trans ?_ (congrArg (· ≫ 𝟙 _ ≫ (companionFunctor C).map (ρ_ a).hom) h).symm
        exact ((Category.id_comp _).trans (Category.id_comp _)).symm }

/-- A morphism from a tensor product has one value along composites that are equal functors. -/
theorem Smc.isEqUpTo_map_tensorator {X Y X' Y' : smc.{u, v}.Obj} {s : X ⟶ Y} {p : X' ⟶ Y'}
    {F : X' ⟶ X} {G : Y' ⟶ Y} (w : F ≫ s = p ≫ G) {x y z : X'.carrier} (θ : x ⊗ y ⟶ z) :
    IsEqUpTo ((tensorator s _ _).hom ≫
        s.toFunctor.map ((tensorator F x y).hom ≫ F.toFunctor.map θ))
      ((tensorator G _ _).hom ≫
        G.toFunctor.map ((tensorator p x y).hom ≫ p.toFunctor.map θ)) := by
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact isEqUpTo_comp (isEqUpTo_tensorator_comp w x y)
    (isEqUpTo_map (congrArg ConcreteTwoCategory.Hom.toFunctor w) θ)

/-- An isomorphism from a tensor product of objects that name 1-cells gives a square. -/
theorem HomBicategory.hasSquare_named {C : Dicategory smc.{u, v}} {X' Y' : smc.{u, v}.Obj}
    {p q : X' ⟶ Y'} {F : X' ⟶ C.C₁} {G : Y' ⟶ C.C₀} (hp : F ≫ C.s₀ = p ≫ G)
    (hq : F ≫ C.t₀ = q ≫ G) {x y z : X'.carrier} (θ : x ⊗ y ≅ z) {a a' b b' : C.C₀.carrier}
    {D : HomBicategory C a b} {E : HomBicategory C a' b'} (hD : D.1 = F.toFunctor.obj x)
    (hE : E.1 = F.toFunctor.obj y) :
    HasSquare C ((tensorator G (p.toFunctor.obj x) (p.toFunctor.obj y)).hom ≫
        G.toFunctor.map ((tensorator p x y).hom ≫ p.toFunctor.map θ.hom))
      ((tensorator G (q.toFunctor.obj x) (q.toFunctor.obj y)).hom ≫
        G.toFunctor.map ((tensorator q x y).hom ≫ q.toFunctor.map θ.hom))
      (tensorOne D E).1 (F.toFunctor.obj z) := by
  obtain ⟨D, rfl, rfl⟩ := D
  obtain ⟨E, rfl, rfl⟩ := E
  obtain rfl : D = _ := hD
  obtain rfl : E = _ := hE
  exact ((hasSquare_tensorOne _ _).trans (IsomorphicOver.of_iso (tensorator F x y ≪≫
    F.toFunctor.mapIso θ))).congr (isEqUpTo_map_tensorator hp θ.hom)
      (isEqUpTo_map_tensorator hq θ.hom)

namespace ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section EqualCategories

variable {X X' Y Y' : smc.{u, v}.Obj}

/-- The structure of the functor between equal symmetric monoidal categories. -/
def braidedOfEq (e : X = X') (e' : Cat.of X.carrier = Cat.of X'.carrier) :
    smc.MapStr X'.str X.str (functorOfEq e') := by
  subst e
  exact smc.idStr X.str

/-- Equal functors between equal symmetric monoidal categories. -/
theorem braidedOfEq_comp (hX : X = X') (hY : Y = Y') (hX' : Cat.of X.carrier = Cat.of X'.carrier)
    (hY' : Cat.of Y.carrier = Cat.of Y'.carrier) {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : HEq f f') :
    (⟨functorOfEq hX', braidedOfEq hX hX'⟩ : X' ⟶ X) ≫ f =
      f' ≫ (⟨functorOfEq hY', braidedOfEq hY hY'⟩ : Y' ⟶ Y) := by
  cases hX
  cases hY
  cases h
  exact (Category.id_comp f).trans (Category.comp_id f).symm

end EqualCategories

variable {S : SpatialTensor} {O : FieldTheoryResults.ConformalNets.Operations}
  {C : Dicategory smc.{1, 0}} (h : IsNetsDicategory O C.toTransformations)
  (t : HasNetTensorCells S C.toCells)

/-- Nets as 0-cells, a symmetric monoidal functor. -/
def netHom : S.netObj ⟶ C.C₀ :=
  ⟨netCell h.operations.cells, braidedOfEq t.eq.1.1 h.operations.cells.eq.1.1⟩

/-- Defects as 1-cells, a symmetric monoidal functor. -/
def defectHom : S.defectObj ⟶ C.C₁ :=
  ⟨defectCell h.operations.cells, braidedOfEq t.eq.1.2.1 h.operations.cells.eq.1.2.1⟩

/-- The source of a defect, as symmetric monoidal functors. -/
theorem defectHom_source : defectHom h t ≫ C.s₀ =
    (⟨DefectObj.srcFunctor, S.srcBraided⟩ : S.defectObj ⟶ S.netObj) ≫ netHom h t :=
  braidedOfEq_comp t.eq.1.2.1 t.eq.1.1 _ _ t.eq.2.1

/-- The target of a defect, as symmetric monoidal functors. -/
theorem defectHom_target : defectHom h t ≫ C.t₀ =
    (⟨DefectObj.tgtFunctor, S.tgtBraided⟩ : S.defectObj ⟶ S.netObj) ≫ netHom h t :=
  braidedOfEq_comp t.eq.1.2.1 t.eq.1.1 _ _ t.eq.2.2.1

/-- The object of a net in the homotopy category. -/
abbrev netObject (a : FiniteNet) : HoCat C :=
  ⟨(netCell h.operations.cells).obj a⟩

/-- The morphism of a defect in the homotopy category. -/
abbrev defectArrow {a b : FiniteNet} (D : Defect a b) : netObject h a ⟶ netObject h b :=
  oneClass (defectMor h D)

include t in
/-- **Comparisons of tensor products of nets in the homotopy category.** The unit is the object of
the trivial net and objects of nets have tensor products those of their tensor products, naturally
in defects and compatibly with the associator and the unitors. The comparisons are isomorphisms of
0-cells. -/
theorem exists_tensorComparisons : ∃ (e : 𝟙_ (HoCat C) ≅ netObject h FiniteNet.trivial)
    (m : ∀ {a b T : FiniteNet}, Net.TensorProduct a.net b.net T.net →
      (netObject h a ⊗ netObject h b ≅ netObject h T)),
    ((∃ ε, (companionFunctor C).map ε = e.hom) ∧ ∀ {a b T : FiniteNet}
      (τ : Net.TensorProduct a.net b.net T.net), ∃ μ, (companionFunctor C).map μ = (m τ).hom) ∧
    (∀ {a a' b b' P Q : FiniteNet} (τ : Net.TensorProduct a.net a'.net P.net)
      (σ : Net.TensorProduct b.net b'.net Q.net) (D : Defect a b) (E : Defect a' b')
      (F : Defect P Q), BicolouredNet.TensorProduct τ σ D.net E.net F.net →
        (defectArrow h D ⊗ₘ defectArrow h E) ≫ (m σ).hom = (m τ).hom ≫ defectArrow h F) ∧
    (∀ {a b c T U P : FiniteNet} (τ : Net.TensorProduct a.net b.net T.net)
      (σ : Net.TensorProduct b.net c.net U.net) (π : Net.TensorProduct T.net c.net P.net)
      (π' : Net.TensorProduct a.net U.net P.net), τ.IsAssociated σ π π' →
        (m τ).hom ▷ netObject h c ≫ (m π).hom =
          (α_ (netObject h a) (netObject h b) (netObject h c)).hom ≫
            netObject h a ◁ (m σ).hom ≫ (m π').hom) ∧
    (∀ (a : FiniteNet) (ρ : Net.TensorProduct a.net FiniteNet.trivial.net a.net),
      (∀ I x, ρ.iso I x = leftFactor _ x) →
        netObject h a ◁ e.hom ≫ (m ρ).hom = (ρ_ (netObject h a)).hom) ∧
    (∀ (a : FiniteNet) (κ : Net.TensorProduct FiniteNet.trivial.net a.net a.net),
      (∀ I x, κ.iso I x = rightFactor _ x) →
        e.hom ▷ netObject h a ≫ (m κ).hom = (λ_ (netObject h a)).hom) := by
  let := S.monoidalNet
  let := S.symmetricNet
  let : (netCell h.operations.cells).Braided := (netHom h t).str
  let F := netCell h.operations.cells ⋙ companionFunctor C
  have hm {a b T : FiniteNet} (τ : Net.TensorProduct a.net b.net T.net) :
      (readComparison S F τ).hom = (companionFunctor C).map (μ (netCell h.operations.cells) a b ≫
        (netCell h.operations.cells).map (netComparison S τ)) :=
    (congrArg (· ≫ _) (Category.id_comp _)).trans ((companionFunctor C).map_comp _ _).symm
  refine ⟨readUnit S F, fun τ => readComparison S F τ,
    ⟨⟨ε (netCell h.operations.cells), (Category.id_comp _).symm⟩, fun τ => ⟨_, (hm τ).symm⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · intro a a' b b' P Q τ σ D E G φ
    let := S.monoidalDefect
    let := S.symmetricDefect
    let := S.srcBraided
    let := S.tgtBraided
    obtain ⟨θ, hs, ht⟩ := exists_defectComparison S (X := ⟨a, b, D⟩)
      (Y := ⟨a', b', E⟩) (Z := ⟨P, Q, G⟩) φ
    have w := hasSquare_named (defectHom_source h t) (defectHom_target h t) (asIso θ)
      (D := defectMor h D) (E := defectMor h E) rfl rfl
    rw [hm, hm, ← (Category.id_comp _).trans hs, ← (Category.id_comp _).trans ht]
    exact HasSquare.commutes (E := defectMor h G) w
  · exact fun τ σ π π' w => readComparison_assoc S F w
  · exact fun a ρ w => readComparison_rightUnit S F w
  · exact fun a κ w => readComparison_leftUnit S F w

end ConformalNets

end StatementNotions
