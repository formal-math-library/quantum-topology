/-
Balanced functors between central algebras with the variables exchanged.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.CentralTensorLinear
import Canon.Lemmas.PrTensor.RelativeProductGenerators
import Canon.Lemmas.MixedLemmas.PrTensor.CrossedBalancing
import Canon.Lemmas.MixedLemmas.PrTensor.Flip

/-!
# Balanced functors with the variables exchanged

Let `C` be an `A₁`–`A₂`-central algebra and `D` an `A₂`–`A₃`-central algebra. A functor
`C × D → L` balanced over `A₂` gives a functor `D × C → L` balanced over `A₂` with the reversed
braiding, where `D` and `C` are the central algebras with the sides exchanged
(`MixedLemmas.PrTensor.flipBalanced`), and the two have the universal property together
(`MixedLemmas.PrTensor.isRelativeDeligneKellyProduct_flipBalanced`).
-/

namespace MixedLemmas.PrTensor

open CategoryTheory MonoidalCategory _root_.PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

/-- The inverse tensorator of a monoidal functor that carries an isomorphism `a ⊗ a' ≅ a' ⊗ a`
to the braiding. -/
theorem δ_eq_of_μ_comp_map {A Z : Type*} [Category* A] [MonoidalCategory A] [Category* Z]
    [MonoidalCategory Z] [BraidedCategory Z] (F : A ⥤ Z) [F.Monoidal] {a a' : A}
    (b : a ⊗ a' ≅ a' ⊗ a)
    (h : μ F a a' ≫ F.map b.hom = (β_ (F.obj a) (F.obj a')).hom ≫ μ F a' a) :
    δ F a' a = F.map b.inv ≫ δ F a a' ≫ (β_ (F.obj a) (F.obj a')).hom := by
  rw [← cancel_epi (F.map b.hom), ← cancel_epi (μ F a a'), reassoc_of% h,
    Functor.Monoidal.μ_δ, Category.comp_id, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    F.map_id, Category.id_comp, Functor.Monoidal.μ_δ_assoc]

attribute [local instance] TensorCat.monoidalProdSwap sectLMonoidal sectRMonoidal
  endofunctorMonoidalCategory

section Swap

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [MonoidalCategory C]
  [MonoidalCategory D] {E : Type*} [Category* E] [MonoidalCategory E] (T : C × D ⥤ E) [T.Monoidal]

/-- The inverse tensorator of a functor of two variables with the variables exchanged is that of
the functor. -/
theorem swap_comp_δ (p q : D × C) :
    δ (CategoryTheory.Prod.swap D C ⋙ T) p q = δ T p.swap q.swap :=
  (congrArg (fun t => t ≫ δ T p.swap q.swap) (T.map_id _)).trans (Category.id_comp _)

/-- The inverse unit constraint of a functor of two variables with the variables exchanged is
that of the functor. -/
theorem swap_comp_η : η (CategoryTheory.Prod.swap D C ⋙ T) = η T :=
  (congrArg (fun t => t ≫ η T) (T.map_id _)).trans (Category.id_comp _)

end Swap

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k}

namespace CentralAlg

/-- The inverse tensorators of the central functor on the first factor, at two objects in the two
orders. -/
theorem left_δ (C : CentralAlg A₁ A₂) (a a' : A₁.carrier) :
    δ C.left a a' = C.left.map (β_ a' a).inv ≫ δ C.left a' a ≫
      (β_ (C.left.obj a') (C.left.obj a)).hom := by
  refine δ_eq_of_μ_comp_map C.left (β_ a' a) ?_
  have h := PrTensorLemmas.braided_sectL C.isProdBraided a' a
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
  exact h

/-- The inverse tensorators of the central functor on the second factor, at two objects in the
two orders. -/
theorem right_δ (C : CentralAlg A₁ A₂) (a a' : A₂.carrier) :
    δ C.right a' a = C.right.map (β_ a' a).hom ≫ δ C.right a a' ≫
      (β_ (C.right.obj a) (C.right.obj a')).hom := by
  refine δ_eq_of_μ_comp_map C.right (β_ a' a).symm ?_
  have h := PrTensorLemmas.braided_sectR C.isProdBraided a a'
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
  exact h

/-- With the sides exchanged, the central functor on the second factor has the inverse tensorator
that it had on the first. -/
theorem flip_right_δ (D : CentralAlg A₂ A₃) (a a' : A₂.carrier) :
    δ (flip D).right a a' = δ D.left a a' :=
  congrArg (fun t => D.functor.map (δ (Prod.sectL A₂.carrier (𝟙_ A₃.carrier)) a a') ≫ t)
    (swap_comp_δ D.functor (𝟙_ A₃.carrier, a) (𝟙_ A₃.carrier, a'))

/-- With the sides exchanged, the central functor on the second factor has the inverse unit
constraint that it had on the first. -/
theorem flip_right_η (D : CentralAlg A₂ A₃) : η (flip D).right = η D.left :=
  congrArg (fun t => D.functor.map (η (Prod.sectL A₂.carrier (𝟙_ A₃.carrier))) ≫ t)
    (swap_comp_η D.functor)

/-- With the sides exchanged, the central functor on the first factor has the inverse tensorator
that it had on the second. -/
theorem flip_left_δ (C : CentralAlg A₁ A₂) (a a' : A₂.carrier) :
    δ (flip C).left a a' = δ C.right a a' :=
  congrArg (fun t => C.functor.map (δ (Prod.sectR (𝟙_ A₁.carrier) A₂.carrier) a a') ≫ t)
    (swap_comp_δ C.functor (a, 𝟙_ A₁.carrier) (a', 𝟙_ A₁.carrier))

/-- With the sides exchanged, the central functor on the first factor has the inverse unit
constraint that it had on the second. -/
theorem flip_left_η (C : CentralAlg A₁ A₂) : η (flip C).left = η C.right :=
  congrArg (fun t => C.functor.map (η (Prod.sectR (𝟙_ A₁.carrier) A₂.carrier)) ≫ t)
    (swap_comp_η C.functor)

end CentralAlg

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃} {L : Type (u + 1)} [Category.{u} L]

/-- A functor of two variables with the variables exchanged has a balancing over the exchanged
central algebras when it has one over the given ones. -/
theorem isBalancing_flip_iff {B : D.carrier ⥤ C.carrier ⥤ L}
    {e : ∀ (d : D.carrier) (a : A₂.carrier) (c : C.carrier),
      (B.obj (d ⊗ (D.left.obj a).1)).obj c ≅ (B.obj d).obj ((C.right.obj a).1 ⊗ c)} :
    IsBalancing (A := A₂.bop.carrier) (CentralAlg.flip D).right (CentralAlg.flip C).left B e ↔
      IsBalancing (A := A₂.carrier) D.left C.right B e := by
  have h₁ (a a' : A₂.carrier) := congrArg Center.Hom.f (CentralAlg.flip_right_δ D a a')
  have h₂ (a a' : A₂.carrier) := congrArg Center.Hom.f (CentralAlg.flip_left_δ C a a')
  have h₃ := congrArg Center.Hom.f (CentralAlg.flip_right_η D)
  have h₄ := congrArg Center.Hom.f (CentralAlg.flip_left_η C)
  refine ⟨fun h => ⟨h.naturality, fun d a a' c => ?_, fun d c => ?_⟩,
    fun h => ⟨h.naturality, fun d a a' c => ?_, fun d c => ?_⟩⟩
  · refine Eq.trans ?_ ((h.pentagon d a a' c).trans ?_)
    · exact congrArg (fun t => (B.map (d ◁ t ≫ (α_ d _ _).inv)).app c ≫ _) (h₁ a a').symm
    · exact congrArg (fun t => _ ≫ (B.obj d).map (t ▷ c ≫ (α_ _ _ c).hom)) (h₂ a a')
  · refine Eq.trans ?_ ((h.triangle d c).trans ?_)
    · exact congrArg (fun t => _ ≫ (B.obj d).map (t ▷ c ≫ (λ_ c).hom)) h₄.symm
    · exact congrArg (fun t => (B.map (d ◁ t ≫ (ρ_ d).hom)).app c) h₃
  · refine Eq.trans ?_ ((h.pentagon d a a' c).trans ?_)
    · exact congrArg (fun t => (B.map (d ◁ t ≫ (α_ d _ _).inv)).app c ≫ _) (h₁ a a')
    · exact congrArg (fun t => _ ≫ (B.obj d).map (t ▷ c ≫ (α_ _ _ c).hom)) (h₂ a a').symm
  · refine Eq.trans ?_ ((h.triangle d c).trans ?_)
    · exact congrArg (fun t => _ ≫ (B.obj d).map (t ▷ c ≫ (λ_ c).hom)) h₄
    · exact congrArg (fun t => (B.map (d ◁ t ≫ (ρ_ d).hom)).app c) h₃.symm

variable [Preadditive L] [Linear k L]

/-- The balancing of a balanced functor, along the central functors of the two algebras. -/
theorem isBalancing (B : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier L) :
    IsBalancing (A := A₂.carrier) C.right D.left B.functor B.balancing where
  naturality f g h := B.balancing_naturality f g h
  pentagon c a a' d := by
    have h := B.pentagon c a a' d
    rw [CentralAlg.rightAction_actionAssocIso_hom, CentralAlg.leftAction_actionAssocIso_hom] at h
    exact h
  triangle c d := by
    have h := B.triangle c d
    rw [CentralAlg.rightAction_actionUnitIso_hom, CentralAlg.leftAction_actionUnitIso_hom] at h
    exact h

/-- The balanced functor of a functor of two variables with a balancing along the central
functors of the two algebras. -/
noncomputable def balancedOfIsBalancing (B : C.carrier ⥤ D.carrier ⥤ L)
    (hB : TensorCat.IsRightExactBilinear k B)
    {e : ∀ (c : C.carrier) (a : A₂.carrier) (d : D.carrier),
      (B.obj (c ⊗ (C.right.obj a).1)).obj d ≅ (B.obj c).obj ((D.left.obj a).1 ⊗ d)}
    (he : IsBalancing (A := A₂.carrier) C.right D.left B e) :
    TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier L where
  functor := B
  isRightExactBilinear := hB
  balancing := e
  balancing_naturality := he.naturality
  pentagon c a a' d := by
    rw [CentralAlg.rightAction_actionAssocIso_hom, CentralAlg.leftAction_actionAssocIso_hom]
    exact he.pentagon c a a' d
  triangle c d := by
    rw [CentralAlg.rightAction_actionUnitIso_hom, CentralAlg.leftAction_actionUnitIso_hom]
    exact he.triangle c d

/-- A balanced functor with the variables exchanged, as a balanced functor over the central
algebras with the sides exchanged. -/
noncomputable def flipBalanced
    (B : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier L) :
    TensorCat.BalancedFunctor k A₂.bop.carrier (CentralAlg.flip D).carrier
      (CentralAlg.flip C).carrier L :=
  balancedOfIsBalancing B.functor.flip ⟨B.isRightExactBilinear.2, B.isRightExactBilinear.1⟩
    (isBalancing_flip_iff.2 ((isBalancing B).crossed (fun a a' => (β_ a' a).symm)
      (fun a a' => CentralAlg.left_δ D a a') fun a a' => CentralAlg.right_δ C a a'))

/-- A balanced functor over the central algebras with the sides exchanged, with its variables
exchanged. -/
noncomputable def unflipBalanced
    (B : TensorCat.BalancedFunctor k A₂.bop.carrier (CentralAlg.flip D).carrier
      (CentralAlg.flip C).carrier L) :
    TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier L :=
  balancedOfIsBalancing B.functor.flip ⟨B.isRightExactBilinear.2, B.isRightExactBilinear.1⟩
    ((isBalancing_flip_iff.1 (isBalancing B)).crossed (fun a a' => β_ a a')
      (fun a a' => CentralAlg.right_δ C a' a) fun a a' => CentralAlg.left_δ D a' a)

/-- With the variables exchanged, a universal balanced functor is universal. -/
theorem isRelativeDeligneKellyProduct_flipBalanced
    {B : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier L}
    (hB : IsRelativeDeligneKellyProduct k B) :
    IsRelativeDeligneKellyProduct k (flipBalanced B) where
  isLocallyPresentable := hB.isLocallyPresentable
  isCocontinuousBilinear := ⟨hB.isCocontinuousBilinear.2, hB.isCocontinuousBilinear.1⟩
  isEquivalence M _ _ _ _ := by
    have hfaithful : (postcompBalanced k M (flipBalanced B)
        ⟨hB.isCocontinuousBilinear.2, hB.isCocontinuousBilinear.1⟩).Faithful := by
      refine ⟨fun {G G'} f g h => ?_⟩
      apply ObjectProperty.hom_ext
      refine hB.natTrans_ext_balanced G.property G'.property fun c d => ?_
      exact congrArg (fun t => (t.hom.natTrans.app d).app c) h
    have hfull : (postcompBalanced k M (flipBalanced B)
        ⟨hB.isCocontinuousBilinear.2, hB.isCocontinuousBilinear.1⟩).Full := by
      refine ⟨fun {G G'} τ => ?_⟩
      have hbal (c : C.carrier) (a : A₂.carrier) (d : D.carrier) :
          G.obj.map (B.balancing c a d).hom ≫
              (τ.hom.natTrans.app ((D.left.obj a).1 ⊗ d)).app c =
            (τ.hom.natTrans.app d).app (c ⊗ (C.right.obj a).1) ≫
              G'.obj.map (B.balancing c a d).hom := by
        have e (H : L ⥤ M) : crossBalancing (F := D.left) (G := C.right)
            (B := (flipBalanced B).functor ⋙ (Functor.whiskeringRight _ _ _).obj H)
            (fun d a c => H.mapIso ((flipBalanced B).balancing d a c)) c a d =
              H.mapIso (B.balancing c a d) :=
          (crossBalancing_mapIso H _ c a d).trans
            (congrArg H.mapIso (crossBalancing_crossBalancing B.balancing c a d))
        refine Eq.trans ?_ ((crossBalancing_comm τ.hom.natTrans τ.hom.comm c a d).trans ?_)
        · exact congrArg (fun t => t.hom ≫ _) (e G.obj).symm
        · exact congrArg (fun t => _ ≫ t.hom) (e G'.obj)
      obtain ⟨γ, hγ⟩ := hB.exists_natTrans_balanced G.property G'.property
        (fun c d => (τ.hom.natTrans.app d).app c)
        (fun c d d' g => congrArg (fun t => t.app c) (τ.hom.natTrans.naturality g))
        (fun {c c'} f d => (τ.hom.natTrans.app d).naturality f) hbal
      refine ⟨ObjectProperty.homMk γ, ?_⟩
      apply ObjectProperty.hom_ext
      apply TensorCat.BalancedFunctor.Hom.ext
      ext d c
      exact hγ c d
    have hess : (postcompBalanced k M (flipBalanced B)
        ⟨hB.isCocontinuousBilinear.2, hB.isCocontinuousBilinear.1⟩).EssSurj := by
      refine ⟨fun Y => ?_⟩
      obtain ⟨G, hG, ⟨φ⟩⟩ := hB.exists_factorization (unflipBalanced Y.obj)
        ⟨Y.property.2, Y.property.1⟩
      refine ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ (TensorCat.BalancedFunctor.isoMk
        ((flipFunctor _ _ _).mapIso (TensorCat.BalancedFunctor.functorIso φ)) ?_)⟩⟩
      intro d a c
      refine Eq.trans ?_ ((crossBalancing_comm φ.hom.natTrans φ.hom.comm d a c).trans ?_)
      · exact congrArg (fun t => t.hom ≫ _) (crossBalancing_mapIso G B.balancing d a c).symm
      · exact congrArg (fun t => _ ≫ t.hom)
          (crossBalancing_crossBalancing (F := D.left) (G := C.right) Y.obj.balancing d a c)
    exact { }

end MixedLemmas.PrTensor
