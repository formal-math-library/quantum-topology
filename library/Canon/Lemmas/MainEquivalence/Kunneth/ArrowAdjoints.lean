import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Adjunctions from universal arrows

Two functors between categories are adjoint when both give universal arrows between the values of
two functors to a third category: `l N` an arrow out of `T N` to the values of `Q`, and `κ M` an
arrow out of the values of `T` to `Q M`.  So a functor has a left adjoint if there is one arrow
whose tensor products with the objects of a family are universal.

## Main definitions

* `MainEquivalence.adjunctionOfArrows`: the adjunction.

## Main results

* `MainEquivalence.exists_leftAdjoint_of_arrows`: left adjoints with values in a full subcategory.
* `MainEquivalence.exists_leftAdjoint_of_tensor`: left adjoints that are tensor products.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace MainEquivalence

variable {A C D S : Type*} [Category* A] [Category* C] [Category* D] [Category* S]

section Adjunction

variable {l : A ⥤ D} {κ : D ⥤ A} {T : A ⥤ C} {Q : D ⥤ C}

/-- **An adjunction from arrows** between the values of two functors to a third category. -/
def adjunctionOfArrows (α : T ⟶ l ⋙ Q)
    (hα : ∀ N M, Function.Bijective fun f : l.obj N ⟶ M => α.app N ≫ Q.map f) (ε : κ ⋙ T ⟶ Q)
    (hε : ∀ N M, Function.Bijective fun g : N ⟶ κ.obj M => T.map g ≫ ε.app M) : l ⊣ κ :=
  let e (N M) := Equiv.ofBijective _ (hα N M)
  let e' (N M) := Equiv.ofBijective _ (hε N M)
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N M => (e N M).trans (e' N M).symm
      homEquiv_naturality_left_symm := fun {N N'} M f g => by
        refine ((e N M).symm_apply_eq).2 ?_
        have h : α.app N' ≫ Q.map ((e N' M).symm (e' N' M g)) = T.map g ≫ ε.app M :=
          (e N' M).apply_symm_apply _
        have hn := α.naturality f
        dsimp at hn
        change T.map (f ≫ g) ≫ ε.app M = α.app N ≫ Q.map (l.map f ≫ (e N' M).symm (e' N' M g))
        rw [T.map_comp, Category.assoc, ← h, Q.map_comp, reassoc_of% hn]
      homEquiv_naturality_right := fun {N M M'} f g => by
        refine ((e' N M').symm_apply_eq).2 ?_
        have h : T.map ((e' N M).symm (e N M f)) ≫ ε.app M = α.app N ≫ Q.map f :=
          (e' N M).apply_symm_apply _
        have hn := ε.naturality g
        dsimp at hn
        change α.app N ≫ Q.map (f ≫ g) = T.map ((e' N M).symm (e N M f) ≫ κ.map g) ≫ ε.app M'
        rw [T.map_comp, Category.assoc, hn, reassoc_of% h, Q.map_comp] }

end Adjunction

/-- **A left adjoint from arrows**, with values in a full subcategory. -/
theorem exists_leftAdjoint_of_arrows {I : D ⥤ S} [I.Full] [I.Faithful] {G : A ⥤ S} {β : S ⥤ C}
    {T : A ⥤ C} (hG : ∀ N, I.essImage (G.obj N)) (α : T ⟶ G ⋙ β)
    (hα : ∀ N M, Function.Bijective fun f : G.obj N ⟶ I.obj M => α.app N ≫ β.map f) {κ : D ⥤ A}
    (ε : κ ⋙ T ⟶ I ⋙ β)
    (hε : ∀ N M, Function.Bijective fun g : N ⟶ κ.obj M => T.map g ≫ ε.app M) :
    ∃ l : A ⥤ D, Nonempty (l ⊣ κ) ∧ Nonempty (l ⋙ I ≅ G) := by
  let l := Functor.essImage.liftFunctor G I hG
  let i : l ⋙ I ≅ G := Functor.essImage.liftFunctorCompIso G I hG
  let α' : T ⟶ l ⋙ I ⋙ β := α ≫ Functor.whiskerRight i.inv β
  refine ⟨l, ⟨adjunctionOfArrows α' (fun N M => ?_) ε hε⟩, ⟨i⟩⟩
  have h : (fun f : l.obj N ⟶ M => α'.app N ≫ (I ⋙ β).map f) =
      (fun f : G.obj N ⟶ I.obj M => α.app N ≫ β.map f) ∘
        (fun f : I.obj (l.obj N) ⟶ I.obj M => i.inv.app N ≫ f) ∘ I.map := by
    funext f
    simp [α']
  rw [h]
  exact (hα N M).comp ((i.symm.app N).homFromEquiv.symm.bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful I).map_bijective _ _))

/-- **A left adjoint from one arrow**, tensored with the objects of a family. -/
theorem exists_leftAdjoint_of_tensor [MonoidalCategory S] [MonoidalCategory C] {I : D ⥤ S}
    [I.Full] [I.Faithful] {J : A ⥤ S} {β : S ⥤ C} [β.LaxMonoidal] {a : C} {y : S}
    (θ : a ⟶ β.obj y) {T : A ⥤ C} (t : T ≅ J ⋙ β ⋙ tensorLeft a)
    (hJ : ∀ N, I.essImage (y ⊗ J.obj N)) (hθ : ∀ N M, Function.Bijective
      fun f : y ⊗ J.obj N ⟶ I.obj M => (θ ▷ β.obj (J.obj N) ≫ μ β y (J.obj N)) ≫ β.map f)
    {κ : D ⥤ A} (ε : κ ⋙ T ⟶ I ⋙ β)
    (hε : ∀ N M, Function.Bijective fun g : N ⟶ κ.obj M => T.map g ≫ ε.app M) :
    ∃ l : A ⥤ D, Nonempty (l ⊣ κ) ∧ Nonempty (l ⋙ I ≅ J ⋙ tensorLeft y) := by
  let α : T ⟶ (J ⋙ tensorLeft y) ⋙ β :=
    { app N := t.hom.app N ≫ θ ▷ β.obj (J.obj N) ≫ μ β y (J.obj N)
      naturality N N' f := by
        have h := t.hom.naturality f
        dsimp at h ⊢
        rw [reassoc_of% h, whisker_exchange_assoc, μ_natural_right, Category.assoc,
          Category.assoc] }
  refine exists_leftAdjoint_of_arrows hJ α (fun N M => ?_) ε hε
  have h := (Iso.homFromEquiv (t.symm.app N) (Z := β.obj (I.obj M))).bijective.comp (hθ N M)
  have e : (fun f : y ⊗ J.obj N ⟶ I.obj M => α.app N ≫ β.map f) =
      (Iso.homFromEquiv (t.symm.app N) (Z := β.obj (I.obj M))) ∘
        fun f => (θ ▷ β.obj (J.obj N) ≫ μ β y (J.obj N)) ≫ β.map f := by
    funext f
    simp [α]
  exact e ▸ h

end MainEquivalence

end
