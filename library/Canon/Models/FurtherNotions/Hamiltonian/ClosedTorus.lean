/-
The value of a field theory with values in Hamiltonian algebras on the torus.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.FieldTheoryLaws
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitLeft
import Canon.Lemmas.Bordism.PantsFrobenius
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.GluingAlong
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Product
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Stages
import Canon.Lemmas.FurtherNotions.Hamiltonian.DiscDuality

/-!
# The value of a field theory on the torus

The torus is the sphere with two outgoing circles glued to the sphere with two incoming ones.  Glued
along one circle only, these two give the cylinder.  So every field theory of a reductive group `G`
sends the torus to the reduction of `T*G` by the diagonal copy of `G`.

## Main definitions

* `FurtherNotions.HamiltonianTorus.closedTorus`: the torus.

## Main results

* `FurtherNotions.HamiltonianTorus.exists_isReduction_closedTorus`: its value.
-/

noncomputable section

open scoped Manifold ContDiff

namespace FurtherNotions.HamiltonianTorus

section Bordisms

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold

/-- The sphere with two outgoing circles. -/
abbrev sphereOut : ClosedOrientedManifold.empty 1 ⟶ circle.sum circle :=
  Hom.mk disc ≫ Hom.mk copants

/-- The closed torus: a disc, a circle that splits in two, the two circles joined again, a disc. -/
abbrev closedTorus : ClosedOrientedManifold.empty 1 ⟶ ClosedOrientedManifold.empty 1 :=
  sphereOut ≫ twoIncoming

/-- The zigzag: the two spheres glued along one circle of each are the cylinder. -/
theorem sphereOut_comp_twoIncoming :
    Hom.comp (Hom.tensor sphereOut (𝟙 circle)) (Hom.comp (Hom.ofDiffeo
        (sumAssoc circle circle circle) (preserves_sumAssoc circle circle circle))
          (Hom.tensor (𝟙 circle) twoIncoming)) =
      Hom.comp (Hom.ofDiffeo (emptySum circle) (preserves_emptySum circle))
        (Hom.ofDiffeo (sumEmpty circle).symm (preserves_sumEmpty circle).diffeomorph_symm) := by
  change (((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
      (Hom.mk copants : circle ⟶ circle ⊗ circle)) ▷ circle) ≫ (α_ circle circle circle).hom ≫
      (circle ◁ ((Hom.mk pants : circle ⊗ circle ⟶ circle) ≫
        (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)))) = (λ_ circle).hom ≫ (ρ_ circle).inv
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← mk_disc_whiskerRight_comp_mk_pants, ← mk_copants_comp_whiskerLeft_mk_cap, Category.assoc]
  have h := congrArg (· ≫ circle ◁ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)))
    mk_pants_comp_mk_copants_eq_whiskerRight
  simp only [Category.assoc] at h
  exact congrArg _ h.symm

/-- Exchanging the two incoming circles changes nothing. -/
theorem sumComm_comp_twoIncoming :
    Hom.ofDiffeo (sumComm circle circle) (preserves_sumComm circle circle) ≫ twoIncoming =
      twoIncoming := by
  change (β_ circle circle).hom ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ Hom.mk cap = _
  rw [← Category.assoc, braiding_hom_comp_mk_pants]
  rfl

end Bordisms

section Reductions

open RightComodule GarsideBaxter.MooreTachikawa FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {α β γ κ : Type}

/-- The reduction of the second factor of a product. -/
theorem isReduction_prod_right {X : HamiltonianAlgebra fun _ : α ↦ G} {i j : κ → α} {e : γ → α}
    {Z : HamiltonianAlgebra fun _ : γ ↦ G} (h : IsReduction X i j e Z)
    (Y : HamiltonianAlgebra fun _ : β ↦ G) :
    IsReduction (prod Y X) (Sum.inr ∘ i) (Sum.inr ∘ j) (Sum.map id e) (prod Y Z) := by
  refine IsReduction.of_isomorphic ?_ (isomorphic_symm (prod_comm Y Z))
  refine IsReduction.of_isomorphic_source ?_ (prod_comm Y X)
  rw [isReduction_reindex_iff]
  have h' := (h.prod_left Y).reindex (Equiv.sumComm β γ)
  rwa [show (Equiv.sumComm β α) ∘ Sum.map id e = Sum.map e id ∘ (Equiv.sumComm β γ) from
    funext fun x ↦ by cases x <;> rfl]

/-- An isomorphism along a bijection, read the other way. -/
theorem isomorphic_reindex_symm {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Y : HamiltonianAlgebra fun _ : β ↦ G} {σ : α ≃ β} (h : X.Isomorphic (Y.reindex σ)) :
    Y.Isomorphic (X.reindex σ.symm) :=
  isomorphic_symm (HamiltonianAlgebra.IsIsomorphicAlong.isomorphic_reindex_symm h)

/-- The two factors in the middle may be exchanged when they are the same. -/
theorem prod_exchange_middle (Q T P : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G) :
    (prod (prod Q T) (prod T P)).Isomorphic ((prod (prod Q T) (prod T P)).reindex
      (((Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr ((Equiv.sumAssoc _ _ _).symm.trans
        (((Equiv.sumComm _ _).sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))))).trans
          (Equiv.sumAssoc _ _ _).symm)) := by
  have h₁ := prod_assoc Q T (prod T P)
  have h₂ := prod_assoc T T P
  have h₃ := isomorphic_trans (prod_congr (prod_comm T T) (reindex_refl P)) (prod_reindex _ _ _ _)
  have h₄ := isomorphic_trans (isomorphic_reindex_symm h₂) (isomorphic_trans
    (isomorphic_reindex (isomorphic_trans h₃ (isomorphic_trans (isomorphic_reindex h₂ _)
      (reindex_reindex _ _ _))) _) (reindex_reindex _ _ _))
  exact isomorphic_trans h₁ (isomorphic_trans (isomorphic_reindex (isomorphic_trans
    (prod_congr (reindex_refl Q) h₄) (prod_reindex _ _ _ _)) _) (isomorphic_trans
      (reindex_reindex _ _ _) (isomorphic_trans (isomorphic_reindex (isomorphic_reindex_symm h₁) _)
        (reindex_reindex _ _ _))))

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}
  {T Q P W : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G}

/-- Gluing the first factor of `Q` to a cotangent bundle gives `Q`. -/
theorem isReduction_cotangent_right (hμ : IsNormalizedIntegral μ) (hT : T.split.IsCotangent)
    (Q : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G) :
    IsReduction (prod Q T) (fun _ : Unit ↦ .inl (.inl ())) (fun _ ↦ .inr (.inl ()))
      (Sum.elim (fun _ ↦ .inr (.inr ())) fun _ ↦ .inl (.inr ())) Q := by
  have h := (isComposite_split_iff hμ).1 (HamiltonianAlgebra.isComposite_cotangent_right
    (Q.reindex (Equiv.sumComm _ _)).split T.split hT)
  rw [isReduction_reindex_right_iff, isReduction_congr (isomorphic_trans
    (prod_congr (isomorphic_refl _) (reindex_refl T)) (prod_reindex Q T _ _)),
    isReduction_reindex_iff] at h
  convert h using 1 <;> exact funext fun x ↦ by rcases x with _ | _ <;> rfl

/-- Gluing the second factor of `P` to a cotangent bundle gives `P`. -/
theorem isReduction_cotangent_left (hμ : IsNormalizedIntegral μ) (hT : T.split.IsCotangent)
    (P : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G) :
    IsReduction (prod T P) (fun _ : Unit ↦ .inl (.inr ())) (fun _ ↦ .inr (.inr ()))
      (Sum.elim (fun _ ↦ .inr (.inl ())) fun _ ↦ .inl (.inl ())) P := by
  have h := (isComposite_split_iff hμ).1 (HamiltonianAlgebra.isComposite_cotangent_left T.split hT
    (P.reindex (Equiv.sumComm _ _)).split)
  rw [isReduction_reindex_right_iff, isReduction_congr (isomorphic_trans
    (prod_congr (reindex_refl T) (isomorphic_refl _)) (prod_reindex T P _ _)),
    isReduction_reindex_iff] at h
  convert h using 1 <;> exact funext fun x ↦ by rcases x with _ | _ <;> rfl

/-- A gluing of `Q` and `P` along one factor of each, with a cotangent bundle beside each. -/
theorem isReduction_zigzag (hμ : IsNormalizedIntegral μ) (hT : T.split.IsCotangent)
    (hW : IsReduction (prod Q P) (fun _ : Unit ↦ .inl (.inr ())) (fun _ ↦ .inr (.inl ()))
      (Sum.elim (fun _ ↦ .inr (.inr ())) fun _ ↦ .inl (.inl ())) W) :
    IsReduction (prod (prod Q T) (prod T P))
      (Sum.elim (fun _ : Unit ↦ .inl (.inl (.inl ())))
        (Sum.elim (fun _ : Unit ↦ .inl (.inr (.inr ()))) fun _ : Unit ↦ .inl (.inl (.inr ()))))
      (Sum.elim (fun _ ↦ .inr (.inl (.inl ())))
        (Sum.elim (fun _ ↦ .inr (.inr (.inr ()))) fun _ ↦ .inr (.inr (.inl ()))))
      (Sum.elim (fun _ ↦ .inl (.inr (.inl ()))) fun _ ↦ .inr (.inl (.inr ()))) W := by
  have h₁ := (isReduction_cotangent_right hμ hT Q).prod_left (prod T P)
  have h₂ := isReduction_prod_right (isReduction_cotangent_left hμ hT P) Q
  have h₃ := h₁.stages hμ (by decide) (by decide) (h₂.stages hμ (by decide) (by decide) hW)
  rw [isReduction_congr (prod_exchange_middle Q T P), isReduction_reindex_iff]
  convert h₃ using 1 <;> exact funext fun x ↦ by rcases x with _ | _ | _ <;> rfl

end Reductions

section Values

open CategoryTheory BordismB BordismB.ClosedOrientedManifold HamiltonianAlgebra RightComodule
open FurtherTheory.GinzburgKazhdan FurtherNotions.Hamiltonian
open GarsideBaxter (MooreTachikawa.prod)
open GarsideBaxter.MooreTachikawa hiding prod

/-- The ends of a bordism from the empty manifold to two circles. -/
def twoOutgoing : Unit ⊕ Unit ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier ⊕
    ConnectedComponents (circle.sum circle).carrier :=
  haveI := isEmpty_components_empty 1
  twoCircles.trans (Equiv.emptySum _ _).symm

/-- The components of three circles: the first, the third, the second. -/
def zigzagCircles :
    Unit ⊕ (Unit ⊕ Unit) ≃ ConnectedComponents ((circle.sum circle).sum circle).carrier :=
  (((Equiv.refl Unit).sumCongr (Equiv.sumComm Unit Unit)).trans (Equiv.sumAssoc _ _ _).symm).trans
    ((twoCircles.sumCongr circleComponent).trans
      (ConnectedComponents.equivSum (circle.sum circle).carrier circle.carrier).symm)

variable {G : ComplexAlgebraicGroup}
  {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}

/-- The value of the sphere with two outgoing circles beside a cylinder. -/
theorem exists_prod_sphereOut (hZ : IsMonoidalAssignment Z False) :
    ∃ σ : (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) ≃
        ConnectedComponents ((ClosedOrientedManifold.empty 1).sum circle).carrier ⊕
          ConnectedComponents ((circle.sum circle).sum circle).carrier,
      (MooreTachikawa.prod ((Z sphereOut).reindex twoOutgoing)
        ((Z (𝟙 circle)).reindex cylinderEnds)).Isomorphic
          ((Z (Hom.tensor sphereOut (𝟙 circle))).reindex σ) ∧
      ⇑σ = Sum.elim
        (Sum.elim (fun _ ↦ .inr (componentsInl _ _ (twoCircles (.inl ()))))
          fun _ ↦ .inr (componentsInl _ _ (twoCircles (.inr ()))))
        (Sum.elim (fun _ ↦ .inl (componentsInr _ _ (circleComponent ())))
          fun _ ↦ .inr (componentsInr _ _ (circleComponent ()))) := by
  have hp := hZ.2.2.1 sphereOut (𝟙 circle)
  refine ⟨_, isomorphic_trans (prod_reindex _ _ _ _) (isomorphic_trans (isomorphic_reindex
    (prod_isomorphic_of_isProduct hp (isProduct_iff.1 hp).1) _) (reindex_reindex _ _ _)), ?_⟩
  exact funext fun x ↦ by rcases x with (_ | _) | (_ | _) <;> rfl

/-- The value of a cylinder beside the sphere with two incoming circles. -/
theorem exists_prod_twoIncoming (hZ : IsMonoidalAssignment Z False) :
    ∃ σ : (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) ≃
        ConnectedComponents ((circle.sum circle).sum circle).carrier ⊕
          ConnectedComponents (circle.sum (ClosedOrientedManifold.empty 1)).carrier,
      (MooreTachikawa.prod ((Z (𝟙 circle)).reindex cylinderEnds)
        ((Z twoIncoming).reindex tubeEnds)).Isomorphic
          ((Z (Hom.comp (Hom.ofDiffeo (sumAssoc circle circle circle)
            (preserves_sumAssoc circle circle circle))
              (Hom.tensor (𝟙 circle) twoIncoming))).reindex σ) ∧
      ⇑σ = Sum.elim
        (Sum.elim (fun _ ↦ .inl (componentsInl _ _ (twoCircles (.inl ()))))
          fun _ ↦ .inr (componentsInl _ _ (circleComponent ())))
        (Sum.elim (fun _ ↦ .inl (componentsInl _ _ (twoCircles (.inr ()))))
          fun _ ↦ .inl (componentsInr _ _ (circleComponent ()))) := by
  have hp := hZ.2.2.1 (𝟙 circle) twoIncoming
  have hr := isomorphic_reindex_symm (hZ.2.2.2.1 (sumAssoc circle circle circle)
    (preserves_sumAssoc circle circle circle) (Hom.tensor (𝟙 circle) twoIncoming))
  refine ⟨_, isomorphic_trans (prod_reindex _ _ _ _) (isomorphic_trans (isomorphic_reindex
    (isomorphic_trans (prod_isomorphic_of_isProduct hp (isProduct_iff.1 hp).1)
      (isomorphic_trans (isomorphic_reindex hr _) (reindex_reindex _ _ _))) _)
        (reindex_reindex _ _ _)), ?_⟩
  exact funext fun x ↦ by rcases x with (_ | _) | (_ | _) <;> rfl

variable [Algebra.Smooth ℂ G.functions] {μ : G.functions →ₗ[ℂ] ℂ}

/-- Gluing the values of the two spheres along one circle of each gives `T*G`. -/
theorem exists_isReduction_cylinder (hμ : IsNormalizedIntegral μ) (hZ : IsFieldTheory Z False) :
    ∃ T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G, T.split.IsCotangent ∧
      IsReduction (MooreTachikawa.prod ((Z sphereOut).reindex twoOutgoing)
          ((Z twoIncoming).reindex tubeEnds))
        (fun _ : Unit ↦ .inl (.inr ())) (fun _ ↦ .inr (.inl ()))
        (Sum.elim (fun _ ↦ .inr (.inr ())) fun _ ↦ .inl (.inl ())) T := by
  obtain ⟨T, hT⟩ := exists_isReduction (X := MooreTachikawa.prod
    ((Z sphereOut).reindex twoOutgoing) ((Z twoIncoming).reindex tubeEnds))
    (i := fun _ : Unit ↦ .inl (.inr ())) (j := fun _ ↦ .inr (.inl ()))
    (e := (Sum.elim (fun _ ↦ .inr (.inr ())) fun _ ↦ .inl (.inl ()) :
      Unit ⊕ Unit → (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit))) (by decide)
  refine ⟨T, ?_, hT⟩
  have : Finite (ConnectedComponents ((circle.sum circle).sum circle).carrier) :=
    .of_equiv _ zigzagCircles
  obtain ⟨σ, hL, hσ⟩ := exists_prod_sphereOut hZ.1
  obtain ⟨τ, hR, hτ⟩ := exists_prod_twoIncoming hZ.1
  have h₁ := isReduction_zigzag hμ (isCotangentValue_iff.1 hZ.1.1) hT
  rw [isReduction_congr (isomorphic_trans (prod_congr hL hR) (prod_reindex _ _ _ _)),
    isReduction_reindex_iff] at h₁
  have h₂ := (isComposite_split_iff hμ).1 ((isFieldTheory_iff.1 hZ).2
    (Hom.tensor sphereOut (𝟙 circle)) (Hom.comp (Hom.ofDiffeo (sumAssoc circle circle circle)
      (preserves_sumAssoc circle circle circle)) (Hom.tensor (𝟙 circle) twoIncoming)))
  obtain ⟨e, he₁, he₂, he⟩ := hZ.1.exists_cotangent_rightUnitor_inv
  have hr := hZ.1.2.2.2.1 (emptySum circle) (preserves_emptySum circle)
    (Hom.ofDiffeo (sumEmpty circle).symm (preserves_sumEmpty circle).diffeomorph_symm)
  set r := (componentsCongr (emptySum circle)).sumCongr
    (Equiv.refl (ConnectedComponents (circle.sum (ClosedOrientedManifold.empty 1)).carrier))
  have h₃ := (h₂.comp_equiv zigzagCircles).reindex (e.trans r.symm)
  refine isCotangent_split_of_isomorphic (isomorphic_trans ?_ (h₃.isomorphic ?_)) he
  · have h₄ := isomorphic_trans (isomorphic_reindex hr (e.trans r.symm)) (reindex_reindex _ _ _)
    rw [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl] at h₄
    exact Eq.mpr (congrArg (fun f ↦ ((Z (Hom.ofDiffeo (sumEmpty circle).symm
      (preserves_sumEmpty circle).diffeomorph_symm)).reindex e).Isomorphic
        ((Z f).reindex (e.trans r.symm))) sphereOut_comp_twoIncoming) (isomorphic_symm h₄)
  · convert h₁ using 1 <;> refine funext fun k ↦ ?_
    · rcases k with _ | _ | _ <;> refine Eq.trans ?_ (congrArg Sum.inl (congrFun hσ _)).symm <;> rfl
    · rcases k with _ | _ | _ <;> refine Eq.trans ?_ (congrArg Sum.inr (congrFun hτ _)).symm <;> rfl
    · rcases k with _ | _
      · refine Eq.trans ?_ (congrArg Sum.inl (congrFun hσ _)).symm
        exact congrArg (Sum.map Sum.inl Sum.inr ∘ r.symm) he₁
      · refine Eq.trans ?_ (congrArg Sum.inr (congrFun hτ _)).symm
        exact congrArg (Sum.map Sum.inl Sum.inr ∘ r.symm) he₂

/-- **The torus.**  A field theory sends the closed torus to the reduction of `T*G` by the diagonal
copy of `G`. -/
theorem exists_isReduction_closedTorus (hμ : IsNormalizedIntegral μ) (hZ : IsFieldTheory Z False) :
    ∃ T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G, T.split.IsCotangent ∧
      ∃ e, IsReduction T (fun _ : Unit ↦ .inr ()) (fun _ ↦ .inl ()) e (Z closedTorus) := by
  have := isEmpty_components_empty 1
  have : Finite (ConnectedComponents (circle.sum circle).carrier) := .of_equiv _ twoCircles
  obtain ⟨T, hT, h₁⟩ := exists_isReduction_cylinder hμ hZ
  let e : ConnectedComponents (ClosedOrientedManifold.empty 1).carrier ⊕
    ConnectedComponents (ClosedOrientedManifold.empty 1).carrier → Unit ⊕ Unit := isEmptyElim
  have he : Function.Injective
      (Sum.elim e (Sum.elim (fun _ : Unit ↦ .inr ()) fun _ : Unit ↦ .inl ())) :=
    (Function.injective_of_subsingleton e).sumElim (by decide) fun a ↦ isEmptyElim a
  obtain ⟨W, hW⟩ := exists_isReduction (X := T) he
  refine ⟨T, hT, e, hW.of_isomorphic ?_⟩
  have h₂ := h₁.stages hμ (by decide) he hW
  have hs := hZ.1.2.2.2.1 (sumComm circle circle) (preserves_sumComm circle circle) twoIncoming
  rw [sumComm_comp_twoIncoming] at hs
  rw [isReduction_congr (isomorphic_trans (prod_congr (isomorphic_refl _) (isomorphic_trans
    (isomorphic_reindex hs _) (reindex_reindex _ _ _))) (prod_reindex _ _ _ _)),
    isReduction_reindex_iff] at h₂
  refine h₂.isomorphic ?_
  convert ((isComposite_split_iff hμ).1
    ((isFieldTheory_iff.1 hZ).2 sphereOut twoIncoming)).comp_equiv
      ((Equiv.sumComm Unit Unit).trans twoCircles) using 1
  · exact funext fun k ↦ by rcases k with _ | _ <;> rfl
  · exact funext fun k ↦ by rcases k with _ | _ <;> rfl
  · exact Subsingleton.elim _ _

end Values

end FurtherNotions.HamiltonianTorus

end
