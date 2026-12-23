import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMapsInvertible

/-!
# Lifting cocones along maps which lift up to homotopy

A cylinder in the target of a map lifting up to invertible homotopy, starting invertibly homotopic
to the image of a diagram, lifts to a cylinder under that diagram up to invertible homotopy. So a
diagram in a quasicategory equivalent to a product has a cocone whose components are, up to
invertible homotopy, any given ones.

## Main results

* `SSet.exists_cylinder_of_homotopy`
* `SSet.exists_cylinder_of_pi`
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace SSet

variable {K X Y : SSet.{u}}

/-- A cylinder in the target lifts to one under a diagram whose image is invertibly homotopic to
its start. -/
theorem exists_cylinder_of_homotopy {f : X ⟶ Y} (hf : HasHomotopyLifts f) (D : K ⟶ X)
    {k' : K ⊗ Δ[1] ⟶ Y} {z' : Y _⦋0⦌} (hk' : ι₁ ≫ k' = const z')
    (μ : Homotopy (D ≫ f) (ι₀ ≫ k')) (hμ : μ.IsInvertible) :
    ∃ (k : K ⊗ Δ[1] ⟶ X) (z : X _⦋0⦌), ι₀ ≫ k = D ∧ ι₁ ≫ k = const z ∧
      ∃ (L : Homotopy (k ≫ f) k') (e : Edge (f.app _ z) z'), L.IsInvertible ∧
        IsEquivalenceEdge_o e ∧ ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm e.edge := by
  let E : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  let i : E ⟶ Δ[0] := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let none : ∀ Z : SSet.{u}, E ⟶ Z := fun Z ↦
    { app := fun m ↦ ↾fun x ↦ x.2.elim
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.2.elim }
  let none₂ : ∀ Z : SSet.{u}, ((K ⊗ E) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z := fun Z ↦
    fst _ _ ≫ fst _ _ ≫ snd _ _ ≫ none Z
  let H' : Homotopy (ι₀ ≫ k') (const z') := Homotopy.ofCylinder k' rfl hk'
  let η' := coconeSpace_o.ofHomotopy H'
  obtain ⟨φ, -, L₀, M₀, hL₀, hM₀, hM₁⟩ := coconeSpace_o.IsJoinedBy.exists_lift (μ := μ) hμ hf i
    (φ := none (coconeSpace_o D)) (ψ := yonedaEquiv.symm η')
    ⟨Homotopy.ofCylinder (fst _ _ ≫ none Y)
        (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.2.elim)
        (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.2.elim),
      Homotopy.ofCylinder (none₂ Y)
        (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.1.2.2.elim)
        (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.1.2.2.elim),
      fun x ↦ x.2.elim,
      SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.1.2.2.elim,
      SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.1.2.2.elim⟩
  let s : K ⟶ K ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  let z : X _⦋0⦌ := (φ ≫ coconeSpace_o.apex D).app _ pt
  have hφ : φ ≫ coconeSpace_o.apex D = yonedaEquiv.symm z :=
    (yonedaEquiv.symm_apply_apply _).symm
  have hz : (yonedaEquiv.symm η' ≫ coconeSpace_o.apex (ι₀ ≫ k')).app _ pt = z' :=
    congrArg (fun t ↦ (coconeSpace_o.apex (ι₀ ≫ k')).app _ t)
      ((yonedaEquiv_symm_app_objEquiv_symm η' (𝟙 _)).trans ((coconeSpace_o _).map_id_apply _ _))
  have hk₀ : ι₀ ≫ s ▷ Δ[1] ≫ coconeSpace_o.cylinderOf φ = D := by
    rw [ι₀_comp_assoc, coconeSpace_o.ι₀_cylinderOf, lift_fst_assoc, Category.id_comp]
  have hs : ∀ w : X _⦋0⦌, s ≫ snd _ _ ≫ yonedaEquiv.symm w = const w := fun w ↦ by
    rw [lift_snd_assoc, yonedaEquiv_symm_zero, comp_const]
  have hk₁ : ι₁ ≫ s ▷ Δ[1] ≫ coconeSpace_o.cylinderOf φ = const z := by
    rw [ι₁_comp_assoc, coconeSpace_o.ι₁_cylinderOf, hφ, hs]
  have hcyl : s ▷ Δ[1] ≫ coconeSpace_o.cylinderOf (yonedaEquiv.symm η') = k' := by
    refine (congrArg (s ▷ Δ[1] ≫ ·) (coconeSpace_o.cylinderOf_yonedaEquiv_symm η')).trans ?_
    show s ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ k' = k'
    rw [← comp_whiskerRight_assoc, lift_fst, id_whiskerRight, Category.id_comp]
  have hM : M₀.IsInvertible := by
    rintro ⟨y, e⟩
    rcases eq_or_eq_of_mem_boundary_one (m := op ⦋0⦌) (e := e)
      (by rw [boundary_obj_eq_univ 0 1]; trivial) with he | he
    · obtain rfl : e = ((ι₀ : K ⊗ Δ[0] ⟶ _).app _ y).2 := stdSimplex.ext _ _ fun i ↦ he i
      refine isEquivalenceEdge_of_edge_eq ?_ (hμ.precomp (fst K Δ[0]) y)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hM₀ _) _).symm.trans ?_
      exact congrArg (M₀.h.app (op ⦋1⦌))
        (Prod.ext (congrArg Edge.edge (Edge.map_id y (ι₀ : K ⊗ Δ[0] ⟶ _))) rfl)
    · obtain rfl : e = ((ι₁ : K ⊗ Δ[0] ⟶ _).app _ y).2 := stdSimplex.ext _ _ fun i ↦ he i
      refine isEquivalenceEdge_of_edge_eq ?_ (hL₀.precomp (snd K Δ[0]) y)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hM₁ _) _).symm.trans ?_
      exact congrArg (M₀.h.app (op ⦋1⦌))
        (Prod.ext (congrArg Edge.edge (Edge.map_id y (ι₁ : K ⊗ Δ[0] ⟶ _))) rfl)
  refine ⟨s ▷ Δ[1] ≫ coconeSpace_o.cylinderOf φ, z, hk₀, hk₁,
    Homotopy.ofCylinder ((s ▷ Δ[1]) ▷ Δ[1] ≫ M₀.h) ?_ ?_,
    Edge.ofEq (L₀.track pt) rfl hz, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, M₀.h₀, Category.assoc]
  · rw [ι₁_comp_assoc, M₀.h₁, hcyl]
  · exact fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hM.precomp (s ▷ Δ[1]) x)
  · exact isEquivalenceEdge_of_edge_eq (e := L₀.track pt) rfl (hL₀ pt)
  · let j : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
    have hj : ∀ W : SSet.{u}, ∀ g : W ⟶ Δ[0], g ▷ Δ[1] = snd W Δ[1] ≫ j := fun W g ↦
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id])
    have he : yonedaEquiv.symm (L₀.track pt).edge = j ≫ L₀.h := by
      refine yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
      refine congrArg (L₀.h.app (op ⦋1⦌)) (Prod.ext (stdSimplex.objEquiv.injective
        (SimplexCategory.isTerminalZero.hom_ext _ _)) ?_)
      exact stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
    show ι₁ ▷ Δ[1] ≫ (s ▷ Δ[1]) ▷ Δ[1] ≫ M₀.h = snd K Δ[1] ≫ yonedaEquiv.symm (L₀.track pt).edge
    rw [he, ← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc, hM₁,
      ← comp_whiskerRight_assoc, hj, Category.assoc]

/-- A diagram in a quasicategory equivalent to a product has a cocone whose components are sent
to colimits by every map sending given cylinders, invertibly homotopic at the start to those of
the diagram, to colimits. -/
theorem exists_cylinder_of_pi {ι : Type*} {P : ι → SSet.{u}} [HasProduct P] [Quasicategory X]
    [∀ i, Quasicategory (P i)] {e : X ⟶ ∏ᶜ P} (he : IsCategoricalEquivalence_o e) (D : K ⟶ X)
    (k' : ∀ i, K ⊗ Δ[1] ⟶ P i) (z' : ∀ i, (P i) _⦋0⦌) (hk' : ∀ i, ι₁ ≫ k' i = const (z' i))
    (μ : ∀ i, Homotopy (D ≫ e ≫ Pi.π P i) (ι₀ ≫ k' i)) (hμ : ∀ i, (μ i).IsInvertible) :
    ∃ (k : K ⊗ Δ[1] ⟶ X) (z : X _⦋0⦌), ι₀ ≫ k = D ∧ ι₁ ≫ k = const z ∧
      ∀ i {W : SSet.{u}} [Quasicategory W] (g : P i ⟶ W),
        IsColimitCylinder (k' i ≫ g) (g.app _ (z' i)) →
          IsColimitCylinder ((k ≫ e ≫ Pi.π P i) ≫ g) (g.app _ ((e ≫ Pi.π P i).app _ z)) := by
  have := quasicategory_pi (P := P)
  choose k₁ z₁ hk₀ hk₁ L E hL hE hLE using fun i ↦ exists_cylinder_of_homotopy
    (isCategoricalEquivalence_of_isIso (𝟙 (P i))).hasHomotopyLifts (D ≫ e ≫ Pi.π P i) (hk' i)
    (Homotopy.ofCylinder (μ i).h ((μ i).h₀.trans (Category.comp_id _).symm) (μ i).h₁)
    fun x ↦ isEquivalenceEdge_of_edge_eq rfl (hμ i x)
  let w : (∏ᶜ P : SSet.{u}) _⦋0⦌ := yonedaEquiv (Pi.lift fun i ↦ yonedaEquiv.symm (z₁ i))
  have hw : ∀ i, (Pi.π P i).app _ w = z₁ i := fun i ↦ by
    rw [← yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  have hK : ι₁ ≫ Pi.lift k₁ = const w := Pi.hom_ext _ _ fun i ↦ by
    rw [Category.assoc, Pi.lift_π, hk₁, const_comp, hw]
  have hD : D ≫ e = ι₀ ≫ Pi.lift k₁ := Pi.hom_ext _ _ fun i ↦ by
    rw [Category.assoc, Category.assoc, Pi.lift_π, hk₀]
  obtain ⟨k, z, hz₀, hz₁, L', E', hL', hE', hLE'⟩ := exists_cylinder_of_homotopy he.hasHomotopyLifts
    D hK (Homotopy.ofCylinder (Homotopy.constant (D ≫ e)).h (Homotopy.constant (D ≫ e)).h₀
      ((Homotopy.constant (D ≫ e)).h₁.trans hD))
    fun x ↦ isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant (D ≫ e)).track x) rfl
      (Homotopy.isInvertible_constant (D ≫ e) x)
  refine ⟨k, z, hz₀, hz₁, fun i W _ g hg ↦ ?_⟩
  have h₂ : IsColimitCylinder (k₁ i ≫ g) (g.app _ (z₁ i)) :=
    (IsColimitCylinder.iff_of_homotopy
      (Homotopy.ofCylinder ((L i).h ≫ g)
        ((L i).h₀_assoc g) ((L i).h₁_assoc g) : Homotopy ((k₁ i ≫ 𝟙 _) ≫ g) (k' i ≫ g))
      (fun x ↦ isEquivalenceEdge_of_edge_eq rfl ((hL i).postcomp g x)) ((E i).map g)
      ((hE i).map fun I ↦ I.map g) (by
        show ι₁ ▷ Δ[1] ≫ (L i).h ≫ g = _
        rw [reassoc_of% (hLE i), yonedaEquiv_symm_comp]
        rfl)).2 hg |> fun h ↦ by rw [Category.comp_id] at h; exact h
  refine (IsColimitCylinder.iff_of_homotopy
    (Homotopy.ofCylinder (L'.h ≫ Pi.π P i ≫ g)
      ((L'.h₀_assoc _).trans (by simp only [Category.assoc])) ((L'.h₁_assoc _).trans
        (by rw [Pi.lift_π_assoc])) :
      Homotopy ((k ≫ e ≫ Pi.π P i) ≫ g) (k₁ i ≫ g))
    (fun x ↦ isEquivalenceEdge_of_edge_eq (e := (L'.postcomp (Pi.π P i ≫ g)).track x) rfl
      (hL'.postcomp (Pi.π P i ≫ g) x))
    (Edge.ofEq ((E'.map (Pi.π P i)).map g) rfl (congrArg (g.app _) (hw i)))
    (isEquivalenceEdge_of_edge_eq (e := (E'.map (Pi.π P i)).map g) rfl
      ((hE'.map fun I ↦ I.map (Pi.π P i)).map fun I ↦ I.map g))
    ?_).2 h₂
  show ι₁ ▷ Δ[1] ≫ L'.h ≫ Pi.π P i ≫ g = _
  rw [reassoc_of% hLE', ← Category.assoc (yonedaEquiv.symm _), yonedaEquiv_symm_comp,
    yonedaEquiv_symm_comp]
  rfl

end SSet
