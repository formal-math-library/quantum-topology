import Canon.Lemmas.StableHomotopy.LoopSuspensionEquivalence

/-!
# Lifting homomorphisms of a homotopy group to classes of maps, and suspensions

Let `F` be a spectrum with a homomorphism `κ : π_k F → M` to an abelian group and let `T` be a
set of elements of `M`.  Say that `F` lifts the homomorphisms with values in `T` when, for every
spectrum `B`, every homomorphism `χ : π_k B → M` with values in `T` is `κ ∘ π_k g` for a
morphism `g : B ⟶ F` of the homotopy category.  This property passes to the suspension of `F`,
with `π_{k+1}`, and back from the suspension, along the suspension isomorphism
`π_k F ≃ π_{k+1} (F ∧ S¹)`.
-/

universe u

open CategoryTheory

noncomputable section

namespace SequentialSpectrum

variable {M : Type*} [CommGroup M] (T : Set M)

/-- If every homomorphism `π_k B → M` with values in `T` is `κ ∘ π_k g` for a morphism
`g : B ⟶ F` of the homotopy category, for every spectrum `B`, then every homomorphism
`π_{k+1} B → M` with values in `T` is `κ ∘ σ⁻¹ ∘ π_{k+1} g` for a morphism `g : B ⟶ F ∧ S¹`,
where `σ : π_k F ≃ π_{k+1} (F ∧ S¹)` is the suspension isomorphism. -/
theorem exists_comp_eq_suspension (F : SequentialSpectrum.{u}) (k : ℤ)
    (κ : F.homotopyGroup k →* M)
    (h : ∀ (B : SequentialSpectrum.{u}) (χ : B.homotopyGroup k →* M), (∀ b, χ b ∈ T) →
      ∃ g : HomotopyClasses B F, κ.comp ((hoHomotopyGroupCommGrp k).map g).hom = χ)
    (B : SequentialSpectrum.{u}) (χ : B.homotopyGroup (k + 1) →* M) (hχ : ∀ b, χ b ∈ T) :
    ∃ g : HomotopyClasses B F.suspension,
      (κ.comp (F.suspensionHomotopyGroupEquiv k).symm.toMonoidHom).comp
        ((hoHomotopyGroupCommGrp (k + 1)).map g).hom = χ := by
  have hc : IsIso (toHomotopyCategory.map B.loopCounit) :=
    weakEquivalences.Q_inverts _ B.weakEquivalences_loopCounit
  let c : toHomotopyCategory.obj B.loop.suspension ≅ toHomotopyCategory.obj B :=
    asIso (toHomotopyCategory.map B.loopCounit)
  -- the isomorphism `π_{k+1} B ≃ π_k (ΩB)`
  let ν : B.homotopyGroup (k + 1) ≃* B.loop.homotopyGroup k :=
    (MulEquiv.ofBijective ((hoHomotopyGroupCommGrp (k + 1)).map c.inv).hom
      ((ConcreteCategory.isIso_iff_bijective ((hoHomotopyGroupCommGrp (k + 1)).map c.inv)).1
        inferInstance)).trans (B.loop.suspensionHomotopyGroupEquiv k).symm
  obtain ⟨g, hg⟩ := h B.loop (χ.comp ν.symm.toMonoidHom) fun b => hχ _
  refine ⟨c.inv ≫ hoSuspension.map g, MonoidHom.ext fun z => ?_⟩
  have e₁ : ((hoHomotopyGroupCommGrp (k + 1)).map (c.inv ≫ hoSuspension.map g)).hom z =
      ((hoHomotopyGroupCommGrp (k + 1)).map (hoSuspension.map g)).hom
        (((hoHomotopyGroupCommGrp (k + 1)).map c.inv).hom z) :=
    congrArg (fun φ : (hoHomotopyGroupCommGrp (k + 1)).obj (toHomotopyCategory.obj B) ⟶
        (hoHomotopyGroupCommGrp (k + 1)).obj (toHomotopyCategory.obj F.suspension) => φ.hom z)
      ((hoHomotopyGroupCommGrp (k + 1)).map_comp c.inv (hoSuspension.map g))
  have e₂ : B.loop.suspensionHomotopyGroupEquiv k (ν z) =
      ((hoHomotopyGroupCommGrp (k + 1)).map c.inv).hom z :=
    (B.loop.suspensionHomotopyGroupEquiv k).apply_symm_apply _
  have e₃ : (F.suspensionHomotopyGroupEquiv k).symm
      (((hoHomotopyGroupCommGrp (k + 1)).map (c.inv ≫ hoSuspension.map g)).hom z) =
        ((hoHomotopyGroupCommGrp k).map g).hom (ν z) :=
    (MulEquiv.symm_apply_eq _).2 (e₁.trans ((congrArg _ e₂.symm).trans
      (hoHomotopyGroupCommGrp_map_hoSuspension k g (ν z))))
  have e₄ := congrArg (fun ψ : B.loop.homotopyGroup k →* M => ψ (ν z)) hg
  exact (congrArg κ e₃).trans (e₄.trans (congrArg χ (ν.symm_apply_apply z)))

/-- If every homomorphism `π_{k+1} B → M` with values in `T` is `κ ∘ π_{k+1} g` for a morphism
`g : B ⟶ F ∧ S¹` of the homotopy category, for every spectrum `B`, then every homomorphism
`π_k B → M` with values in `T` is `κ ∘ σ ∘ π_k g` for a morphism `g : B ⟶ F`, where
`σ : π_k F ≃ π_{k+1} (F ∧ S¹)` is the suspension isomorphism. -/
theorem exists_comp_eq_of_suspension (F : SequentialSpectrum.{u}) (k : ℤ)
    (κ : F.suspension.homotopyGroup (k + 1) →* M)
    (h : ∀ (B : SequentialSpectrum.{u}) (χ : B.homotopyGroup (k + 1) →* M), (∀ b, χ b ∈ T) →
      ∃ g : HomotopyClasses B F.suspension,
        κ.comp ((hoHomotopyGroupCommGrp (k + 1)).map g).hom = χ)
    (B : SequentialSpectrum.{u}) (χ : B.homotopyGroup k →* M) (hχ : ∀ b, χ b ∈ T) :
    ∃ g : HomotopyClasses B F,
      (κ.comp (F.suspensionHomotopyGroupEquiv k).toMonoidHom).comp
        ((hoHomotopyGroupCommGrp k).map g).hom = χ := by
  obtain ⟨g', hg'⟩ := h B.suspension
    (χ.comp (B.suspensionHomotopyGroupEquiv k).symm.toMonoidHom) fun b => hχ _
  obtain ⟨g, rfl⟩ := hoSuspension.map_surjective
    (X := toHomotopyCategory.obj B) (Y := toHomotopyCategory.obj F) g'
  refine ⟨g, MonoidHom.ext fun b => ?_⟩
  have e₁ := congrArg (fun ψ : B.suspension.homotopyGroup (k + 1) →* M =>
    ψ (B.suspensionHomotopyGroupEquiv k b)) hg'
  exact (congrArg κ (hoHomotopyGroupCommGrp_map_hoSuspension k g b).symm).trans
    (e₁.trans (congrArg χ ((B.suspensionHomotopyGroupEquiv k).symm_apply_apply b)))

end SequentialSpectrum
