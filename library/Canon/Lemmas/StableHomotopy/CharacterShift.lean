import Canon.Lemmas.StableHomotopy.LoopSuspensionEquivalence

/-!
# Spectra that represent characters of a homotopy group, and their suspensions

Let `I` be a spectrum with a homomorphism `ε : π_k I → A` to an abelian group such that, for
every spectrum `B`, the map `f ↦ ε ∘ π_k f` is a bijection from the morphisms `B ⟶ I` of the
homotopy category onto `Hom (π_k B, A)`.  Then the suspension of `I`, with the homomorphism
`π_{k+1} (I ∧ S¹) ≃ π_k I → A`, has the same property for `π_{k+1}`.  By induction the `n`-fold
suspension represents the characters of `π_{k+n}`.
-/

universe u

open CategoryTheory

noncomputable section

namespace SequentialSpectrum

variable {A : Type*} [CommGroup A]

/-- If `f ↦ ε ∘ π_k f` is a bijection `[B, I] → Hom (π_k B, A)` for every spectrum `B`, then
`f ↦ ε ∘ σ⁻¹ ∘ π_{k+1} f` is a bijection `[B, I ∧ S¹] → Hom (π_{k+1} B, A)` for every spectrum
`B`, where `σ : π_k I ≃ π_{k+1} (I ∧ S¹)` is the suspension isomorphism. -/
theorem bijective_character_suspension (I : SequentialSpectrum.{u}) (k : ℤ)
    (ε : I.homotopyGroup k →* A)
    (h : ∀ B : SequentialSpectrum.{u}, Function.Bijective fun f : HomotopyClasses B I =>
      ε.comp ((hoHomotopyGroupCommGrp k).map f).hom)
    (B : SequentialSpectrum.{u}) :
    Function.Bijective fun f : HomotopyClasses B I.suspension =>
      (ε.comp (I.suspensionHomotopyGroupEquiv k).symm.toMonoidHom).comp
        ((hoHomotopyGroupCommGrp (k + 1)).map f).hom := by
  have hc : IsIso (toHomotopyCategory.map B.loopCounit) :=
    weakEquivalences.Q_inverts _ B.weakEquivalences_loopCounit
  let c : toHomotopyCategory.obj B.loop.suspension ≅ toHomotopyCategory.obj B :=
    asIso (toHomotopyCategory.map B.loopCounit)
  -- the bijection `[ΩB, I] → [B, I ∧ S¹]`
  let Ψ : HomotopyClasses B.loop I → HomotopyClasses B I.suspension := fun g =>
    c.inv ≫ hoSuspension.map g
  have hΨ : Function.Bijective Ψ :=
    (Iso.homFromEquiv (Z := toHomotopyCategory.obj I.suspension) c).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful hoSuspension).map_bijective
        (toHomotopyCategory.obj B.loop) (toHomotopyCategory.obj I))
  -- the isomorphism `π_{k+1} B ≃ π_k (ΩB)`
  let ν : B.homotopyGroup (k + 1) ≃* B.loop.homotopyGroup k :=
    (MulEquiv.ofBijective ((hoHomotopyGroupCommGrp (k + 1)).map c.inv).hom
      ((ConcreteCategory.isIso_iff_bijective ((hoHomotopyGroupCommGrp (k + 1)).map c.inv)).1
        inferInstance)).trans (B.loop.suspensionHomotopyGroupEquiv k).symm
  let C : (B.loop.homotopyGroup k →* A) → (B.homotopyGroup (k + 1) →* A) := fun χ =>
    χ.comp ν.toMonoidHom
  have hC : Function.Bijective C :=
    Function.bijective_iff_has_inverse.2 ⟨fun χ => χ.comp ν.symm.toMonoidHom,
      fun χ => MonoidHom.ext fun z => congrArg χ (ν.apply_symm_apply z),
      fun χ => MonoidHom.ext fun z => congrArg χ (ν.symm_apply_apply z)⟩
  refine (Function.Bijective.of_comp_iff _ hΨ).1 ?_
  have key : (fun f : HomotopyClasses B I.suspension =>
      (ε.comp (I.suspensionHomotopyGroupEquiv k).symm.toMonoidHom).comp
        ((hoHomotopyGroupCommGrp (k + 1)).map f).hom) ∘ Ψ =
      C ∘ fun g : HomotopyClasses B.loop I => ε.comp ((hoHomotopyGroupCommGrp k).map g).hom := by
    funext g
    refine MonoidHom.ext fun z => congrArg ε ?_
    change (I.suspensionHomotopyGroupEquiv k).symm
      (((hoHomotopyGroupCommGrp (k + 1)).map (c.inv ≫ hoSuspension.map g)).hom z) =
        ((hoHomotopyGroupCommGrp k).map g).hom (ν z)
    refine (MulEquiv.symm_apply_eq _).2 ?_
    have e₁ : ((hoHomotopyGroupCommGrp (k + 1)).map (c.inv ≫ hoSuspension.map g)).hom z =
        ((hoHomotopyGroupCommGrp (k + 1)).map (hoSuspension.map g)).hom
          (((hoHomotopyGroupCommGrp (k + 1)).map c.inv).hom z) :=
      congrArg (fun φ : (hoHomotopyGroupCommGrp (k + 1)).obj (toHomotopyCategory.obj B) ⟶
          (hoHomotopyGroupCommGrp (k + 1)).obj (toHomotopyCategory.obj I.suspension) => φ.hom z)
        ((hoHomotopyGroupCommGrp (k + 1)).map_comp c.inv (hoSuspension.map g))
    have e₂ : B.loop.suspensionHomotopyGroupEquiv k (ν z) =
        ((hoHomotopyGroupCommGrp (k + 1)).map c.inv).hom z :=
      (B.loop.suspensionHomotopyGroupEquiv k).apply_symm_apply _
    exact e₁.trans ((congrArg _ e₂.symm).trans
      (hoHomotopyGroupCommGrp_map_hoSuspension k g (ν z)))
  rw [key]
  exact hC.comp (h B.loop)

/-- If `f ↦ ε ∘ π_k f` is a bijection `[B, I] → Hom (π_k B, A)` for every spectrum `B`, then the
`n`-fold suspension of `I` has a homomorphism `ε' : π_{k+n} (Σ^n I) → A` such that
`f ↦ ε' ∘ π_{k+n} f` is a bijection `[B, Σ^n I] → Hom (π_{k+n} B, A)` for every spectrum `B`. -/
theorem exists_bijective_character_iterate_suspension (n : ℕ) :
    ∀ (I : SequentialSpectrum.{u}) (k : ℤ) (ε : I.homotopyGroup k →* A),
      (∀ B : SequentialSpectrum.{u}, Function.Bijective fun f : HomotopyClasses B I =>
        ε.comp ((hoHomotopyGroupCommGrp k).map f).hom) →
      ∀ m : ℤ, m = k + n → ∃ ε' : (suspension^[n] I).homotopyGroup m →* A,
        ∀ B : SequentialSpectrum.{u},
          Function.Bijective fun f : HomotopyClasses B (suspension^[n] I) =>
            ε'.comp ((hoHomotopyGroupCommGrp m).map f).hom := by
  induction n with
  | zero =>
    intro I k ε h m hm
    obtain rfl : m = k := by rw [hm, Nat.cast_zero, add_zero]
    exact ⟨ε, h⟩
  | succ n ih =>
    intro I k ε h m hm
    exact ih I.suspension (k + 1) _ (bijective_character_suspension I k ε h) m
      (by rw [hm, Nat.cast_succ]; ring)

end SequentialSpectrum
