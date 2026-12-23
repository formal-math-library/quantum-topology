import Canon.AlgebraicTopology.StableHomotopy.AndersonDual
import Canon.Lemmas.StableHomotopy.CharacterSequence
import Canon.Lemmas.StableHomotopy.FiberLongExact
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive

/-!
# Classes of finite order into the shifts of `Iℤ(1)`

A class of maps into `Σᵈ Iℤ(1)` that is zero on `π_d` comes from a character of `π_{d-1}`; it has
finite order when every character has a positive power with a logarithm.

## Main statements

* `SequentialSpectrum.IsAndersonDual.isOfFinAddOrder_of_homotopyGroupMap_eq_one`: the criterion.
-/

universe u

open CategoryTheory

noncomputable section

namespace SequentialSpectrum

/-- Every character of the group has a positive power with a logarithm. -/
abbrev CharactersHaveLogarithms (A : Type*) [Group A] : Prop :=
  ∀ χ : A →* ℂˣ, ∃ k : ℕ, 0 < k ∧ ∃ ψ : A →* Multiplicative ℂ,
    ∀ a, Complex.exp (Multiplicative.toAdd (ψ a)) = (χ a : ℂ) ^ k

/-- The property passes along an isomorphism. -/
theorem CharactersHaveLogarithms.of_mulEquiv {A A' : Type*} [Group A] [Group A'] (e : A ≃* A')
    (h : CharactersHaveLogarithms A) : CharactersHaveLogarithms A' := fun χ => by
  obtain ⟨k, hk, ψ, hψ⟩ := h (χ.comp e.toMonoidHom)
  exact ⟨k, hk, ψ.comp e.symm.toMonoidHom, fun a => (hψ (e.symm a)).trans
    (congrArg (fun v => (χ v : ℂ) ^ k) (e.apply_symm_apply a))⟩

/-- The character of a multiple of a class is the power of its character. -/
theorem IsBrownComenetzDual.pullbackCharacter_nsmul {I : SequentialSpectrum.{u}}
    {ε : I.homotopyGroup 0 →* ℂˣ} (hI : I.IsBrownComenetzDual ε) {B : SequentialSpectrum.{u}}
    (k : ℕ) (f : HomotopyClasses B I) :
    pullbackCharacter ε (k • f) = pullbackCharacter ε f ^ k := by
  induction k with
  | zero =>
    have h := (hI B).2 0 0
    rw [add_zero] at h
    refine MonoidHom.ext fun z => ?_
    have hz := DFunLike.congr_fun h z
    rw [MonoidHom.mul_apply, left_eq_mul] at hz
    rw [zero_smul, MonoidHom.pow_apply, pow_zero, hz]
  | succ k ih =>
    rw [succ_nsmul, (hI B).2, ih]
    exact MonoidHom.ext fun z => (pow_succ (pullbackCharacter ε f z) k).symm

/-- A class into the fibre of the exponential that is zero on `π_0` has finite order when the
characters of `π_{-1}` of its source have powers with logarithms. -/
theorem isOfFinAddOrder_fiber_of_comp_eq_zero {H I B : SequentialSpectrum.{u}}
    {θ : H.homotopyGroup 0 →* Multiplicative ℂ} {ε : I.homotopyGroup 0 →* ℂˣ} {f : H ⟶ I}
    (hR : H.RepresentsCharacters θ) (hI : I.IsBrownComenetzDual ε)
    (hf : RepresentsExponential f θ ε) (ψ : HomotopyClasses B (fiber f))
    (hψ : ∀ b, ((hoHomotopyGroupCommGrp 0).map ψ).hom b = 1)
    (hB : CharactersHaveLogarithms (B.homotopyGroup (-1))) : IsOfFinAddOrder ψ := by
  have hzero : ψ ≫ toHomotopyCategory.map (fiberProj f) = 0 := by
    refine (hR B).1 (MonoidHom.ext fun b => congrArg θ ?_)
    refine Eq.trans ?_ (hoHomotopyGroupCommGrp_map_zero (toHomotopyCategory.obj B)
      (toHomotopyCategory.obj H) 0 b).symm
    exact (map_comp_hom_apply (F := hoHomotopyGroupCommGrp 0) ψ _ b).trans
      ((congrArg (Hom.homotopyGroupMap (fiberProj f) 0) (hψ b)).trans (map_one _))
  obtain ⟨ξ, rfl⟩ := (exists_connecting_eq_iff f B ψ).2 hzero
  obtain ⟨τ, -⟩ := exists_mulEquiv_suspension.{u} (-1) 0 (by norm_num)
  obtain ⟨k, hk, a, ha⟩ := hB.of_mulEquiv (τ B) (pullbackCharacter ε ξ)
  obtain ⟨η, hη⟩ := (hR B.suspension).2 a
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, hk, ?_⟩
  rw [← map_nsmul, connecting_eq_zero_iff]
  refine ⟨η, (hI B.suspension).1.1 ?_⟩
  rw [hI.pullbackCharacter_nsmul]
  refine MonoidHom.ext fun z => Units.ext ?_
  rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← ha z]
  refine (congrArg (fun v => (ε v : ℂ))
    (map_comp_hom_apply (F := hoHomotopyGroupCommGrp 0) η _ z)).trans ((hf _).trans ?_)
  exact congrArg (fun χ : B.suspension.homotopyGroup 0 →* Multiplicative ℂ =>
    Complex.exp (Multiplicative.toAdd (χ z))) hη

namespace IsAndersonDual

variable {J : SequentialSpectrum.{u}}

/-- A class into `Σᵈ Iℤ(1)` that is zero on `π_d` has finite order when the characters of
`π_{d-1}` of its source have powers with logarithms. -/
theorem isOfFinAddOrder_of_homotopyGroupMap_eq_one (hJ : J.IsAndersonDual 0) (d : ℕ) :
    ∀ (B : SequentialSpectrum.{u}) (u : HomotopyClasses B (suspension^[d] J)),
      (∀ b, ((hoHomotopyGroupCommGrp (d : ℤ)).map u).hom b = 1) →
      CharactersHaveLogarithms (B.homotopyGroup ((d : ℤ) - 1)) → IsOfFinAddOrder u := by
  induction d with
  | zero =>
    intro B u hu hB
    obtain ⟨H, I, θ, ε, f, -, hR, hI, hf, ⟨i⟩⟩ := hJ
    have hi : IsOfFinAddOrder (u ≫ i.hom) :=
      isOfFinAddOrder_fiber_of_comp_eq_zero hR hI hf (u ≫ i.hom) (fun b =>
        (map_comp_hom_apply (F := hoHomotopyGroupCommGrp 0) u i.hom b).trans
          ((congrArg _ (hu b)).trans (map_one _))) hB
    have h := (Preadditive.rightComp (toHomotopyCategory.obj B) i.inv).isOfFinAddOrder hi
    exact (show (u ≫ i.hom) ≫ i.inv = u from
      (Category.assoc u _ _).trans ((congrArg (u ≫ ·) i.hom_inv_id).trans (Category.comp_id u))) ▸ h
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    intro B u hu hB
    let T := loopAddEquiv B (suspension^[d] J)
    have h := ih B.loop (T u) (fun b => ?_) ?_
    · have h' := T.symm.toAddMonoidHom.isOfFinAddOrder h
      exact (T.symm_apply_apply u) ▸ h'
    · obtain ⟨z, rfl⟩ := (loopMulEquiv B d).surjective b
      refine (map_loopAddEquiv_loopMulEquiv (d : ℤ) u z).trans ?_
      exact (congrArg _ (hu z)).trans (map_one _)
    · have e : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 1 + 1 := by push_cast; ring
      rw [e] at hB
      exact hB.of_mulEquiv (loopMulEquiv B ((d : ℤ) - 1))

end IsAndersonDual

end SequentialSpectrum
