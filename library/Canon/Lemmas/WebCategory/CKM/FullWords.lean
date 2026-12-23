/-
A functor from the spider of SL_n webs that reads powers of 1⁺ as words is full.
-/
import Canon.Hopf.FDRep
import Canon.Lemmas.QuantumSchurWeyl.Intertwiner
import Canon.Lemmas.WebCategory.CKM.Full
import Canon.Lemmas.WebCategory.CKM.ModelAction

/-!
# Fullness from the action on words

Let `F` be a linear monoidal functor from the spider to representations of an algebra, with
identifications of its values on powers of `1⁺` with the words of letters.  If webs act there by
their operators on words and the algebra has elements that act as the torus ratios and as the
raising and lowering operators, then `F` is full.

* `Skein.CKM.exists_strandsOp_eq`: an intertwiner on words is the operator of a web.
* `Skein.CKM.full_of_words`: fullness.
-/

universe u w

open CategoryTheory MonoidalCategory Skein Skein.PlanarWebSignature Skein.PlanarWebCategory
open QuantumGroup QuantumSchurWeyl HeckeAlgebraB

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [Field K] (v : Kˣ) (hn : 1 < n) (hv : ∀ i : ℤ, v ^ i = 1 → i = 0)

include hv in
/-- The parameter is no root of unity. -/
theorem pow_ne_one_of_zpow (k : ℕ) (hk : 0 < k) : (v : K) ^ k ≠ 1 := fun h =>
  hk.ne' (Int.ofNat_eq_zero.1 (hv k (Units.ext (by rw [zpow_natCast, Units.val_pow_eq_pow_val, h,
    Units.val_one]))))

variable (hq : ∀ j : ℕ, IsSMulRegular K (qInt v ((j : ℤ) + 1)))

include hv in
/-- A map on words that commutes with the torus ratios and with the raising and lowering operators
is the operator of a web. -/
theorem exists_strandsOp_eq {m : ℕ} (X : Module.End K ((Fin m → Fin n) →₀ K))
    (hK : ∀ a b : Fin n, (b : ℕ) = a + 1 →
      Commute X (diagonal fun g => (v : K) ^ ((letterCount g a : ℤ) - letterCount g b)))
    (hE : ∀ a b : Fin n, (b : ℕ) = a + 1 → Commute X (raise (v : K) a b))
    (hF : ∀ a b : Fin n, (b : ℕ) = a + 1 → Commute X (lower (v : K) a b)) :
    ∃ f, strandsOp v hn hq m m f = wordStates K ∘ₗ X := by
  obtain ⟨x, rfl⟩ := exists_rep_eq_of_commute v.ne_zero (pow_ne_one_of_zpow v hv)
    self_mul_self_eq_sq X hK hE hF
  exact ⟨_, strandsOp_action x⟩

variable {A : Type w} [Ring A] [Algebra K A] [MonoidalCategory (Hopf.FDRep K A)]
  [MonoidalPreadditive (Hopf.FDRep K A)] [MonoidalLinear K (Hopf.FDRep K A)]
  (F : Spider n v ⥤ Hopf.FDRep K A) [F.Additive] [F.Linear K] [F.Monoidal]

include hv in
/-- A functor that reads powers of `1⁺` as words, webs as their operators and the generators of
the algebra as the generators of quantum `sl_n` is full. -/
theorem full_of_words
    (e : ∀ a, (F.obj (⟨ones hn a⟩ : Spider n v)).V ≃ₗ[K] ((Fin a → Fin n) →₀ K))
    (he : ∀ a (f : (⟨ones hn a⟩ : Spider n v) ⟶ ⟨ones hn a⟩)
      (w : (F.obj (⟨ones hn a⟩ : Spider n v)).V),
      wordStates K (e a ((F.map f).1 w)) = strandsOp v hn hq a a f (e a w))
    (actK actE actF : ∀ a b : Fin n, (b : ℕ) = a + 1 → A)
    (hK : ∀ a b hab m w, e m ((F.obj ⟨ones hn m⟩).ρ (actK a b hab) w) =
      diagonal (fun g => (v : K) ^ ((letterCount g a : ℤ) - letterCount g b)) (e m w))
    (hE : ∀ a b hab m w, e m ((F.obj ⟨ones hn m⟩).ρ (actE a b hab) w) =
      raise (v : K) a b (e m w))
    (hF : ∀ a b hab m w, e m ((F.obj ⟨ones hn m⟩).ρ (actF a b hab) w) =
      lower (v : K) a b (e m w)) :
    F.Full := by
  have key : ∀ {i j : ℕ} (g : F.obj (⟨ones hn i⟩ : Spider n v) ⟶ F.obj ⟨ones hn j⟩) (x : A)
      (P : Module.End K ((Fin i → Fin n) →₀ K)) (Q : Module.End K ((Fin j → Fin n) →₀ K)),
      (∀ w, e i ((F.obj ⟨ones hn i⟩).ρ x w) = P (e i w)) →
      (∀ w, e j ((F.obj ⟨ones hn j⟩).ρ x w) = Q (e j w)) →
      ((e j).toLinearMap ∘ₗ g.1 ∘ₗ (e i).symm.toLinearMap) ∘ₗ P =
        Q ∘ₗ ((e j).toLinearMap ∘ₗ g.1 ∘ₗ (e i).symm.toLinearMap) := by
    intro i j g x P Q hP hQ
    refine LinearMap.ext fun w => ?_
    obtain ⟨w, rfl⟩ := (e i).surjective w
    have h := LinearMap.congr_fun (g.2 x) w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h ⊢
    rw [← hP, LinearEquiv.symm_apply_apply, ← hQ]
    exact congrArg _ h
  refine full_of_ones v hn hv F (fun m g => ?_) (fun i j hij g => ?_)
  · obtain ⟨f, hf⟩ := exists_strandsOp_eq v hn hv hq
      ((e m).toLinearMap ∘ₗ g.1 ∘ₗ (e m).symm.toLinearMap)
      (fun a b hab => key g (actK a b hab) _ _ (hK a b hab m) (hK a b hab m))
      (fun a b hab => key g (actE a b hab) _ _ (hE a b hab m) (hE a b hab m))
      (fun a b hab => key g (actF a b hab) _ _ (hF a b hab m) (hF a b hab m))
    refine ⟨f, Hopf.FDRep.hom_ext (LinearMap.ext fun w => (e m).injective ?_)⟩
    refine wordStates_injective ?_
    refine (he m f w).trans ?_
    rw [hf]
    simp
  · refine Hopf.FDRep.hom_ext (LinearMap.ext fun w => (e j).injective ?_)
    have h0 : (e j).toLinearMap ∘ₗ g.1 ∘ₗ (e i).symm.toLinearMap = 0 :=
      eq_zero_of_commute_torus v.ne_zero (pow_ne_one_of_zpow v hv) (by omega) hij _
        (fun a b hab => key g (actK a b hab) _ _ (hK a b hab i) (hK a b hab j))
    have := LinearMap.congr_fun h0 (e i w)
    simpa [Hopf.FDRep.zero_val] using this

end Skein.CKM
