/-
The form of the first cohomology modulo two of a closed surface, from lifts to the Heisenberg
group, and its invariance under homeomorphisms.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.GroupTheory.HeisenbergTwo
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Topology.CirclePower
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The cup form modulo two of a closed surface

For a closed surface of genus `g` the classes of maps to the circle modulo two form a vector
space of dimension `2 g` over `ZMod 2`.  It carries a non-degenerate alternating form: the form
vanishes on two classes exactly when the pair of their parities on loops lifts to the Heisenberg
group of order eight.  This condition is invariant under homeomorphisms, so the form is.

## Main definitions and results

* `Bruschlinsky.pullbackModTwo`, `Bruschlinsky.degreeModTwo`: pull back and degree modulo two.
* `Surface.exists_parityForm`: the invariant form.
-/

noncomputable section

namespace Bruschlinsky

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map induced on the classes modulo two by a continuous map. -/
def pullbackModTwo (f : C(X, Y)) : ModN (H1 Y) 2 →ₗ[ZMod 2] ModN (H1 X) 2 :=
  (Submodule.mapQ _ _ (pullback f) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨pullback f a, by simp⟩)).toAddMonoidHom.toZModLinearMap 2

/-- The pullback modulo two of the class of a map. -/
@[simp]
theorem pullbackModTwo_mkQ (f : C(X, Y)) (a : H1 Y) :
    pullbackModTwo f (ModN.mkQ 2 a) = ModN.mkQ 2 (pullback f a) := rfl

/-- The degree along a circle modulo two, on the classes modulo two. -/
def degreeModTwo (γ : C(Circle, X)) : ModN (H1 X) 2 →ₗ[ZMod 2] ZMod 2 :=
  ModN.liftEquiv'.symm ⟨(Int.castAddHom (ZMod 2)).comp (degree γ).toAddMonoidHom,
    fun a => by rw [nsmul_eq_mul]; simp [CharTwo.two_eq_zero]⟩

/-- The degree modulo two of the class of a map. -/
@[simp]
theorem degreeModTwo_mkQ (γ : C(Circle, X)) (a : H1 X) :
    degreeModTwo γ (ModN.mkQ 2 a) = (degree γ a : ZMod 2) := rfl

/-- The parity of the winding number of a map to the circle along loops at a point. -/
def parity (x : X) (u : C(X, Circle)) : FundamentalGroup X x →* Multiplicative (ZMod 2) :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp (loopDegree x u)

/-- The parities of two maps to the circle lift to the Heisenberg group at every point. -/
def ParityLifts (u v : C(X, Circle)) : Prop :=
  ∀ x : X, HeisenbergTwo.Lifts (fun γ => Multiplicative.toAdd (parity x u γ))
    fun γ => Multiplicative.toAdd (parity x v γ)

/-- The parity of a composite is read along the image loop. -/
theorem parity_comp (f : C(X, Y)) (u : C(Y, Circle)) (x : X) (γ : FundamentalGroup X x) :
    parity x (u.comp f) γ = parity (f x) u (FundamentalGroup.map f x γ) := by
  have h : loopDegree x (u.comp f) γ = loopDegree (f x) u (FundamentalGroup.map f x γ) := by
    rw [loopDegree_apply, loopDegree_apply, FundamentalGroup.map_comp_apply]
    rfl
  simp only [parity, MonoidHom.comp_apply, h]

/-- The parity does not change along a path. -/
theorem parity_mulEquivOfPath {x y : X} (p : Path x y) (u : C(X, Circle))
    (γ : FundamentalGroup X x) :
    parity y u (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ) = parity x u γ := by
  have h : loopDegree y u (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ) =
      loopDegree x u γ := by
    rw [loopDegree_apply, loopDegree_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      Circle.fundamentalGroupEquiv_mulEquivOfPath]
  simp only [parity, MonoidHom.comp_apply, h]

/-- Lifting pulls back along a continuous map. -/
theorem ParityLifts.comp {u v : C(Y, Circle)} (h : ParityLifts u v) (f : C(X, Y)) :
    ParityLifts (u.comp f) (v.comp f) := fun x => by
  simpa only [parity_comp] using (h (f x)).comp (FundamentalGroup.map f x)

/-- On a path-connected space lifting at one point is lifting at all of them. -/
theorem parityLifts_iff [PathConnectedSpace X] (x₀ : X) (u v : C(X, Circle)) :
    ParityLifts u v ↔ HeisenbergTwo.Lifts (fun γ => Multiplicative.toAdd (parity x₀ u γ))
      fun γ => Multiplicative.toAdd (parity x₀ v γ) := by
  refine ⟨fun h => h x₀, fun h x => ?_⟩
  have p : Path x x₀ := PathConnectedSpace.somePath x x₀
  simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulEquiv.coe_toMonoidHom,
    parity_mulEquivOfPath] using
    h.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom

end Bruschlinsky

namespace Surface

open Bruschlinsky

variable {S : Type*} [TopologicalSpace S]

/-- The parities of the classes modulo two on `2 g` loops generating the fundamental group are a
system of coordinates, and the parities of two maps lift exactly when the standard alternating
sum of their coordinates vanishes. -/
theorem IsOfType.exists_parityCoordinates {g : ℕ} (hS : IsOfType S g 0 0) :
    ∃ P : ModN (H1 S) 2 ≃ₗ[ZMod 2] (Fin g ⊕ Fin g → ZMod 2), ∀ u v : C(S, Circle),
      ParityLifts u v ↔ ∑ i : Fin g,
        (P (ModN.mkQ 2 (cls u)) (.inl i) * P (ModN.mkQ 2 (cls v)) (.inr i) +
          P (ModN.mkQ 2 (cls v)) (.inl i) * P (ModN.mkQ 2 (cls u)) (.inr i)) = 0 := by
  classical
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  obtain ⟨D, pts, -, -, -, hpts, ⟨h₀⟩⟩ := id hS
  obtain rfl : pts = ∅ := Finset.card_eq_zero.1 hpts
  have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = Set.univ := by simp
  let h : S ≃ₜ standard g :=
    h₀.trans ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ (standard g)))
  obtain ⟨x₀⟩ : Nonempty S := PathConnectedSpace.nonempty
  obtain ⟨e₀⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (h x₀)
  let e : FundamentalGroup S x₀ ≃* PresentedGroup {surfaceRelator g} :=
    (MulEquiv.ofBijective (FundamentalGroup.map (h : C(S, standard g)) x₀)
      (FundamentalGroup.map_homeomorph_bijective h x₀)).trans e₀
  let lp : Fin g ⊕ Fin g → FundamentalGroup S x₀ := fun s => e.symm (.of s)
  have hdet : ∀ {M : Type} [CommGroup M] (φ : FundamentalGroup S x₀ →* M),
      (∀ s, φ (lp s) = 1) → φ = 1 := by
    intro M _ φ hφ
    have h1 : φ.comp e.symm.toMonoidHom = 1 := PresentedGroup.ext fun s => hφ s
    exact MonoidHom.ext fun γ => by simpa using DFunLike.congr_fun h1 (e γ)
  -- the winding numbers along the generators detect the classes
  let L : H1 S →ₗ[ℤ] (Fin g ⊕ Fin g → ℤ) :=
    (AddMonoidHom.pi fun s => AddMonoidHom.flip (loopPairing x₀)
      (Additive.ofMul (Abelianization.of (lp s)))).toIntLinearMap
  have hLu : ∀ u s, L (cls u) s = Multiplicative.toAdd (loopDegree x₀ u (lp s)) :=
    fun _ _ => rfl
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨u, rfl⟩ := cls_surjective a
    refine cls_eq_zero_iff.2 (isNull_of_loopDegree_eq_one x₀ (hdet _ fun s => ?_))
    exact Multiplicative.toAdd.injective ((hLu u s).symm.trans (congrFun ha s))
  have : Module.Finite ℤ (H1 S) := Module.Finite.of_injective L hL
  have : Module.IsTorsionFree ℤ (H1 S) :=
    hL.moduleIsTorsionFree L (map_smul L)
  have : Module.Free ℤ (H1 S) := Module.free_of_finite_type_torsion_free'
  have hcard : Nat.card (ModN (H1 S) 2) = 2 ^ (2 * g) := by
    rw [ModN.natCard_eq, hS.finrank_H1.2.2 rfl]
  -- the parities along the generators
  let Q : ModN (H1 S) 2 →ₗ[ZMod 2] (Fin g ⊕ Fin g → ZMod 2) :=
    ModN.liftEquiv'.symm ⟨(AddMonoidHom.compLeft (Int.castAddHom (ZMod 2)) _).comp
      L.toAddMonoidHom, fun a => by ext s; simp [CharTwo.two_eq_zero]⟩
  have hQu : ∀ u s, Q (ModN.mkQ 2 (cls u)) s =
      Multiplicative.toAdd (parity x₀ u (lp s)) := fun _ _ => rfl
  have hQ : Function.Injective Q := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨u, rfl⟩ := cls_surjective b
    have hpar : parity x₀ u = 1 :=
      hdet _ fun s => Multiplicative.toAdd.injective ((hQu u s).symm.trans (congrFun ha s))
    obtain ⟨w, hw⟩ := Circle.exists_zpow_eq_of_fundamentalGroupEquiv_map u x₀ two_pos fun γ => by
      have h0 : ((Multiplicative.toAdd (loopDegree x₀ u γ) : ℤ) : ZMod 2) = 0 :=
        congrArg Multiplicative.toAdd (DFunLike.congr_fun hpar γ)
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0
      refine ⟨Multiplicative.ofAdd k, Multiplicative.toAdd.injective ?_⟩
      rw [toAdd_zpow, ← loopDegree_apply, hk]
      rfl
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨cls w, ?_⟩
    have hu : u = w ^ (2 : ℤ) := ContinuousMap.ext fun x => (hw x).symm
    rw [hu, cls_zsmul]
    rfl
  have hbij : Function.Bijective Q := by
    refine (Nat.bijective_iff_injective_and_card Q).2 ⟨hQ, ?_⟩
    rw [hcard, Nat.card_fun, Nat.card_zmod, Nat.card_sum, Nat.card_fin, two_mul]
  refine ⟨LinearEquiv.ofBijective Q hbij, fun u v => ?_⟩
  rw [parityLifts_iff x₀, HeisenbergTwo.lifts_iff_sum_eq_zero rfl e]
  simp only [LinearEquiv.ofBijective_apply, hQu]
  rfl

/-- **The cup form modulo two.**  The classes of maps to the circle of a closed surface of genus
`g`, modulo two, form a space of dimension `2 g` with a non-degenerate alternating form which
every homeomorphism of the surface keeps. -/
theorem IsOfType.exists_parityForm {g : ℕ} (hS : IsOfType S g 0 0) :
    ∃ B : LinearMap.BilinForm (ZMod 2) (ModN (H1 S) 2),
      B.IsAlt ∧ (∀ a, (∀ b, B a b = 0) → a = 0) ∧
      FiniteDimensional (ZMod 2) (ModN (H1 S) 2) ∧
      Module.finrank (ZMod 2) (ModN (H1 S) 2) = 2 * g ∧
      ∀ (h : S ≃ₜ S) a b, B (pullbackModTwo (h : C(S, S)) a) (pullbackModTwo (h : C(S, S)) b) =
        B a b := by
  obtain ⟨P, hP⟩ := hS.exists_parityCoordinates
  let ω : LinearMap.BilinForm (ZMod 2) (Fin g ⊕ Fin g → ZMod 2) :=
    LinearMap.mk₂ (ZMod 2) (fun a b => ∑ i, (a (.inl i) * b (.inr i) + b (.inl i) * a (.inr i)))
      (fun a a' b => by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; congr! 1; ring)
      (fun c a b => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr! 1; ring)
      (fun a b b' => by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; congr! 1; ring)
      (fun c a b => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr! 1; ring)
  let B : LinearMap.BilinForm (ZMod 2) (ModN (H1 S) 2) :=
    ω.compl₁₂ P.toLinearMap P.toLinearMap
  have hB : ∀ u v : C(S, Circle),
      B (ModN.mkQ 2 (cls u)) (ModN.mkQ 2 (cls v)) = 0 ↔ ParityLifts u v :=
    fun u v => (hP u v).symm
  refine ⟨B, fun a => ?_, fun a ha => ?_, Module.Finite.equiv P.symm, ?_, fun h a b => ?_⟩
  · change ω (P a) (P a) = 0
    simp [ω, CharTwo.add_self_eq_zero]
  · refine P.injective (funext fun s => ?_)
    have h1 : ∀ w, ω (P a) w = 0 := fun w => by simpa [B] using ha (P.symm w)
    rw [map_zero]
    rcases s with i | i
    · simpa [ω, Pi.single_apply] using h1 (Pi.single (.inr i) 1)
    · simpa [ω, Pi.single_apply] using h1 (Pi.single (.inl i) 1)
  · rw [P.finrank_eq, Module.finrank_pi]
    simp [two_mul]
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨u, rfl⟩ := cls_surjective a
    obtain ⟨v, rfl⟩ := cls_surjective b
    have key : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y := by decide
    refine key _ _ ((hB (u.comp _) (v.comp _)).trans (Iff.trans ⟨fun hl => ?_, ?_⟩ (hB u v).symm))
    · have := hl.comp (h.symm : C(S, S))
      convert this using 1 <;> ext x <;> simp
    · exact fun hl => hl.comp _

end Surface
