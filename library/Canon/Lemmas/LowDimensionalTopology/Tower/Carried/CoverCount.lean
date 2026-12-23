/-
Surfaces given by flags under a simply connected cover with abelian translations.
-/
import Canon.Lemmas.Combinatorics.FlagSurfaceCover
import Canon.Lemmas.NormalSurfaces.Haken.ExactSurface
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Counting closed cochains under an abelian cover

A finite surface given by flags gets changes in an abelian group along its sides, and the
cover that they define is connected and exact.  A function of the corners mod 2 whose
changes agree along the sides has a potential on the cover, and one with no periods along
generators of the group comes from the surface.  So with `r` generators the Euler characteristic
is at least `2 - r`.

## Main results

* `LowDimensionalTopology.Tower.two_sub_le_eulerChar_of_cover`: the bound.

This file contains auxiliary lemmas only.
-/

open Equiv StateCircles FlagSurface NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower

variable {Θ A : Type} [AddCommGroup A] {t₀ t₁ t₂ : Perm Θ}
  (h : IsFlagSurface t₀ t₁ t₂) (c : Θ → A)
  (hex : IsExactSurface (liftPerm t₀ c) (liftPerm t₁ (0 : Θ → A))
    (liftPerm t₂ (0 : Θ → A)))
  (hconn : IsConnected (liftPerm t₀ c) (liftPerm t₁ (0 : Θ → A))
    (liftPerm t₂ (0 : Θ → A)))

include hconn in
/-- A function of the cover that the three involutions keep is constant. -/
theorem eq_of_cover {α : Type*} (f : Θ × A → α)
    (h₀ : ∀ φ m, f (t₀ φ, m + c φ) = f (φ, m))
    (h₁ : ∀ φ m, f (t₁ φ, m) = f (φ, m)) (h₂ : ∀ φ m, f (t₂ φ, m) = f (φ, m)) (x y) :
    f x = f y :=
  flagSetoid_le (r := Setoid.ker f) (fun z => (h₀ z.1 z.2).symm)
    (fun z => by simpa [Setoid.ker_def] using (h₁ z.1 z.2).symm)
    (fun z => by simpa [Setoid.ker_def] using (h₂ z.1 z.2).symm) (hconn x y)

include h hex hconn in
/-- **The Euler characteristic is at least two less the number of generators.** -/
theorem two_sub_le_eulerChar_of_cover [Finite Θ] (φ₀ : Θ) {r : ℕ} (e : Fin r → A)
    (hgen : AddSubgroup.closure (Set.range e) = ⊤) : 2 - (r : ℤ) ≤ eulerChar t₀ t₁ t₂ := by
  classical
  cases nonempty_fintype Θ
  let sV := circleSetoid t₁ t₂
  let sE := circleSetoid t₀ t₂
  let sF := circleSetoid t₀ t₁
  have : Fintype (Quotient sV) := Fintype.ofFinite _
  have : Fintype (Quotient sE) := Fintype.ofFinite _
  have : Fintype (Quotient sF) := Fintype.ofFinite _
  let σ : (Θ → ZMod 2) →ₗ[ZMod 2] (Θ → ZMod 2) :=
    LinearMap.id + LinearMap.funLeft (ZMod 2) (ZMod 2) t₁
  let corners := LinearMap.ker σ
  have hcor : ∀ F : Θ → ZMod 2, F ∈ corners ↔ ∀ φ, F (t₁ φ) = F φ := fun F => by
    simp only [corners, σ, LinearMap.mem_ker, funext_iff, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.funLeft_apply, Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]
    exact forall_congr' fun φ => eq_comm
  let T : corners →ₗ[ZMod 2] (Quotient sE → ZMod 2) :=
    { toFun := fun F q => ∑ ψ with (⟦ψ⟧ : Quotient sE) = q, (F : Θ → ZMod 2) ψ
      map_add' := fun _ _ => funext fun _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => funext fun _ => (Finset.mul_sum _ _ _).symm }
  let tot : (Quotient sE → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    Fintype.linearCombination (ZMod 2) fun _ => 1
  have hT : LinearMap.range T ≤ LinearMap.ker tot := by
    rintro _ ⟨F, rfl⟩
    rw [LinearMap.mem_ker]
    simp only [tot, Fintype.linearCombination_apply, smul_eq_mul, mul_one]
    show ∑ q : Quotient sE, ∑ ψ with (⟦ψ⟧ : Quotient sE) = q, (F : Θ → ZMod 2) ψ = 0
    rw [Finset.sum_fiberwise Finset.univ]
    exact Finset.sum_involution (fun ψ _ => t₁ ψ)
      (fun ψ _ => by rw [(hcor _).1 F.2, CharTwo.add_self_eq_zero]) (fun ψ _ _ => h.ne₁ ψ)
      (fun ψ _ => Finset.mem_univ _) fun ψ _ => h.invol₁ ψ
  -- closed corner functions with the periods of their potentials
  let W : Submodule (ZMod 2) ((Θ → ZMod 2) × (Fin r → ZMod 2)) :=
    { carrier := {w | ∃ P : Θ × A → ZMod 2, ∀ φ m, P (t₁ φ, m) = P (φ, m) ∧
        P (t₂ φ, m) = P (φ, m) ∧ P (φ, m) + P (t₀ φ, m + c φ) = w.1 φ + w.1 (t₀ φ) ∧
          (∀ i, P (φ, m + e i) = P (φ, m) + w.2 i) ∧ w.1 (t₁ φ) = w.1 φ}
      add_mem' := by
        rintro v w ⟨P, hP⟩ ⟨Q, hQ⟩
        refine ⟨P + Q, fun φ m => ?_⟩
        obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := hP φ m
        obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := hQ φ m
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
        exact ⟨by rw [p₁, q₁], by rw [p₂, q₂], by grind, fun i => by rw [p₄, q₄]; ring,
          by rw [p₅, q₅]⟩
      zero_mem' := ⟨0, fun φ m => by simp⟩
      smul_mem' := by
        rintro s w ⟨P, hP⟩
        refine ⟨s • P, fun φ m => ?_⟩
        obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := hP φ m
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        exact ⟨by rw [p₁], by rw [p₂], by grind, fun i => by rw [p₄]; ring, by rw [p₅]⟩ }
  have hexists : ∀ F ∈ LinearMap.ker T, ∃ w ∈ W, w.1 = (F : Θ → ZMod 2) := by
    intro F hF
    have hF₁ := (hcor _).1 F.2
    obtain ⟨P, hP₁, hP₂, hP⟩ := hex (Multiplicative (ZMod 2))
      (fun x => .ofAdd ((F : Θ → ZMod 2) x.1))
      (fun x => congrArg Multiplicative.ofAdd (hF₁ x.1))
      fun x => Multiplicative.toAdd.injective <| by
        simp only [liftPerm_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd, CharTwo.neg_eq]
        have e : ∑ ψ with (⟦ψ⟧ : Quotient sE) = ⟦x.1⟧, (F : Θ → ZMod 2) ψ = 0 :=
          congrFun (LinearMap.mem_ker.1 hF) ⟦x.1⟧
        have hset : (Finset.univ.filter fun ψ => (⟦ψ⟧ : Quotient sE) = ⟦x.1⟧) =
            {x.1, t₀ x.1, t₂ x.1, t₀ (t₂ x.1)} := by
          ext ψ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq, Finset.mem_insert,
            Finset.mem_singleton]
          rw [← h.circleSetoid₀₂_iff]
          exact ⟨fun e => Setoid.symm' sE e, fun e => Setoid.symm' sE e⟩
        have d₀₂ := h.ne₀₂ x.1
        have d₃ : t₀ (t₂ x.1) ≠ x.1 := fun e => d₀₂ (by rw [← h.invol₀ (t₂ x.1), e])
        have d₄ : t₀ (t₂ x.1) ≠ t₀ x.1 := fun e => h.ne₂ x.1 (t₀.injective e)
        rw [hset, Finset.sum_insert (by simp [(h.ne₀ x.1).symm, (h.ne₂ x.1).symm, d₃.symm]),
          Finset.sum_insert (by simp [d₀₂, d₄.symm]),
          Finset.sum_insert (by simp [(h.ne₀ (t₂ x.1)).symm]), Finset.sum_singleton] at e
        grind
    let p : Θ × A → ZMod 2 := fun x => (P x).toAdd
    have hp₁ : ∀ φ m, p (t₁ φ, m) = p (φ, m) := fun φ m => by
      simpa [p] using congrArg Multiplicative.toAdd (hP₁ (φ, m))
    have hp₂ : ∀ φ m, p (t₂ φ, m) = p (φ, m) := fun φ m => by
      simpa [p] using congrArg Multiplicative.toAdd (hP₂ (φ, m))
    have hp₀ : ∀ φ m, p (φ, m) + p (t₀ φ, m + c φ) =
        (F : Θ → ZMod 2) φ + (F : Θ → ZMod 2) (t₀ φ) := fun φ m => by
      have := congrArg Multiplicative.toAdd (hP (φ, m))
      simpa [p, CharTwo.neg_eq] using this
    have hper : ∀ k φ m, p (φ, m + k) + p (φ, m) = p (φ₀, k) + p (φ₀, 0) := fun k φ m => by
      have := eq_of_cover c hconn (fun x => p (x.1, x.2 + k) + p x) (fun φ m => ?_)
        (fun φ m => by simp only [hp₁]) (fun φ m => by simp only [hp₂]) (φ, m) (φ₀, 0)
      · simpa using this
      have e := hp₀ φ (m + k)
      have e' := hp₀ φ m
      rw [add_right_comm] at e
      change p (t₀ φ, m + c φ + k) + p (t₀ φ, m + c φ) = _
      grind
    refine ⟨(F, fun i => p (φ₀, e i) + p (φ₀, 0)),
      ⟨p, fun φ m => ⟨hp₁ φ m, hp₂ φ m, hp₀ φ m, fun i => ?_, hF₁ φ⟩⟩, rfl⟩
    have := hper (e i) φ m
    grind
  let ι : ((Quotient sV → ZMod 2) × (Quotient sF → ZMod 2)) →ₗ[ZMod 2] (Θ → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) fun φ : Θ => (⟦φ⟧ : Quotient sV)).comp
        (LinearMap.fst _ _ _)
      + (LinearMap.funLeft (ZMod 2) (ZMod 2) fun φ : Θ => (⟦φ⟧ : Quotient sF)).comp
          (LinearMap.snd _ _ _)
  let per : W →ₗ[ZMod 2] (Fin r → ZMod 2) := (LinearMap.snd _ _ _).comp W.subtype
  let fn : W →ₗ[ZMod 2] (Θ → ZMod 2) := (LinearMap.fst _ _ _).comp W.subtype
  have hzero : (LinearMap.ker per).map fn ≤ LinearMap.range ι := by
    rintro _ ⟨⟨⟨F, q⟩, P, hP⟩, hw, rfl⟩
    obtain rfl : q = 0 := hw
    let periods : AddSubgroup (A) :=
      { carrier := {k | ∀ φ m, P (φ, m + k) = P (φ, m)}
        add_mem' := fun hk hl φ m => by rw [← add_assoc, hl, hk]
        zero_mem' := fun φ m => by rw [add_zero]
        neg_mem' := fun {k} hk φ m => by rw [← hk φ (m + -k), neg_add_cancel_right] }
    have hall : ∀ k : A, k ∈ periods := fun k => by
      have hle : AddSubgroup.closure (Set.range e) ≤ periods :=
        (AddSubgroup.closure_le _).2 <| by
          rintro _ ⟨i, rfl⟩ φ m
          simpa using (hP φ m).2.2.2.1 i
      exact hle (hgen ▸ AddSubgroup.mem_top k)
    have hP0 : ∀ φ m, P (φ, m) = P (φ, 0) := fun φ m => by simpa using hall m φ 0
    have hF₁ : ∀ φ, F φ + P (φ, 0) = F (t₀ φ) + P (t₀ φ, 0) := fun φ => by
      have := (hP φ 0).2.2.1
      rw [hP0 (t₀ φ)] at this
      grind
    have hF₂ : ∀ φ, F (t₁ φ) + P (t₁ φ, 0) = F φ + P (φ, 0) := fun φ => by
      rw [(hP φ 0).1, show F (t₁ φ) = F φ from (hP φ 0).2.2.2.2]
    refine ⟨(Quotient.lift (fun φ => P (φ, 0)) fun x y e => circleSetoid_le
      (r := Setoid.ker fun φ => P (φ, 0)) (fun z => (hP z 0).1.symm) (fun z => (hP z 0).2.1.symm) e,
      Quotient.lift (fun φ => F φ + P (φ, 0)) fun x y e => circleSetoid_le
      (r := Setoid.ker fun φ => F φ + P (φ, 0)) (fun z => hF₁ z) (fun z => (hF₂ z).symm) e),
      funext fun φ => ?_⟩
    simp [ι, fn]
    grind
  -- corner functions take half of all
  have hcard : Module.finrank (ZMod 2) corners + Module.finrank (ZMod 2) corners = Nat.card Θ := by
    have hrange : LinearMap.range σ = corners := by
      refine le_antisymm ?_ fun F hF => ?_
      · rintro _ ⟨G, rfl⟩
        refine (hcor _).2 fun φ => ?_
        simp [σ, h.invol₁, add_comm]
      · let sel : Θ → Prop := fun φ => Finite.equivFin Θ φ < Finite.equivFin Θ (t₁ φ)
        refine ⟨fun φ => if sel φ then F φ else 0, funext fun φ => ?_⟩
        have hne : Finite.equivFin Θ φ ≠ Finite.equivFin Θ (t₁ φ) := fun e =>
          h.ne₁ φ ((Finite.equivFin Θ).injective e).symm
        rcases lt_or_gt_of_ne hne with hlt | hlt <;>
          simp [σ, sel, h.invol₁, hlt, hlt.not_gt, (hcor _).1 hF φ]
    have hrank := LinearMap.finrank_range_add_finrank_ker σ
    rw [hrange, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hrank
    exact hrank
  have hker : Module.finrank (ZMod 2) (LinearMap.ker T) ≤ Module.finrank (ZMod 2) W := by
    let jn : LinearMap.ker T →ₗ[ZMod 2] (Θ → ZMod 2) :=
      corners.subtype.comp (LinearMap.ker T).subtype
    have hinj : Function.Injective jn :=
      corners.injective_subtype.comp (LinearMap.ker T).injective_subtype
    have hle : LinearMap.range jn ≤ LinearMap.range fn := by
      rintro _ ⟨⟨F, hF⟩, rfl⟩
      obtain ⟨w, hw, hwF⟩ := hexists F hF
      exact ⟨⟨w, hw⟩, hwF⟩
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le fn)
  have hper : Module.finrank (ZMod 2) (LinearMap.ker per) ≤
      Module.finrank (ZMod 2) (LinearMap.range ι) := by
    let fn₀ := fn.comp (LinearMap.ker per).subtype
    have hinj : Function.Injective fn₀ := fun v w e => Subtype.ext (Subtype.ext
      (Prod.ext e ((LinearMap.mem_ker.1 v.2).trans (LinearMap.mem_ker.1 w.2).symm)))
    rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]
    exact Submodule.finrank_mono hzero
  have dT := LinearMap.finrank_range_add_finrank_ker T
  have dtot := LinearMap.finrank_range_add_finrank_ker tot
  have dper := LinearMap.finrank_range_add_finrank_ker per
  have dι := LinearMap.finrank_range_add_finrank_ker ι
  have hper₂ : Module.finrank (ZMod 2) (LinearMap.range per) ≤ r :=
    (Submodule.finrank_le _).trans (Module.finrank_fin_fun (ZMod 2)).le
  have hιker : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker ι) := by
    have hmem : ((1, 1) : (Quotient sV → ZMod 2) × (Quotient sF → ZMod 2)) ∈ LinearMap.ker ι :=
      LinearMap.mem_ker.2 (funext fun φ => by simp [ι, CharTwo.add_self_eq_zero])
    have : Nontrivial (LinearMap.ker ι) :=
      ⟨⟨⟨_, hmem⟩, 0, fun e => one_ne_zero
        (congrFun (congrArg Prod.fst (congrArg Subtype.val e)) ⟦φ₀⟧)⟩⟩
    exact Module.finrank_pos
  have htot : 1 ≤ Module.finrank (ZMod 2) (LinearMap.range tot) := by
    have hmem : (1 : ZMod 2) ∈ LinearMap.range tot :=
      ⟨Pi.single ⟦φ₀⟧ 1, by simp [tot, Fintype.linearCombination_apply]⟩
    have : Nontrivial (LinearMap.range tot) :=
      ⟨⟨⟨_, hmem⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
    exact Module.finrank_pos
  have hTdim := Submodule.finrank_mono hT
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card] at dT dtot dι
  have h4 := h.card_eq_four_mul
  simp only [eulerChar, numCircles] at h4 ⊢
  dsimp only [sV, sE, sF] at *
  omega

end LowDimensionalTopology.Tower
