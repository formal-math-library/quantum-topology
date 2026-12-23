/-
In dimension at least three every compact Lie group over `O(n)` is a symmetry type.
-/
import Canon.Lemmas.Checks.SymmetryType.TimeReversal
import Canon.Lemmas.FurtherNotions.Stabilization.CompactTurns
import Canon.Lemmas.FurtherNotions.Stabilization.Extension

/-!
# Lorentzian real forms in dimension at least three

Let `ρ : H → O(n)` be a continuous homomorphism from a compact Lie group whose image contains
`SO(n)`.  For `n = 2` it need not have a Lorentzian real form: the threefold covering of `SO(2)` has
none.  For `n ≥ 3` it always has one (`SymmetryType.nonempty_lorentzianRealForm_of_three_le`), so
that the symmetry types are all the compact Lie groups with such a homomorphism
(`SymmetryType.exists_of_three_le`), for instance the double covers of `O(n)`.  The dimension two is
the only exception (`SymmetryType.nonempty_lorentzianRealForm_of_ne_two`).

The group has a reversal of time: a continuous involution over the conjugation by the Lorentz form
that fixes the elements over the identity (`SymmetryType.exists_timeReversal`).  It fixes all
elements that fix the direction of time and conjugates the lifted plane rotations.
-/

open Matrix

namespace TurnSystem

variable {n : ℕ} {G : Type*} [Group G]

/-- The lifted plane rotations for the homomorphism to `O(n)` followed by the conjugation by an
orthogonal matrix `A`. -/
def conj (S : TurnSystem n G) (A : orthogonalGroup (Fin n) ℝ) : TurnSystem n G where
  π := (MulAut.conj A).toMonoidHom.comp S.π
  turn u v := S.turn ((A⁻¹ : orthogonalGroup (Fin n) ℝ).1 *ᵥ u)
    ((A⁻¹ : orthogonalGroup (Fin n) ℝ).1 *ᵥ v)
  turn_add h := S.turn_add (h.mulVec A⁻¹.2)
  coe_π_turn {u v} h t := by
    have hA : A.1 * (A⁻¹ : orthogonalGroup (Fin n) ℝ).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel A)
    change A.1 * (S.π (S.turn _ _ t)).1 * A.1ᵀ = _
    rw [S.coe_π_turn (h.mulVec A⁻¹.2), conj_rotationIn A.2, mulVec_mulVec, mulVec_mulVec, hA,
      one_mulVec, one_mulVec]
  conj_turn g {u v} h t := by
    have hA : (A⁻¹ : orthogonalGroup (Fin n) ℝ).1 *
        (A * S.π g * A⁻¹ : orthogonalGroup (Fin n) ℝ).1 =
          (S.π g).1 * (A⁻¹ : orthogonalGroup (Fin n) ℝ).1 :=
      congrArg Subtype.val (show A⁻¹ * (A * S.π g * A⁻¹) = S.π g * A⁻¹ by group)
    change _ = S.turn (_ *ᵥ (A * S.π g * A⁻¹ : orthogonalGroup (Fin n) ℝ).1 *ᵥ u)
      (_ *ᵥ (A * S.π g * A⁻¹ : orthogonalGroup (Fin n) ℝ).1 *ᵥ v) t
    rw [S.conj_turn g (h.mulVec A⁻¹.2), mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      hA]
  turn_neg_right {u v} h t := by
    rw [mulVec_neg, S.turn_neg_right (h.mulVec A⁻¹.2)]

end TurnSystem

namespace SymmetryType

variable {n : ℕ} {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]

/-- The Lorentz form is an orthogonal matrix. -/
theorem lorentzForm_mem (n : ℕ) : lorentzForm n ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, lorentzForm, diagonal_transpose]
  exact LorentzMatrix.form_mul_form rfl

/-- A matrix that fixes the direction of time commutes with the Lorentz form. -/
theorem commute_lorentzForm_succDiag (A : Matrix (Fin n) (Fin n) ℝ) :
    lorentzForm (n + 1) * succDiag A = succDiag A * lorentzForm (n + 1) := by
  ext i j
  rw [lorentzForm, diagonal_mul, mul_diagonal]
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp [mul_comm]

/-- **A compact Lie group over `O(n)`, `n ≥ 3`, has a reversal of time**: a continuous involution
over the conjugation by the Lorentz form that fixes the elements over the identity. -/
theorem exists_timeReversal (hn : 3 ≤ n) {N : ℕ} {f : H →* GL (Fin N) ℂ} (hf : Continuous f)
    (hfi : Function.Injective f) {ρ : H →* orthogonalGroup (Fin n) ℝ} (hρ : Continuous ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix (Fin n) (Fin n) ℝ) = A) :
    ∃ c : H →* H, Continuous c ∧ (∀ h, c (c h) = h) ∧
      (∀ h, (ρ (c h) : Matrix (Fin n) (Fin n) ℝ) = lorentzForm n * ρ h * lorentzForm n) ∧
      ∀ h, ρ h = 1 → c h = h := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨M, η, hη, hηi⟩ := FurtherNotions.exists_orthogonal_faithful hf hfi
  obtain ⟨T, rfl, hT⟩ := FurtherNotions.exists_turnSystem hη hηi hρ hSO
  have : T2Space H := .of_injective_continuous hηi hη
  let A : orthogonalGroup (Fin (m + 1)) ℝ := ⟨lorentzForm (m + 1), lorentzForm_mem _⟩
  have hAA : A * A = 1 := Subtype.ext (LorentzMatrix.form_mul_form rfl)
  have hA : A⁻¹ = A := inv_eq_of_mul_eq_one_left hAA
  have hAc : ∀ B, A * orthogonalGroup.succEmbedding m B = orthogonalGroup.succEmbedding m B * A :=
    fun B => Subtype.ext (commute_lorentzForm_succDiag B.1)
  -- the elements that fix the direction of time
  let K : Subgroup H := (orthogonalGroup.succEmbedding m).range.comap T.π
  have hK : IsClosed (K : Set H) := by
    have h : (K : Set H) = {g | (T.π g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) 0 0 = 1} :=
      Set.ext fun g => orthogonalGroup.mem_range_succEmbedding_iff
    rw [h]
    exact isClosed_eq ((continuous_subtype_val.comp hρ).matrix_elem 0 0) continuous_const
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  let i := MonoidHom.ofInjective (orthogonalGroup.succEmbedding_injective m)
  let r : K →* orthogonalGroup (Fin m) ℝ := i.symm.toMonoidHom.comp (T.π.subgroupComap _)
  have hr : ∀ x : K, orthogonalGroup.succEmbedding m (r x) = T.π x := fun x =>
    congrArg Subtype.val (i.apply_symm_apply ⟨T.π x, x.2⟩)
  have hj : FurtherNotions.IsStabilizer T.π r K.subtype :=
    ⟨fun x => (hr x).symm, fun g B h => ⟨⟨g, B, h.symm⟩,
      ⟨rfl, orthogonalGroup.succEmbedding_injective m ((hr _).trans h)⟩,
      fun x hx => Subtype.ext hx.1⟩⟩
  have hj' : FurtherNotions.IsStabilizer (T.conj A).π r K.subtype := by
    refine ⟨fun x => ?_, fun g B h => hj.existsUnique g B ?_⟩
    · change A * T.π x * A⁻¹ = _
      rw [← hr, hAc, mul_inv_cancel_right]
    · have h1 : A * T.π g * A⁻¹ = orthogonalGroup.succEmbedding m B := h
      rw [mul_inv_eq_iff_eq_mul, ← hAc] at h1
      exact mul_left_cancel h1
  have hcons : ∀ u : Fin m → ℝ, (A⁻¹ : orthogonalGroup (Fin (m + 1)) ℝ).1 *ᵥ Fin.cons 0 u =
      -Fin.cons 0 u := fun u => by
    rw [hA]
    ext i
    change (lorentzForm (m + 1) *ᵥ _) i = _
    rw [lorentzForm, mulVec_diagonal]
    induction i using Fin.cases <;> simp
  have hT' : Continuous fun p : {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) //
      IsOrthoPair q.1 q.2} × ℝ => (T.conj A).turn p.1.1.1 p.1.1.2 p.2 := by
    have h : Continuous fun p : {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) //
        IsOrthoPair q.1 q.2} × ℝ => ((⟨((A⁻¹ : orthogonalGroup (Fin (m + 1)) ℝ).1 *ᵥ p.1.1.1,
          (A⁻¹ : orthogonalGroup (Fin (m + 1)) ℝ).1 *ᵥ p.1.1.2), p.1.2.mulVec A⁻¹.2⟩, p.2) :
            {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) // IsOrthoPair q.1 q.2} × ℝ) := by
      fun_prop
    exact hT.comp h
  obtain ⟨e, he, heπ, hej, het⟩ := FurtherNotions.exists_extension_of_turn_mem (by omega) hT hT' hj hj'
    continuous_subtype_val continuous_subtype_val fun {u v} h t => by
      have h' := FurtherNotions.isOrthoPair_cons h
      refine ⟨⟨T.turn (Fin.cons 0 u) (Fin.cons 0 v) t, ⟨rotationIn u v t, rotationIn_mem h t⟩,
        Subtype.ext ((FurtherNotions.succDiag_rotationIn u v t).trans (T.coe_π_turn h' t).symm)⟩,
        rfl, ?_⟩
      change _ = T.turn _ _ t
      rw [hcons, hcons, T.turn_neg_right h'.neg_left, T.turn_neg_left h', neg_neg]
      rfl
  replace hej : ∀ x : K, e x = x := hej
  refine ⟨e.toMonoidHom, he, fun g => ?_, fun g => ?_, fun g hg => ?_⟩
  · -- the involution fixes the lifted rotations and the elements that fix the direction of time
    let E : Subgroup H := (e.toMonoidHom.comp e.toMonoidHom).eqLocus (MonoidHom.id H)
    have hE : ∀ {u v}, IsOrthoPair u v → ∀ t, T.turn u v t ∈ E := fun {u v} h t => by
      change e (e (T.turn u v t)) = T.turn u v t
      rw [het h]
      change e (T.turn _ _ t) = _
      rw [het (h.mulVec A⁻¹.2)]
      change T.turn _ _ t = _
      rw [mulVec_mulVec, mulVec_mulVec, hA, show A.1 * A.1 = 1 from congrArg Subtype.val hAA,
        one_mulVec, one_mulVec]
    have h₁ : (Pi.single 0 1 : Fin (m + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
    obtain ⟨w₀, hw₀⟩ := TurnSystem.exists_orthoPair hn h₁
    obtain ⟨w, -, α, hw, hgw⟩ := exists_turn_eq ⊤ Submodule.mem_top Submodule.mem_top h₁
      ((dotProduct_mulVec_of_mem_orthogonalGroup (T.π g).2 _ _).trans h₁)
        ⟨w₀, Submodule.mem_top, hw₀⟩
    obtain ⟨x, hx⟩ := hj.exists_eq (g := (T.turn (Pi.single 0 1) w α)⁻¹ * g) (by
      have h : (T.π (T.turn (Pi.single 0 1) w α)).1 *ᵥ Pi.single 0 1 =
          (T.π g).1 *ᵥ Pi.single 0 1 := by
        rw [T.coe_π_turn hw, rotationIn_mulVec_left hw, hgw]
      rw [map_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← h, mulVec_mulVec, ← Submonoid.coe_mul,
        ← map_mul, inv_mul_cancel, map_one, OneMemClass.coe_one, one_mulVec])
    have hxE : x.1 ∈ E := by
      change e (e x.1) = x.1
      rw [hej, hej]
    have hg : T.turn (Pi.single 0 1) w α * x.1 = g := mul_eq_of_eq_inv_mul hx
    exact hg ▸ mul_mem (hE hw α) hxE
  · have h : A * T.π (e g) = T.π g * A := mul_inv_eq_iff_eq_mul.1 (heπ g)
    have h' : T.π (e g) = A * T.π g * A := by rw [mul_assoc, ← h, ← mul_assoc, hAA, one_mul]
    exact congrArg Subtype.val h'
  · exact hej ⟨g, 1, by rw [map_one, hg]⟩

/-- **In dimension `n ≥ 3` the compact Lie groups over `O(n)` are symmetry types**: every continuous
homomorphism from a compact Lie group to `O(n)` whose image contains `SO(n)` is the homomorphism of
a symmetry type. -/
theorem exists_of_three_le (hn : 3 ≤ n) {N : ℕ} {f : H →* GL (Fin N) ℂ} (hf : Continuous f)
    (hfi : Function.Injective f) {ρ : H →* orthogonalGroup (Fin n) ℝ} (hρ : Continuous ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix (Fin n) (Fin n) ℝ) = A) :
    ∃ S : SymmetryType n H, S.ρ = ρ := by
  obtain ⟨c, hcc, hc, hρc, hker⟩ := exists_timeReversal hn hf hfi hρ hSO
  exact Checks.LorentzianForm.exists_symmetryType_of_involution hf hfi hρ hSO hcc hc hρc hker

/-- **Lorentzian real forms exist in dimension `n ≥ 3`**: every continuous homomorphism from a
compact Lie group to `O(n)` whose image contains `SO(n)` has one. -/
theorem nonempty_lorentzianRealForm_of_three_le (hn : 3 ≤ n) {N : ℕ} {f : H →* GL (Fin N) ℂ}
    (hf : Continuous f) (hfi : Function.Injective f) {ρ : H →* orthogonalGroup (Fin n) ℝ}
    (hρ : Continuous ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix (Fin n) (Fin n) ℝ) = A) :
    Nonempty (LorentzianRealForm ρ) := by
  obtain ⟨S, rfl⟩ := exists_of_three_le hn hf hfi hρ hSO
  exact S.exists_lorentzianRealForm

/-- **Lorentzian real forms exist in every dimension other than two**: every continuous homomorphism
from a compact Lie group to `O(n)` whose image contains `SO(n)` has one. -/
theorem nonempty_lorentzianRealForm_of_ne_two (hn : n ≠ 2) {N : ℕ} {f : H →* GL (Fin N) ℂ}
    (hf : Continuous f) (hfi : Function.Injective f) {ρ : H →* orthogonalGroup (Fin n) ℝ}
    (hρ : Continuous ρ)
    (hSO : ∀ A ∈ specialOrthogonalGroup (Fin n) ℝ, ∃ h, (ρ h : Matrix (Fin n) (Fin n) ℝ) = A) :
    Nonempty (LorentzianRealForm ρ) := by
  obtain h3 | h1 : 3 ≤ n ∨ n ≤ 1 := by omega
  · exact nonempty_lorentzianRealForm_of_three_le h3 hf hfi hρ hSO
  have h : lorentzForm n = 1 := by
    rw [lorentzForm, ← diagonal_one]
    exact congrArg diagonal (funext fun i => if_pos (by omega))
  obtain ⟨S, rfl⟩ := Checks.LorentzianForm.exists_symmetryType_of_involution hf hfi hρ hSO
    (c := MonoidHom.id H) continuous_id (fun _ => rfl)
    (fun _ => by rw [h, one_mul, mul_one, MonoidHom.id_apply]) fun _ _ => rfl
  exact S.exists_lorentzianRealForm

open Checks.AlgebraicHull in
/-- The pin group in gamma matrices, a double cover of `O(n)`, is a symmetry type. -/
theorem exists_pinMatrices (hn : 3 ≤ n) : ∃ S : SymmetryType n (pinMatrices n),
    S.ρ = (gammaPairsHom n).comp (pinMatrices n).subtype := by
  have : CompactSpace (pinMatrices n) := isCompact_iff_compactSpace.1 (isCompact_pinMatrices hn)
  let φ : pinMatrices n →* orthogonalGroup (Fin (2 ^ n)) ℝ :=
    (MonoidHom.snd _ _).comp ((gammaPairs n).subtype.comp (pinMatrices n).subtype)
  have hφ : Continuous φ :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hρ : Continuous ((gammaPairsHom n).comp (pinMatrices n).subtype) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨N, f, hf, hfi⟩ := exists_injective_continuous_of_injective
    (pair φ ((gammaPairsHom n).comp (pinMatrices n).subtype)) (continuous_pair hφ hρ)
    (pair_injective fun x y h h' => Subtype.ext (Subtype.ext (Prod.ext h' h)))
  refine exists_of_three_le hn hf hfi hρ fun A hA => ?_
  obtain ⟨g, hg, h⟩ := exists_gammaPairsHom_eq hn ⟨A, (mem_specialOrthogonalGroup_iff.1 hA).1⟩
  exact ⟨⟨g, hg⟩, congrArg Subtype.val h⟩

end SymmetryType
