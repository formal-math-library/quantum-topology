/-
Strips of different lengths as members of one family.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CompositeExists
import Canon.Lemmas.StatementNotions.OpenModuli.Composites
import Canon.Lemmas.StatementNotions.OpenModuli.FlatStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback
import Canon.Lemmas.StatementNotions.OpenModuli.Renumber
import Canon.Models.StatementNotions.OpenModuli.StripLengths

/-!
# Strips of different lengths as members of one family

The strips from an interval to itself have no moduli but their length, and strips of any length are
joined to the thinnest one by a family over an interval.

## Main results

* `FurtherNotions.OpenModuli.exists_isIso_of_collars`: surfaces covered by two collars.
* `FurtherNotions.OpenModuli.exists_family_strip`: strips of any length belong to one family.
-/

open ChainFactorization Set Function Manifold StatementNotions.OpenModuli
open StatementNotions.OpenModuli.SurfaceFamily
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenModuli

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- Surfaces that the incoming and the outgoing collars cover are isomorphic if these collars
overlap in the same way. -/
theorem exists_isIso_of_collars (e : BoundaryIso α β) (hα : α.numClosed = 0)
    {X Y : SurfaceFamily α β n}
    (hX : ∀ b x, ∃ k z, X.incoming k b z = x ∨ X.outgoing (e.intervals k) b z = x)
    (hY : ∀ b x, ∃ k z, Y.incoming k b z = x ∨ Y.outgoing (e.intervals k) b z = x)
    (h : ∀ k l b z w, X.incoming k b z = X.outgoing (e.intervals l) b w ↔
      Y.incoming k b z = Y.outgoing (e.intervals l) b w) : ∃ φ, IsIso X Y φ := by
  obtain ⟨U, hU⟩ := exists_isStrip n e hα
  have key (Z : SurfaceFamily α β n)
      (hZ : ∀ b x, ∃ k z, Z.incoming k b z = x ∨ Z.outgoing (e.intervals k) b z = x) :
      ∃ i j, IsEmbedding U Z i ∧ IsEmbedding U Z j ∧
        (∀ k b z, i b (U.incoming k b z) = Z.incoming k b z) ∧
        (∀ k b z, j b (U.incoming k b z) = Z.outgoing (e.intervals k) b z) ∧
        ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b) := by
    obtain ⟨i, hi, hi'⟩ := hU.exists_isEmbedding Z.isCollar_incoming Z.incoming_ne Z.label_incoming
    obtain ⟨j, hj, hj'⟩ := hU.exists_isEmbedding (fun k => Z.isCollar_outgoing (e.intervals k))
      (fun k l hk => Z.outgoing_ne _ _ (e.intervals.injective.ne hk)) fun k b z x hx => by
        rw [Z.label_outgoing _ b z x hx, e.src_eq, e.tgt_eq]
    refine ⟨i, j, hi, hj, hi', hj', fun b z => ?_⟩
    obtain ⟨k, w, hw | hw⟩ := hZ b z
    · exact .inl ⟨_, (hi' k b w).trans hw⟩
    · exact .inr ⟨_, (hj' k b w).trans hw⟩
  obtain ⟨i, j, hi, hj, h₁, h₂, hij⟩ := key X hX
  obtain ⟨i', j', hi', hj', h₁', h₂', hij'⟩ := key Y hY
  obtain ⟨φ, hφ, -⟩ := (IsIso.refl U).exists_desc (.refl U) hi hj hij hi' hj' hij' (fun b x y => by
    obtain ⟨k, z, rfl⟩ := hU.exists_eq b x
    obtain ⟨l, w, rfl⟩ := hU.exists_eq b y
    rw [h₁, h₂, h₁', h₂', h]) (fun k b z => .inl ⟨_, h₁ k b z, h₁' k b z⟩) fun k b z => by
    obtain ⟨k, rfl⟩ := e.intervals.surjective k
    exact .inr ⟨_, h₂ k b z, h₂' k b z⟩
  exact ⟨φ, hφ⟩

variable (s t : L) {R : ℝ} (hR : 1 ≤ R)

/-- The collars of a strip overlap by its length. -/
theorem strip_incoming_eq_outgoing_iff {k l} {b : ExtendedSimplex n} {z w} :
    (strip s t R hR n).incoming k b z = (strip s t R hR n).outgoing l b w ↔
      z.1.1 = R • w.1.1 := by
  have h0 : realPoint 0 = 0 := by ext i; fin_cases i <;> simp [realPoint]
  have h (r : ℝ) (x : Plane) : realPoint 0 + r • x = r • x := by rw [h0, zero_add]
  refine Subtype.ext_iff.trans (Subtype.ext_iff.trans ?_)
  show realPoint 0 + (1 : ℝ) • z.1.1 = realPoint 0 + R • w.1.1 ↔ _
  rw [h, h, one_smul]

/-- Two collars cover short strips. -/
theorem exists_collar_strip (h8 : R < 8) (b : ExtendedSimplex n) (x : (strip s t R hR n).carrier) :
    ∃ k z, (strip s t R hR n).incoming k b z = x ∨ (strip s t R hR n).outgoing k b z = x := by
  have h0 : realPoint 0 = 0 := by ext i; fin_cases i <;> simp [realPoint]
  let x' : (HalfDiscs.concentric R hR).region := x
  by_cases h : ‖x'.1.1‖ < 8
  · obtain ⟨z, hz⟩ := (HalfDiscs.concentric R hR).exists_incoming_eq (i := 0) (x := x') (by
      show ‖x'.1.1 - realPoint 0‖ < 8 * 1
      rwa [h0, sub_zero, mul_one])
    exact ⟨(0 : Fin 1), z, .inl hz⟩
  · obtain ⟨z, hz⟩ := (HalfDiscs.concentric R hR).exists_outgoing_eq (x := x')
      (h8.trans_le (not_lt.1 h))
    exact ⟨(0 : Fin 1), z, .inr hz⟩

/-- A family that begins with the thinnest strip and ends with a given short one. -/
theorem exists_family_short (h8 : R < 8) :
    ∃ X : SurfaceFamily (.interval s t) (.interval s t) 1,
      (∃ φ, IsIso (X.comap fun _ => 0) (strip s t 1 le_rfl 0) φ) ∧
        ∃ φ, IsIso (X.comap fun _ => 1) (strip s t R hR 0) φ := by
  obtain ⟨X, hX, hX'⟩ := exists_flatStrip (α := .interval s t) (.refl _) rfl (n := 1)
    (q := fun b => Real.sqrt (R - 1) * b.1 1)
    (contMDiff_const.mul (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
      1).contDiff.contMDiff).comp contMDiff_simplexVal))
  have hq : Real.sqrt (R - 1) ^ 2 = R - 1 := Real.sq_sqrt (by linarith)
  have key (i : Fin 2) (r : ℝ) (hr : 1 ≤ r) (hr8 : r < 8)
      (h : ∀ b : ExtendedSimplex 0, 1 + (Real.sqrt (R - 1) *
        (ExtendedSimplex.map (fun _ : Fin 1 => i) b).1 1) ^ 2 = r) :
      ∃ φ, IsIso (X.comap fun _ => i) (strip s t r hr 0) φ := by
    refine exists_isIso_of_collars (.refl _) rfl (fun b x => hX' _ ?_ x)
      (exists_collar_strip s t hr hr8) fun k l b z w => ?_
    · have := h b
      linarith
    · refine (hX k l _ z w).trans ((and_iff_right (Subsingleton.elim (α := Fin 1) k l)).trans ?_)
      rw [h b]
      exact (strip_incoming_eq_outgoing_iff s t hr).symm
  refine ⟨X, key 0 1 le_rfl (by norm_num) fun b => ?_, key 1 R hR h8 fun b => ?_⟩
  · simp [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply]
  · have h1 : (ExtendedSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) b).1 1 = 1 := by
      rw [Subsingleton.elim b ⟨fun _ => 1, by simp⟩]
      simp [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply]
    rw [h1, mul_one, hq, add_sub_cancel]

/-- **Strips of any length belong to one family with the thinnest strip.** -/
theorem exists_family_strip : ∃ X : SurfaceFamily (.interval s t) (.interval s t) 1,
    (∃ φ, IsIso (X.comap fun _ => 0) (strip s t 1 le_rfl 0) φ) ∧
      ∃ φ, IsIso (X.comap fun _ => 1) (strip s t R hR 0) φ := by
  have key (m : ℕ) : ∀ (R : ℝ) (hR : 1 ≤ R), R < 4 ^ (m + 1) →
      ∃ X : SurfaceFamily (.interval s t) (.interval s t) 1,
        (∃ φ, IsIso (X.comap fun _ => 0) (strip s t 1 le_rfl 0) φ) ∧
          ∃ φ, IsIso (X.comap fun _ => 1) (strip s t R hR 0) φ := by
    induction m with
    | zero => exact fun R hR h => exists_family_short s t hR (by norm_num at h; linarith)
    | succ m ih =>
      intro R hR h
      by_cases h4 : R < 4
      · exact exists_family_short s t hR (by linarith)
      obtain ⟨R, rfl⟩ : ∃ R', R = 4 * R' := ⟨R / 4, by ring⟩
      have hR' : 1 ≤ R := by linarith
      obtain ⟨X, ⟨φ, hφ⟩, ψ, hψ⟩ := exists_family_short s t (R := 4) (by norm_num) (by norm_num)
      obtain ⟨Y, ⟨φ', hφ'⟩, ψ', hψ'⟩ := ih R hR' (by rw [pow_succ] at h; linarith)
      obtain ⟨Z, i, j, hZ⟩ := exists_isComposite X Y
      have h1 : strip s t (1 * 1) (by norm_num) 0 = strip s t 1 le_rfl 0 := by
        congr 1
        norm_num
      obtain ⟨χ, hχ, -⟩ := (hZ.comap fun _ : Fin 1 => 0).exists_isIso
        (isComposite_strip le_rfl le_rfl 0) hφ hφ'
      obtain ⟨χ', hχ', -⟩ := (hZ.comap fun _ : Fin 1 => 1).exists_isIso
        (isComposite_strip (by norm_num) hR' 0) hψ hψ'
      exact ⟨Z, h1 ▸ ⟨χ, hχ⟩, χ', hχ'⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R (show (1 : ℝ) < 4 by norm_num)
  exact key m R hR (hm.trans (pow_lt_pow_right₀ (by norm_num) m.lt_succ_self))

end FurtherNotions.OpenModuli

end
