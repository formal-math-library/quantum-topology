/-
Holomorphic vectors spanning the bundle of the line layer.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.ArrowChain
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.MinorWedgeEchelon

/-!
# The vectors of the line layer

The bundle of the layer is the sum of a trivial line and, for every arrow, the maps from the
source to the quotient of the target by its level `0` that respect the staircase, all tensored
with the determinants of the levels `0` of the targets.  A map of rank one is the tensor product
of a functional and of the minors of the frame of the level `0` followed by a vector; at an entry
these are the functional and the vector of the two steps.

* `HodgeRiemann.Configuration.IsValidWith.LayerCoord`: the coordinates.
* `HodgeRiemann.Configuration.IsValidWith.layerVec`: the vectors.
* `HodgeRiemann.Configuration.IsValidWith.linearIndependent_layerVec`
* `HodgeRiemann.Configuration.IsValidWith.contDiff_layerVec`
-/

open Finset
open scoped ContDiff

noncomputable section

namespace HodgeRiemann

variable {X A B ι κ : Type*} [DecidableEq X]

/-- The tensor product of a vector, a functional and a vector. -/
def entryTensor (O : A → ℂ) (ψ : (X → ℂ) →ₗ[ℂ] ℂ) (C : B → ℂ) (p : A × X × B) : ℂ :=
  O p.1 * ψ (Pi.single p.2.1 1) * C p.2.2

/-- The tensor product is linear in the functional and in the last vector. -/
theorem entryTensor_sum [Fintype ι] [Fintype κ] (a b : ℂ) (O : A → ℂ) (x : ι → ℂ)
    (ψ : ι → (X → ℂ) →ₗ[ℂ] ℂ) (y : κ → ℂ) (C : κ → B → ℂ) :
    entryTensor (a • O) (∑ i, x i • ψ i) (b • ∑ j, y j • C j) =
      ∑ i, ∑ j, (a * b * (x i * y j)) • entryTensor O (ψ i) (C j) := by
  funext p
  simp only [entryTensor, Pi.smul_apply, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow}

namespace IsValidWith

variable (h : c.IsValidWith arr) (hn : c.IsNested)

/-- The sub bundle of the level `0` of the target of an arrow. -/
abbrev baseBundle (a : Fin k) : EchelonBundle h.valid hn :=
  h.valid.optBundle hn (arr a).tgtBlock ((arr a).tgt 0)

/-- The coordinates of the tensor product of the determinants of the levels `0` of the targets. -/
abbrev TwistCoord : Type := ∀ b, Fin (h.baseBundle hn b).rank → X

/-- The coordinates of the determinants of the other arrows. -/
abbrev OtherCoord (a : Fin k) : Type := ∀ b : {b // b ≠ a}, Fin (h.baseBundle hn b.1).rank → X

/-- The coordinates of the maps of one arrow. -/
abbrev ArrowCoord (a : Fin k) : Type :=
  h.OtherCoord hn a × X × (Fin ((h.baseBundle hn a).rank + 1) → X)

/-- The coordinates of the bundle of the layer. -/
abbrev LayerCoord : Type := h.TwistCoord hn ⊕ Σ a, h.ArrowCoord hn a

/-- The maps of one arrow in the bundle of the layer. -/
def arrowIncl (a : Fin k) : (h.ArrowCoord hn a → ℂ) →ₗ[ℂ] (h.LayerCoord hn → ℂ) :=
  LinearMap.pi (Sum.elim 0 fun p => LinearMap.proj p.2 ∘ₗ LinearMap.proj p.1 ∘ₗ
    LinearMap.single ℂ (fun b => h.ArrowCoord hn b → ℂ) a)

theorem arrowIncl_inl (a : Fin k) (w : h.ArrowCoord hn a → ℂ) (f : h.TwistCoord hn) :
    h.arrowIncl hn a w (Sum.inl f) = 0 := rfl

theorem arrowIncl_self (a : Fin k) (w : h.ArrowCoord hn a → ℂ) (p : h.ArrowCoord hn a) :
    h.arrowIncl hn a w (Sum.inr ⟨a, p⟩) = w p := by
  simp [arrowIncl]

theorem arrowIncl_of_ne {a b : Fin k} (hb : b ≠ a) (w : h.ArrowCoord hn a → ℂ)
    (p : h.ArrowCoord hn b) : h.arrowIncl hn a w (Sum.inr ⟨b, p⟩) = 0 := by
  simp [arrowIncl, hb]

variable (ha : ∀ a, (arr a).IsNested)
  (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)

/-- The product of the minors of the other arrows. -/
def otherMinors (a : Fin k) (f : h.OtherCoord hn a) : ℂ :=
  ∏ b : {b // b ≠ a}, (h.baseBundle hn b.1).minors σ u (f b)

/-- The vector of the layer at the zero root and at the entries. -/
def layerVec : Option (c.Entry arr) → h.LayerCoord hn → ℂ
  | none => Sum.elim (fun f => ∏ b, (h.baseBundle hn b).minors σ u (f b)) 0
  | some e => h.arrowIncl hn e.1 <| entryTensor (h.otherMinors hn σ u e.1)
      ((h.valid.srcChain hn (h.arrow e.1) (ha e.1) σ u).stepForm e.2.1.1)
      (minorWedge ((h.baseBundle hn e.1).minors σ u)
        ((h.valid.tgtChain hn (h.arrow e.1) (ha e.1) σ u).stepVec e.2.1.2))

/-- **The vectors are independent.** -/
theorem linearIndependent_layerVec :
    LinearIndependent ℂ (h.layerVec hn ha σ u) := by
  classical
  choose f hf using fun b => Function.ne_iff.1 ((h.baseBundle hn b).minors_ne_zero σ u)
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have hsum : g none • h.layerVec hn ha σ u none +
      ∑ e, g (some e) • h.layerVec hn ha σ u (some e) = 0 := by
    rw [Fintype.sum_option] at hg
    exact hg
  intro o
  cases o with
  | none =>
    have h0 := congrFun hsum (Sum.inl f)
    simp only [layerVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, arrowIncl_inl,
      Sum.elim_inl, Pi.zero_apply, smul_eq_mul, mul_zero, sum_const_zero, add_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_right (prod_ne_zero_iff.2 fun b _ => hf b)
  | some e₀ =>
    obtain ⟨a, ⟨r₀, s₀⟩, hrs⟩ := e₀
    set Cs := h.valid.srcChain hn (h.arrow a) (ha a) σ u
    set Ct := h.valid.tgtChain hn (h.arrow a) (ha a) σ u
    -- the coefficient of an entry, zero above the staircase
    set G : Fin (arr a).srcLen → Fin (arr a).tgtLen → ℂ := fun r s =>
      if hr : (s : ℕ) < (arr a).stair r.succ then g (some ⟨a, (r, s), hr⟩) else 0 with hG
    have hO : h.otherMinors hn σ u a (fun b => f b.1) ≠ 0 :=
      prod_ne_zero_iff.2 fun b _ => hf b.1
    have hp : ∀ x y, ∑ r, ∑ s, G r s *
        (h.otherMinors hn σ u a (fun b => f b.1) * Cs.stepForm r (Pi.single x 1) *
          minorWedge ((h.baseBundle hn a).minors σ u) (Ct.stepVec s) y) = 0 := fun x y => by
      have h0 := congrFun hsum (Sum.inr ⟨a, fun b => f b.1, x, y⟩)
      simp only [layerVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Sum.elim_inr,
        Pi.zero_apply, smul_eq_mul, mul_zero, zero_add] at h0
      rw [Fintype.sum_sigma, sum_eq_single a (fun b _ hb => sum_eq_zero fun e _ => by
        rw [h.arrowIncl_of_ne hn (Ne.symm hb), mul_zero]) (fun hh => absurd (mem_univ a) hh)] at h0
      simp only [arrowIncl_self, entryTensor] at h0
      rw [← Fintype.sum_prod_type' (f := fun r s => G r s * _)]
      refine Eq.trans ?_ h0
      rw [← sum_subtype (univ.filter fun rs : Fin (arr a).srcLen × Fin (arr a).tgtLen =>
        (rs.2 : ℕ) < (arr a).stair rs.1.succ) (by simp) (fun rs => G rs.1 rs.2 *
          (h.otherMinors hn σ u a (fun b => f b.1) * Cs.stepForm rs.1 (Pi.single x 1) *
            minorWedge ((h.baseBundle hn a).minors σ u) (Ct.stepVec rs.2) y)) |>.trans
        (sum_congr rfl fun e _ => by rw [hG]; simp only [dif_pos e.2]), sum_filter]
      exact sum_congr rfl fun rs _ => by
        split_ifs with hr
        · rfl
        · simp [hG, hr]
    have hker : minorWedge ((h.baseBundle hn a).minors σ u) (∑ s, G r₀ s • Ct.stepVec s) = 0 := by
      funext y
      have h1 : ∑ x, Cs.stepVec r₀ x * ∑ r, ∑ s, G r s *
          (h.otherMinors hn σ u a (fun b => f b.1) * Cs.stepForm r (Pi.single x 1) *
            minorWedge ((h.baseBundle hn a).minors σ u) (Ct.stepVec s) y) = 0 :=
        sum_eq_zero fun x _ => by rw [hp x y, mul_zero]
      have hφ : ∀ r, ∑ x, Cs.stepVec r₀ x * Cs.stepForm r (Pi.single x 1) =
          if r = r₀ then 1 else 0 := fun r => by
        rw [← Cs.stepForm_stepVec, LinearMap.pi_apply_eq_sum_univ (Cs.stepForm r)]
        refine sum_congr rfl fun x _ => ?_
        rw [smul_eq_mul]
        congr 2
        funext x'
        rw [Pi.single_apply]
        exact if_congr eq_comm rfl rfl
      simp only [mul_sum] at h1
      rw [sum_comm] at h1
      simp only [sum_comm (γ := X)] at h1
      have h2 : ∑ r, ∑ s, G r s * h.otherMinors hn σ u a (fun b => f b.1) *
          (∑ x, Cs.stepVec r₀ x * Cs.stepForm r (Pi.single x 1)) *
            minorWedge ((h.baseBundle hn a).minors σ u) (Ct.stepVec s) y = 0 := by
        rw [← h1]
        simp only [mul_sum, sum_mul]
        exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring
      simp only [hφ, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_irrel,
        sum_const_zero, sum_ite_eq', mem_univ, if_true] at h2
      simp only [mul_right_comm _ (h.otherMinors hn σ u a fun b => f b.1), ← sum_mul] at h2
      simpa [hO] using h2
    have hspace := mem_echelonSpace_of_minorWedge ((h.baseBundle hn a).isEchelon σ u)
      ((h.baseBundle hn a).numbering σ) hker
    have h3 := Ct.stepForm_eq_zero_of_mem (Fin.zero_le _) (r := s₀) hspace
    simp only [map_sum, map_smul, Ct.stepForm_stepVec, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_univ, if_true] at h3
    simpa [hG, hrs] using h3

/-- The vectors are holomorphic in the parameters. -/
theorem contDiff_layerVec (o : Option (c.Entry arr)) :
    ContDiff ℂ ∞ fun u => h.layerVec hn ha σ u o := by
  refine contDiff_pi.2 fun p => ?_
  cases o with
  | none =>
    cases p with
    | inl f =>
      simp only [layerVec, Sum.elim_inl]
      exact contDiff_prod fun b _ => contDiff_pi.1 ((h.baseBundle hn b).contDiff_minors σ) _
    | inr p => exact contDiff_const
  | some e =>
    obtain ⟨a, ⟨r, s⟩, hrs⟩ := e
    rcases p with f | ⟨b, p⟩
    · exact contDiff_const
    · by_cases hb : b = a
      · subst hb
        simp only [layerVec, arrowIncl_self, entryTensor]
        refine ((contDiff_prod fun b _ =>
          contDiff_pi.1 ((h.baseBundle hn b.1).contDiff_minors σ) _).mul ?_).mul ?_
        · exact (h.valid.optBundle hn (arr b).srcBlock ((arr b).src r.castSucc)).contDiff_residual σ
            (Pi.single p.2.1 1) ((h.valid.srcChain hn (h.arrow b) (ha b) σ 0).gain r)
        · exact contDiff_pi.1 (contDiff_minorWedge ((h.baseBundle hn b).contDiff_minors σ)
            (contDiff_pi.2 fun x => (h.valid.optBundle hn _ ((arr b).tgt s.succ)).contDiff_frame σ
              ((h.valid.tgtChain hn (h.arrow b) (ha b) σ 0).gain s) x)) _
      · simp only [layerVec, h.arrowIncl_of_ne hn hb]
        exact contDiff_const

end IsValidWith

end Configuration

end HodgeRiemann
