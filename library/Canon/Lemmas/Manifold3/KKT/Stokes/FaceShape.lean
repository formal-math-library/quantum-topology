/-
The shape of the limit forms on a face and the faces on which the flux vanishes.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.EdgeFormPerm
import Canon.Lemmas.Manifold3.KKT.Stokes.RadialFubini
import Canon.Lemmas.Manifold3.KKT.Stokes.ScaledLimit
import Mathlib.Data.Real.Sign

/-!
# The flux on a face

In the coordinates of a division into blocks the limit form of an edge inside a finite block sees
the parameter, the place of the block and the ray of the difference of the offsets, that of an
edge between blocks sees the places, and that of an edge at the block of the point at infinity
sees only the ray of the offsets there.  So every one of them kills the radial vector of the
offsets, the flux sees a differential only there, and it vanishes as soon as there are two blocks
or a block at infinity.

## Main definitions

* `Manifold3.KKT.BlockMap.Invisible`: the vectors that an edge does not see.
* `Manifold3.KKT.BlockMap.HasFaceShape`: the shape of the limit forms.
* `Manifold3.KKT.BlockMap.eulerFlux`: the flux of a differential equal to one on the radial vector.

## Main results

* `Manifold3.KKT.BlockMap.fluxDensity_eq_zero_of_none`
* `Manifold3.KKT.BlockMap.fluxDensity_eq_zero_of_two_blocks`

This file contains lemmas and auxiliary definitions only.
-/

open Set Jacobi.PointClusters

noncomputable section

namespace Manifold3.KKT

/-- The forms of the slots given by forms of the pairs of points. -/
def pairForms {m : ℕ} (p : Fin m × Fin 3 → Fin m × Fin 3)
    (γ : Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (h : Fin m × Fin 3) :
    ℝ × (Fin m → R3) → (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ :=
  γ h.1 (p h).1

/-- Scalars on the forms come out as their product. -/
theorem edgeForm_smul_forms {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M]
    [Module ℝ M] {p : H → H} {T : Finset H} (hp : Function.Involutive p)
    (hT : ∀ h, h ∈ T ↔ p h ∉ T) (c : H → ℝ) (β : H → M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (w : H → M) :
    edgeForm hp hT (fun h => c h • β h) w = (∏ h ∈ T, c h) * edgeForm hp hT β w := by
  simp only [edgeForm_apply, Finset.mul_sum, LinearMap.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- A differential that is one on a given configuration vector. -/
def radialDual {m : ℕ} (e : Fin m → R3) : (Fin m → R3) →L[ℝ] ℝ :=
  (∑ v, inner ℝ (e v) (e v))⁻¹ • ∑ v, (innerSL ℝ (e v)).comp (ContinuousLinearMap.proj v)

theorem radialDual_self {m : ℕ} {e : Fin m → R3} (he : e ≠ 0) : radialDual e e = 1 := by
  have h : (0 : ℝ) < ∑ v, inner ℝ (e v) (e v) := by
    obtain ⟨v, hv⟩ : ∃ v, e v ≠ 0 := Function.ne_iff.1 he
    exact Finset.sum_pos' (fun v _ => real_inner_self_nonneg)
      ⟨v, Finset.mem_univ _, real_inner_self_pos.2 hv⟩
  simp only [radialDual, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
  exact inv_mul_cancel₀ h.ne'

namespace BlockMap

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} (f : BlockMap cl)

/-- The vectors that an edge between `a` and `b` does not see at the offsets `q`. -/
def Invisible (q : Fin m → R3) (a b : Option (Fin m)) (w : ℝ × (Fin m → R3)) : Prop :=
  if f.first a = none ∨ f.first b = none then
    ∃ c : ℝ, (f.first a = none → f.offset a w.2 = c • f.offset a q) ∧
      (f.first b = none → f.offset b w.2 = c • f.offset b q)
  else w.1 = 0 ∧ position (f.first a) w.2 = 0 ∧ position (f.first b) w.2 = 0 ∧
    (f.first a = f.first b → ∃ c : ℝ, f.offsetVector (a, b) w.2 = c • f.offsetVector (a, b) q)

omit [DecidableEq ι] in
theorem Invisible.symm {q : Fin m → R3} {a b : Option (Fin m)} {w : ℝ × (Fin m → R3)}
    (h : f.Invisible q a b w) : f.Invisible q b a w := by
  unfold Invisible at h ⊢
  split_ifs at h with hn
  · obtain ⟨c, h1, h2⟩ := h
    rw [if_pos hn.symm]
    exact ⟨c, h2, h1⟩
  · rw [if_neg fun h' => hn h'.symm]
    obtain ⟨h0, h1, h2, h3⟩ := h
    refine ⟨h0, h2, h1, fun e => ?_⟩
    obtain ⟨c, hc⟩ := h3 e.symm
    refine ⟨c, ?_⟩
    simp only [offsetVector, sub_apply] at hc ⊢
    rw [← neg_sub, hc, ← smul_neg, neg_sub]

/-- The limit forms of the pairs have the shape of a face. -/
structure HasFaceShape
    (γ : Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (I : Set ℝ) (U : Set (Fin m → R3)) : Prop where
  /-- The two orders of a pair agree, the arguments exchanged. -/
  symm : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ a b, a ≠ b → ∀ x y,
    γ b a (t, q) x y = γ a b (t, q) y x
  /-- An edge does not see its invisible vectors. -/
  killed : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ a b, a ≠ b → ∀ w,
    f.Invisible q (some a) (some b) w → γ a b (t, q) w = 0
  /-- The edges inside a finite block are one odd function of place and ray. -/
  inner : ∀ t ∈ I, ∀ a b a' b' : Fin m, a ≠ b → a' ≠ b' →
    f.first (some b) = f.first (some a) → f.first (some a') = f.first (some a) →
    f.first (some b') = f.first (some a) → f.first (some a) ≠ none →
    ∀ (g : (Fin m → R3) →L[ℝ] Fin m → R3) (σ : ℝ), σ ≠ 0 →
      (∀ w, position (f.first (some a)) (g w) = position (f.first (some a)) w ∧
        f.offsetVector (some a', some b') (g w) = σ • f.offsetVector (some a, some b) w) →
      ∀ q ∈ f.genericSet U, g q ∈ f.genericSet U → ∀ x y,
        γ a' b' (t, g q) (x.1, g x.2) (y.1, g y.2) = Real.sign σ * γ a b (t, q) x y
  /-- The edges between two finite blocks are one function of the two places. -/
  cross : ∀ t ∈ I, ∀ a b a' b' : Fin m, f.first (some a) ≠ f.first (some b) →
    f.first (some a) ≠ none → f.first (some b) ≠ none →
    f.first (some a') = f.first (some a) → f.first (some b') = f.first (some b) →
    ∀ g : (Fin m → R3) →L[ℝ] Fin m → R3,
      (∀ w, position (f.first (some a)) (g w) = position (f.first (some a)) w ∧
        position (f.first (some b)) (g w) = position (f.first (some b)) w) →
      ∀ q ∈ f.genericSet U, g q ∈ f.genericSet U → ∀ x y,
        γ a' b' (t, g q) (x.1, g x.2) (y.1, g y.2) = γ a b (t, q) x y

omit [DecidableEq ι] in
theorem offset_movedPart (a : Option (Fin m)) (q : Fin m → R3) :
    f.offset a (f.movedPart q) = f.offset a q := by
  cases a with
  | none => simp [offset, first_none]
  | some v =>
    by_cases h : f.first (some v) = some v
    · simp [offset, h]
    · rw [offset, if_neg h, position_apply, position_apply]
      simp [movedPart, dilation, h]

omit [DecidableEq ι] in
theorem position_movedPart (a : Option (Fin m)) (q : Fin m → R3) :
    position (f.first a) (f.movedPart q) = 0 := by
  have h := f.idem a
  cases hb : f.first a with
  | none => simp [position_apply]
  | some v =>
    rw [hb] at h
    simp [position_apply, movedPart, dilation, h]

omit [DecidableEq ι] in
theorem invisible_movedPart (q : Fin m → R3) (a b : Option (Fin m)) :
    f.Invisible q a b ((0 : ℝ), f.movedPart q) := by
  unfold Invisible
  split_ifs
  · exact ⟨1, fun _ => by simp [offset_movedPart], fun _ => by simp [offset_movedPart]⟩
  · exact ⟨rfl, f.position_movedPart a q, f.position_movedPart b q,
      fun _ => ⟨1, by simp [offsetVector, offset_movedPart]⟩⟩

/-- In generic offsets a moved point has a nonzero offset. -/
theorem offset_ne_zero {U : Set (Fin m → R3)} {q : Fin m → R3} (hq : q ∈ f.genericSet U)
    {a : Option (Fin m)} (ha : f.first a ≠ a) : f.offset a q ≠ 0 := by
  rw [← offsetVector_first]
  exact hq.2.1 _ (Finset.mem_filter.2
    ⟨(mem_clusterPairs cl).2 ⟨Ne.symm ha, (f.cluster a).symm⟩, (f.idem a).symm⟩)

theorem movedPart_ne_zero {U : Set (Fin m → R3)} (hf : f.Nontrivial) {q : Fin m → R3}
    (hq : q ∈ f.genericSet U) : f.movedPart q ≠ 0 := by
  obtain ⟨a, ha⟩ := hf
  refine fun h => f.offset_ne_zero hq ha ?_
  rw [← offset_movedPart, h, map_zero]

/-- The flux of a differential that is one on the radial vector. -/
def eulerFlux {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
    (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (γ : Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (t : ℝ) (q : Fin m → R3) : ℝ :=
  fluxDensity hp hT (pairForms p γ) (t, q) (radialDual (f.movedPart q))

variable {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
  (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (hloop : ∀ h, (p h).1 ≠ h.1)
  {γ : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} (hγ : f.HasFaceShape γ I U) {t : ℝ} (ht : t ∈ I)
  {q : Fin m → R3} (hq : q ∈ f.genericSet U)

include hloop hγ ht hq

omit hp hT in
/-- A vector invisible to every edge is killed by all forms, on both sides. -/
theorem formsAt_killed {w : ℝ × (Fin m → R3)}
    (hw : ∀ h, f.Invisible q (some h.1) (some (p h).1) w) (h : Fin m × Fin 3)
    (x : ℝ × (Fin m → R3)) :
    formsAt (pairForms p γ) (t, q) h w x = 0 ∧ formsAt (pairForms p γ) (t, q) h x w = 0 := by
  simp only [formsAt_apply, pairForms]
  refine ⟨by rw [hγ.killed t ht q hq _ _ (hloop h).symm _ (hw h)]; rfl, ?_⟩
  rw [← hγ.symm t ht q hq h.1 (p h).1 (hloop h).symm,
    hγ.killed t ht q hq _ _ (hloop h) _ ((hw h).symm f)]
  rfl

/-- The radial vectors of two blocks are independent and killed. -/
theorem fluxDensity_eq_zero_of_two_blocks {a b : Option (Fin m)} (ha : f.first a ≠ a)
    (hb : f.first b ≠ b) (hab : f.first a ≠ f.first b) (ℓ : (Fin m → R3) →L[ℝ] ℝ) :
    fluxDensity hp hT (pairForms p γ) (t, q) ℓ = 0 := by
  -- the radial vector of one block
  set e : Option (Fin m) → Fin m → R3 := fun B u =>
    if f.first (some u) = B then f.movedPart q u else 0 with he
  have hoff : ∀ B d, f.offset d (e B) = if f.first d = B then f.offset d q else 0 := fun B d => by
    cases d with
    | none => simp [offset, first_none]
    | some u =>
      by_cases h : f.first (some u) = some u
      · simp [offset, h]
      · rw [offset, if_neg h, position_apply, position_apply]
        have hmv : f.movedPart q u = q u := by simp [movedPart, dilation, h]
        simp only [he, Option.elim_some, hmv]
  have hpos : ∀ B d, position (f.first d) (e B) = 0 := fun B d => by
    have h := f.idem d
    cases hd : f.first d with
    | none => simp [position_apply]
    | some u =>
      rw [hd] at h
      simp [position_apply, he, movedPart, dilation, h]
  have hinv : ∀ B h, f.Invisible q (some h.1) (some (p h).1) ((0 : ℝ), e B) := fun B h => by
    unfold Invisible
    split_ifs with hn
    · by_cases hB : B = none
      · exact ⟨1, fun h1 => by simp [hoff, h1, hB], fun h1 => by simp [hoff, h1, hB]⟩
      · exact ⟨0, fun h1 => by simp [hoff, h1, Ne.symm hB],
          fun h1 => by simp [hoff, h1, Ne.symm hB]⟩
    · refine ⟨rfl, hpos B _, hpos B _, fun e' => ?_⟩
      refine ⟨if f.first (some h.1) = B then 1 else 0, ?_⟩
      simp only [offsetVector, sub_apply, hoff, ← e']
      split_ifs <;> simp
  refine DFunLike.congr_fun (fluxForm_eq_zero_of_two_killed hp hT _ (slotBasis m) _
    (v := e (f.first a)) (v' := e (f.first b)) ?_
    (fun h _ x => ⟨(f.formsAt_killed hloop hγ ht hq (hinv _) h x).1,
      (f.formsAt_killed hloop hγ ht hq (hinv _) h x).1⟩)
    fun h _ x => ⟨(f.formsAt_killed hloop hγ ht hq (hinv _) h x).2,
      (f.formsAt_killed hloop hγ ht hq (hinv _) h x).2⟩) _
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h1 := congrArg (f.offset a) hxy
  have h2 := congrArg (f.offset b) hxy
  simp only [map_add, map_smul, hoff, map_zero, if_true, if_neg hab, if_neg (Ne.symm hab),
    smul_zero, add_zero, zero_add, smul_eq_zero] at h1 h2
  exact ⟨h1.resolve_right (f.offset_ne_zero hq ha), h2.resolve_right (f.offset_ne_zero hq hb)⟩

/-- A block with the point at infinity kills the flux: the edges there see too little. -/
theorem fluxDensity_eq_zero_of_none {v : Fin m} (hv : f.first (some v) = none)
    (ℓ : (Fin m → R3) →L[ℝ] ℝ) : fluxDensity hp hT (pairForms p γ) (t, q) ℓ = 0 := by
  classical
  let S := {u : Fin m // f.first (some u) = none}
  set Q : Fin m × Fin 3 → Prop :=
    fun h => f.first (some h.1) = none ∨ f.first (some (p h).1) = none with hQ
  set q' : S → R3 := fun u => q u.1 with hq'
  set Λ : ℝ × (Fin m → R3) →ₗ[ℝ] (S → R3) ⧸ (ℝ ∙ q') :=
    (ℝ ∙ q').mkQ ∘ₗ LinearMap.funLeft ℝ R3 (Subtype.val : S → Fin m) ∘ₗ
      LinearMap.snd ℝ ℝ (Fin m → R3) with hΛ
  refine DFunLike.congr_fun (fluxForm_eq_zero_of_rank hp hT _ _ (Q := Q) (fun h hh => ?_) Λ ?_
    fun h _ hh x y hx => ?_) _
  · simpa only [hQ, hp h] using hh.symm
  · have hne : q' ≠ 0 := Function.ne_iff.2 ⟨⟨v, hv⟩, fun h0 => f.offset_ne_zero hq
      (show f.first (some v) ≠ some v by simp [hv]) (by simpa [offset, hv, position_apply] using h0)⟩
    have hdim := Submodule.finrank_quotient_add_finrank (ℝ ∙ q')
    rw [finrank_span_singleton hne, Module.finrank_pi_fintype] at hdim
    have hcard : Fintype.card (S × Fin 3) ≤ Fintype.card {h // Q h} :=
      Fintype.card_le_of_injective (fun c => ⟨(c.1.1, c.2), Or.inl c.1.2⟩) fun c d he => by
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
        exact Prod.ext (Subtype.ext he.1) he.2
    simp only [finrank_euclideanSpace_fin, Finset.sum_const, smul_eq_mul, Finset.card_univ]
      at hdim
    rw [Fintype.card_prod, Fintype.card_fin] at hcard
    omega
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    have hinv : f.Invisible q (some h.1) (some (p h).1) x := by
      unfold Invisible
      rw [if_pos hh]
      refine ⟨c, fun h1 => ?_, fun h1 => ?_⟩
      · simpa [offset, h1, position_apply] using (congrFun hc ⟨h.1, h1⟩).symm
      · simpa [offset, h1, position_apply] using (congrFun hc ⟨(p h).1, h1⟩).symm
    simp only [formsAt_apply, pairForms]
    refine ⟨by rw [hγ.killed t ht q hq _ _ (hloop h).symm _ hinv]; rfl, ?_⟩
    rw [← hγ.symm t ht q hq h.1 (p h).1 (hloop h).symm,
      hγ.killed t ht q hq _ _ (hloop h) _ (hinv.symm f)]
    rfl

omit hloop hγ ht hq in
/-- The offsets of one vertex of a block moved against the others. -/
def relShift (v : Fin m) : R3 →L[ℝ] Fin m → R3 :=
  ContinuousLinearMap.pi fun u =>
    if f.first (some u) = f.first (some v) ∧ f.first (some u) ≠ some u then
      (if u = v then ContinuousLinearMap.id ℝ R3 else 0) -
        (if f.first (some v) = some v then ContinuousLinearMap.id ℝ R3 else 0)
    else 0

omit hloop hγ ht hq [DecidableEq ι] in
theorem offset_relShift {v : Fin m} (hv : f.first (some v) ≠ none) (a : Option (Fin m)) (c : R3) :
    f.offset a (f.relShift v c) = if f.first a = f.first (some v) then
      (if a = some v then c else 0) - (if f.first (some v) = some v then c else 0) else 0 := by
  cases a with
  | none => simp [offset, first_none, Ne.symm hv]
  | some u =>
    by_cases h : f.first (some u) = some u
    · rw [offset, if_pos h, zero_apply, h]
      by_cases hA : some u = f.first (some v)
      · rw [if_pos hA, ← hA]
        by_cases hv' : some u = some v <;> simp [hv']
      · rw [if_neg hA]
    · by_cases hu : f.first (some u) = f.first (some v)
      · rw [offset, if_neg h, if_pos hu, position_apply]
        simp only [Option.elim_some, relShift, ContinuousLinearMap.pi_apply,
          if_pos (And.intro hu h), sub_apply, Option.some_inj]
        split_ifs <;> simp
      · rw [offset, if_neg h, if_neg hu, position_apply]
        simp [relShift, hu]

omit hloop hγ ht hq [DecidableEq ι] in
theorem position_relShift (v : Fin m) (a : Option (Fin m)) (c : R3) :
    position (f.first a) (f.relShift v c) = 0 := by
  have h := f.idem a
  cases ha : f.first a with
  | none => simp [position_apply]
  | some u =>
    rw [ha] at h
    simp [position_apply, relShift, h]

omit hloop hγ ht hq [DecidableEq ι] in
theorem offsetVector_relShift {v : Fin m} (hv : f.first (some v) ≠ none) {a b : Option (Fin m)}
    (hab : f.first a = f.first b) (c : R3) : f.offsetVector (a, b) (f.relShift v c) =
      (if a = some v then c else 0) - if b = some v then c else 0 := by
  simp only [offsetVector, sub_apply, f.offset_relShift hv, ← hab]
  by_cases h : f.first a = f.first (some v)
  · simp [h]
  · have h1 : a ≠ some v := fun e => h (e ▸ rfl)
    have h2 : b ≠ some v := fun e => h (hab.trans (e ▸ rfl))
    simp [h, h1, h2]

end BlockMap

end Manifold3.KKT

end
