/-
Framings of bundles of strands: framed tangles without nodes are classified, up to isotopy with
free ends, by the framing numbers of their arcs.
-/
import Canon.Lemmas.Tangle.MorseOneStrands
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.StrandArc
import Canon.Lemmas.Reidemeister.Smooth.DividedDifference

/-!
# Framings of bundles of strands

A tangle whose diagram reads as the empty word is a bundle of strands: every arc runs from one
face of the box to the other and the height is strictly monotone along it.

* `FramedTangleB.IsSmoothFamily.twistArcs`: further turns of the framing along the arcs of a
  smooth family of framed tangles give a smooth family.
* `TangleB.IsReparamVia.endsMatch`: a change of parametrisation matches the end points by its
  bijection between the arcs.
* `FramedTangleB.framingNumber_eq_zero_of_isStrandArc`: the blackboard framing does not turn
  along a strand.
* `FramedTangleB.freeEndIsotopic_of_isMorseWord_nil_of_framingNumber_eq`: two framed bundles of
  strands with the same word on the bottom line are isotopic with free ends as soon as their
  framing numbers correspond under every matching of their end points.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A change of parametrisation matches the end points by its bijection between the arcs. -/
theorem IsReparamVia.endsMatch {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (h : T.IsReparamVia T' σ τ φ ψ) : T.EndsMatch T' σ := by
  refine endsMatch_of_endPoint_eq h.height_eq ?_
  rintro ⟨i, b⟩
  cases b
  · show T'.arc (σ i) 0 = T.arc i 0
    rw [h.arc_eq i (left_mem_Icc.2 zero_le_one), h.arc_zero]
  · show T'.arc (σ i) 1 = T.arc i 1
    rw [h.arc_eq i (right_mem_Icc.2 zero_le_one), h.arc_one]

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- Further turns of the framing along the arcs of the members of a smooth family of framed
tangles give a smooth family of framed tangles. -/
theorem IsSmoothFamily.twistArcs {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (k : Fin a → ℤ) : IsSmoothFamily fun s => (F s).twistArcs k := by
  refine ⟨hF.1, fun i => ?_, hF.2.2⟩
  have hν : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arcFrame i p.2 := hF.2.1 i
  have hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv ((F p.1).arc i) p.2 :=
    Reidemeister.Smooth.contDiff_deriv_snd (c := fun s => (F s).arc i) (hF.1.2.2.1 i)
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * k i * p.2 :=
    contDiff_const.mul contDiff_snd
  exact ((Real.contDiff_cos.comp hθ).smul hν).add
    ((Real.contDiff_sin.comp hθ).smul (TangleB.Curve.contDiff_cross_comp hτ hν))

/-- **The blackboard framing does not turn along a strand.** If the `i`-th arc of a framed
tangle carries the blackboard framing `(0, -1, 0)` and the height is strictly monotone along
it, its framing number is `0`. -/
theorem framingNumber_eq_zero_of_isStrandArc (T : FramedTangleB a c) (i : Fin a) {d : Bool}
    (hd : T.toTangleB.IsStrandArc i d)
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame i t = (0, -1, 0)) : T.framingNumber i = 0 :=
  T.framingNumber_eq_zero_of_blackboard i hframe fun _ ht _ ht' _ hz =>
    hd.eq_of_height_eq ht ht' hz

/-- **Framed bundles of strands are classified by their framing numbers.** Let `X` and `Y` be
framed tangles whose diagrams read as the empty word, with the same word of signs on the bottom
line. If their framing numbers correspond under every bijection between their arcs that matches
the end points - the faces on which they lie and their left-to-right order - then `X` and `Y`
are isotopic with free ends. -/
theorem freeEndIsotopic_of_isMorseWord_nil_of_framingNumber_eq {X Y : FramedTangleB a c}
    (hX : X.toTangleB.IsMorseWord []) (hY : Y.toTangleB.IsMorseWord [])
    (hb : X.botWord = Y.botWord)
    (hfn : ∀ σ : Equiv.Perm (Fin a), X.toTangleB.EndsMatch Y.toTangleB σ →
      ∀ i, Y.framingNumber (σ i) = X.framingNumber i) : X.FreeEndIsotopic Y := by
  obtain ⟨T₁, hres, F, hF, h0, h1, hvel, hc⟩ := hX.exists_isSmoothFamily_of_nil hY hb
  subst hc
  obtain ⟨f, g, hfg⟩ := hres
  have hf := hfg.diffeo_fst
  have hg := hfg.diffeo_snd
  have hf0 := hfg.fst_zero
  have hg0 := hfg.snd_zero
  have e : T₁ = X.toTangleB.rescale f g hf hg hf0 hg0 := hfg.eq_rescale
  clear hfg
  subst e
  -- the first framed tangle in the box of the second, over the first member of the family
  obtain ⟨X₂, hX₂, hr₂⟩ := (X.rescale f g hf hg hf0 hg0).exists_isReparam_toTangle_eq h0
  have hr₂' := hr₂
  obtain ⟨σ₀, τ₀, φ₀, ψ₀, hv₀, hA₀, -⟩ := hr₂'
  choose k hk using X.exists_int_framingNumber
  -- the blackboard framings of the family, with the turns of the first tangle
  have harc : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv ((F s).arc i) t).1 ≠ 0 ∨ (deriv ((F s).arc i) t).2.2 ≠ 0 :=
    fun s i t ht => Or.inr (hvel s i t ht)
  have hcirc : ∀ s (j : Fin 0) t,
      (deriv ((F s).circle j) t).1 ≠ 0 ∨ (deriv ((F s).circle j) t).2.2 ≠ 0 :=
    fun _ j => j.elim0
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → FramedTangleB a 0, Φ = fun s =>
      (blackboard (F s) (harc s) (hcirc s)).twistArcs fun j => k (σ₀.symm j) := ⟨_, rfl⟩
  have hΦs : IsSmoothFamily Φ := by
    rw [hΦ]
    exact (isSmoothFamily_blackboard hF harc hcirc).twistArcs _
  have hΦt : ∀ s, (Φ s).toTangleB = F s := fun s => by rw [hΦ]; rfl
  have hΦn : ∀ s j, (Φ s).framingNumber j = k (σ₀.symm j) := by
    intro s j
    obtain ⟨d, hd⟩ := (F s).exists_isStrandArc j (hvel s j)
    rw [hΦ]
    show ((blackboard (F s) (harc s) (hcirc s)).twistArcs _).framingNumber j = _
    rw [framingNumber_twistArcs,
      framingNumber_eq_zero_of_isStrandArc _ j (d := d) hd fun _ _ => rfl, zero_add]
  have e₂ : X₂.FixedEndIsotopic (Φ 0) := by
    refine fixedEndIsotopic_of_framingNumber_eq (hX₂.trans (hΦt 0).symm) (fun j => j.elim0)
      fun j => ?_
    obtain ⟨i, rfl⟩ := σ₀.surjective j
    rw [hΦn, Equiv.symm_apply_apply, framingNumber_eq_of_isReparamVia hv₀ hA₀ i, ← hk i]
    exact framingNumber_eq_of_rescale hf hg i (fun _ _ => rfl) fun _ _ => rfl
  -- the last member of the family, over the second tangle
  obtain ⟨Y₂, hY₂, hr₁⟩ := (Φ 1).exists_isReparam_toTangle_eq (X := Y.toTangleB)
    (by rw [hΦt]; exact h1)
  have hr₁' := hr₁
  obtain ⟨σ₁, τ₁, φ₁, ψ₁, hv₁, hA₁, -⟩ := hr₁'
  -- the end points match along the way
  have hm : X.toTangleB.EndsMatch Y.toTangleB (σ₀.trans σ₁) := by
    have m1 : X.toTangleB.EndsMatch (X.rescale f g hf hg hf0 hg0).toTangleB (Equiv.refl _) :=
      TangleB.IsRescaling.endsMatch ⟨f, g, TangleB.isRescalingVia_rescale _ hf hg hf0 hg0⟩
    have m2 := hv₀.endsMatch
    have m3 := hF.endsMatch 1
    have m4 := hv₁.endsMatch
    rw [hX₂] at m2
    rw [hΦt, hY₂] at m4
    simpa using ((m1.trans m2).trans m3).trans m4
  have e₃ : Y₂.FixedEndIsotopic Y := by
    refine fixedEndIsotopic_of_framingNumber_eq hY₂ (fun j => j.elim0) fun j => ?_
    obtain ⟨j', rfl⟩ := σ₁.surjective j
    obtain ⟨i, rfl⟩ := σ₀.surjective j'
    rw [framingNumber_eq_of_isReparamVia hv₁ hA₁ (σ₀ i), hΦn, Equiv.symm_apply_apply, ← hk i]
    exact (hfn _ hm i).symm
  have i₁ : X.FreeEndIsotopic X₂ :=
    ⟨_, isRescaling_rescale X hf hg hf0 hg0, fun _ => X₂, isSmoothFamily_const X₂, hr₂,
      IsReparam.refl X₂⟩
  have i₂ : (Φ 0).FreeEndIsotopic Y₂ :=
    ⟨Φ 0, IsRescaling.refl _, Φ, hΦs, IsReparam.refl _, hr₁⟩
  exact (i₁.trans e₂.isotopic.freeEndIsotopic).trans (i₂.trans e₃.isotopic.freeEndIsotopic)

end FramedTangleB
