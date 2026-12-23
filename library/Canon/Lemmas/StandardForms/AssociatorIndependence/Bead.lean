/-
The bead that corrects a symmetric twist at the caps.
-/
import Canon.Lemmas.StrandChord.ClosedPlat.TurnAll
import Canon.Lemmas.StrandChord.GlueBead
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The bead of a symmetric twist

An invertible symmetric element `F` on two strands which becomes `1` when a strand is deleted
gives, joined by a cap, a bead `b` on one strand that is fixed by turning the strand.  The
inverse square root `g` of `b` is fixed by turning too, and the two copies of `g` at the ends of
a cap cancel the bead.

* `StandardForms.AssociatorIndependence.exists_bead`.
-/

namespace StandardForms.AssociatorIndependence

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R]

/-- Turning the only strand of a formal sum on one strand. -/
noncomputable abbrev turnOne :
    CompletedChordAlgebra R (Fin 1) →ₗ[R] CompletedChordAlgebra R (Fin 1) :=
  glue R (fun a : Fin 1 => (a, 0)) (fun _ => true)

/-- Formal sums on one strand commute with each other. -/
theorem commute_oneStrand (x y : CompletedChordAlgebra R (Fin 1)) : Commute x y := by
  have h := commute_pull_beadOn (R := R) (0 : Fin 1) y x
  rwa [show beadOn (0 : Fin 1) = some from by decide, pull_some] at h

/-- A cap turns a formal sum on its second strand. -/
theorem capGlue_pull_beadOn_one (b : CompletedChordAlgebra R (Fin 1)) :
    capGlue R (pull R (beadOn (1 : Fin 2)) b) = turnOne b := by
  have h := pull_glue R (p := fun s : Fin 1 => (s, 1)) (r := fun _ => true)
    (p' := ![((0 : Fin 1), 0), (0, 1)]) (r' := ![false, true]) (f := beadOn (1 : Fin 2))
    (g := (some : Fin 1 → _)) (fun a b h => (Prod.mk.inj h).1) capGlue_injective ?_ ?_ b
  · rw [pull_some] at h
    refine h.symm.trans ?_
    exact glue_congr_of_supportedOn (p := fun a : Fin 1 => (a, 0))
      (q := fun a : Fin 1 => (a, 1)) (S := Set.univ) (fun a b h => (Prod.mk.inj h).1)
      (fun a b h => (Prod.mk.inj h).1) (fun a _ => rfl)
      (fun a _ b _ _ h => absurd h (lt_irrefl _)) (fun _ _ => rfl)
      (fun d => ChordAlgebra.mem_supportedOn_univ _)
  · intro a s hs
    unfold beadOn at hs
    split_ifs at hs with h1
    subst h1
    obtain rfl := Option.some.inj hs
    exact ⟨rfl, rfl, rfl⟩
  · intro s k _
    exact ⟨1, by simp [beadOn, Subsingleton.elim s 0], Subsingleton.elim _ _⟩

/-- Turning the bead of a cap is the bead of the element with its two strands exchanged. -/
theorem turnOne_capGlue (F : CompletedChordAlgebra R (Fin 2)) :
    turnOne (capGlue R F) = capGlue R (permute R (Equiv.swap 0 1) F) := by
  unfold capGlue
  rw [permute, glue_pull_of_injective (e := ![(1 : Fin 2), 0]) (by decide) capGlue_injective]
  exact glue_glue R capGlue_injective (fun a b h => (Prod.mk.inj h).1) _ _
    (capGlue_injective.comp (by decide)) (fun a => Subsingleton.elim _ _)
    (by decide) (by decide) F

variable [Algebra ℚ R]

/-- Two elements with term `1` in degree `0` whose squares agree are equal, if they commute with
themselves only, as they do. -/
theorem eq_of_mul_self_eq {ι : Type*} [DecidableEq ι] {g h : CompletedChordAlgebra R ι}
    (hg : component (ChordAlgebra.degreePart R ι) 0 g = 1)
    (hh : component (ChordAlgebra.degreePart R ι) 0 h = 1) (e : g * g = h * h) : g = h := by
  have e2 : log g + log g = log h + log h := by
    rw [← log_mul hg hg (Commute.refl g), ← log_mul hh hh (Commute.refl h), e]
  have e3 := congrArg (fun x => algebraMap ℚ R 2⁻¹ • x) e2
  simp only [smul_add, ← add_smul, ← map_add] at e3
  rw [show (2⁻¹ : ℚ) + 2⁻¹ = 1 by norm_num, map_one, one_smul, one_smul] at e3
  rw [← exp_log hg, ← exp_log hh, e3]

/-- **The bead.**  For a symmetric invertible `F` on two strands which becomes `1` when a strand
is deleted there is a unit on one strand with term `1` in degree `0`, fixed by turning, whose
square cancels the bead of `F` at a cap. -/
theorem exists_bead (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) (hd : delete R 0 F.val = 1) :
    ∃ g : (CompletedChordAlgebra R (Fin 1))ˣ,
      component (ChordAlgebra.degreePart R (Fin 1)) 0 g.val = 1 ∧
        turnOne g.val = g.val ∧ g.val * g.val * capGlue R F.val = 1 := by
  set b := capGlue R F.val with hbdef
  have h0 : component (ChordAlgebra.degreePart R (Fin 1)) 0 b = 1 := by
    rw [hbdef, component_capGlue, component_zero_eq_one_of_pull_eq_one R _ hd,
      ← map_one (ChordAlgebra.of R (Fin 2))]
    show ChordAlgebra.glue R _ _ (ChordAlgebra.of R (Fin 2) 1) = 1
    rw [map_one, ChordAlgebra.glue_one capGlue_injective]
  set c := algebraMap ℚ R (-2⁻¹) • log b with hcdef
  have hc : component (ChordAlgebra.degreePart R (Fin 1)) 0 c = 0 := by
    rw [hcdef, map_smul, component_zero_log, smul_zero]
  have hsq : exp c * exp c * b = 1 := by
    rw [← exp_add hc hc (Commute.refl c)]
    have : c + c = -log b := by
      rw [hcdef, ← add_smul, ← map_add, show (-2⁻¹ : ℚ) + -2⁻¹ = -1 by norm_num, map_neg, map_one,
        neg_one_smul]
    rw [this]
    conv_lhs => arg 2; rw [← exp_log h0]
    rw [(commute_oneStrand _ _).eq, exp_mul_exp_neg (component_zero_log b)]
  obtain ⟨u, hu⟩ := isUnit_of_component_zero_eq_one (exp c) (component_zero_exp c)
  refine ⟨u, hu ▸ component_zero_exp c, ?_, hu ▸ hsq⟩
  have hb : turnOne b = b := by rw [hbdef, turnOne_capGlue, hsym]
  have h0t : component (ChordAlgebra.degreePart R (Fin 1)) 0 (turnOne u.val) = 1 := by
    rw [component_glue, hu, component_zero_exp,
      ChordAlgebra.glue_one (fun _ _ h => (Prod.mk.inj h).1)]
  refine eq_of_mul_self_eq h0t (hu ▸ component_zero_exp c) ?_
  have h1 : turnOne u.val * turnOne u.val * b = 1 := by
    have h := congrArg turnOne (hu ▸ hsq : u.val * u.val * b = 1)
    rw [glue_turnAll_mul, glue_turnAll_mul, glue_turnAll_one, hb,
      (commute_oneStrand b _).eq] at h
    exact h
  have h2 : u.val * u.val * b = 1 := hu ▸ hsq
  calc turnOne u.val * turnOne u.val
      = turnOne u.val * turnOne u.val * (b * (u.val * u.val)) := by
        rw [(commute_oneStrand b _).eq, h2, mul_one]
    _ = u.val * u.val := by rw [← mul_assoc, h1, one_mul]

end StandardForms.AssociatorIndependence
