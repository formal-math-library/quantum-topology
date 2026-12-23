import Canon.Lemmas.Associator.PentagonHexagon.LowDegree
import Canon.Lemmas.Links2.ClosedBraid.Terms
import Canon.Lemmas.FurtherTheorems.Furusho.Parameter
import Canon.Lemmas.RefinedNotions.HorizontalAssociator.Basic
import Canon.Lemmas.StandardForms.AssociatorIndependence.DegreeOne
import Canon.Lemmas.StrandChord.ChordIndependence
import Canon.Lemmas.StrandChord.KZLowDegree

/-!
# The hexagon equation in degree two

Let `Φ = φ(t₁₂, t₂₃)` for a group-like series `φ(A, B)`, and let `R = 1 + u / 2 + …` on two
strands. The positive hexagon equation of the pair `(Φ, R)` gives the coefficient of the word `AB`
in `φ`: the difference of the equation and its image under the exchange of the first two strands
does not contain the term of degree two of `R`.

## Main results

* `RefinedNotions.IsAssociatorPair.coeff_eq`: the word `AB` has the coefficient `-1 / 24` in `φ`.
-/

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion
open StrandChord.Diagram (chord)
open Published2.ClosedBraid.Terms (component_two_mul component_mul_mul)

namespace RefinedNotions

variable {K : Type*} [Field K]

/-- The term of degree two of a product of five series that begin with `1`, of which the first, the
third and the last have no term of degree one. -/
theorem component_two_mul_five {ι : Type*} [DecidableEq ι] {u r v s w : CompletedChordAlgebra K ι}
    (u0 : component (ChordAlgebra.degreePart K ι) 0 u = 1)
    (u1 : component (ChordAlgebra.degreePart K ι) 1 u = 0)
    (r0 : component (ChordAlgebra.degreePart K ι) 0 r = 1)
    (v0 : component (ChordAlgebra.degreePart K ι) 0 v = 1)
    (v1 : component (ChordAlgebra.degreePart K ι) 1 v = 0)
    (s0 : component (ChordAlgebra.degreePart K ι) 0 s = 1)
    (w0 : component (ChordAlgebra.degreePart K ι) 0 w = 1)
    (w1 : component (ChordAlgebra.degreePart K ι) 1 w = 0) :
    component (ChordAlgebra.degreePart K ι) 2 (u * r * v * s * w) =
      component (ChordAlgebra.degreePart K ι) 2 u + component (ChordAlgebra.degreePart K ι) 2 v +
        component (ChordAlgebra.degreePart K ι) 2 w + component (ChordAlgebra.degreePart K ι) 2 r +
          component (ChordAlgebra.degreePart K ι) 2 s +
            component (ChordAlgebra.degreePart K ι) 1 r *
              component (ChordAlgebra.degreePart K ι) 1 s := by
  obtain ⟨h1, h2⟩ := component_mul_mul u0 u1 r0 v0 v1
  have h0 : component (ChordAlgebra.degreePart K ι) 0 (u * r * v) = 1 := by
    rw [component_zero_mul, component_zero_mul, u0, r0, v0, one_mul, one_mul]
  have h0' : component (ChordAlgebra.degreePart K ι) 0 (u * r * v * s) = 1 := by
    rw [component_zero_mul, h0, s0, one_mul]
  rw [component_two_mul h0' w0, w1, mul_zero, add_zero, component_two_mul h0 s0, h1, h2]
  abel

/-- A series in two letters whose value at the chords `t₁₂`, `t₂₃` has no term of degree one has
none itself. -/
theorem component_one_eq_zero_of_evalChords {φ : KV.Ass K (Fin 2)}
    (h : component (ChordAlgebra.degreePart K (Fin 3)) 1 (evalChords K 1 φ) = 0) :
    component (FreeAlgebra.gradedPart K (Fin 2)) 1 φ = 0 := by
  have hm := component_mem (𝒜 := FreeAlgebra.gradedPart K (Fin 2)) 1 φ
  rw [FreeAlgebra.gradedPart, pow_one, Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  rw [evalChords, component_map, ← hc, Fin.sum_univ_two] at h
  have e := ChordAlgebra.smul_chord_add_eq_zero (R := K) (x := c 0) (y := 0) (z := c 1)
    (by simpa using h)
  rw [← hc, Fin.sum_univ_two, e.1, e.2.2, zero_smul, zero_smul, add_zero]

/-- If the value of a group-like series `φ(A, B)` at the chords `t₁₂`, `t₂₃` is an associator, with
some `R = 1 + u / 2 + …`, then the word `AB` has the coefficient `-1 / 24` in `φ`. -/
theorem IsAssociatorPair.coeff_eq [CharZero K] {φ : KV.Ass K (Fin 2)}
    {R : CompletedChordAlgebra K (Fin 2)} (hG : Associator.IsGroupLike φ)
    (h : IsAssociatorPair (evalChords K 1 φ) R)
    (hR : component (ChordAlgebra.degreePart K (Fin 2)) 1 R =
      (1 / 2 : K) • ChordAlgebra.of K (Fin 2) (chord 0 1)) :
    24 * KV.Ass.coeff [0, 1] φ = -1 := by
  have h0 := h.isGroupLike.component_zero
  have h1 := StandardForms.AssociatorIndependence.component_one_eq_zero_of_delete h.delete_eq_one
  obtain ⟨γ, hγ⟩ := Associator.exists_component_two_eq hG (component_one_eq_zero_of_evalChords h1)
  rw [FurtherTheorems.Furusho.coeff_eq_of_component_two hγ]
  set x := ChordAlgebra.of K (Fin 3) (chord 0 1) with hx
  set y := ChordAlgebra.of K (Fin 3) (chord 1 2) with hy
  set z := ChordAlgebra.of K (Fin 3) (chord 0 2) with hz
  have h2 : component (ChordAlgebra.degreePart K (Fin 3)) 2 (evalChords K 1 φ) =
      γ • (x * y - y * x) := by
    rw [evalChords, component_map, hγ]
    simp [hx, hy]
  set Φ := evalChords K 1 φ
  have hs : permute K (Equiv.swap 0 2) (permute K (Equiv.swap 0 2) Φ) = Φ := by
    rw [permute_permute, Equiv.swap_mul_self, permute_one]
  have hinv : Ring.inverse Φ = permute K (Equiv.swap 0 2) Φ := by
    refine Ring.inverse_unit ⟨Φ, permute K (Equiv.swap 0 2) Φ, ?_, h.permute_mul⟩
    have e := congrArg (permute K (Equiv.swap 0 2)) h.permute_mul
    rwa [map_mul, hs, map_one] at e
  have hR0 := h.isGroupLike_twist.component_zero
  have e := congrArg (component (ChordAlgebra.degreePart K (Fin 3)) 2) h.hexagon
  rw [hinv, permute_permute] at e
  unfold double addStrand permute at e
  rw [component_two_mul_five h0 h1 (component_zero_pull_eq_one K _ hR0)
    (component_zero_pull_eq_one K _ h0) (by rw [component_pull, h1, map_zero])
    (component_zero_pull_eq_one K _ hR0) (component_zero_pull_eq_one K _ h0)
    (by rw [component_pull, h1, map_zero])] at e
  simp only [component_pull, hR, h2] at e
  generalize component (ChordAlgebra.degreePart K (Fin 2)) 2 R = r at e
  have hc : ∀ {n : ℕ} (f : Fin 3 → Option (Fin n)) (i j : Fin n) (k l : Fin 3), i ≠ j →
      (∀ a, f a = some i ↔ a = k) → (∀ a, f a = some j ↔ a = l) →
      ChordAlgebra.pull K f (ChordAlgebra.of K (Fin n) (chord i j)) =
        ChordAlgebra.of K (Fin 3) (chord k l) := by
    intro n f i j k l hij hk hl
    rw [ChordAlgebra.pull_of_chord K f hij]
    simp [hk, hl, Finset.filter_eq']
  have hz' : ChordAlgebra.of K (Fin 3) (chord 2 0) = z := by rw [Diagram.chord_comm (by decide)]
  have hx' : ChordAlgebra.of K (Fin 3) (chord 1 0) = x := by rw [Diagram.chord_comm (by decide)]
  simp only [map_smul, map_sub, map_mul] at e
  rw [hc _ 0 1 1 2 (by decide) (by decide) (by decide),
    hc _ 1 2 2 0 (by decide) (by decide) (by decide),
    hc _ 0 1 2 0 (by decide) (by decide) (by decide),
    hc _ 1 2 0 1 (by decide) (by decide) (by decide),
    hc _ 0 1 1 2 (by decide) (by decide) (by decide),
    hc _ 0 1 0 2 (by decide) (by decide) (by decide), hz'] at e
  have hf : ∀ f g : Fin 3 → Option (Fin 2), (∀ a, f (Equiv.swap 0 1 a) = g a) →
      ChordAlgebra.pull K (fun a => some (Equiv.swap (0 : Fin 3) 1 a)) (ChordAlgebra.pull K f r) =
        ChordAlgebra.pull K g r := fun f g h => by
    rw [ChordAlgebra.pull_pull]
    exact congrArg (ChordAlgebra.pull K · r) (funext h)
  have e' := congrArg (ChordAlgebra.pull K fun a => some (Equiv.swap (0 : Fin 3) 1 a)) e
  simp only [map_add, map_smul, map_sub, map_mul] at e'
  rw [hf _ (fun a => some (Fin.predAbove 0 a)) (by decide),
    hf _ (Fin.insertNth 1 none fun a => some a) (by decide),
    hf _ (Fin.insertNth 0 none fun a => some a) (by decide),
    hc _ 0 1 1 0 (by decide) (by decide) (by decide),
    hc _ 1 2 0 2 (by decide) (by decide) (by decide),
    hc _ 0 2 1 2 (by decide) (by decide) (by decide), hx', e, smul_mul_smul_comm,
    smul_mul_smul_comm] at e'
  have t1 : x * (z + y) = (z + y) * x :=
    ChordAlgebra.of_chord_mul_add (by decide) (by decide) (by decide)
  have t2 : y * (x + z) = (x + z) * y := by
    have t := ChordAlgebra.of_chord_mul_add (R := K) (i := (1 : Fin 3)) (j := 2) (k := 0)
      (by decide) (by decide) (by decide)
    rwa [hx', hz'] at t
  rw [mul_add, add_mul] at t1 t2
  have key : (24 * γ + 1) • (x * y - y * x) = 0 := by
    linear_combination (norm := module) (4 : K) • e' + (8 * γ) • t1 - (8 * γ + 1) • t2
  have h24 := (smul_eq_zero.1 key).resolve_right
    (ChordAlgebra.of_chord_commutator_ne_zero K two_ne_zero)
  linear_combination h24

end RefinedNotions
