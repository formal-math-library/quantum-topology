/-
Corners at the punctures which no chord passes.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Chord
import Canon.Lemmas.Surface.FatGraph.Splitting.LoopGraph

/-!
# Cuts for systems of chords

At a marked vertex the forward chords, each with its free arc of the circle, are intervals of the
circle.  A cut is good when they stay inside the circle cut open there.  If a good cut ends some
chord, the chords run once round the puncture.

* `Surface.FatGraph.IsChordSystem`: sets of chord ends without crossings.
* `Surface.FatGraph.Cut.IsGood`, `Surface.FatGraph.IsCrossedCorner`: good cuts, crossed corners.
* `Surface.FatGraph.IsChordSystem.exists_cut`: a good cut, crossed only at covered vertices.
* `Surface.FatGraph.Cut.IsGood.induction`: the chords round a covered puncture.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {E : Set (G.Dart × ℕ)}

/-- A set of chord ends with both ends of every chord, one at every dart and no crossing. -/
structure IsChordSystem (G : FatGraph) (E : Set (G.Dart × ℕ)) : Prop where
  /-- The members are chord ends. -/
  isChordEnd : ∀ e ∈ E, G.IsChordEnd e
  /-- Both ends of a chord are members. -/
  mate_mem : ∀ e ∈ E, G.mate e ∈ E
  /-- The chords do not cross. -/
  isNoncrossing : G.IsNoncrossing E
  /-- Every dart has a chord. -/
  exists_mem : ∀ a, ∃ r, (a, r) ∈ E

/-- A chord passes over the corner after a dart. -/
def IsOverCorner (G : FatGraph) (E : Set (G.Dart × ℕ)) (a : G.Dart) : Prop :=
  ∃ (b : G.Dart) (i r : ℕ), (G.σ ^ i) b = a ∧ i < r ∧ r ≤ G.valence b ∧ (b, r) ∈ E

namespace Cut

variable (C : G.Cut)

/-- Seen from the dart after the cut, every forward chord ends by the cut. -/
def IsGood (E : Set (G.Dart × ℕ)) : Prop :=
  ∀ c ∈ C.cuts, ∀ i s : ℕ, i < G.valence c → s ≤ G.valence c →
    ((G.σ ^ i) (G.σ c), s) ∈ E → i + s ≤ G.valence c

end Cut

/-- Seen from the dart after a corner, a forward chord ends at the corner. -/
def IsCrossedCorner (G : FatGraph) (E : Set (G.Dart × ℕ)) (c : G.Dart) : Prop :=
  ∃ i s : ℕ, i < G.valence c ∧ s ≤ G.valence c ∧
    ((G.σ ^ i) (G.σ c), s) ∈ E ∧ i + s = G.valence c

theorem valence_σ (a : G.Dart) : G.valence (G.σ a) = G.valence a :=
  valence_eq_of_sameVertex (sameVertex_σ a)

theorem pow_valence_sub_one (c : G.Dart) : (G.σ ^ (G.valence c - 1)) (G.σ c) = c := by
  rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (valence_pos c)]
  exact σ_pow_valence c

namespace IsChordSystem

variable (hE : G.IsChordSystem E)

include hE

theorem pos_of_mem {a : G.Dart} {r : ℕ} (h : (a, r) ∈ E) : 0 < r :=
  (hE.isChordEnd _ h).1

/-- Every marked vertex has a corner which the forward chords do not pass. -/
theorem exists_goodCorner {a : G.Dart} (ha : a ∈ G.marked) : ∃ c, G.SameVertex a c ∧
    (∀ i s : ℕ, i < G.valence c → s ≤ G.valence c → ((G.σ ^ i) (G.σ c), s) ∈ E →
      i + s ≤ G.valence c) ∧
    ((∃ i s : ℕ, i < G.valence c ∧ s ≤ G.valence c ∧ ((G.σ ^ i) (G.σ c), s) ∈ E ∧
      i + s = G.valence c) → ∀ d, G.SameVertex a d → G.IsOverCorner E d) := by
  by_cases hfree : ∃ c, G.SameVertex a c ∧ ¬ G.IsOverCorner E c
  · obtain ⟨c, hc, hno⟩ := hfree
    have key : ∀ i s : ℕ, i < G.valence c → s ≤ G.valence c → ((G.σ ^ i) (G.σ c), s) ∈ E →
        i + s < G.valence c := by
      intro i s hi hs hmem
      by_contra hle
      refine hno ⟨_, G.valence c - 1 - i, s, ?_, by omega, ?_, hmem⟩
      · rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
        exact pow_valence_sub_one c
      · rwa [valence_σ_pow, valence_σ]
    exact ⟨c, hc, fun i s hi hs h => (key i s hi hs h).le,
      fun ⟨i, s, hi, hs, h, he⟩ => absurd (key i s hi hs h) (by omega)⟩
  · simp only [not_exists, not_and, not_not] at hfree
    -- all corners are passed: cut before the start of a longest chord
    let T : Finset ℕ := (Finset.range (G.valence a + 1)).filter fun r =>
      ∃ b, G.SameVertex a b ∧ (b, r) ∈ E
    have hT : T.Nonempty := by
      obtain ⟨b, i, r, hb, hir, hr, hmem⟩ := hfree a (SameVertex.refl G a)
      have hab : G.SameVertex a b := (hb ▸ sameVertex_σ_pow b i).symm
      refine ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, b, hab, hmem⟩⟩
      rw [← valence_eq_of_sameVertex hab]
      omega
    obtain ⟨r, hr, hmax⟩ := T.exists_max_image id hT
    obtain ⟨hrN, a₀, hva, hmem⟩ := Finset.mem_filter.1 hr
    rw [Finset.mem_range] at hrN
    have hσ : G.σ (G.σ⁻¹ a₀) = a₀ := G.σ.apply_symm_apply a₀
    have hv : G.SameVertex a (G.σ⁻¹ a₀) := hva.trans (by
      have := sameVertex_σ (G.σ⁻¹ a₀)
      rw [hσ] at this
      exact this.symm)
    have hN : G.valence (G.σ⁻¹ a₀) = G.valence a := valence_eq_of_sameVertex hv
    have hN₀ : G.valence a₀ = G.valence a := valence_eq_of_sameVertex hva
    refine ⟨G.σ⁻¹ a₀, hv, fun i s hi hs h => ?_, fun _ => hfree⟩
    rw [hσ] at h
    rw [hN] at hi hs ⊢
    by_contra hlt
    have hi0 : i ≠ 0 := fun e => hlt (by omega)
    have hvs : G.valence ((G.σ ^ i) a₀) = G.valence a := by rw [valence_σ_pow, hN₀]
    have hpow : (G.σ ^ (G.valence a - i)) ((G.σ ^ i) a₀) = a₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hi.le, ← hN₀, σ_pow_valence]
    have hm : (G.σ ^ i) a₀ ∈ G.marked := (hva.trans (sameVertex_σ_pow a₀ i)).mem_marked.1 ha
    have hcr := hE.isNoncrossing _ s (G.valence a - i) r h (by rw [hpow]; exact hmem)
      (by rw [hvs]; exact hs) (by rw [hvs]; omega) (by omega) (by omega)
    have hsr := hmax s (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), _,
      hva.trans (sameVertex_σ_pow a₀ i), h⟩)
    have := hE.pos_of_mem hmem
    simp only [id_eq] at hsr
    rcases hcr with h' | h'
    · omega
    · exact h'.1 hm

/-- **A good cut, crossed only where all corners have chords over them.** -/
theorem exists_cut : ∃ C : G.Cut, C.IsGood E ∧
    ∀ c ∈ C.cuts, G.IsCrossedCorner E c → ∀ d, G.SameVertex c d → G.IsOverCorner E d := by
  let V : G.Dart → Quotient (Equiv.Perm.SameCycle.setoid G.σ) := Quotient.mk _
  have hV : ∀ {a b}, V a = V b ↔ G.SameVertex a b := fun {a b} => Quotient.eq
  let P : Quotient (Equiv.Perm.SameCycle.setoid G.σ) → G.Dart → Prop := fun q c =>
    V c = q ∧ c ∈ G.marked ∧
    (∀ i s : ℕ, i < G.valence c → s ≤ G.valence c → ((G.σ ^ i) (G.σ c), s) ∈ E →
      i + s ≤ G.valence c) ∧
    ((∃ i s : ℕ, i < G.valence c ∧ s ≤ G.valence c ∧ ((G.σ ^ i) (G.σ c), s) ∈ E ∧
      i + s = G.valence c) → ∀ d, G.SameVertex c d → G.IsOverCorner E d)
  have hex : ∀ a ∈ G.marked, ∃ c, P (V a) c := fun a ha => by
    obtain ⟨c, hc, h₁, h₂⟩ := hE.exists_goodCorner ha
    exact ⟨c, hV.2 hc.symm, hc.mem_marked.1 ha, h₁, fun h d hd => h₂ h d (hc.trans hd)⟩
  refine ⟨⟨{c | ∃ h : ∃ x, P (V c) x, c = h.choose}, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro c ⟨h, hc⟩
    rw [hc]
    exact h.choose_spec.2.1
  · intro a ha
    have h := hex a ha
    have h₁ : V h.choose = V a := h.choose_spec.1
    refine ⟨h.choose, ?_, hV.1 h₁.symm⟩
    show ∃ h' : ∃ x, P (V h.choose) x, h.choose = h'.choose
    rw [h₁]
    exact ⟨h, rfl⟩
  · rintro c ⟨h, hc⟩ d ⟨h', hd⟩ hcd
    have e : V c = V d := hV.2 hcd
    rw [hc, hd]
    congr 1
    rw [e]
  · rintro c ⟨h, hc⟩
    rw [hc]
    exact h.choose_spec.2.2.1
  · rintro c ⟨h, hc⟩
    rw [hc]
    exact h.choose_spec.2.2.2

end IsChordSystem

namespace Cut.IsGood

variable {C : G.Cut} (hC : C.IsGood E)

include hC

/-- **Chords round a covered puncture.** A property of the places on the circle which chords carry
from their start to their end holds at the end of the circle if it holds at the start. -/
theorem induction (hE : G.IsChordSystem E) {c : G.Dart} (hc : c ∈ C.cuts)
    (hcov : ∀ d, G.SameVertex c d → G.IsOverCorner E d) {Q : ℕ → Prop} (h0 : Q 0)
    (hstep : ∀ p s : ℕ, p + s ≤ G.valence c → ((G.σ ^ p) (G.σ c), s) ∈ E → Q p → Q (p + s)) :
    Q (G.valence c) := by
  have hm : ∀ p, (G.σ ^ p) (G.σ c) ∈ G.marked := fun p =>
    ((sameVertex_σ c).trans (sameVertex_σ_pow _ p)).mem_marked.1 (C.mem_marked c hc)
  have hN : ∀ p, G.valence ((G.σ ^ p) (G.σ c)) = G.valence c := fun p => by
    rw [valence_σ_pow, valence_σ]
  -- from a place which no chord straddles a chord leads to another one
  suffices h : ∀ k, ∀ p ≤ G.valence c, G.valence c - p = k → Q p →
      (∀ j s, j < p → s ≤ G.valence c → ((G.σ ^ j) (G.σ c), s) ∈ E → j + s ≤ p) →
        Q (G.valence c) from
    h _ 0 (Nat.zero_le _) rfl h0 fun j s h _ _ => absurd h (Nat.not_lt_zero j)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro p hp hk hQ hfree
  rcases eq_or_lt_of_le hp with rfl | hlt
  · exact hQ
  have hchord : ∃ s, s ≤ G.valence c ∧ ((G.σ ^ p) (G.σ c), s) ∈ E := by
    obtain ⟨b, i, r, hb, hir, hr, hmem⟩ :=
      hcov _ ((sameVertex_σ c).trans (sameVertex_σ_pow _ p))
    have hvb : G.SameVertex (G.σ c) b :=
      (sameVertex_σ_pow _ p).trans (hb ▸ sameVertex_σ_pow b i).symm
    obtain ⟨j, hj, rfl⟩ := hvb.exists_pow_lt
    rw [valence_σ] at hj
    rw [hN] at hr
    have hjr := hC c hc j r hj hr hmem
    have hij : i + j = p := by
      rw [← Equiv.Perm.mul_apply, ← pow_add] at hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact pow_ne_pow h (show p < i + j + G.valence (G.σ c) by rw [valence_σ]; omega) hb
      · exact pow_ne_pow h (show i + j < p + G.valence (G.σ c) by rw [valence_σ]; omega) hb.symm
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨r, hr, by rw [Nat.zero_add] at hij; subst hij; exact hmem⟩
    · exact absurd (hfree j r (by omega) hr hmem) (by omega)
  obtain ⟨hs, hsmem⟩ := Nat.findGreatest_spec (P := fun s => s ≤ G.valence c ∧
    ((G.σ ^ p) (G.σ c), s) ∈ E) hchord.choose_spec.1 hchord.choose_spec
  set s := Nat.findGreatest (fun s => s ≤ G.valence c ∧ ((G.σ ^ p) (G.σ c), s) ∈ E)
    (G.valence c) with hsdef
  have hs0 := hE.pos_of_mem hsmem
  have hps := hC c hc p s hlt hs hsmem
  refine ih _ (by omega) (p + s) hps rfl (hstep p s hps hsmem hQ) fun j t hj ht hmem => ?_
  rcases lt_trichotomy j p with h | rfl | h
  · have := hfree j t h ht hmem
    omega
  · exact Nat.add_le_add_left (Nat.le_findGreatest ht ⟨ht, hmem⟩) j
  · obtain ⟨i, rfl⟩ : ∃ i, j = p + i := ⟨j - p, by omega⟩
    have hcr := hE.isNoncrossing _ s i t hsmem
      (by rwa [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm i p])
      (by rw [hN]; exact hs) (by rw [hN]; exact ht) (by omega) (by omega)
    rcases hcr with h' | h'
    · omega
    · exact absurd (hm p) h'.1

end Cut.IsGood

end FatGraph

end Surface

end
