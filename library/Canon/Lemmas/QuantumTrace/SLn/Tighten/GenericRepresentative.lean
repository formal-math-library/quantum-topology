/-
Generic tight representatives of tight closed curves.
-/
import Canon.Lemmas.QuantumTrace.SLn.Tighten.GenericTight

/-!
# A generic curve with a given itinerary

A tight closed curve need only be continuous.  Its steps form a cycle without turns, through which
a generically immersed tight curve runs; both are conjugate to the route of the steps, so they are
freely homotopic.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_generic_isTightLoop`: a tight curve is freely
  homotopic to a generic one with the same itinerary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.IdealTriangulation

/-- A tight curve is cut into the pieces of its itinerary, repeated with period `1`, which are
simple and inside the faces except for their ends. -/
theorem IsTightLoop.exists_isLiftedLoop {S F E : Type*} [TopologicalSpace S]
    {lam : IdealTriangulation S F E} {β : C(AddCircle (1 : ℝ), S)}
    {l : List (F × Fin 3 × Bool)} (h : lam.IsTightLoop β l) [NeZero l.length] :
    ∃ (t : ℕ → ℝ) (y : ℕ → ℝ → Fin 3 → ℝ),
      lam.IsLiftedLoop (fun s : ℝ => β (s : AddCircle (1 : ℝ))) l.length t
        (fun i => l[cycleIdx l.length i].1) (fun i => l[cycleIdx l.length i].2.1)
        (fun i => exitSide l[cycleIdx l.length i].2.1 l[cycleIdx l.length i].2.2) y ∧
      (∀ j, InjOn (y j) (Icc (t j) (t (j + 1)))) ∧
      ∀ j, ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ k, 0 < y j s k := by
  obtain ⟨-, t, η, ht, h⟩ := h
  set n := l.length with hn
  have hpos : 0 < n := NeZero.pos n
  have hper : ∀ (s : ℝ) (q : ℕ), ((s - q : ℝ) : AddCircle (1 : ℝ)) = (s : AddCircle (1 : ℝ)) := by
    intro s q
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-(q : ℤ), by simp⟩
  have hidx : ∀ j : ℕ, cycleIdx n (j : ℤ) = ⟨j % n, Nat.mod_lt _ hpos⟩ := fun j => by
    apply Fin.ext
    simp only [cycleIdx]
    norm_cast
  have hget : ∀ j : ℕ, l[cycleIdx n (j : ℤ)] = l[j % n]'(Nat.mod_lt _ hpos) := fun j => by
    simp only [hidx]
    rfl
  have h0 : cycleIdx n (n : ℤ) = cycleIdx n 0 := Fin.ext (by simp [cycleIdx])
  have hsucc : ∀ j : ℕ, t ((j + 1) % n) + ((j + 1) / n : ℕ) = t (j % n + 1) + (j / n : ℕ) := by
    intro j
    have hmod := Nat.mod_lt j hpos
    have hdm := Nat.div_add_mod j n
    by_cases hj : j % n + 1 < n
    · rw [← hdm, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hj, hdm, add_zero]
    · have e : j % n + 1 = n := by omega
      have e2 : j + 1 = n * (j / n + 1) := by rw [mul_add, mul_one]; omega
      rw [e, e2, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hpos, ht]
      push_cast
      ring
  refine ⟨fun j => t (j % n) + (j / n : ℕ), fun j s => η (j % n) (s - (j / n : ℕ)),
    ⟨β.continuous.comp (AddCircle.continuous_mk' 1), fun s => ?_, hpos, fun j => ?_, ?_, ?_, ?_,
      fun j => ?_, fun j s hs => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩,
    fun j s hs s' hs' he => ?_, fun j s hs k => ?_⟩
  · simp
  · show t (j % n) + _ < _
    rw [hsucc]
    linarith [(h _ (Nat.mod_lt j hpos)).1]
  · show t (n % n) + ((n / n : ℕ) : ℝ) = t (0 % n) + ((0 / n : ℕ) : ℝ) + 1
    rw [Nat.mod_self, Nat.div_self hpos, Nat.zero_mod, Nat.zero_div]
    simp
  · exact congrArg (fun i : Fin n => l[i].1) h0
  · exact congrArg (fun i : Fin n => l[i].2.1) h0
  · have hc := (h _ (Nat.mod_lt j hpos)).2.1
    rw [hsucc]
    exact (continuous_subtype_val.comp_continuousOn hc).comp
      ((continuous_id.sub continuous_const).continuousOn) fun s hs =>
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [hsucc] at hs
    refine ⟨(η (j % n) (s - (j / n : ℕ))).2, ?_⟩
    have h1 := (h _ (Nat.mod_lt j hpos)).2.2.2.2.2.2.1 (s - (j / n : ℕ))
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine Eq.trans ?_ (h1.trans (congrArg β (hper s _)))
    rw [hget]
  · rw [hget]
    simp only [add_sub_cancel_right]
    exact (h _ (Nat.mod_lt j hpos)).2.2.2.2.1
  · rw [hget]
    simp only [hsucc, add_sub_cancel_right]
    exact (h _ (Nat.mod_lt j hpos)).2.2.2.2.2.1
  · rw [hget, hget]
    obtain ⟨-, -, -, -, -, -, -, hside, hne⟩ := h _ (Nat.mod_lt j hpos)
    simp only [Nat.mod_add_mod] at hside hne
    exact ⟨hne, hside⟩
  · show ((η (n % n) (t (n % n) + ((n / n : ℕ) : ℝ) - ((n / n : ℕ) : ℝ))) : Fin 3 → ℝ) =
      (η (0 % n) (t (0 % n) + ((0 / n : ℕ) : ℝ) - ((0 / n : ℕ) : ℝ)) : Fin 3 → ℝ)
    rw [Nat.mod_self, Nat.zero_mod, add_sub_cancel_right, add_sub_cancel_right]
  · simp only [hsucc] at hs hs'
    exact sub_left_injective ((h _ (Nat.mod_lt j hpos)).2.2.1
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      (Subtype.ext he))
  · simp only [hsucc] at hs
    exact (h _ (Nat.mod_lt j hpos)).2.2.2.1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ k

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **A tight curve has a generic representative with the same itinerary.** -/
theorem IsSmooth.exists_generic_isTightLoop {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {β : C(AddCircle (1 : ℝ), S)} {l : List (F × Fin 3 × Bool)}
    (hl : lam.IsTightLoop β l) :
    ∃ β' : C(AddCircle (1 : ℝ), S), β.Homotopic β' ∧ IsGenericLoop (𝓡∂ 2) β' ∧
      lam.IsTightLoop β' l := by
  have : NeZero l.length := ⟨fun h0 => hl.1 (List.length_eq_zero_iff.1 h0)⟩
  obtain ⟨t, y, hlift, -, -⟩ := hl.exists_isLiftedLoop
  obtain ⟨-, t₀, η₀, -, hstep⟩ := id hl
  have hexit : ∀ (a : Fin 3) (left : Bool),
      a ≠ exitSide a left ∧ decide (exitSide a left = a + 2) = left := by decide
  have hcyc : IsStepCycle lam.side (fun i : Fin l.length => l[i].1) (fun i => l[i].2.1)
      (fun i => exitSide l[i].2.1 l[i].2.2) := by
    have hm : ∀ i : Fin l.length, lam.IsMate (l[i].1, exitSide l[i].2.1 l[i].2.2)
        (l[next i].1, l[next i].2.1) := fun i => by
      have h1 := hlift.mate i
      have h2 : cycleIdx l.length ((i : ℕ) : ℤ) = i := cycleIdx_natCast i.2
      have h3 : cycleIdx l.length (((i : ℕ) + 1 : ℕ) : ℤ) = next i := by
        push_cast
        rw [← next_cycleIdx, h2]
      simp only [h2, h3] at h1
      exact h1
    exact ⟨lam.side_le_two, fun i => (hexit _ _).1, fun i => (hm i).1, fun i => (hm i).2⟩
  obtain ⟨β', γ', t', y', hgen, hγ', hlift', htight⟩ := h.exists_genericTightLoop hcyc
  refine ⟨β', hlift.homotopic_of_steps_eq hlift' (fun _ => rfl) hγ' rfl, hgen, ?_⟩
  convert htight using 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [(hexit _ _).2]

end Surface.IdealTriangulation
