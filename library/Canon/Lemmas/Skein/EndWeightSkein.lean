/-
The end weight of a stated tangle and the skein relations: the three tangles of a skein triple
and the union with a trivial loop.
-/
import Canon.Lemmas.Skein.EndMatching
import Canon.Lemmas.Skein.SmoothingEnds

/-!
# The end weight and the skein relations

The end weight `Skein.StatedTangle.endWeight` of a stated tangle with connected end locus depends
only on the way in which the ends are joined in pairs by the components of the tangle, on the
order of the heights of the ends and on their labels.

* A trivial loop has no ends: the union of a tangle with a trivial loop has the end weight of the
  tangle.
* The two smoothings of a crossing of two different components with ends join the four ends of
  these components in the two other ways; the three end weights add up to zero.  When the
  crossing does not involve two different components with ends, the three tangles join their
  ends in the same way and have the same end weight; the three end weights add up to zero when
  `3 = 0` in the ring of coefficients.

## Main statements

* `Skein.StatedTangle.IsTrivialLoopUnion.endWeight_eq`
* `Skein.IsTangleParam.weight_swap_eq`
* `Skein.StatedTangle.IsSkeinTriple.endWeight_add_add`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : Set S} {R : Type*} [CommRing R]

/-- **The union with a trivial loop has the end weight of the tangle.** -/
theorem StatedTangle.IsTrivialLoopUnion.endWeight_eq (c₀ : R) (hX : IsPreconnected X)
    {o : Manifold.Orientation I S} {T T' : StatedTangle I X ℤˣ}
    (h : T.IsTrivialLoopUnion o T') : T'.endWeight c₀ = T.endWeight c₀ := by
  obtain ⟨φ, -, -, hB, he⟩ := h
  obtain ⟨n, m, c, a, σ, hpar, hB0, he0⟩ := T.2
  refine (StatedTangle.endWeight_eq_of_subset c₀ hX he.symm hpar hB0
    ⟨none, fun j _ y hy => ?_⟩).symm
  rw [hB, hB0]
  exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, hy⟩))

section Param

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **Joining the ends of two rectangles in another way.**  Let two labelled boundary tangles
with connected end locus have the same ends with the same labels.  If the second contains all
rectangles of the first but the rectangles `a j` and `a j'`, and joins the first end of `a j` to
the end `β` of `a j'`, then the system of its arcs has the weight of the system of the first in
which the second end of `a j` and the end `β` of `a j'` have been exchanged. -/
theorem IsTangleParam.weight_swap_eq (c₀ : R) (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (hX : IsPreconnected X) {σ : Fin m → Bool → ℤˣ}
    {σ' : Fin m' → Bool → ℤˣ} (hσ : bandEnds a σ = bandEnds a' σ') {j j' : Fin m} (hjj : j ≠ j')
    (β : Bool)
    (hsub : ∀ k : Fin m, k ≠ j → k ≠ j' → a k '' bandRect ⊆ bandSystemSet c' a')
    (hJ : Joined (bandSystemSet c' a') (a j (endParam false, 0)) (a j' (endParam β, 0))) :
    EndWeight.weight c₀ m (endHeight a ∘ Equiv.swap (j, true) (j', β))
        ((fun e : Fin m × Bool => σ e.1 e.2) ∘ Equiv.swap (j, true) (j', β)) =
      EndWeight.weight c₀ m' (endHeight a') (fun e => σ' e.1 e.2) := by
  have hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
      bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    rw [← h.setOf_exists_mem_bandEnds σ, ← h'.setOf_exists_mem_bandEnds σ', hσ]
  obtain ⟨g₀, hg₀⟩ := h.exists_endEquiv h' hE
  have hmid : ∀ e, a e.1 (endParam e.2, 0) ∈ endSegment a' (g₀ e) := fun e =>
    hg₀ e ▸ endMid_mem a e
  set s : Equiv.Perm (Fin m × Bool) := Equiv.swap (j, true) (j', β) with hs
  have hsj : s (j, false) = (j, false) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hjj])
  have hsj' : s (j, true) = (j', β) := Equiv.swap_apply_left _ _
  have hsk : ∀ (k : Fin m) (b : Bool), k ≠ j → k ≠ j' → s (k, b) = (k, b) := fun k b hk hk' =>
    Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hk'])
  refine h'.weight_eq c₀ hX σ' _ _ (s.trans g₀)
    (fun e e' _ => ⟨_, hmid (s e), _, hmid (s e'), Iff.rfl⟩)
    (fun e => h'.label_eq_of_endSegment_eq hσ (hg₀ (s e))) fun i i' hii' => ?_
  have key : ∀ k : Fin m, k ≠ j' →
      ((s.trans g₀) (k, false)).1 = ((s.trans g₀) (k, true)).1 := by
    intro k hk'
    rw [Equiv.trans_apply, Equiv.trans_apply]
    by_cases hk : k = j
    · subst hk
      rw [hsj, hsj']
      exact (h'.joined_endSegment_iff (hmid (k, false)) (hmid (j', β))).1 hJ
    · rw [hsk k false hk hk', hsk k true hk hk']
      have hJ' : Joined (bandSystemSet c' a') (a k (endParam false, 0))
          (a k (endParam true, 0)) :=
        Joined.of_isPreconnected (h.isPreconnected_strip k le_rfl le_rfl) (hsub k hk hk')
          ⟨_, endParam_mem_bandRect false ⟨by norm_num, by norm_num⟩, rfl⟩
          ⟨_, endParam_mem_bandRect true ⟨by norm_num, by norm_num⟩, rfl⟩
      exact (h'.joined_endSegment_iff (hmid (k, false)) (hmid (k, true))).1 hJ'
  by_cases hi : i = j'
  · exact Or.inr (key i' fun hi' => hii' (hi.trans hi'.symm))
  · exact Or.inl (key i hi)

end Param

/-- **The end weights of a skein triple add up to zero**, when `3 = 0` in the ring of
coefficients and the end locus is connected.  If the crossing involves two different components
with ends, the two smoothings join the four ends of these components in the two other ways, and
the three end weights add up to zero in every ring; otherwise the three tangles have the same
end weight. -/
theorem StatedTangle.IsSkeinTriple.endWeight_add_add (c₀ : R) (h3 : (3 : R) = 0)
    (hX : IsPreconnected X) {o : Manifold.Orientation I S} {Tp T0 Ti : StatedTangle I X ℤˣ}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) :
    Tp.endWeight c₀ + T0.endWeight c₀ + Ti.endWeight c₀ = 0 := by
  have he0 : Tp.1.2 = T0.1.2 := by
    obtain ⟨φ, -, -, -, -, -, -, -, he0, -⟩ := h
    exact he0
  have hei : Tp.1.2 = Ti.1.2 := by
    obtain ⟨φ, -, -, -, -, -, -, -, -, hei⟩ := h
    exact hei
  obtain ⟨n, m, c, a, hpar, hB, ⟨j₁, hj₁⟩ | ⟨j, j', β, hjj, hsub, hJ⟩⟩ :=
    h.exists_param_joined_subset
  · have e0 : Tp.endWeight c₀ = T0.endWeight c₀ :=
      StatedTangle.endWeight_eq_of_subset c₀ hX he0 hpar hB ⟨j₁, fun k hk => (hj₁ k hk).1⟩
    have ei : Tp.endWeight c₀ = Ti.endWeight c₀ :=
      StatedTangle.endWeight_eq_of_subset c₀ hX hei hpar hB ⟨j₁, fun k hk => (hj₁ k hk).2⟩
    rw [← e0, ← ei]
    linear_combination Tp.endWeight c₀ * h3
  · obtain ⟨σ, hσ⟩ := Tp.exists_labels_of_bands_eq hpar hB
    obtain ⟨n0, m0, c0, a0, σ0, h0, hB0, he0'⟩ := T0.2
    obtain ⟨ni, mi, ci, ai, σi, hi, hBi, hei'⟩ := Ti.2
    rw [Tp.endWeight_eq c₀ hX hpar hB hσ, T0.endWeight_eq c₀ hX h0 hB0 he0',
      Ti.endWeight_eq c₀ hX hi hBi hei']
    have k0 := hpar.weight_swap_eq c₀ h0 hX (hσ.symm.trans (he0.trans he0')) hjj β
      (fun k hk hk' => hB0 ▸ (hsub k hk hk').1) (hB0 ▸ by simpa using (hJ false).1)
    have ki := hpar.weight_swap_eq c₀ hi hX (hσ.symm.trans (hei.trans hei')) hjj (!β)
      (fun k hk hk' => hBi ▸ (hsub k hk hk').2) (hBi ▸ by simpa using (hJ false).2)
    have key := EndWeight.weight_add_swap_add_swap c₀ (endHeight a) (fun e => σ e.1 e.2) hjj
      false β
    rw [Bool.not_false, k0, ki] at key
    exact key

end Skein
