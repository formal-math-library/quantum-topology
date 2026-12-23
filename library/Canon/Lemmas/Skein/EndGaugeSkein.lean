/-
The gauged end weight of a stated tangle and the skein relations: the three tangles of a skein
triple and the union with a trivial loop.
-/
import Canon.Lemmas.Skein.EndGauge
import Canon.Lemmas.Skein.SmoothingEnds

/-!
# The gauged end weight and the skein relations

The gauged end weight `Skein.StatedTangle.gaugedEndWeight` of a stated tangle depends only on the
way in which the ends are joined in pairs by the components of the tangle, on the order of the
gauged heights of the ends, on their labels and on the components of the end locus under them.

* A trivial loop has no ends: the union of a tangle with a trivial loop has the gauged end weight
  of the tangle.
* The three tangles of a skein triple have the same ends; their gauged end weights add up to
  zero when `3 = 0` in the ring of coefficients.

## Main statements

* `Skein.StatedTangle.IsTrivialLoopUnion.gaugedEndWeight_eq`
* `Skein.IsTangleParam.gaugedWeight_swap_eq`
* `Skein.StatedTangle.IsSkeinTriple.gaugedEndWeight_add_add`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : Set S} {R : Type*} [CommRing R]

/-- **The union with a trivial loop has the gauged end weight of the tangle.** -/
theorem StatedTangle.IsTrivialLoopUnion.gaugedEndWeight_eq (G : EndGauge X) (ρ : ℤˣ → R) (c₀ : R)
    {o : Manifold.Orientation I S} {T T' : StatedTangle I X ℤˣ}
    (h : T.IsTrivialLoopUnion o T') : T'.gaugedEndWeight G ρ c₀ = T.gaugedEndWeight G ρ c₀ := by
  obtain ⟨φ, -, -, hB, he⟩ := h
  obtain ⟨n, m, c, a, σ, hpar, hB0, he0⟩ := T.2
  refine (StatedTangle.gaugedEndWeight_eq_of_subset G ρ c₀ he.symm hpar hB0
    ⟨none, fun j _ y hy => ?_⟩).symm
  rw [hB, hB0]
  exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, hy⟩))

section Param

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **Joining the ends of two rectangles in another way.**  Let two labelled boundary tangles
have the same ends with the same labels.  If the second contains all rectangles of the first but
the rectangles `a j` and `a j'`, and joins the first end of `a j` to the end `β` of `a j'`, then
the system of its arcs has, for the gauged heights and labels, the weight of the system of the
first in which the second end of `a j` and the end `β` of `a j'` have been exchanged. -/
theorem IsTangleParam.gaugedWeight_swap_eq (c₀ : R) (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (G : EndGauge X) {σ : Fin m → Bool → ℤˣ}
    {σ' : Fin m' → Bool → ℤˣ} (hσ : bandEnds a σ = bandEnds a' σ') {j j' : Fin m} (hjj : j ≠ j')
    (β : Bool)
    (hsub : ∀ k : Fin m, k ≠ j → k ≠ j' → a k '' bandRect ⊆ bandSystemSet c' a')
    (hJ : Joined (bandSystemSet c' a') (a j (endParam false, 0)) (a j' (endParam β, 0))) :
    EndWeight.weight c₀ m (G.endHeight a ∘ Equiv.swap (j, true) (j', β))
        (G.endLabel a σ ∘ Equiv.swap (j, true) (j', β)) =
      EndWeight.weight c₀ m' (G.endHeight a') (G.endLabel a' σ') := by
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
  refine h'.gaugedWeight_eq c₀ G σ' _ _ (s.trans g₀)
    (fun e e' _ => ⟨_, hmid (s e), _, hmid (s e'), Iff.rfl⟩)
    (fun e => h'.endLabel_eq G hσ (hg₀ (s e))) fun i i' hii' => ?_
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

/-- **The gauged end weights of a skein triple add up to zero**, when `3 = 0` in the ring of
coefficients.  If the crossing involves two different components with ends, the two smoothings
join the four ends of these components in the two other ways, and the three gauged end weights
add up to zero in every ring; otherwise the three tangles have the same gauged end weight. -/
theorem StatedTangle.IsSkeinTriple.gaugedEndWeight_add_add (G : EndGauge X) (ρ : ℤˣ → R) (c₀ : R)
    (h3 : (3 : R) = 0) {o : Manifold.Orientation I S} {Tp T0 Ti : StatedTangle I X ℤˣ}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) :
    Tp.gaugedEndWeight G ρ c₀ + T0.gaugedEndWeight G ρ c₀ + Ti.gaugedEndWeight G ρ c₀ = 0 := by
  have he0 : Tp.1.2 = T0.1.2 := by
    obtain ⟨φ, -, -, -, -, -, -, -, he0, -⟩ := h
    exact he0
  have hei : Tp.1.2 = Ti.1.2 := by
    obtain ⟨φ, -, -, -, -, -, -, -, -, hei⟩ := h
    exact hei
  obtain ⟨n, m, c, a, hpar, hB, ⟨j₁, hj₁⟩ | ⟨j, j', β, hjj, hsub, hJ⟩⟩ :=
    h.exists_param_joined_subset
  · have e0 : Tp.gaugedEndWeight G ρ c₀ = T0.gaugedEndWeight G ρ c₀ :=
      StatedTangle.gaugedEndWeight_eq_of_subset G ρ c₀ he0 hpar hB
        ⟨j₁, fun k hk => (hj₁ k hk).1⟩
    have ei : Tp.gaugedEndWeight G ρ c₀ = Ti.gaugedEndWeight G ρ c₀ :=
      StatedTangle.gaugedEndWeight_eq_of_subset G ρ c₀ hei hpar hB
        ⟨j₁, fun k hk => (hj₁ k hk).2⟩
    rw [← e0, ← ei]
    linear_combination Tp.gaugedEndWeight G ρ c₀ * h3
  · obtain ⟨σ, hσ⟩ := Tp.exists_labels_of_bands_eq hpar hB
    obtain ⟨n0, m0, c0, a0, σ0, h0, hB0, he0'⟩ := T0.2
    obtain ⟨ni, mi, ci, ai, σi, hi, hBi, hei'⟩ := Ti.2
    rw [Tp.gaugedEndWeight_eq G ρ c₀ hpar hB hσ, T0.gaugedEndWeight_eq G ρ c₀ h0 hB0 he0',
      Ti.gaugedEndWeight_eq G ρ c₀ hi hBi hei']
    have hσ0 : bandEnds a σ = bandEnds a0 σ0 := hσ.symm.trans (he0.trans he0')
    have hσi : bandEnds a σ = bandEnds ai σi := hσ.symm.trans (hei.trans hei')
    have k0 := hpar.gaugedWeight_swap_eq c₀ h0 G hσ0 hjj β
      (fun k hk hk' => hB0 ▸ (hsub k hk hk').1) (hB0 ▸ by simpa using (hJ false).1)
    have ki := hpar.gaugedWeight_swap_eq c₀ hi G hσi hjj (!β)
      (fun k hk hk' => hBi ▸ (hsub k hk hk').2) (hBi ▸ by simpa using (hJ false).2)
    have key := EndWeight.weight_add_swap_add_swap c₀ (G.endHeight a) (G.endLabel a σ) hjj
      false β
    rw [Bool.not_false, k0, ki] at key
    rw [EndGauge.paramWeight, EndGauge.paramWeight, EndGauge.paramWeight,
      ← hpar.endFactor_eq_of_bandEnds_eq h0 G ρ hσ0, ← hpar.endFactor_eq_of_bandEnds_eq hi G ρ hσi]
    linear_combination G.endFactor ρ a * key

end Skein
