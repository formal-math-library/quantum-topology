import Canon.Lemmas.Tangle.LocalChangeBasic

/-!
# Reading a curl off two tangles

Let the tangle `T'` be the tangle `T` with a curl (`TangleB.IsCurlChange`): the two are the same
parametrised curves outside one window of parameters, in which the projection of `T` is injective
and that of `T'` has one double point.  Then every oriented code of the diagram of `T'` is an
oriented code of the diagram of `T` with a curl added (`TangleB.RawPD.AddsOrientedCurl`): the two
ends at the double point along the loop are neighbours at one crossing and are joined by an arc, and
the code of `T` is the code of `T'` with this crossing erased.

## Main results

* `Diagram.curl_closes_iff`: at a crossing with an arc between two neighbouring ends, the strands
  through the crossing close up when pulled straight exactly if the two other ends are joined.
* `TangleB.IsCurlChange.exists_curl_darts`: the ends of the loop in a code of `T'`.
* `TangleB.IsCurlChange.card_free_circles`: the closed components without crossings.
* `TangleB.IsCurlChange.addsOrientedCurl`: the codes of the two tangles differ by a curl.
-/

open Set

namespace Diagram

/-- Let `g` be a pairing and `q 0`, …, `q 3` four points such that `q j₁` is the partner of a
neighbour `q j₂`.  Then `q 0` and `q 2` are not partners, and the condition for the pair `q 1`,
`q 3` to close up after the pair `q 0`, `q 2` is cut out holds exactly if the two points opposite
to `q j₂` and to `q j₁` are partners. -/
theorem curl_closes_iff {α : Type*} {g : α → α} (h2 : ∀ x, g (g x) = x) {q : ZMod 4 → α}
    (hq : Function.Injective q) {j₁ j₂ : ZMod 4} (hj : j₂ = j₁ + 1 ∨ j₂ = j₁ + 3)
    (hg : g (q j₁) = q j₂) :
    g (q 0) ≠ q 2 ∧
      ((g (q 1) = q 3 ∨ (g (q 1) = q 0 ∧ g (q 2) = q 3) ∨ (g (q 1) = q 2 ∧ g (q 0) = q 3)) ↔
        g (q (j₂ + 2)) = q (j₁ + 2)) := by
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have n01 : q 0 ≠ q 1 := hq.ne (by decide)
  have n02 : q 0 ≠ q 2 := hq.ne (by decide)
  have n03 : q 0 ≠ q 3 := hq.ne (by decide)
  have n12 : q 1 ≠ q 2 := hq.ne (by decide)
  have n13 : q 1 ≠ q 3 := hq.ne (by decide)
  have n23 : q 2 ≠ q 3 := hq.ne (by decide)
  have e0 := h2 (q 0)
  have e1 := h2 (q 1)
  have e2 := h2 (q 2)
  have e3 := h2 (q 3)
  rcases hk j₁ with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (0 : ZMod 4) + 3 = 3 from rfl,
      show (1 : ZMod 4) + 1 = 2 from rfl, show (1 : ZMod 4) + 3 = 0 from rfl,
      show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl,
      show (3 : ZMod 4) + 1 = 0 from rfl, show (3 : ZMod 4) + 3 = 2 from rfl,
      show (0 : ZMod 4) + 2 = 2 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
      show (2 : ZMod 4) + 2 = 0 from rfl, show (3 : ZMod 4) + 2 = 1 from rfl] at hg ⊢ <;>
    grind

end Diagram

namespace TangleB

variable {k l a b : ℕ}

namespace IsCurlChange

variable {T T' : TangleB k l} {x : Fin k ⊕ Fin l} {lo hi τ₁ τ₂ : ℝ}

/-- The first parameter of the double point is a parameter of the window. -/
theorem mem_Icc₁ (h : IsCurlChange T T' x lo hi τ₁ τ₂) : τ₁ ∈ Icc lo hi :=
  ⟨h.lo_lt.le, (h.lt.trans h.lt_hi).le⟩

/-- The second parameter of the double point is a parameter of the window. -/
theorem mem_Icc₂ (h : IsCurlChange T T' x lo hi τ₁ τ₂) : τ₂ ∈ Icc lo hi :=
  ⟨(h.lo_lt.trans h.lt).le, h.lt_hi.le⟩

/-- The parameters of the window are parameters of the component. -/
theorem mem_familyDomain (h : IsCurlChange T T' x lo hi τ₁ τ₂) {σ : ℝ} (hσ : σ ∈ Icc lo hi) :
    σ ∈ familyDomain x := by
  have hm := h.base.mem 0
  rcases x with i | j
  · have hm' : 0 < lo ∧ hi < 1 := hm
    exact ⟨le_trans hm'.1.le hσ.1, le_trans hσ.2 hm'.2.le⟩
  · exact mem_univ σ

/-- Different parameters of the window are different parameters of the component. -/
theorem not_sameParam (h : IsCurlChange T T' x lo hi τ₁ τ₂) {σ σ' : ℝ} (hσ : σ ∈ Icc lo hi)
    (hσ' : σ' ∈ Icc lo hi) (hlt : σ < σ') : ¬ SameParam x σ σ' := by
  have hm := h.base.mem 0
  rcases x with i | j
  · intro hs
    exact hlt.ne hs
  · rintro ⟨z, hz⟩
    have hm' : hi - lo < 1 := hm
    have h1 : (-1 : ℝ) < z := by rw [← hz]; linarith [hσ.1, hσ'.2]
    have h2 : (z : ℝ) < 0 := by rw [← hz]; linarith
    have h3 : (-1 : ℤ) < z := by exact_mod_cast h1
    have h4 : z < 0 := by exact_mod_cast h2
    omega

/-- Different parameters of the window give different points of the second tangle. -/
theorem curve_ne' (h : IsCurlChange T T' x lo hi τ₁ τ₂) {σ σ' : ℝ} (hσ : σ ∈ Icc lo hi)
    (hσ' : σ' ∈ Icc lo hi) (hlt : σ < σ') : T'.curve x σ ≠ T'.curve x σ' := fun he =>
  h.not_sameParam hσ hσ' hlt
    (T'.curve_eq_imp (h.mem_familyDomain hσ) (h.mem_familyDomain hσ') he).2

/-- The crossings of the first tangle lie away from the closed window. -/
theorem not_sameParam_of_mem_crossings (h : IsCurlChange T T' x lo hi τ₁ τ₂)
    (y : Fin k ⊕ Fin l) (τ : ℝ) (_ : τ ∈ familyDomain y)
    (hc : proj (T.curve y τ) ∈ T.crossings) (j : Fin 1) (hj : (fun _ : Fin 1 => x) j = y)
    (σ : ℝ) (hσ : σ ∈ Icc lo hi) : ¬ SameParam y σ τ :=
  h.base.not_sameParam_of_mem_crossings (fun _ => h.injOn)
    (fun j j' hjj => absurd (Subsingleton.elim j j') hjj) hc j hj σ hσ

/-- The double point is a crossing of the second tangle. -/
theorem proj_mem_crossings' (h : IsCurlChange T T' x lo hi τ₁ τ₂) :
    proj (T'.curve x τ₁) ∈ T'.crossings :=
  ⟨_, T'.curve_mem_carrier_of_mem_familyDomain (h.mem_familyDomain h.mem_Icc₁), _,
    T'.curve_mem_carrier_of_mem_familyDomain (h.mem_familyDomain h.mem_Icc₂),
    h.curve_ne' h.mem_Icc₁ h.mem_Icc₂ h.lt, rfl, h.proj_eq.symm⟩

/-- A point of the window of the second tangle over a crossing is one of the two points over the
double point. -/
theorem eq_or_eq_of_mem_crossings' (h : IsCurlChange T T' x lo hi τ₁ τ₂) {σ : ℝ}
    (hσ : σ ∈ Icc lo hi) (hc : proj (T'.curve x σ) ∈ T'.crossings) : σ = τ₁ ∨ σ = τ₂ := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, h1, h2⟩ := hc
  obtain ⟨q, hq, hqne, hqp⟩ : ∃ q ∈ T'.carrier, T'.curve x σ ≠ q ∧
      proj (T'.curve x σ) = proj q := by
    by_cases h3 : T'.curve x σ = p₁
    · exact ⟨p₂, hp₂, h3 ▸ hne, h2.symm⟩
    · exact ⟨p₁, hp₁, h3, h1.symm⟩
  obtain ⟨j', σ', hσ', rfl⟩ := h.base.exists_mem_Ioo_of_proj_eq' (j := 0) hσ hq hqne hqp
  have hσ'' : σ' ∈ Icc lo hi := ⟨hσ'.1.le, hσ'.2.le⟩
  rcases lt_trichotomy σ σ' with hlt | heq | hgt
  · exact Or.inl (h.unique σ hσ σ' hσ'' hlt hqp).1
  · exact absurd (by rw [heq]) hqne
  · exact Or.inr (h.unique σ' hσ'' σ hσ hgt hqp.symm).2

/-- A crossing of the second tangle is a crossing of the first or the double point. -/
theorem mem_crossings_or (h : IsCurlChange T T' x lo hi τ₁ τ₂) {c : ℝ × ℝ}
    (hc : c ∈ T'.crossings) : c ∈ T.crossings ∨ c = proj (T'.curve x τ₁) := by
  rcases h.base.mem_crossings_or hc with h1 | ⟨j, σ, hσ, rfl⟩
  · exact Or.inl h1
  · right
    rcases h.eq_or_eq_of_mem_crossings' ⟨hσ.1.le, hσ.2.le⟩ hc with rfl | rfl
    · rfl
    · exact h.proj_eq.symm

/-- The double point is not a crossing of the first tangle. -/
theorem proj_notMem_crossings (h : IsCurlChange T T' x lo hi τ₁ τ₂) :
    proj (T'.curve x τ₁) ∉ T.crossings := by
  intro hc
  have key : ∀ p ∈ T.carrier, proj p = proj (T'.curve x τ₁) → p = T'.curve x τ₁ := by
    intro p hp hpp
    obtain ⟨y, τ, hτ, rfl⟩ := T.exists_curve_eq_of_mem_carrier hp
    have hoff := h.not_sameParam_of_mem_crossings y τ hτ (hpp ▸ hc)
    have hout : ∀ j : Fin 1, (fun _ : Fin 1 => x) j = y → ¬ InWindow y lo hi τ :=
      fun j hj ⟨σ, hσ, hs⟩ => hoff j hj σ ⟨hσ.1.le, hσ.2.le⟩ hs
    have e1 : T'.curve y τ = T.curve y τ := h.base.curve_eq y τ hτ hout
    by_contra hne
    exact h.base.separated' 0 τ₁ h.mem_Icc₁ y τ hτ hout (by rw [e1]; exact fun he => hne he.symm)
      (by rw [e1]; exact hpp.symm)
  obtain ⟨p, hp, q, hq, hne, hpc, hqc⟩ := hc
  exact hne ((key p hp hpc).trans (key q hq hqc).symm)

variable {D' : RawPD a b} {o' : D'.Orientation} {comp' : D'.Dart → Fin k ⊕ Fin l}
  {par' : D'.Dart → ℝ}

/-- **The ends of the loop.**  In a code of the second tangle the end along which the tangle runs
out of the double point at the first parameter and the end along which it runs in at the second
are neighbours at one crossing, and they are joined by an arc. -/
theorem exists_curl_darts (h : IsCurlChange T T' x lo hi τ₁ τ₂)
    (hm' : D'.IsMarking o' T' comp' par') :
    ∃ (c₀ : D'.Crossing) (j₁ j₂ : ZMod 4), (j₂ = j₁ + 1 ∨ j₂ = j₁ + 3) ∧
      RawPD.markPoint T' comp' par' (Sum.inl (c₀, j₁)) = T'.curve x τ₁ ∧
      o'.out (Sum.inl (c₀, j₁)) = true ∧
      RawPD.markPoint T' comp' par' (Sum.inl (c₀, j₂)) = T'.curve x τ₂ ∧
      o'.out (Sum.inl (c₀, j₂)) = false ∧
      D'.edge (Sum.inl (c₀, j₁)) = Sum.inl (c₀, j₂) := by
  have hT' := h.base.generic'
  have hP₀ := h.proj_mem_crossings'
  have hf₁ := h.mem_familyDomain h.mem_Icc₁
  have hf₂ := h.mem_familyDomain h.mem_Icc₂
  obtain ⟨x₁, hx₁, ho₁⟩ := hm'.exists_markPoint_eq hT'
    (T'.curve_mem_carrier_of_mem_familyDomain hf₁) hP₀ true
  obtain ⟨x₂, hx₂, ho₂⟩ := hm'.exists_markPoint_eq hT'
    (T'.curve_mem_carrier_of_mem_familyDomain hf₂) (h.proj_eq ▸ hP₀) false
  have hfst : x₁.1 = x₂.1 :=
    hm'.fst_eq_of_proj_markPoint_eq (by rw [hx₁, hx₂]; exact h.proj_eq)
  obtain ⟨c₀, j₁⟩ := x₁
  obtain ⟨c₀', j₂⟩ := x₂
  obtain rfl : c₀ = c₀' := hfst
  have hne := h.curve_ne' h.mem_Icc₁ h.mem_Icc₂ h.lt
  have hj1 : j₂ ≠ j₁ := by
    rintro rfl
    rw [ho₁] at ho₂
    exact Bool.noConfusion ho₂
  have hj2 : j₂ ≠ j₁ + 2 := by
    rintro rfl
    have := hm'.markPoint_opp (c₀, j₁)
    rw [hx₁] at this
    exact hne (this.symm.trans hx₂)
  have key : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 2 → j = i + 1 ∨ j = i + 3 := by decide
  have hj : j₂ = j₁ + 1 ∨ j₂ = j₁ + 3 := key j₁ j₂ hj1 hj2
  refine ⟨c₀, j₁, j₂, hj, hx₁, ho₁, hx₂, ho₂, ?_⟩
  -- the arc of the loop
  obtain ⟨hc₁, hs₁⟩ := T'.curve_eq_imp (hm'.par_mem_familyDomain (Sum.inl (c₀, j₁))) hf₁ hx₁
  have hcur : ∀ θ, T'.curve (comp' (Sum.inl (c₀, j₁))) (par' (Sum.inl (c₀, j₁)) + θ) =
      T'.curve x (τ₁ + θ) := fun θ => by
    rw [hc₁] at hs₁ ⊢
    exact T'.curve_eq_of_sameParam (hs₁.add_right θ)
  refine hm'.edge_eq_of ho₁ ho₂ (δ := τ₂ - τ₁) (by linarith [h.lt]) ?_ ?_ ?_
  · rw [hcur, hx₂]
    congr 1
    ring
  · intro i hci
    have hm := h.base.mem 0
    rw [hci] at hc₁
    subst hc₁
    have hm₁ : 0 < lo ∧ hi < 1 := hm
    have h3 : par' (Sum.inl (c₀, j₁)) = τ₁ := by
      rw [hci] at hs₁
      exact hs₁
    rw [h3]
    linarith [h.lt_hi]
  · intro θ hθ hcr
    rw [hcur] at hcr
    rcases h.eq_or_eq_of_mem_crossings' ⟨by linarith [h.lo_lt, hθ.1], by linarith [h.lt_hi, hθ.2]⟩
      hcr with h3 | h3
    · linarith [hθ.1]
    · linarith [hθ.2]

/-- **The loop closes up.**  In a code of the second tangle, the end along which the tangle runs
out of the double point at the second parameter is joined by an arc to the end along which it
runs in at the first exactly when the component of the window is closed and has no crossing in
the first tangle. -/
theorem edge_opp_iff (h : IsCurlChange T T' x lo hi τ₁ τ₂)
    (hm' : D'.IsMarking o' T' comp' par') {c₀ : D'.Crossing} {j₁ j₂ : ZMod 4}
    (hx₁ : RawPD.markPoint T' comp' par' (Sum.inl (c₀, j₁)) = T'.curve x τ₁)
    (ho₁ : o'.out (Sum.inl (c₀, j₁)) = true)
    (hx₂ : RawPD.markPoint T' comp' par' (Sum.inl (c₀, j₂)) = T'.curve x τ₂)
    (ho₂ : o'.out (Sum.inl (c₀, j₂)) = false) :
    D'.edge (Sum.inl (c₀, j₂ + 2)) = Sum.inl (c₀, j₁ + 2) ↔
      ∃ j₀, x = Sum.inr j₀ ∧ ∀ t, proj (T.circle j₀ t) ∉ T.crossings := by
  have hT' := h.base.generic'
  have hP₀ := h.proj_mem_crossings'
  have hf₁ := h.mem_familyDomain h.mem_Icc₁
  have hf₂ := h.mem_familyDomain h.mem_Icc₂
  have hoff := h.not_sameParam_of_mem_crossings
  -- the two other ends at the crossing
  have hy₁ : RawPD.markPoint T' comp' par' (Sum.inl (c₀, j₁ + 2)) = T'.curve x τ₁ :=
    (hm'.markPoint_opp (c₀, j₁)).trans hx₁
  have hy₂ : RawPD.markPoint T' comp' par' (Sum.inl (c₀, j₂ + 2)) = T'.curve x τ₂ :=
    (hm'.markPoint_opp (c₀, j₂)).trans hx₂
  have hq₁ : o'.out (Sum.inl (c₀, j₁ + 2)) = false := by
    have := o'.out_opp (c₀, j₁)
    rw [ho₁] at this
    exact this
  have hq₂ : o'.out (Sum.inl (c₀, j₂ + 2)) = true := by
    have := o'.out_opp (c₀, j₂)
    rw [ho₂] at this
    exact this
  obtain ⟨hc₂, hs₂⟩ := T'.curve_eq_imp (hm'.par_mem_familyDomain (Sum.inl (c₀, j₂ + 2))) hf₂ hy₂
  have hcur : ∀ θ, T'.curve (comp' (Sum.inl (c₀, j₂ + 2))) (par' (Sum.inl (c₀, j₂ + 2)) + θ) =
      T'.curve x (τ₂ + θ) := fun θ => by
    rw [hc₂] at hs₂ ⊢
    exact T'.curve_eq_of_sameParam (hs₂.add_right θ)
  have hlen : ∀ j₀, x = Sum.inr j₀ → hi - lo < 1 := by
    rintro j₀ rfl
    exact h.base.mem 0
  constructor
  · intro hedge
    obtain ⟨δ, hδ, -, hpt, harc, hfree⟩ := hm'.exists_edge hq₂
    rw [hedge, hy₁, hcur] at hpt
    rcases x with i | j₀
    · -- on an arc the tangle does not come back
      have hm : 0 < lo ∧ hi < 1 := h.base.mem 0
      have h3 : par' (Sum.inl (c₀, j₂ + 2)) = τ₂ := by
        rw [hc₂] at hs₂
        exact hs₂
      have h4 := harc i hc₂
      rw [h3] at h4
      have h5 : τ₁ = τ₂ + δ := (T'.curve_eq_imp hf₁
        (show τ₂ + δ ∈ Icc (0 : ℝ) 1 from ⟨by linarith [h.lo_lt, h.lt], h4⟩) hpt).2
      linarith [h.lt]
    · refine ⟨j₀, rfl, fun t hcr => ?_⟩
      have hl := hlen j₀ rfl
      obtain ⟨z, hz⟩ := (T'.curve_eq_imp hf₁ (mem_univ _) hpt).2
      -- the arc of the code ends after one turn
      have hz1 : z ≤ -1 := by
        have : (z : ℝ) < 0 := by rw [← hz]; linarith [h.lt]
        have : z < 0 := by exact_mod_cast this
        omega
      have hz1' : (z : ℝ) ≤ -1 := by exact_mod_cast hz1
      have hδ' : τ₁ + 1 - τ₂ ≤ δ := by linarith
      -- a crossing of the first tangle on the component
      have hoff' := hoff (Sum.inr j₀) t (mem_univ t) hcr 0 rfl
      have e1 : T'.curve (Sum.inr j₀) t = T.curve (Sum.inr j₀) t :=
        h.base.curve_eq_of_mem_crossings hoff (mem_univ t) hcr
      have hcr' : proj (T'.curve (Sum.inr j₀) t) ∈ T'.crossings := by
        rw [e1]
        exact h.base.crossings_subset hoff hcr
      have hfl1 := Int.floor_le (t - τ₂)
      have hfl2 := Int.lt_floor_add_one (t - τ₂)
      have hsame : ∀ m : ℤ, SameParam (Sum.inr j₀ : Fin k ⊕ Fin l) (t - ⌊t - τ₂⌋ + m) t :=
        fun m => ⟨m - ⌊t - τ₂⌋, by push_cast; ring⟩
      rcases lt_trichotomy (t - ⌊t - τ₂⌋) τ₂ with h6 | h6 | h6
      · linarith
      · have := hsame 0
        rw [Int.cast_zero, add_zero, h6] at this
        exact hoff' τ₂ h.mem_Icc₂ this
      · rcases lt_or_ge (t - ⌊t - τ₂⌋) (τ₁ + 1) with h7 | h7
        · refine hfree (t - ⌊t - τ₂⌋ - τ₂) ⟨by linarith, by linarith⟩ ?_
          rw [hcur]
          have h8 : τ₂ + (t - ⌊t - τ₂⌋ - τ₂) = t - ⌊t - τ₂⌋ + (0 : ℤ) := by push_cast; ring
          rw [h8, T'.curve_eq_of_sameParam (hsame 0)]
          exact hcr'
        · have := hsame (-1)
          exact hoff' (t - ⌊t - τ₂⌋ + (-1 : ℤ))
            ⟨by push_cast; linarith [h.lo_lt], by push_cast; linarith [h.lt_hi]⟩ this
  · rintro ⟨j₀, rfl, hfreeT⟩
    have hl := hlen j₀ rfl
    refine hm'.edge_eq_of hq₂ hq₁ (δ := τ₁ + 1 - τ₂) (by linarith [h.lo_lt, h.lt_hi]) ?_ ?_ ?_
    · rw [hcur, hy₁]
      exact T'.curve_eq_of_sameParam ⟨-1, by push_cast; ring⟩
    · intro i hi
      rw [hi] at hc₂
      exact absurd hc₂ Sum.inl_ne_inr
    · intro θ hθ hcr
      rw [hcur] at hcr
      rcases h.mem_crossings_or hcr with h3 | h3
      · have e1 := h.base.curve_eq_of_proj_mem_crossings' hoff (mem_univ (τ₂ + θ)) h3
        exact hfreeT (τ₂ + θ) (by
          show proj (T.curve (Sum.inr j₀) (τ₂ + θ)) ∈ T.crossings
          rw [e1]
          exact h3)
      · have h4 := hT'.2.2 _ (T'.curve_mem_carrier_of_mem_familyDomain hf₁) _
          (T'.curve_mem_carrier_of_mem_familyDomain hf₂) _
          (T'.curve_mem_carrier_of_mem_familyDomain (mem_univ (τ₂ + θ))) h.proj_eq
          (h.proj_eq.symm.trans h3.symm)
        rcases h4 with h4 | h4 | h4
        · exact h.curve_ne' h.mem_Icc₁ h.mem_Icc₂ h.lt h4
        · obtain ⟨z, hz⟩ := (T'.curve_eq_imp hf₂ (mem_univ _) h4).2
          have h5 : (-1 : ℝ) < z := by rw [← hz]; linarith [hθ.2, h.lt]
          have h6 : (z : ℝ) < 0 := by rw [← hz]; linarith [hθ.1]
          have h7 : (-1 : ℤ) < z := by exact_mod_cast h5
          have h8 : z < 0 := by exact_mod_cast h6
          omega
        · obtain ⟨z, hz⟩ := (T'.curve_eq_imp hf₁ (mem_univ _) h4).2
          have h5 : (-1 : ℝ) < z := by rw [← hz]; linarith [hθ.2]
          have h6 : (z : ℝ) < 0 := by rw [← hz]; linarith [hθ.1, h.lt]
          have h7 : (-1 : ℤ) < z := by exact_mod_cast h5
          have h8 : z < 0 := by exact_mod_cast h6
          omega

/-- **The closed components without crossings.**  The first tangle has the closed components
without crossings of the second and, if the component of the window is closed and has no
crossing in the first tangle, this one more. -/
theorem card_free_circles (h : IsCurlChange T T' x lo hi τ₁ τ₂)
    [Decidable (∃ j₀, x = Sum.inr j₀ ∧ ∀ t, proj (T.circle j₀ t) ∉ T.crossings)] :
    Nat.card {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings} =
      Nat.card {j : Fin l // ∀ t, proj (T'.circle j t) ∉ T'.crossings} +
        (if ∃ j₀, x = Sum.inr j₀ ∧ ∀ t, proj (T.circle j₀ t) ∉ T.crossings then 1 else 0) := by
  rw [h.base.card_free_circles h.not_sameParam_of_mem_crossings
    fun _ => ⟨τ₁, h.proj_mem_crossings'⟩]
  congr 1
  split_ifs with hQ
  · obtain ⟨j₀, rfl, hj₀⟩ := hQ
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun j j' => Subtype.ext (by
      obtain ⟨-, -, e⟩ := j.2
      obtain ⟨-, -, e'⟩ := j'.2
      exact Sum.inr_injective (e.symm.trans e'))⟩, ⟨⟨j₀, hj₀, 0, rfl⟩⟩⟩
  · rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun j => hQ ⟨j.1, by obtain ⟨-, -, e⟩ := j.2; exact e, j.2.1⟩⟩

/-- **A curl of the tangle is a curl of its code.**  If the tangle `T'` is the tangle `T` with a
curl, then every oriented code of the diagram of `T'` is an oriented code of the diagram of `T`
with a curl added. -/
theorem addsOrientedCurl (h : IsCurlChange T T' x lo hi τ₁ τ₂) {D D' : RawPD a b}
    {o : D.Orientation} {o' : D'.Orientation} (hD : D.Presents o T) (hD' : D'.Presents o' T') :
    RawPD.AddsOrientedCurl ⟨D, o⟩ ⟨D', o'⟩ := by
  classical
  obtain ⟨hT, comp, par, hm⟩ := hD
  obtain ⟨hT', comp', par', hm'⟩ := hD'
  have hoff := h.not_sameParam_of_mem_crossings
  obtain ⟨hA₀, hA₁⟩ := h.base.agree_of_isMarking hoff hm
  have hE : ∀ p,
      RawPD.markPoint T' comp' par' (Sum.inr p) = RawPD.markPoint T comp par (Sum.inr p) ∧
      o'.out (Sum.inr p) = o.out (Sum.inr p) := fun p =>
    ⟨hm.markPoint_inr_eq hm' h.base.endPoint_eq h.base.height_eq p,
      hm.out_inr_eq hm' h.base.endPoint_eq h.base.height_eq p⟩
  obtain ⟨c₀, j₁, j₂, hj, hx₁, ho₁, hx₂, ho₂, hedge₁₂⟩ := h.exists_curl_darts hm'
  -- the crossing of the double point is the only one that is not a crossing of the first tangle
  have hmem : ∀ c, c ∈ [c₀] ↔
      proj (RawPD.markPoint T' comp' par' (Sum.inl (c, 0))) ∉ T.crossings := by
    intro c
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      rw [hm'.proj_markPoint_eq_of_fst_eq (x := (c, 0)) (y := (c, j₁)) rfl, hx₁]
      exact h.proj_notMem_crossings
    · intro hc
      rcases h.mem_crossings_or (hm'.proj_markPoint_mem_crossings (c, 0)) with h1 | h1
      · exact absurd h1 hc
      · exact hm'.fst_eq_of_proj_markPoint_eq (x := (c, 0)) (y := (c₀, j₁)) (by rw [h1, hx₁])
  obtain ⟨f, r, hinj, hrange, hedge, hover, hout, -⟩ :=
    hm.exists_erases hm' hT hT' hE hA₀ hA₁ (List.nodup_singleton c₀) hmem
  -- the strands that close up
  have hloops : D.loops = D'.loops + D'.closedStrands [c₀] := by
    obtain ⟨hP, hQ⟩ := Diagram.curl_closes_iff (q := fun k => (Sum.inl (c₀, k) : D'.Dart))
      D'.edge_edge (D'.inl_mk_injective c₀) hj hedge₁₂
    rw [RawPD.closedStrands_singleton D' c₀ (P := False)
        (Q := ∃ j₀, x = Sum.inr j₀ ∧ ∀ t, proj (T.circle j₀ t) ∉ T.crossings)
        ⟨fun h' => hP h', False.elim⟩
        ((RawPD.detach_closes_iff D'.edge_edge D'.edge_ne c₀).trans
          (hQ.trans (h.edge_opp_iff hm' hx₁ ho₁ hx₂ ho₂))),
      if_neg not_false, Nat.zero_add, hm.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hm'.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact h.card_free_circles
  have herase : D'.ErasesCarrying [c₀] D o'.out o.out :=
    ⟨f, r, ⟨hloops, hinj, hrange, hedge, hover⟩, hout⟩
  rcases hj with rfl | rfl
  · exact ⟨(c₀, j₁), hedge₁₂, herase⟩
  · refine ⟨(c₀, j₁ + 3), ?_, herase⟩
    have h1 : D'.rot (c₀, j₁ + 3) = (c₀, j₁) := by
      show (c₀, j₁ + 3 + 1) = (c₀, j₁)
      have h2 : (3 + 1 : ZMod 4) = 0 := by decide
      rw [add_assoc, h2, add_zero]
    rw [h1, ← hedge₁₂, D'.edge_edge]

end IsCurlChange

end TangleB
