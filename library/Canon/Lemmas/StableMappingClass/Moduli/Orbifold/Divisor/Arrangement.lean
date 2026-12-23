/-
Purity for closed subsets of finite unions of hyperplanes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Hyperplane

/-!
# Purity for arrangements of hyperplanes

Let `A` be the union of the kernels of finitely many nonzero functionals on a complex normed
space and `S ⊆ A` closed.  A cocycle of degree less than two vanishing off `S` kills the relative
cycles of every open set, and one of degree two does so as soon as it does near every point of
`A` that lies on one hyperplane only.

Route: induction on the hyperplanes, the Mayer–Vietoris argument for one of them being
`killsRelCycles_biUnion_convex`; from `A` to `S` by the vanishing in the degree below.

## Main definitions

* `StableMappingClass.Moduli.arrangement t ℓ`: the union of the hyperplanes.

## Main results

* `StableMappingClass.Moduli.killsRelCycles_arrangement`: the statement for `A`.
* `StableMappingClass.Moduli.killsRelCycles_of_subset_arrangement`: the statement for `S`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

noncomputable section

namespace StableMappingClass.Moduli

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type}

/-- The union of the kernels of the functionals `ℓ i`, `i ∈ t`. -/
def arrangement (t : Finset ι) (ℓ : ι → E →L[ℂ] ℂ) : Set E :=
  {v | ∃ i ∈ t, ℓ i v = 0}

/-- A point lies on the hyperplane of `i` and on no other hyperplane of the arrangement. -/
def IsGenericPoint (t : Finset ι) (ℓ : ι → E →L[ℂ] ℂ) (i : ι) (p : E) : Prop :=
  ℓ i p = 0 ∧ ∀ j ∈ t, ℓ j p = 0 → ∀ v, ℓ j v = 0 ↔ ℓ i v = 0

/-- Two hyperplanes one of which contains the other are equal. -/
theorem apply_eq_zero_iff_of_forall {ℓ m : E →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) (hm : m ≠ 0)
    (h : ∀ v, ℓ v = 0 → m v = 0) (v : E) : m v = 0 ↔ ℓ v = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hℓ (ContinuousLinearMap.ext hall)
  have hmul : ∀ w, m w = ℓ w / ℓ u * m u := fun w => by
    have h1 := h (w - (ℓ w / ℓ u) • u) (by rw [map_sub, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ hu, sub_self])
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
  refine ⟨fun h0 => ?_, h v⟩
  by_contra hv
  have hu0 : m u = 0 := by
    rw [hmul v] at h0
    exact (mul_eq_zero.1 h0).resolve_left (div_ne_zero hv hu)
  exact hm (ContinuousLinearMap.ext fun w => by rw [hmul w, hu0, mul_zero]; rfl)

/-- A hyperplane meeting an open set has there a point on no other hyperplane. -/
theorem exists_isGenericPoint (t : Finset ι) {ℓ : ι → E →L[ℂ] ℂ} (hℓ : ∀ i ∈ t, ℓ i ≠ 0)
    {i : ι} (hi : ℓ i ≠ 0) {C : Set E} (hC : IsOpen C) {w : E} (hw : w ∈ C) (hiw : ℓ i w = 0) :
    ∃ p ∈ C, IsGenericPoint t ℓ i p := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨w, hw, hiw, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert j t _ ih =>
    obtain ⟨p, hpC, hip, hp⟩ := ih fun l hl => hℓ l (Finset.mem_insert_of_mem hl)
    by_cases hj : ℓ j p = 0 → ∀ v, ℓ j v = 0 ↔ ℓ i v = 0
    · exact ⟨p, hpC, hip, (Finset.forall_mem_insert ..).2 ⟨hj, hp⟩⟩
    push Not at hj
    obtain ⟨hjp, v₀, hv₀⟩ := hj
    obtain ⟨v, hiv, hjv⟩ : ∃ v, ℓ i v = 0 ∧ ℓ j v ≠ 0 := by
      by_contra hall
      push Not at hall
      have := apply_eq_zero_iff_of_forall hi (hℓ j (Finset.mem_insert_self j t)) hall v₀
      rcases hv₀ with ⟨a, b⟩ | ⟨a, b⟩
      · exact b (this.1 a)
      · exact a (this.2 b)
    -- move `p` a little in the direction of `v`
    have hcont : ∀ l : E →L[ℂ] ℂ, Continuous fun ε : ℝ => l (p + (ε : ℂ) • v) :=
      fun l => l.continuous.comp (by fun_prop)
    have hev : ∀ᶠ ε : ℝ in nhds 0, p + (ε : ℂ) • v ∈ C ∧
        ∀ l ∈ t, ℓ l p ≠ 0 → ℓ l (p + (ε : ℂ) • v) ≠ 0 := by
      refine Filter.Eventually.and ?_ (t.finite_toSet.eventually_all.2 fun l _ => ?_)
      · have h0 : Continuous fun ε : ℝ => p + (ε : ℂ) • v := by fun_prop
        exact (h0.tendsto' 0 p (by simp)).eventually (hC.mem_nhds hpC)
      · by_cases hl : ℓ l p = 0
        · exact Filter.Eventually.of_forall fun ε h => absurd hl h
        · exact (((hcont (ℓ l)).tendsto' 0 (ℓ l p) (by simp)).eventually_ne hl).mono
            fun ε h _ => h
    obtain ⟨ε, ⟨hεC, hεt⟩, hε⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    refine ⟨p + (ε : ℂ) • v, hεC, by simp [hip, hiv],
      (Finset.forall_mem_insert ..).2 ⟨fun h0 => ?_, ?_⟩⟩
    · simp only [map_add, map_smul, hjp, zero_add, smul_eq_mul, mul_eq_zero] at h0
      exact absurd (Complex.ofReal_eq_zero.1 (h0.resolve_right hjv)) hε
    · intro l hl h0
      by_cases hlp : ℓ l p = 0
      · exact hp l hl hlp
      · exact absurd h0 (hεt l hl hlp)

/-- **Purity for an arrangement.**  A cocycle vanishing off the arrangement of degree at most two
kills the relative cycles of an open set, in degree two if it does near every generic point. -/
theorem killsRelCycles_arrangement (t : Finset ι) {ℓ : ι → E →L[ℂ] ℂ}
    (hℓ : ∀ i ∈ t, ℓ i ≠ 0) :
    ∀ {k : ℕ}, k ≤ 2 → ∀ {O : Set E}, IsOpen O → ∀ {T : singularCochain E ℂ k},
      IsRelCocycleOn (arrangement t ℓ) O T →
      (k = 2 → ∀ i ∈ t, ∀ p ∈ O, IsGenericPoint t ℓ i p →
        ∃ W, IsOpen W ∧ p ∈ W ∧ KillsRelCycles (arrangement t ℓ) W T) →
      KillsRelCycles (arrangement t ℓ) O T := by
  classical
  induction t using Finset.induction with
  | empty =>
    intro k _ O _ T hT _
    exact killsRelCycles_of_isVanishingOn (hT.1.mono fun v hv => ⟨hv, by simp [arrangement]⟩)
  | insert i t _ ih =>
    intro k hk O hO T hT h2
    have hℓi := hℓ i (Finset.mem_insert_self i t)
    obtain ⟨u, hu⟩ : ∃ u, ℓ i u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hℓi (ContinuousLinearMap.ext hall)
    obtain ⟨e, he⟩ : ∃ e, ℓ i e = 1 :=
      ⟨(ℓ i u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩
    set H : Set E := {v | ℓ i v = 0} with hH
    have hHc : IsClosed H := isClosed_eq (ℓ i).continuous continuous_const
    have hA : arrangement (insert i t) ℓ = H ∪ arrangement t ℓ := by
      ext v
      simp [arrangement, H]
    -- off the new hyperplane only the old ones count
    have hsub : (O \ H) \ arrangement t ℓ ⊆ O \ arrangement (insert i t) ℓ := fun v hv =>
      ⟨hv.1.1, fun h => (hA.subset h).elim hv.1.2 hv.2⟩
    have hold : KillsRelCycles (arrangement t ℓ) (O \ H) T := by
      refine ih (fun j hj => hℓ j (Finset.mem_insert_of_mem hj)) hk (hO.sdiff hHc)
        ⟨hT.1.mono hsub, hT.2.mono sdiff_subset⟩ fun hk2 j hj p hp hgen => ?_
      obtain ⟨W, hW, hpW, hkill⟩ := h2 hk2 j (Finset.mem_insert_of_mem hj) p hp.1
        ⟨hgen.1, (Finset.forall_mem_insert ..).2 ⟨fun h => absurd h hp.2, hgen.2⟩⟩
      refine ⟨W \ H, hW.sdiff hHc, ⟨hpW, hp.2⟩, fun z hz hdz => ?_⟩
      exact hkill z (singularChainsIn_mono sdiff_subset k hz) (singularChainsIn_mono
        (T := W \ arrangement (insert i t) ℓ)
        (fun v hv => ⟨hv.1.1, fun h => (hA.subset h).elim hv.1.2 hv.2⟩) _ hdz)
    rcases k with _ | m
    · refine killsRelCycles_of_isVanishingOn ?_
      exact (killsRelCycles_hyperplane (ℓ i) he hO two_pos
        ⟨hold.isVanishingOn_zero, hT.2⟩).isVanishingOn_zero
    obtain ⟨β, hβA, hβ⟩ := hold.exists_primitive
    set β' := restrictCochain (O \ H) β
    have hβ'A : IsVanishingOn β' (O \ arrangement (insert i t) ℓ) :=
      isVanishingOn_restrictCochain (hβA.mono fun v hv =>
        ⟨hv.1, fun h => hv.2.2 (hA.symm.subset (Or.inr h))⟩)
    -- what is left is concentrated on the new hyperplane
    have h1 : IsRelCocycleOn H O (T - singularCoboundary ℂ E ℂ m β') := by
      refine ⟨?_, ?_⟩
      · have := hβ.sub (IsVanishingOn.singularCoboundary ℂ
          (isVanishingOn_restrictCochain_sub (W := O \ H) β))
        rwa [map_sub, sub_sub_sub_cancel_right] at this
      · rw [map_sub, singularCoboundary_singularCoboundary, sub_zero]
        exact hT.2
    have hkill : KillsRelCycles H O (T - singularCoboundary ℂ E ℂ m β') := by
      by_cases hm : m + 1 < 2
      · exact killsRelCycles_hyperplane (ℓ i) he hO hm h1
      obtain rfl : m = 1 := by omega
      let C : {C : Set E // IsOpen C ∧ Convex ℝ C ∧ C ⊆ O} → Set E := Subtype.val
      have hO' : O = ⋃ j, C j := by
        refine subset_antisymm (fun v hv => ?_) (iUnion_subset fun j => j.2.2.2)
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO v hv
        exact mem_iUnion.2 ⟨⟨_, Metric.isOpen_ball, convex_ball v r, hball⟩,
          Metric.mem_ball_self hr⟩
      rw [hO']
      refine killsRelCycles_iUnion_of_finset (fun j => j.2.1) fun s => ?_
      refine killsRelCycles_biUnion_convex (ℓ i) he le_rfl s C (fun j _ => ⟨j.2.1, j.2.2.1⟩) _
        (h1.mono (iUnion₂_subset fun j _ => j.2.2.2)) fun _ j _ => ?_
      by_cases hmeet : ∃ w ∈ C j, ℓ i w = 0
      · obtain ⟨w, hw, hiw⟩ := hmeet
        obtain ⟨p, hpC, hgen⟩ := exists_isGenericPoint (insert i t) hℓ hℓi j.2.1 hw hiw
        obtain ⟨W, hW, hpW, hkillW⟩ :=
          h2 rfl i (Finset.mem_insert_self i t) p (j.2.2.2 hpC) hgen
        -- near `p` the arrangement is the new hyperplane
        set N : Set E := ⋂ l ∈ t, {v | ℓ l v = 0 → ℓ i v = 0} ∩ {v | ℓ l p ≠ 0 → ℓ l v ≠ 0}
        have hNnhds : N ∈ nhds p := by
          refine (Filter.biInter_finset_mem t).2 fun l hl => ?_
          by_cases hlp : ℓ l p = 0
          · exact Filter.mem_of_superset Filter.univ_mem fun v _ =>
              ⟨fun h => (hgen.2 l (Finset.mem_insert_of_mem hl) hlp v).1 h, fun h => absurd hlp h⟩
          · exact Filter.mem_of_superset ((isOpen_ne_fun (ℓ l).continuous continuous_const).mem_nhds
              hlp) fun v hv => ⟨fun h => absurd h hv, fun _ => hv⟩
        obtain ⟨N', hN'N, hN', hpN'⟩ := mem_nhds_iff.1 hNnhds
        refine killsRelCycles_of_meets (ℓ i) he j.2.1 j.2.2.1 ((hW.inter hN').inter j.2.1)
          inter_subset_right ⟨⟨hpW, hpN'⟩, hpC⟩ hgen.1 (h1.mono j.2.2.2) fun z hz hdz => ?_
        have hout : ∀ {v}, v ∈ (W ∩ N' ∩ C j) \ H → v ∈ (W ∩ O) \ arrangement (insert i t) ℓ := by
          intro v hv
          refine ⟨⟨hv.1.1.1, j.2.2.2 hv.1.2⟩, fun h => ?_⟩
          rcases hA.subset h with h | ⟨l, hl, hlv⟩
          · exact hv.2 h
          · exact hv.2 ((mem_iInter₂.1 (hN'N hv.1.1.2) l hl).1 hlv)
        rw [linearCombination_sub_cochain, linearCombination_singularCoboundary_eq (R := ℂ),
          hkillW z (singularChainsIn_mono (fun v hv => hv.1.1) 2 hz)
            (singularChainsIn_mono (T := W \ arrangement (insert i t) ℓ)
              (fun v hv => ⟨(hout hv).1.1, (hout hv).2⟩) _ hdz),
          IsVanishingOn.linearCombination_eq_zero hβ'A
            (singularChainsIn_mono (T := O \ arrangement (insert i t) ℓ)
              (fun v hv => ⟨(hout hv).1.2, (hout hv).2⟩) _ hdz), sub_zero]
      · exact killsRelCycles_of_isVanishingOn ((h1.mono j.2.2.2).1.mono fun v hv =>
          ⟨hv, fun h => hmeet ⟨v, hv, h⟩⟩)
    intro z hz hdz
    have := hkill z hz (singularChainsIn_mono (T := O \ H)
      (fun v hv => ⟨hv.1, fun h => hv.2 (hA.symm.subset (Or.inl h))⟩) _ hdz)
    rwa [linearCombination_sub_cochain, linearCombination_singularCoboundary_eq (R := ℂ),
      IsVanishingOn.linearCombination_eq_zero hβ'A hdz, sub_zero] at this

/-- **Purity for a closed subset of an arrangement.** -/
theorem killsRelCycles_of_subset_arrangement (t : Finset ι) {ℓ : ι → E →L[ℂ] ℂ}
    (hℓ : ∀ i ∈ t, ℓ i ≠ 0) {k : ℕ} (hk : k ≤ 2) {O S : Set E} (hO : IsOpen O)
    (hS : IsOpen (O \ S)) (hSA : O ∩ S ⊆ arrangement t ℓ) {T : singularCochain E ℂ k}
    (hT : IsRelCocycleOn S O T)
    (h2 : k = 2 → ∀ i ∈ t, ∀ p ∈ O, IsGenericPoint t ℓ i p →
      ∃ W, IsOpen W ∧ p ∈ W ∧ KillsRelCycles (arrangement t ℓ) W T) :
    KillsRelCycles S O T := by
  have hsub : O \ arrangement t ℓ ⊆ O \ S := fun v hv => ⟨hv.1, fun h => hv.2 (hSA ⟨hv.1, h⟩)⟩
  have hkill := killsRelCycles_arrangement t hℓ hk hO ⟨hT.1.mono hsub, hT.2⟩ h2
  rcases k with _ | m
  · exact killsRelCycles_of_isVanishingOn hkill.isVanishingOn_zero
  obtain ⟨β, hβA, hβ⟩ := hkill.exists_primitive
  intro z hz hdz
  have h0 := IsVanishingOn.linearCombination_eq_zero hβ hz
  rw [linearCombination_sub_cochain, linearCombination_singularCoboundary_eq (R := ℂ),
    sub_eq_zero] at h0
  rw [h0]
  have hrel : IsRelCocycleOn (arrangement t ℓ) (O \ S) β := by
    refine ⟨hβA.mono fun v hv => ⟨hv.1.1, hv.2⟩, ?_⟩
    have := hT.1.sub (hβ.mono (sdiff_subset (t := S)))
    rwa [sub_sub_cancel] at this
  refine killsRelCycles_arrangement t hℓ (by omega) hS hrel (fun h => absurd h (by omega)) _ hdz ?_
  have h := singularChainBoundary_singularChainBoundary_succ m z
  exact h.symm ▸ Submodule.zero_mem _

end StableMappingClass.Moduli
