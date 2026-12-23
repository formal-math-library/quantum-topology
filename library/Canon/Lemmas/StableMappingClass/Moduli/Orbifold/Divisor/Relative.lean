/-
Complex cochains which kill the relative cycles of a pair of open sets.
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.SingularCohomology.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Cochains killing relative cycles

Let `S` be a closed subset of a space and `W` an open one.  A complex cocycle on `W` which
vanishes off `S` kills the cycles of `W` relative to `W \ S` as soon as it is a coboundary of a
cochain vanishing off `S`; the converse holds as `ℂ` is divisible.  The property passes to a union
of two open sets when the cocycles of one degree less have it on their intersection.  With `S`
the whole space it says that the cochain kills the cycles of `W`.

## Main definitions

* `StableMappingClass.Moduli.IsRelCocycleOn S W T`: a cocycle on `W` vanishing off `S`.
* `StableMappingClass.Moduli.KillsRelCycles S W T`: it kills the relative cycles.

## Main results

* `StableMappingClass.Moduli.KillsRelCycles.exists_primitive`: universal coefficients.
* `StableMappingClass.Moduli.KillsRelCycles.union`: the Mayer–Vietoris step, also from
  primitives (`StableMappingClass.Moduli.KillsRelCycles.union_of_primitives`).
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type u} [TopologicalSpace X] {S W W' : Set X} {k : ℕ}

/-- A cochain which vanishes on `W \ S` and is a cocycle on `W`. -/
def IsRelCocycleOn (S W : Set X) {k : ℕ} (T : singularCochain X ℂ k) : Prop :=
  IsVanishingOn T (W \ S) ∧ IsVanishingOn (singularCoboundary ℂ X ℂ k T) W

/-- A cochain which takes the value zero on the chains of `W` with boundary in `W \ S`. -/
def KillsRelCycles (S W : Set X) {k : ℕ} (T : singularCochain X ℂ k) : Prop :=
  ∀ z ∈ singularChainsIn X W k,
    singularChainBoundary X k z ∈ singularChainsIn X (W \ S) (k - 1) →
      Finsupp.linearCombination ℤ T z = 0

/-- A cocycle on `W` is a cocycle on smaller sets. -/
theorem IsRelCocycleOn.mono {T : singularCochain X ℂ k} (h : IsRelCocycleOn S W T)
    (hW : W' ⊆ W) : IsRelCocycleOn S W' T :=
  ⟨h.1.mono (sdiff_subset_sdiff_left hW), h.2.mono hW⟩

/-- A cochain killing the relative cycles of `W` kills those of smaller sets. -/
theorem KillsRelCycles.mono {T : singularCochain X ℂ k} (h : KillsRelCycles S W T)
    (hW : W' ⊆ W) : KillsRelCycles S W' T := fun z hz hdz =>
  h z (singularChainsIn_mono hW k hz) (singularChainsIn_mono (sdiff_subset_sdiff_left hW) _ hdz)

/-- Every cochain kills the chains of the empty set. -/
theorem killsRelCycles_empty (T : singularCochain X ℂ k) : KillsRelCycles S (∅ : Set X) T :=
  fun z hz _ => by
    rw [eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_empty ∅) hz hz, map_zero]

/-- In degree zero the cochains killing relative cycles vanish on the set. -/
theorem KillsRelCycles.isVanishingOn_zero {T : singularCochain X ℂ 0}
    (h : KillsRelCycles S W T) : IsVanishingOn T W := fun σ hσ => by
  have h1 := h _ (single_mem_singularChainsIn_of_forall_mem σ hσ 1) (Submodule.zero_mem _)
  rwa [Finsupp.linearCombination_single, one_smul] at h1

/-- A cochain vanishing on `W` kills its relative cycles. -/
theorem killsRelCycles_of_isVanishingOn {T : singularCochain X ℂ k} (h : IsVanishingOn T W) :
    KillsRelCycles S W T := fun _ hz _ => IsVanishingOn.linearCombination_eq_zero h hz

/-- **Universal coefficients.**  A cochain killing the relative cycles is on `W` the coboundary of
a cochain vanishing on `W \ S`. -/
theorem KillsRelCycles.exists_primitive {T : singularCochain X ℂ (k + 1)}
    (h : KillsRelCycles S W T) :
    ∃ β : singularCochain X ℂ k, IsVanishingOn β (W \ S) ∧
      IsVanishingOn (T - singularCoboundary ℂ X ℂ k β) W := by
  let g : singularChainsIn X W (k + 1) × singularChainsIn X (W \ S) k →ₗ[ℤ] singularChain X k :=
    ((singularChainBoundary X (k + 1)).comp (singularChainsIn X W (k + 1)).subtype).coprod
      (singularChainsIn X (W \ S) k).subtype
  let f : singularChainsIn X W (k + 1) × singularChainsIn X (W \ S) k →ₗ[ℤ] ℂ :=
    ((Finsupp.linearCombination ℤ T).comp (singularChainsIn X W (k + 1)).subtype).comp
      (LinearMap.fst ℤ _ _)
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℂ) g f (by
    rintro ⟨c, u⟩ hcu
    obtain ⟨d, hd⟩ : ∃ d : singularChain X k, d = singularChainBoundary X (k + 1) c := ⟨_, rfl⟩
    have hcu' : d + (u : singularChain X k) = 0 := by rw [hd]; exact hcu
    refine h c c.2 ?_
    rw [← hd, eq_neg_of_add_eq_zero_left hcu']
    exact Submodule.neg_mem _ u.2)
  refine ⟨cochainOfLinearMap e, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · have h1 := LinearMap.congr_fun he
      (0, ⟨_, single_mem_singularChainsIn_of_forall_mem σ hσ 1⟩)
    simpa [g, f, cochainOfLinearMap] using h1
  · have h1 := LinearMap.congr_fun he
      (⟨_, single_mem_singularChainsIn_of_forall_mem σ hσ 1⟩, 0)
    rw [Pi.sub_apply, sub_eq_zero, singularCoboundary_cochainOfLinearMap_apply]
    simpa [g, f] using h1.symm

open Classical in
/-- The value of a cochain on the simplices in `W`, zero on the others. -/
def restrictCochain (W : Set X) (T : singularCochain X ℂ k) : singularCochain X ℂ k :=
  fun σ => if ∀ t, SingularSimplex.toMap σ t ∈ W then T σ else 0

/-- The cochain cut to `W` agrees with the cochain on `W`. -/
theorem isVanishingOn_restrictCochain_sub (T : singularCochain X ℂ k) :
    IsVanishingOn (restrictCochain W T - T) W := fun σ hσ => by
  rw [Pi.sub_apply, restrictCochain, if_pos hσ, sub_self]

/-- The cochain cut to `W` vanishes wherever on `W` the cochain does. -/
theorem isVanishingOn_restrictCochain {T : singularCochain X ℂ k} {A : Set X}
    (hT : IsVanishingOn T (W ∩ A)) : IsVanishingOn (restrictCochain W T) A := fun σ hσ => by
  rw [restrictCochain]
  split_ifs with h
  · exact hT σ fun t => ⟨h t, hσ t⟩
  · rfl

/-- **Gluing primitives.**  A cocycle vanishing off `S` kills the relative cycles of `W ∪ W'`
when it has primitives on `W` and on `W'` whose difference kills those of `W ∩ W'`. -/
theorem KillsRelCycles.union_of_primitives (hS : IsClosed S) (hW : IsOpen W) (hW' : IsOpen W')
    {m : ℕ} {T : singularCochain X ℂ (m + 1)} (hT : IsRelCocycleOn S (W ∪ W') T)
    {β β' : singularCochain X ℂ m} (hβS : IsVanishingOn β (W \ S))
    (hβ : IsVanishingOn (T - singularCoboundary ℂ X ℂ m β) W)
    (hβ'S : IsVanishingOn β' (W' \ S))
    (hβ' : IsVanishingOn (T - singularCoboundary ℂ X ℂ m β') W')
    (hkill : KillsRelCycles S (W ∩ W') (β - β')) :
    KillsRelCycles S (W ∪ W') T := by
  -- the two primitives can be made to agree on the intersection
  obtain ⟨β'', hβ''S, hβ'', hagree⟩ : ∃ β'' : singularCochain X ℂ m,
      IsVanishingOn β'' (W' \ S) ∧
        IsVanishingOn (T - singularCoboundary ℂ X ℂ m β'') W' ∧
        IsVanishingOn (β - β'') (W ∩ W') := by
    rcases m with _ | i
    · exact ⟨β', hβ'S, hβ', hkill.isVanishingOn_zero⟩
    obtain ⟨γ, hγS, hγ⟩ := hkill.exists_primitive
    refine ⟨β' + singularCoboundary ℂ X ℂ i (restrictCochain (W ∩ W') γ),
      hβ'S.add (IsVanishingOn.singularCoboundary ℂ (isVanishingOn_restrictCochain
        (hγS.mono fun x hx => ⟨hx.1, hx.2.2⟩))), ?_, ?_⟩
    · rwa [map_add, singularCoboundary_singularCoboundary, add_zero]
    · have := hγ.sub (IsVanishingOn.singularCoboundary ℂ
        (isVanishingOn_restrictCochain_sub (W := W ∩ W') γ))
      rw [map_sub, sub_sub_sub_eq, add_comm (singularCoboundary ℂ X ℂ i γ)] at this
      convert this using 1
      abel
  classical
  let B : singularCochain X ℂ m := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ W then β σ else restrictCochain W' β'' σ
  have hBS : IsVanishingOn B ((W ∪ W') \ S) := fun σ hσ => by
    simp only [B]
    split_ifs with hW
    · exact hβS σ fun t => ⟨hW t, (hσ t).2⟩
    · exact isVanishingOn_restrictCochain
        (hβ''S.mono fun x hx => ⟨hx.1, hx.2.2⟩) σ hσ
  have hBW : IsVanishingOn (B - β) W := fun σ hσ => by
    simp only [B, Pi.sub_apply, if_pos hσ, sub_self]
  have hBW' : IsVanishingOn (B - β'') W' := fun σ hσ => by
    simp only [B, Pi.sub_apply]
    split_ifs with hW
    · exact hagree σ fun t => ⟨hW t, hσ t⟩
    · rw [restrictCochain, if_pos hσ, sub_self]
  -- the rest is concentrated on the small simplices
  set Ξ := T - singularCoboundary ℂ X ℂ m B with hΞ
  have hΞW : IsVanishingOn Ξ W := by
    have := hβ.sub (IsVanishingOn.singularCoboundary ℂ hBW)
    rw [map_sub, sub_sub_sub_cancel_right] at this
    exact this
  have hΞW' : IsVanishingOn Ξ W' := by
    have := hβ''.sub (IsVanishingOn.singularCoboundary ℂ hBW')
    rw [map_sub, sub_sub_sub_cancel_right] at this
    exact this
  have hdΞ : IsVanishingOn (singularCoboundary ℂ X ℂ (m + 1) Ξ) (W ∪ W') := by
    rw [hΞ, map_sub, singularCoboundary_singularCoboundary, sub_zero]
    exact hT.2
  obtain ⟨ζ, hζW, hζW', hζ⟩ :=
    exists_isVanishingOn_sub_coboundary_union hW hW' Ξ hΞW hΞW' hdΞ
  have hunion : (W ∪ W') \ S = W \ S ∪ W' \ S := union_sdiff_distrib
  -- off `S` the correction is a coboundary
  have hζS : ∀ u ∈ singularChainsIn X ((W ∪ W') \ S) m, singularChainBoundary X m u = 0 →
      Finsupp.linearCombination ℤ ζ u = 0 := by
    have hdζ : IsVanishingOn (singularCoboundary ℂ X ℂ m ζ) (W \ S ∪ W' \ S) := by
      have := (hT.1.sub (IsVanishingOn.singularCoboundary ℂ hBS)).sub
        (hζ.mono (sdiff_subset (t := S)))
      rw [sub_sub_cancel] at this
      rwa [← hunion]
    rw [hunion]
    intro u hu hdu
    rcases m with _ | i
    · exact (isVanishingOn_union_of_isVanishingOn_zero (R := ℂ) (hW.sdiff hS) (hW'.sdiff hS) ζ
        (hζW.mono sdiff_subset) (hζW'.mono sdiff_subset) hdζ).linearCombination_eq_zero hu
    · obtain ⟨η, -, -, hη⟩ := exists_isVanishingOn_sub_coboundary_union (hW.sdiff hS)
        (hW'.sdiff hS) ζ (hζW.mono sdiff_subset) (hζW'.mono sdiff_subset) hdζ
      have := hη.linearCombination_eq_zero hu
      rwa [linearCombination_sub_cochain, linearCombination_singularCoboundary_eq (R := ℂ), hdu,
        map_zero, sub_zero] at this
  intro z hz hdz
  have h1 := hζ.linearCombination_eq_zero hz
  rw [hΞ, linearCombination_sub_cochain, linearCombination_sub_cochain,
    linearCombination_singularCoboundary_eq (R := ℂ),
    linearCombination_singularCoboundary_eq (R := ℂ), hBS.linearCombination_eq_zero hdz,
    hζS _ hdz (singularChainBoundary_singularChainBoundary_succ m z), sub_zero, sub_zero] at h1
  exact h1

/-- **The Mayer–Vietoris step.**  A cocycle vanishing off `S` kills the relative cycles of
`W ∪ W'` when it kills those of `W` and of `W'` and, in degree one less, every such cocycle on
`W ∩ W'` kills those of `W ∩ W'`. -/
theorem KillsRelCycles.union (hS : IsClosed S) (hW : IsOpen W) (hW' : IsOpen W')
    {T : singularCochain X ℂ k} (hT : IsRelCocycleOn S (W ∪ W') T)
    (h : KillsRelCycles S W T) (h' : KillsRelCycles S W' T)
    (hlow : ∀ j, k = j + 1 → ∀ T' : singularCochain X ℂ j, IsRelCocycleOn S (W ∩ W') T' →
      KillsRelCycles S (W ∩ W') T') :
    KillsRelCycles S (W ∪ W') T := by
  rcases k with _ | m
  · refine killsRelCycles_of_isVanishingOn ?_
    exact isVanishingOn_union_of_isVanishingOn_zero (R := ℂ) hW hW' T h.isVanishingOn_zero
      h'.isVanishingOn_zero hT.2
  obtain ⟨β, hβS, hβ⟩ := h.exists_primitive
  obtain ⟨β', hβ'S, hβ'⟩ := h'.exists_primitive
  refine KillsRelCycles.union_of_primitives hS hW hW' hT hβS hβ hβ'S hβ' (hlow m rfl _
    ⟨(hβS.mono (sdiff_subset_sdiff_left inter_subset_left)).sub
      (hβ'S.mono (sdiff_subset_sdiff_left inter_subset_right)), ?_⟩)
  rw [map_sub]
  have := (hβ'.mono inter_subset_right (T := W ∩ W')).sub
    (hβ.mono inter_subset_left (T := W ∩ W'))
  rwa [sub_sub_sub_cancel_left] at this

/-- A cochain killing the relative cycles of the finite unions of a family kills those of the
union of the family. -/
theorem killsRelCycles_iUnion_of_finset {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    {T : singularCochain X ℂ k}
    (h : ∀ t : Finset ι, KillsRelCycles S (⋃ i ∈ t, U i) T) :
    KillsRelCycles S (⋃ i, U i) T := by
  classical
  intro z hz hdz
  have hK : ∀ {j : ℕ} {c : singularChain X j}, c ∈ singularChainsIn X (⋃ i, U i) j →
      ∃ t : Finset ι, c ∈ singularChainsIn X (⋃ i ∈ t, U i) j := fun {j c} hc => by
    obtain ⟨t, ht⟩ := (c.support.isCompact_biUnion (f := fun σ => range (SingularSimplex.toMap σ))
      fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous).elim_finite_subcover U hU
        (iUnion₂_subset fun σ hσ => range_subset_iff.2 ((mem_singularChainsIn_iff c).1 hc σ hσ))
    exact ⟨t, (mem_singularChainsIn_iff c).2 fun σ hσ s =>
      ht (mem_biUnion hσ (mem_range_self s))⟩
  obtain ⟨t, ht⟩ := hK hz
  refine h t z ht ?_
  rw [sdiff_eq] at hdz ⊢
  exact mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn ht)
    (singularChainsIn_mono inter_subset_right _ hdz)

end StableMappingClass.Moduli
