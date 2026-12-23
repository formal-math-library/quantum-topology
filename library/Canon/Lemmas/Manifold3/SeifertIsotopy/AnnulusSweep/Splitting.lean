/-
Loops on a level of genus two that are null on the two sides.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Algebra
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelCurves

/-!
# A splitting read on its level

A surface `S` between two sets `lo` and `hi` splits the exterior of a knot as a compression body
and a handlebody do when its group has the two maps of `AnnulusSweep.Algebra`. Then embedded
loops of `S` that are null on opposite sides and not in `S` meet, and a loop that misses one null
above and is homotopic below to a central loop is there a proper power of a primitive element.

## Main definitions

* `Manifold3.SeifertIsotopy.SplitGroups`: the groups of a splitting.

## Main results

* `Manifold3.SeifertIsotopy.SplitGroups.false_of_null_disjoint`
* `Manifold3.SeifertIsotopy.SplitGroups.exists_proper_power`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Monoid Surface FundamentalGroup
open scoped commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- A loop in a smaller set is null in a larger one. -/
def IsNullIn {S : Set M} (T : Set M) (γ : C(Circle, S)) : Prop :=
  ∀ σ : C(Circle, T), (∀ ζ, (σ ζ : M) = γ ζ) → σ.Nullhomotopic

/-- A loop of `S` is homotopic in `T` to the loop `rim`. -/
def IsHomotopicIn {S : Set M} (T : Set M) (rim : Circle → M) (γ : C(Circle, S)) : Prop :=
  ∃ σ₀ σ₁ : C(Circle, T), (∀ ζ, (σ₀ ζ : M) = rim ζ) ∧ (∀ ζ, (σ₁ ζ : M) = γ ζ) ∧ σ₀.Homotopic σ₁

/-- The groups of a genus two splitting of a knot exterior along `S`, with `rim` a loop below
whose class is central and not trivial. -/
structure SplitGroups (S lo hi : Set M) (rim : Circle → M) where
  /-- The level is a surface of genus two. -/
  isOfType : IsOfType S 2 0 0
  /-- The base point. -/
  base : S
  /-- The group of the exterior. -/
  G : Type
  /-- Its structure. -/
  [group : Group G]
  /-- The map to the group below. -/
  fC : FundamentalGroup S base →* CoprodI CoprodI.LatticeFactor
  /-- The map to the group above. -/
  fF : FundamentalGroup S base →* FreeGroup (Fin 2)
  /-- The group below in the exterior. -/
  gC : CoprodI CoprodI.LatticeFactor →* G
  /-- The group above in the exterior. -/
  gF : FreeGroup (Fin 2) →* G
  surjective_fC : Surjective fC
  surjective_fF : Surjective fF
  surjective_gF : Surjective gF
  comm : gC.comp fC = gF.comp fF
  injective_lattice : Injective (gC.comp (CoprodI.of (i := true)))
  torsionFree : ∀ (g : G) (n : ℤ), n ≠ 0 → g ^ n = 1 → g = 1
  not_comm : ∃ x y : G, ¬ Commute x y
  null_lo : ∀ γ g, RepresentsLoop g γ → IsNullIn lo γ → fC g = 1
  null_hi : ∀ γ g, RepresentsLoop g γ → IsNullIn hi γ → fF g = 1
  core : ∀ γ g, RepresentsLoop g γ → IsHomotopicIn lo rim γ →
    gF (fF g) ≠ 1 ∧ gF (fF g) ∈ Subgroup.center G

namespace SplitGroups

variable {S lo hi : Set M} {rim : Circle → M} (D : SplitGroups S lo hi rim)

include D

/-- An embedded loop does not fill the level. -/
theorem range_ne_univ (b : C(Circle, S)) (hb : Injective b) : range b ≠ univ := by
  intro hu
  let := D.group
  have : T2Space S := by
    obtain ⟨M', _, _, _, _, _, _, _, _, -, ⟨e⟩⟩ := exists_smooth_genus_two D.isOfType
    exact e.symm.t2Space
  let e : Circle ≃ₜ S := b.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective b ⟨hb, range_eq_univ.1 hu⟩)
  have hsurj : Surjective (FundamentalGroup.map (e : C(Circle, S)) (e.symm D.base)) :=
    (map_homeomorph_bijective e _).2
  have hcomm : ∀ x y : FundamentalGroup S D.base, Commute x y := by
    have key : ∀ (p : S) (hp : p = D.base), (∀ x y : FundamentalGroup S p, Commute x y) →
        ∀ x y : FundamentalGroup S D.base, Commute x y := by
      rintro _ rfl h
      exact h
    refine key _ (e.apply_symm_apply D.base) fun x y => ?_
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    refine Commute.map ?_ _
    exact (Circle.fundamentalGroupEquiv _).injective (by rw [map_mul, map_mul, mul_comm])
  obtain ⟨x, y, hxy⟩ := D.not_comm
  obtain ⟨x', rfl⟩ := D.surjective_gF x
  obtain ⟨y', rfl⟩ := D.surjective_gF y
  obtain ⟨x, rfl⟩ := D.surjective_fF x'
  obtain ⟨y, rfl⟩ := D.surjective_fF y'
  exact hxy ((hcomm x y).map (D.gF.comp D.fF))

/-- A constant loop off an embedded one. -/
theorem exists_const_disjoint (b : C(Circle, S)) (hb : Injective b) :
    ∃ c : C(Circle, S), Disjoint (range b) (range c) := by
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 (D.range_ne_univ b hb)
  refine ⟨ContinuousMap.const _ p, disjoint_right.2 ?_⟩
  rintro _ ⟨_, rfl⟩
  exact hp

/-- **Loops null on opposite sides are not disjoint.** -/
theorem false_of_null_disjoint {a b : C(Circle, S)} (ha : Injective a) (hb : Injective b)
    (hab : Disjoint (range b) (range a)) (hai : ¬ a.Nullhomotopic) (hbi : ¬ b.Nullhomotopic)
    (halo : IsNullIn lo a) (hbhi : IsNullIn hi b) : False := by
  let := D.group
  obtain ⟨β, hβ, A, B, htop, hA, hB, g, hg, hgAB⟩ :=
    exists_subgroups_of_disjoint_curves D.isOfType b a hb hab hbi D.base
  obtain ⟨α, hα, A', B', htop', hA', hB', -⟩ :=
    exists_subgroups_of_disjoint_curves D.isOfType a b ha hab.symm hai D.base
  obtain ⟨w, hw⟩ := isConj_iff.1 (hα.isConj hg)
  refine Manifold3.SeifertIsotopy.false_of_null_disjoint D.surjective_fC D.surjective_fF
    D.surjective_gF D.comm D.injective_lattice D.torsionFree D.not_comm htop' hA' hB'
    (D.null_lo a α hα halo) htop hA hB (D.null_hi b β hβ hbhi) (w := w) ?_
  rwa [hw]

/-- **An embedded loop is not null on both sides.** -/
theorem false_of_null_both {a : C(Circle, S)} (ha : Injective a) (hai : ¬ a.Nullhomotopic)
    (halo : IsNullIn lo a) (hahi : IsNullIn hi a) : False := by
  let := D.group
  obtain ⟨c, hc⟩ := D.exists_const_disjoint a ha
  obtain ⟨α, hα, A, B, htop, hA, hB, -⟩ :=
    exists_subgroups_of_disjoint_curves D.isOfType a c ha hc hai D.base
  exact Manifold3.SeifertIsotopy.false_of_null_both D.surjective_fC D.surjective_fF D.comm
    D.injective_lattice htop hA hB (D.null_lo a α hα halo) (D.null_hi a α hα hahi)

/-- **The curve about the hole is a proper power above.** -/
theorem exists_proper_power {c b : C(Circle, S)} (hb : Injective b)
    (hbc : Disjoint (range b) (range c)) (hbi : ¬ b.Nullhomotopic) (hbhi : IsNullIn hi b)
    (hc : IsHomotopicIn lo rim c) :
    ∃ g, RepresentsLoop g c ∧ ∃ (φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)) (i : Fin 2) (k : ℤ)
      (v : FreeGroup (Fin 2)), 2 ≤ k.natAbs ∧ D.fF g = v⁻¹ * φ (.of i) ^ k * v := by
  let := D.group
  obtain ⟨β, hβ, A, B, htop, hA, hB, g, hg, hgAB⟩ :=
    exists_subgroups_of_disjoint_curves D.isOfType b c hb hbc hbi D.base
  obtain ⟨h1, hcent⟩ := D.core c g hg hc
  refine ⟨g, hg, exists_proper_power_of_disjoint D.surjective_fF D.surjective_gF D.not_comm
    htop hA hB (D.null_hi b β hβ hbhi) (w := 1) ?_ h1 hcent⟩
  rwa [one_mul, inv_one, mul_one]

end SplitGroups

end Manifold3.SeifertIsotopy
