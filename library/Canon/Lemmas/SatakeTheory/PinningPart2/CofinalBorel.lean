/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.SatakeTheory.PinningPart2.CofinalBase

/-!
# A cofinal family of dominant cocharacters of a reductive group

The minimal dominant cocharacters `μ₀` have closed arc orbit.  The closure of the orbit of a
quasi-minuscule `θ` consists of that orbit and the base point, and `θ` is a positive coroot.  The
sums of one `μ₀` and several `θ` dominate any finite set of cocharacters in one class modulo
coroots.

## Main results

* `HopfAlgebra.BorelTorus.closure_arcOrbit_eq_of_minimal`,
  `HopfAlgebra.BorelTorus.closure_arcOrbit_eq_of_quasiMinimal`: the two kinds of orbit closures.
* `HopfAlgebra.BorelTorus.exists_minimal_add_sum_dominanceLE`: cofinality.
-/

noncomputable section

open AlgebraicGeometry (zariskiTopologyPoints)

universe u

namespace HopfAlgebra.BorelTorus

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (hG : IsReductive k H)
include hG

/-- The dominance order and the coroot lattice in a root datum with a base. -/
theorem exists_base_dominanceLE_iff :
    ∃ (ι : Type u) (_ : Finite ι) (R : RootDatum ι X (X →+ ℤ)) (b : R.Base),
      R.IsReduced ∧ P.positiveRoots = R.root '' {i | b.IsPos i} ∧
      (∀ i, P.IsCoroot (R.root i) (R.coroot i)) ∧
      (∀ l, P.IsDominant l ↔ b.IsDominantCoweight l) ∧
      (∀ l m, P.DominanceLE l m ↔ m - l ∈ b.corootCone) ∧
      AddSubgroup.closure P.positiveCoroots ≤
        AddSubgroup.closure (R.coroot '' b.support) := by
  have := hG.1
  obtain ⟨ι, _, D, b, F, -, -, -, hred, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hG
  refine ⟨ι, inferInstance, D.P, b, hred, hpos,
    isCoroot_coroot hev hbrd, fun l => isDominant_iff hev hpos,
    fun l m => dominanceLE_iff hev hbrd hpos, (AddSubgroup.closure_le _).2 ?_⟩
  rw [positiveCoroots_eq hev hbrd hpos]
  rintro _ ⟨i, hi, rfl⟩
  exact AddSubgroup.le_closure_toAddSubmonoid _ (b.coroot_mem_corootCone_of_isPos hi)

/-- The closure of the arc orbit of a minimal dominant cocharacter is that orbit. -/
theorem closure_arcOrbit_eq_of_minimal {μ₀ : X →+ ℤ} (hμ : P.IsDominant μ₀)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l μ₀ → l = μ₀) :
    closure (P.arcOrbit μ₀) = P.arcOrbit μ₀ := by
  refine subset_antisymm ?_ subset_closure
  rw [P.closure_arcOrbit_eq hG hμ]
  exact Set.iUnion₂_subset fun l hl => by rw [hmin l hl.1 hl.2]

/-- The closure of the arc orbit of a quasi-minuscule cocharacter consists of that orbit and the
orbit of zero. -/
theorem closure_arcOrbit_eq_of_quasiMinimal {θ : X →+ ℤ} (hθ : P.IsDominant θ)
    (hcone : P.DominanceLE 0 θ)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) :
    closure (P.arcOrbit θ) = P.arcOrbit 0 ∪ P.arcOrbit θ := by
  rw [P.closure_arcOrbit_eq hG hθ]
  refine subset_antisymm (Set.iUnion₂_subset fun l hl => ?_) (Set.union_subset ?_ ?_)
  · rcases hmin l hl.1 hl.2 with rfl | rfl
    exacts [Set.subset_union_left, Set.subset_union_right]
  · exact Set.subset_biUnion_of_mem (u := P.arcOrbit)
      ⟨fun α _ => by simp, hcone⟩
  · exact Set.subset_biUnion_of_mem (u := P.arcOrbit)
      ⟨hθ, by simp [DominanceLE]⟩

/-- A quasi-minuscule cocharacter is a positive coroot. -/
theorem exists_isCoroot_of_quasiMinimal {θ : X →+ ℤ} (h0 : θ ≠ 0) (hθ : P.IsDominant θ)
    (hcone : P.DominanceLE 0 θ)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) :
    ∃ α ∈ P.positiveRoots, P.IsCoroot α θ := by
  obtain ⟨ι, _, R, b, _, hpos, hco, hdom, hle, -⟩ := P.exists_base_dominanceLE_iff hG
  obtain ⟨i, hi, rfl⟩ := b.exists_eq_coroot_of_quasiMinimal h0 ((hdom θ).1 hθ)
    (by simpa using (hle 0 θ).1 hcone)
    fun l hl hlθ => hmin l ((hdom l).2 hl) ((hle l θ).2 hlθ)
  exact ⟨_, hpos ▸ Set.mem_image_of_mem _ hi, hco i⟩

/-- **Cofinality.** For a dominant `m` and finitely many cocharacters in its class modulo the
coroots, some sum of a minimal dominant cocharacter and quasi-minuscule ones dominates all. -/
theorem exists_minimal_add_sum_dominanceLE {m : X →+ ℤ} (hm : P.IsDominant m)
    (F : Finset (X →+ ℤ)) (hF : ∀ y ∈ F, y - m ∈ AddSubgroup.closure P.positiveCoroots) :
    ∃ (μ₀ : X →+ ℤ) (L : List (X →+ ℤ)), P.IsDominant μ₀ ∧
      (∀ l, P.IsDominant l → P.DominanceLE l μ₀ → l = μ₀) ∧
      (∀ θ ∈ L, θ ≠ 0 ∧ P.IsDominant θ ∧ P.DominanceLE 0 θ ∧
        ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) ∧
      P.DominanceLE m (μ₀ + L.sum) ∧ ∀ y ∈ F, P.DominanceLE y (μ₀ + L.sum) := by
  classical
  obtain ⟨ι, _, R, b, _, -, -, hdom, hle, hlat⟩ := P.exists_base_dominanceLE_iff hG
  obtain ⟨μ₀, -, hμ₀, hμm, hmin⟩ :=
    b.exists_minimal_sub_mem (fun _ => True) trivial ((hdom m).1 hm)
  have hmμ : m - μ₀ ∈ AddSubgroup.closure (R.coroot '' b.support) :=
    AddSubgroup.le_closure_toAddSubmonoid _ hμm
  obtain ⟨L, hL, hLF⟩ := b.exists_list_sum_sub_mem (μ₀ := μ₀) (insert m F) fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hmμ
    · simpa using add_mem (hlat (hF y hy)) hmμ
  refine ⟨μ₀, L, (hdom μ₀).2 hμ₀,
    fun l hl hlμ => hmin l trivial ((hdom l).1 hl) ((hle l μ₀).1 hlμ), fun θ hθ => ?_,
    (hle _ _).2 (hLF m (Finset.mem_insert_self _ _)),
    fun y hy => (hle _ _).2 (hLF y (Finset.mem_insert_of_mem hy))⟩
  obtain ⟨h0, hd, hc, hq⟩ := hL θ hθ
  exact ⟨h0, (hdom θ).2 hd, (hle 0 θ).2 (by simpa using hc),
    fun l hl hlθ => hq l ((hdom l).1 hl) ((hle l θ).1 hlθ)⟩

end HopfAlgebra.BorelTorus
