/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemExistence
import Canon.Lemmas.SatakeTheory.LoopCoproduct.SchubertExtensions
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaReaches

/-!
# Extensions with supports in a level of the affine Grassmannian

The lattices of loops bounded by `N` lie on Schubert varieties of finitely many cocharacters that
reach. So at every high level the extensions by `O` with supports in the closure of these lattices
are sums of composites through finitely many objects of the Satake category.

## Main results

* `SatakeTheory.exists_extensionsFactor_level`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake SheafOfModules

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}

include hG in
/-- **Finitely many objects of the Satake category carry the extensions of a level**: those with
supports in the closure of the lattices of loops bounded by `N`, in every ambient variety of high
level. -/
theorem exists_extensionsFactor_level
    (hstep : ∀ θ μ : X →+ ℤ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant μ → ReachesSchubert ρ P μ → ReachesSchubert ρ P (θ + μ)) (N : ℕ) :
    ∃ (T : List (ρ.SatakeCategory P)) (N₀ : ℕ), ∀ N', N₀ ≤ N' → ∃ n₀, ∀ m, n₀ ≤ m →
      (∀ A ∈ T, ρ.IsSatakeModule P m (StableSystem.obj A.obj m) ∧
        ∀ x ∉ closure (ρ.loopClosedPoint m '' {g | ρ.IsBounded N' g}),
          IsZero ((stalkAb _ x).obj (StableSystem.obj A.obj m))) ∧
      ExtensionsFactor (fun M => ∃ A ∈ T, StableSystem.obj A.obj m = M)
        (closure (ρ.loopClosedPoint m '' {g | ρ.IsBounded N g}))
        (closure (ρ.loopClosedPoint m '' {g | ρ.IsBounded N' g})) := by
  classical
  let ι := {l : X →+ ℤ // P.IsDominant l ∧ ρ.IsBounded N (P.loopPoint l)}
  obtain ⟨hfin, -⟩ := exists_cellStrata hG P ρ N
  have : Finite ι := Finite.of_injective
    (Subtype.map id fun _ h => h.2 : ι → {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
    (Subtype.map_injective _ Function.injective_id)
  have := Fintype.ofFinite ι
  choose μ hdom hreach hle using fun l : ι => show ∃ μ, P.IsDominant μ ∧ ReachesSchubert ρ P μ ∧
      P.DominanceLE l.1 μ by
    obtain ⟨μ, h₁, h₂, h₃, -⟩ := exists_reachesSchubert hG
      (fun _ => reachesSchubert_of_minimal hG P ρ) hstep l.2.1 ∅ (by simp)
    exact ⟨μ, h₁, h₂, h₃⟩
  choose A m₁ hm₁ using fun l => ρ.exists_isIntersectionCohomologySystem hG P (hdom l)
  choose m₂ hm₂ using hreach
  choose b hb using fun l => ρ.exists_isBounded (P.loopPoint (μ l))
  have hsum : ∀ (f : ι → ℕ) l, f l ≤ ∑ i, f i := fun f l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  refine ⟨Finset.univ.toList.map A, ∑ l, b l, fun N' hN' =>
    ⟨N + N' + ∑ l, m₁ l + ∑ l, m₂ l, fun m hm => ?_⟩⟩
  have hIC : ∀ l, ρ.IsIntersectionCohomology P m (μ l) (StableSystem.obj (A l).obj m) := fun l =>
    hm₁ l m (by have := hsum m₁ l; omega)
  have h₂ : ∀ l, ρ.schubertVariety P m (μ l) ⊆
      closure (ρ.loopClosedPoint m '' {g | ρ.IsBounded N' g}) := fun l => closure_mono <| by
    rintro _ ⟨g, ⟨-, hg⟩, rfl⟩
    exact ⟨g, isBounded_of_mem_arcOrbit ((hb l).mono ((hsum b l).trans hN')) hg, rfl⟩
  refine ⟨fun B hB => ?_, extensionsFactor_of_reaches hG hdom hIC (fun l => ⟨A l, by simp, rfl⟩)
    (fun l n s v h₁ h₂ h₃ => hm₂ l m (by have := hsum m₂ l; omega) n _ (hIC l) h₁ s v h₂ h₃)
    isClosed_closure isClosed_closure (closure_minimal ?_ (isClosed_iUnion_of_finite fun _ =>
      isClosed_closure)) h₂⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hB
    exact ⟨MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P ρ (hdom l) (hIC l),
      fun x hx => isZero_stalkAb_of_notMem_schubertVariety hG P ρ (hdom l) (hIC l)
        fun h => hx (h₂ l h)⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨l, ⟨hl, hgl⟩, -⟩ := P.existsUnique_mem_arcOrbit hG (loopQuotientPoint k H _ g)
    let l' : ι := ⟨l, hl, (ρ.schubertPoints_nonempty_iff P).1 ⟨_, g, ⟨hg, hgl⟩, rfl⟩⟩
    refine Set.mem_iUnion_of_mem l' ?_
    rw [schubertVariety_eq_closure_levelPoints hG P ρ
      ((ρ.schubertPoints_nonempty_iff P).2 (hIC l').1)]
    refine subset_closure ⟨g, ⟨hg.mono (by omega), ?_⟩, rfl⟩
    rw [P.closure_arcOrbit_eq hG (hdom l')]
    exact Set.mem_biUnion (⟨hl, hle l'⟩ : P.IsDominant l ∧ P.DominanceLE l (μ l')) hgl

end SatakeTheory

end
