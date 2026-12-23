/-
The ranks of the finite covers of a surface in the form of the degree condition.
-/
import Canon.Lemmas.Surface.CoveringHomology

/-!
# The ranks of covers of a surface

For a group `A` isomorphic to that of a compact orientable surface of type `(g, n)` the abelianised
kernel of a surjection onto a finite group `Q` is free of rank `|Q| (2 g + n - 2) + k`, with
`k = 1` if the surface has boundary and `k = 2` if not.  These are the ranks that
`TwistedAlexanderB.Detection.IsSplitting.conditions` asks for.

* `TwistedAlexanderB.Detection.exists_rank_of_surface`: the ranks.
-/

namespace TwistedAlexanderB.Detection

/-- The abelianised kernels of a surface group onto finite groups have linear rank. -/
theorem exists_rank_of_surface {A S : Type} [Group A] [TopologicalSpace S] {g n : ℕ}
    (hS : Surface.IsOfType S g n 0) (y : S) (e : FundamentalGroup S y ≃* A) (Q : Type) [Group Q]
    [Finite Q] (γ : A →* Q) (hγ : Function.Surjective γ) :
    ∃ r : ℕ, (r : ℤ) = Nat.card Q * (2 * (g : ℤ) + n - 2) + (if n = 0 then 2 else 1) ∧
      Nonempty (Additive (Abelianization γ.ker) ≃+ (Fin r → ℤ)) := by
  obtain ⟨r, ⟨a⟩, hpos, hzero⟩ :=
    hS.exists_addEquiv_abelianization_ker y (γ.comp e.toMonoidHom) (hγ.comp e.surjective)
  have hmap : (γ.comp e.toMonoidHom).ker.map e.toMonoidHom = γ.ker := by
    rw [← MonoidHom.comap_ker, Subgroup.map_comap_eq_self_of_surjective e.surjective]
  refine ⟨r, ?_, ⟨(MulEquiv.toAdditive ((e.subgroupMap _).trans
    (MulEquiv.subgroupCongr hmap)).abelianizationCongr).symm.trans a⟩⟩
  split_ifs with h
  · have h1 := hzero h
    subst h
    zify at h1
    push_cast
    linear_combination h1
  · have h1 := hpos (Nat.pos_of_ne_zero h)
    zify at h1
    linear_combination h1

end TwistedAlexanderB.Detection
