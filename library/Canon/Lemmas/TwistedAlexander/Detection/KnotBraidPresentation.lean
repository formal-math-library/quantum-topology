/-
The group of a knot exterior presented by the Artin relators of a braid.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.TwistedAlexander.Detection.KnotCondition

/-!
# A braid presentation of the group of a knot exterior

By Alexander's theorem a knot of the 3-sphere is a closed braid, so the group of the exterior of
a tube around it is presented by the Artin relators of a braid word.  The permutation of the word
is one cycle, so all generators have the same value under a generator of the homomorphisms to the
integers, and this value is `1` or `-1`.

## Main results

* `TwistedAlexanderB.exists_artinRelator_presentation`: the presentation and the values.
-/

open Set Metric
open scoped Manifold

namespace TwistedAlexanderB

/-- **The braid presentation of the group of a knot exterior.**  The group is the quotient of the
free group on the strands of a braid word by its Artin relators; a generator of the homomorphisms
to the integers takes one value `1` or `-1` on all the generators. -/
theorem exists_artinRelator_presentation
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (x₀ : T.exterior) (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ)
    (hφ : Subgroup.zpowers φ = ⊤) :
    ∃ (m : ℕ) (w : List (Fin m × Bool))
      (q : FreeGroup (Fin (m + 1)) →* FundamentalGroup T.exterior x₀) (ε : ℤ),
      Function.Surjective q ∧
        q.ker = Subgroup.normalClosure (Set.range (Braid.artinRelator (n := m + 1) w)) ∧
        (ε = 1 ∨ ε = -1) ∧ ∀ i, φ (q (FreeGroup.of i)) = Multiplicative.ofAdd ε := by
  obtain ⟨k, n, β, hKk, w₀, L₀, -, hL₀, hiso₀⟩ := Alexander.exists_isClosure_of_knot K
  have hn : 0 < n := by
    obtain ⟨f, -⟩ := hL₀
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f 0).elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1 + 1 - 1), i = Fin.last n := ⟨_, rfl⟩
  obtain ⟨L, hL, hiso₁⟩ := hL₀.exists_isotopic_stabilised i (by simp [hi]) true
  have hiso : L.IsotopicB k := hiso₁.symm.trans hiso₀
  set w := w₀.map Braid.liftLetter ++ [(i, true)]
  obtain ⟨e⟩ := hL.nonempty_mulEquiv_presentedGroup_complement (by simp [w])
    (hKk.trans (Knot.Link.isotopic_toSphere_iff.2 hiso).symm) (T.exteriorHomotopyEquiv x₀)
  obtain ⟨-, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w k ⟨w, L, rfl, hL, hiso⟩
  let e' := e.trans (FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x₀).symm
  let q := e'.toMonoidHom.comp (PresentedGroup.mk (Set.range (Braid.artinRelator w)))
  have hq : Function.Surjective q := e'.surjective.comp (PresentedGroup.mk_surjective _)
  have hker : q.ker = Subgroup.normalClosure (Set.range (Braid.artinRelator w)) := by
    have h : q.ker = (PresentedGroup.mk (Set.range (Braid.artinRelator w))).ker := by
      ext v
      exact e'.map_eq_one_iff
    rw [h]
    exact QuotientGroup.ker_mk' _
  have hrel : ∀ a, (φ.comp q) (Braid.artinRelator w a) = 1 := fun a => by
    rw [MonoidHom.comp_apply,
      MonoidHom.mem_ker.1 (hker.ge (Subgroup.subset_normalClosure ⟨a, rfl⟩)), map_one]
  have hall : ∀ a, (φ.comp q) (FreeGroup.of a) = (φ.comp q) (FreeGroup.of 0) := fun a => by
    obtain ⟨z, hz⟩ := hcyc.2 (Set.mem_univ (0 : Fin (n + 1 + 1))) (Set.mem_univ a)
    rw [← hz, Burau.apply_of_zpow_strandPerm_of_artinRelator w _ hrel]
  refine ⟨n + 1, w, q, Multiplicative.toAdd ((φ.comp q) (FreeGroup.of 0)), hq, hker,
    Alexander.eq_one_or_neg_one_of_forall_generator _
      ((surjective_and_ker_eq_commutator_of_zpowers_eq_top T x₀ φ hφ).1.comp hq) _
      (fun a => by rw [hall a]), hall⟩

end TwistedAlexanderB
