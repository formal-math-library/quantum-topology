import Canon.Lemmas.SmallIndexSubfactors.Obstructions.DepthTwo.Shapes
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.DihedralShape

/-!
# Two branches at depth two determine the lattice

A standard λ-lattice of modulus `√5` with two vertices of depth two has the graph of the dihedral
group of order ten as principal graph and as dual principal graph, so it has dihedral generators
and any two such lattices are isomorphic.

## Main results

* `SmallIndexSubfactors.exists_dihedralShape_equiv`: the principal graph is `dihedralShape`.
* `SmallIndexSubfactors.isomorphic_of_card_level_two_eq_two`.
-/

open LambdaLattice Subfactor.Gap

noncomputable section

namespace SmallIndexSubfactors

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- With two vertices of depth two the principal graph at modulus `√5` is that of the dihedral
group of order ten. -/
theorem exists_dihedralShape_equiv (hst : L.IsStandard) (hd : L.modulus = √5)
    (h2 : (L.wgraph.level 2).card = 2) :
    ∃ f : dihedralShape.V ≃ L.PrincipalVertex, (∀ a, (f a).1 = dihedralShape.depth a) ∧
      (∀ a b, L.wgraph.adj (f a) (f b) = if dihedralShape.adj a b then 1 else 0) ∧
      ∀ a, L.wgraph.wt (f a) = dihedralShape.weight a := by
  classical
  have h := L.isGraded_wgraph hst
  obtain ⟨c, hc⟩ := exists_isChainOf_two hst hd
  obtain ⟨c', hc'⟩ :=
    exists_isChainOf_two (L.dual_isStandard hst) (by rw [L.dual_modulus, hd])
  obtain ⟨hbr, T, W, hT, hTu, hwT, hadjT, hW, hWu, hwW, hTW, hlt⟩ :=
    two_branches_shape hst hd hc hc' h2
  obtain ⟨P, Q, hPQ, hl⟩ := Finset.card_eq_two.1 h2
  have hlev : ∀ w : L.PrincipalVertex, w.1 = 2 ↔ w = P ∨ w = Q := fun w => by
    change L.wgraph.depth w = 2 ↔ _
    rw [← h.mem_level, hl, Finset.mem_insert, Finset.mem_singleton]
  have hP : P.1 = 2 := (hlev P).2 (.inl rfl)
  have hQ : Q.1 = 2 := (hlev Q).2 (.inr rfl)
  have h0 : (c 0).1 = 0 := (hc.1 0 (by omega)).1
  have h1 : (c 1).1 = 1 := (hc.1 1 (by omega)).1
  set f : Fin 6 → L.PrincipalVertex := ![c 0, c 1, P, Q, T, W] with hf
  have hdepth : ∀ a, (f a).1 = dihedralDepth a := by
    intro a
    fin_cases a <;> simp [hf, dihedralDepth, h0, h1, hP, hQ, hT, hW]
  have hinj : Function.Injective f := by
    intro a b hab
    have hab' : dihedralDepth a = dihedralDepth b := by rw [← hdepth, ← hdepth, hab]
    fin_cases a <;> fin_cases b <;>
      first
        | rfl
        | exact absurd hab' (by decide)
        | exact absurd hab hPQ
        | exact absurd hab hPQ.symm
  have hsurj : Function.Surjective f := by
    intro w
    have hw := hlt w
    rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 ∨ w.1 = 4)
      with e | e | e | e | e
    · exact ⟨0, ((hc.1 0 (by omega)).2 w e).symm⟩
    · exact ⟨1, ((hc.1 1 (by omega)).2 w e).symm⟩
    · rcases (hlev w).1 e with rfl | rfl
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · exact ⟨4, (hTu w e).symm⟩
    · exact ⟨5, (hWu w e).symm⟩
  have hup : ∀ a b, dihedralDepth b = dihedralDepth a + 1 →
      L.wgraph.adj (f a) (f b) = if dihedralAdj a b = true then 1 else 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd hab (by decide)
        | exact hc.2 0 (by omega)
        | exact (hbr P hP).1
        | exact (hbr Q hQ).1
        | exact hadjT P hP
        | exact hadjT Q hQ
        | exact hTW
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hdepth, fun a b => ?_, fun a => ?_⟩
  · change L.wgraph.adj (f a) (f b) = if dihedralAdj a b = true then 1 else 0
    by_cases hab : dihedralDepth b = dihedralDepth a + 1
    · exact hup a b hab
    by_cases hba : dihedralDepth a = dihedralDepth b + 1
    · rw [h.adj_comm, hup b a hba,
        show dihedralAdj b a = dihedralAdj a b by revert a b; decide]
    · have hz : ∀ a b : Fin 6, dihedralAdj a b = true →
          dihedralDepth b = dihedralDepth a + 1 ∨ dihedralDepth a = dihedralDepth b + 1 := by
        decide
      rw [if_neg fun hh => (hz a b hh).elim hab hba]
      rw [← hdepth, ← hdepth] at hab hba
      change (if (f b).1 = (f a).1 + 1 then _ else if (f a).1 = (f b).1 + 1 then _ else 0) = 0
      rw [if_neg hab, if_neg hba]
  · change L.wgraph.wt (f a) = (![1, √5, 2, 2, √5, 1] : Fin 6 → ℝ) a
    fin_cases a
    · exact (congrArg L.wgraph.wt (h.eq_base _ h0)).trans h.wt_base
    · exact wt_chain_one_eq_sqrt_five hst hd hc
    · exact (hbr P hP).2
    · exact (hbr Q hQ).2
    · exact hwT
    · exact hwW

/-- With two vertices of depth two the lattice has dihedral generators. -/
theorem hasDihedralGenerators_of_card_level_two_eq_two (hst : L.IsStandard) (hd : L.modulus = √5)
    (h2 : (L.wgraph.level 2).card = 2) : HasDihedralGenerators L := by
  obtain ⟨c, hc⟩ := exists_isChainOf_two hst hd
  have hst' := L.dual_isStandard hst
  have hd' : L.dual.modulus = √5 := by rw [L.dual_modulus, hd]
  obtain ⟨c', hc'⟩ := exists_isChainOf_two hst' hd'
  have h2' : (L.dual.wgraph.level 2).card = 2 := by
    rw [card_level_two_dual hst hd hc hc' (by omega), h2]
  obtain ⟨f, hf₁, hf₂, hf₃⟩ := exists_dihedralShape_equiv hst hd h2
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_dihedralShape_equiv hst' hd' h2'
  obtain ⟨F, -⟩ := exists_rowFrame (isRowShape_zero f hf₁ hf₂ hf₃)
  obtain ⟨E, -⟩ := exists_rowFrame (isRowShape_zero g hg₁ hg₂ hg₃)
  exact hasDihedralGenerators hst F E hd

/-- **The pair of the dihedral group of order ten.** -/
theorem isomorphic_of_card_level_two_eq_two (hst : L.IsStandard) (hst' : L'.IsStandard)
    (hd : L.modulus = √5) (hd' : L'.modulus = √5) (h2 : (L.wgraph.level 2).card = 2)
    (h2' : (L'.wgraph.level 2).card = 2) : L.Isomorphic L' :=
  (hasDihedralGenerators_of_card_level_two_eq_two hst hd h2).isomorphic
    (hasDihedralGenerators_of_card_level_two_eq_two hst' hd' h2')

end SmallIndexSubfactors

end
