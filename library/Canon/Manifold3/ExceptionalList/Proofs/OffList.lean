/-
Positive homeomorphisms keep the normalised invariants off the exceptional list.
-/
import Canon.Lemmas.FurtherTheory.ExceptionalSymbol
import Canon.Lemmas.FurtherTheory.SeifertAxes
import Canon.Manifold3.SeifertInvariants.Proofs.HomeomorphClassification

/-!
# Seifert manifolds off the exceptional list

Off the exceptional list the fundamental group tells the kinds of symbols apart: those over an
infinite orbifold group whose fibre subgroup is characteristic, those over the spherical triples,
and the three symbols of the connected sum of two projective spaces, of the flat manifold over the
projective plane and of the 3-torus.  In each kind a positive homeomorphism keeps the symbol.

## Main results

* `FurtherTheory.group_cases`: the kinds and what the group says of them.
* `FurtherTheory.eq_of_homeomorphPreserves_of_not_isExceptionalManifold`: off the list.
-/

open Manifold3 NormalSurfaces.SeifertClass Finset
open scoped Manifold

universe u v

namespace FurtherTheory

/-- A symbol with a characteristic fibre subgroup has an infinite orbifold group, or its base has
positive characteristic. -/
theorem infinite_orbifoldGroup_or_pos {I : SeifertSymbol} (hR : IsFibreRigid I)
    {r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} (hp : I.pairs = univ.val.map fun i => (α i, β i)) :
    Infinite (OrbifoldGroup I.orientableBase I.genus α) ∨ ¬ I.IsExceptional ∧ 0 < baseChar I := by
  by_cases hE : I.IsExceptional
  · refine Or.inl ?_
    rcases hE with ⟨ho, hg', h⟩ | ⟨ho, hg', h, h'⟩ | ⟨ho, hg', h⟩ | ⟨ho, hg', h, -⟩ |
      ⟨ho, hg', h, -⟩ | ⟨ho, hg', h⟩
    · have := hR.three_le ho hg'; omega
    · have := hR.count_two ho hg' h; omega
    · have := hR.two_le ho hg'; omega
    all_goals
      refine infinite_orbifoldGroup (two_le_of_pairs hR.normalised hp) hR.crosscap
        (fun h0 h1 => ?_) fun h0 h1 => ?_
    all_goals first
      | exact absurd (ho.symm.trans h0) (by decide)
      | omega
      | exact Or.inl (le_of_eq (by simpa [hp] using h.symm))
      | exact le_of_eq (by simpa [hp] using h.symm)
  · rcases le_or_gt (baseChar I) 0 with h | h
    · exact Or.inl (infinite_orbifoldGroup_of_symbol hR.normalised hE hR.crosscap hp h)
    · exact Or.inr ⟨hE, h⟩

/-- **The group of a symbol off the exceptional list.** -/
theorem group_cases {I : SeifertSymbol} (hI : I.IsNormalised)
    (hg : I.orientableBase = false → I.genus ≠ 0) (hX : ¬ IsExceptionalManifold.IsSymbol I)
    {r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} (hp : I.pairs = univ.val.map fun i => (α i, β i)) :
    (¬ HasTwoAxes (SeifertGroup I.orientableBase I.genus α β I.b) ∧
      (IsFibreRigid I ∧ Infinite (OrbifoldGroup I.orientableBase I.genus α) ∨
        (¬ I.IsExceptional ∧ 0 < baseChar I) ∧
          Finite (SeifertGroup I.orientableBase I.genus α β I.b) ∨
        I = ⟨0, false, 1, 0⟩ ∧ Finite (OrbifoldGroup I.orientableBase I.genus α) ∧
          Infinite (SeifertGroup I.orientableBase I.genus α β I.b))) ∨
    HasTwoAxes (SeifertGroup I.orientableBase I.genus α β I.b) ∧
      (I = ⟨-1, false, 1, {(2, 1), (2, 1)}⟩ ∧
          (∃ x y : SeifertGroup I.orientableBase I.genus α β I.b, ¬ Commute x y) ∨
        I = ⟨0, true, 1, 0⟩ ∧
          ∀ x y : SeifertGroup I.orientableBase I.genus α β I.b, Commute x y) := by
  rcases isFibreRigid_or_eq hI hg hX with hR | h | h | h
  · refine Or.inl ?_
    rcases infinite_orbifoldGroup_or_pos hR hp with _ | ⟨hE, hpos⟩
    · exact ⟨not_hasTwoAxes_of_isFibreRigid hR hp, Or.inl ⟨hR, ‹_›⟩⟩
    · obtain ⟨ho, hg', n, hn, hpn⟩ := exists_triple_of_baseChar_pos hI hE hg hpos
      obtain rfl : r = 3 := by simpa [hp] using congrArg Multiset.card hpn
      have hfin : Finite (SeifertGroup I.orientableBase I.genus α β I.b) := by
        rw [ho, hg']
        exact (finite_and_exists_conjugate_of_symbol hI hn hpn hp).1
      have := Finite.of_surjective _
        (toOrbifold_surjective (ε := I.orientableBase) (g := I.genus) (α := α) (β := β) (b := I.b))
      exact ⟨not_hasTwoAxes_of_finite, Or.inr (Or.inl ⟨⟨hE, hpos⟩, hfin⟩)⟩
  · subst h
    obtain rfl : r = 0 := by simpa using (congrArg Multiset.card hp).symm
    have h : Infinite (SeifertGroup false 1 α β 0) ∧ Finite (OrbifoldGroup false 1 α) :=
      dihedral_group
    have := h.2
    exact Or.inl ⟨not_hasTwoAxes_of_finite, Or.inr (Or.inr ⟨rfl, h.2, h.1⟩)⟩
  · subst h
    obtain rfl : r = 2 := by simpa using (congrArg Multiset.card hp).symm
    obtain ⟨rfl, rfl⟩ := eq_two_one_of_pairs hI hp (by simp)
    exact Or.inr ⟨projective_group.2, Or.inl ⟨rfl, projective_group.1⟩⟩
  · subst h
    obtain rfl : r = 0 := by simpa using (congrArg Multiset.card hp).symm
    exact Or.inr ⟨torus_group.2, Or.inr ⟨rfl, torus_group.1⟩⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {S : SeifertFibration M} {N : Type v} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N] [ConnectedSpace N]
  {o' : Manifold.Orientation (𝓡 3) N} {S' : SeifertFibration N}

/-- **Symbols with a characteristic fibre subgroup over infinite orbifold groups** are kept by
positive homeomorphisms. -/
theorem eq_of_isFibreRigid {I I' : SeifertSymbol} (hR : IsFibreRigid I) (hR' : IsFibreRigid I')
    {r r' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ} {β' : Fin r' → ℤ}
    (hp : I.pairs = univ.val.map fun i => (α i, β i))
    (hp' : I'.pairs = univ.val.map fun j => (α' j, β' j))
    [Infinite (OrbifoldGroup I.orientableBase I.genus α)]
    [Infinite (OrbifoldGroup I'.orientableBase I'.genus α')]
    (P₀ : MarkedPresentation o S I.orientableBase I.genus α β I.b)
    (P₀' : MarkedPresentation o' S' I'.orientableBase I'.genus α' β' I'.b)
    {f : M ≃ₜ N} (hf : o.HomeomorphPreserves o' f) : I = I' := by
  have htwo := two_le_of_pairs hR.normalised hp
  have htwo' := two_le_of_pairs hR'.normalised hp'
  have hord := hR.orderOf_cone hp
  have hord' := hR'.orderOf_cone hp'
  obtain ⟨P⟩ := exists_markedCover P₀ (fun i => by have := htwo i; omega) hord
  obtain ⟨P'⟩ := exists_markedCover P₀' (fun j => by have := htwo' j; omega) hord'
  have hβ : ∀ i, 0 < β i ∧ β i < α i := fun i => by
    obtain ⟨h0, h1, -⟩ := hR.normalised (α i, β i) (hp ▸ Multiset.mem_map_of_mem _ (mem_univ_val i))
    exact ⟨h0, h1⟩
  have hβ' : ∀ j, 0 < β' j ∧ β' j < α' j := fun j => by
    obtain ⟨h0, h1, -⟩ :=
      hR'.normalised (α' j, β' j) (hp' ▸ Multiset.mem_map_of_mem _ (mem_univ_val j))
    exact ⟨h0, h1⟩
  obtain ⟨hb, hε, hg, hpairs⟩ := eq_of_markedCovers P P' hf (isConeTorsion_orbifoldGroup htwo hord)
    (isConeTorsion_orbifoldGroup htwo' hord') (hR'.not_isOfFinOrder hp' _)
    (fun h => Nat.pos_of_ne_zero (hR.crosscap h)) (fun h => Nat.pos_of_ne_zero (hR'.crosscap h))
    hβ hβ' fun φ => by
      obtain ⟨-, hsign, -⟩ := exists_baseEquiv_of_symbol hR hR' hp hp' φ
      obtain ⟨eQ, heQ⟩ := exists_baseEquiv_of_map toOrbifold_surjective ker_toOrbifold
        toOrbifold_surjective ker_toOrbifold φ (by
          rw [MonoidHom.map_zpowers]
          rcases hsign with e | e
          · exact congrArg Subgroup.zpowers e
          · exact (congrArg Subgroup.zpowers e).trans Subgroup.zpowers_inv)
      rcases hsign with e | e
      · exact ⟨eQ, 1, heQ, by simpa using e⟩
      · exact ⟨eQ, -1, heQ, by simpa using e⟩
  rw [← hp, ← hp'] at hpairs
  exact SeifertSymbol.ext hb hε hg hpairs

omit [ConnectedSpace M] [ConnectedSpace N] in
/-- A positive homeomorphism pulls a fibration back to one with the same invariants. -/
theorem exists_hasInvariants_of_homeomorphPreserves {I : SeifertSymbol}
    (hS' : S'.HasInvariants o' I) {f : M ≃ₜ N} (hf : o.HomeomorphPreserves o' f) :
    ∃ T : SeifertFibration M, T.HasInvariants o I := by
  obtain ⟨T, hT⟩ := exists_fibration_comap f S'
  exact ⟨T, hS'.of_homeomorph f.symm (fun x y => by simp [hT])
    (hf.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)⟩

/-- **Positive homeomorphisms keep the normalised invariants** if both tuples lie off the
exceptional list of symbols. -/
theorem eq_of_homeomorphPreserves_of_not_isSymbol [T2Space M] [CompactSpace M]
    [T2Space N] [CompactSpace N] {I I' : SeifertSymbol}
    (hI : I.IsNormalised) (hS : S.HasInvariants o I) (hI' : I'.IsNormalised)
    (hS' : S'.HasInvariants o' I') (hX : ¬ IsExceptionalManifold.IsSymbol I)
    (hX' : ¬ IsExceptionalManifold.IsSymbol I') {f : M ≃ₜ N}
    (hf : o.HomeomorphPreserves o' f) : I = I' := by
  have hg := genus_ne_zero_of_hasInvariants hS
  have hg' := genus_ne_zero_of_hasInvariants hS'
  obtain ⟨r, α, β, hp, ⟨P⟩⟩ := exists_markedPresentation hS
  obtain ⟨r', α', β', hp', ⟨P'⟩⟩ := exists_markedPresentation hS'
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨ef⟩ := FundamentalGroup.nonempty_mulEquiv_apply_homeomorph f (P.basePoint : M)
  have φ : SeifertGroup I.orientableBase I.genus α β I.b ≃*
      SeifertGroup I'.orientableBase I'.genus α' β' I'.b :=
    (P.presentation.trans ef).trans ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (f P.basePoint) (P'.basePoint : N)).trans P'.presentation.symm)
  rcases group_cases hI hg hX hp with ⟨hA, h⟩ | ⟨hA, h⟩ <;>
    rcases group_cases hI' hg' hX' hp' with ⟨hA', h'⟩ | ⟨hA', h'⟩
  · rcases h with ⟨hR, hQ⟩ | ⟨⟨hE, hpos⟩, hF⟩ | ⟨e, hQ, hG⟩ <;>
      rcases h' with ⟨hR', hQ'⟩ | ⟨⟨hE', hpos'⟩, hF'⟩ | ⟨e', hQ', hG'⟩
    · exact eq_of_isFibreRigid hR hR' hp hp' P P' (homeomorphPreserves_neg_iff.2 hf)
    · exact absurd (Finite.of_surjective _
        ((toOrbifold_surjective (β := β) (b := I.b)).comp φ.symm.surjective))
          (not_finite_iff_infinite.2 hQ)
    · exact absurd hQ' (not_finite_iff_infinite.2 (infinite_orbifoldGroup_of_mulEquiv hR hp φ.symm))
    · exact absurd (Finite.of_surjective _
        ((toOrbifold_surjective (β := β') (b := I'.b)).comp φ.surjective))
          (not_finite_iff_infinite.2 hQ')
    · exact eq_of_baseChar_pos hI hE hS hI' hE' hS' hpos hf
    · exact absurd (Finite.of_equiv _ φ.toEquiv) (not_finite_iff_infinite.2 hG')
    · exact absurd hQ (not_finite_iff_infinite.2 (infinite_orbifoldGroup_of_mulEquiv hR' hp' φ))
    · exact absurd (Finite.of_equiv _ φ.symm.toEquiv) (not_finite_iff_infinite.2 hG)
    · exact e.trans e'.symm
  · exact absurd (hA'.of_mulEquiv φ.symm) hA
  · exact absurd (hA.of_mulEquiv φ) hA'
  · rcases h with ⟨e, x, y, h⟩ | ⟨e, h⟩ <;> rcases h' with ⟨e', x', y', h'⟩ | ⟨e', h'⟩
    · exact e.trans e'.symm
    · exact absurd (by simpa using (h' (φ x) (φ y)).map φ.symm) h
    · exact absurd (by simpa using (h (φ.symm x') (φ.symm y')).map φ) h'
    · exact e.trans e'.symm

/-- **Positive homeomorphisms keep the normalised invariants off the exceptional list**, the list of
the manifolds whose fibrations are not unique up to isomorphism. -/
theorem eq_of_homeomorphPreserves_of_not_isExceptionalManifold [T2Space M] [CompactSpace M]
    [T2Space N] [CompactSpace N] {I I' : SeifertSymbol}
    (hI : I.IsNormalised) (hS : S.HasInvariants o I) (hI' : I'.IsNormalised)
    (hS' : S'.HasInvariants o' I') (hX : ¬ IsExceptionalManifold M) {f : M ≃ₜ N}
    (hf : o.HomeomorphPreserves o' f) : I = I' := by
  obtain ⟨T, hT⟩ := exists_hasInvariants_of_homeomorphPreserves hS' hf
  exact eq_of_homeomorphPreserves_of_not_isSymbol hI hS hI' hS'
    (fun h => hX (Or.inr (Or.inr ⟨inferInstance, inferInstance, o, S, I, hI, hS, h⟩)))
    (fun h => hX (Or.inr (Or.inr ⟨inferInstance, inferInstance, o, T, I', hI', hT, h⟩))) hf

end FurtherTheory
