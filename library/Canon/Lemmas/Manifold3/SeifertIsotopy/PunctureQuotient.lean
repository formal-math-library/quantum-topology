/-
Quotients of the group of a punctured orbifold in which the puncture has large finite order.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldFacts
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldPresentation

/-!
# Filling the puncture of an orbifold with a cone of large order

Off the few bases with abelian or dihedral groups, the group of the orbifold less one point maps
onto infinite orbifold groups in which the loop round the point has any large order.  In these a
power of that loop generates a normal subgroup only when it is trivial.

## Main results

* `NormalSurfaces.SeifertClass.exists_punctureQuotient`: the quotients.
-/

open Manifold3

namespace NormalSurfaces.SeifertClass

/-- A product over a list is the product over the entries that are kept. -/
theorem prod_map_filter_of_eq_one {ι G : Type*} [Monoid G] (p : ι → Bool) (f : ι → G)
    (l : List ι) (h : ∀ i, p i = false → f i = 1) :
    (l.map f).prod = ((l.filter p).map f).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases hi : p i
    · simp [hi, h i hi, ih]
    · simp [hi, ih]

/-- The surface word in a group through a map of the generators that keeps the surface ones. -/
theorem lift_surfaceWord_congr {ε : Bool} {g r r' : ℕ} {G : Type*} [Group G]
    {f : Gen ε g r → G} {f' : Gen ε g r' → G}
    (h : ∀ p, f (Sum.inr p) = f' (Sum.inr p)) :
    FreeGroup.lift f (surfaceWord ε g r) = FreeGroup.lift f' (surfaceWord ε g r') := by
  cases ε <;> simp [surfaceWord, map_list_prod, List.map_map, Function.comp_def, h]

/-- **Filling a puncture.** -/
theorem exists_punctureQuotient {ε : Bool} {g r : ℕ} (α : Fin r → ℕ)
    (hcross : ε = false → g ≠ 0) (hproj : ε = false → g = 1 → ∃ i, 2 ≤ α i)
    (hsphere : ε = true → g = 0 →
      3 ≤ (Finset.univ.filter fun i => 2 ≤ α i).card ∨
        ((Finset.univ.filter fun i => 2 ≤ α i).card = 2 ∧ ∃ i, 3 ≤ α i))
    {N : ℕ} (hN : 6 ≤ N) :
    ∃ (Q : Type) (_ : Group Q) (f : Gen ε g r → Q), Subgroup.closure (Set.range f) = ⊤ ∧
      (∀ i, f (cone i) ^ α i = 1) ∧ orderOf (FreeGroup.lift f (baseWord ε g r)) = N ∧
      ∀ t : Q, IsOfFinOrder t → (Subgroup.zpowers t).Normal → t = 1 := by
  classical
  set l := (List.finRange r).filter fun i => decide (2 ≤ α i) with hl
  have hmem : ∀ i, i ∈ l ↔ 2 ≤ α i := fun i => by simp [hl]
  have hnodup : l.Nodup := (List.nodup_finRange r).filter _
  have hcard : l.length = (Finset.univ.filter fun i => 2 ≤ α i).card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp [hmem]
  let α' : Fin (l.length + 1) → ℕ := Fin.snoc (fun k => α (l.get k)) N
  have htwo : ∀ k, 2 ≤ α' k := fun k => by
    induction k using Fin.lastCases with
    | last => simp only [α', Fin.snoc_last]; omega
    | cast k => simpa [α'] using (hmem _).1 (l.get_mem k)
  have hex : ∀ {i}, 2 ≤ α i → 0 < l.length := fun hi => List.length_pos_of_mem ((hmem _).2 hi)
  have : Infinite (OrbifoldGroup ε g α') := by
    refine infinite_orbifoldGroup htwo hcross (fun ho hg => ?_) fun ho hg => ?_
    · obtain ⟨i, hi⟩ := hproj ho hg
      have := hex hi
      omega
    rcases hsphere ho hg with h | ⟨h, i, hi⟩
    · exact Or.inl (by omega)
    refine Or.inr ⟨by omega, ?_⟩
    obtain ⟨k, hk⟩ := List.get_of_mem ((hmem i).2 (by omega))
    have h0 : 2 ≤ α' ⟨0, by omega⟩ := htwo _
    have h1 : 2 ≤ α' ⟨1, by omega⟩ := htwo _
    have h2 : α' ⟨2, by omega⟩ = N := by
      rw [show (⟨2, by omega⟩ : Fin (l.length + 1)) = Fin.last _ from
        Fin.ext (show 2 = l.length by omega)]
      simp [α']
    have h01 : 3 ≤ α' ⟨0, by omega⟩ ∨ 3 ≤ α' ⟨1, by omega⟩ := by
      have hk' : α' k.castSucc = α i := by
        simp only [α', Fin.snoc_castSucc]
        rw [hk]
      have hk2 : (k : ℕ) < 2 := by omega
      obtain hk0 | hk1 : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by omega
      · exact Or.inl (by
          rw [show (⟨0, by omega⟩ : Fin (l.length + 1)) = k.castSucc from Fin.ext hk0.symm, hk']
          exact hi)
      · exact Or.inr (by
          rw [show (⟨1, by omega⟩ : Fin (l.length + 1)) = k.castSucc from Fin.ext hk1.symm, hk']
          exact hi)
    show α' ⟨1, _⟩ * α' ⟨2, _⟩ + α' ⟨0, _⟩ * α' ⟨2, _⟩ + α' ⟨0, _⟩ * α' ⟨1, _⟩ ≤
      α' ⟨0, _⟩ * α' ⟨1, _⟩ * α' ⟨2, _⟩
    rw [h2]
    generalize α' ⟨0, by omega⟩ = a, α' ⟨1, by omega⟩ = b at h0 h1 h01
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le h0
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
    have : 1 ≤ a' + b' := by omega
    nlinarith [Nat.zero_le (a' * b'), Nat.zero_le (n * a'), Nat.zero_le (n * b'),
      Nat.zero_le (n * a' * b')]
  have hord : orderOf (PresentedGroup.of (cone (Fin.last l.length)) : OrbifoldGroup ε g α') = N := by
    rw [orderOf_orbifold_cone htwo hcross (fun ho hg => ?_) (Fin.last l.length)]
    · simp [α']
    · rcases hsphere ho hg with h | ⟨h, -⟩ <;> omega
  let f : Gen ε g r → OrbifoldGroup ε g α' := Sum.elim
    (fun i => if h : ∃ k, l.get k = i then PresentedGroup.of (cone h.choose.castSucc) else 1)
    (fun p => PresentedGroup.of (Sum.inr p))
  have hget : ∀ k, f (cone (l.get k)) = PresentedGroup.of (cone k.castSucc) := fun k => by
    have h : ∃ k', l.get k' = l.get k := ⟨k, rfl⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos h]
    rw [hnodup.get_inj_iff.1 h.choose_spec]
  have hnot : ∀ i, i ∉ l → f (cone i) = 1 := fun i hi =>
    dif_neg fun ⟨k, hk⟩ => hi (hk ▸ l.get_mem k)
  have hprod : ((List.finRange r).map fun i => f (cone i)).prod =
      ((List.finRange l.length).map fun k =>
        (PresentedGroup.of (cone k.castSucc) : OrbifoldGroup ε g α')).prod := by
    rw [prod_map_filter_of_eq_one (fun i => decide (2 ≤ α i)) _ _ fun i hi =>
      hnot i fun h => by simp [(hmem i).1 h] at hi, ← hl]
    refine congrArg List.prod ((congrArg (List.map fun i => f (cone i))
      (List.ofFn_eq_map.symm.trans (List.ofFn_get l)).symm).trans ?_)
    simp only [List.map_map, Function.comp_def, hget]
  set c : OrbifoldGroup ε g α' := PresentedGroup.of (cone (Fin.last l.length))
  set P := ((List.finRange l.length).map fun k =>
    (PresentedGroup.of (cone k.castSucc) : OrbifoldGroup ε g α')).prod
  set W := FreeGroup.lift f (surfaceWord ε g r)
  have hrel : P * c * W = 1 := by
    have h1 : PresentedGroup.mk (orbifoldRels ε g α') (baseWord ε g (l.length + 1)) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_insert _ _)
    have h2 : FreeGroup.lift (fun a => (PresentedGroup.of a : OrbifoldGroup ε g α')) =
        PresentedGroup.mk (orbifoldRels ε g α') :=
      FreeGroup.ext_hom _ _ fun a => by simp [PresentedGroup.of]
    rw [← h2, baseWord, map_mul, map_list_prod, List.map_map, List.finRange_succ_last,
      List.map_append, List.prod_append] at h1
    simpa [Function.comp_def, List.map_map, W, P, c, lift_surfaceWord_congr
      (f := f) (f' := fun a => (PresentedGroup.of a : OrbifoldGroup ε g α')) (fun p => rfl)]
      using h1
  have hbase : FreeGroup.lift f (baseWord ε g r) = P * W := by
    rw [baseWord, map_mul, map_list_prod, List.map_map]
    congr 1
    simpa [Function.comp_def] using hprod
  refine ⟨_, inferInstance, f, ?_, fun i => ?_, ?_, fun t ht hn =>
    (isOrbifoldSystem fun k => by have := htwo k; omega).eq_one_of_normal_zpowers ht hn⟩
  · refine top_unique ((PresentedGroup.closure_range_of (orbifoldRels ε g α')).symm.le.trans ?_)
    rw [Subgroup.closure_le]
    have hP : P ∈ Subgroup.closure (Set.range f) := Subgroup.list_prod_mem _ fun x hx => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      exact hget k ▸ Subgroup.subset_closure ⟨_, rfl⟩
    have hW : W ∈ Subgroup.closure (Set.range f) :=
      FreeGroup.range_lift_eq_closure (f := f) ▸ ⟨_, rfl⟩
    rintro _ ⟨k | p, rfl⟩
    · induction k using Fin.lastCases with
      | last =>
        have hc : c = P⁻¹ * W⁻¹ := by
          rw [eq_inv_mul_iff_mul_eq]
          exact mul_eq_one_iff_eq_inv.1 hrel
        show c ∈ _
        rw [hc]
        exact mul_mem (inv_mem hP) (inv_mem hW)
      | cast k => exact hget k ▸ Subgroup.subset_closure ⟨_, rfl⟩
    · exact Subgroup.subset_closure ⟨Sum.inr p, rfl⟩
  · by_cases hi : i ∈ l
    · obtain ⟨k, rfl⟩ := List.get_of_mem hi
      rw [hget]
      have := PresentedGroup.one_of_mem (rels := orbifoldRels ε g α')
        (Set.mem_insert_of_mem _ (⟨k.castSucc, rfl⟩ :
          coneWord ε g α' k.castSucc ∈ Set.range (coneWord ε g α')))
      simpa [coneWord, α', PresentedGroup.of] using this
    · rw [hnot i hi, one_pow]
  · rw [hbase, show P * W = P * c⁻¹ * P⁻¹ by
      rw [mul_assoc P c W] at hrel
      have : c * W = P⁻¹ := mul_eq_one_iff_eq_inv'.1 hrel
      rw [← this]
      group]
    rw [show P * c⁻¹ * P⁻¹ = MulAut.conj P c⁻¹ from rfl, MulEquiv.orderOf_eq, orderOf_inv]
    exact hord

end NormalSurfaces.SeifertClass
