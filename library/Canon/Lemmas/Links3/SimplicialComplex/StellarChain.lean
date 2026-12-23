/-
The stellar subdivision of oriented simplicial chains.
-/
import Canon.Lemmas.Links3.SimplicialComplex.OrientedChain
import Canon.SimplicialComplex.Stellar

/-!
# The stellar subdivision of oriented simplicial chains

* `Published3.orientedBoundary_stellarChain`: the subdivision map respects the boundary.
* `Published3.stellarChain_mem`: it carries the chains of a complex to chains of its stellar
  subdivision.
* `Published3.isFundamentalCycle_stellarChain`: it carries a fundamental cycle to the fundamental
  cycle of the subdivided complex.
-/

open Equiv Function

namespace Published3

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {p : ℕ}
  {s : Finset V} {a : V}

/-- If an odd permutation of the vertices does not change the function `h` on sequences of vertices,
then the values of `h`, weighted by an oriented chain, have sum zero. -/
theorem linearCombination_eq_zero_of_odd {q : ℕ} {c : (Fin (p + 1) → V) →₀ ℤ}
    (hc : c ∈ orientedChains K p) {π : Perm (Fin (p + 1))} (hπ : Perm.sign π = -1)
    {h : (Fin (p + 1) → V) → (Fin q → V) →₀ ℤ} (hh : ∀ v, h (v ∘ π.symm) = h v) :
    Finsupp.linearCombination ℤ h c = 0 := by
  have h1 := congrArg (Finsupp.linearCombination ℤ h) (mapDomain_arrowCongr hc π)
  have h2 : h ∘ π.arrowCongr (Equiv.refl V) = h := funext hh
  rw [Finsupp.linearCombination_mapDomain, h2, hπ, Units.val_neg, Units.val_one, neg_one_zsmul,
    map_neg] at h1
  exact self_eq_neg.1 h1

/-- The subdivision map respects the boundary. -/
theorem orientedBoundary_stellarChain {c : (Fin (p + 2) → V) →₀ ℤ}
    (hc : c ∈ orientedChains K (p + 1)) :
    orientedBoundary (p + 1) (stellarChain s a (p + 1) c) =
      stellarChain s a p (orientedBoundary (p + 1) c) := by
  let h : Fin (p + 1) → (Fin (p + 2) → V) → (Fin (p + 1) → V) →₀ ℤ := fun i v =>
    if s ⊆ Finset.univ.image v ∧ v 0 ∈ s ∧ v i.succ ∈ s then
      Finsupp.single (update (Fin.tail v) i a) 1 else 0
  have hh : ∀ i, Finsupp.linearCombination ℤ (h i) c = 0 := fun i => by
    refine linearCombination_eq_zero_of_odd hc (Perm.sign_swap (Fin.succ_ne_zero i).symm)
      fun v => ?_
    have h1 : Finset.univ.image (v ∘ (swap 0 i.succ).symm) = Finset.univ.image v := by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    have h2 : update (Fin.tail (v ∘ (swap 0 i.succ).symm)) i a = update (Fin.tail v) i a := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [update_self, update_self]
      · rw [update_of_ne hj, update_of_ne hj]
        exact congrArg v (swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
          fun h => hj (Fin.succ_injective _ h))
    simp only [h]
    rw [h1, h2, comp_apply, comp_apply, symm_swap, swap_apply_left, swap_apply_right]
    exact if_congr (by tauto) rfl rfl
  have key : ∀ v, Injective v → Finsupp.mapDomain Fin.tail
      (if s ⊆ Finset.univ.image v then ∑ i with v i ∈ s, Finsupp.single (update v i a) (1 : ℤ)
        else Finsupp.single v 1) =
      (if s ⊆ Finset.univ.image (Fin.tail v) then
          ∑ i with Fin.tail v i ∈ s, Finsupp.single (update (Fin.tail v) i a) (1 : ℤ)
        else Finsupp.single (Fin.tail v) 1) + ∑ i, h i v := fun v hv => by
    have himage : Finset.univ.image v = insert (v 0) (Finset.univ.image (Fin.tail v)) := by
      rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.image_insert, Finset.map_eq_image,
        Finset.image_image]
      rfl
    have h0 : v 0 ∉ Finset.univ.image (Fin.tail v) := fun hmem => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
      exact Fin.succ_ne_zero j (hv hj)
    have htail0 : Fin.tail (update v 0 a) = Fin.tail v := by
      funext j
      exact update_of_ne (Fin.succ_ne_zero j) _ _
    have htail : ∀ i : Fin (p + 1), Fin.tail (update v i.succ a) = update (Fin.tail v) i a :=
      fun i => by
        funext j
        by_cases hj : j = i
        · subst hj
          rw [update_self]
          exact update_self _ _ _
        · rw [update_of_ne hj]
          exact update_of_ne (fun h => hj (Fin.succ_injective _ h)) _ _
    by_cases hs : s ⊆ Finset.univ.image v
    · rw [if_pos hs, Finset.sum_filter, Fin.sum_univ_succ, Finsupp.mapDomain_add]
      have hsum : Finsupp.mapDomain Fin.tail (∑ i : Fin (p + 1),
          if v i.succ ∈ s then Finsupp.single (update v i.succ a) (1 : ℤ) else 0) =
          ∑ i : Fin (p + 1), if v i.succ ∈ s then
            Finsupp.single (update (Fin.tail v) i a) (1 : ℤ) else 0 := by
        rw [Finsupp.mapDomain_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rw [Finsupp.mapDomain_single, htail]
        · exact Finsupp.mapDomain_zero
      rw [hsum]
      by_cases hv0 : v 0 ∈ s
      · have hs' : ¬ s ⊆ Finset.univ.image (Fin.tail v) := fun h => h0 (h hv0)
        rw [if_pos hv0, if_neg hs', Finsupp.mapDomain_single, htail0]
        refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
        exact if_congr (by simp [hs, hv0]) rfl rfl
      · have hs' : s ⊆ Finset.univ.image (Fin.tail v) := fun x hx => by
          have := hs hx
          rw [himage, Finset.mem_insert] at this
          exact this.resolve_left fun h => hv0 (h ▸ hx)
        rw [if_neg hv0, if_pos hs', Finsupp.mapDomain_zero, zero_add, Finset.sum_filter]
        refine (add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)).symm
        exact if_neg fun h => hv0 h.2.1
    · have hs' : ¬ s ⊆ Finset.univ.image (Fin.tail v) := fun h =>
        hs (h.trans (himage ▸ Finset.subset_insert _ _))
      rw [if_neg hs, if_neg hs', Finsupp.mapDomain_single]
      exact (add_eq_left.2 (Finset.sum_eq_zero fun i _ => if_neg fun h => hs h.1)).symm
  rw [orientedBoundary_succ, stellarChain, stellarChain, Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  have hsum : Finsupp.mapDomain Fin.tail (Finsupp.linearCombination ℤ (fun v : Fin (p + 2) → V =>
      if s ⊆ Finset.univ.image v then ∑ i with v i ∈ s, Finsupp.single (update v i a) (1 : ℤ)
        else Finsupp.single v 1) c) =
      Finsupp.linearCombination ℤ ((fun v : Fin (p + 1) → V =>
        if s ⊆ Finset.univ.image v then ∑ i with v i ∈ s, Finsupp.single (update v i a) (1 : ℤ)
          else Finsupp.single v 1) ∘ Fin.tail) c + ∑ i, Finsupp.linearCombination ℤ (h i) c := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finsupp.mapDomain_smul, key v (hc.1 v (Finsupp.mem_support_iff.1 hv)).1, smul_add,
      Finset.smul_sum]
    rfl
  rw [hsum, Finset.sum_eq_zero fun i _ => hh i, add_zero]

/-- The coefficient of a subdivided chain at an ordering `w`. -/
theorem stellarChain_apply (c : (Fin (p + 1) → V) →₀ ℤ) (w : Fin (p + 1) → V) :
    stellarChain s a p c w = ∑ v ∈ c.support, c v *
      if s ⊆ Finset.univ.image v then ∑ i with v i ∈ s, if update v i a = w then 1 else 0
      else if v = w then 1 else 0 := by
  rw [stellarChain, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  congr 1
  split_ifs with h1 h2
  · rw [Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]
  · rw [Finsupp.single_apply, if_pos h2]
  · rw [Finsupp.single_apply, if_neg h2]

/-- The subdivision map carries the chains of a complex to chains of the stellar subdivision of the
complex. -/
theorem stellarChain_mem {c : (Fin (p + 1) → V) →₀ ℤ} (hc : c ∈ orientedChains K p)
    (ha : a ∉ K.vertices) :
    stellarChain s a p c ∈ orientedChains (K.stellarSubdivisionB s a) p := by
  have hav : ∀ v : Fin (p + 1) → V, IsSimplexOrdering K v → ∀ i, v i ≠ a := fun v hv i h =>
    ha ((K.isRelLowerSet_faces hv.2).2 (Finset.singleton_subset_iff.2
      (Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩)) (Finset.singleton_nonempty a))
  refine ⟨fun w hw => ?_, fun w π => ?_⟩
  · rw [stellarChain_apply] at hw
    obtain ⟨v, hv, hvw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hK := hc.1 v (Finsupp.mem_support_iff.1 hv)
    have hvw' := right_ne_zero_of_mul hvw
    split_ifs at hvw' with h1 h2
    · obtain ⟨i, hi, hiw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvw'
      have hiw' : update v i a = w := by
        by_contra h
        exact hiw (if_neg h)
      subst hiw'
      have hinj : Injective (update v i a) := fun j k hjk => by
        by_cases hj : j = i
        · by_cases hk : k = i
          · rw [hj, hk]
          · rw [hj, update_self, update_of_ne hk] at hjk
            exact absurd hjk.symm (hav v hK k)
        · by_cases hk : k = i
          · rw [hk, update_self, update_of_ne hj] at hjk
            exact absurd hjk (hav v hK j)
          · rw [update_of_ne hj, update_of_ne hk] at hjk
            exact hK.1 hjk
      have hmem : ∀ x, x ∈ (Finset.univ.image (update v i a)).erase a ↔
          x ∈ Finset.univ.image v ∧ x ≠ v i := fun x => by
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxa, j, rfl⟩
          have hj : j ≠ i := fun h => hxa (by rw [h, update_self])
          rw [update_of_ne hj]
          exact ⟨⟨j, rfl⟩, fun h => hj (hK.1 h)⟩
        · rintro ⟨⟨j, rfl⟩, hj⟩
          exact ⟨hav v hK j, j, update_of_ne (fun h => hj (congrArg v h)) _ _⟩
      refine ⟨hinj, Set.mem_union_right _ ⟨?_, ?_, ?_⟩⟩
      · exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, update_self _ _ _⟩
      · exact fun h => ((hmem _).1 (h (Finset.mem_filter.1 hi).2)).2 rfl
      · have : (Finset.univ.image (update v i a)).erase a ∪ s = Finset.univ.image v := by
          ext x
          rw [Finset.mem_union, hmem]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact h1 h
          · intro h
            by_cases hx : x = v i
            · exact Or.inr (hx ▸ (Finset.mem_filter.1 hi).2)
            · exact Or.inl ⟨h, hx⟩
        rw [this]
        exact hK.2
    · subst h2
      exact ⟨hK.1, Set.mem_union_left _ ⟨hK.2, h1⟩⟩
    · exact absurd rfl hvw'
  · rw [stellarChain_apply, stellarChain_apply, Finset.mul_sum]
    have hsupp : ∀ (ρ : Perm (Fin (p + 1))) (v : Fin (p + 1) → V), v ∈ c.support →
        v ∘ ρ ∈ c.support := fun ρ v hv => by
      rw [Finsupp.mem_support_iff, hc.2]
      exact mul_ne_zero (Units.ne_zero _) (Finsupp.mem_support_iff.1 hv)
    refine Finset.sum_nbij' (fun v => v ∘ π.symm) (fun v => v ∘ π) (hsupp π.symm) (hsupp π)
      (fun v _ => funext fun i => congrArg v (π.symm_apply_apply i))
      (fun v _ => funext fun i => congrArg v (π.apply_symm_apply i)) fun v _ => ?_
    have h1 : Finset.univ.image (v ∘ π.symm) = Finset.univ.image v := by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    have h2 : ∀ u, v ∘ π.symm = u ↔ v = u ∘ π := fun u =>
      ⟨fun h => h ▸ funext fun i => (congrArg v (π.symm_apply_apply i)).symm,
        fun h => h ▸ funext fun i => congrArg u (π.apply_symm_apply i)⟩
    have h3 : (∑ i with (v ∘ π.symm) i ∈ s, if update (v ∘ π.symm) i a = w then (1 : ℤ) else 0) =
        ∑ i with v i ∈ s, if update v i a = w ∘ π then 1 else 0 := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : update (v ∘ π.symm) (π i) a = update v i a ∘ π.symm := by
        rw [update_comp_equiv, symm_symm]
      have h5 : update v i a ∘ π.symm = w ↔ update v i a = w ∘ π :=
        ⟨fun h => h ▸ funext fun j => (congrArg (update v i a) (π.symm_apply_apply j)).symm,
          fun h => by rw [h]; exact funext fun j => congrArg w (π.apply_symm_apply j)⟩
      rw [comp_apply, symm_apply_apply, h4]
      exact if_congr Iff.rfl (if_congr h5 rfl rfl) rfl
    rw [h1, h3, hc.2, ← mul_assoc, ← mul_assoc, Perm.sign_symm, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_mul]
    exact congrArg _ (if_congr Iff.rfl rfl (if_congr (h2 w).symm rfl rfl))

/-- The subdivision map carries cycles to cycles. -/
theorem isOrientedCycle_stellarChain {c : (Fin (p + 1) → V) →₀ ℤ} (hc : IsOrientedCycle K p c)
    (ha : a ∉ K.vertices) :
    IsOrientedCycle (K.stellarSubdivisionB s a) p (stellarChain s a p c) := by
  refine ⟨stellarChain_mem hc.1 ha, ?_⟩
  obtain _ | p := p
  · rfl
  · rw [orientedBoundary_stellarChain hc.1, hc.2, map_zero]

/-- The subdivision map carries the fundamental cycle of an oriented complex to the fundamental
cycle of its stellar subdivision, with the orientation in which a vertex of `s` is replaced by
`a`. -/
theorem isFundamentalCycle_stellarChain {P : Set (Fin (p + 1) → V)} {c : (Fin (p + 1) → V) →₀ ℤ}
    (hc : IsFundamentalCycle K P c) (hP : ∀ v ∈ P, IsSimplexOrdering K v)
    (hK : ∀ t ∈ K, t.card ≤ p + 1) (ha : a ∉ K.vertices) :
    IsFundamentalCycle (K.stellarSubdivisionB s a)
      {w | (w ∈ P ∧ ¬ s ⊆ Finset.univ.image w) ∨
        ∃ v ∈ P, ∃ i, s ⊆ Finset.univ.image v ∧ v i ∈ s ∧ w = update v i a}
      (stellarChain s a p c) := by
  have hvert : ∀ t ∈ K, a ∉ t := fun t ht h =>
    ha ((K.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 h)
      (Finset.singleton_nonempty a))
  refine ⟨isOrientedCycle_stellarChain hc.1 ha, fun w hw => ?_⟩
  rw [stellarChain_apply]
  obtain ⟨hinj, ⟨hwK, hsw⟩ | ⟨haw, hsw, hwK⟩⟩ := hw
  · have haw : ∀ v i, update v i a ≠ w := fun v i h =>
      hvert _ hwK (h ▸ Finset.mem_image.2 ⟨i, Finset.mem_univ i, update_self _ _ _⟩)
    have hmem : w ∈ {w | (w ∈ P ∧ ¬ s ⊆ Finset.univ.image w) ∨
        ∃ v ∈ P, ∃ i, s ⊆ Finset.univ.image v ∧ v i ∈ s ∧ w = update v i a} ↔ w ∈ P :=
      ⟨fun h => h.elim And.left fun ⟨v, _, i, _, _, h⟩ => absurd h.symm (haw v i),
        fun h => Or.inl ⟨h, hsw⟩⟩
    have hP' := hc.2 w ⟨hinj, hwK⟩
    rw [Finset.sum_eq_single w]
    · rw [if_neg hsw, if_pos rfl, mul_one, hP']
      by_cases h : w ∈ P
      · rw [if_pos h, if_pos (hmem.2 h)]
      · rw [if_neg h, if_neg (mt hmem.1 h)]
    · intro v _ hvw
      rw [if_neg hvw, Finset.sum_eq_zero fun i _ => if_neg (haw v i), ite_self, mul_zero]
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, zero_mul]
  · obtain ⟨x, hxs, hxw⟩ := Finset.not_subset.1 hsw
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 haw
    have hxa : x ≠ a := fun h => hvert _ hwK (Finset.mem_union_right _ (h ▸ hxs))
    have hxw' : ∀ j, w j ≠ x := fun j h =>
      hxw (Finset.mem_erase.2 ⟨hxa, Finset.mem_image.2 ⟨j, Finset.mem_univ j, h⟩⟩)
    obtain ⟨v₀, hv₀def⟩ : ∃ v₀, v₀ = update w i x := ⟨_, rfl⟩
    have hv₀i : v₀ i = x := by rw [hv₀def, update_self]
    have hv₀j : ∀ j, j ≠ i → v₀ j = w j := fun j hj => by rw [hv₀def, update_of_ne hj]
    have hv₀ : update v₀ i a = w := by
      rw [hv₀def, update_idem, ← hi, update_eq_self]
    have hv₀inj : Injective v₀ := fun j k hjk => by
      by_cases hj : j = i
      · by_cases hk : k = i
        · rw [hj, hk]
        · rw [hj, hv₀i, hv₀j k hk] at hjk
          exact absurd hjk.symm (hxw' k)
      · by_cases hk : k = i
        · rw [hk, hv₀i, hv₀j j hj] at hjk
          exact absurd hjk (hxw' j)
        · rw [hv₀j j hj, hv₀j k hk] at hjk
          exact hinj hjk
    have himage : Finset.univ.image v₀ = (Finset.univ.image w).erase a ∪ s := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        by_cases hj : j = i
        · exact Finset.mem_union_right _ (by rw [hj, hv₀i]; exact hxs)
        · refine Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, ?_⟩)
          · rw [hv₀j j hj]
            exact fun h => hj (hinj (h.trans hi.symm))
          · rw [hv₀j j hj]
            exact Finset.mem_image_of_mem w (Finset.mem_univ j)
      · rw [Finset.card_image_of_injective _ hv₀inj, Finset.card_univ, Fintype.card_fin]
        exact hK _ hwK
    have hsv₀ : s ⊆ Finset.univ.image v₀ := himage ▸ Finset.subset_union_right
    have hv₀K : IsSimplexOrdering K v₀ := ⟨hv₀inj, himage ▸ hwK⟩
    have huniq : ∀ v, s ⊆ Finset.univ.image v → ∀ j, update v j a = w → j = i ∧ v = v₀ :=
      fun v hv j hj => by
        have hji : j = i := hinj (by rw [hi, ← hj, update_self])
        subst hji
        refine ⟨rfl, funext fun k => ?_⟩
        have hne : ∀ k, k ≠ j → v k = w k := fun k hk => by rw [← hj, update_of_ne hk]
        by_cases hk : k = j
        · obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (hv hxs)
          have hlj : l = j := by
            by_contra h
            exact hxw' l ((hne l h).symm.trans hl)
          rw [hk, hv₀i, ← hl, hlj]
        · rw [hv₀j k hk, hne k hk]
    have hmem : w ∈ {w | (w ∈ P ∧ ¬ s ⊆ Finset.univ.image w) ∨
        ∃ v ∈ P, ∃ i, s ⊆ Finset.univ.image v ∧ v i ∈ s ∧ w = update v i a} ↔ v₀ ∈ P := by
      refine ⟨fun h => ?_, fun h => Or.inr ⟨v₀, h, i, hsv₀, ?_, hv₀.symm⟩⟩
      · obtain ⟨h, -⟩ | ⟨v, hv, j, hsv, -, h⟩ := h
        · exact absurd haw (hvert _ (hP w h).2)
        · exact (huniq v hsv j h.symm).2 ▸ hv
      · rw [hv₀i]
        exact hxs
    rw [Finset.sum_eq_single v₀]
    · rw [if_pos hsv₀, Finset.sum_eq_single i, if_pos hv₀, mul_one, hc.2 v₀ hv₀K]
      · by_cases h : v₀ ∈ P
        · rw [if_pos h, if_pos (hmem.2 h)]
        · rw [if_neg h, if_neg (mt hmem.1 h)]
      · exact fun j _ hj => if_neg fun h => hj (huniq v₀ hsv₀ j h).1
      · refine fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩) h
        rw [hv₀i]
        exact hxs
    · intro v hv hvv₀
      split_ifs with h1 h2
      · rw [Finset.sum_eq_zero fun j _ => if_neg fun h => hvv₀ (huniq v h1 j h).2, mul_zero]
      · subst h2
        exact absurd haw (hvert _ (hc.1.1.1 v (Finsupp.mem_support_iff.1 hv)).2)
      · exact mul_zero _
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, zero_mul]

end Published3
