import Canon.Lemmas.SUnitEquation.Basic

/-!
# Evertse's theorem from the subspace theorem for the unit equation

The equation `x_1 + ⋯ + x_n = 1` has only finitely many solutions in `S`-units of a number field
without vanishing subsum, as soon as the solutions of every such equation, for every finite set
of places, lie in finitely many proper subspaces.

The proof is an induction on the number of terms, for all finite sets of places at once. A
solution in a proper subspace satisfies a linear relation `∑ b i * x i = 0`; a minimal vanishing
subsum of this relation is, after division by one of its terms, a unit equation with fewer
terms, so that some quotient `x i / x j` takes one of finitely many values `f`; and then
replacing the two terms `x i`, `x j` by the single term `(1 + f) * x j` gives a unit equation
with one term less.

* `SUnitEquation.IsUnitSolution S J x`: the point `x` vanishes outside `J`, its coordinates in
  `J` are `S`-units of sum `1`, and no subsum over a non-empty subset of `J` vanishes.
* `SUnitEquation.finite_setOf_isUnitSolution`: the induction.
* `SUnitEquation.finite_sum_eq_one_of_subspace`: Evertse's theorem from the subspace theorem
  for the unit equation.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K]

section Units

variable {S S' : Finset (FinitePlace K)} {x y : K}

/-- An `S`-unit is an `S'`-unit for every larger set `S'` of places. -/
theorem IsSUnit.mono (h : S ⊆ S') (hx : IsSUnit K S x) : IsSUnit K S' x :=
  ⟨hx.1, fun w hw => hx.2 w fun hw' => hw (h hw')⟩

/-- The product of two `S`-units is an `S`-unit. -/
theorem IsSUnit.mul (hx : IsSUnit K S x) (hy : IsSUnit K S y) : IsSUnit K S (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, fun w hw => by rw [map_mul, hx.2 w hw, hy.2 w hw, mul_one]⟩

/-- The inverse of an `S`-unit is an `S`-unit. -/
theorem IsSUnit.inv (hx : IsSUnit K S x) : IsSUnit K S x⁻¹ :=
  ⟨inv_ne_zero hx.1, fun w hw => by rw [map_inv₀, hx.2 w hw, inv_one]⟩

/-- The quotient of two `S`-units is an `S`-unit. -/
theorem IsSUnit.div (hx : IsSUnit K S x) (hy : IsSUnit K S y) : IsSUnit K S (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- The negative of an `S`-unit is an `S`-unit. -/
theorem IsSUnit.neg (hx : IsSUnit K S x) : IsSUnit K S (-x) :=
  ⟨neg_ne_zero.2 hx.1, fun w hw => (w.1.map_neg x).trans (hx.2 w hw)⟩

/-- Finitely many non-zero elements of a number field are `S'`-units for a finite set `S'` of
places containing a given one. -/
theorem exists_superset_isSUnit (S : Finset (FinitePlace K)) (s : Finset K)
    (hs : ∀ a ∈ s, a ≠ 0) :
    ∃ S' : Finset (FinitePlace K), S ⊆ S' ∧ ∀ a ∈ s, IsSUnit K S' a := by
  classical
  have hfin : (⋃ a ∈ s, Function.mulSupport fun w : FinitePlace K => w a).Finite :=
    s.finite_toSet.biUnion fun a ha => FinitePlace.hasFiniteMulSupport (hs a ha)
  refine ⟨S ∪ hfin.toFinset, Finset.subset_union_left, fun a ha => ⟨hs a ha, fun w hw => ?_⟩⟩
  by_contra h
  exact hw (Finset.mem_union_right _ (hfin.mem_toFinset.2 (Set.mem_biUnion ha h)))

end Units

variable {ι : Type*} [DecidableEq ι]

/-- The point `x` is a solution of the unit equation on the set `J` of indices: it vanishes
outside `J`, its coordinates in `J` are `S`-units of sum `1`, and its sum over a non-empty
subset of `J` is never zero. -/
def IsUnitSolution (S : Finset (FinitePlace K)) (J : Finset ι) (x : ι → K) : Prop :=
  (∀ i ∈ J, IsSUnit K S (x i)) ∧ (∀ i ∉ J, x i = 0) ∧ ∑ i ∈ J, x i = 1 ∧
    ∀ I ⊆ J, I.Nonempty → ∑ i ∈ I, x i ≠ 0

/-- If the unit equations with fewer terms have finitely many solutions, for every finite set of
places, then so has a unit equation together with the condition `x i = f * x j`: the terms
`x i` and `x j` make the single term `(1 + f) * x j`. -/
theorem finite_setOf_isUnitSolution_and_eq_mul {S : Finset (FinitePlace K)} {J : Finset ι}
    (ih : ∀ (S' : Finset (FinitePlace K)) (J' : Finset ι), J'.card < J.card →
      {x | IsUnitSolution S' J' x}.Finite)
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) (f : K) :
    {x | IsUnitSolution S J x ∧ x i = f * x j}.Finite := by
  by_cases hf : 1 + f = 0
  · refine Set.finite_empty.subset fun x hx => ?_
    have h := hx.1.2.2.2 {i, j} (by simp [Finset.insert_subset_iff, hi, hj]) (by simp)
    rw [Finset.sum_pair hij, hx.2, ← add_one_mul, add_comm, hf, zero_mul] at h
    exact h rfl
  · obtain ⟨S', hSS', hS'⟩ := exists_superset_isSUnit S {1 + f} (by simpa using hf)
    have hfu : IsSUnit K S' (1 + f) := hS' _ (Finset.mem_singleton_self _)
    refine ((ih S' (J.erase i) (Finset.card_erase_lt_of_mem hi)).image fun z m =>
      if m = i then f * (z j / (1 + f)) else if m = j then z j / (1 + f) else z m).subset ?_
    rintro x ⟨hx, hxi⟩
    set z : ι → K := fun m => if m = i then 0 else if m = j then (1 + f) * x j else x m with hz
    have hzm : ∀ m, m ≠ i → z m = x m + if m = j then f * x j else 0 := by
      intro m hm
      simp only [hz, if_neg hm]
      split_ifs with h
      · subst h
        ring
      · ring
    have hsum : ∀ I : Finset ι, i ∉ I →
        ∑ m ∈ I, z m = ∑ m ∈ I, x m + if j ∈ I then f * x j else 0 := by
      intro I hI
      rw [Finset.sum_congr rfl fun m hm => hzm m fun h => hI (h ▸ hm), Finset.sum_add_distrib,
        Finset.sum_ite_eq']
    refine ⟨z, ⟨fun m hm => ?_, fun m hm => ?_, ?_, fun I hI hne => ?_⟩, ?_⟩
    · obtain ⟨hmi, hmJ⟩ := Finset.mem_erase.1 hm
      simp only [hz, if_neg hmi]
      split_ifs with hmj
      · exact hfu.mul ((hx.1 j hj).mono hSS')
      · exact (hx.1 m hmJ).mono hSS'
    · by_cases hmi : m = i
      · simp [hz, hmi]
      · have hmJ : m ∉ J := fun h => hm (Finset.mem_erase.2 ⟨hmi, h⟩)
        have hmj : m ≠ j := fun h => hmJ (h ▸ hj)
        simp [hz, hmi, hmj, hx.2.1 m hmJ]
    · rw [hsum _ (Finset.notMem_erase i J), if_pos (Finset.mem_erase.2 ⟨hij.symm, hj⟩),
        Finset.sum_erase_eq_sub hi, hx.2.2.1, hxi]
      ring
    · have hiI : i ∉ I := fun h => (Finset.mem_erase.1 (hI h)).1 rfl
      have hIJ : I ⊆ J := hI.trans (Finset.erase_subset i J)
      rw [hsum I hiI]
      split_ifs with hjI
      · rw [← hxi, add_comm, ← Finset.sum_insert hiI]
        exact hx.2.2.2 _ (Finset.insert_subset hi hIJ) (Finset.insert_nonempty i I)
      · rw [add_zero]
        exact hx.2.2.2 I hIJ hne
    · funext m
      have hzj : z j = (1 + f) * x j := by simp [hz, hij.symm]
      show (if m = i then f * (z j / (1 + f)) else if m = j then z j / (1 + f) else z m) = x m
      by_cases hmi : m = i
      · rw [if_pos hmi, hzj, mul_div_cancel_left₀ _ hf, hmi, hxi]
      · by_cases hmj : m = j
        · rw [if_neg hmi, if_pos hmj, hzj, mul_div_cancel_left₀ _ hf, hmj]
        · rw [if_neg hmi, if_neg hmj, hz]
          exact (if_neg hmi).trans (if_neg hmj)

/-- If the unit equations with fewer terms have finitely many solutions, for every finite set of
places, then a unit equation has finitely many solutions that satisfy a non-trivial linear
relation: a vanishing subsum of the relation with as few terms as possible is a unit equation
with fewer terms. -/
theorem finite_setOf_isUnitSolution_and_sum_eq_zero {S : Finset (FinitePlace K)}
    {J : Finset ι}
    (ih : ∀ (S' : Finset (FinitePlace K)) (J' : Finset ι), J'.card < J.card →
      {x | IsUnitSolution S' J' x}.Finite)
    (b : ι → K) (hb : ∃ i ∈ J, b i ≠ 0) :
    {x | IsUnitSolution S J x ∧ ∑ i ∈ J, b i * x i = 0}.Finite := by
  classical
  set B : Finset ι := J.filter fun i => b i ≠ 0 with hB
  have hBJ : B ⊆ J := Finset.filter_subset _ _
  have hbB : ∀ i ∈ B, b i ≠ 0 := fun i hi => (Finset.mem_filter.1 hi).2
  obtain ⟨S', hSS', hS'⟩ := exists_superset_isSUnit S (B.image b) fun a ha => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    exact hbB i hi
  have key : ∀ x, IsUnitSolution S J x → ∑ i ∈ J, b i * x i = 0 →
      ∃ J' ∈ J.powerset, ∃ j₀ ∈ J', ∃ i ∈ J'.erase j₀,
        ∃ y ∈ {y | IsUnitSolution S' (J'.erase j₀) y}, x i = -y i * b j₀ / b i * x j₀ := by
    intro x hx h0
    have hBsum : ∑ i ∈ B, b i * x i = 0 := by
      rw [hB, Finset.sum_filter_of_ne (p := fun i => b i ≠ 0) fun i _ h (hbi : b i = 0) =>
        h (by rw [hbi, zero_mul]), h0]
    have hBne : B.Nonempty := by
      obtain ⟨i, hi, hbi⟩ := hb
      exact ⟨i, Finset.mem_filter.2 ⟨hi, hbi⟩⟩
    obtain ⟨J', hJ', hmin⟩ := Finset.exists_min_image
      (B.powerset.filter fun J' => J'.Nonempty ∧ ∑ i ∈ J', b i * x i = 0) Finset.card
      ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 subset_rfl, hBne, hBsum⟩⟩
    obtain ⟨hJ'B, ⟨j₀, hj₀⟩, hJ'sum⟩ := Finset.mem_filter.1 hJ'
    rw [Finset.mem_powerset] at hJ'B
    have hc : b j₀ * x j₀ ≠ 0 :=
      mul_ne_zero (hbB j₀ (hJ'B hj₀)) (hx.1 j₀ (hBJ (hJ'B hj₀))).1
    set y : ι → K := fun m => if m ∈ J'.erase j₀ then -(b m * x m) / (b j₀ * x j₀) else 0
      with hy
    have hysum : ∀ I ⊆ J'.erase j₀,
        ∑ m ∈ I, y m = -(∑ m ∈ I, b m * x m) / (b j₀ * x j₀) := by
      intro I hI
      rw [Finset.sum_congr rfl fun m hm => if_pos (hI hm), ← Finset.sum_div,
        Finset.sum_neg_distrib]
    have hysol : IsUnitSolution S' (J'.erase j₀) y := by
      refine ⟨fun m hm => ?_, fun m hm => if_neg hm, ?_, fun I hI hne h => ?_⟩
      · have hmJ' : m ∈ J' := Finset.mem_of_mem_erase hm
        have hu : ∀ k ∈ J', IsSUnit K S' (b k * x k) := fun k hk =>
          (hS' _ (Finset.mem_image_of_mem b (hJ'B hk))).mul
            ((hx.1 k (hBJ (hJ'B hk))).mono hSS')
        simp only [hy, if_pos hm]
        exact (hu m hmJ').neg.div (hu j₀ hj₀)
      · rw [hysum _ subset_rfl, Finset.sum_erase_eq_sub hj₀, hJ'sum, zero_sub, neg_neg,
          div_self hc]
      · rw [hysum I hI, div_eq_zero_iff, neg_eq_zero] at h
        have hIJ' : I ⊆ J' := hI.trans (Finset.erase_subset _ _)
        have hle := hmin I (Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (hIJ'.trans hJ'B), hne, h.resolve_right hc⟩)
        exact absurd ((Finset.card_le_card hI).trans_lt (Finset.card_erase_lt_of_mem hj₀))
          (not_lt.2 hle)
    have hne : (J'.erase j₀).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 := hysol.2.2.1
      rw [hemp, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨i, hi⟩ := hne
    refine ⟨J', Finset.mem_powerset.2 (hJ'B.trans hBJ), j₀, hj₀, i, hi, y, hysol, ?_⟩
    have hbi : b i ≠ 0 := hbB i (hJ'B (Finset.mem_of_mem_erase hi))
    have hbj : b j₀ ≠ 0 := hbB j₀ (hJ'B hj₀)
    have hxj : x j₀ ≠ 0 := (hx.1 j₀ (hBJ (hJ'B hj₀))).1
    simp only [hy, if_pos hi]
    field_simp
  refine Set.Finite.subset (Set.Finite.biUnion J.powerset.finite_toSet fun J' hJ' =>
    Set.Finite.biUnion J'.finite_toSet fun j₀ hj₀ =>
      Set.Finite.biUnion (J'.erase j₀).finite_toSet fun i hi =>
        Set.Finite.biUnion (t := fun y => {x | IsUnitSolution S J x ∧
            x i = -y i * b j₀ / b i * x j₀})
          (ih S' (J'.erase j₀) ((Finset.card_erase_lt_of_mem hj₀).trans_le
            (Finset.card_le_card (Finset.mem_powerset.1 hJ'))))
          fun y _ => finite_setOf_isUnitSolution_and_eq_mul ih
            (Finset.mem_powerset.1 hJ' (Finset.mem_of_mem_erase hi))
            (Finset.mem_powerset.1 hJ' hj₀) (Finset.ne_of_mem_erase hi) _) ?_
  rintro x ⟨hx, h0⟩
  obtain ⟨J', hJ', j₀, hj₀, i, hi, y, hy, hxy⟩ := key x hx h0
  exact Set.mem_biUnion hJ' (Set.mem_biUnion hj₀ (Set.mem_biUnion hi
    (Set.mem_biUnion hy ⟨hx, hxy⟩)))

/-- **Evertse's theorem**, on a set of indices: if for every finite set `S` of places and every
`N ≥ 2` the points with `S`-unit coordinates of sum `1` lie in finitely many proper subspaces of
`K ^ N`, then every unit equation has only finitely many solutions without vanishing subsum. -/
theorem finite_setOf_isUnitSolution
    (hU : ∀ (S : Finset (FinitePlace K)) (N : ℕ), 2 ≤ N →
      ∃ 𝒯 : Finset (Submodule K (Fin N → K)), (∀ T ∈ 𝒯, T ≠ ⊤) ∧
        ∀ x : Fin N → K, (∀ i, IsSUnit K S (x i)) → ∑ i, x i = 1 → ∃ T ∈ 𝒯, x ∈ T)
    (S : Finset (FinitePlace K)) (J : Finset ι) : {x | IsUnitSolution S J x}.Finite := by
  obtain ⟨n, hn⟩ : ∃ n, J.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S J with
  | _ n ih =>
    have ih' : ∀ (S' : Finset (FinitePlace K)) (J' : Finset ι), J'.card < J.card →
        {x | IsUnitSolution S' J' x}.Finite :=
      fun S' J' hlt => ih J'.card (hn ▸ hlt) S' J' rfl
    rcases lt_or_ge J.card 2 with h2 | h2
    · refine Set.Subsingleton.finite fun x hx x' hx' => ?_
      funext m
      by_cases hm : m ∈ J
      · have hJ : ∀ k ∈ J, k ≠ m → (0 : K) = 0 → False := fun k hk hkm _ =>
          hkm (Finset.card_le_one.1 (Nat.lt_succ_iff.1 h2) k hk m hm)
        have h1 : ∀ u : ι → K, ∑ k ∈ J, u k = u m := fun u =>
          Finset.sum_eq_single_of_mem m hm fun k hk hkm => (hJ k hk hkm rfl).elim
        rw [← h1 x, ← h1 x', hx.2.2.1, hx'.2.2.1]
      · rw [hx.2.1 m hm, hx'.2.1 m hm]
    · obtain ⟨𝒯, h𝒯, hsol⟩ := hU S J.card h2
      have hb : ∀ T ∈ 𝒯, ∃ b : ι → K, (∃ i ∈ J, b i ≠ 0) ∧
          ∀ x : ι → K, (fun k => x (J.equivFin.symm k)) ∈ T → ∑ i ∈ J, b i * x i = 0 := by
        intro T hT
        obtain ⟨f, hf0, hfT⟩ := T.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 (h𝒯 T hT))
        set b : ι → K := fun i =>
          if h : i ∈ J then f fun j => if J.equivFin ⟨i, h⟩ = j then 1 else 0 else 0 with hbdef
        have hbk : ∀ k, b (J.equivFin.symm k) = f fun j => if k = j then 1 else 0 := by
          intro k
          simp only [hbdef, dif_pos (J.equivFin.symm k).2, Subtype.coe_eta,
            Equiv.apply_symm_apply]
        have hfx : ∀ x : ι → K, f (fun k => x (J.equivFin.symm k)) = ∑ i ∈ J, b i * x i := by
          intro x
          rw [LinearMap.pi_apply_eq_sum_univ, ← Finset.sum_coe_sort J fun i => b i * x i,
            ← Equiv.sum_comp J.equivFin.symm]
          exact Finset.sum_congr rfl fun k _ => by rw [hbk, smul_eq_mul, mul_comm]
        refine ⟨b, ?_, fun x hx => by rw [← hfx]; exact hfT hx⟩
        by_contra hall
        refine hf0 (LinearMap.ext fun u => ?_)
        rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
        exact Finset.sum_eq_zero fun k _ => by
          have h0 : b (J.equivFin.symm k) = 0 :=
            by_contra fun h => hall ⟨_, (J.equivFin.symm k).2, h⟩
          rw [← hbk, h0, smul_zero]
      choose! b hb1 hb2 using hb
      refine Set.Finite.subset (Set.Finite.biUnion
        (t := fun T => {x | IsUnitSolution S J x ∧ ∑ i ∈ J, b T i * x i = 0}) 𝒯.finite_toSet
        fun T hT => finite_setOf_isUnitSolution_and_sum_eq_zero ih' (b T) (hb1 T hT))
        fun x hx => ?_
      obtain ⟨T, hT, hxT⟩ := hsol (fun k => x (J.equivFin.symm k))
        (fun k => hx.1 _ (J.equivFin.symm k).2) (by
          rw [Equiv.sum_comp J.equivFin.symm fun i : J => x i, Finset.sum_coe_sort J x,
            hx.2.2.1])
      exact Set.mem_biUnion hT ⟨hx, hb2 T hT x hxT⟩

/-- **Evertse's theorem from the subspace theorem for the unit equation.** If for every finite
set `S` of places and every `N ≥ 2` the points with `S`-unit coordinates of sum `1` lie in
finitely many proper subspaces of `K ^ N`, then the equation `x_1 + ⋯ + x_n = 1` has only
finitely many solutions in `S`-units without vanishing subsum. -/
theorem finite_sum_eq_one_of_subspace
    (hU : ∀ (S : Finset (FinitePlace K)) (N : ℕ), 2 ≤ N →
      ∃ 𝒯 : Finset (Submodule K (Fin N → K)), (∀ T ∈ 𝒯, T ≠ ⊤) ∧
        ∀ x : Fin N → K, (∀ i, IsSUnit K S (x i)) → ∑ i, x i = 1 → ∃ T ∈ 𝒯, x ∈ T)
    (S : Finset (FinitePlace K)) (n : ℕ) :
    {x : Fin n → K | (∀ i, IsSUnit K S (x i)) ∧ ∑ i, x i = 1 ∧
      ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, x i ≠ 0}.Finite :=
  (finite_setOf_isUnitSolution hU S (Finset.univ : Finset (Fin n))).subset fun _ hx =>
    ⟨fun i _ => hx.1 i, fun i hi => absurd (Finset.mem_univ i) hi, hx.2.1,
      fun I _ hI => hx.2.2 I hI⟩

end SUnitEquation
