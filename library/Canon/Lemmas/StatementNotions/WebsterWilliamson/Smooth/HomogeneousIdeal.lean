import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.HomogeneousFunctions

/-!
# Homogeneous ideals of open substacks

The complement of an open substack of the quotient stack of a closed braid is the zero set of a
radical ideal in the entries of the matrices. The group of the edges preserves it, so the ideal is
homogeneous.

## Main definitions and results

* `WebsterWilliamson.braidStack.complementIdeal U`: the ideal.
* `WebsterWilliamson.braidStack.weightedHomogeneousComponent_mem_complementIdeal`: it is
  homogeneous.
-/

open MvPolynomial

noncomputable section

namespace WebsterWilliamson.braidStack

open QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] {A : Type} [CommRing A]
  [Algebra k A]

/-- A map that takes the universal point to a point evaluates polynomials at the entries. -/
theorem comp_toAlgHom {f : CoordinateRing w k →ₐ[k] A} {y : (braidStack w k).Points A}
    (h : mapPoint f (universalPoint w k) = y) :
    f.comp (IsScalarTower.toAlgHom k (MvPolynomial (Place w) k) (CoordinateRing w k)) =
      aeval (entries y) :=
  algHom_ext fun i ↦ ((mapPoint_universalPoint f y).1 h i).trans (aeval_X (entries y) i).symm

variable (U : OpenPart (braidStack w k))

/-- The ideal of the polynomials that vanish outside an open substack. -/
def complementIdeal : Ideal (MvPolynomial (Place w) k) :=
  (U.2 _ (universalPoint w k)).choose.radical.under _

/-- The ideal of the complement is radical. -/
theorem isRadical_complementIdeal : (complementIdeal U).IsRadical :=
  (Ideal.radical_isRadical _).comap _

/-- The ideal of the complement at a point. -/
theorem map_complementIdeal {f : CoordinateRing w k →ₐ[k] A} {y : (braidStack w k).Points A}
    (h : mapPoint f (universalPoint w k) = y) : (complementIdeal U).map (aeval (entries y)) =
      (U.2 _ (universalPoint w k)).choose.radical.map f := by
  rw [← comp_toAlgHom h, ← Ideal.map_mapₐ]
  exact congrArg (Ideal.map f) (IsLocalization.map_under (Submonoid.powers (determinant w k)) _ _)

/-- A point lies in the open substack when the ideal of the complement becomes the unit ideal. -/
theorem mem_iff_map_complementIdeal_eq_top (y : (braidStack w k).Points A) :
    y ∈ U.1 A ↔ (complementIdeal U).map (aeval (entries y)) = ⊤ := by
  obtain ⟨f, hf, -⟩ := existsUnique_mapPoint y
  rw [map_complementIdeal U hf, ← hf, (U.2 _ (universalPoint w k)).choose_spec]
  refine ⟨fun h ↦ top_le_iff.1 (h.ge.trans (Ideal.map_mono Ideal.le_radical)), fun h ↦ ?_⟩
  exact Ideal.radical_eq_top.1 (top_le_iff.1 (h.ge.trans (Ideal.map_radical_le _)))

variable {U} {K : Type} [Field K] [Algebra k K]

/-- The ideal of the complement vanishes at the points of the complement. -/
theorem notMem_iff {y : (braidStack w k).Points K} :
    y ∉ U.1 K ↔ ∀ p ∈ complementIdeal U, aeval (entries y) p = 0 := by
  rw [mem_iff_map_complementIdeal_eq_top]
  refine ⟨fun h p hp ↦ ?_, fun h h' ↦ ?_⟩
  · exact (Ideal.mem_bot.1 ((Ideal.eq_bot_or_top _).resolve_right h ▸ Ideal.mem_map_of_mem _ hp))
  · refine top_ne_bot (α := Ideal K) (h'.symm.trans (eq_bot_iff.2 (Ideal.map_le_iff_le_comap.2 ?_)))
    exact h

/-- A polynomial that vanishes outside an open substack lies in the ideal of the complement. -/
theorem mem_complementIdeal {p : MvPolynomial (Place w) k}
    (h : ∀ (K : Type) [Field K] [Algebra k K] (y : (braidStack w k).Points K), y ∉ U.1 K →
      aeval (entries y) p = 0) : p ∈ complementIdeal U := by
  refine Ideal.mem_comap.2 ((Ideal.radical_eq_sInf _).ge (Ideal.mem_sInf.2 ?_))
  rintro Q ⟨hQ, hQ'⟩
  let f : CoordinateRing w k →ₐ[k] FractionRing (CoordinateRing w k ⧸ Q) :=
    (IsScalarTower.toAlgHom k (CoordinateRing w k ⧸ Q) _).comp (Ideal.Quotient.mkₐ k Q)
  have hf (x : CoordinateRing w k) : f x = 0 ↔ x ∈ Q := by
    refine (map_eq_zero_iff _ (IsFractionRing.injective (CoordinateRing w k ⧸ Q) _)).trans ?_
    exact Ideal.Quotient.eq_zero_iff_mem
  have h1 := h _ (mapPoint f (universalPoint w k)) ?_
  · rw [← comp_toAlgHom rfl] at h1
    exact (hf _).1 h1
  · rw [(U.2 _ (universalPoint w k)).choose_spec, (Ideal.map_eq_bot_iff_le_ker _).2]
    · exact bot_ne_top
    · exact fun x hx ↦ (hf x).2 (hQ hx)

/-- The ideal of the complement is homogeneous. -/
theorem weightedHomogeneousComponent_mem_complementIdeal {p : MvPolynomial (Place w) k}
    (hp : p ∈ complementIdeal U) (m : Fin (w.length + 1) × Fin n → ℤ) :
    weightedHomogeneousComponent placeWeight m p ∈ complementIdeal U := by
  refine mem_complementIdeal fun K _ _ y hy ↦ ?_
  -- the generic point of the torus
  let A := AddMonoidAlgebra K (Fin (w.length + 1) × Fin n → ℤ)
  let L := FractionRing A
  let T : Multiplicative (Fin (w.length + 1) × Fin n → ℤ) →* Lˣ :=
    (Units.map (algebraMap A L).toMonoidHom).comp (AddMonoidAlgebra.of K _).toHomUnits
  let t : (braidStack w k).Group L := fun j : Fin (w.length + 1) × Fin n ↦
    T (.ofAdd (Pi.single j 1))
  have ht (m) : (edgeCharacter m t : L) = algebraMap A L (.single m 1) := by
    have h1 : edgeCharacter m t = T (.ofAdd m) := by
      refine (Finset.prod_congr rfl fun j _ ↦ (map_zpow T _ _).symm).trans
        ((map_prod T _ _).symm.trans (congrArg T ?_))
      refine .trans ?_ (congrArg Multiplicative.ofAdd (?_ : ∑ j, m j • Pi.single j 1 = m))
      · simp_rw [← ofAdd_zsmul, ofAdd_sum]
      · ext j
        simp [Finset.sum_apply, Pi.single_apply]
    rw [h1]
    rfl
  let g : K →ₐ[k] L := (IsScalarTower.toAlgHom k A L).comp (IsScalarTower.toAlgHom k K A)
  have hy' : t • mapPoint g y ∉ U.1 L := fun h ↦ by
    have h1 := (U.1 L).smul_mem t⁻¹ h
    rw [inv_smul_smul] at h1
    refine notMem_iff.2 (fun p hp ↦ ?_) h1
    rw [aeval_entries_mapPoint, notMem_iff.1 hy p hp, map_zero]
  have h1 := notMem_iff.1 hy' p hp
  have h2 : aeval (entries (t • mapPoint g y)) p = algebraMap A L
      (∑ m ∈ (weightedHomogeneousComponent_finsupp (w := placeWeight) p).toFinset,
        .single m (aeval (entries y) (weightedHomogeneousComponent placeWeight m p))) := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent placeWeight p,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [aeval_entries_smul (weightedHomogeneousComponent_isWeightedHomogeneous ..), ht,
      aeval_entries_mapPoint]
    refine (map_mul (algebraMap A L) _ _).symm.trans (congrArg _ ?_)
    exact (AddMonoidAlgebra.single_mul_single ..).trans (by rw [add_zero, one_mul]; rfl)
  have h3 := (map_eq_zero_iff _ (IsFractionRing.injective A L)).1 (h2.symm.trans h1)
  by_cases hm : weightedHomogeneousComponent placeWeight m p = 0
  · rw [hm, map_zero]
  · have h4 := congr($(h3).coeff m)
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m] at h4
    · simpa using h4
    · intro m' _ h
      simp [h]
    · exact fun h ↦ absurd ((Set.Finite.mem_toFinset _).2 hm) h

end WebsterWilliamson.braidStack
