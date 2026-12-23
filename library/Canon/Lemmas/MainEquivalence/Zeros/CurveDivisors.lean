import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Order

/-!
# The zeros of a section of a line bundle on a curve

Let `E` be a line bundle of degree `m` on a smooth projective curve over an algebraically closed
field. In the local frames of `E` a nonzero global section generates the product of the ideals of
`m` closed points.

## Main results

* `MainEquivalence.mem_ideal_ker_pointOfClosedPoint`: the ideal of a closed point.
* `MainEquivalence.exists_prod_ker_eq_span`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.CurveBridge
  TopologicalSpace Opposite

/-- Functions of finite support with values in the natural numbers count finite families. -/
theorem Finsupp.exists_card_fiber_eq {α : Type*} [DecidableEq α] (n : α →₀ ℕ) {m : ℕ}
    (h : (n.sum fun _ e => e) = m) :
    ∃ x : Fin m → α, ∀ a, (Finset.univ.filter fun i => x i = a).card = n a := by
  let v : List.Vector α m := ⟨(toMultiset n).toList, by
    rw [Multiset.length_toList, card_toMultiset, ← h]
    rfl⟩
  refine ⟨v.get, fun a => (Fin.card_filter_univ_eq_vector_get_eq_count a v).trans ?_⟩
  rw [← count_toMultiset]
  exact (Multiset.coe_count _ _).symm.trans (congrArg (Multiset.count a) (Multiset.coe_toList _))

/-- Ideals of functions on an affine open are determined by the ideals in the local rings. -/
theorem AlgebraicGeometry.IsAffineOpen.eq_of_map_germ {Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsAffineOpen U) {I J : Ideal Γ(Y, U)}
    (h : ∀ z (hz : z ∈ U), I.map (Y.presheaf.germ U z hz).hom =
      J.map (Y.presheaf.germ U z hz).hom) : I = J :=
  Ideal.eq_of_localization_maximal fun P hP => by
    let y : PrimeSpectrum Γ(Y, U) := ⟨P, hP.isPrime⟩
    have hy : hU.fromSpec y ∈ U := hU.range_fromSpec.le ⟨y, rfl⟩
    let := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨_, hy⟩ : U)
    have : IsLocalization P.primeCompl (Y.presheaf.stalk (hU.fromSpec y)) :=
      hU.isLocalization_stalk' y hy
    let e := IsLocalization.algEquiv P.primeCompl (Y.presheaf.stalk (hU.fromSpec y))
      (Localization.AtPrime P)
    have he : algebraMap Γ(Y, U) (Localization.AtPrime P) = e.toAlgHom.toRingHom.comp
      (algebraMap Γ(Y, U) (Y.presheaf.stalk (hU.fromSpec y))) :=
      RingHom.ext fun a => (e.commutes a).symm
    rw [he, ← Ideal.map_map, ← Ideal.map_map]
    exact congrArg (Ideal.map _) (h _ hy)

namespace MainEquivalence

variable {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K))
  [IsSmoothProjectiveCurve f]

/-- The ideal of a closed point: the functions that are not invertible there. -/
theorem mem_ideal_ker_pointOfClosedPoint (x : closedPoints Y) (U : Y.affineOpens) (a : Γ(Y, U.1)) :
    a ∈ (pointOfClosedPoint f x.1 x.2).ker.ideal U ↔ x.1 ∉ Y.basicOpen a := by
  have : IsClosedImmersion (pointOfClosedPoint f x.1 x.2) :=
    isClosedImmersion_of_comp_eq_id _ _ (pointOfClosedPoint_comp f x.1 x.2)
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
  have h (y : Spec (.of K)) : y ∈ pointOfClosedPoint f x.1 x.2 ⁻¹ᵁ Y.basicOpen a ↔
      x.1 ∈ Y.basicOpen a :=
    Iff.of_eq (congrArg (· ∈ Y.basicOpen a) (pointOfClosedPoint_apply f x.1 x.2 y))
  exact ⟨fun h₀ hx => h₀.le ((h (IsLocalRing.closedPoint K)).2 hx),
    fun hx => eq_bot_iff.2 fun y hy => hx ((h y).1 hy)⟩

/-- The ideal of a closed point in the local ring there. -/
theorem map_germ_ideal_ker_self (x : closedPoints Y) (U : Y.affineOpens) (hx : x.1 ∈ U.1) :
    ((pointOfClosedPoint f x.1 x.2).ker.ideal U).map (Y.presheaf.germ U.1 x hx).hom =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk x.1) := by
  let := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x.1, hx⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨x.1, hx⟩
  refine Eq.trans (congrArg (Ideal.map _) (Ideal.ext fun a => ?_)) (IsLocalization.map_under
    (U.2.primeIdealOf ⟨x.1, hx⟩).asIdeal.primeCompl (Y.presheaf.stalk x.1) _)
  rw [mem_ideal_ker_pointOfClosedPoint, Scheme.mem_basicOpen _ _ _ hx]
  rfl

/-- The ideal of a closed point in the local rings at other points. -/
theorem map_germ_ideal_ker_of_ne (x : closedPoints Y) (U : Y.affineOpens) {z : Y} (hz : z ∈ U.1)
    (h : x.1 ≠ z) :
    ((pointOfClosedPoint f x.1 x.2).ker.ideal U).map (Y.presheaf.germ U.1 z hz).hom = ⊤ := by
  obtain ⟨a, ha, hza⟩ := U.2.exists_basicOpen_le (V := ⟨{x.1}ᶜ, x.2.isOpen_compl⟩)
    ⟨z, fun h' => h h'.symm⟩ hz
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
    ((mem_ideal_ker_pointOfClosedPoint f x U a).2 fun hx => ha hx rfl))
    ((Scheme.mem_basicOpen _ _ _ hz).1 hza)

include f in
/-- The order of a function at a point of a curve. -/
theorem exists_span_germ_eq_pow [IsIntegral Y] [IsLocallyNoetherian Y] {U : Y.Opens} [Nonempty U]
    {a : Γ(Y, U)} (ha : a ≠ 0) {z : Y} (hz : z ∈ U) : ∃ n : ℕ,
      Ideal.span {Y.presheaf.germ U z hz a} = IsLocalRing.maximalIdeal (Y.presheaf.stalk z) ^ n ∧
        Scheme.ord (Y.germToFunctionField U a) z = n := by
  let b := Y.presheaf.germ U z hz a
  have hb : b ≠ 0 := (map_ne_zero_iff _ (germ_injective_of_isIntegral Y _ hz)).2 ha
  rcases eq_genericPoint_or_isClosed f z with rfl | h
  · obtain ⟨c, hc⟩ := (Field.toIsField Y.functionField).mul_inv_cancel hb
    refine ⟨0, ?_, ord_genericPoint _⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.span_singleton_eq_top.2 (.of_mul_eq_one c hc)
  · have := isDiscreteValuationRing_stalk f h
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk z)
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hϖ
    refine ⟨n, ?_, ?_⟩
    · rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.span_singleton_eq_span_singleton.2 hn
    · obtain ⟨u, hu⟩ := hn.symm
      rw [← Scheme.algebraMap_germ_eq_germToFunctionField Y hz, Scheme.ord_eq_iff
        (coheight_eq_one f ⟨z, h⟩) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb)]
      change Ring.ordFrac _ (algebraMap _ Y.functionField b) = _
      rw [← hu, map_mul, map_mul, Ring.ordFrac_of_isUnit u.isUnit, mul_one, map_pow, map_pow,
        Ring.ordFrac_irreducible hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
      rfl

/-- **A nonzero section of a line bundle of degree `m` has `m` zeros.** -/
theorem exists_prod_ker_eq_span {E : Y.Modules} {m : ℕ} (hE : E.HasLineDegree f m) {σ : Γ(E, ⊤)}
    (hσ : σ ≠ 0) : ∃ x : Fin m → closedPoints Y, ∀ (U : Y.affineOpens) (t : Γ(E, U.1))
      (a : Γ(Y, U.1)), E.IsTrivializingSection t → E.presheaf.map (homOfLE le_top).op σ = a • t →
        (∏ i, (pointOfClosedPoint f (x i).1 (x i).2).ker).ideal U = Ideal.span {a} := by
  classical
  obtain ⟨_, _, hL, hd⟩ := hE
  have key (U : Y.Opens) (t : Γ(E, U)) (a : Γ(Y, U)) (ht : E.IsTrivializingSection t)
      (ha : E.presheaf.map (homOfLE le_top).op σ = a • t) {z : Y} (hz : z ∈ U) : ∃ n : ℕ,
        Ideal.span {Y.presheaf.germ U z hz a} = IsLocalRing.maximalIdeal (Y.presheaf.stalk z) ^ n ∧
          E.orderAt σ z = n := by
    have : Nonempty U := ⟨⟨z, hz⟩⟩
    have ha₀ : a ≠ 0 := by
      rintro rfl
      exact hL.map_ne_zero le_top hσ (ha.trans (zero_smul _ _))
    obtain ⟨n, h₁, h₂⟩ := exists_span_germ_eq_pow f ha₀ hz
    exact ⟨n, h₁, Scheme.Modules.orderAt_eq E
      ⟨U, t, hz, ht, U, le_top, le_rfl, inferInstance, a, ha₀, ha.trans (by simp), h₂⟩⟩
  have chart (z : Y) : ∃ (U : Y.affineOpens) (t : Γ(E, U.1)) (a : Γ(Y, U.1)), z ∈ U.1 ∧
      E.IsTrivializingSection t ∧ E.presheaf.map (homOfLE le_top).op σ = a • t := by
    obtain ⟨V, -, hzV, t, ht⟩ := hL.exists_isTrivializingSection (U := ⊤) (x := z) trivial
    obtain ⟨U, hU, hzU, hUV⟩ := exists_isAffineOpen_mem_and_subset hzV
    obtain ⟨a, ha⟩ := (ht U hUV).2 (E.presheaf.map (homOfLE le_top).op σ)
    exact ⟨⟨U, hU⟩, _, a, hzU, Scheme.Modules.IsGenerator.res ht hUV, ha.symm⟩
  let n (z : Y) : ℕ := (E.orderAt σ z).toNat
  have hn (z : Y) : E.orderAt σ z = n z := by
    obtain ⟨U, t, a, hz, ht, ha⟩ := chart z
    obtain ⟨j, -, hj⟩ := key U.1 t a ht ha hz
    exact (Int.toNat_of_nonneg (hj ▸ Int.natCast_nonneg j)).symm
  obtain ⟨W, hW, hnW⟩ : ∃ W : Y.Opens, (W : Set Y).Nonempty ∧ ∀ z ∈ W, n z = 0 := by
    obtain ⟨U, t, a, hz, ht, ha⟩ := chart (genericPoint Y)
    refine ⟨Y.basicOpen a, Set.nonempty_iff_ne_empty.2 fun h => ?_, fun z hza => ?_⟩
    · have : Nonempty U.1 := ⟨⟨_, hz⟩⟩
      rw [(basicOpen_eq_bot_iff a).1 (Opens.ext h), zero_smul] at ha
      exact hL.map_ne_zero le_top hσ ha
    · obtain ⟨j, hj, hj'⟩ := key U.1 t a ht ha (Y.basicOpen_le a hza)
      rw [Ideal.span_singleton_eq_top.2 ((Scheme.mem_basicOpen Y a z _).1 hza)] at hj
      rw [hn, Nat.cast_inj] at hj'
      by_contra h₀
      exact (IsLocalRing.maximalIdeal.isMaximal (Y.presheaf.stalk z)).ne_top
        (top_le_iff.1 (hj.le.trans (Ideal.pow_le_self (hj' ▸ h₀))))
  have hfin : n.support.Finite := (finite_compl_of_nonempty f W hW).subset fun z hz =>
    ⟨trivial, fun hzW => hz (hnW z hzW)⟩
  have hcl (z : Y) (hz : n z ≠ 0) : IsClosed {z} := by
    refine (eq_genericPoint_or_isClosed f z).resolve_left fun h => hz (hnW z ?_)
    rw [h]
    exact ((genericPoint_spec Y).mem_open_set_iff W.2).2 (by simpa using hW)
  have hsum : ((Finsupp.ofSupportFinite n hfin).sum fun _ e => e) = m := by
    rw [Finsupp.sum, ← Nat.cast_inj (R := ℤ), Nat.cast_sum, ← hd ⊤ σ hσ,
      Scheme.Modules.sectionDegree, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [hn, residueDegree_eq_one f ⟨z, hcl z (by simpa using hz)⟩, Nat.cast_one, mul_one]
      rfl
    · intro z hz
      have : n z ≠ 0 := fun h => hz (by simp [hn, h])
      simpa using this
  obtain ⟨x, hx⟩ := Finsupp.exists_card_fiber_eq _ hsum
  have hx' (i : Fin m) : n (x i) ≠ 0 := fun h =>
    Finset.notMem_empty i (Finset.card_eq_zero.1 ((hx (x i)).trans h) ▸ by simp)
  refine ⟨fun i => ⟨x i, hcl _ (hx' i)⟩, fun U t a ht ha => U.2.eq_of_map_germ fun z hz => ?_⟩
  let F : Y.IdealSheafData →* Ideal (Y.presheaf.stalk z) :=
    { toFun I := (I.ideal U).map (Y.presheaf.germ U.1 z hz).hom
      map_one' := (Ideal.map_top _).trans Ideal.one_eq_top.symm
      map_mul' _ _ := Ideal.map_mul _ _ _ }
  obtain ⟨j, hj, hj'⟩ := key U.1 t a ht ha hz
  have hF (i : Fin m) : F (pointOfClosedPoint f (x i) (hcl _ (hx' i))).ker =
      if x i = z then IsLocalRing.maximalIdeal (Y.presheaf.stalk z) else 1 := by
    split_ifs with h
    · subst h
      exact map_germ_ideal_ker_self f ⟨x i, hcl _ (hx' i)⟩ U hz
    · exact (map_germ_ideal_ker_of_ne f ⟨x i, hcl _ (hx' i)⟩ U hz h).trans Ideal.one_eq_top.symm
  refine (map_prod F _ _).trans ?_
  rw [Finset.prod_congr rfl fun i _ => hF i, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, hx, Ideal.map_span, Set.image_singleton]
  refine Eq.trans ?_ hj.symm
  rw [Nat.cast_inj.1 (hj'.symm.trans (hn z))]
  rfl

end MainEquivalence
