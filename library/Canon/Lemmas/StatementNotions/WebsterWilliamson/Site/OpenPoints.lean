import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RankOneStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints

/-!
# The points of an open substack

## Main results

* `WebsterWilliamson.QuotientStack.IsAtlas.exists_algHom`,
  `WebsterWilliamson.QuotientStack.IsAtlas.exists_point`: an open substack that is not contained in
  another one has a point outside it over a finite field.
-/

open CategoryTheory

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {T : Type} [CommRing T]
  [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F]

/-- If an open substack `V` is not contained in an open substack `U`, then `V` has a point outside
`U` with coordinates in a finite field. -/
theorem IsAtlas.exists_algHom (hx : IsAtlas x) {U V : OpenPart S} (h : ¬ V.1 ≤ U.1) :
    ∃ (e : T →ₐ[k] F) (r : ℕ), r ≠ 0 ∧ (∀ a, e a ^ Fintype.card k ^ r = e a) ∧
      mapPoint e x ∈ V.1 F ∧ mapPoint e x ∉ U.1 F := by
  obtain ⟨B, _, _, y, hV, hU⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B)
      (y : S.Points B), y ∈ V.1 B ∧ y ∉ U.1 B := by
    simpa [Pi.le_def, SetLike.le_def] using h
  obtain ⟨e, rfl⟩ := hx.2 B y
  obtain ⟨I, hI⟩ := U.2 T x
  obtain ⟨J, hJ⟩ := V.2 T x
  rw [hI] at hU
  rw [hJ] at hV
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hU
  obtain ⟨f, hf, hfm⟩ : ∃ f ∈ J, e f ∉ m := by
    by_contra! h
    exact hm.ne_top (top_le_iff.1 (hV ▸ Ideal.map_le_iff_le_comap.2 h))
  let A := Localization.Away (Ideal.Quotient.mk I f)
  have : Nontrivial A := by
    refine not_subsingleton_iff_nontrivial.1 fun h ↦ ?_
    obtain ⟨n, hn⟩ := (IsLocalization.subsingleton_iff (R := T ⧸ I) (S := A)
      (M := .powers (Ideal.Quotient.mk I f))).1 h
    refine hfm (hm.isPrime.mem_of_pow_mem n (hIm ?_))
    rw [← map_pow]
    exact Ideal.mem_map_of_mem e (Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow _ _ _).trans hn))
  have : Algebra.FiniteType (T ⧸ I) A :=
    IsLocalization.finiteType_of_monoid_fg (.powers (Ideal.Quotient.mk I f)) A
  have : Algebra.FiniteType k A := .trans (S := T ⧸ I) inferInstance inferInstance
  obtain ⟨e', r, hr, he'⟩ := exists_algHom_pow_eq k F A
  let g : T →ₐ[k] A := (IsScalarTower.toAlgHom k (T ⧸ I) A).comp (Ideal.Quotient.mkₐ k I)
  refine ⟨e'.comp g, r, hr, fun a ↦ he' (g a), ?_, ?_⟩
  · rw [hJ]
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) ?_
    exact (IsLocalization.Away.algebraMap_isUnit (S := A) (Ideal.Quotient.mk I f)).map e'
  · rw [hI]
    refine fun h ↦ bot_ne_top (α := Ideal F) (top_le_iff.1 (h ▸ Ideal.map_le_iff_le_comap.2 ?_))
    intro a ha
    change e' (algebraMap (T ⧸ I) A (Ideal.Quotient.mk I a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero, map_zero]

variable {F} in
/-- The image of a point of an atlas in the space. -/
theorem point_atlasPoint (hx : IsSmooth x) (e : T →ₐ[k] F) :
    (atlasPoint F hx e).point = mapPoint e x :=
  (mapPoint_comp (atlasPoint F hx e).value Algebra.TensorProduct.includeRight x).symm.trans
    (congrArg (mapPoint · x) (AlgHom.ext fun a ↦ (value_atlasPoint F hx e 1 a).trans (one_mul _)))

/-- If an open substack `V` is not contained in an open substack `U`, then `V` has a geometric point
outside `U` that is its own image under a power of the Frobenius map. -/
theorem IsAtlas.exists_point (hx : IsAtlas x) {U V : OpenPart S} (h : ¬ V.1 ≤ U.1) :
    ∃ (P : GeometricPoint S F) (r : ℕ), r ≠ 0 ∧
      Nonempty (frobeniusPoint^[r] P.toPoint ≅ P.toPoint) ∧ P.point ∈ V.1 F ∧ P.point ∉ U.1 F := by
  obtain ⟨e, r, hr, he, h⟩ := hx.exists_algHom F h
  refine ⟨atlasPoint F hx.1 e, r, hr, nonempty_iterate_atlasPoint_iso F hx.1 e he, ?_⟩
  rwa [point_atlasPoint]

end WebsterWilliamson.QuotientStack
