import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.LineSumClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionMaps

/-!
# The constant sheaf on the zero section of a sum of line bundles

The restriction of locally constant functions to a smaller closed substack is the quotient by the
functions that vanish off its complement. An example is the zero section of a sum of line bundles.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.coordinate χ i`: the coordinates.

## Main results

* `WebsterWilliamson.IsOpenQuotient.exists_iso`: the quotient is unique.
* `WebsterWilliamson.QuotientStack.lineSum.isOpenQuotient_constantRestriction`: the zero section.
-/

universe w v u

open CategoryTheory Limits Abelian Opposite

noncomputable section

namespace WebsterWilliamson

namespace IsOpenQuotient

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  {P : ObjectProperty C} {hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P Y → P X} {X Y Z : Sheaf J (ModuleCat.{w} R)}
  [HasSheafify J (ModuleCat.{w} R)] {s : X ⟶ Y} {t : X ⟶ Z}

theorem kernel_ι_comp (hs : IsOpenQuotient hP s) (ht : IsOpenQuotient hP t) :
    kernel.ι s ≫ t = 0 := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ ?_)))
  refine (ht.app_eq_zero_iff (q := q.unop) ((kernel.ι s).hom.app q x)).2
    ((hs.app_eq_zero_iff _).1 ?_)
  exact ConcreteCategory.congr_hom (congr(($(kernel.condition s)).hom.app q)) x

/-- The quotient is unique. -/
theorem exists_iso (hs : IsOpenQuotient hP s) (ht : IsOpenQuotient hP t) :
    ∃ e : Y ≅ Z, s ≫ e.hom = t := by
  have := hs.epi
  have := ht.epi
  let f := epiDesc s t (hs.kernel_ι_comp ht)
  let g := epiDesc t s (ht.kernel_ι_comp hs)
  have hf : s ≫ f = t := comp_epiDesc ..
  have hg : t ≫ g = s := comp_epiDesc ..
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · rw [← cancel_epi s, reassoc_of% hf, hg, Category.comp_id]
  · rw [← cancel_epi t, reassoc_of% hg, hf, Category.comp_id]

end IsOpenQuotient

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R)
  (θ : Aut M) {Z Z' : Set (SemiInvariant S)} (h : Z ⊆ Z') {P : ObjectProperty (Chart S F)}
  {hP : ∀ ⦃p q : Chart S F⦄, (p ⟶ q) → P q → P p}

/-- The restriction of locally constant functions to a smaller closed substack is the quotient by
the functions that vanish off its complement. -/
theorem isOpenQuotient_locallyConstantRestriction
    (h₁ : ∀ (q : Chart S F) (Q : PrimeSpectrum q.ring), P q → Q ∉ q.locus Z')
    (h₂ : ∀ (q : Chart S F) (Q : PrimeSpectrum q.ring), Q ∉ q.locus Z' → ∃ (q' : Chart S F)
      (f : q' ⟶ q), P q' ∧ Chart.IsEtale f ∧
        Q ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom)) :
    IsOpenQuotient hP (locallyConstantRestriction (F := F) M θ h) where
  epi := epi_locallyConstantFunctor_map M θ (homOfLE h)
  app_eq_zero_iff {q} x := by
    let x' : LocallyConstant (q.locus Z) (M.obj (op q.level)) := x
    have hx : (locallyConstantRestriction (F := F) M θ h).hom.app (op q) x = 0 ↔
        ∀ Q (hQ : Q ∈ q.locus Z'), x' ⟨Q, fun c hc ↦ hQ c (h hc)⟩ = 0 :=
      ⟨fun h Q hQ ↦ DFunLike.congr_fun (F := LocallyConstant (q.locus Z') (M.obj (op q.level)))
        h ⟨Q, hQ⟩, fun h ↦ LocallyConstant.ext fun Q ↦ h Q.1 Q.2⟩
    refine hx.trans ⟨fun hx Q ↦ ?_, fun hx Q hQ ↦ ?_⟩
    · by_cases hQ : Q ∈ q.locus Z'
      · obtain ⟨q', f, hf, hQ, h⟩ := exists_map_eq_const M θ x' fun _ ↦ hx Q hQ
        exact ⟨q', f, .inr (h.trans (by rw [map_zero]; rfl)), hf, hQ⟩
      · obtain ⟨q', f, hq, hf⟩ := h₂ q Q hQ
        exact ⟨q', f, .inl hq, hf⟩
    · obtain ⟨q', f, hq | hq, hf, Q, rfl⟩ := hx Q
      · exact (h₁ q' Q hq ((Chart.comap_mem_locus Z').1 hQ)).elim
      · refine (map_eq_zero_iff _ (hf.bijective_valueMap M θ).1).1 ?_
        exact DFunLike.congr_fun (F := LocallyConstant (q'.locus Z) (M.obj (op q'.level))) hq
          ⟨Q, (Chart.comap_mem_locus Z).1 fun c hc ↦ hQ c (h hc)⟩

open Charts Chart

section Coordinate

variable {k : Type} [CommRing k] {S : QuotientStack k} {ι : Type} (χ : ι → Character S)

/-- A coordinate of a sum of line bundles, as a semi-invariant function. -/
def lineSum.coordinate (i : ι) : SemiInvariant (lineSum χ) :=
  ⟨fun A _ _ x ↦ (x.2 : ι → A) i, fun _ _ _ _ _ _ _ _ ↦ rfl, fun A _ _ g _ ↦
    associated_unit_mul_left _ _ ((χ i).value A g).isUnit⟩

end Coordinate

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

namespace lineSum

variable {n : ℕ} (χ : Fin n → Character S)

/-- The restriction of the constant sheaf to the zero section is the quotient by the functions that
vanish on it. -/
theorem isOpenQuotient_constantRestriction (b : ℤ) :
    IsOpenQuotient (nonzeroCharts_of_hom (F := F) (χ := χ))
      (constantRestriction F ℓ (Set.empty_subset (Set.range (coordinate χ))) b) := by
  refine isOpenQuotient_locallyConstantRestriction _ _ _ (fun q Q ⟨w, hw⟩ hQ ↦ ?_) fun q Q hQ ↦ ?_
  · refine Q.2.ne_top ((Ideal.eq_top_iff_one _).2 (hw ▸ ?_))
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hQ _ ⟨i, rfl⟩)
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ : ∃ c ∈ Set.range (coordinate χ), c.value q.point ∉ Q.asIdeal := by
      simpa [locus] using hQ
    obtain ⟨q', f, hf, hQ, hU⟩ := exists_isEtale_of_isOpen
      (PrimeSpectrum.basicOpen ((coordinate χ i).value q.point)).isOpen hi
    refine ⟨q', f, ?_, hf, hQ⟩
    obtain ⟨u, hu⟩ : IsUnit ((coordinate χ i).value q'.point) := by
      refine (associated_value (coordinate χ i) f).isUnit ?_
      by_contra h
      obtain ⟨I, hI, h⟩ := exists_max_ideal_of_mem_nonunits h
      exact hU ⟨⟨I, hI.isPrime⟩, rfl⟩ h
    refine ⟨Pi.single i u⁻¹.1, ?_⟩
    rw [single_dotProduct]
    exact (congrArg _ hu.symm).trans u.inv_mul

end lineSum

end QuotientStack

end WebsterWilliamson
