import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Atlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LociExact

/-!
# The affine line as a quotient stack

The affine line over a finite field is a quotient stack, for the trivial group. It has a chart of
every level.

## Main definitions and results

* `WebsterWilliamson.QuotientStack.baseLine`: the quotient stack.
* `WebsterWilliamson.QuotientStack.baseLine.coordinate`: its coordinate.
* `WebsterWilliamson.QuotientStack.baseLine.chart`: its charts.
* `WebsterWilliamson.QuotientStack.eq_of_apply_eq`: a locally constant function on an irreducible
  chart is determined by one value.
-/

open CategoryTheory Polynomial

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable (k : Type) [Field k]

/-- The affine line, as a quotient stack for the trivial group. -/
def baseLine : QuotientStack k :=
  mk ((Functor.const _).obj (GrpCat.of PUnit))
    { obj A := A
      map f := ↾f.hom }
    (fun A ↦
      { smul _ x := x
        one_smul _ := rfl
        mul_smul _ _ _ := rfl })
    fun _ _ _ ↦ rfl

namespace baseLine

/-- The coordinate of the affine line. -/
def coordinate : SemiInvariant (baseLine k) :=
  ⟨fun _ _ _ x ↦ x, fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ .refl _⟩

/-- The universal point of the affine line. -/
def point : (baseLine k).Points k[X] := (X : k[X])

theorem isAtlas_point : IsAtlas (point k) :=
  .of_existsUnique (fun B _ _ (y : B) ↦ ⟨aeval y, aeval_X y, fun _ h ↦
    Polynomial.algHom_ext (h.trans (aeval_X y).symm)⟩) fun _ _ _ _ _ _ ↦ ⟨PUnit.unit, rfl⟩

variable [Fintype k]

/-- The chart of a level. -/
def chart (m : ℕ) : Chart (baseLine k) k := (isAtlas_point k).1.chart k m

/-- The ring of a chart is the ring of polynomials. -/
def chartEquiv (m : ℕ) : (chart k m).ring ≃+* k[X] :=
  (Algebra.TensorProduct.lid k k[X]).toRingEquiv

instance (m : ℕ) : IsDomain (chart k m).ring := (chartEquiv k m).toMulEquiv.isDomain _

theorem chartEquiv_value (m : ℕ) :
    chartEquiv k m ((coordinate k).value (chart k m).point) = X :=
  (Algebra.TensorProduct.lid_tmul (A := k[X]) (1 : k) X).trans (one_smul k X)

theorem value_ne_zero (m : ℕ) : (coordinate k).value (chart k m).point ≠ 0 := fun h ↦
  X_ne_zero ((chartEquiv_value k m).symm.trans (by rw [h, map_zero]))

theorem not_isUnit_value (m : ℕ) : ¬ IsUnit ((coordinate k).value (chart k m).point) :=
  fun h ↦ not_isUnit_X (chartEquiv_value k m ▸ h.map (chartEquiv k m))

end baseLine

variable {k} [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

omit [Fintype k] [Algebra.IsAlgebraic k F] in
/-- A locally constant function on an irreducible chart is determined by one value. -/
theorem eq_of_apply_eq {p : Chart S F} [IsDomain p.ring] {X : Type*}
    {s t : LocallyConstant (p.locus ∅) X} (P : p.locus ∅) (h : s P = t P) : s = t := by
  have hp : p.locus ∅ = Set.univ := Set.eq_univ_of_forall fun _ _ h ↦ h.elim
  have : PreconnectedSpace (p.locus ∅) := Subtype.preconnectedSpace (hp ▸ isPreconnected_univ)
  refine LocallyConstant.ext fun Q ↦ ?_
  rw [s.apply_eq_of_preconnectedSpace Q P, t.apply_eq_of_preconnectedSpace Q P, h]

variable (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)

/-- A locally constant function on an irreducible chart is determined by its values where a function
vanishes that is not invertible. -/
theorem injective_restriction {p : Chart S F} [IsDomain p.ring] {c : SemiInvariant S}
    (hc : ¬ IsUnit (c.value p.point)) : Function.Injective (((locallyConstantFunctor F M θ).map
      (homOfLE (Set.empty_subset {c}))).hom.app (.op p)) := by
  intro s t h
  obtain ⟨I, hI, hcI⟩ := exists_max_ideal_of_mem_nonunits hc
  let P : p.locus {c} := ⟨⟨I, hI.isPrime⟩, by rintro _ rfl; exact hcI⟩
  exact eq_of_apply_eq ⟨P.1, fun _ h ↦ h.elim⟩
    (congrArg (fun f : LocallyConstant (p.locus {c}) _ ↦ f P) h)

/-- A locally constant function on an irreducible chart is determined by its restriction to an étale
neighbourhood. -/
theorem injective_map {p q : Chart S F} [IsDomain p.ring] [Nontrivial q.ring] {v : q ⟶ p}
    (hv : Chart.IsEtale v) :
    Function.Injective ((locallyConstantSheaf F M θ ∅).obj.map v.op) := by
  intro s t h
  obtain ⟨P⟩ := (inferInstance : Nonempty (PrimeSpectrum q.ring))
  let Q : q.locus ∅ := ⟨P, fun _ h ↦ h.elim⟩
  exact eq_of_apply_eq (Chart.locusMap ∅ v Q) ((hv.bijective_valueMap M θ).1
    (congrArg (fun f : LocallyConstant (q.locus ∅) _ ↦ f Q) h))

variable (F) in
/-- The constant section with the value one of the constant sheaf on a closed substack. -/
def constantOne (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] (Z : Set (SemiInvariant S)) (b : ℤ)
    (p : Chart S F) : (constantSheaf F ℓ Z b).obj.obj (.op p) :=
  LocallyConstant.const (p.locus Z)
    (Submodule.Quotient.mk 1 : ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level)

/-- The section with the value one on a chart of positive level does not vanish on an étale
neighbourhood of a point of the substack. -/
theorem map_constantOne_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {Z : Set (SemiInvariant S)}
    {b : ℤ} {p q : Chart S F} (hp : p.level ≠ 0) {f : q ⟶ p} (hf : Chart.IsEtale f)
    (hq : (q.locus Z).Nonempty) :
    (constantSheaf F ℓ Z b).obj.map f.op (constantOne F ℓ Z b p) ≠ 0 := by
  obtain ⟨Q, hQ⟩ := hq
  intro h
  have h' := (hf.bijective_valueMap _ _).1 ((congrArg (fun s : LocallyConstant (q.locus Z)
    (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ q.level) ↦ s ⟨Q, hQ⟩) h).trans (map_zero _).symm)
  have h₁ : (1 : ℤ_[ℓ]) ∈ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level :=
    (Submodule.Quotient.mk_eq_zero _).1 h'
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← isUnit_iff_dvd_one] at h₁
  exact PadicInt.prime_p.not_isUnit ((isUnit_pow_iff hp).1 h₁)

/-- If a function is not zero on an irreducible chart, then every étale neighbourhood of a point has
a point where the function does not vanish. -/
theorem exists_notMem_locus {p q : Chart S F} [IsDomain p.ring] {c : SemiInvariant S}
    (hc : c.value p.point ≠ 0) {f : q ⟶ p} (hf : Chart.IsEtale f) (Q : PrimeSpectrum q.ring) :
    ∃ T : PrimeSpectrum q.ring, T ∉ q.locus {c} := by
  obtain ⟨T, hT⟩ : ⊥ ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) :=
    (hf.isOpenMap_comap.isOpen_range).stableUnderGeneralization
      ((PrimeSpectrum.le_iff_specializes _ _).1 bot_le) ⟨Q, rfl⟩
  exact ⟨T, fun h ↦ hc (hT.le ((Chart.comap_mem_locus (f := f) {c}).2 h c rfl))⟩

/-- The sections of the constant sheaf on a closed substack vanish near the points outside it. -/
theorem exists_map_eq_zero_of_notMem {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {Z : Set (SemiInvariant S)} {b : ℤ} {p : Chart S F} {P : PrimeSpectrum p.ring}
    (hP : P ∉ p.locus Z) (v : (constantSheaf F ℓ Z b).obj.obj (.op p)) :
    ∃ (q : Chart S F) (f : q ⟶ p), Chart.IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        (constantSheaf F ℓ Z b).obj.map f.op v = 0 := by
  obtain ⟨c, hc, hcP⟩ : ∃ c ∈ Z, c.value p.point ∉ P.asIdeal := by simpa [Chart.locus] using hP
  let q := p.ofEtale (Localization.Away (c.value p.point))
  have hq : q.locus Z = ∅ := Set.eq_empty_of_forall_notMem fun Q hQ ↦ Q.2.ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hQ c hc) ((congrArg IsUnit (c.map_value
      (p.ofEtaleMap (Localization.Away (c.value p.point))).algHom p.point)).mp
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (c.value p.point))
          (c.value p.point))))
  refine ⟨q, p.ofEtaleMap _, p.isEtale_ofEtaleMap _, ?_, ?_⟩
  · exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (c.value p.point))
      (c.value p.point)).ge hcP
  · exact LocallyConstant.ext fun Q ↦ (hq.le Q.2).elim

end WebsterWilliamson.QuotientStack
