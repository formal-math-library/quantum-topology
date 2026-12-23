import Canon.Lemmas.LanglandsTheory.ChartDetect.Algebra
import Canon.Lemmas.MainEquivalence.Zeros.OrderedZeros
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.DistinctPoints
import Canon.MainEquivalence.FramedPoint

/-!
# Zeros whose graphs do not meet

A section of a line on `X × S` has its zeros with multiplicities. If `S` is the spectrum of a
domain, then after an extension of this domain the zeros are points of `X`, and the graphs of
different zeros do not meet.

## Main results

* `MainEquivalence.SectionOfLine.HasZeros.fibres`: zeros with multiplicities.
* `MainEquivalence.SectionOfLine.exists_hasZeros_of_isDomain`: zeros after an extension.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u}

/-- Zeros with multiplicities. -/
theorem SectionOfLine.HasZeros.fibres [CommRing k] {X S : Over (Spec (CommRingCat.of k))}
    {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {s : SectionOfLine L} {ι : Type*} [Fintype ι]
    {x : ι → (S ⟶ X)} (h : s.HasZeros x) {J : Type*} [Fintype J] {q : ι → J} {y : J → (S ⟶ X)}
    (hq : ∀ i, x i = y (q i)) :
    s.HasZeros fun i : Σ j, Fin (Nat.card {i // q i = j}) => y i.1 := by
  let e : (Σ j, Fin (Nat.card {i // q i = j})) ≃ ι :=
    (Equiv.sigmaCongrRight fun j => (Finite.equivFin {i // q i = j}).symm).trans
      (Equiv.sigmaFiberEquiv q)
  have he (i : Σ j, Fin (Nat.card {i // q i = j})) : x (e i) = y i.1 :=
    (hq _).trans (congrArg y ((Finite.equivFin _).symm i.2).2)
  refine Eq.trans (congrArg (fun I : Scheme.IdealSheafData _ => I.comap L.proj.left) ?_) h
  exact Fintype.prod_equiv e _ _ fun i => by simp only [he]

variable [Field k]

/-- A finite map to the spectrum of a domain has a section over an extension of the domain if it
has a point over the generic point. -/
theorem exists_lift_of_isFinite {S K : CommAlgCat.{u} k} [Algebra.FiniteType k S]
    [IsDomain K] {T : Over (Spec (CommRingCat.of k))} {p : T ⟶ (algSpec (.of k)).obj (op S)}
    [IsFinite p.left] {γ : S ⟶ K} (hγ : Function.Injective γ.hom)
    {z : (algSpec (.of k)).obj (op K) ⟶ T} (hz : z ≫ p = (algSpec (.of k)).map γ.op) :
    ∃ (A : CommAlgCat.{u} k) (f : S ⟶ A) (t : (algSpec (.of k)).obj (op A) ⟶ T),
      Algebra.FiniteType k A ∧ IsDomain A ∧ Function.Injective f.hom ∧
        t ≫ p = (algSpec (.of k)).map f.op := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
  have : IsAffine ((algSpec (.of k)).obj (op S)).left := inferInstanceAs (IsAffine (Spec (.of S)))
  have := isAffine_of_isAffineHom p.left
  obtain ⟨⟨B⟩, ⟨e⟩⟩ := essImage_algSpec.2 this
  obtain ⟨g, hg⟩ := (algSpec (.of k)).map_surjective (e.hom ≫ p)
  obtain ⟨w, hw⟩ := (algSpec (.of k)).map_surjective (z ≫ e.inv)
  have hB : g.unop.hom.toRingHom.Finite := by
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    have : IsFinite (e.hom ≫ p).left := inferInstanceAs (IsFinite (e.hom.left ≫ p.left))
    rw [← hg] at this
    exact (IsFinite.SpecMap_iff (CommRingCat.ofHom g.unop.hom.toRingHom)).1 this
  have hgw : g.unop ≫ w.unop = γ := by
    refine Quiver.Hom.op_inj ((algSpec (.of k)).map_injective ?_)
    rw [op_comp, Functor.map_comp]
    exact (congrArg₂ (· ≫ ·) hw hg).trans (by simp [hz])
  let A : CommAlgCat.{u} k := .of k w.unop.hom.range
  let f : S ⟶ A := g.unop ≫ CommAlgCat.ofHom w.unop.hom.rangeRestrict
  refine ⟨A, f, (algSpec (.of k)).map (CommAlgCat.ofHom w.unop.hom.rangeRestrict).op ≫ e.hom,
    ?_, inferInstanceAs (IsDomain w.unop.hom.range), fun a b h => hγ ?_, ?_⟩
  · have : Algebra.FiniteType k B := RingHom.finiteType_algebraMap.1 <|
      g.unop.hom.comp_algebraMap ▸ hB.finiteType.comp (RingHom.finiteType_algebraMap.2 ‹_›)
    exact .of_surjective w.unop.hom.rangeRestrict w.unop.hom.rangeRestrict_surjective
  · rw [← hgw]
    exact congrArg Subtype.val h
  · rw [Category.assoc, ← hg, ← Functor.map_comp]
    rfl

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Over an extension of a domain the graphs of different points do not meet. -/
theorem exists_areApart_of_isDomain {A : CommAlgCat.{u} k} [Algebra.FiniteType k A]
    [IsDomain A] {J : Type u} [Finite J] {y : J → (testScheme A ⟶ X)}
    (hy : Function.Injective y) :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B), Algebra.Smooth k B ∧ IsDomain B ∧
      Function.Injective f.hom ∧ AreApart fun j => testHom f ≫ y j := by
  classical
  have := Fintype.ofFinite J
  have h (i j : J) : ∃ a : A, a ≠ 0 ∧ (i ≠ j → ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      _root_.IsReduced B → IsUnit (f.hom a) →
        LiesOffGraphs (fun _ : PUnit.{1} => (testHom f ≫ y i).left) (𝟙 _)
          (testHom f ≫ y j).left) := by
    by_cases hij : i = j
    · exact ⟨1, one_ne_zero, fun h => (h hij).elim⟩
    · exact (SatakeTheory.exists_liesOffGraphs_of_ne (hy.ne hij)).imp fun a h => ⟨h.1, fun _ => h.2⟩
  choose a ha h using h
  obtain ⟨g, hg, hg'⟩ := LanglandsTheory.exists_ne_zero_and_smooth_away (k := k) A
  let b : A := ∏ i, ∏ j, a i j
  have hb : g * b ≠ 0 := mul_ne_zero hg <|
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ha i j
  have hle : Submonoid.powers (g * b) ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hb
  let f : A ⟶ .of k (Localization.Away (g * b)) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away (g * b)))
  have : IsDomain (Localization.Away (g * b)) := IsLocalization.isDomain_localization hle
  refine ⟨_, f, hg' b, this, IsLocalization.injective _ hle, fun i j hij => ?_⟩
  refine h i j hij _ f inferInstance (isUnit_of_dvd_unit ?_
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g * b)) (g * b)))
  exact map_dvd (algebraMap A _) <| ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, a i j) (Finset.mem_univ i))).trans (dvd_mul_left _ _)

/-- After an extension of a domain a section has zeros, and the graphs of different zeros do not
meet. -/
theorem SectionOfLine.exists_hasZeros_of_isDomain [IsAlgClosed k] {S : CommAlgCat.{u} k}
    [Algebra.FiniteType k S] [IsDomain S]
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} (s : SectionOfLine L)
    {ι : Type*} [Fintype ι]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶
        (algSpec (CommRingCat.of k)).obj (op S)),
        ∃ x : ι → (_ ⟶ X), (s.pullback (X ◁ y)).HasZeros x) :
    ∃ (S' : CommAlgCat.{u} k) (f : S ⟶ S') (J : Type u) (_ : Fintype J) (q : ι → J)
      (y : J → (testScheme S' ⟶ X)), Algebra.Smooth k S' ∧ IsDomain S' ∧
        Function.Injective f.hom ∧ Function.Surjective q ∧ AreApart y ∧
          (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros fun i => y (q i) := by
  obtain ⟨T, p, x, _, hp, hx, -, -, -, -, ht⟩ := s.exists_orderedZeros h
  let K := AlgebraicClosure (FractionRing S)
  let γ : S ⟶ .of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S K)
  obtain ⟨z, hz, -⟩ := ht K ((algSpec (.of k)).map γ.op)
  obtain ⟨A, f, t, _, _, hf, hft⟩ :=
    exists_lift_of_isFinite ((algebraMap (FractionRing S) K).injective.comp
      (IsFractionRing.injective S (FractionRing S))) hz
  let e : Set.range (fun i => t ≫ x i) ≃ ULift.{u} (Fin _) :=
    (Finite.equivFin _).trans Equiv.ulift.symm
  obtain ⟨B, g, _, _, hg, hB⟩ := exists_areApart_of_isDomain (y := fun j => (e.symm j).1)
    (Subtype.val_injective.comp e.symm.injective)
  refine ⟨B, f ≫ g, _, inferInstance, fun i => e ⟨_, i, rfl⟩, _, ‹_›, ‹_›, hg.comp hf, fun j => ?_,
    hB, ?_⟩
  · obtain ⟨i, hi⟩ := (e.symm j).2
    exact ⟨i, (e.symm_apply_eq.1 (Subtype.ext hi.symm)).symm⟩
  · obtain ⟨I, -, hI⟩ := s.exists_ideal
    have h₁ (i : ι) : (testHom g ≫ t) ≫ x i = testHom g ≫ (e.symm (e ⟨_, i, rfl⟩)).1 := by
      rw [Equiv.symm_apply_apply, Category.assoc]
    have h₂ : (testHom g ≫ t) ≫ p = (algSpec (.of k)).map (f ≫ g).op := by
      rw [Category.assoc, hft]
      exact ((algSpec (.of k)).map_comp _ _).symm
    rw [hasZeros_pullback_iff hI] at hx ⊢
    rw [← funext h₁, ← h₂, MonoidalCategory.whiskerLeft_comp, Over.comp_left,
      Scheme.IdealSheafData.comap_comp, hx]
    exact comap_graphsIdeal _ x

end MainEquivalence

end
