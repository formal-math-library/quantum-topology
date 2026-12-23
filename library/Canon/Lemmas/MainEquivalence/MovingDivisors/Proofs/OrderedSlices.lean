import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FiniteSlices
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.Modifications
import Canon.Lemmas.MainEquivalence.Zeros.LiftingCriterion
import Canon.Lemmas.MainEquivalence.Zeros.OrderedZeros
import Canon.Lemmas.MainEquivalence.Zeros.SmoothZeros
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.TargetAdjointable

/-!
# Families of bundles over which the zeros of a section are ordered

Let `s` be a section of a line over a family `S` with finitely many zeros on the geometric fibres.
A bundle over an algebra over `S` comes from one over a reduced algebra of finite type, and over a
finite cover of that algebra the zeros of `s` are the graphs of points of the curve. So a morphism
to the bundles over `S` has a universally left adjointable de Rham map if its slices at bundles with
ordered zeros do.

## Main results

* `MainEquivalence.SectionOfLine.HasDegree.exists_finite_cover`: the zeros are ordered over finite
  covers.
* `MainEquivalence.exists_bundleOverBase`: bundles over algebras over the base descend.
* `MainEquivalence.SectionOfLine.HasDegree.isUniversallyLeftAdjointable_of_ordered`: the reduction
  to ordered zeros.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

/-- Maps of algebras that reach all geometric points are onto on spectra. -/
theorem surjective_comap_of_geometricPoints {k A B : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (z : A →ₐ[k] K),
      ∃ t : B →ₐ[k] K, t.comp φ = z) : Function.Surjective (PrimeSpectrum.comap φ.toRingHom) := by
  intro P
  obtain ⟨t, ht⟩ := h (AlgebraicClosure P.asIdeal.ResidueField)
    (IsScalarTower.toAlgHom k A (AlgebraicClosure P.asIdeal.ResidueField))
  refine ⟨⟨RingHom.ker t, RingHom.ker_isPrime t⟩, PrimeSpectrum.ext (Ideal.ext fun x => ?_)⟩
  have h₁ : t (φ x) = algebraMap P.asIdeal.ResidueField (AlgebraicClosure P.asIdeal.ResidueField)
      (algebraMap A P.asIdeal.ResidueField x) :=
    (AlgHom.congr_fun ht x).trans
      (IsScalarTower.algebraMap_apply A P.asIdeal.ResidueField _ x)
  have h₂ : t (φ x) = 0 ↔ x ∈ P.asIdeal := by
    rw [h₁, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  exact h₂

/-- **Reduced finite covers of affine families**, from finite maps that reach all geometric
points. -/
theorem exists_reduced_finite_cover {k : Type u} [Field k] {A : CommAlgCat.{u} k}
    {T : Over (Spec (CommRingCat.of k))} (p : T ⟶ (algSpec (.of k)).obj (op A)) [IsFinite p.left]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (z : (algSpec (.of k)).obj (op (.of k K)) ⟶ (algSpec (.of k)).obj (op A)),
        ∃ t : (algSpec (.of k)).obj (op (.of k K)) ⟶ T, t ≫ p = z) :
    ∃ (B : CommAlgCat.{u} k) (θ : A ⟶ B) (t : (algSpec (.of k)).obj (op B) ⟶ T),
      IsReduced B ∧ θ.hom.toRingHom.Finite ∧
        Function.Surjective (PrimeSpectrum.comap θ.hom.toRingHom) ∧
          t ≫ p = (algSpec (.of k)).map θ.op := by
  have : IsAffine T.left := isAffine_of_isAffineHom p.left
  obtain ⟨C, ⟨e⟩⟩ := exists_iso_algSpec T
  obtain ⟨φ, hφ⟩ : ∃ φ : A ⟶ C, (algSpec (.of k)).map φ.op = e.inv ≫ p :=
    ⟨((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage (e.inv ≫ p)).unop,
      (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage _⟩
  obtain ⟨B, π, hB, hπ, hK⟩ : ∃ (B : CommAlgCat.{u} k) (π : C ⟶ B), IsReduced B ∧
      Function.Surjective π.hom ∧ ∀ (K : Type u) [Field K] [Algebra k K] (t : C →ₐ[k] K),
        ∃ t' : B →ₐ[k] K, t'.comp π.hom = t :=
    ⟨.of k (C ⧸ nilradical C), CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (nilradical C)),
      (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _),
      Ideal.Quotient.mk_surjective, fun K _ _ t => ⟨Ideal.Quotient.liftₐ _ t fun a ha =>
        ((mem_nilradical.1 ha).map t).eq_zero, AlgHom.ext fun x => rfl⟩⟩
  have hf : φ.hom.toRingHom.Finite := by
    have h₁ : IsFinite ((algSpec (.of k)).map φ.op).left := by
      rw [hφ, Over.comp_left]
      infer_instance
    exact (IsFinite.SpecMap_iff _).1 h₁
  refine ⟨B, φ ≫ π, (algSpec (.of k)).map π.op ≫ e.inv, hB,
    (RingHom.Finite.of_surjective _ hπ).comp hf, ?_, ?_⟩
  · refine surjective_comap_of_geometricPoints (φ ≫ π).hom fun K _ _ _ z => ?_
    obtain ⟨t, ht⟩ := h K ((algSpec (.of k)).map (CommAlgCat.ofHom z).op)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : C ⟶ .of k K, (algSpec (.of k)).map ψ.op = t ≫ e.hom :=
      ⟨((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage (t ≫ e.hom)).unop,
        (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage _⟩
    have h₂ : (φ ≫ ψ).op = (CommAlgCat.ofHom z).op := by
      refine (algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ?_
      rw [op_comp, Functor.map_comp, hψ, hφ, Category.assoc, e.hom_inv_id_assoc, ht]
    obtain ⟨t', ht'⟩ := hK K ψ.hom
    exact ⟨t', (congrArg (fun f => f.comp φ.hom) ht').trans
      (congrArg CommAlgCat.Hom.hom (Quiver.Hom.op_inj h₂))⟩
  · rw [Category.assoc, ← hφ, ← Functor.map_comp]
    rfl

/-- **The zeros of a section are ordered over finite covers** of affine families. -/
theorem SectionOfLine.HasDegree.exists_finite_cover {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
    {s : SectionOfLine ℓ} {m : ℕ} (hs : s.HasDegree m) {A : CommAlgCat.{u} k} (u : S ⟶ A) :
    ∃ (B : CommAlgCat.{u} k) (θ : A ⟶ B) (x : Fin m → ((algSpec (.of k)).obj (op B) ⟶ X)),
      IsReduced B ∧ θ.hom.toRingHom.Finite ∧
        Function.Surjective (PrimeSpectrum.comap θ.hom.toRingHom) ∧
          (s.pullback (X ◁ (algSpec (.of k)).map (u ≫ θ).op)).HasZeros x := by
  obtain ⟨T, p, x, _, hp, hx, -, -, -, -, hT⟩ := s.exists_orderedZeros_pullback
    ((algSpec (.of k)).map u.op) (ι := Fin m) fun K _ _ _ z => hs K _
  obtain ⟨B, θ, t, hB, hθ, hθ', ht⟩ := exists_reduced_finite_cover p fun K _ _ _ z =>
    (hT K z).imp fun _ h => h.1
  have h₁ : t ≫ p ≫ (algSpec (.of k)).map u.op = (algSpec (.of k)).map (u ≫ θ).op := by
    rw [reassoc_of% ht, op_comp, Functor.map_comp]
  exact ⟨B, θ, fun i => t ≫ x i, hB, hθ, hθ', (hx.pullback t).of_mapOver
    ((MonoidalCategory.whiskerLeft_comp X t _).symm.trans (congrArg (X ◁ ·) h₁))
    ((MapOver.ofPullback _ (X ◁ t)).comp (.ofPullback _ _)) (.ofPullback _ _)
    (Category.assoc _ _ _) rfl⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {S : CommAlgCat.{u} k}

/-- A bundle over an algebra over the base, as a point of the stack of bundles over the base. -/
abbrev bundleOverBase (b : BunPoint X G) (u : S ⟶ b.algebra) :
    ((bunStack X G).prod (affineBase S)).obj :=
  ⟨b, ⟨b.algebra, u⟩, Iso.refl _, IsHomLift.id rfl⟩

/-- Maps from bundles over algebras over the base. -/
theorem nonempty_bundleOverBase_hom {b : BunPoint X G} {u : S ⟶ b.algebra}
    (x : ((bunStack X G).prod (affineBase S)).obj) (χ : b ⟶ x.fst)
    (h : u ≫ χ.map = x.snd.2 ≫ x.iso.inv) : Nonempty (bundleOverBase b u ⟶ x) := by
  have h' : u ≫ χ.map ≫ x.iso.hom = x.snd.2 :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.iso.hom) h)).trans
      ((Category.assoc _ _ _).trans ((congrArg (x.snd.2 ≫ ·) x.iso.inv_hom_id).trans
        (Category.comp_id _)))
  exact ⟨⟨χ, CategoryOfElements.homMk _ _ (χ.map ≫ x.iso.hom) h', (Category.id_comp _).symm⟩⟩

/-- **Changes of the algebra** under a bundle over an algebra over the base. -/
def bundleOverBaseMap (b : BunPoint X G) (u : S ⟶ b.algebra) {B : CommAlgCat.{u} k}
    (θ : b.algebra ⟶ B) : bundleOverBase b u ⟶
      bundleOverBase ⟨B, b.torsor.pullback (X ◁ (algSpec (.of k)).map θ.op)⟩ (u ≫ θ) :=
  ⟨⟨θ, .ofPullback b.torsor _⟩, CategoryOfElements.homMk _ _ θ rfl,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Bundles over algebras over the base descend** to reduced algebras of finite type. -/
theorem exists_bundleOverBase [Algebra.FiniteType k S]
    (x : ((bunStack X (hopfGroup k H)).prod (affineBase S)).obj) (hx : IsReduced x.fst.algebra) :
    ∃ (b : BunPoint X (hopfGroup k H)) (u : S ⟶ b.algebra), Algebra.FiniteType k b.algebra ∧
      IsReduced b.algebra ∧ Nonempty (bundleOverBase b u ⟶ x) := by
  have : LocallyOfFiniteType ((algSpec (.of k)).obj (op S)).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap k S))).2 (RingHom.finiteType_algebraMap.2 ‹_›)
  obtain ⟨a, φ, ha, -⟩ := BunG.exists_descend_bunStack X hH x.fst
  obtain ⟨b, χ, c, hb, hb', hc⟩ := SatakeTheory.Hecke.exists_descend_with_tuple
    (bunStack X (hopfGroup k H)) ((algSpec (.of k)).obj (op S)) PUnit.{u + 1}
    (fun a _ f => BunPoint.exists_lift a f) φ ha hx
    fun _ => (algSpec (.of k)).map (x.snd.2 ≫ x.iso.inv).op
  obtain ⟨u, hu⟩ : ∃ u : S ⟶ BunPoint.algebra b, (algSpec (.of k)).map u.op = c ⟨⟩ :=
    ⟨((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage (c ⟨⟩)).unop,
      (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage _⟩
  refine ⟨b, u, hb, hb', nonempty_bundleOverBase_hom x χ (Quiver.Hom.op_inj
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ?_))⟩
  exact (Functor.map_comp _ _ _).trans ((congrArg (_ ≫ ·) hu).trans (hc ⟨⟩))

variable [Algebra.FiniteType k S]
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} {m : ℕ} (hs : s.HasDegree m)

include hH hs in
/-- **Universal left adjointability over families with a section**: it suffices to show it for the
slices at bundles over algebras over which the zeros of the section are ordered. -/
theorem SectionOfLine.HasDegree.isUniversallyLeftAdjointable_of_ordered {W : ClassicalPrestack k}
    (F : W.toBasedCategory ⥤ᵇ ((bunStack X (hopfGroup k H)).prod (affineBase S)).toBasedCategory)
    (h : ∀ (v : ((bunStack X (hopfGroup k H)).prod (affineBase S)).obj)
      (x : Fin m → ((algSpec (.of k)).obj (op v.fst.algebra) ⟶ X)),
      Algebra.FiniteType k v.fst.algebra → IsReduced v.fst.algebra →
        (s.pullback (X ◁ (algSpec (.of k)).map (v.snd.2 ≫ v.iso.inv).op)).HasZeros x →
          IsUniversallyLeftAdjointable (deRhamMap (sliceMap F v))) :
    IsUniversallyLeftAdjointable (deRhamMap F) := by
  refine isUniversallyLeftAdjointable_deRhamMap_of_finite_slices F fun y hy => ?_
  obtain ⟨b, u, hb, hb', hy'⟩ := exists_bundleOverBase hH y hy
  obtain ⟨B, θ, x, hB, hθ, hθ', hx⟩ := hs.exists_finite_cover u
  have key (q : S ⟶ B) (hq : q = u ≫ θ) :
      (s.pullback (X ◁ (algSpec (.of k)).map q.op)).HasZeros x := hq ▸ hx
  have hB' : Algebra.FiniteType k B := RingHom.finiteType_algebraMap.1
    (θ.hom.comp_algebraMap ▸ (RingHom.FiniteType.of_finite hθ).comp
      (RingHom.finiteType_algebraMap.2 hb))
  exact ⟨bundleOverBase b u, _, bundleOverBaseMap b u θ, hy', hb, hb', hθ, hθ',
    h _ x hB' hB (key _ (Category.comp_id _))⟩

end MainEquivalence

end
