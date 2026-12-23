import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Coproduct
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.MainEquivalence.Lines.LineDegree

/-!
# Pairs of bundles whose degrees differ by a given number

A representation of dimension one gives a line on each family of bundles on a curve. For two
families of bundles over one prestack the points where the degrees of the two lines differ by a
given number are open and closed.

## Main results

* `MainEquivalence.exists_degree_idempotents`: the base splits into parts with one degree.
* `MainEquivalence.cutOut_degree_eq_add`: the points where the degrees differ by a given number.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.Picard DerivedGeometry
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding_of_isReduced)

/-- A map to a domain takes a member of a complete family of orthogonal idempotents to `1`. -/
theorem CompleteOrthogonalIdempotents.exists_map_eq_one {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain S] {n : ℕ} {e : Fin n → R} (he : CompleteOrthogonalIdempotents e) (f : R →+* S) :
    ∃ i, f (e i) = 1 := by
  by_contra! h
  have h₁ (i : Fin n) : f (e i) = 0 :=
    (IsIdempotentElem.iff_eq_zero_or_one.1 ((he.idem i).map f)).resolve_right (h i)
  have := congrArg f he.complete
  simp [h₁] at this

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W : FDComod.{u, u} k H} (hW : Module.finrank k W = 1) {Z : ClassicalPrestack k}
  (F F' : Z.toBasedCategory ⥤ᵇ (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).toBasedCategory)

include hW

/-- **The base of a family of bundles splits** into finitely many parts on which the line has one
degree. -/
theorem exists_degree_idempotents (x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    ∃ (n : ℕ) (e : Fin n → x.algebra) (d : Fin n → ℤ), CompleteOrthogonalIdempotents e ∧
      ∀ {y : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (f : x ⟶ y) (i : Fin n),
        f.map.hom (e i) = 1 → HasFibreDegree (y.torsor.associatedBundle W) (d i) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have hL : (x.torsor.associatedBundle W).IsInvertible :=
    StatementNotions.isInvertible_of_rank_one
      (hW ▸ x.torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle W)
  obtain ⟨n, e, d, he, hd⟩ := C.exists_degree_idempotents (R := x.algebra) ⟨_, hL⟩
  refine ⟨n, e, d, he, fun {y} f i hi => ?_⟩
  have := LanglandsSpectral.isIso_pullbackComparison f.torsor W
  have e := asIso (LanglandsSpectral.pullbackComparison f.torsor W)
  exact (hd i y.algebra f.map.hom hi).of_iso e

/-- The same for a family over a prestack. -/
theorem exists_degree_idempotents_obj (a : Z.obj) :
    ∃ (n : ℕ) (e : Fin n → Z.p.obj a) (d : Fin n → ℤ), CompleteOrthogonalIdempotents e ∧
      ∀ {b : Z.obj} (φ : a ⟶ b), Nontrivial (Z.p.obj b) → ∀ i, (Z.p.map φ).hom (e i) = 1 → ∀ q,
        HasFibreDegree ((BunPoint.torsor (F.obj b)).associatedBundle W) q ↔ q = d i := by
  obtain ⟨n, e, d, he, hd⟩ := exists_degree_idempotents hW (F.obj a)
  let E : (BunPoint.algebra (F.obj a)) ⟶ Z.p.obj a := eqToHom (F.w_obj a)
  refine ⟨n, E.hom ∘ e, d, he.map E.hom.toRingHom, fun {b} φ hb i hi q => ?_⟩
  let y : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := F.obj b
  have hy : y.algebra = Z.p.obj b := F.w_obj b
  have h : (BunPoint.Hom.map (F.map φ)) ≫ eqToHom hy = E ≫ Z.p.map φ :=
    (IsHomLift.commSq (bunStack X _).p (Z.p.map φ) (F.map φ)).w
  have h₁ : HasFibreDegree (y.torsor.associatedBundle W) (d i) := hd (F.map φ) i
    ((ConcreteCategory.bijective_of_isIso (eqToHom hy)).1
      ((ConcreteCategory.congr_hom h (e i)).trans (hi.trans (map_one _).symm)))
  have : Nontrivial y.algebra := hy ▸ hb
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum y.algebra) := inferInstance
  have hL : (y.torsor.associatedBundle W).IsInvertible :=
    StatementNotions.isInvertible_of_rank_one
      (hW ▸ y.torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle W)
  exact ⟨fun h => HasFibreDegree.eq hL p h h₁, fun h => h ▸ h₁⟩

/-- **The points where the degrees differ by a given number** are open and closed. -/
theorem cutOut_degree_eq_add {w : ℤ} {S : Set Z.obj} (hS : ∀ z, z ∈ S ↔ ∀ ⦃z'⦄ (_ : z ⟶ z'),
      IsField (Z.p.obj z') →
        ∀ d, HasFibreDegree ((BunPoint.torsor (F.obj z')).associatedBundle W) d →
          HasFibreDegree ((BunPoint.torsor (F'.obj z')).associatedBundle W) (d + w)) :
    CutOut Z S (avoiding Z S) := by
  refine cutOut_avoiding_of_isReduced (fun f h => (hS _).2 fun _ g => (hS _).1 h (f ≫ g))
    fun a _ => ?_
  obtain ⟨n, e, d, he, hd⟩ := exists_degree_idempotents_obj hW F a
  obtain ⟨n', e', d', he', hd'⟩ := exists_degree_idempotents_obj hW F' a
  classical
  refine ⟨(Finset.univ.filter fun p : Fin n × Fin n' => d' p.2 ≠ d p.1 + w).image
    fun p => e p.1 * e' p.2, fun b φ hb => (hS b).trans ⟨fun h => ?_, fun h c χ hc q hq => ?_⟩⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
      forall_exists_index, and_imp]
    rintro _ i i' hi rfl
    by_contra h₀
    obtain ⟨p, hp, hx⟩ : ∃ p : Ideal (Z.p.obj b), p.IsPrime ∧
        (Z.p.map φ).hom (e i * e' i') ∉ p := by
      by_contra! h₁
      exact h₀ (IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 h₁))
    have key {T : CommAlgCat.{u} k} (f : Z.p.obj b ⟶ T) (hT : IsField T)
        (hf : f.hom ((Z.p.map φ).hom (e i * e' i')) ≠ 0) : ∃ (c : Z.obj) (χ : b ⟶ c),
          IsField (Z.p.obj c) ∧ (Z.p.map (φ ≫ χ)).hom (e i * e' i') ≠ 0 := by
      obtain ⟨c, χ, hχ⟩ := Z.exists_lift b f
      obtain rfl : Z.p.obj c = T := IsHomLift.codomain_eq Z.p f χ
      rw [IsHomLift.eq_of_isHomLift Z.p f χ] at hf
      exact ⟨c, χ, hT, by rwa [Z.p.map_comp]⟩
    obtain ⟨c, χ, hc, hc'⟩ := key
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (Z.p.obj b) p.ResidueField))
      (Field.toIsField p.ResidueField) (Ideal.algebraMap_residueField_eq_zero.not.2 hx)
    have := hc.isDomain
    rw [map_mul, mul_ne_zero_iff] at hc'
    have h₁ := (IsIdempotentElem.iff_eq_zero_or_one.1
      ((he.idem i).map (Z.p.map (φ ≫ χ)).hom)).resolve_left hc'.1
    have h₂ := (IsIdempotentElem.iff_eq_zero_or_one.1
      ((he'.idem i').map (Z.p.map (φ ≫ χ)).hom)).resolve_left hc'.2
    exact hi ((hd' (φ ≫ χ) inferInstance i' h₂ _).1
      (h χ hc _ ((hd (φ ≫ χ) inferInstance i h₁ _).2 rfl))).symm
  · have := hc.isDomain
    obtain ⟨i, hi⟩ := he.exists_map_eq_one (Z.p.map (φ ≫ χ)).hom.toRingHom
    obtain ⟨i', hi'⟩ := he'.exists_map_eq_one (Z.p.map (φ ≫ χ)).hom.toRingHom
    rw [hd' (φ ≫ χ) inferInstance i' hi', (hd (φ ≫ χ) inferInstance i hi q).1 hq]
    by_contra h₀
    have h₁ := h (e i * e' i') (Finset.mem_image.2 ⟨(i, i'), by simpa using Ne.symm h₀, rfl⟩)
    have h₂ := congrArg (Z.p.map χ).hom h₁
    have h₃ : (Z.p.map (φ ≫ χ)).hom (e i * e' i') = 1 := by
      rw [map_mul]
      exact (congrArg₂ (· * ·) hi hi').trans (one_mul 1)
    rw [Z.p.map_comp] at h₃
    exact one_ne_zero (h₃.symm.trans (h₂.trans (map_zero _)))

end MainEquivalence

end
