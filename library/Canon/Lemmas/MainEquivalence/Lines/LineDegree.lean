import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeIdempotents
import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.StatementNotions.RankOne
import Canon.MainEquivalence.ContractingChart

/-!
# Bundles whose line has a given degree

A representation of dimension one gives a line bundle on each family of bundles on a curve.  The
families where this line has a given degree on the fibres are an open part of the stack.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.exists_ideal_hasFibreDegree`: families of lines.
* `MainEquivalence.isOpenPart_hasFibreDegree`: families of bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands ClassicalLanglands.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The degree of a line bundle is locally constant**: a family of lines has a given degree on
the complement of the zeros of an ideal. -/
theorem ClassicalLanglands.Picard.TwoChartCover.exists_ideal_hasFibreDegree
    (C : TwoChartCover X.hom) {R : Type u} [CommRing R] [Algebra k R]
    (L : (X ⊗ specOver k R).left.LineBundle) (q : ℤ) :
    ∃ I : Ideal R, ∀ (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S),
      HasFibreDegree ((Scheme.LineBundle.pullback (X ◁ specOverMap f).left).obj L).1 q ↔
        I.map f = ⊤ := by
  obtain ⟨n, e, d, he, hd⟩ := C.exists_degree_idempotents L
  have key (K : Type u) [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] {i : Fin n}
      (hi : algebraMap R K (e i) ≠ 0) :
      (TwoChartCurve.BundleClass.baseChange K (C.bundleClass L)).euler =
        (1 : C.toTwoChartCurve.BundleClass K).euler + d i := by
    have h₁ := IsIdempotentElem.iff_eq_zero_or_one.1 ((he.idem i).map (algebraMap R K))
    have h := (C.hasFibreDegree_iff _ _).1 (hd i K (IsScalarTower.toAlgHom k R K)
      (h₁.resolve_left hi)) K
    rwa [C.bundleClass_pullback, TwoChartCurve.BundleClass.baseChange_baseChange] at h
  refine ⟨Ideal.span (e '' {i | d i = q}), fun S _ _ f => ?_⟩
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun c => (f.commutes c).symm
  have hf : C.bundleClass ((Scheme.LineBundle.pullback (X ◁ specOverMap f).left).obj L) =
    TwoChartCurve.BundleClass.baseChange S (C.bundleClass L) := C.bundleClass_pullback S L
  rw [C.hasFibreDegree_iff, hf]
  refine ⟨fun h => ?_, fun h K _ _ _ _ => ?_⟩
  · by_contra hI
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨i, hi⟩ : ∃ i, algebraMap R m.ResidueField (e i) ≠ 0 := by
      by_contra! h₀
      have := congrArg (algebraMap R m.ResidueField) he.complete
      simp [h₀] at this
    have h₁ := h m.ResidueField
    rw [TwoChartCurve.BundleClass.baseChange_baseChange, key _ hi, add_right_inj] at h₁
    refine hi ((IsScalarTower.algebraMap_apply R S _ _).trans ?_)
    exact Ideal.algebraMap_residueField_eq_zero.2 (hle (Ideal.mem_map_of_mem _
      (Ideal.subset_span ⟨i, h₁, rfl⟩)))
  · let : Algebra R K := ((algebraMap S K).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower R S K := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower k R K := .of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply k S K, IsScalarTower.algebraMap_apply k R S]
      rfl
    obtain ⟨i, hi, hi'⟩ : ∃ i, d i = q ∧ algebraMap R K (e i) ≠ 0 := by
      by_contra! h₀
      have : Ideal.map f (Ideal.span (e '' {i | d i = q})) ≤ RingHom.ker (algebraMap S K) := by
        rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact h₀ i hi
      exact (RingHom.ker_ne_top _) (top_le_iff.1 (h ▸ this))
    rw [TwoChartCurve.BundleClass.baseChange_baseChange, key _ hi', hi]

/-- **The degree of the line of a representation is locally constant** on the stack of bundles. -/
theorem MainEquivalence.isOpenPart_hasFibreDegree {H : Type u} [CommRing H] [HopfAlgebra k H]
    (W : FDComod.{u, u} k H) (hW : Module.finrank k W = 1) (q : ℤ) :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).IsOpenPart
      fun Q : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) ↦
        HasFibreDegree (Q.torsor.associatedBundle W) q where
  of_hom {x y} f h :=
    have := LanglandsSpectral.isIso_pullbackComparison f.torsor W
    (h.pullback ((algSpec (.of k)).map f.map.op)).of_iso
      (asIso (LanglandsSpectral.pullbackComparison f.torsor W))
  exists_ideal x _ := by
    obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
    have hL : (x.torsor.associatedBundle W).IsInvertible :=
      StatementNotions.isInvertible_of_rank_one
        (hW ▸ x.torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle W)
    obtain ⟨I, hI⟩ := C.exists_ideal_hasFibreDegree (R := x.algebra) ⟨_, hL⟩ q
    refine ⟨I, fun y f => ?_⟩
    have := LanglandsSpectral.isIso_pullbackComparison f.torsor W
    have e := asIso (LanglandsSpectral.pullbackComparison f.torsor W)
    exact ⟨fun h => (hI y.algebra f.map.hom).1 (h.of_iso e.symm),
      fun h => ((hI y.algebra f.map.hom).2 h).of_iso e⟩

end
