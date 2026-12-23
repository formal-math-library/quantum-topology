import Canon.Lemmas.RingTheory.SmoothReduced
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcPoints
import Canon.Lemmas.SatakeTheory.CasselmanShalika.LoopPairs
import Canon.Lemmas.SatakeTheory.CasselmanShalika.NonDominant
import Canon.Lemmas.SatakeTheory.CasselmanShalika.TranslatedPairs

/-!
# Translations of the arcs by a family

Let `u` be the family of all arcs in the unipotent radical modulo deep ones, over the algebra `A`,
and `n` a family of arcs over `R`.  Then `n⁻¹ u` is, modulo deep arcs, the image of `u` under
another map `A → A ⊗ R`, which makes `Spec (A ⊗ R)` the product of `Spec A` and `Spec R`, too.  So
the pairs of the lattices of `n` and of all arcs are, on a chart, translates of those of all arcs.

## Main results

* `SatakeTheory.exists_arcTranslation`: the translations.
* `SatakeTheory.exists_jet_of_arc`: the pairs.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry HopfAlgebra LanglandsSatake
  ClassicalLanglands.ProperComparison LanglandsStatement Opposite PositiveGradedBialgebra
open SatakeTheory.OneLabel
open scoped TensorProduct

namespace SatakeTheory

section Tensor

variable {k : Type u} [Field k] (A R : CommAlgCat.{u} k)

/-- The functions on a product. -/
abbrev algebraTensor : CommAlgCat.{u} k := .of k (A ⊗[k] R)

/-- The first inclusion. -/
abbrev tensorInl : A ⟶ algebraTensor A R := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

/-- The second inclusion. -/
abbrev tensorInr : R ⟶ algebraTensor A R := CommAlgCat.ofHom Algebra.TensorProduct.includeRight

variable [Algebra.Smooth k A] [Algebra.Smooth k R]

/-- Spectra of smooth algebras are smooth. -/
theorem smooth_algebraVariety : Smooth (algebraVariety R).obj.hom :=
  (algebraVariety R).property.1

/-- The spectrum of the tensor product is the product. -/
theorem isPullback_algebraTensor :
    IsPullback (toSchemeHom (algebraVarietyMap (tensorInr A R)))
      (toSchemeHom (algebraVarietyMap (tensorInl A R))) (toSchemeHom (toPoint (algebraVariety R)))
      (toSchemeHom (toPoint (algebraVariety A))) :=
  (isPullback_algebraVarietyMap (R := A) (S := R) .refl fun _ => rfl).flip

end Tensor

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} {A R : CommAlgCat.{u} k} {l μ : X →+ ℤ} {a N : ℕ}

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Products of moved arcs. -/
private theorem movedArc_mul (n n' : Points k (H ⧸ P.radical) (PowerSeries R)) :
    P.movedArc (l + μ) (-μ) n * P.movedArc l μ n' = P.movedArc l 0 (n * n') := by
  simp only [BorelTorus.movedArc, BorelTorus.arcLoop, map_mul, add_neg_cancel_right, add_zero,
    mul_assoc, mul_inv_cancel_left]

variable {u : Points k (H ⧸ P.radical) (PowerSeries A)} (hu : IsUniversalArc P.radicalGrading l u)
  {f : P.simpleRoots → H ⧸ P.radical} (hf : ∀ α, f α ∈ P.radicalGrading α.1)
  (hl : P.IsDominant l) [Algebra.Smooth k A] [Algebra.Smooth k R]

/-- The arc over another algebra. -/
private abbrev mapArc {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (n : Points k (H ⧸ P.radical) (PowerSeries R)) : Points k (H ⧸ P.radical) (PowerSeries S) :=
  pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom φ.hom) n

include hH hu hf hl in
/-- **Translations of the arcs by a family.** -/
theorem exists_arcTranslation (n : Points k (H ⧸ P.radical) (PowerSeries R)) :
    ∃ φ : A ⟶ algebraTensor A R,
      IsPullback (toSchemeHom (algebraVarietyMap (tensorInr A R)))
        (toSchemeHom (algebraVarietyMap φ)) (toSchemeHom (toPoint (algebraVariety R)))
        (toSchemeHom (toPoint (algebraVariety A))) ∧
      tensorInl A R (BorelTorus.arcResidue f l u) =
        tensorInr A R (BorelTorus.arcResidue f l n) + φ (BorelTorus.arcResidue f l u) ∧
      ∀ {κ : X →+ ℤ} {N : ℕ} (h : HasLevel ρ N (P.movedArc l κ u)) (h' : HasLevel ρ N
        (P.movedArc l κ ((pointsMap k _ (PowerSeries.mapAlgHom (tensorInr A R).hom) n)⁻¹ *
          pointsMap k _ (PowerSeries.mapAlgHom (tensorInl A R).hom) u))),
          (algSpec (.of k)).map φ.op ≫ loopPointOver h = loopPointOver h' := by
  have := hH.1
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨e, he, hdeep⟩ := hu.exists_translation hA n⁻¹
  let φ : A ⟶ algebraTensor A R :=
    CommAlgCat.ofHom (e.toAlgHom.comp Algebra.TensorProduct.includeLeft)
  let n' := mapArc (tensorInr A R) n
  let v := mapArc (tensorInl A R) u
  have hdeep' : IsDeep P.radicalGrading l ((mapArc φ u)⁻¹ * (n'⁻¹ * v)) := by
    rw [← map_inv]
    exact hdeep
  refine ⟨φ, (isPullback_algebraVarietyMap (R := A) (S := R) e he).flip, ?_, fun {κ N} h h' => ?_⟩
  · have h₁ := BorelTorus.arcResidue_mul hf l hH n' (n'⁻¹ * v)
    have h₂ := BorelTorus.arcResidue_mul hf l hH (mapArc φ u) ((mapArc φ u)⁻¹ * (n'⁻¹ * v))
    rw [mul_inv_cancel_left] at h₁ h₂
    rw [h₂, BorelTorus.arcResidue_eq_zero hf l hdeep', add_zero] at h₁
    refine (BorelTorus.map_arcResidue l (tensorInl A R).hom u).trans (h₁.trans ?_)
    exact congrArg₂ (· + ·) (BorelTorus.map_arcResidue l (tensorInr A R).hom n).symm
      (BorelTorus.map_arcResidue l φ.hom u).symm
  · have h₁ : HasLevel ρ N (P.movedArc l κ (mapArc φ u)) :=
      BorelTorus.pointsMap_movedArc φ l κ u ▸ h.map φ.hom
    exact (map_comp_loopPointOver φ h h₁ (BorelTorus.pointsMap_movedArc φ l κ u)).trans
      (loopPointOver_movedArc_eq hH hl hdeep' h₁ h')

variable (h₀ : HasLevel ρ (a + N) (P.movedArc l 0 u))
  (hμ : ∀ (S : CommAlgCat.{u} k) (n : Points k (H ⧸ P.radical) (PowerSeries S)),
    HasLevel ρ a (P.movedArc l μ n))

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

include hH hu hf hl in
/-- **Pairs of lattices of a family of arcs and of all arcs on a chart.** -/
theorem exists_jet_of_arc {n : Points k (H ⧸ P.radical) (PowerSeries R)}
    (hg : HasLevel ρ N (P.movedArc (l + μ) (-μ) n)) :
    ∃ φ : A ⟶ algebraTensor A R,
      IsPullback (toSchemeHom (algebraVarietyMap (tensorInr A R)))
        (toSchemeHom (algebraVarietyMap φ)) (toSchemeHom (toPoint (algebraVariety R)))
        (toSchemeHom (toPoint (algebraVariety A))) ∧
      tensorInl A R (BorelTorus.arcResidue f l u) =
        tensorInr A R (BorelTorus.arcResidue f l n) + φ (BorelTorus.arcResidue f l u) ∧
      ∀ (c : PairChart ρ a N) (t : (algSpec (.of k)).obj (op R) ⟶ c.base),
        t ≫ c.lattice = loopPointOver (hg.mono (Nat.le_add_left N a)) →
        ∃ v : (algSpec (.of k)).obj (op (algebraTensor A R)) ⟶
            familySource ρ (JetAlgebra k H (2 * a)) a,
          v ≫ ρ.ambientProjection a (JetAlgebra k H (2 * a)) =
            (algSpec (.of k)).map φ.op ≫ loopPointOver (hμ A u) ∧
          prod.lift ((algSpec (.of k)).map (tensorInr A R).op ≫ t)
              ((v ≫ ρ.ambientAction a) ≫ c.fibre) ≫ c.pairs =
            prod.lift ((algSpec (.of k)).map (tensorInr A R).op ≫
              loopPointOver (hg.mono (Nat.le_add_left N a)))
              ((algSpec (.of k)).map (tensorInl A R).op ≫ loopPointOver h₀) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_arcTranslation hH hu hf hl n
  refine ⟨φ, h₁, h₂, fun c t ht => ?_⟩
  have : _root_.IsReduced (algebraTensor A R) := Algebra.Smooth.isReduced_of_field k
  have hn := BorelTorus.pointsMap_movedArc (tensorInr A R) (l + μ) (-μ) n
  have hg' := hg.map (tensorInr A R).hom
  rw [hn] at hg'
  have hh := hμ (algebraTensor A R) ((mapArc (tensorInr A R) n)⁻¹ * mapArc (tensorInl A R) u)
  have e₁ := map_comp_loopPointOver (tensorInr A R) (hg.mono (Nat.le_add_left N a))
    (hg'.mono (Nat.le_add_left N a)) hn
  have e₂ := map_comp_loopPointOver (tensorInl A R) h₀ (hg'.mul hh) (by
    rw [movedArc_mul, mul_inv_cancel_left]
    exact BorelTorus.pointsMap_movedArc (tensorInl A R) l 0 u)
  obtain ⟨v, hv₁, hv₂⟩ := c.exists_jet hH P hg' hh ((algSpec (.of k)).map (tensorInr A R).op ≫ t)
    (by rw [Category.assoc, ht, e₁])
  exact ⟨v, hv₁.trans (h₃ (hμ A u) hh).symm, hv₂.trans (by rw [e₁, e₂])⟩

end SatakeTheory

end
