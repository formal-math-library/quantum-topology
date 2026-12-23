import Canon.Lemmas.MainEquivalence.Quotients.PairsOverAffine
import Canon.Lemmas.MainEquivalence.Zeros.LiftingCriterion
import Canon.MainEquivalence.OrderedZeros

/-!
# Finite covers of affine schemes

A finite cover of an affine scheme, for instance the scheme of ordered zeros of a section, is affine
and a group that acts on it acts by maps of affine schemes.

## Main results

* `SatakeTheory.MainEquivalence.exists_affine_of_isFinite`: finite covers with actions.
* `MainEquivalence.SectionOfLine.IsOrderedZeros.act_one`: the trivial permutation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry ClassicalLanglands DerivedGeometry

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- The map of algebras of a composite. -/
theorem affineMap_comp {A B C : CommAlgCat.{u} k}
    (x : (affineBase A).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory)
    (y : (affineBase B).toBasedCategory ⥤ᵇ (affineBase C).toBasedCategory) :
    affineMap (x.comp y) = affineMap y ≫ affineMap x :=
  fromBase_comp_affine x y _

/-- Maps of affine schemes as maps of prestacks. -/
theorem exists_algSpec_map_eq {A B : CommAlgCat.{u} k}
    (f : (algSpec (.of k)).obj (op A) ⟶ (algSpec (.of k)).obj (op B)) :
    ∃ x : (affineBase A).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory,
      (algSpec (.of k)).map (affineMap x).op = f := by
  have : (algSpec (.of k)).Full := algSpec.instFull
  obtain ⟨g, rfl⟩ := (algSpec (.of k)).map_surjective f
  obtain ⟨x, hx⟩ := exists_affineMap_eq g.unop
  exact ⟨x, by rw [hx, Quiver.Hom.op_unop]⟩

/-- Equal maps of affine schemes. -/
theorem eq_of_algSpec_map_eq {A B : CommAlgCat.{u} k}
    {x y : (affineBase A).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory}
    (h : (algSpec (.of k)).map (affineMap x).op = (algSpec (.of k)).map (affineMap y).op) :
    x = y := by
  have : (algSpec (.of k)).Faithful := algSpec.instFaithful
  exact affineMap_injective (Quiver.Hom.op_inj ((algSpec (.of k)).map_injective h))

/-- **Finite covers of affine schemes with actions** as maps of affine prestacks. -/
theorem exists_affine_of_isFinite {S : CommAlgCat.{u} k} {T : Over (Spec (CommRingCat.of k))}
    {p : T ⟶ (algSpec (.of k)).obj (op S)} (hp : IsFinite p.left) {H : Type*} [Group H]
    {a : H → (T ⟶ T)} (ha₁ : a 1 = 𝟙 T) (ha : ∀ σ τ, a σ ≫ a τ = a (σ * τ))
    (hap : ∀ σ, a σ ≫ p = p)
    (hq : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (z : (algSpec (.of k)).obj (op (.of k K)) ⟶ (algSpec (.of k)).obj (op S)),
        ∃ x, x ≫ p = z ∧ ∀ x', x' ≫ p = z → ∃ σ, x ≫ a σ = x') :
    ∃ (R : CommAlgCat.{u} k) (e : (algSpec (.of k)).obj (op R) ≅ T)
      (φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)
      (b : H → ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)),
        (affineMap φ).hom.toRingHom.Finite ∧ e.hom ≫ p = (algSpec (.of k)).map (affineMap φ).op ∧
          (∀ σ, e.hom ≫ a σ = (algSpec (.of k)).map (affineMap (b σ)).op ≫ e.hom) ∧
          b 1 = BasedFunctor.id _ ∧ (∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) ∧
          (∀ σ, (b σ).comp φ = φ) ∧ ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
            (x x' : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory),
              x.comp φ = x'.comp φ → ∃ σ, x.comp (b σ) = x' := by
  have : IsAffine ((algSpec (.of k)).obj (op S)).left := inferInstanceAs (IsAffine (Spec (.of S)))
  have : IsAffine T.left := isAffine_of_isAffineHom p.left
  obtain ⟨R, ⟨e⟩⟩ := MainEquivalence.exists_iso_algSpec T
  obtain ⟨φ, hφ⟩ := exists_algSpec_map_eq (e.inv ≫ p)
  choose b hb using fun σ => exists_algSpec_map_eq (e.inv ≫ a σ ≫ e.hom)
  refine ⟨R, e.symm, φ, b, ?_, hφ.symm, fun σ => ?_, ?_, fun σ τ => ?_, fun σ => ?_,
    fun {K} _ _ _ x x' h => ?_⟩
  · have h : IsFinite ((algSpec (.of k)).map (affineMap φ).op).left := by
      rw [hφ, Over.comp_left]
      infer_instance
    exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (affineMap φ).hom.toRingHom)).1 h
  · simp [hb]
  · have h : affineMap (BasedFunctor.id (affineBase R).toBasedCategory) = 𝟙 R := Category.comp_id _
    exact eq_of_algSpec_map_eq (by rw [hb, h, ha₁]; simp)
  · refine eq_of_algSpec_map_eq ?_
    rw [affineMap_comp, op_comp, Functor.map_comp, hb, hb, hb, ← ha]
    simp
  · refine eq_of_algSpec_map_eq ?_
    rw [affineMap_comp, op_comp, Functor.map_comp, hb, hφ]
    simp [hap]
  · let i (y : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory) :=
      (algSpec (.of k)).map (affineMap y).op ≫ e.inv
    have hi (y) : i y ≫ p = (algSpec (.of k)).map (affineMap (y.comp φ)).op := by
      rw [affineMap_comp, op_comp, Functor.map_comp, hφ, Category.assoc]
    obtain ⟨x₀, -, hx₀⟩ := hq K (i x ≫ p)
    obtain ⟨σ, hσ⟩ := hx₀ (i x) rfl
    obtain ⟨τ, hτ⟩ := hx₀ (i x') (by rw [hi, hi, h])
    have h' : i x ≫ a (σ⁻¹ * τ) = i x' := by
      rw [← hσ, Category.assoc, ha, mul_inv_cancel_left, hτ]
    refine ⟨σ⁻¹ * τ, eq_of_algSpec_map_eq ?_⟩
    rw [affineMap_comp, op_comp, Functor.map_comp, hb]
    simpa [i] using congrArg (· ≫ e.hom) h'

end SatakeTheory.MainEquivalence

namespace MainEquivalence.SectionOfLine

variable {k : Type u} [CommRing k] {X T S : Over (Spec (CommRingCat.of k))} {ι : Type*} [Fintype ι]
  {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {s : SectionOfLine L} {p : T ⟶ S} {y : ι → (T ⟶ X)}
  {a : Equiv.Perm ι → (T ⟶ T)}

/-- The trivial permutation does not change the order of the zeros. -/
theorem IsOrderedZeros.act_one (h : s.IsOrderedZeros p y a) : a 1 = 𝟙 T :=
  (h.existsUnique p y h.hasZeros).unique ⟨h.comp_proj 1, h.comp_zero 1⟩
    ⟨Category.id_comp _, fun _ => Category.id_comp _⟩

end MainEquivalence.SectionOfLine

end
