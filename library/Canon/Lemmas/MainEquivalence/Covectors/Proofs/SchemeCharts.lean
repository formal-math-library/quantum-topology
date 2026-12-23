import Canon.Lemmas.MainEquivalence.Covectors.Proofs.SchemeDiagonal
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# Charts of schemes

Affine opens of a scheme are points of its functor of points that lift along square-zero
thickenings. If the scheme is smooth, then each point with values in a field lies in one with
coordinates, and if it is separated, then two of them have a smooth fibre product.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_scheme_chart`: coordinates near a point.
* `DerivedGeometry.ClassicalPrestack.haveSmoothCoproduct_scheme`: fibre products of charts.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A map of schemes over the ring that lands in an open part factors through it. -/
theorem exists_factor_of_isOpenImmersion {U Z : Over (Spec (CommRingCat.of k))} (a : U ⟶ X)
    [IsOpenImmersion a.left] (d : Z ⟶ X) (h : Set.range d.left ⊆ Set.range a.left) :
    ∃ g : Z ⟶ U, g ≫ a = d :=
  ⟨Over.homMk (IsOpenImmersion.lift a.left d.left h) (by
      rw [← Over.w a, ← Category.assoc, IsOpenImmersion.lift_fac]
      exact Over.w d), Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

/-- Affine opens of a scheme lift along square-zero thickenings. -/
theorem hasInfinitesimalLifting_of_isOpenImmersion {A : CommAlgCat.{u} k}
    (a : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X) [IsOpenImmersion a.left] :
    (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)).HasInfinitesimalLifting
      (⟨A, a⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).faithful
  rintro ⟨D, d⟩ ⟨D₀, d₀⟩ p hs hz f
  change (algSpec (CommRingCat.of k)).obj (op D) ⟶ X at d
  change (algSpec (CommRingCat.of k)).obj (op D₀) ⟶ X at d₀
  let p' : D ⟶ D₀ := p.val
  let f' : A ⟶ D₀ := f.val
  have hp : (algSpec (CommRingCat.of k)).map p'.op ≫ d = d₀ := p.2
  have hf : (algSpec (CommRingCat.of k)).map f'.op ≫ a = d₀ := f.2
  have hr : Set.range d.left ⊆ Set.range a.left := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (PrimeSpectrum.isHomeomorph_comap p'.hom.toRingHom
      (fun r => ⟨1, one_pos, (pow_one r).symm ▸ hs r⟩)
      fun r hr => ⟨2, (pow_two r).trans (hz r r hr hr)⟩).surjective y
    exact ⟨((algSpec (CommRingCat.of k)).map f'.op).left z,
      congrArg (fun t => t.left z) (hf.trans hp.symm)⟩
  obtain ⟨g, hg⟩ := exists_factor_of_isOpenImmersion a d hr
  obtain ⟨g, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective g
  refine ⟨CategoryOfElements.homMk _ _ g.unop hg, CategoryOfElements.ext _ _ _ ?_⟩
  change g.unop ≫ p' = f'
  have : Mono a := Over.mono_of_mono_left a
  have h : (algSpec (CommRingCat.of k)).map (p'.op ≫ g) ≫ a =
      (algSpec (CommRingCat.of k)).map f'.op ≫ a := by
    rw [Functor.map_comp, Category.assoc, hg, hp, hf]
  exact Quiver.Hom.op_inj ((algSpec (CommRingCat.of k)).map_injective ((cancel_mono a).1 h))

section Field

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Affine opens of a smooth scheme have smooth algebras. -/
theorem smooth_of_isOpenImmersion [Smooth X.hom] {A : CommAlgCat.{u} k}
    (a : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X) [IsOpenImmersion a.left] :
    Algebra.Smooth k A := by
  have h : Smooth ((algSpec (CommRingCat.of k)).obj (op A)).hom := by
    rw [← Over.w a]
    infer_instance
  exact RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h)

/-- **Coordinates near a point** of a smooth scheme with values in a field. -/
theorem exists_scheme_chart [Smooth X.hom] {K : CommAlgCat.{u} k} (hK : IsField K)
    (x : (algSpec (CommRingCat.of k)).obj (op K) ⟶ X) :
    ∃ (A : CommAlgCat.{u} k) (a : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X) (n : ℕ)
      (_ : CoordinateSystem k A (Fin n)), IsOpenImmersion a.left ∧
        ∃ g : A ⟶ K, (algSpec (CommRingCat.of k)).map g.op ≫ a = x := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  let := hK.toField
  let z : PrimeSpectrum K := default
  obtain ⟨A, j, hj, hz⟩ := ClassicalLanglands.exists_algSpec_openImmersion X (x.left z)
  obtain ⟨g, rfl⟩ := exists_factor_of_isOpenImmersion j x (by
    rintro _ ⟨y, rfl⟩
    rwa [show y = z from Subsingleton.elim (α := PrimeSpectrum K) y z])
  obtain ⟨g, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective g
  have := smooth_of_isOpenImmersion j
  obtain ⟨s, hs, hc⟩ := SatakeTheory.CoarseFunctor.Presentation.exists_finset_coordinates (k := k)
    (A := A) A
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ s, g.unop.hom f ≠ 0 := by
    by_contra! h
    have h1 : Ideal.span (s : Set A) ≤ RingHom.ker g.unop.hom.toRingHom := Ideal.span_le.2 h
    rw [hs] at h1
    exact one_ne_zero ((map_one g.unop.hom).symm.trans (h1 (x := 1) trivial))
  obtain ⟨⟨n, ⟨c⟩⟩, -⟩ := hc f hf (Localization.Away f)
  let m : A ⟶ CommAlgCat.of k (Localization.Away f) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away f))
  have : IsOpenImmersion ((algSpec (CommRingCat.of k)).map m.op).left :=
    inferInstanceAs (IsOpenImmersion (Spec.map
      (CommRingCat.ofHom (algebraMap A (Localization.Away f)))))
  let l : CommAlgCat.of k (Localization.Away f) ⟶ K :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := g.unop.hom)
      (fun ⟨_, n, hn⟩ => by subst hn; rw [map_pow]; exact (isUnit_iff_ne_zero.2 hf0).pow n))
  have hl : m ≫ l = g.unop := by
    ext r
    exact IsLocalization.lift_eq _ r
  refine ⟨_, (algSpec (CommRingCat.of k)).map m.op ≫ j, n, c, ?_, l, ?_⟩
  · rw [Over.comp_left]
    infer_instance
  · rw [← Functor.map_comp_assoc, ← op_comp, hl, Quiver.Hom.op_unop]

/-- **Charts of a separated scheme have smooth fibre products.** -/
theorem haveSmoothCoproduct_scheme [IsSeparated X.hom] {Y : ClassicalPrestack k}
    (hY : Y = ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)) {a b : Y.obj}
    (ha : Y.HasInfinitesimalLifting a) (hb : Y.HasInfinitesimalLifting b)
    [Algebra.Smooth k (Y.p.obj a)] [Algebra.Smooth k (Y.p.obj b)] : HaveSmoothCoproduct a b := by
  subst hY
  exact hasAffineDiagonal_scheme.haveSmoothCoproduct ha hb

end Field

end DerivedGeometry.ClassicalPrestack

end
