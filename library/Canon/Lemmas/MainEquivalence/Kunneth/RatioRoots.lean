import Canon.Lemmas.MainEquivalence.Kunneth.CoordinateUnits
import Canon.Lemmas.MainEquivalence.Kunneth.RatioSquares
import Canon.Lemmas.MainEquivalence.Kunneth.RootedCrossBundles

/-!
# Square roots of the ratios at products with bundles

For a bundle over affine space, the identification of the ratios of a line at the product with the
bundle at a point of affine space and that at the point zero differ by a unit.  It has natural
square roots, which are multiplicative in runs of steps.

## Main definitions

* `MainEquivalence.DetExtension.zeroRatio`: the identification at the point zero.

## Main results

* `MainEquivalence.DetExtension.isDetRatio_zeroRatio`: it is one with relative determinants.
* `MainEquivalence.DetExtension.nonempty_ratioRoot`: the square roots.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori SatakeTheory SatakeTheory.HeckeAssembly

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}

variable {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))} (d : DetExtension.{u, w} 𝓔)
  (i : LineExtension.{u, w} 𝓔 L₁ L₂) {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)

omit [IsAlgClosed k] in
theorem affinePoint_zero_comp {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    affinePoint e (0 : Fin n → A) ≫ f = affinePoint e 0 := by
  rw [affinePoint_comp]
  exact congrArg (affinePoint e) (funext fun _ => map_zero f.hom)

omit [IsAlgClosed k] in
/-- Every map is a point of affine space. -/
theorem affinePoint_eq_self {A : CommAlgCat.{u} k} (a : R ⟶ A) :
    affinePoint e (fun j => a.hom (e (MvPolynomial.X j))) = a := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  have h : MvPolynomial.aeval (fun j => a.hom (e (MvPolynomial.X j))) = a.hom.comp e.toAlgHom :=
    MvPolynomial.algHom_ext fun j => MvPolynomial.aeval_X _ j
  exact (DFunLike.congr_fun h (e.symm x)).trans (congrArg a.hom (e.apply_symm_apply x))

/-- **The identification of the ratios of the first line at the point zero.** -/
@[reducible] def DetExtension.zeroRatio (χ : RatioFamily.{u, w} L₂) : RatioFamily.{u, w} L₁ where
  ratio {A B} f D := d.ratioMap i (curveBundles 𝓔 A (affinePoint e 0))
    (chainBundles 𝓔 B.chain (affinePoint e 0)) f (affinePoint_zero_comp e f.map) D
      (χ (crossExtension (curveBundles 𝓔 A (affinePoint e 0))
        (chainBundles 𝓔 B.chain (affinePoint e 0)) f (affinePoint_zero_comp e f.map)) D)
  span_range {A B} f D := by
    have h := d.span_range_ratioMap i (curveBundles 𝓔 A (affinePoint e 0))
      (chainBundles 𝓔 B.chain (affinePoint e 0)) f (affinePoint_zero_comp e f.map)
      (χ.span_range (crossExtension (curveBundles 𝓔 A (affinePoint e 0))
        (chainBundles 𝓔 B.chain (affinePoint e 0)) f (affinePoint_zero_comp e f.map)) D)
    with_reducible exact h
  precomp {A A' B} f g D a b hab := by
    have h := d.ratioMap_precomp i (curveBundles 𝓔 A (affinePoint e 0))
      (curveBundles 𝓔 A' (affinePoint e 0)) (chainBundles 𝓔 B.chain (affinePoint e 0)) f (χ := χ) g
      (affinePoint_zero_comp e f.map) (affinePoint_zero_comp e _)
      (affinePoint_zero_comp e (f.precomp g).map) hab
    with_reducible exact h
  postcomp {A B B'} f l D D' hD a b hab z := by
    have h := d.isRunPushed_ratioMap_iff i (curveBundles 𝓔 A (affinePoint e 0))
      (chainBundles 𝓔 B.chain (affinePoint e 0)) (chainBundles 𝓔 B'.chain (affinePoint e 0)) f
      (χ := χ) l (affinePoint_zero_comp e f.map) (affinePoint_zero_comp e _)
      (affinePoint_zero_comp e (f.postcomp l).map) hD hab z
    with_reducible exact h
  split {A B} f _ _ _ h _ _ _ _ ha hb := by
    have h := d.isRunComposite_ratioMap i (curveBundles 𝓔 A (affinePoint e 0))
      (chainBundles 𝓔 B.chain (affinePoint e 0)) f (χ := χ) (affinePoint_zero_comp e f.map) h ha hb
    with_reducible exact h

/-- It is one for the determinant line if the first line is that. -/
theorem DetExtension.isDetRatio_zeroRatio (hL : IsDetLine L₁) (χ : RatioFamily.{u, w} L₂) :
    IsDetRatio (d.zeroRatio i e χ) :=
  ⟨hL⟩

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)] (hH : HopfAlgebra.IsReductive k H₁)
  {χ₁ : RatioFamily.{u, w} L₁} (h₁ : IsDetRatio χ₁) {χ : RatioFamily.{u, w} L₂} (hχ : IsDetRatio χ)
  (h₀ : ∀ {A : GlobalChain.{u, w} X (hopfGroup k H₁)} {B : ColourChain.{u, w} X (hopfGroup k H₁)}
    (f : CrossChain A B) (D : RootSet B.chain.operation)
    (x : f.LineRatio L₁ D.before D.after rfl rfl), d.zeroRatio i e χ f D x = χ₁ f D x)

include hH h₁ hχ h₀ in
/-- **There are natural square roots of the units between the identifications.** -/
theorem DetExtension.nonempty_ratioRoot : Nonempty (RatioRoot i d χ₁ χ) := by
  choose v hv hv' using fun {A : GlobalChain.{u, w} X (hopfGroup k H₁)}
    {B : ColourChain.{u, w} X (hopfGroup k H₁)} (f : CrossChain A B)
    (D : RootSet B.chain.operation) (z : Fin n → A.algebra) =>
      existsUnique_ratioMap_eq_smul d i hH h₁ hχ (curveBundles 𝓔 A (affinePoint e z))
        (chainBundles 𝓔 B.chain (affinePoint e fun j => f.map.hom (z j))) f
        (affinePoint_comp e z f.map) D
  obtain ⟨s, hs, hm, hn⟩ := exists_unit_root (v := v)
    (fun {_ A' _ B' f f' g l} h {D D'} hD z => by
      let u := Units.map (ChainPoint.Hom.map (ColourChain.Hom.chain l)).hom.toMonoidHom (v f D z)
      exact congrArg Units.val (hv' f' D' (fun i => (GlobalChain.Hom.map g).hom (z i)) u
        (ratioMap_eq_smul_of_square d i hH h₁ hχ h _ _ _ _ _ _ (affinePoint_comp e z _) hD
          (hv f D z))))
    (fun {A B} f D => by
      refine (hv' f D 0 1 fun x => ?_).symm
      have h := ratioMap_eq_smul_of_bundles d i hH h₁ hχ (curveBundles 𝓔 A (affinePoint e 0))
        (curveBundles 𝓔 A (affinePoint e 0)) (chainBundles 𝓔 B.chain (affinePoint e 0))
        (chainBundles 𝓔 B.chain (affinePoint e fun j => f.map.hom ((0 : Fin n → A.algebra) j))) rfl
        (affinePoint_zero_comp e f.map) (affinePoint_comp e 0 f.map) (D := D) (u := 1)
        (fun x => (h₀ f D x).trans (one_smul _ _).symm) x
      exact h)
  exact ⟨{
    unit f a D := s f D fun j => a.hom (e (MvPolynomial.X j))
    ratioMap_eq {A B a b} T S f hf D x := by
      rw [← Units.val_pow_eq_pow_val, hs]
      exact ratioMap_eq_smul_of_bundles d i hH h₁ hχ _ T _ S (affinePoint_eq_self e a)
        (affinePoint_comp e _ f.map) hf (hv f D _) x
    unit_mul f a D₁ D₂ D₃ h := hm f D₁ D₂ D₃ _ (eq_mul_of_split hH f h (h₁.split f h)
      (fun _ _ _ _ => d.isRunComposite_ratioMap i _ _ f (affinePoint_comp e _ f.map) h)
      (h₁.span_range f D₃) (hv f D₁ _) (hv f D₂ _) (hv f D₃ _))
    unit_precomp f g a D := Units.ext (hn (f := f.precomp g) (f' := f) (a := g) (h := 𝟙 _)
      (f.precomp g).postcomp_id (RootSet.isComap_id_iff.2 rfl) _)
    unit_postcomp f l a D D' hD := (hn (f := f) (f' := f.postcomp l) (a := 𝟙 _) (h := l)
      (f.postcomp l).precomp_id.symm hD _).symm }⟩

end MainEquivalence
