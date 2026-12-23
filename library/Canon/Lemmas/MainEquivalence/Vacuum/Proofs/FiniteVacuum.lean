import Canon.Lemmas.MainEquivalence.Atlas.Proofs.NaturalVacuum
import Canon.Lemmas.MainEquivalence.Chart.GluedFrame
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartShifts
import Canon.Lemmas.MainEquivalence.FiniteAction.FiniteMaps
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.CleanFamilies
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.VacuumCoefficient

/-!
# The vacuum coefficient of a family of crystals is finite

An algebra of finite type acts on a half-twisted crystal on the stack of bundles. If the crystal is
finite on charts and all its covectors are nilpotent, then its vacuum coefficient is finitely
generated over the algebra, in each degree.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.finite_valueModule_chartComplex`: coefficients on a chart.
* `SatakeTheory.MainEquivalence.exists_finite_coeff`: the vacuum coefficient.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.SmoothCrystals
open DerivedGeometry hiding valueModule
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.MainEquivalence

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {w a : X.obj} [Algebra.Smooth k (X.p.obj w)]
  [Algebra.Smooth k (X.p.obj a)] {n : ℕ} {c : CoordinateSystem k (X.p.obj w) (Fin n)}
  (W : c.differentialFrame.WeightedCoordinates k)

/-- **Coefficients of a crystal** on which a noetherian algebra acts are finitely generated if the
Koszul complexes of its modules on the chart are. -/
theorem finite_valueModule_chartComplex {g : w ⟶ a} (hg : Function.Surjective (X.p.map g).hom)
    (hker : RingHom.ker (X.p.map g).hom.toRingHom = Ideal.span (W.coord '' {i | W.weight i ≤ 0}))
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {B : Type u} [CommRing B] [Algebra k B]
    [IsNoetherianRing B] (α : B →ₐ[k] End F)
    (h : ∀ (l : ℕ) (s : Fin l ≃ Fin n) (i m : ℤ), Module.Finite B (valueModule
      (koszulHomology k (fun i j => W.commute_operator (s i) (s j)) m)
        (chartAction α w i).toRingHom)) (j : ℤ) :
    Module.Finite B (valueModule (chartComplex w ⋙ coefficientHomology (X.p.map g).hom
      (-∑ i, W.value i • (X.p.map g).hom (W.coord i)) j) α.toRingHom) := by
  refine finite_valueModule_coefficientHomology W hg hker
    (((chartComplex w).mapEndAlgHom F).comp α).toRingHom (fun l s q m => ?_) j
  obtain ⟨e⟩ := nonempty_chartModule_translate_iso w q
  exact finite_valueModule_comp (DerivedCategory.homologyFunctor _ q) _ (e.app F)
    (fun a => e.hom.naturality (α a)) (h l s q m)

end SatakeTheory.CoarseFunctor.Joint

open AlgebraicGeometry DerivedGeometry.ClassicalPrestack Limits
  TensorProduct ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement LanglandsTheory
  HopfAlgebra Opposite BunUnipotent
open CategoryTheory.MonoidalCategory Simplicial

namespace SatakeTheory.MainEquivalence

open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Presentation
open ClassicalLanglands.BunG.TwoChartTorsor

section Chart

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k (A := H))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {P : HopfAlgebra.Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {M : ModuleCat.{u} k} [Module.Invertible k M]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory}
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {δ : ℤ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (he : IsExponentialCrystal e)
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e) (2 * δ) coeff)
  {a : BunUnipotentPoint P.toBorelTorus X F}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot i a))]
  (ha : _root_.MainEquivalence.IsFreeAtlas (bunUnipotentStack P.toBorelTorus X F).p a)

include hG he hcoeff ha in
/-- **The vacuum coefficient is finite** over a noetherian algebra that acts if the Koszul complexes
of the modules on a chart are. -/
theorem exists_finite_coeff_of_chart {v : (squareRootGerbe L).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj v)] (g : v ⟶ unipotentRoot i a)
    (hg : Function.Surjective ((squareRootGerbe L).p.map g).hom) {n : ℕ}
    {c : CoordinateSystem k ((squareRootGerbe L).p.obj v) (Fin n)}
    (W : c.differentialFrame.WeightedCoordinates k)
    (hker : RingHom.ker ((squareRootGerbe L).p.map g).hom.toRingHom =
      Ideal.span (W.coord '' {i | W.weight i ≤ 0}))
    (hψ : -∑ i, W.value i • ((squareRootGerbe L).p.map g).hom (W.coord i) = lineValue χ a)
    {N : StableHomotopy (isStableCategory_halfTwisted L)} {A : Type u} [CommRing A] [Algebra k A]
    [IsNoetherianRing A] {α : A →+* End N} {β : A →ₐ[k] End ((ofHalfTwisted L).obj N)}
    (hα : ∀ a, β a = (ofHalfTwisted L).map (α a))
    (h : ∀ (l : ℕ) (s : Fin l ≃ Fin n) (i m : ℤ), Module.Finite A (valueModule
      (koszulHomology k (fun i j => W.commute_operator (s i) (s j)) m)
        (chartAction β v i).toRingHom)) (j : ℤ) :
    ∃ (M : ModuleCat.{u} A) (_ : Module.Finite A M)
      (φ : (unitObject (Prestack.point k) ⟶ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (Prestack.isStableCategory_qcoh _) coeff).obj (N⟦j⟧)) ≃+ M),
      ∀ a f, φ (f ≫ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (Prestack.isStableCategory_qcoh _) coeff).map ((α a)⟦j⟧' )) = a • φ f := by
  have hφ := exists_vacuum_addEquiv hG i he hcoeff ha g hψ.symm
  obtain ⟨_⟩ := nonempty_commShift_chartComplex (X := squareRootGerbe L) v
  have e' := nonempty_shift_coefficientHomology_iso (ofHalfTwisted L ⋙
    chartComplex (X := squareRootGerbe L) v) ((squareRootGerbe L).p.map g).hom
      (-∑ i, W.value i • ((squareRootGerbe L).p.map g).hom (W.coord i)) j (2 * δ)
  have h' := finite_valueModule_comp (ofHalfTwisted L) _ (Iso.refl _) (α' := β.toRingHom) (α := α)
    (by simp [hα]) (finite_valueModule_chartComplex W hg hker β h (j + 2 * δ))
  exact exists_finite_of_natural_addEquiv hφ e' h'

end Chart

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))} {θ : X.left.Modules}
  {P : HopfAlgebra.Pinning k H Λ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {A : Type u} [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] {α : A →+* End N} {β : A →ₐ[k] End ((ofHalfTwisted L).obj N)}

/-- **The vacuum coefficient of a family of crystals** with nilpotent covectors is finitely
generated over the algebra, in each degree. -/
theorem exists_finite_coeff
    (hθ : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
    (hβ : HasFiniteCharts β) (hα : ∀ a, β a = (ofHalfTwisted L).map (α a))
    (hnil : ∀ (E : BunPoint X (hopfGroup k H)) (_ : IsField E.algebra)
      (ξ : Covector (X := bunStack X (hopfGroup k H)) E), IsCovectorOf β ξ →
      ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
        (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
          IsNilpotentAt ht ξ) (i : ℤ) :
    ∃ (M : ModuleCat.{u} A) (_ : Module.Finite A M)
      (φ : (unitObject (Prestack.point k) ⟶ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (Prestack.isStableCategory_qcoh _) coeff).obj (N⟦i⟧)) ≃+ M),
      ∀ a f, φ (f ≫ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (Prestack.isStableCategory_qcoh _) coeff).map ((α a)⟦i⟧' )) = a • φ f := by
  classical
  obtain ⟨ι, _, D, b, F, hD, hF, hDs, _, -, -, -, -, hb, hpos⟩ := P.exists_cellDatum hG
  let := Fintype.ofFinite ι
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.Smooth k H := hG.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨T, χ, ε, δ, M, _, j, hT, hχ, hε, -, hcoeff⟩ := hcoeff
  -- the atlas and the character on it
  obtain ⟨w⟩ := nonempty_torusFrame T
  obtain ⟨c⟩ := w.nonempty_rootCocycles D
  obtain ⟨r, a, x, hx, ha, hfree⟩ := c.exists_atlasPoint hG hD
  obtain ⟨l, hl, hl₀, hlχ⟩ := TorusFrame.exists_lineValue_eq hχ.isRootCharacter hG hD w
  have hl₁ (j) : l j ≠ 0 ↔ b.height j = 1 := by
    rw [hl₀, ← hb.image_support, D.P.root.injective.mem_set_image]
    exact ⟨fun h => b.height_one_of_mem_support h, b.mem_support_of_height_eq_one⟩
  -- the bundle with its grading and the linear form
  obtain ⟨T₀, F₀, ρ, e₀, e₁, e, τ₀, τ₁, he, her, hτ, he'⟩ :=
    exists_gradedFamily D hG hD w.point (-D.level b)
  obtain ⟨f, hf⟩ := exists_rootForm D (T₀.ι₀.mapTrivialisation τ₀) l
  obtain ⟨p, hp, hz⟩ := TorusFrame.exists_isPair_of_isRhoTorsor hG hθ hT hb hl
    fun j hj => (hl₁ j).2 (b.height_one_of_mem_support hj)
  obtain ⟨R, _, _, _, _, d, n, V, s, t, J, v, hv, hV, hfv, hg⟩ := c.exists_rootWeighted L hG hD hb
    hpos ρ he her hτ he' hl hl₁ hf hμ
  obtain ⟨g, hgs, hk, hgx⟩ := hg hx ha
  have : Algebra.Smooth k (MvPolynomial (Fin c.number) k) := {}
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot j a)) :=
    .of_equiv (AlgEquiv.ofBijective _ hx)
  have hf₂ (m : ℤ) (hm : m ≠ 2) : weightDerivations T₀.P e m ≤ LinearMap.ker f :=
    weightDerivations_le_ker_of_rootForm hf he' (fun j hj ↦ by
      rw [AddMonoidHom.neg_apply, D.level_root b j, (hl₁ j).1 hj]; rfl) hm
  have hgr : HasCovectorGradings V hμ e f β := fun a ha τ q₀ q₁ h ξ m hξ hm hmf =>
    exists_mem_extensions_commutator hτ he' hl₁ hf hμ hG hDs hp hz
      (V.paramExp_sub_one_mem_raising he.isGrading.mem hV.map_action ha) h
      (hnil _ (Field.toIsField k) _ hξ) hm hmf
  exact exists_finite_coeff_of_chart hG j hε hcoeff (isFreeAtlas hfree) (v := V.rootPoint)
    (c := V.rootCoordinates) g hgs (V.rootWeighted v hv) hk
    (hgx.trans (hlχ a _ _ _ c.root_mem ha).symm) hα (fun l s i m =>
      finite_koszulHomology_chartModule V hμ he (sup_extensions_le_ker hf hτ hl) hf₂ hV hgr hv hfv
        hβ i s m) i

end SatakeTheory.MainEquivalence

end
