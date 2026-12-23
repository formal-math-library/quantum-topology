import Canon.Lemmas.ClassicalLanglands.BunG.PointsDescend.Stack
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Canon.Lemmas.MainEquivalence.DeepBundles.InducedMaps
import Canon.Lemmas.MainEquivalence.DeepBundles.PositiveFamilies
import Canon.Lemmas.MainEquivalence.DeepBundles.ReducedCoproducts
import Canon.Lemmas.MainEquivalence.Truncation.FiniteTypePoints
import Canon.MainEquivalence.OppositeLevi

/-!
# Maps of deep induced bundles keep the opposite parabolic reduction

Two bundles for a Levi subgroup of one large type induce bundles for the opposite parabolic subgroup
and for the whole group. Over reduced algebras the maps of the latter are those of the former. For
algebras of finite type this is checked on two charts of the curve, and all maps come from such
algebras.

## Main results

* `MainEquivalence.exists_map_eq_of_finiteType`: reduction to algebras of finite type.
* `HopfAlgebra.CellDatum.bijective_map_opposite`: maps of deep induced bundles.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor

open AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG CurveField LanglandsTheory.BunPicard
open LanglandsSpectral MainEquivalence PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace MainEquivalence

section Descent

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X L P : Over (Spec (CommRingCat.of k))} [GrpObj L] [GrpObj P]
  [IsSmoothProjectiveCurve X.hom] {i : L ⟶ P} [IsMonHom i]
  {j : P ⟶ (Spec (.of H)).asOver (Spec (CommRingCat.of k))} [IsMonHom j]
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
  {U : ObjectProperty (BunPoint X L)}

/-- If maps of bundles that are induced in two steps come from the first step over reduced algebras
of finite type, they do so over all reduced algebras. -/
theorem exists_map_eq_of_finiteType (hU : (bunStack X L).IsOpenPart U)
    (hL : ∀ M : BunPoint X L,
      ∃ a : BunPoint X L, Algebra.FiniteType k a.algebra ∧ Nonempty (a ⟶ M))
    (h : ∀ {M M' : BunPoint X L}, U M → U M' → Algebra.FiniteType k M'.algebra →
      IsReduced M'.algebra → ∀ φ : (inducedFunctor X j).obj ((inducedFunctor X i).obj M) ⟶
        (inducedFunctor X j).obj ((inducedFunctor X i).obj M'),
          ∃ χ, (inducedFunctor X j).map χ = φ)
    {M M' : BunPoint X L} (hM : U M) (hM' : U M') (hr : IsReduced M'.algebra)
    (φ : (inducedFunctor X j).obj ((inducedFunctor X i).obj M) ⟶
      (inducedFunctor X j).obj ((inducedFunctor X i).obj M')) :
    ∃ χ, (inducedFunctor X j).map χ = φ := by
  let I := inducedFunctor X i ⋙ inducedFunctor X j
  have factor {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A D E : BunPoint X G} (m : A ⟶ D)
      (n : A ⟶ E) (g : D.algebra ⟶ E.algebra) (h : n.map = m.map ≫ g) :
      ∃ χ : D ⟶ E, χ.map = g ∧ m ≫ χ = n := (bunStack X G).exists_factor m n g h
  have ext {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A D E : BunPoint X G} (m : A ⟶ D)
      {χ χ' : D ⟶ E} (h : χ.map = χ'.map) (h' : m ≫ χ = m ≫ χ') : χ = χ' :=
    (bunStack X G).hom_ext_of_factor m h h'
  have descend {M : BunPoint X L} (hM : U M) :
      ∃ b : BunPoint X L, Algebra.FiniteType k b.algebra ∧ U b ∧ Nonempty (b ⟶ M) :=
    have ⟨_, ha, ⟨f⟩⟩ := hL M
    have ⟨b, hb, h, g⟩ := hU.exists_finiteType (X := bunStack X L) f (hx := ha) hM
    ⟨b, h, hb, g⟩
  obtain ⟨M₁, h₁, hM₁, ⟨m⟩⟩ := descend hM
  obtain ⟨M₁', h₁', hM₁', ⟨m'⟩⟩ := descend hM'
  obtain ⟨y₁, s, s', hs, hsf⟩ := BunPoint.exists_coproduct (I.obj M₁) (I.obj M₁')
  obtain ⟨y, w, w', hy, hf, -, hu⟩ := BunPoint.exists_reduced_coproduct s s' hs
  obtain ⟨r, ⟨hr₁, hr₂⟩, -⟩ := hu (I.map m ≫ φ) (I.map m') hr
  obtain ⟨N, n, e, hn⟩ : ∃ (N : BunPoint X L) (n : M₁' ⟶ N) (e : y.algebra ≅ N.algebra),
      n.map = w'.map ≫ e.hom := (bunStack X L).exists_lift_iso M₁' w'.map
  obtain ⟨z, hz, hz'⟩ := factor w' (I.map n) e.hom hn
  have hm' : w'.map ≫ r.map = m'.map := (congrArg BunPoint.Hom.map hr₂ :)
  obtain ⟨ρ, hρ, hρ'⟩ := factor n m' (e.inv ≫ r.map) (hm'.symm.trans
    ((congrArg (w'.map ≫ ·) (e.hom_inv_id_assoc r.map).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv ≫ r.map) hn.symm))))
  have hr' : z ≫ I.map ρ = r := by
    refine ext w' ?_ ?_
    · exact (congrArg₂ (· ≫ ·) hz hρ).trans (e.hom_inv_id_assoc _)
    · rw [← Category.assoc, hz', ← I.map_comp, hρ', hr₂]
  let e' := CommAlgCat.algEquivOfIso e
  have hy' : Algebra.FiniteType k y.algebra :=
    have : Algebra.FiniteType k (I.obj M₁).algebra := h₁
    have : Algebra.FiniteType k (I.obj M₁').algebra := h₁'
    hf (BunPoint.finiteType_of_productMap hsf)
  obtain ⟨ψ, hψ⟩ := h hM₁ (hU.of_hom n hM₁') (.equiv hy' e')
    (isReduced_of_injective e'.symm e'.symm.injective) (w ≫ z)
  have key : (inducedFunctor X j).map (ψ ≫ (inducedFunctor X i).map ρ) = I.map m ≫ φ := by
    rw [Functor.map_comp, hψ, Category.assoc, ← hr₁, ← hr']
    rfl
  obtain ⟨χ, hχ, hχ'⟩ := factor ((inducedFunctor X i).map m) (ψ ≫ (inducedFunctor X i).map ρ) φ.map
    (congrArg BunPoint.Hom.map key :)
  refine ⟨χ, ext (I.map m) hχ ?_⟩
  rw [← key, ← hχ', Functor.map_comp]
  rfl

end Descent

end MainEquivalence

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base}
  {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F]
  [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {θ : b.support → ℤ}
  {M M' : BunPoint X (leviGroup (innerAction D.torus) l)}
  (hM : HasLeviType V J δ (genus k F) θ (restriction C M).family)
  (hM' : HasLeviType V J δ (genus k F) θ (restriction C M').family)

include R hψ hδ hJ hJ' hM hM'

private theorem exists_map_opposite_eq_of_finiteType [Algebra.FiniteType k M'.algebra]
    [IsReduced M'.algebra]
    (φ : (inducedFunctor X (parabolicInclusion (innerAction D.torus) (-l))).obj
        ((inducedFunctor X (leviToOpposite (innerAction D.torus) l)).obj M) ⟶
      (inducedFunctor X (parabolicInclusion (innerAction D.torus) (-l))).obj
        ((inducedFunctor X (leviToOpposite (innerAction D.torus) l)).obj M')) :
    ∃ χ, (inducedFunctor X (parabolicInclusion (innerAction D.torus) (-l))).map χ = φ :=
  exists_inducedFunctor_map_eq (C := C)
    (π := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction D.torus) (-l)))
    (σ := inclusionHom (k := k) (attractorIdeal_neg_le_fixedIdeal (innerAction D.torus) l)) φ
    fun w e q r ↦ HasLeviType.exists_familyAlong (A := M'.algebra) R V hJ hJ' hψ hδ
      (hM.of_hom hJ hJ' w) hM' e q r

/-- **Maps of deep induced bundles are maps of the bundles for the opposite parabolic subgroup.** -/
theorem bijective_map_opposite (hred : IsReduced M'.algebra) :
    Function.Bijective ((inducedFunctor X (parabolicInclusion (innerAction D.torus) (-l))).map :
      ((inducedFunctor X (leviToOpposite (innerAction D.torus) l)).obj M ⟶
        (inducedFunctor X (leviToOpposite (innerAction D.torus) l)).obj M') → _) := by
  refine ⟨fun _ _ h ↦ inducedFunctor_map_injective (π := Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction D.torus) (-l))) Ideal.Quotient.mk_surjective h, fun φ ↦ ?_⟩
  refine exists_map_eq_of_finiteType (isOpenPart_hasLeviType V hJ hJ' C) (fun M ↦ ?_)
    (fun {M M'} hM hM' _ _ ↦ exists_map_opposite_eq_of_finiteType R V hψ hδ hJ hJ' hM hM') hM hM'
    hred φ
  obtain ⟨a, f, ha, -⟩ := exists_descend_bunStack X (isReductive_fixed R l) M
  exact ⟨a, ha, ⟨f⟩⟩

end HopfAlgebra.CellDatum

end
