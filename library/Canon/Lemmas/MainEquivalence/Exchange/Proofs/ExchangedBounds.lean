import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceValueBounds
import Canon.Lemmas.MainEquivalence.Exchange.InverseFamilies
import Canon.Lemmas.MainEquivalence.Exchange.PositionDimension
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.FramedBounds

/-!
# The exchange of two bundles keeps bounds at charts

The value of a crystal on chains of two bundles at a point over a field depends on the relative
position of the bundles only.  Loops of one position and their inverses have families of the same
dimension.  So the exchange of the bundles keeps bounds at the smooth quasi-finite charts of the
affine Grassmannian.

## Main results

* `SatakeTheory.MainEquivalence.HasFramedBound.exchange`: bounds after the exchange.
-/

noncomputable section

universe u

open CategoryTheory Simplicial AlgebraicGeometry DerivedGeometry HopfAlgebra InfinityCat
  LanglandsStatement LanglandsTheory SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamMap dmodPullback)
open DerivedGeometry.Prestack (QCoh)

namespace SatakeTheory.MainEquivalence

section Chains

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- A chain of two bundles over the ground ring maps to the chains with the same relative
position. -/
theorem nonempty_hom_of_position {Q : LoopChain k H (Fin 2)} {g : LoopGroup k H k}
    {x y : ArcGroup k H Q.base} (h : (Q.loop 0)⁻¹ * Q.loop 1 = ArcGroup.toLoopGroup k H _ x *
      LoopGroup.map k H (Algebra.ofId k Q.base) g * ArcGroup.toLoopGroup k H _ y) :
    Nonempty ((⟨.of k k, ![1, g]⟩ : LoopChain k H (Fin 2)) ⟶ Q) := by
  refine ⟨⟨DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k Q.base)) 1,
    Q.loop 0 * ArcGroup.toLoopGroup k H _ x, Fin.forall_fin_two.2 ⟨⟨x, ?_⟩, ⟨y⁻¹, ?_⟩⟩⟩⟩
  · change _ = _ * (DiscChange.ofUnit _ 1).loops H 1
    rw [map_one, mul_one, inv_mul_cancel_left]
  · rw [map_inv, inv_eq_iff_eq_inv, DiscChange.loops_ofUnit_one]
    change _ = ((Q.loop 1)⁻¹ * _ * LoopGroup.map k H (Algebra.ofId k Q.base) g)⁻¹
    rw [eq_comm, mul_assoc, mul_assoc, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, h]
    group

end Chains

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X)
  {s : ℤ}

include hH

section Values

variable {F : (QCoh (loopPrestack k H (Fin 2)).deRham : SSet.{u + 1}) _⦋0⦌}
  (h : HasChartBound (framedChains k H 1) s ((dmodPullback (framedToLoops k H 1)).app _ F))

include h

/-- **The bound at the inverse of a translation**: the orbit of `t ^ (-l)` has charts of dimension
`⟨2ρ, l⟩`. -/
theorem forall_homologyVanishes_of_inverse {l : X →+ ℤ} (hl : P.IsDominant l)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (loopPrestack k H (Fin 2)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    (m : (⟨.of k k, ![1, (loopTranslation P l k)⁻¹]⟩ : LoopChain k H (Fin 2)) ⟶ classicalPointAt y)
    {n : ℤ} (hn : s - l P.twoRho < n) :
    ∀ i, ((Prestack.valueTuple _ F y).obj i).toDGModule.HomologyVanishes n := by
  obtain ⟨d, u, hd, hfin⟩ := exists_inverseFamily hH P hl
  let A := MvPolynomial (Fin d) k
  let b : FramedChain k H 1 :=
    ⟨.of k A, fun _ => ArcGroup.toLoopGroup k H A u * (loopTranslation P l A)⁻¹⟩
  let j : b.base ⟶ .of k (FractionRing A) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (FractionRing A))
  obtain ⟨T, z, ψ, -, hT, hz, hψ⟩ := exists_fieldDGPoint (X := framedChains k H 1) (b := b.push j)
    (Field.toIsField (FractionRing A))
  have : IsDomain ((framedChains k H 1).p.obj b) := inferInstanceAs (IsDomain A)
  have : Algebra.FiniteType k ((framedChains k H 1).p.obj b) :=
    inferInstanceAs (Algebra.FiniteType k A)
  have hA : ringKrullDim A = d := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      Nat.card_fin]
  have hv := forall_homologyVanishes_of_model _ s h hfin hA hT hz (b.toPush j ≫ ψ)
    (hψ.comp (IsFractionRing.injective A (FractionRing A))) (n := n) (by lia)
  let p := framedToLoops k H 1
  have ez : classicalPointAt ((Prestack.dgPointsMap (deRhamMap p)).app _ z) =
      p.obj (classicalPointAt z) := classicalPointAt_dgPointsMap p z
  obtain ⟨m'⟩ := nonempty_hom_of_position (Q := p.obj b) (g := (loopTranslation P l k)⁻¹) (x := u)
    (y := 1) (by
      rw [map_inv, map_loopTranslation, map_one, mul_one]
      exact (congrArg (· * _) inv_one).trans (one_mul _))
  obtain ⟨T', z', -, χ, hT', hz', -⟩ := exists_fieldDGPoint (X := loopPrestack k H (Fin 2))
    (b := (⟨.of k k, ![1, (loopTranslation P l k)⁻¹]⟩ : LoopChain k H (Fin 2))) (Field.toIsField k)
  refine (forall_homologyVanishes_iff_of_classicalHom F hT' hR hz' hy (χ ≫ m) n).1
    ((forall_homologyVanishes_iff_of_classicalHom F hT' hT hz'
      ((algebra_dgPointsMap (deRhamMap p) z).trans hz)
        (χ ≫ m' ≫ p.map (b.toPush j ≫ ψ) ≫ eqToHom ez.symm) n).2 ?_)
  rwa [← Prestack.valueTuple_pullback]

/-- The exchange of the bundles keeps bounds at charts. -/
private theorem hasChartBound_exchange (P : BorelTorus k H X) : HasChartBound (framedChains k H 1) s
    ((dmodPullback (framedToLoops k H 1)).app _ ((dmodPullback (exchange k H)).app _ F)) := by
  intro d z hz n hn
  refine valueVanishes_of_models _ s
    (fun (a : FramedChain k H 1) hd hft hfin e he R hR y hy φ hφ n hn => ?_) hz hn
  have : IsDomain a.base := hd
  have : Algebra.FiniteType k a.base := hft
  let p := framedToLoops k H 1
  have ey : classicalPointAt ((Prestack.dgPointsMap (deRhamMap (exchange k H))).app _
      ((Prestack.dgPointsMap (deRhamMap p)).app _ y)) =
        (exchange k H).obj (p.obj (classicalPointAt y)) :=
    (classicalPointAt_dgPointsMap _ _).trans (congrArg (exchange k H).obj
      (classicalPointAt_dgPointsMap p y))
  obtain ⟨c, hcy⟩ : ∃ c : FramedChain k H 1, c = classicalPointAt y := ⟨_, rfl⟩
  let _ : Field c.base := (hcy ▸ isField_classicalPointAt hR hy : IsField c.base).toField
  obtain ⟨ι, hι, w, hw⟩ : ∃ ι : a.base →ₐ[k] c.base, Function.Injective ι ∧
      (c.loop 0)⁻¹ * LoopGroup.map k H ι (a.loop 0) ∈ (ArcGroup.toLoopGroup k H c.base).range := by
    subst hcy
    have h := FramedChain.Hom.isArc φ 0
    rw [DiscChange.loops_ofUnit_one] at h
    exact ⟨_, hφ, h⟩
  obtain ⟨l, hl, α, β, e₁⟩ := exists_cartan_extension P c.base hH (c.loop 0)
  have ha : (⟨a.base, fun _ => a.loop 0⟩ : FramedChain k H 1) = a :=
    congrArg (FramedChain.mk a.base) (funext fun i => congrArg a.loop (Subsingleton.elim 0 i))
  obtain ⟨d', hd', hle⟩ := exists_ringKrullDim_le_of_position hH P hl (A := a.base) (g := a.loop 0)
    (ha ▸ hfin) hι (a := α) (b := β * w)
      (by rw [map_mul, hw, ← mul_assoc, ← e₁, mul_inv_cancel_left])
  have hed : e ≤ d' := by exact_mod_cast he.symm.trans_le hle
  obtain ⟨m⟩ := nonempty_hom_of_position (Q := (exchange k H).obj (p.obj c))
    (g := (loopTranslation P l k)⁻¹) (x := β⁻¹) (y := α⁻¹) (by
      change (c.loop 0)⁻¹ * 1 = ArcGroup.toLoopGroup k H c.base β⁻¹ *
        LoopGroup.map k H (Algebra.ofId k c.base) (loopTranslation P l k)⁻¹ *
          ArcGroup.toLoopGroup k H c.base α⁻¹
      rw [map_inv, map_inv, map_inv, map_loopTranslation, e₁]
      group)
  have hv := forall_homologyVanishes_of_inverse hH P h hl hR
    ((algebra_dgPointsMap (deRhamMap (exchange k H)) _).trans
      ((algebra_dgPointsMap (deRhamMap p) y).trans hy))
    (m ≫ eqToHom ((congrArg (fun x => (exchange k H).obj (p.obj x)) hcy).trans ey.symm))
    (n := n) (by lia)
  rwa [← Prestack.valueTuple_pullback, ← Prestack.valueTuple_pullback] at hv

end Values

/-- **The exchange of the bundles keeps bounds** on the affine Grassmannian. -/
theorem HasFramedBound.exchange (P : BorelTorus k H X) {A : PairCrystals k H}
    (h : HasFramedBound s A) :
    HasFramedBound s ((hoPullback (MainEquivalence.exchange k H)).obj A) :=
  hasChartBound_exchange hH h P

end SatakeTheory.MainEquivalence

end
