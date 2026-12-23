import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.Hecke.LoopSections
import Canon.Lemmas.MainEquivalence.Push.LineSections
import Canon.MainEquivalence.FramedPoint

/-!
# Classes of loops at framed points

A modification of a bundle has the class of a loop at a framed point if the modified bundle has a
section on the disc to which the loop moves the frame.  The powers of the coordinate are such loops
for the multiplicative group.

## Main results

* `SatakeTheory.MainEquivalence.FramedPoint.hasClass_loopTorsorClass_iff`: classes of loops.
* `SatakeTheory.MainEquivalence.exists_coordinatePower`: the loops of a cocharacter.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral MainEquivalence
open SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (puncture)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

section Loops

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {A : CommAlgCat.{u} k}
  {Y : Over (Spec (CommRingCat.of k))} (Q : SchemeTorsor (hopfGroup k H) Y)
  (p : puncturedDiscOver k A ⟶ Q.tot)

/-- Loops act on the points of a torsor over the punctured disc. -/
theorem lift_loopSection_mul (g h : LoopGroup k H A) :
    lift (lift p (loopSection k H A g) ≫ Q.act) (loopSection k H A h) ≫ Q.act =
      lift p (loopSection k H A (g * h)) ≫ Q.act := by
  rw [loopSection_mul]
  exact (Q.action.act_mul _ _ _).symm

/-- The trivial loop does not move them. -/
theorem lift_loopSection_one : lift p (loopSection k H A 1) ≫ Q.act = p := by
  rw [mul_eq_left.1 ((loopSection_mul k H A 1 1).symm.trans (congrArg _ (mul_one 1)))]
  exact Q.action.act_one_point p

/-- The value of a power of a point of the multiplicative group. -/
theorem pow_apply_single {R : Type u} [CommRing R] [Algebra k R]
    (g : Points k (AddMonoidAlgebra k ℤ) R) (n : ℕ) :
    (g ^ n).val.ofConv (.single 1 1) = g.val.ofConv (.single 1 1) ^ n :=
  DFunLike.congr_fun (map_pow (AddMonoidAlgebra.liftMulEquiv k R ℤ).symm g.val n)
    (Multiplicative.ofAdd 1)

/-- **The loops of a cocharacter** are the images of the powers of the coordinate, as points of the
multiplicative group. -/
theorem exists_coordinatePower (H : Type u) [CommRing H] [HopfAlgebra k H] (A : CommAlgCat.{u} k)
    (n : ℕ) : ∃ u : puncturedDiscOver k A ⟶ lineUnits k,
      (∀ l : discOver k A ⟶ lineMonoid k,
        lineMonoidEquiv (A := PowerSeries A) l = PowerSeries.X ^ n →
          puncturedDiscInclusion k A ≫ l = u ≫ lineUnitsInclusion k) ∧
      ∀ ν : H →ₐc[k] AddMonoidAlgebra k ℤ, u ≫ groupMap ν =
        loopSection k H A (constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n)) := by
  let g := constantLoop k (AddMonoidAlgebra k ℤ) A (AffineGrassmannian.tPow k _ (.id k _))
  refine ⟨loopSection k (AddMonoidAlgebra k ℤ) A (g ^ n), fun l hl ↦ ?_, fun ν ↦ ?_⟩
  · apply (lineMonoidEquiv (A := LaurentSeries A)).injective
    refine (lineMonoidEquiv_comp (LaurentSeries.ofPowerSeriesAlgHom k A) l).trans (Eq.trans ?_
      (lineMonoidEquiv_comp (g ^ n).val.ofConv (lineUnitsInclusion k)).symm)
    rw [hl, lineMonoidEquiv_lineUnitsInclusion, pow_apply_single, map_pow]
    have h : LaurentPolynomial.toLaurentSeriesAlgHom k (.single 1 1) = HahnSeries.single 1 1 := by
      simp only [LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single]
      rw [Algebra.smul_def, map_one, one_mul]
      rfl
    refine congrArg (· ^ n) (HahnSeries.ofPowerSeries_X.trans
      ((congrArg (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k A)) h).trans ?_).symm)
    refine HahnSeries.ext (funext fun m ↦ ?_)
    rw [LaurentSeries.coeff_mapCoeffAlgHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  · have h : Points.comap ν (g ^ n) = constantLoop k H A (AffineGrassmannian.tPow k H ν ^ n) := by
      rw [map_pow, constantLoop, map_pow]
      exact congrArg (· ^ n) (Units.ext (WithConv.ext (AlgHom.ext fun x ↦ rfl)))
    rw [← h]
    exact (algHomEquivSpec_comp _ _).symm

end Loops

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {P : BunPoint X (hopfGroup k H)} {I : Type u} [Fintype I]
  {A : CommAlgCat.{u} k} {y : I → (testScheme P.algebra ⟶ X)}

/-- **A modification has the class of a loop** exactly when the modified bundle has a section on the
disc to which the loop moves the frame. -/
theorem FramedPoint.hasClass_loopTorsorClass_iff {F : FramedPoint P} {M : Modification A y P.torsor}
    {g : LoopGroup k H A} : F.HasClass M (loopTorsorClass k H A g) ↔
      ∃ (t : puncturedDiscOver k A ⟶ (P.torsor.pullback (offToBase y M.map)).tot)
        (τ : discOver k A ⟶ M.source.tot),
        t ≫ P.torsor.pullbackFst (offToBase y M.map) =
          seriesOff F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) ≫ F.band M.map ∧
        τ ≫ M.source.proj = seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) ≫
          pointDiscι (movedPoint F.point M.map) ∧
        lift (t ≫ M.off.hom) (loopSection k H A g) ≫ M.source.act =
          puncturedDiscInclusion k A ≫ τ := by
  let on := seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn M.map)
  let off := seriesOff F.isAffineOpen F.isCoordinate (F.isDiscIn M.map)
  let j := functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map)))
  have hj : off ≫ j = puncturedDiscInclusion k A ≫ on := seriesOff_comp _ _ _
  have hd (g : LoopGroup k H A) : off ≫ discLoop F.isAffineOpen F.isCoordinate
      (F.isDiscIn M.map) g = loopSection k H A g := IsIso.hom_inv_id_assoc _ _
  constructor
  · rintro ⟨t, a, m, ht, h, hc⟩
    obtain ⟨s, hs, e⟩ := TrivialisedTorsor.exists_section_of_toClass_eq
      ((bijective_seriesClass _ _ _).1 (hc.trans (seriesClass_discLoop F.isAffineOpen
        F.isCoordinate (F.isDiscIn M.map) g).symm))
    have e' : lift (off ≫ j ≫ s) (loopSection k H A g⁻¹) ≫ a.torsor.act = off ≫ a.triv := by
      rw [← e, comp_lift_assoc, hd]
    have h' : (off ≫ t) ≫ M.off.hom = lift (puncturedDiscInclusion k A ≫ on ≫ s ≫ m.hom)
        (loopSection k H A g⁻¹) ≫ M.source.act := by
      rw [Category.assoc, ← h, ← Category.assoc off, ← e', ← Tori.lift_act_mapOver,
        ← Category.assoc off, hj]
      simp only [Category.assoc]
    refine ⟨off ≫ t, on ≫ s ≫ m.hom, by rw [Category.assoc, ht], ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, m.isPullback.w, ← Category.assoc s, hs, Category.id_comp]
    · rw [h', lift_loopSection_mul, inv_mul_cancel, lift_loopSection_one]
  · rintro ⟨t, τ, ht, hτ, h⟩
    refine ⟨inv off ≫ t, .ofSection j (discLoop F.isAffineOpen F.isCoordinate
      (F.isDiscIn M.map) g⁻¹), M.source.ofPoint (inv on ≫ τ) ?_, ?_, ?_,
        seriesClass_discLoop _ _ _ _⟩
    · rw [Category.assoc, hτ, IsIso.inv_hom_id_assoc]
    · rw [Category.assoc, ht, IsIso.inv_hom_id_assoc]
    · have e : (puncturedDiscInclusion k A ≫ on) ≫ inv on ≫ τ =
          lift (t ≫ M.off.hom) (loopSection k H A g) ≫ M.source.act := by
        rw [Category.assoc, IsIso.hom_inv_id_assoc, h]
      have e' : off ≫ lift j (discLoop F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) g⁻¹) ≫
          lift (fst _ _ ≫ inv on ≫ τ) (snd _ _) ≫ M.source.act = t ≫ M.off.hom := by
        rw [comp_lift_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc,
          ← Category.assoc off, hj, e, hd, lift_loopSection_mul, mul_inv_cancel,
          lift_loopSection_one]
      rw [← cancel_epi off]
      exact e'.trans (by rw [Category.assoc, IsIso.hom_inv_id_assoc])

end SatakeTheory.MainEquivalence

end
