import Canon.Lemmas.MainEquivalence.Covectors.TangentLifts
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ValuesAlong
import Canon.Lemmas.MainEquivalence.Hecke.DeformedValues
import Canon.Lemmas.MainEquivalence.Hecke.LoopDeformationValues
import Canon.Lemmas.MainEquivalence.Hecke.VersalDeformations
import Canon.Lemmas.MainEquivalence.Levels.ConjugateArcs
import Canon.Lemmas.MainEquivalence.Nilpotency.Power
import Canon.Lemmas.MainEquivalence.Uniformisation.FormDetermines

/-!
# Covectors that agree along changed versal bundles are moved

Let `ξ` be a covector at a bundle of a family with a versal section at a moving point, and change
the family by a loop `g` of bounded level.  A covector on the changed bundle that has, along the
tangent vectors which fix `g`, the values of `ξ` minus the motion of the point times `c`, is moved
from `ξ` by `g`; and if the point moves, `c` is the value of `ξ` on the velocity of `g`.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_isMoved`: for every motion of the point.
* `SatakeTheory.MainEquivalence.exists_hom_isMoved_of_motion`: for a motion of speed one.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsSpectral LaurentSeries Opposite
open DerivedGeometry.ClassicalPrestack
open scoped LaurentSeries PowerSeries TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

theorem toDualNumbers_ofDualNumbers {C K : CommAlgCat.{u} k} (f : C ⟶ K) :
    (f ≫ toDualNumbers K) ≫ ofDualNumbers K = f :=
  CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- Tangent vectors that vanish on an algebra do not move its loops. -/
theorem map_expansionAlong_eq {B S K : CommAlgCat.{u} k} {ρ' : B ⟶ S} {e : S ⟶ K}
    {D : tangentVectors e.hom} (hD : ∀ b, D.1 (ρ'.hom b) = 0) {g : LoopGroup k H B}
    {g₁ : LoopGroup k H K} (hg : (loopGroupPresheaf k H).map (ρ' ≫ e) g = g₁) :
    pointsMap k H (mapCoeffAlgHom (expansionAlong e.hom D)) ((loopGroupPresheaf k H).map ρ' g) =
      pointsMap k H (mapCoeffAlgHom (toDualNumbers K).hom) g₁ * tangentLoop 0 := by
  subst hg
  have h : tangentLoop (0 : tangentSpace k H K⸨X⸩) = 1 :=
    mul_eq_left.1 ((tangentLoop_add 0 0).symm.trans (congrArg _ (add_zero 0)))
  rw [h, mul_one]
  refine Points.toAlgHom_injective (AlgHom.ext fun x => HahnSeries.ext (funext fun i => ?_))
  exact TrivSqZeroExt.ext (fst_expansionAlong e.hom D _)
    ((snd_expansionAlong e.hom D _).trans (hD _))

section Algebra

variable {K M : Type*} [CommRing K] [AddCommGroup M] {f f₀ : M →+ K} {A : M → M}
  {v w x w₁ : M} {a b c : K}

/-- The values on an integral vector `w` drop out. -/
theorem sub_mul_eq_of_additive (hA : ∀ v w, A (v + w) = A v + A w)
    (h : f₀ (v + w) - b * c = f (A (v + w) + 0 - x)) (hb : b = a) (hx : f x = b * f w₁)
    (hw : f (A w) = 0) (hw' : f₀ w = 0) : f₀ v - a * c = f (A v) - a * f w₁ := by
  subst hb
  rwa [map_sub f, hx, add_zero, hA, map_add f, hw, map_add f₀, hw', add_zero, add_zero] at h

theorem eq_of_sub_mul_eq {p q d : K} (h : p - a * c = q - a * d) (ha : a = 0) : p = q := by
  subst ha
  rwa [zero_mul, zero_mul, sub_zero, sub_zero] at h

end Algebra

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  {ht : IsUniformizerAt y t} [Algebra.FiniteType k H]

/-- Covectors vanish on arcs that are the unit to high order, conjugated by a loop of bounded
level. -/
theorem loopForm_of_hasLevel {R : OffPoint (hopfGroup k H) (pointCover ht)} (F : Glueing R)
    (Φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun) {ρ : MatrixRealisation k H} {N m : ℕ}
    (hm : 2 * N ≤ m) {g : LoopGroup k H R.algebra} (hg : OneLabel.HasLevel ρ N g)
    {w : tangentSpace k H R.algebra⟦X⟧}
    (hw : OneLabel.truncateArc H (dualNumbers R.algebra) m (tangentArc w) = 1) :
    F.loopForm Φ (tangentAdjoint g (integral w)) = 0 := by
  obtain ⟨a, ha⟩ := OneLabel.HasLevel.conj_mem_range (hg.map (toDualNumbers R.algebra).hom) hm hw
  rw [← tangentLoop_integral] at ha
  exact Glueing.loopValue_toDisc Φ ((loopSection_toLoopGroup k H _ a).symm.trans
    (congrArg _ (ha.trans (tangentLoop_tangentAdjoint g (integral w)).symm))) _

variable [Algebra.FinitePresentation k H] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {P E Q : BunPoint X (hopfGroup k H)}
  {n : P ⟶ E} {r : DiscFrame ht E} {C : CommAlgCat.{u} k} {ν : testScheme C ⟶ X}
  {hν : ⊤ ≤ ν.left ⁻¹ᵁ V} {η : C ⟶ P.algebra} {σ : PointSection P (pointUnder ν (Under.mk η))}
  {ρ : MatrixRealisation k H} {N m : ℕ} (hσ : σ.IsVersal hν hV hs m) (hm : 2 * N ≤ m)
  (hr : r.hom ≫ n.torsor.hom =
    discOverMap n.map ≫ σ.series hV hs (x := pointUnder ν (Under.mk η)) fun _ _ => hν trivial)
  {hy : ratPointImage y ∈ V} (hst : X.left.presheaf.germ V _ hy s = t)
  (hn : testHom n.map ≫ pointUnder ν (Under.mk η) = toUnit _ ≫ y)
  {B : CommAlgCat.{u} k} {ρ' : B ⟶ Q.algebra} {σ' : P.algebra ⟶ Q.algebra}
  (hsm : (Algebra.TensorProduct.productMap ρ'.hom σ'.hom).toRingHom.Smooth)
  {g : LoopGroup k H B} (hgN : OneLabel.HasLevel ρ N g)
  (hg : IsChangedBy hV hs (x := pointUnder ν (Under.mk η)) (fun _ _ => hν trivial) σ σ'
    ((loopGroupPresheaf k H).map ρ' g))
  {e : Q.algebra ⟶ E.algebra} (he : σ' ≫ e = n.map) {g₁ : LoopGroup k H E.algebra}
  (hg₁ : (loopGroupPresheaf k H).map (ρ' ≫ e) g = g₁)
  (F : Glueing (r.offPoint.move (loopSection k H E.algebra g₁)))
  {ξ : Covector (X := bunStack X (hopfGroup k H)) E} {c : E.algebra}
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme P.algebra))
    (testHom n.map)}
  (hθ : ∀ (D : tangentVectors n.map.hom) (a : E.algebra), ξ.toFun n D = a →
    θ.toFun (toPoint n.map) D =
      a - D.1 (curveValue (pointUnder ν (Under.mk η)) (fun _ _ => hν trivial) s) * c)

include hσ hm hr hst hn hsm hgN hg he hg₁ hθ

/-- **Covectors that agree along changed versal bundles are moved**, and the value of the covector
on the velocity of the loop is `c` if the point moves. -/
theorem exists_hom_isMoved : ∃ u : Q ⟶ F.toBun, u.map = e ∧
    ∀ Φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun,
      AgreesAlong (W := bunStack X (hopfGroup k H)) ρ' σ' u Φ θ →
        IsMoved r ξ g₁ Φ ∧ ∀ b : C ⟶ dualNumbers E.algebra,
          b ≫ ofDualNumbers E.algebra = η ≫ n.map →
            (b.hom (curveValue ν hν s) : DualNumber E.algebra).snd *
                loopForm r ξ (velocity (derivationT k E.algebra) g₁) =
              (b.hom (curveValue ν hν s) : DualNumber E.algebra).snd * c := by
  obtain ⟨u, hu, h⟩ := exists_hom_toFun_eq hg hr hst hn he (g₀ := g₁) (by rw [← hg₁]; rfl) F
  refine ⟨u, hu, fun Φ hΦ => ?_⟩
  subst hu
  let f : tangentSpace k H E.algebra⸨X⸩ →+ E.algebra := F.loopForm Φ
  let f₀ : tangentSpace k H E.algebra⸨X⸩ →+ E.algebra := loopForm r ξ
  let w₁ := tangentAdjoint g₁⁻¹ (velocity (derivationT k E.algebra) g₁)
  -- the value of a deformation of the chart that does not move the loop
  have key (v : tangentSpace k H E.algebra⸨X⸩) {b : C ⟶ dualNumbers E.algebra}
      (hb : b ≫ ofDualNumbers E.algebra = η ≫ n.map) :
      f₀ v - (b.hom (curveValue ν hν s) : DualNumber E.algebra).snd * c =
        f (tangentAdjoint g₁⁻¹ v) -
          (b.hom (curveValue ν hν s) : DualNumber E.algebra).snd * f w₁ := by
    obtain ⟨D', w, hD', hw, hd⟩ := exists_isDeformedBy_of_isVersal hσ hr hst hn v hb
    obtain ⟨D, hD, hDD'⟩ := exists_tangentVector_along (W := bunStack X (hopfGroup k H)) u
      hsm.formallySmooth he D'
    have h₁ := h D D' (v + integral w) 0 hDD' hd
      (map_expansionAlong_eq (e := u.map) (D := D) hD hg₁) Φ
    have h₂ : (Φ.toFun u D : E.algebra) = θ.toFun (toPoint n.map) D' := hΦ D D' hD hDD'
    have h₃ := hθ D' _ (hd.toFun_eq ξ)
    have h₄ : D'.1 (curveValue (pointUnder ν (Under.mk η)) (fun _ _ => hν trivial) s) =
        (b.hom (curveValue ν hν s) : DualNumber E.algebra).snd := by
      rw [← hD']
      exact congrArg D'.1 (map_curveValue (φ := η) rfl hν (fun _ _ => hν trivial) s).symm
    have hg' : OneLabel.HasLevel ρ N g₁ := hg₁ ▸ hgN.map (ρ' ≫ u.map).hom
    exact sub_mul_eq_of_additive (map_add (tangentAdjoint g₁⁻¹))
      (h₃.symm.trans ((h₂.symm.trans h₁).trans (loopForm_discFrame F Φ _))) h₄
      (F.loopForm_smul Φ _ _)
      (loopForm_of_hasLevel F Φ hm (g := g₁⁻¹) ⟨hg'.2, (inv_inv g₁).symm ▸ hg'.1⟩ hw)
      ((Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj).loopForm_integral ξ w)
  have h₀ (v : tangentSpace k H E.algebra⸨X⸩) : f₀ v = f (tangentAdjoint g₁⁻¹ v) :=
    eq_of_sub_mul_eq (key v (toDualNumbers_ofDualNumbers (η ≫ n.map))) rfl
  refine ⟨fun v => ?_, fun b hb => ?_⟩
  · exact (loopForm_discFrame F Φ v).trans
      ((congrArg f (tangentAdjoint_inv_tangentAdjoint g₁ v)).symm.trans
        (h₀ (tangentAdjoint g₁ v)).symm)
  · have h₁ := key 0 hb
    rw [h₀, sub_right_inj] at h₁
    exact (congrArg (_ * ·) (h₀ _)).trans h₁.symm

/-- **Covectors that agree along changed versal bundles with a moving point**: if the point has a
motion of speed one, the value of the covector on the velocity of the loop is `c`. -/
theorem exists_hom_isMoved_of_motion {b : C ⟶ dualNumbers E.algebra}
    (hb : b ≫ ofDualNumbers E.algebra = η ≫ n.map)
    (hb₁ : (b.hom (curveValue ν hν s) : DualNumber E.algebra).snd = 1) :
    ∃ u : Q ⟶ F.toBun, u.map = e ∧ ∀ Φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun,
      AgreesAlong (W := bunStack X (hopfGroup k H)) ρ' σ' u Φ θ →
        IsMoved r ξ g₁ Φ ∧ loopForm r ξ (velocity (derivationT k E.algebra) g₁) = c :=
  let ⟨u, hu, h⟩ := exists_hom_isMoved hσ hm hr hst hn hsm hgN hg he hg₁ F hθ
  ⟨u, hu, fun Φ hΦ => ⟨(h Φ hΦ).1, by simpa only [hb₁, one_mul] using (h Φ hΦ).2 b hb⟩⟩

end SatakeTheory.MainEquivalence
