/-
The peripheral action does not see the orientation of the knot.
-/
import Canon.Skein.PeripheralAction
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.EvenTransfer
import Canon.Lemmas.Skein.MeridianOperator.TubeOrientation
import Canon.Lemmas.Skein.TorusPowerBasis
import Canon.Lemmas.Skein.TorusSlopeSigns
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.PeripheralCircles
import Canon.Lemmas.Skein.PeripheralAction.Existence

/-!
# The peripheral action and the reversal of the knot

Reversing a knot composes its collar with the hyperelliptic involution `(a, b) ↦ (a⁻¹, b⁻¹)` of
the torus.  That involution fixes every slope curve as a set, so it induces the identity of the
skein algebra of the torus, and the knot and its reverse have the same peripheral action.

## Main results

* `Skein.mapAlgEquiv_torusInversion`: the involution induces the identity.
* `Skein.IsKnotPeripheralAction.map_reverse`: the inclusion of the complement of the reversed knot
  intertwines the two actions.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The hyperelliptic involution `(a, b) ↦ (a⁻¹, b⁻¹)` of the torus. -/
def torusInversion :
    (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) where
  toEquiv := Equiv.inv (Circle × Circle)
  contMDiff_toFun := (contMDiff_inv (𝓡 1) ∞).prodMap (contMDiff_inv (𝓡 1) ∞)
  contMDiff_invFun := (contMDiff_inv (𝓡 1) ∞).prodMap (contMDiff_inv (𝓡 1) ∞)

/-- The hyperelliptic involution in coordinates. -/
theorem torusInversion_apply (x : Circle × Circle) : torusInversion x = (x.1⁻¹, x.2⁻¹) := rfl

/-- The hyperelliptic involution preserves the orientation of the torus. -/
theorem preserves_torusInversion :
    Surface.torusOrientation.Preserves Surface.torusOrientation torusInversion := by
  intro x
  have hinv : ∀ z, MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => z⁻¹) z := fun z =>
    (contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero
  have h := Manifold.Orientation.PreservesAt.prodMap (Surface.reverses_circleOrientation_inv x.1)
    (Surface.reverses_circleOrientation_inv x.2) (hinv _) (hinv _)
  rw [Manifold.Orientation.neg_prod_neg] at h
  exact h

/-- The hyperelliptic involution maps every slope curve onto itself. -/
theorem image_torusInversion_torusCurve (p q : ℤ) :
    torusInversion '' torusCurve p q = torusCurve p q := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z⁻¹, by simp [torusInversion_apply]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z⁻¹ ^ p, z⁻¹ ^ q), ⟨z⁻¹, rfl⟩, by simp [torusInversion_apply]⟩

/-- **The hyperelliptic involution induces the identity** of the skein algebra of the torus. -/
theorem mapAlgEquiv_torusInversion {R : Type*} [CommRing R] {A : Rˣ}
    (x : SkeinAlgebra Surface.torusOrientation R A) :
    SkeinAlgebra.mapAlgEquiv (R := R) (A := A) torusInversion preserves_torusInversion x = x := by
  obtain ⟨b, hb⟩ := exists_basis_torusPower R A
  suffices h : (SkeinAlgebra.mapAlgEquiv (R := R) (A := A) torusInversion
      preserves_torusInversion).toLinearMap = LinearMap.id from LinearMap.congr_fun h x
  refine b.ext fun i => ?_
  rw [hb, LinearMap.id_apply]
  cases i with
  | none => simp [torusPower]
  | some v =>
    show SkeinAlgebra.mapAlgEquiv torusInversion preserves_torusInversion (_ ^ _) = _ ^ _
    rw [map_pow, SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint _ _
      (fun _ => BoundarylessManifold.isInteriorPoint) _, image_torusInversion_torusCurve]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The collar of the tube of the reversed knot is, in the sphere, that of the tube composed with
the hyperelliptic involution. -/
theorem coe_tubeCollar_rev (T : Knot.Tube K) (p : (Circle × Circle) × ℝ) :
    (tubeCollar T.rev p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      tubeCollar T (torusInversion p.1, p.2) := by
  obtain ⟨⟨a, b⟩, t⟩ := p
  obtain ⟨x, rfl⟩ := Circle.exp_surjective a
  obtain ⟨y, rfl⟩ := Circle.exp_surjective b
  rw [torusInversion_apply, ← Circle.exp_neg, ← Circle.exp_neg, coe_tubeCollar_exp,
    coe_tubeCollar_exp, Knot.Tube.rev_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 4
  simp

/-- A tube of the reversed knot is zero-framed when the tube it reflects is. -/
theorem isZeroFramed_rev {T : Knot.Tube K} (hT : T.IsZeroFramed) : T.rev.IsZeroFramed := by
  intro i
  have hcar : (T.rev.parallel i).carrier = (T.parallel i).carrier := by
    ext x
    simp only [Knot.Link.mem_carrier]
    constructor
    · rintro ⟨j, t, rfl⟩
      exact ⟨j, -t, by show T i (-t, 1) = T.rev i (t, 1); simp⟩
    · rintro ⟨j, t, rfl⟩
      exact ⟨j, -t, by show T.rev i (-t, 1) = T i (t, 1); simp⟩
  have key : ∀ S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), S = range (K i) →
      ∀ (b : ↥Sᶜ) (γ : Path b b),
        (∀ s : unitInterval, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          T.rev.parallel i 0 (2 * Real.pi * s)) →
        Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
    rintro S rfl b γ hγ
    exact (Knot.Tube.abelianization_of_eq_one_iff_of_carrier_eq i hcar γ (T.parallelLoop i) hγ
      fun _ => rfl).2 (hT i)
  refine key _ ?_ _ (T.rev.parallelLoop i) fun _ => rfl
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, (Knot.Link.reverse_apply K i t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by rw [Knot.Link.reverse_apply, neg_neg]⟩

/-- For a subset of the manifold given in two ways, the inclusion intertwines the peripheral
actions along two collars that differ by the hyperelliptic involution. -/
theorem map_peripheralAction_of_eq {U V : TopologicalSpace.Opens
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hUV : U = V)
    {e : (Circle × Circle) × ℝ → U} {e' : (Circle × Circle) × ℝ → V}
    (he : ∀ p, (e p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      e' (torusInversion p.1, p.2))
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h : IsCollarOfEnd Surface.torusOrientation (o.restrictOpens U) e)
    (h' : IsCollarOfEnd Surface.torusOrientation (o.restrictOpens V) e')
    (R : Type*) [CommRing R] (A : Rˣ) (w : QuantumTorus.symmetricSubalgebra A detForm)
    (v : SkeinModule (o.restrictOpens U) R A) :
    SkeinModule.map (o.restrictOpens U) (o.restrictOpens V) R A
        (fun x => ⟨x.1, hUV ▸ x.2⟩) (peripheralAction h R A w v) =
      peripheralAction h' R A w
        (SkeinModule.map (o.restrictOpens U) (o.restrictOpens V) R A
          (fun x => ⟨x.1, hUV ▸ x.2⟩) v) := by
  subst hUV
  have hid : (fun x : U => (⟨x.1, x.2⟩ : U)) = id := rfl
  rw [hid, SkeinModule.map_id]
  simp only [LinearMap.id_apply]
  have heq : e = e' ∘ Prod.map torusInversion (id : ℝ → ℝ) := funext fun p => Subtype.ext (he p)
  subst heq
  show collarAction h R A _ v = collarAction h' R A _ v
  rw [h'.collarAction_comp_prodMap R A torusInversion preserves_torusInversion,
    mapAlgEquiv_torusInversion]

/-- **The peripheral action does not depend on the orientation of the knot**: the inclusion of
the complement of the reversed knot intertwines the action of the reversed knot with that of the
knot. -/
theorem IsKnotPeripheralAction.map_reverse {R : Type*} [CommRing R] {A : Rˣ} {ρ ρ'}
    (hρ : IsKnotPeripheralAction (R := R) K A ρ)
    (hρ' : IsKnotPeripheralAction (R := R) K.reverse A ρ')
    (hc : ∀ x, x ∈ K.reverse.complement → x ∈ K.complement)
    (w : QuantumTorus.symmetricSubalgebra A detForm) (v : KnotSkeinModule K.reverse R A) :
    SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.reverse.complement)
        ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A
        (fun x => ⟨x.1, hc x.1 x.2⟩) (ρ' w v) =
      ρ w (SkeinModule.map ((Manifold.sphereOrientation 3).restrictOpens K.reverse.complement)
        ((Manifold.sphereOrientation 3).restrictOpens K.complement) R A
        (fun x => ⟨x.1, hc x.1 x.2⟩) v) := by
  obtain ⟨T, hT, h, rfl⟩ := hρ
  have hUV : K.reverse.complement = K.complement :=
    TopologicalSpace.Opens.ext (congrArg compl (Knot.Link.carrier_reverse K))
  have h' : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens K.reverse.complement) (tubeCollar T.rev) := by
    have key : ∀ (U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (_ : U = K.complement) (e : (Circle × Circle) × ℝ → U),
        (∀ p, (e p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          tubeCollar T (torusInversion p.1, p.2)) →
        IsCollarOfEnd Surface.torusOrientation
          ((Manifold.sphereOrientation 3).restrictOpens U) e := by
      rintro U rfl e he
      rw [show e = tubeCollar T ∘ Prod.map torusInversion (id : ℝ → ℝ) from
        funext fun p => Subtype.ext (he p)]
      exact h.comp_prodMap torusInversion preserves_torusInversion
    exact key _ hUV _ (coe_tubeCollar_rev T)
  obtain rfl := hρ'.unique ⟨T.rev, isZeroFramed_rev hT, h', rfl⟩
  exact map_peripheralAction_of_eq hUV (coe_tubeCollar_rev T) _ h' h R A w v

end Skein

end
