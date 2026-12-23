import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarEnds
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Tied loops and crossing loops under maps

How a map acts on tied loops, on loops that it fixes pointwise and on a crossing loop whose
segment it prolongs by a loop.

## Main results

* `Canon.AxisPunctures.mapOfEq_tieHom`, `Canon.AxisPunctures.mapOfEq_eq_self`;
* `Canon.AxisPunctures.exists_eq_tieHom_map`: a map inducing a homomorphism at other base points;
* `Canon.mapOfEq_crossingLoop`: a twist along a band multiplies the crossing loop.
-/

noncomputable section

open Set Function
open scoped Manifold
open Path.Homotopic (Quotient)

namespace Canon

namespace AxisPunctures

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x a : X}

/-- A conjugate as a tied loop. -/
theorem conj_eq_tieHom (G c : FundamentalGroup X x) :
    G * c * G⁻¹ = tieHom (FundamentalGroup.toPath G).symm c := by
  change _ = ((FundamentalGroup.toPath G).symm.trans c).trans
    (FundamentalGroup.toPath G).symm.symm
  have h : (FundamentalGroup.toPath G).symm.symm = FundamentalGroup.toPath G := inv_inv G
  rw [h, FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def,
    Path.Homotopic.Quotient.trans_assoc]

/-- The image of a tied loop is the image loop tied by the image of the path. -/
theorem mapOfEq_tieHom (f : C(X, Y)) {y : Y} (h : f a = y) (w : Quotient a x)
    (c : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f h (tieHom w c) =
      tieHom ((w.map f).cast h.symm rfl) (FundamentalGroup.map f x c) := by
  subst h
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  exact map_tie f w (FundamentalGroup.toPath c)

/-- A map fixing a loop pointwise fixes its class. -/
theorem mapOfEq_eq_self (f : C(X, X)) (h : f x = x) (p : Path x x) (hp : ∀ t, f (p t) = p t) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hp))

/-- Homeomorphisms are bijective on fundamental groups. -/
theorem bijective_mapOfEq_homeomorph (φ : X ≃ₜ Y) {y : Y} (h : φ x = y) :
    Bijective (FundamentalGroup.mapOfEq ⟨φ, φ.continuous⟩ h) := by
  subst h
  have e : FundamentalGroup.mapOfEq (⟨φ, φ.continuous⟩ : C(X, Y)) (rfl : φ x = φ x) =
      FundamentalGroup.map ⟨φ, φ.continuous⟩ x := MonoidHom.ext fun c =>
    (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  rw [e]
  exact (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    φ.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _

/-- A homomorphism which, tied to other base points and conjugated, is induced by a map is induced
by it up to the change of base point along a path. -/
theorem exists_eq_tieHom_map {x' : Y} {a' : Y}
    (θ : FundamentalGroup X x →* FundamentalGroup Y x') (u : Path a x) (u' : Path a' x')
    (G : FundamentalGroup Y a') (f : C(X, Y)) (hb : f a = a')
    (h : ∀ c, G⁻¹ * tieHom (Path.Homotopic.Quotient.mk u')
      (θ (tieHom (Path.Homotopic.Quotient.mk u.symm) c)) * G = FundamentalGroup.mapOfEq f hb c) :
    ∃ w : Path x' (f x), ∀ c,
      θ c = tieHom (Path.Homotopic.Quotient.mk w) (FundamentalGroup.map f x c) := by
  obtain ⟨w, hw⟩ := Path.Homotopic.Quotient.mk_surjective
    ((Path.Homotopic.Quotient.mk u').symm.trans ((FundamentalGroup.toPath G).symm.trans
      (((Path.Homotopic.Quotient.mk u).map f).cast hb.symm rfl)))
  refine ⟨w, fun c => ?_⟩
  have h1 := h (tieHom (Path.Homotopic.Quotient.mk u) c)
  rw [mapOfEq_tieHom, Path.Homotopic.Quotient.mk_symm, tieHom_symm_tieHom] at h1
  rw [← tieHom_symm_tieHom (Path.Homotopic.Quotient.mk u') (θ c),
    show tieHom (Path.Homotopic.Quotient.mk u') (θ c) =
      G * (G⁻¹ * tieHom (Path.Homotopic.Quotient.mk u') (θ c) * G) * G⁻¹ by group,
    h1, hw, conj_eq_tieHom]
  exact (congrArg (tieHom _) (tie_tie _ _ _)).trans (tie_tie _ _ _)

end AxisPunctures

open AxisPunctures

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- A map fixing the tying paths and prolonging the segment across a band by a power of the edge
multiplies the crossing loop by that power of the tied edge. -/
theorem mapOfEq_crossingLoop {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b) {u v : ℝ} {x : M}
    (f : C(M, M)) (hx : f x = x) (p : Path x (b (0, u))) (q : Path x (b (0, v)))
    (hp : ∀ t, f (p t) = p t) (hq : ∀ t, f (q t) = q t) (hu : f (b (0, u)) = b (0, u))
    (hv : f (b (0, v)) = b (0, v)) (m : ℤ)
    (hs : ((Path.Homotopic.Quotient.mk (bandSeg hb u v)).map f).cast hu.symm hv.symm =
      (Path.Homotopic.Quotient.mk (bandSeg hb u v)).trans (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandEdge hb v)) ^ m))) :
    FundamentalGroup.mapOfEq f hx
        (crossingLoop hb u v (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk q)) =
      tie (Path.Homotopic.Quotient.mk q) (Path.Homotopic.Quotient.mk (bandEdge hb v)) ^ m *
        crossingLoop hb u v (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk q) := by
  have hp' : ((Path.Homotopic.Quotient.mk p).map f).cast hx.symm hu.symm =
      Path.Homotopic.Quotient.mk p := by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hp))
  have hq' : ((Path.Homotopic.Quotient.mk q).symm.map f).cast hv.symm hx.symm =
      (Path.Homotopic.Quotient.mk q).symm := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hq _))
  have htr : ∀ {a b c : M} (ha : f a = a) (hb : f b = b) (hc : f c = c) (P : Quotient a b)
      (Q : Quotient b c), ((P.trans Q).map f).cast ha.symm hc.symm =
        ((P.map f).cast ha.symm hb.symm).trans ((Q.map f).cast hb.symm hc.symm) := by
    intro a b c ha hb hc P Q
    induction P, Q using Path.Homotopic.Quotient.ind₂ with | _ P Q => ?_
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => by
      simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs <;> rfl))
  rw [FundamentalGroup.mapOfEq_apply]
  simp only [crossingLoop, FundamentalGroup.fromPath]
  rw [htr hx hv hx, htr hx hu hv, hp', hq', hs]
  have hz : tie (Path.Homotopic.Quotient.mk q) (Path.Homotopic.Quotient.mk (bandEdge hb v)) ^ m =
      tieHom (Path.Homotopic.Quotient.mk q)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (bandEdge hb v)) ^ m) := by
    rw [map_zpow]
    rfl
  rw [hz, FundamentalGroup.mul_def]
  change _ = Path.Homotopic.Quotient.trans _ ((Path.Homotopic.Quotient.trans _ _).trans _)
  have hqq : ∀ {y : M} (z : Quotient (b (0, v)) y), (Path.Homotopic.Quotient.mk q).symm.trans
      ((Path.Homotopic.Quotient.mk q).trans z) = z := fun z => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc, hqq]

end Canon

end
