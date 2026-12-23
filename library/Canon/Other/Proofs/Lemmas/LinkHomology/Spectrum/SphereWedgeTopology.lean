import Canon.Other.Proofs.LinkHomology.Spectrum.BoxMap
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The topology of a wedge of spheres

A wedge of finitely many spheres is compact Hausdorff, and away from the base point a point of it
lies in the interior of a single cube.
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon.LinkHomology.SphereWedge

variable {k : ℕ} {X : Type}

/-- A weight that vanishes exactly on the boundary of the cube. -/
def cubeWeight (p : Fin k → I) : ℝ := ∏ i, (p i : ℝ) * (1 - p i)

theorem cubeWeight_eq_zero {p : Fin k → I} : cubeWeight p = 0 ↔ ∃ i, p i = 0 ∨ p i = 1 := by
  simp only [cubeWeight, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, mul_eq_zero,
    sub_eq_zero]
  refine exists_congr fun i => or_congr ?_ ?_
  · exact ⟨fun h => Subtype.ext h, fun h => by simp [h]⟩
  · exact ⟨fun h => Subtype.ext h.symm, fun h => by simp [h]⟩

open scoped Classical in
/-- The weight and the weighted coordinates of a point, for each sphere. -/
def weightedCoordinates (X : Type) (k : ℕ) :
    C(SphereWedge k X, (X → ℝ) × (X → Fin k → ℝ)) :=
  ⟨Quot.lift (Sum.elim
      (fun z : Σ _ : X, Fin k → I => (fun x => if x = z.1 then cubeWeight z.2 else 0,
        fun x i => if x = z.1 then cubeWeight z.2 * z.2 i else 0)) fun _ => 0) (by
    rintro _ _ ⟨⟨x, p⟩, rfl, rfl, hp⟩
    simp only [Sum.elim_inl, Sum.elim_inr, cubeWeight_eq_zero.2 hp]
    ext <;> simp), by
    refine continuous_quot_lift _ (continuous_sumElim.2 ⟨continuous_sigma fun x => ?_,
      continuous_const⟩)
    have hw : Continuous (cubeWeight (k := k)) :=
      continuous_finsetProd _ fun i _ => (continuous_subtype_val.comp (continuous_apply i)).mul
        (continuous_const.sub (continuous_subtype_val.comp (continuous_apply i)))
    refine (continuous_pi fun y => ?_).prodMk (continuous_pi fun y => continuous_pi fun i => ?_) <;>
      rcases eq_or_ne y x with rfl | h
    · simpa using hw
    · simpa [h] using continuous_const
    · simp only [↓reduceIte]
      exact hw.mul (continuous_subtype_val.comp (continuous_apply i))
    · simpa [h] using continuous_const⟩

open scoped Classical in
theorem weightedCoordinates_mk (x : X) (p : Fin k → I) :
    weightedCoordinates X k (mk x p) = (fun y => if y = x then cubeWeight p else 0,
      fun y i => if y = x then cubeWeight p * p i else 0) :=
  rfl

theorem weightedCoordinates_base : weightedCoordinates X k base = 0 := rfl

theorem mk_eq_base_iff {x : X} {p : Fin k → I} : mk x p = base ↔ ∃ i, p i = 0 ∨ p i = 1 := by
  classical
  refine ⟨fun h => cubeWeight_eq_zero.1 ?_, mk_eq_base⟩
  have := congrArg (weightedCoordinates X k) h
  rw [weightedCoordinates_mk, weightedCoordinates_base] at this
  simpa using congrFun (congrArg Prod.fst this) x

theorem eq_of_mk_eq {x y : X} {p q : Fin k → I} (h : mk x p = mk y q)
    (hp : mk x p ≠ base) : x = y ∧ p = q := by
  classical
  have hp' : cubeWeight p ≠ 0 := fun e => hp (mk_eq_base (cubeWeight_eq_zero.1 e))
  have := congrArg (weightedCoordinates X k) h
  simp only [weightedCoordinates_mk, Prod.mk.injEq] at this
  have hxy : x = y := by
    by_contra e
    exact hp' (by simpa [e] using congrFun this.1 x)
  subst hxy
  have hw : cubeWeight p = cubeWeight q := by simpa using congrFun this.1 x
  refine ⟨rfl, funext fun i => Subtype.ext ?_⟩
  have h2 : cubeWeight p * p i = cubeWeight q * q i := by
    simpa using congrFun (congrFun this.2 x) i
  rw [← hw] at h2
  exact mul_left_cancel₀ hp' h2

theorem exists_mk_or_eq_base (z : SphereWedge k X) : z = base ∨ ∃ x p, z = mk x p := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | u
    · exact .inr ⟨x, p, rfl⟩
    · exact .inl rfl

instance [Finite X] : CompactSpace (SphereWedge k X) :=
  inferInstanceAs (CompactSpace (Quot (SphereWedge.Rel k X)))

theorem t2Space : T2Space (SphereWedge k X) := by
  refine T2Space.of_injective_continuous (f := weightedCoordinates X k) (fun a b h => ?_)
    (weightedCoordinates X k).continuous
  classical
  have key : ∀ x p, weightedCoordinates X k (mk x p) = 0 → mk x p = base := fun x p e =>
    mk_eq_base (cubeWeight_eq_zero.1 (by
      rw [weightedCoordinates_mk] at e
      simpa using congrFun (congrArg Prod.fst e) x))
  rcases exists_mk_or_eq_base a with rfl | ⟨x, p, rfl⟩ <;>
    rcases exists_mk_or_eq_base b with rfl | ⟨y, q, rfl⟩
  · rfl
  · exact (key y q (h.symm.trans weightedCoordinates_base)).symm
  · exact key x p (h.trans weightedCoordinates_base)
  by_cases hp : cubeWeight p = 0
  · have hb := mk_eq_base (x := x) (cubeWeight_eq_zero.1 hp)
    rw [hb, key y q (h.symm.trans (hb ▸ weightedCoordinates_base))]
  simp only [weightedCoordinates_mk, Prod.mk.injEq] at h
  have hxy : x = y := by
    by_contra e
    exact hp (by simpa [e] using congrFun h.1 x)
  subst hxy
  have hw : cubeWeight p = cubeWeight q := by simpa using congrFun h.1 x
  congr 1
  funext i
  refine Subtype.ext (mul_left_cancel₀ hp ?_)
  have h2 : cubeWeight p * p i = cubeWeight q * q i := by
    simpa using congrFun (congrFun h.2 x) i
  rwa [← hw] at h2

end Canon.LinkHomology.SphereWedge

end
