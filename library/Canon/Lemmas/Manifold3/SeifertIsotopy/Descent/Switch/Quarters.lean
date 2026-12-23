/-
The fundamental group of a space that consists of four simply connected quarters.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Quarters with six corners

Four simply connected sets, indexed by two signs, share six corners. Two of them that differ in
the second sign meet in three seams, two that differ in the first sign in three walls, each
running between two corners. Loops at the first corner that go out in a quarter and back in the
first quarter give coordinates on the fundamental group, and a continuous map is known on it from
the images of one path in each quarter to each corner.

## Main definitions

* `Manifold3.SeifertIsotopy.Quarters`: the quarters with their corners.
* `Manifold3.SeifertIsotopy.Quarters.classOf`, `Manifold3.SeifertIsotopy.Quarters.coef`

## Main results

* `Manifold3.SeifertIsotopy.Quarters.coef_seam`, `Manifold3.SeifertIsotopy.Quarters.coef_wall`
* `Manifold3.SeifertIsotopy.Quarters.classOf_eq_coef`
* `Manifold3.SeifertIsotopy.Quarters.mapHom_coef`,
  `Manifold3.SeifertIsotopy.Quarters.mapHom_coef_of_mapsTo`: the map on the fundamental group.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two paths in a simply connected set with the same ends are homotopic. -/
theorem _root_.IsSimplyConnected.mk_eq {Q : Set X} (hQ : IsSimplyConnected Q) {x y : X}
    {p q : Path x y} (hp : ∀ t, p t ∈ Q) (hq : ∀ t, q t ∈ Q) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  have := hQ.simplyConnectedSpace
  have hx : x ∈ Q := p.source ▸ hp 0
  have hy : y ∈ Q := p.target ▸ hp 1
  let lift : ∀ r : Path x y, (∀ t, r t ∈ Q) → Path (⟨x, hx⟩ : Q) ⟨y, hy⟩ := fun r hr =>
    { toFun := fun t => ⟨r t, hr t⟩
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  exact Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map ⟨_, continuous_subtype_val⟩)

/-- The first corner of the seam `k`. -/
def seamStart : Fin 3 → Fin 6 := ![1, 3, 5]

/-- The second corner of the seam `k`. -/
def seamEnd : Fin 3 → Fin 6 := ![2, 4, 0]

/-- The first corner of the wall `k`. -/
def wallStart : Fin 3 → Fin 6 := ![0, 2, 4]

/-- The second corner of the wall `k`. -/
def wallEnd : Fin 3 → Fin 6 := ![1, 3, 5]

/-- Four simply connected quarters with six corners, joined along seams and walls. -/
structure Quarters (X : Type*) [TopologicalSpace X] where
  /-- The quarter with the given signs. -/
  quarter : Bool → Bool → Set X
  /-- The corners. -/
  corner : Fin 6 → X
  simply : ∀ s t, IsSimplyConnected (quarter s t)
  corner_mem : ∀ s t c, corner c ∈ quarter s t
  seam : ∀ s k, JoinedIn (quarter s true ∩ quarter s false) (corner (seamStart k))
    (corner (seamEnd k))
  wall : ∀ t k, JoinedIn (quarter true t ∩ quarter false t) (corner (wallStart k))
    (corner (wallEnd k))

namespace Quarters

variable (S : Quarters X) {x y z : X}

/-- The first quarter. -/
abbrev base : Set X :=
  S.quarter true true

/-- A path in the first quarter from the first corner. -/
def spoke (hx : x ∈ S.base) : Path (S.corner 0) x :=
  ((S.simply true true).isPathConnected.joinedIn _ (S.corner_mem _ _ 0) _ hx).somePath

theorem spoke_mem (hx : x ∈ S.base) (t : unitInterval) : S.spoke hx t ∈ S.base :=
  JoinedIn.somePath_mem _ t

/-- The loop at the first corner through a path, run backwards, so that products follow paths. -/
def classOf (hx : x ∈ S.base) (hy : y ∈ S.base) (p : Path x y) :
    FundamentalGroup X (S.corner 0) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((S.spoke hy).trans (p.symm.trans (S.spoke hx).symm)))

theorem classOf_congr {hx : x ∈ S.base} {hy : y ∈ S.base} {p q : Path x y}
    (h : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q) :
    S.classOf hx hy p = S.classOf hx hy q := by
  simp only [classOf, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, h]

theorem classOf_trans (hx : x ∈ S.base) (hy : y ∈ S.base) (hz : z ∈ S.base) (p : Path x y)
    (q : Path y z) :
    S.classOf hx hz (p.trans q) = S.classOf hx hy p * S.classOf hy hz q := by
  show Path.Homotopic.Quotient.mk _ =
    Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.mk _)
  rw [Path.trans_symm]
  generalize S.spoke hx = a, S.spoke hy = b, S.spoke hz = c
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk c),
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm (.mk b)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem classOf_base (hx : x ∈ S.base) (hy : y ∈ S.base) {p : Path x y}
    (hp : ∀ t, p t ∈ S.base) : S.classOf hx hy p = 1 := by
  rw [FundamentalGroup.one_def, classOf]
  refine ((S.simply true true).mk_eq (q := Path.refl _) ?_ fun _ => S.corner_mem _ _ 0)
  refine forall_mem_range.1 ?_
  rw [Path.trans_range, Path.trans_range, Path.symm_range, Path.symm_range]
  rintro v (h | h | h) <;> obtain ⟨t, rfl⟩ := h
  exacts [S.spoke_mem _ t, hp t, S.spoke_mem _ t]

/-- A path in a quarter from the first corner to a corner. -/
def leg (s t : Bool) (c : Fin 6) : Path (S.corner 0) (S.corner c) :=
  ((S.simply s t).isPathConnected.joinedIn _ (S.corner_mem s t 0) _ (S.corner_mem s t c)).somePath

theorem leg_mem (s t : Bool) (c : Fin 6) (r : unitInterval) : S.leg s t c r ∈ S.quarter s t :=
  JoinedIn.somePath_mem _ r

/-- The class of the path in a quarter from the first corner to a corner. -/
def coef (s t : Bool) (c : Fin 6) : FundamentalGroup X (S.corner 0) :=
  S.classOf (S.corner_mem true true 0) (S.corner_mem true true c) (S.leg s t c)

theorem coef_base (c : Fin 6) : S.coef true true c = 1 :=
  S.classOf_base _ _ (S.leg_mem true true c)

/-- **A path in a quarter between corners** has the class given by the coefficients. -/
theorem classOf_eq_coef {s t : Bool} {c d : Fin 6} {p : Path (S.corner c) (S.corner d)}
    (hp : ∀ r, p r ∈ S.quarter s t) (hc : S.corner c ∈ S.base) (hd : S.corner d ∈ S.base) :
    S.classOf hc hd p = (S.coef s t c)⁻¹ * S.coef s t d := by
  rw [eq_inv_mul_iff_mul_eq, coef, coef, ← S.classOf_trans]
  refine S.classOf_congr ((S.simply s t).mk_eq ?_ (S.leg_mem s t d))
  refine forall_mem_range.1 ?_
  rw [Path.trans_range]
  rintro v (h | h) <;> obtain ⟨r, rfl⟩ := h
  exacts [S.leg_mem _ _ _ r, hp r]

theorem coef_corner_zero (s t : Bool) : S.coef s t 0 = 1 := by
  have h := S.classOf_eq_coef (s := s) (t := t) (c := 0) (d := 0) (p := Path.refl _)
    (fun _ => S.corner_mem _ _ 0) (S.corner_mem _ _ 0) (S.corner_mem _ _ 0)
  rw [inv_mul_cancel] at h
  rw [← h]
  exact S.classOf_congr ((S.simply s t).mk_eq (S.leg_mem s t 0) fun _ => S.corner_mem _ _ 0)

/-- **Across a seam** the two quarters agree. -/
theorem coef_seam (s : Bool) (k : Fin 3) :
    (S.coef s true (seamStart k))⁻¹ * S.coef s true (seamEnd k) =
      (S.coef s false (seamStart k))⁻¹ * S.coef s false (seamEnd k) := by
  have hp := (S.seam s k).somePath_mem
  rw [← S.classOf_eq_coef (fun r => (hp r).1) (S.corner_mem _ _ _) (S.corner_mem _ _ _),
    ← S.classOf_eq_coef (fun r => (hp r).2) (S.corner_mem _ _ _) (S.corner_mem _ _ _)]

/-- **Across a wall** the two quarters agree. -/
theorem coef_wall (t : Bool) (k : Fin 3) :
    (S.coef true t (wallStart k))⁻¹ * S.coef true t (wallEnd k) =
      (S.coef false t (wallStart k))⁻¹ * S.coef false t (wallEnd k) := by
  have hp := (S.wall t k).somePath_mem
  rw [← S.classOf_eq_coef (fun r => (hp r).1) (S.corner_mem _ _ _) (S.corner_mem _ _ _),
    ← S.classOf_eq_coef (fun r => (hp r).2) (S.corner_mem _ _ _) (S.corner_mem _ _ _)]

/-- The map on the fundamental groups, with the base points joined in the first quarter. -/
def mapHom (T : Quarters Y) (f : C(X, Y)) (h0 : f (S.corner 0) ∈ T.base) :
    FundamentalGroup X (S.corner 0) →* FundamentalGroup Y (T.corner 0) :=
  ((FundamentalGroup.fundamentalGroupMulEquivOfPath (T.spoke h0).symm).toMonoidHom).comp
    (FundamentalGroup.map f (S.corner 0))

/-- A path whose ends are renamed has the same class. -/
theorem classOf_cast {x' y' : X} (hx : x ∈ S.base) (hy : y ∈ S.base) (hx' : x' ∈ S.base)
    (hy' : y' ∈ S.base) (ex : x' = x) (ey : y' = y) (p : Path x y) :
    S.classOf hx' hy' (p.cast ex ey) = S.classOf hx hy p := by
  subst ex ey
  rfl

/-- A loop at the first corner has the class of its reverse. -/
theorem classOf_self (γ : Path (S.corner 0) (S.corner 0)) :
    S.classOf (S.corner_mem _ _ 0) (S.corner_mem _ _ 0) γ =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm) := by
  have hrefl : Path.Homotopic.Quotient.mk (S.spoke (S.corner_mem true true 0)) =
      Path.Homotopic.Quotient.refl _ :=
    (S.simply true true).mk_eq (S.spoke_mem _) fun _ => S.corner_mem _ _ 0
  rw [classOf, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm (S.spoke _), hrefl, Path.Homotopic.Quotient.refl_trans]
  exact congrArg _ (Path.Homotopic.Quotient.trans_refl (Path.Homotopic.Quotient.mk γ.symm))

/-- The induced map carries the class of a loop to that of its image. -/
theorem mapHom_classOf (T : Quarters Y) (f : C(X, Y)) (h0 : f (S.corner 0) ∈ T.base)
    (γ : Path (S.corner 0) (S.corner 0)) :
    S.mapHom T f h0 (S.classOf (S.corner_mem _ _ 0) (S.corner_mem _ _ 0) γ) =
      T.classOf h0 h0 (γ.map f.continuous) := by
  rw [classOf_self]
  show Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (T.spoke h0).symm))
    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (γ.symm.map f.continuous))
      (Path.Homotopic.Quotient.mk (T.spoke h0).symm)) = _
  rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  rfl

/-- The induced map keeps what represents a free loop. -/
theorem representsLoop_mapHom (T : Quarters Y) (f : C(X, Y)) (h0 : f (S.corner 0) ∈ T.base)
    {w : FundamentalGroup X (S.corner 0)} {c : C(Circle, X)}
    (h : FundamentalGroup.RepresentsLoop w c) :
    FundamentalGroup.RepresentsLoop (S.mapHom T f h0 w) (f.comp c) :=
  (FundamentalGroup.representsLoop_mulEquivOfPath_iff (T.spoke h0).symm).2 (h.map f)

/-- **A map on the fundamental group.** Its value on a coefficient is read from the image of one
path in the quarter and of one in the first quarter. -/
theorem mapHom_coef (T : Quarters Y) (f : C(X, Y)) (h0 : f (S.corner 0) ∈ T.base) {s t : Bool}
    {c : Fin 6} (hc : f (S.corner c) ∈ T.base) {p p₀ : Path (S.corner 0) (S.corner c)}
    (hp : ∀ r, p r ∈ S.quarter s t) (hp₀ : ∀ r, p₀ r ∈ S.base) :
    S.mapHom T f h0 (S.coef s t c) =
      T.classOf h0 hc (p.map f.continuous) * (T.classOf h0 hc (p₀.map f.continuous))⁻¹ := by
  have hS : S.coef s t c =
      S.classOf (S.corner_mem _ _ 0) (S.corner_mem _ _ 0) (p.trans p₀.symm) := by
    rw [S.classOf_trans _ (S.corner_mem _ _ c), S.classOf_base _ _
      (p := p₀.symm) (fun r => hp₀ _), mul_one]
    exact S.classOf_congr ((S.simply s t).mk_eq (S.leg_mem s t c) hp)
  rw [hS, mapHom_classOf, Path.map_trans, T.classOf_trans _ hc, mul_right_inj,
    eq_inv_iff_mul_eq_one, ← T.classOf_trans, ← Path.map_trans]
  refine (T.classOf_congr (Path.Homotopic.Quotient.eq.2
    ((Path.Homotopic.symm_trans p₀).map f))).trans (T.classOf_base _ _ fun _ => ?_)
  exact hc

/-- **A map that keeps quarters and corners** acts on the coefficients by the two substitutions. -/
theorem mapHom_coef_of_mapsTo (T : Quarters Y) (f : C(X, Y)) (h0 : f (S.corner 0) ∈ T.base)
    {π : Bool → Bool → Bool × Bool} (hπ : ∀ s t, MapsTo f (S.quarter s t)
      (T.quarter (π s t).1 (π s t).2)) {κ : Fin 6 → Fin 6}
    (hκ : ∀ c, f (S.corner c) = T.corner (κ c)) (s t : Bool) (c : Fin 6) :
    S.mapHom T f h0 (S.coef s t c) =
      (T.coef (π s t).1 (π s t).2 (κ 0))⁻¹ * T.coef (π s t).1 (π s t).2 (κ c) *
        ((T.coef (π true true).1 (π true true).2 (κ 0))⁻¹ *
          T.coef (π true true).1 (π true true).2 (κ c))⁻¹ := by
  have hval : ∀ s t, T.classOf h0 ((hκ c).symm ▸ T.corner_mem true true (κ c))
      ((S.leg s t c).map f.continuous) =
        (T.coef (π s t).1 (π s t).2 (κ 0))⁻¹ * T.coef (π s t).1 (π s t).2 (κ c) := fun s t => by
    rw [← T.classOf_cast _ _ (T.corner_mem _ _ _) (T.corner_mem _ _ _) (hκ 0).symm (hκ c).symm
      ((S.leg s t c).map f.continuous)]
    exact T.classOf_eq_coef (fun r => hπ s t (S.leg_mem s t c r)) _ _
  rw [S.mapHom_coef T f h0 ((hκ c).symm ▸ T.corner_mem true true (κ c)) (S.leg_mem s t c)
    (S.leg_mem true true c), hval, hval]

/-- The quarters carried back by a homeomorphism. -/
def pullback (T : Quarters Y) (e : X ≃ₜ Y) : Quarters X where
  quarter s t := e ⁻¹' T.quarter s t
  corner c := e.symm (T.corner c)
  simply s t := by
    rw [← e.image_symm]
    exact ((e.symm.image _).toHomotopyEquiv.simplyConnectedSpace_iff).1 (T.simply s t)
  corner_mem s t c := by simp [T.corner_mem]
  seam s k := by
    have h := (T.seam s k).map e.symm.continuous
    rwa [image_inter e.symm.injective, e.image_symm] at h
  wall t k := by
    have h := (T.wall t k).map e.symm.continuous
    rwa [image_inter e.symm.injective, e.image_symm] at h

end Quarters

end Manifold3.SeifertIsotopy

end
