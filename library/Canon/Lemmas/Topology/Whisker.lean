/-
A whisker at a cofibred base point: well-pointed models and the squares of formal suspensions.
-/
import Canon.Lemmas.Topology.Cofibred
import Canon.Lemmas.Topology.StableSteenrodInvariance

/-!
# Whiskers

The whiskered space of a pointed space `(X, x₀)` is `X` with an interval attached at `x₀` by its
end `0`, pointed at the other end.  It is well-pointed for every closed or open base point of
`X`, since the far part of the interval is a neighbourhood of the new base point that shrinks
onto it.  If the base point of `X` is cofibred, the map that shrinks the interval to `x₀` is a
homotopy equivalence of pointed spaces, by the homotopy extension property.  So a pointed space
with cofibred base point is pointed homotopy equivalent to a well-pointed one, and the Steenrod
squares of formal suspensions of such spaces are invariants of the stable homotopy type.

## Main definitions

* `Topology.Whisker x₀`: the space `X` with an interval attached at `x₀`.

## Main results

* `Topology.Whisker.isWellPointed`: the whiskered space is well-pointed.
* `Topology.Cofibred.exists_isWellPointed_basedHomotopyEquiv`: well-pointed models of pointed
  spaces with cofibred base points.
* `Topology.FormalSuspension.StablyEquivalent.exists_linearEquiv_sq_of_cofibred`: invariance of
  the Steenrod squares for cofibred base points.
-/

universe u

open unitInterval

namespace Topology

variable {X : Type u} [TopologicalSpace X]

/-- The space `X` with an interval attached at the point `x₀` by its end `0`. -/
abbrev Whisker (x₀ : X) : Type u :=
  Quot fun p q : X ⊕ I => p = Sum.inl x₀ ∧ q = Sum.inr 0

namespace Whisker

variable (x₀ : X)

/-- The space in its whiskered space. -/
def incl : C(X, Whisker x₀) :=
  ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- The interval in the whiskered space. -/
def arc : C(I, Whisker x₀) :=
  ⟨fun s => Quot.mk _ (Sum.inr s), continuous_quot_mk.comp continuous_inr⟩

/-- The interval starts at the point at which it is attached. -/
theorem arc_zero : arc x₀ 0 = incl x₀ x₀ :=
  (Quot.sound ⟨rfl, rfl⟩).symm

/-- Two maps, on the space and on the interval, that agree at the point of attachment give a
family of maps on the whiskered space, continuous in a parameter from a locally compact
space. -/
theorem exists_lift {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T] {Y : Type*}
    [TopologicalSpace Y] (f : C(T × X, Y)) (g : C(T × I, Y))
    (h : ∀ t, f (t, x₀) = g (t, 0)) :
    ∃ K : C(T × Whisker x₀, Y),
      (∀ t x, K (t, incl x₀ x) = f (t, x)) ∧ ∀ t s, K (t, arc x₀ s) = g (t, s) := by
  let G : T → X ⊕ I → Y := fun t => Sum.elim (fun x => f (t, x)) fun s => g (t, s)
  have hwd : ∀ (t : T) (p q : X ⊕ I), p = Sum.inl x₀ ∧ q = Sum.inr 0 → G t p = G t q := by
    rintro t p q ⟨rfl, rfl⟩
    exact h t
  refine ⟨⟨fun z => Quot.lift (G z.1) (hwd z.1) z.2, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have hG : Continuous fun z : (T × X) ⊕ (T × I) => Sum.elim f g z :=
    f.continuous.sumElim g.continuous
  convert hG.comp (Homeomorph.prodSumDistrib (X := T) (Y := X) (Z := I)).continuous using 1
  ext ⟨t, p⟩
  cases p <;> rfl

/-- A point of the whiskered space on the upper part of the interval is only that point. -/
theorem eq_arc_iff {s : I} (hs : s ≠ 0) (p : X ⊕ I) :
    (Quot.mk _ p : Whisker x₀) = arc x₀ s ↔ p = Sum.inr s := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  have e := congrArg (Quot.lift (fun q : X ⊕ I => q = Sum.inr s) (by
    rintro p q ⟨rfl, rfl⟩
    exact propext ⟨fun h => (Sum.inl_ne_inr h).elim,
      fun h => (hs (Sum.inr_injective h).symm).elim⟩)) h
  exact (iff_of_eq e).2 rfl

/-- **The whiskered space is well-pointed**, pointed at the free end of its interval. -/
theorem isWellPointed : (PointedTopCat.of (Whisker x₀) (arc x₀ 1)).IsWellPointed := by
  obtain ⟨K, hKi, hKa⟩ := exists_lift x₀ (T := I)
    ((incl x₀).comp ⟨Prod.snd, continuous_snd⟩) ((arc x₀).comp endsSqueeze) (fun t => by
      change incl x₀ x₀ = arc x₀ (endsSqueeze (t, 0))
      rw [endsSqueeze_zero_right, arc_zero])
  let V : Set (Whisker x₀) := {z | ∃ s : I, 2 / 3 < (s : ℝ) ∧ z = arc x₀ s}
  have hne : ∀ {s : I}, 2 / 3 < (s : ℝ) → s ≠ 0 := fun hs h => by
    rw [h] at hs
    norm_num at hs
  refine ⟨?_, V, K, ?_, ⟨1, by norm_num, rfl⟩, fun z => ?_, fun t => ?_, ?_, ?_⟩
  · refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
    convert (isClosedMap_inr _ (isClosed_singleton (x := (1 : I)))) using 1
    ext p
    exact ⟨fun h => ⟨1, rfl, ((eq_arc_iff x₀ one_ne_zero p).1 h).symm⟩,
      fun ⟨s, hs, h⟩ => by subst h; rw [show s = 1 from hs]; rfl⟩
  · refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    convert (isOpenMap_inr _ (isOpen_lt continuous_const
      (continuous_subtype_val (p := fun r : ℝ => r ∈ I)) : IsOpen {s : I | (2 / 3 : ℝ) < s}))
      using 1
    ext p
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, ((eq_arc_iff x₀ (hne hs) p).1 h).symm⟩,
      fun ⟨s, hs, h⟩ => ⟨s, hs, by subst h; rfl⟩⟩
  · induction z using Quot.ind with
    | mk p =>
      cases p with
      | inl x => exact hKi 0 x
      | inr s =>
        exact (hKa 0 s).trans (congrArg (arc x₀) (endsSqueeze_zero_left s))
  · exact (hKa t 1).trans (congrArg (arc x₀) (endsSqueeze_one_right t))
  · rintro t z ⟨s, hs, rfl⟩
    exact ⟨endsSqueeze (t, s), lt_coe_endsSqueeze t hs, hKa t s⟩
  · rintro z ⟨s, hs, rfl⟩
    exact (hKa 1 s).trans (congrArg (arc x₀) (endsSqueeze_one_left_of_gt hs))

/-- If the point `x₀` is cofibred, the whiskered space is pointed homotopy equivalent to the
space. -/
theorem nonempty_basedHomotopyEquiv (hx : Cofibred ({x₀} : Set X)) :
    Nonempty (ContinuousMap.BasedHomotopyEquiv x₀ (arc x₀ 1)) := by
  -- the map that shrinks the interval
  obtain ⟨C, hCi, hCa⟩ := exists_lift x₀ (T := PUnit.{1})
    (⟨Prod.snd, continuous_snd⟩ : C(PUnit.{1} × X, X)) (ContinuousMap.const _ x₀) fun _ => rfl
  let c : C(Whisker x₀, X) := C.comp ((ContinuousMap.const _ PUnit.unit).prodMk (.id _))
  have hci : ∀ x, c (incl x₀ x) = x := hCi PUnit.unit
  have hca : ∀ s, c (arc x₀ s) = x₀ := hCa PUnit.unit
  -- the inclusion, pushed along the interval at the base point
  obtain ⟨H, hH0, hHA, hHval⟩ := hx.exists_extension (incl x₀)
    ((arc x₀).comp ⟨Prod.snd, continuous_snd⟩ : C(({x₀} : Set X) × I, Whisker x₀)) (fun a => by
      obtain ⟨a, rfl : a = x₀⟩ := a
      exact arc_zero _)
  have hHpt : ∀ t, H (x₀, t) = arc x₀ t := fun t => hHA ⟨x₀, rfl⟩ t
  let g : C(X, Whisker x₀) := H.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const _ 1))
  refine ⟨⟨g, hHpt 1⟩, ⟨c, hca 1⟩, ?_, ?_⟩
  · refine ⟨⟨⟨⟨fun z => c (H (z.2, σ z.1)), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
      fun t x hx' => ?_⟩⟩
    · change c (H (x, σ 0)) = c (g x)
      rw [symm_zero]
      rfl
    · change c (H (x, σ 1)) = x
      rw [symm_one, hH0, hci]
    · obtain rfl : x = x₀ := hx'
      change c (H (x, σ t)) = x
      rw [hHpt, hca]
  · obtain ⟨K, hKi, hKa⟩ := exists_lift x₀ (T := I)
      (⟨fun z => H (z.2, σ z.1), by fun_prop⟩ : C(I × X, Whisker x₀))
      ((arc x₀).comp ⟨fun z => max z.2 (σ z.1), by fun_prop⟩) (fun t => by
        change H (x₀, σ t) = arc x₀ (max 0 (σ t))
        rw [hHpt, max_eq_right unitInterval.nonneg'])
    refine ⟨⟨⟨K, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩⟩
    · induction z using Quot.ind with
      | mk p =>
        cases p with
        | inl x =>
          refine (hKi 0 x).trans ?_
          change H (x, σ 0) = g (c (incl x₀ x))
          rw [hci, symm_zero]
          rfl
        | inr s =>
          refine (hKa 0 s).trans ?_
          change arc x₀ (max s (σ 0)) = g (c (arc x₀ s))
          rw [hca, symm_zero, max_eq_right unitInterval.le_one']
          exact (hHpt 1).symm
    · induction z using Quot.ind with
      | mk p =>
        cases p with
        | inl x =>
          refine (hKi 1 x).trans ?_
          change H (x, σ 1) = incl x₀ x
          rw [symm_one, hH0]
        | inr s =>
          refine (hKa 1 s).trans ?_
          change arc x₀ (max s (σ 1)) = arc x₀ s
          rw [symm_one, max_eq_left unitInterval.nonneg']
    · obtain rfl : z = arc x₀ 1 := hz
      refine (hKa t 1).trans ?_
      change arc x₀ (max 1 (σ t)) = arc x₀ 1
      rw [max_eq_left unitInterval.le_one']

end Whisker

/-- **Well-pointed models.**  A pointed space with cofibred base point is homotopy equivalent,
as a pointed space, to a well-pointed one: the space with a whisker at the base point. -/
theorem Cofibred.exists_isWellPointed_basedHomotopyEquiv {P : PointedTopCat.{u}}
    (hP : Cofibred ({P.pt} : Set P.right)) :
    ∃ Q : PointedTopCat.{u}, Q.IsWellPointed ∧
      Nonempty (ContinuousMap.BasedHomotopyEquiv P.pt Q.pt) :=
  ⟨PointedTopCat.of (Whisker P.pt) (Whisker.arc P.pt 1), Whisker.isWellPointed P.pt,
    Whisker.nonempty_basedHomotopyEquiv P.pt hP⟩

namespace FormalSuspension

open AlgebraicTopology

/-- Formal suspensions of the same degree of pointed homotopy equivalent spaces have isomorphic
reduced cohomology modulo 2, compatibly with the Steenrod squares. -/
theorem exists_linearEquiv_sq_of_basedHomotopyEquiv {P Q : PointedTopCat.{u}} (d : ℤ)
    (h : Nonempty (ContinuousMap.BasedHomotopyEquiv P.pt Q.pt)) :
    ∃ e : ∀ i : ℤ, (⟨P, d⟩ : FormalSuspension).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        (⟨Q, d⟩ : FormalSuspension).reducedCohomology (ZMod 2) (ZMod 2) i,
      ∀ (k : ℕ) (i : ℤ) (c : (⟨P, d⟩ : FormalSuspension).reducedCohomology (ZMod 2) (ZMod 2) i),
        e (i + k) (sq k ⟨P, d⟩ i c) = sq k ⟨Q, d⟩ i (e i c) := by
  obtain ⟨g, hg⟩ := relativeCohomology.exists_linearEquiv_of_basedHomotopyEquiv (ZMod 2) (ZMod 2) h
  let e : ∀ i : ℤ, (⟨P, d⟩ : FormalSuspension).reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
      (⟨Q, d⟩ : FormalSuspension).reducedCohomology (ZMod 2) (ZMod 2) i := fun i =>
    LinearEquiv.piCongrRight fun m : {m : ℕ // (m : ℤ) + d = i} => (g m.1).symm
  refine ⟨e, fun k i c => funext fun m => ?_⟩
  change (g m.1).symm (sq k ⟨P, d⟩ i c m) = sq k ⟨Q, d⟩ i (e i c) m
  by_cases hm : k ≤ m.1
  · rw [sq_apply_of_eq k ⟨P, d⟩ i c m (Nat.sub_add_cancel hm),
      sq_apply_of_eq k ⟨Q, d⟩ i (e i c) m (Nat.sub_add_cancel hm), LinearEquiv.symm_apply_eq]
    refine Eq.trans ?_ ((hg k (fun (Y : Type u) [TopologicalSpace Y] (S : Set Y) (_ _ : ℕ) h' =>
      ⇑(steenrodSq k S h')) (isStableOperation_steenrodSq k) (m.1 - k) m.1
      (Nat.sub_add_cancel hm) _)).symm
    exact congrArg _ ((g (m.1 - k)).apply_symm_apply _).symm
  · rw [sq_apply_of_lt k ⟨P, d⟩ i c m (Nat.lt_of_not_le hm),
      sq_apply_of_lt k ⟨Q, d⟩ i (e i c) m (Nat.lt_of_not_le hm), map_zero]

/-- **Invariance of the Steenrod squares for cofibred base points.**  For stably homotopy
equivalent formal suspensions of spaces with cofibred base points there are isomorphisms of the
reduced cohomology modulo 2, one in each degree, which commute with all Steenrod squares. -/
theorem StablyEquivalent.exists_linearEquiv_sq_of_cofibred {E F : FormalSuspension.{u}}
    (hE : Cofibred ({E.space.pt} : Set E.space.right))
    (hF : Cofibred ({F.space.pt} : Set F.space.right)) (h : E.StablyEquivalent F) :
    ∃ e : ∀ i : ℤ, E.reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        F.reducedCohomology (ZMod 2) (ZMod 2) i,
      ∀ (k : ℕ) (i : ℤ) (c : E.reducedCohomology (ZMod 2) (ZMod 2) i),
        e (i + k) (sq k E i c) = sq k F i (e i c) := by
  obtain ⟨P, hP, hEP⟩ := hE.exists_isWellPointed_basedHomotopyEquiv
  obtain ⟨Q, hQ, hFQ⟩ := hF.exists_isWellPointed_basedHomotopyEquiv
  obtain ⟨a, ha⟩ := exists_linearEquiv_sq_of_basedHomotopyEquiv E.degree hEP
  obtain ⟨b, hb⟩ := exists_linearEquiv_sq_of_basedHomotopyEquiv F.degree hFQ
  have hE' : E.StablyEquivalent ⟨P, E.degree⟩ := stablyEquivalent_of_basedHomotopyEquiv rfl hEP
  have hF' : F.StablyEquivalent ⟨Q, F.degree⟩ := stablyEquivalent_of_basedHomotopyEquiv rfl hFQ
  obtain ⟨e, he⟩ := StablyEquivalent.exists_linearEquiv_sq (E := ⟨P, E.degree⟩)
    (F := ⟨Q, F.degree⟩) hP hQ (hE'.symm.trans (h.trans hF'))
  refine ⟨fun i => (a i).trans ((e i).trans (b i).symm), fun k i c => ?_⟩
  refine (b (i + k)).symm_apply_eq.2 ?_
  change e (i + k) (a (i + k) (sq k E i c)) =
    b (i + k) (sq k F i ((b i).symm (e i (a i c))))
  exact (congrArg _ (ha k i c)).trans ((he k i _).trans
    ((congrArg _ ((b i).apply_symm_apply _).symm).trans (hb k i _).symm))

end FormalSuspension

end Topology
