/-
Piecewise-linear contractions of the maps near the identity, over a part of a manifold.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.NearMaps

/-!
# Contractions over a part of the manifold

A map that contracts the maps near the identity over a part of the manifold moves a point `y` to the
points `x` of this part that are near `y`, and part of the way to the other points.  One after the
other, such maps contract over the union of the parts.

## Main definitions

* `PLBlob.IsNearMove ε A m`: the map `m` contracts the maps near the identity over the set `A`.

## Main results

* `PLBlob.IsNearMove.comp`: one contraction after the other.
* `PLBlob.exists_nearContraction_of_local`: contractions over small sets give a contraction.
-/

open Function Set Filter Topology

namespace PLBlob

variable {k : ℕ} {X : Manifold (k + 1)} {ε ε' : ℝ} {A A' : Set X} {m m' : ℝ → X → X → X}

/-- The map `m` **contracts the maps near the identity over the set `A`**: it moves `y` to `x` if
`x` is in `A`, and part of the way otherwise. -/
structure IsNearMove (ε : ℝ) (A : Set X) (m : ℝ → X → X → X) : Prop where
  mem {C : Set X} (hC : C ∈ smallSets X ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x y : X}
    (hx : x ∈ C) (hy : y ∈ C) : m s x y ∈ C
  zero {x y : X} (h : IsNear ε x y) : m 0 x y = y
  one {x y : X} (h : IsNear ε x y) (hx : x ∈ A) : m 1 x y = x
  isPL {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {T : Set U}
    {s : T → Icc (0 : ℝ) 1} {x y : T → X} (hs : IsPL s) (hx : IsPL x) (hy : IsPL y)
    (h : ∀ t, IsNear ε (x t) (y t)) : IsPL fun t => m (s t) (x t) (y t)
  bijective {f : X → X} (hc : Continuous f) (hf : Bijective f)
    (hi : ∀ x, f (X.incl x) = X.incl x) (h : ∀ x, IsNear ε x (f x)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Bijective fun x => m s x (f x)

theorem smallSets_mono (h : ε ≤ ε') : smallSets X ε ⊆ smallSets X ε' :=
  fun _ hC => ⟨hC.1, fun x hx y hy => (hC.2 x hx y hy).trans_le h⟩

theorem IsNear.mono (h : ε ≤ ε') {x y : X} (hxy : IsNear ε x y) : IsNear ε' x y :=
  let ⟨C, hC, hxy⟩ := hxy
  ⟨C, smallSets_mono h hC, hxy⟩

theorem IsNear.dist_lt {x y : X} (h : IsNear ε x y) : dist x y < ε :=
  let ⟨_, hC, hx, hy⟩ := h
  hC.2 x hx y hy

theorem singleton_mem_smallSets (hε : 0 < ε) (x : X) : {x} ∈ smallSets X ε :=
  ⟨isPreconnected_singleton, by rintro _ rfl _ rfl; rwa [dist_self]⟩

namespace IsNearMove

theorem mono (h : IsNearMove ε A m) (hε : ε' ≤ ε) (hA : A' ⊆ A) : IsNearMove ε' A' m where
  mem hC := h.mem (smallSets_mono hε hC)
  zero hxy := h.zero (hxy.mono hε)
  one hxy hx := h.one (hxy.mono hε) (hA hx)
  isPL hs hx hy hxy := h.isPL hs hx hy fun t => (hxy t).mono hε
  bijective hc hf hi hxy := h.bijective hc hf hi fun x => (hxy x).mono hε

theorem isNear (h : IsNearMove ε A m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x y : X}
    (hxy : IsNear ε x y) : IsNear ε x (m s x y) :=
  let ⟨C, hC, hx, hy⟩ := hxy
  ⟨C, hC, hx, h.mem hC hs hx hy⟩

theorem apply_self (h : IsNearMove ε A m) (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : X) :
    m s x x = x :=
  h.mem (singleton_mem_smallSets hε x) hs rfl rfl

/-- The moved point depends continuously on the two points. -/
theorem continuous (h : IsNearMove ε A m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {T : Type*}
    [TopologicalSpace T] {x y : T → X} (hx : Continuous x) (hy : Continuous y)
    (hxy : ∀ t, IsNear ε (x t) (y t)) : Continuous fun t => m s (x t) (y t) := by
  let V := Fin X.ambientDim → ℝ
  let P : Set (V × V) :=
    {z | ∃ h : z.1 ∈ X.carrier ∧ z.2 ∈ X.carrier, IsNear ε ⟨z.1, h.1⟩ ⟨z.2, h.2⟩}
  have h1 : IsPL fun z : P => m s ⟨z.1.1, z.2.1.1⟩ ⟨z.1.2, z.2.1.2⟩ :=
    h.isPL (s := fun _ => ⟨s, hs⟩)
      (isPL_of_affine continuous_const (AffineMap.const ℝ _ s) fun _ => rfl)
      (isPL_of_affine (by fun_prop) AffineMap.fst fun _ => rfl)
      (isPL_of_affine (by fun_prop) AffineMap.snd fun _ => rfl) fun z => z.2.2
  exact h1.continuous.comp (f := fun t => (⟨((x t).1, (y t).1), ⟨(x t).2, (y t).2⟩, hxy t⟩ : P))
    (by fun_prop)

/-- One after the other, two such maps contract over the union of the sets. -/
theorem comp (h : IsNearMove ε A m) (h' : IsNearMove ε A' m') (hε : 0 < ε) :
    IsNearMove ε (A ∪ A') fun s x y => m' s x (m s x y) where
  mem hC _ hs _ _ hx hy := h'.mem hC hs hx (h.mem hC hs hx hy)
  zero hxy := (h'.zero (h.isNear (left_mem_Icc.2 zero_le_one) hxy)).trans (h.zero hxy)
  one {x y} hxy hx := by
    have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.2 zero_le_one
    refine hx.elim (fun hx => ?_) (h'.one (h.isNear h1 hxy))
    rw [h.one hxy hx, h'.apply_self hε h1]
  isPL hs hx hy hxy :=
    h'.isPL hs hx (h.isPL hs hx hy hxy) fun t => h.isNear (Subtype.prop _) (hxy t)
  bijective hc hf hi hxy _ hs :=
    h'.bijective (h.continuous hs continuous_id hc hxy) (h.bijective hc hf hi hxy hs)
      (fun x => by simp only [id, hi, h.apply_self hε hs]) (fun x => h.isNear hs (hxy x)) hs

end IsNearMove

/-- Contractions over neighbourhoods of all points give a contraction. -/
theorem exists_nearContraction_of_local
    (h : ∀ p : X, ∃ A ∈ 𝓝 p, ∃ ε > 0, ∃ m : ℝ → X → X → X, IsNearMove ε A m) :
    Nonempty (NearContraction X) := by
  obtain ⟨ε, hε, m, hm⟩ := isCompact_univ.induction_on (s := (univ : Set X))
    (p := fun A => ∃ ε > 0, ∃ m : ℝ → X → X → X, IsNearMove ε A m)
    ⟨1, one_pos, fun _ _ y => y, fun _ _ _ _ _ _ hy => hy, fun _ => rfl, fun _ h => h.elim,
      fun _ _ hy _ => hy, fun _ hf _ _ _ _ => hf⟩
    (fun A B hAB ⟨ε, hε, m, hm⟩ => ⟨ε, hε, m, hm.mono le_rfl hAB⟩)
    (fun A B ⟨ε, hε, m, hm⟩ ⟨ε', hε', m', hm'⟩ => ⟨min ε ε', lt_min hε hε', _,
      (hm.mono (min_le_left _ _) subset_rfl).comp (hm'.mono (min_le_right _ _) subset_rfl)
        (lt_min hε hε')⟩)
    fun p _ => let ⟨A, hA, h⟩ := h p; ⟨A, mem_nhdsWithin_of_mem_nhds hA, h⟩
  exact ⟨⟨ε, hε, m, hm.mem, hm.zero, fun h => hm.one h (mem_univ _), hm.isPL, hm.bijective⟩⟩

end PLBlob
