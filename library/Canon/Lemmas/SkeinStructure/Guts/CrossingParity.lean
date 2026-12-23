/-
The parity of the crossings of a path with a two-sided set.
-/
import Canon.Lemmas.Topology.CechHolonomy
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Convex.Contractible

/-!
# Crossing parity

Let `c : Z × ℝ → X` be an open embedding whose core `c '' (Z × {0})` is closed.  A path of `X`
crosses the core an even or an odd number of times; this parity is defined without transversality,
as the holonomy of the local primitives that are trivial off the core and jump by one along it.
It depends only on the homotopy class of the path, and for loops only on the free homotopy class.

## Main definitions

* `SkeinStructure.Guts.core`: the middle of a product neighbourhood.
* `SkeinStructure.Guts.crossParity`: the parity of a path.

## Main results

* `SkeinStructure.Guts.crossParity_trans`, `SkeinStructure.Guts.crossParity_eq_of_homotopic`.
* `SkeinStructure.Guts.crossParity_of_forall_mem_range`: the parity inside the neighbourhood.
* `SkeinStructure.Guts.crossParity_map`: homeomorphisms carry parities along.
* `SkeinStructure.Guts.crossParity_homeomorph_comp`: for loops a set moved by an isotopy has the
  parity of the set.
-/

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {c : Z × ℝ → X}

/-- The middle of a product neighbourhood. -/
def core (c : Z × ℝ → X) : Set X :=
  c '' {p | p.2 = 0}

/-- The middle of a product neighbourhood of a compact space in a Hausdorff space is closed. -/
theorem isClosed_core [T2Space X] [CompactSpace Z] (hc : Continuous c) : IsClosed (core c) := by
  refine IsCompact.isClosed (IsCompact.image ?_ hc)
  convert (isCompact_univ : IsCompact (univ : Set Z)).prod
    (isCompact_singleton : IsCompact ({0} : Set ℝ)) using 1
  ext p
  simp

open scoped Classical in
/-- The upper half of a product neighbourhood, as a function with values zero and one. -/
def upperMark (c : Z × ℝ → X) (x : X) : ZMod 2 :=
  if x ∈ c '' {p | 0 ≤ p.2} then 1 else 0

/-- The mark of a point of the neighbourhood tells the sign of its height. -/
theorem upperMark_apply (hc : IsOpenEmbedding c) (z : Z) (t : ℝ) :
    upperMark c (c (z, t)) = if 0 ≤ t then 1 else 0 := by
  by_cases h : 0 ≤ t <;> simp [upperMark, hc.injective.mem_set_image, h]

/-- Off the core the mark is locally constant on the neighbourhood. -/
theorem eventually_upperMark_eq (hc : IsOpenEmbedding c) {x : X} (hx : x ∈ range c)
    (hx' : x ∉ core c) : ∀ᶠ y in 𝓝 x, upperMark c y = upperMark c x := by
  obtain ⟨⟨z, t⟩, rfl⟩ := hx
  have ht : t ≠ 0 := fun h => hx' ⟨(z, t), h, rfl⟩
  rw [← hc.map_nhds_eq, eventually_map]
  have hev : ∀ᶠ p : Z × ℝ in 𝓝 (z, t), (0 ≤ p.2 ↔ 0 ≤ t) := by
    rcases ht.lt_or_gt with h | h
    · filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const h] with p hp
      exact iff_of_false hp.not_ge h.not_ge
    · filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt h] with p hp
      exact iff_of_true hp.le h.le
  filter_upwards [hev] with p hp
  rw [upperMark_apply hc, upperMark_apply hc]
  exact if_congr hp rfl rfl

/-- The local primitives that are trivial off the core and jump by one along it. -/
def parityPrimitives (hc : IsOpenEmbedding c) (hm : IsClosed (core c)) :
    Topology.LocalPrimitives Bool X (Multiplicative (ZMod 2)) where
  U b := if b then range c else (core c)ᶜ
  g b x := Multiplicative.ofAdd (if b then upperMark c x else 0)
  isOpen_U b := by
    cases b
    exacts [hm.isOpen_compl, hc.isOpen_range]
  exists_mem_U x := by
    by_cases h : x ∈ core c
    · obtain ⟨p, -, rfl⟩ := h
      exact ⟨true, mem_range_self p⟩
    · exact ⟨false, h⟩
  eventually_eq a b x hxa hxb := by
    cases a <;> cases b
    · exact ⟨univ, univ_mem, fun y _ _ _ => rfl⟩
    · exact ⟨_, eventually_upperMark_eq hc hxb hxa, fun y hy _ _ => by simp [show _ = _ from hy]⟩
    · exact ⟨_, eventually_upperMark_eq hc hxa hxb, fun y hy _ _ => by simp [show _ = _ from hy]⟩
    · exact ⟨univ, univ_mem, fun y _ _ _ => by simp⟩

variable {hc : IsOpenEmbedding c} {hm : IsClosed (core c)} {a b d : X}

variable (hc hm) in
/-- The parity of the crossings of a path with the core. -/
def crossParity (γ : Path a b) : ZMod 2 :=
  ((parityPrimitives hc hm).hol γ).toAdd

/-- Parities add along a concatenation. -/
theorem crossParity_trans (γ : Path a b) (γ' : Path b d) :
    crossParity hc hm (γ.trans γ') = crossParity hc hm γ + crossParity hc hm γ' :=
  congrArg Multiplicative.toAdd ((parityPrimitives hc hm).hol_trans γ γ')

/-- A path and its reverse have one parity. -/
theorem crossParity_symm (γ : Path a b) : crossParity hc hm γ.symm = crossParity hc hm γ := by
  simp [crossParity, (parityPrimitives hc hm).hol_symm γ]

/-- Homotopic paths have one parity. -/
theorem crossParity_eq_of_homotopic {γ γ' : Path a b} (h : γ.Homotopic γ') :
    crossParity hc hm γ = crossParity hc hm γ' :=
  congrArg Multiplicative.toAdd ((parityPrimitives hc hm).hol_eq_of_homotopic h)

/-- A path off the core has parity zero. -/
theorem crossParity_of_forall_notMem (γ : Path a b) (h : ∀ t, γ t ∉ core c) :
    crossParity hc hm γ = 0 := by
  rw [crossParity, (parityPrimitives hc hm).hol_eq_of_forall_mem false γ h]
  simp [parityPrimitives]

/-- A path inside the neighbourhood has the sum of the marks of its ends for parity. -/
theorem crossParity_of_forall_mem_range (γ : Path a b) (h : ∀ t, γ t ∈ range c) :
    crossParity hc hm γ = upperMark c a + upperMark c b := by
  rw [crossParity, (parityPrimitives hc hm).hol_eq_of_forall_mem true γ h]
  simp [parityPrimitives]

omit [TopologicalSpace Z] in
/-- A homeomorphism carries the core of a neighbourhood to the core of the moved neighbourhood. -/
theorem core_homeomorph_comp {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y) :
    core (φ ∘ c) = φ '' core c :=
  image_comp φ c _

/-- Homeomorphisms carry parities along. -/
theorem crossParity_map {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    {hc' : IsOpenEmbedding (φ ∘ c)} {hm' : IsClosed (core (φ ∘ c))} (γ : Path a b) :
    crossParity hc' hm' (γ.map φ.continuous) = crossParity hc hm γ := by
  set p := parityPrimitives hc hm
  set q := parityPrimitives hc' hm'
  have hU : ∀ i y, y ∈ p.U i → φ y ∈ q.U i := by
    rintro (_ | _) y hy
    · show φ y ∈ (core (φ ∘ c))ᶜ
      rw [core_homeomorph_comp]
      exact fun h => hy (φ.injective.mem_set_image.1 h)
    · obtain ⟨w, rfl⟩ := hy
      exact ⟨w, rfl⟩
  have hg : ∀ i y, q.g i (φ y) = p.g i y := by
    intro i y
    have he : φ y ∈ (φ ∘ c) '' {p | 0 ≤ p.2} ↔ y ∈ c '' {p | 0 ≤ p.2} := by
      rw [image_comp]
      exact φ.injective.mem_set_image
    have : upperMark (φ ∘ c) (φ y) = upperMark c y := by
      unfold upperMark
      by_cases h : y ∈ c '' {p | 0 ≤ p.2}
      · rw [if_pos h, if_pos (he.2 h)]
      · rw [if_neg h, if_neg (he.not.2 h)]
    simp [p, q, parityPrimitives, this]
  let Φ : p.Total → q.Total := fun e => ⟨φ e.pt, e.val⟩
  have hΦ : Continuous Φ := by
    refine continuous_def.2 fun W hW => (p.isOpen_total_iff).2 fun i h => ?_
    have : {y : X | y ∈ p.U i ∧ (⟨y, h * p.g i y⟩ : p.Total) ∈ Φ ⁻¹' W} =
        φ ⁻¹' {y : Y | y ∈ q.U i ∧ (⟨y, h * q.g i y⟩ : q.Total) ∈ W} ∩ p.U i := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, Φ, hg]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hU i y h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    rw [this]
    exact (((q.isOpen_total_iff).1 hW i h).preimage φ.continuous).inter (p.isOpen_U i)
  have h : (Φ ∘ p.lift γ) = q.lift (γ.map φ.continuous) := by
    refine (q.isCoveringMap_pt.eq_liftPath_iff _).2
      ⟨hΦ.comp (p.lift γ).continuous, funext fun t => congrArg φ (p.pt_lift γ t), ?_⟩
    simp [Φ, p.lift_zero γ]
  have h1 := congrArg Topology.LocalPrimitives.Total.val (congrFun h 1)
  simp only [Function.comp_apply, Φ, p.lift_one γ, q.lift_one] at h1
  exact congrArg Multiplicative.toAdd h1.symm

/-- A homotopy from the identity does not change the parity of a loop. -/
theorem crossParity_map_of_homotopy (H : C(I × X, X)) (h₀ : ∀ x, H (0, x) = x) (γ : Path a a) :
    crossParity hc hm (γ.map (H.continuous.comp (Continuous.prodMk_right 1))) =
      crossParity hc hm γ := by
  let K : C(I × I, X) := H.comp ⟨fun p : I × I => (p.2, γ p.1), by fun_prop⟩
  let track : Path a (H (1, a)) :=
    { toFun := fun s => H (s, a)
      continuous_toFun := by fun_prop
      source' := h₀ a
      target' := rfl }
  let low : Path ((0, 0) : I × I) (1, 0) :=
    { toFun := fun t => (t, 0)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let right : Path ((1, 0) : I × I) (1, 1) :=
    { toFun := fun s => (1, s)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let left : Path ((0, 0) : I × I) (0, 1) :=
    { toFun := fun s => (0, s)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let top : Path ((0, 1) : I × I) (1, 1) :=
    { toFun := fun t => (t, 1)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  have h00 : a = K (0, 0) := by simp [K, h₀]
  have h10 : a = K (1, 0) := by simp [K, h₀]
  have h01 : H (1, a) = K (0, 1) := by simp [K]
  have h11 : H (1, a) = K (1, 1) := by simp [K]
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have key : ((low.trans right).map K.continuous).Homotopic ((left.trans top).map K.continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map K
  have e1 : γ = (low.map K.continuous).cast h00 h10 := by
    ext t; simp [low, K, h₀]
  have e2 : track = (right.map K.continuous).cast h10 h11 := by
    ext t; simp [right, track, K]
  have e3 : track = (left.map K.continuous).cast h00 h01 := by
    ext t; simp [left, track, K]
  have e4 : γ.map (H.continuous.comp (Continuous.prodMk_right 1)) =
      (top.map K.continuous).cast h01 h11 := by
    ext t; simp [top, K]
  have cast_eq : ∀ {x y x' y' : X} (δ : Path x y) (hx : x' = x) (hy : y' = y),
      crossParity hc hm (δ.cast hx hy) = crossParity hc hm δ := by
    intro x y x' y' δ hx hy
    subst hx hy
    rfl
  have hkey := crossParity_eq_of_homotopic (hc := hc) (hm := hm) key
  rw [Path.map_trans, Path.map_trans, crossParity_trans, crossParity_trans] at hkey
  have t2 : crossParity hc hm track = crossParity hc hm (right.map K.continuous) := by
    rw [e2, cast_eq]
  have t3 : crossParity hc hm track = crossParity hc hm (left.map K.continuous) := by
    rw [e3, cast_eq]
  rw [← t2, ← t3, add_comm (crossParity hc hm track)] at hkey
  rw [e4, cast_eq, ← add_right_cancel hkey, e1, cast_eq]

/-- For loops, a core moved by an isotopy has the parity of the core. -/
theorem crossParity_homeomorph_comp (h : I → X ≃ₜ X)
    (hh : Continuous fun p : I × X => h p.1 p.2) (h₀ : h 0 = Homeomorph.refl X)
    {hc' : IsOpenEmbedding (h 1 ∘ c)} {hm' : IsClosed (core (h 1 ∘ c))} (γ : Path a a) :
    crossParity hc' hm' γ = crossParity hc hm γ := by
  rw [← crossParity_map_of_homotopy (hc := hc') (hm := hm') ⟨fun p => h p.1 p.2, hh⟩
    (fun x => by simp [h₀]) γ]
  exact crossParity_map (h 1) γ

end SkeinStructure.Guts

end
