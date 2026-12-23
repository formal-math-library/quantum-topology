/-
Values carried along paths by the changes between finitely many frames.
-/
import Canon.Lemmas.Covering.LocalCocycleTransport
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Path

/-!
# Transport between frames

Finitely many closed sets cover a space, and over each point the changes between the sets that
hold it are given, additive and locally constant.  They form a local cocycle, the values that
follow it along homotopic paths end alike, and inside one of the sets a value stays what it is.

## Main definitions

* `LowDimensionalTopology.Tower.Carried`: a value is carried along a path to another.
* `LowDimensionalTopology.Tower.IsFrameCocycle`: changes between frames, with the chosen frame at each point.

## Main results

* `LowDimensionalTopology.Tower.Carried.eq_of_homotopic`: homotopic paths carry alike.
* `LowDimensionalTopology.Tower.IsFrameCocycle.carried_of_forall_mem`: carrying inside one set.
-/

open Filter Topology Set IsLocalCocycle
open scoped unitInterval

namespace LowDimensionalTopology.Tower

variable {X W Y : Type*} [TopologicalSpace X] [Group W] [MulAction W Y] {φ : X → X → W}
  {x y z : X}

/-- The value `a` at the start of the path is carried by the cocycle to the value `b` at its
end. -/
def Carried (φ : X → X → W) (γ : Path x y) (a b : Y) : Prop :=
  ∃ ν : I → Y, Follows φ γ ν ∧ ν 0 = a ∧ ν 1 = b

/-- A constant value follows along a constant map. -/
theorem follows_const (hφ : IsLocalCocycle φ) {T : Type*} [TopologicalSpace T] (a : Y) :
    Follows φ (fun _ : T => x) fun _ : T => a :=
  fun _ => Eventually.of_forall fun _ => by rw [hφ.self, one_smul]

/-- Every value is carried along a path. -/
theorem exists_carried (hφ : IsLocalCocycle φ) (γ : Path x y) (a : Y) :
    ∃ b, Carried φ γ a b := by
  obtain ⟨ν, hν, h0⟩ := hφ.exists_follows γ.continuous a
  exact ⟨_, ν, hν, h0, rfl⟩

/-- Homotopic paths carry a value to one value. -/
theorem Carried.eq_of_homotopic (hφ : IsLocalCocycle φ) {γ γ' : Path x y}
    (h : γ.Homotopic γ') {a b b' : Y} (hb : Carried φ γ a b) (hb' : Carried φ γ' a b') :
    b = b' := by
  obtain ⟨F⟩ := h
  obtain ⟨ν, hν, hν0, rfl⟩ := hb
  obtain ⟨ν', hν', hν'0, rfl⟩ := hb'
  choose μ hμ hμ0 using fun t : I =>
    hφ.exists_follows (γ := fun s => F (t, s)) (F.continuous.comp (by fun_prop)) a
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hjoint : Follows φ (fun q : I × I => F q) fun q => μ q.1 q.2 := by
    refine hφ.follows_prod_of_row F.continuous hμ (s₀ := 0) ?_
    simpa only [Path.Homotopy.source, hμ0] using follows_const hφ (x := x) (T := I) a
  have hend : Follows φ (fun _ : I => y) fun t : I => μ t 1 := by
    have := hjoint.comp (f := fun t : I => (t, (1 : I))) (by fun_prop)
    simpa only [Function.comp_def, Path.Homotopy.target] using this
  have h01 := congrFun
    (hend.eq (follows_const hφ (T := I) (μ 0 1)) (s₀ := (0 : I)) rfl) (1 : I)
  have h0 : μ 0 = ν :=
    (hμ 0).eq (by simpa only [ContinuousMap.HomotopyWith.apply_zero, Path.coe_toContinuousMap] using hν)
      (s₀ := (0 : I)) ((hμ0 0).trans hν0.symm)
  have h1 : μ 1 = ν' :=
    (hμ 1).eq (by simpa only [ContinuousMap.HomotopyWith.apply_one, Path.coe_toContinuousMap] using hν')
      (s₀ := (0 : I)) ((hμ0 1).trans hν'0.symm)
  rw [← h0, ← h1]
  exact h01.symm

/-- Carrying is unique. -/
theorem Carried.unique (hφ : IsLocalCocycle φ) {γ : Path x y} {a b b' : Y}
    (hb : Carried φ γ a b) (hb' : Carried φ γ a b') : b = b' :=
  hb.eq_of_homotopic hφ (Path.Homotopic.refl γ) hb'

/-- Values are carried along a composite path in two steps. -/
theorem Carried.trans (hφ : IsLocalCocycle φ) {γ : Path x y} {γ' : Path y z} {a b c : Y}
    (h : Carried φ γ a b) (h' : Carried φ γ' b c) : Carried φ (γ.trans γ') a c := by
  obtain ⟨d, ν, hν, hν0, rfl⟩ := exists_carried hφ (γ.trans γ') a
  let L : I → I := fun t => ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  let R : I → I := fun t => ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  have hL : (γ.trans γ') ∘ L = γ := funext fun t => by
    simp only [Function.comp_apply, Path.trans_apply, L]
    rw [dif_pos (by linarith [t.2.2])]
    exact congrArg γ (Subtype.ext (by show 2 * ((t : ℝ) / 2) = t; ring))
  have hR : (γ.trans γ') ∘ R = γ' := funext fun t => by
    simp only [Function.comp_apply, Path.trans_apply, R]
    split_ifs with ht
    · have ht0 : t = 0 := Subtype.ext (le_antisymm (by rw [Icc.coe_zero]; linarith) t.2.1)
      subst ht0
      rw [γ'.source]
      conv_rhs => rw [← γ.target]
      exact congrArg γ (Subtype.ext (by show 2 * ((((0 : I) : ℝ) + 1) / 2) = 1; simp))
    · exact congrArg γ' (Subtype.ext (by show 2 * (((t : ℝ) + 1) / 2) - 1 = t; ring))
  have h1 : Carried φ γ a (ν (L 1)) :=
    ⟨ν ∘ L, hL ▸ hν.comp (by fun_prop), by
      rw [Function.comp_apply, ← hν0]
      exact congrArg ν (Subtype.ext (by simp [L])), rfl⟩
  have e : b = ν (L 1) := h.unique hφ h1
  have h2 : Carried φ γ' b (ν 1) :=
    ⟨ν ∘ R, hR ▸ hν.comp (by fun_prop), by
      rw [e, Function.comp_apply]
      exact congrArg ν (Subtype.ext (by simp [L, R])),
      congrArg ν (Subtype.ext (by simp [R]))⟩
  exact h'.unique hφ h2 ▸ ⟨ν, hν, hν0, rfl⟩

variable {ι : Type*} {C : ι → Set X} {θ : X → ι → ι → W} {s : X → ι}

/-- Changes between the frames of finitely many closed sets, with a chosen frame at each point:
`θ x i j` carries values in the frame `j` to values in the frame `i` over the point `x`. -/
structure IsFrameCocycle (C : ι → Set X) (θ : X → ι → ι → W) (s : X → ι) : Prop where
  /-- There are finitely many frames. -/
  finite : Finite ι
  /-- Their sets are closed. -/
  isClosed : ∀ i, IsClosed (C i)
  /-- The chosen frame holds the point. -/
  mem : ∀ x, x ∈ C (s x)
  /-- The changes compose. -/
  trans : ∀ x i j k, x ∈ C i → x ∈ C j → x ∈ C k → θ x i j * θ x j k = θ x i k
  /-- The changes are locally constant. -/
  local_eq : ∀ x i j, x ∈ C i → x ∈ C j →
    ∀ᶠ y in 𝓝 x, y ∈ C i → y ∈ C j → θ y i j = θ x i j

namespace IsFrameCocycle

variable (h : IsFrameCocycle C θ s)
include h

/-- The frames near a point are frames at the point, with the changes there. -/
theorem eventually_frames (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ i, y ∈ C i → x ∈ C i ∧ ∀ j, y ∈ C j → θ y i j = θ x i j := by
  have := h.finite
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ C i → x ∈ C i := eventually_all.2 fun i => by
    by_cases hx : x ∈ C i
    · exact Eventually.of_forall fun _ _ => hx
    · filter_upwards [(h.isClosed i).isOpen_compl.mem_nhds hx] with y hy hy'
      exact absurd hy' hy
  have h2 : ∀ᶠ y in 𝓝 x, ∀ i j, x ∈ C i → x ∈ C j → y ∈ C i → y ∈ C j → θ y i j = θ x i j :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hx : x ∈ C i ∧ x ∈ C j
      · filter_upwards [h.local_eq x i j hx.1 hx.2] with y hy _ _
        exact hy
      · exact Eventually.of_forall fun _ hi hj => absurd ⟨hi, hj⟩ hx
  filter_upwards [h1, h2] with y hy1 hy2 i hi
  exact ⟨hy1 i hi, fun j hj => hy2 i j (hy1 i hi) (hy1 j hj) hi hj⟩

/-- The change of a frame to itself is trivial. -/
theorem self {x : X} {i : ι} (hi : x ∈ C i) : θ x i i = 1 :=
  mul_eq_left.1 (h.trans x i i i hi hi hi)

/-- The changes between the chosen frames form a local cocycle. -/
theorem isLocalCocycle : IsLocalCocycle fun x y => θ x (s x) (s y) := by
  refine ⟨fun x => h.self (h.mem x), fun x => ?_⟩
  filter_upwards [h.eventually_frames x, eventually_eventually_nhds.2 (h.eventually_frames x)]
    with y hy hy'
  filter_upwards [h.eventually_frames y, hy'] with z hz hz'
  have hzy := (hz _ (h.mem z)).1
  rw [(hy _ (h.mem y)).2 _ hzy, h.trans x _ _ _ (h.mem x) (hy _ (h.mem y)).1 (hz' _ (h.mem z)).1]

/-- A value in one frame stays along a path inside its set. -/
theorem carried_of_forall_mem {γ : Path x y} {i : ι} (hγ : ∀ t, γ t ∈ C i) (a : Y) :
    Carried (fun x y => θ x (s x) (s y)) γ (θ x (s x) i • a) (θ y (s y) i • a) := by
  refine ⟨fun t => θ (γ t) (s (γ t)) i • a, fun t => ?_, by simp only [γ.source],
    by simp only [γ.target]⟩
  filter_upwards [(γ.continuous.tendsto t).eventually (h.eventually_frames (γ t))] with u hu
  have hsu := hu _ (h.mem (γ u))
  show _ = θ (γ t) (s (γ t)) (s (γ u)) • θ (γ u) (s (γ u)) i • a
  rw [hsu.2 i (hγ u), smul_smul, h.trans _ _ _ _ (h.mem _) hsu.1 (hγ t)]

end IsFrameCocycle

end LowDimensionalTopology.Tower
