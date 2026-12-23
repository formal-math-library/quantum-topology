/-
Families of framings whose tubes are embedded near every morphism.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.Glues
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Local
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tubular families

A family of framings of a flow category is *tubular* when near every morphism the tubes are embedded
and their coordinates `rᵢ` have the right signs.  Since the spaces of morphisms are compact, both
then hold for all tubes of one size, for all members of the family.

## Main definitions

* `StatementNotions.KhovanovFlow.IsTubular I`: the family `I` of framings is tubular.

## Main results

* `StatementNotions.KhovanovFlow.IsTubular.eventually_nonneg`: the signs of the coordinates `rᵢ`.
* `StatementNotions.KhovanovFlow.IsTubular.exists_nhds_injective`: the tubes are embedded.
* `StatementNotions.KhovanovFlow.IsTubular.eventually_lt`: the tubes are bounded.
-/

universe v u

open CategoryTheory Filter Topology

namespace StatementNotions.KhovanovFlow

variable {N : ℕ} {d : Fin N → ℕ} {l m : ℕ}

/-- The coordinates `k` of the spaces `ℝ^{dᵢ}` with `l ≤ i < m`. -/
abbrev FrameIndex (d : Fin N → ℕ) (l m : ℕ) : Type :=
  {k : Σ i : Fin N, Fin (d i) // l ≤ k.1 ∧ k.1 < m}

/-- The numbers `bₖ` for `l ≤ i < m`, extended by zero. -/
def extendFrame (b : FrameIndex d l m → ℝ) : (Σ i : Fin N, Fin (d i)) → ℝ :=
  fun k => if h : l ≤ k.1 ∧ k.1 < m then b ⟨k, h⟩ else 0

/-- A sum with coefficients that are extended by zero. -/
theorem sum_extendFrame {V : Type*} [AddCommGroup V] [Module ℝ V] (b : FrameIndex d l m → ℝ)
    (v : (Σ i : Fin N, Fin (d i)) → V) : ∑ k, extendFrame b k • v k = ∑ k, b k • v k := by
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun k hk => ?_)
    fun k => ?_).symm
  · have hk' : ¬ (l ≤ k.1 ∧ k.1 < m) := fun h => hk ⟨⟨k, h⟩, rfl⟩
    rw [extendFrame, dif_neg hk', zero_smul]
  · rw [extendFrame, dif_pos k.2]

/-- Small numbers that are extended by zero remain small. -/
theorem abs_extendFrame_le {b : FrameIndex d l m → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ k, |b k| ≤ ε)
    (k : Σ i : Fin N, Fin (d i)) : |extendFrame b k| ≤ ε := by
  unfold extendFrame
  split_ifs with h
  · exact hb _
  · simpa using hε

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ}

/-- The coordinates of a point of a tube. -/
theorem tube_apply (I : FlowFraming C g d) {x y : C} (f : x ⟶ y)
    (b : (Σ i : Fin N, Fin (d i)) → ℝ) (κ : FlowCoordinate d) :
    I.tube f b κ = I.immersion f κ + ∑ k, b k * I.frame f k κ := by
  simp [FlowFraming.tube]

/-- Where the coordinate `rᵢ` of the immersion vanishes, so do the coordinates `rᵢ` of the frame. -/
theorem frame_inl_eq_zero (I : FlowFraming C g d) {x y : C} (f : x ⟶ y) {i : Fin N}
    (hi : I.immersion f (.inl i) = 0) (k : Σ i : Fin N, Fin (d i)) : I.frame f k (.inl i) = 0 := by
  by_cases h : g y < i ∧ i < g x
  · obtain ⟨z, a, b, hz, rfl⟩ := (I.immersion_eq_zero_iff f i h.1 h.2).1 hi
    rw [I.frame_comp, PiLp.add_apply, (I.isBetween_frame a k).1 i (by omega),
      (I.isBetween_frame b k).1 i (by omega), add_zero]
  · exact (I.isBetween_frame f k).1 i h

/-- A family of framings of a flow category is **tubular** if it is continuous in the parameter and
the morphism together, and near every morphism the tubes are embedded, and their coordinates `rᵢ`
are not negative and are zero only where those of the immersion are zero. -/
structure IsTubular (I : unitInterval → FlowFraming C g d) : Prop where
  continuous_immersion : ∀ x y : C,
    Continuous fun z : unitInterval × (x ⟶ y) => (I z.1).immersion z.2
  continuous_frame : ∀ (x y : C) (k : Σ i : Fin N, Fin (d i)),
    Continuous fun z : unitInterval × (x ⟶ y) => (I z.1).frame z.2 k
  injective_near : ∀ (x y : C) (t : unitInterval) (f : x ⟶ y),
    ∃ U ∈ 𝓝 (t, f, (0 : FrameIndex d (g y) (g x) → ℝ)), ∀ s f₁ b₁ f₂ b₂, (s, f₁, b₁) ∈ U →
      (s, f₂, b₂) ∈ U → (I s).tube f₁ (extendFrame b₁) = (I s).tube f₂ (extendFrame b₂) →
        f₁ = f₂ ∧ b₁ = b₂
  nonneg_near : ∀ (x y : C) (i : Fin N) (t : unitInterval) (f : x ⟶ y),
    ∀ᶠ w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval × (x ⟶ y) in 𝓝 (0, t, f),
      0 ≤ (I w.2.1).tube w.2.2 w.1 (.inl i) ∧
        ((I w.2.1).tube w.2.2 w.1 (.inl i) = 0 → (I w.2.1).immersion w.2.2 (.inl i) = 0)

namespace IsTubular

variable {I : unitInterval → FlowFraming C g d}

/-- The tubes of a tubular family are continuous. -/
theorem continuous_tube (hI : IsTubular I) (x y : C) :
    Continuous fun z : unitInterval × (x ⟶ y) × ((Σ i : Fin N, Fin (d i)) → ℝ) =>
      (I z.1).tube z.2.1 z.2.2 := by
  have h : Continuous fun z : unitInterval × (x ⟶ y) × ((Σ i : Fin N, Fin (d i)) → ℝ) =>
      (z.1, z.2.1) := by fun_prop
  exact ((hI.continuous_immersion x y).comp h).add (continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp (continuous_snd.comp continuous_snd)).smul
      ((hI.continuous_frame x y k).comp h))

variable [Finite C] [∀ x y : C, CompactSpace (x ⟶ y)]

/-- For a small size the coordinates `rᵢ` of all tubes of a tubular family are not negative, and
they are zero only where those of the immersions are zero. -/
theorem eventually_nonneg (hI : IsTubular I) : ∀ᶠ b in 𝓝 (0 : (Σ i : Fin N, Fin (d i)) → ℝ),
    ∀ (t : unitInterval) (x y : C) (f : x ⟶ y) (i : Fin N), 0 ≤ (I t).tube f b (.inl i) ∧
      ((I t).tube f b (.inl i) = 0 → (I t).immersion f (.inl i) = 0) := by
  have h : ∀ (x y : C) (i : Fin N), ∀ᶠ b in 𝓝 (0 : (Σ i : Fin N, Fin (d i)) → ℝ),
      ∀ z ∈ (Set.univ : Set (unitInterval × (x ⟶ y))), 0 ≤ (I z.1).tube z.2 b (.inl i) ∧
        ((I z.1).tube z.2 b (.inl i) = 0 → (I z.1).immersion z.2 (.inl i) = 0) :=
    fun x y i => isCompact_univ.eventually_forall_of_forall_eventually fun z _ =>
      hI.nonneg_near x y i z.1 z.2
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun i =>
    h x y i] with b hb t x y f i
  exact hb x y i (t, f) (Set.mem_univ _)

/-- **The tubes of a tubular family are embedded for one size.**  If the immersions are injective on
the morphisms from the level `m` to the level `l`, then so are the tubes around these morphisms, for
one size for all members of the family. -/
theorem exists_nhds_injective (hI : IsTubular I) (hemb : ∀ (t : unitInterval) (x y x' y' : C)
      (f : x ⟶ y) (f' : x' ⟶ y'), g x = m → g x' = m → g y = l → g y' = l →
      (I t).immersion f = (I t).immersion f' →
        (⟨x, y, f⟩ : Σ x y : C, x ⟶ y) = ⟨x', y', f'⟩) :
    ∃ U ∈ 𝓝 (0 : FrameIndex d l m → ℝ), ∀ (t : unitInterval) (x y x' y' : C)
      (f : x ⟶ y) (f' : x' ⟶ y'), g x = m → g x' = m → g y = l → g y' = l → ∀ b ∈ U, ∀ b' ∈ U,
      (I t).tube f (extendFrame b) = (I t).tube f' (extendFrame b') →
        (⟨x, y, f⟩ : Σ x y : C, x ⟶ y) = ⟨x', y', f'⟩ ∧ b = b' := by
  -- the pairs of objects of the two levels
  let A := {a : C × C // g a.1 = m ∧ g a.2 = l}
  let E : ∀ a : A, unitInterval × (a.1.1 ⟶ a.1.2) × (FrameIndex d l m → ℝ) → FlowSpace d :=
    fun a z => (I z.1).tube z.2.1 (extendFrame z.2.2)
  have hE : ∀ a, Continuous (E a) := by
    intro a
    have h1 : Continuous fun b : FrameIndex d l m → ℝ => extendFrame b := by
      refine continuous_pi fun k => ?_
      unfold extendFrame
      split_ifs <;> fun_prop
    exact (hI.continuous_tube a.1.1 a.1.2).comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk (h1.comp (continuous_snd.comp continuous_snd))))
  have hsigma : ∀ (a a' : A) (f : a.1.1 ⟶ a.1.2) (f' : a'.1.1 ⟶ a'.1.2),
      (⟨a, f⟩ : Σ a : A, a.1.1 ⟶ a.1.2) = ⟨a', f'⟩ ↔
        (⟨a.1.1, a.1.2, f⟩ : Σ x y : C, x ⟶ y) = ⟨a'.1.1, a'.1.2, f'⟩ := by
    rintro ⟨⟨x, y⟩, ha⟩ ⟨⟨x', y'⟩, ha'⟩ f f'
    constructor <;>
    · intro h
      cases h
      rfl
  have hinj : ∀ t a f a' f', E a (t, f, 0) = E a' (t, f', 0) →
      (⟨a, f⟩ : Σ a : A, a.1.1 ⟶ a.1.2) = ⟨a', f'⟩ := by
    intro t a f a' f' haa
    have h0 : ∀ (a : A) (f : a.1.1 ⟶ a.1.2), E a (t, f, 0) = (I t).immersion f := by
      intro a f
      change (I t).tube f (extendFrame (0 : FrameIndex d l m → ℝ)) = _
      rw [FlowFraming.tube, sum_extendFrame]
      simp
    rw [h0, h0] at haa
    exact (hsigma a a' f f').2 (hemb t _ _ _ _ _ _ a.2.1 a'.2.1 a.2.2 a'.2.2 haa)
  have hloc : ∀ a t f, ∃ U ∈ 𝓝 (t, f, (0 : FrameIndex d l m → ℝ)), ∀ s f₁ b₁ f₂ b₂,
      (s, f₁, b₁) ∈ U → (s, f₂, b₂) ∈ U → E a (s, f₁, b₁) = E a (s, f₂, b₂) →
        f₁ = f₂ ∧ b₁ = b₂ := by
    rintro ⟨⟨x, y⟩, rfl, rfl⟩ t f
    exact hI.injective_near x y t f
  obtain ⟨U, hU, hU'⟩ := exists_nhds_tube_injective hE hinj hloc
  refine ⟨U, hU, fun t x y x' y' f f' hx hx' hy hy' b hb b' hb' hff => ?_⟩
  have h1 := hU' t ⟨(x, y), hx, hy⟩ f ⟨(x', y'), hx', hy'⟩ f' b hb b' hb' hff
  exact ⟨(hsigma _ _ _ _).1 h1.1, h1.2⟩

/-- The tubes of a tubular family are bounded. -/
theorem eventually_lt (hI : IsTubular I) (ε : ℝ) : ∀ᶠ R : ℝ in atTop, ∀ (t : unitInterval) (x y : C)
    (f : x ⟶ y) (b : (Σ i : Fin N, Fin (d i)) → ℝ), (∀ k, |b k| ≤ ε) →
      ∀ κ, |(I t).tube f b κ| < R := by
  have h : ∀ x y : C, ∀ᶠ R : ℝ in atTop, ∀ (t : unitInterval) (f : x ⟶ y)
      (b : (Σ i : Fin N, Fin (d i)) → ℝ), (∀ k, |b k| ≤ ε) → ∀ κ, |(I t).tube f b κ| < R := by
    intro x y
    have hK : IsCompact ((Set.univ : Set unitInterval) ×ˢ (Set.univ : Set (x ⟶ y)) ×ˢ
        (Set.pi Set.univ fun _ => Set.Icc (-ε) ε : Set ((Σ i : Fin N, Fin (d i)) → ℝ))) :=
      isCompact_univ.prod (isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc))
    obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn (hI.continuous_tube x y).continuousOn
    filter_upwards [eventually_gt_atTop R₀] with R hR t f b hb κ
    exact lt_of_le_of_lt ((PiLp.norm_apply_le _ κ).trans (hR₀ (t, f, b) ⟨Set.mem_univ _,
      Set.mem_univ _, fun k _ => abs_le.1 (hb k)⟩)) hR
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => h x y] with R hR t x y
  exact hR x y t

end IsTubular

end StatementNotions.KhovanovFlow
