import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting paths through a covering map along a continuous map

For `p : E → B` and `f : X → B`, `CoveringLift.Lifts p f γ e e'` says that the image under `f` of
a path `γ` of `X` lifts through `p` to a path from `e` to `e'`.  Lifts concatenate and reverse;
over a set on which `p` is a covering map they exist, and their end point only depends on the
homotopy class of `γ`.  This gives a criterion for two loops not to commute up to homotopy.
-/

open Topology Set unitInterval

namespace CoveringLift

variable {E B X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- `Lifts p f γ e e'`: the path `f ∘ γ` of `B` lifts through `p : E → B` to a path of `E`
from `e` to `e'`. -/
def Lifts (p : E → B) (f : X → B) {x y : X} (γ : Path x y) (e e' : E) : Prop :=
  ∃ Γ : C(I, E), Γ 0 = e ∧ Γ 1 = e' ∧ ∀ t, p (Γ t) = f (γ t)

variable {p : E → B} {f : X → B} {x y z : X} {e e' e'' : E}

/-- Lifts of consecutive paths concatenate. -/
theorem Lifts.trans {γ : Path x y} {γ' : Path y z} (h : Lifts p f γ e e')
    (h' : Lifts p f γ' e' e'') :
    Lifts p f (γ.trans γ') e e'' := by
  obtain ⟨Γ, h0, h1, hΓ⟩ := h
  obtain ⟨Γ', h0', h1', hΓ'⟩ := h'
  let P : Path e e' := ⟨Γ, h0, h1⟩
  let P' : Path e' e'' := ⟨Γ', h0', h1'⟩
  refine ⟨(P.trans P').toContinuousMap, (P.trans P').source, (P.trans P').target, fun t => ?_⟩
  change p ((P.trans P') t) = f ((γ.trans γ') t)
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hΓ _
  · exact hΓ' _

/-- The reverse of a lift is a lift of the reversed path. -/
theorem Lifts.symm {γ : Path x y} (h : Lifts p f γ e e') : Lifts p f γ.symm e' e := by
  obtain ⟨Γ, h0, h1, hΓ⟩ := h
  let P : Path e e' := ⟨Γ, h0, h1⟩
  refine ⟨P.symm.toContinuousMap, P.symm.source, P.symm.target, fun t => ?_⟩
  exact hΓ (σ t)

/-- A self-map of the total space that commutes with the projection carries lifts to lifts. -/
theorem Lifts.map {γ : Path x y} (h : Lifts p f γ e e') {τ : E → E} (hτ : Continuous τ)
    (hpτ : ∀ a, p (τ a) = p a) : Lifts p f γ (τ e) (τ e') := by
  obtain ⟨Γ, h0, h1, hΓ⟩ := h
  refine ⟨⟨fun t => τ (Γ t), hτ.comp Γ.continuous⟩, ?_, ?_, fun t => ?_⟩
  · simp [h0]
  · simp [h1]
  · simp [hpτ, hΓ]

/-- Over a set on which `p` is a covering map, lifts of homotopic paths from the same point end at
the same point. -/
theorem Lifts.eq_of_homotopic [TopologicalSpace B] {s : Set B} (hp : IsCoveringMapOn p s)
    (hf : Continuous f)
    (hfs : ∀ a, f a ∈ s) {γ γ' : Path x y} (hγ : γ.Homotopic γ') {e₁ e₂ : E}
    (h₁ : Lifts p f γ e e₁) (h₂ : Lifts p f γ' e e₂) : e₁ = e₂ := by
  obtain ⟨Γ₁, h10, h11, hΓ₁⟩ := h₁
  obtain ⟨Γ₂, h20, h21, hΓ₂⟩ := h₂
  have cov : IsCoveringMap (s.restrictPreimage p) := hp.isCoveringMap_restrictPreimage
  let f' : C(X, s) := ⟨fun a => ⟨f a, hfs a⟩, hf.subtype_mk _⟩
  have hm₁ : ∀ t, Γ₁ t ∈ p ⁻¹' s := fun t => by
    change p (Γ₁ t) ∈ s
    rw [hΓ₁]; exact hfs _
  have hm₂ : ∀ t, Γ₂ t ∈ p ⁻¹' s := fun t => by
    change p (Γ₂ t) ∈ s
    rw [hΓ₂]; exact hfs _
  let Γ₁' : C(I, p ⁻¹' s) := ⟨fun t => ⟨Γ₁ t, hm₁ t⟩, Γ₁.continuous.subtype_mk hm₁⟩
  let Γ₂' : C(I, p ⁻¹' s) := ⟨fun t => ⟨Γ₂ t, hm₂ t⟩, Γ₂.continuous.subtype_mk hm₂⟩
  have he : p e ∈ s := by
    have := hΓ₁ 0
    rw [h10] at this
    rw [this]; exact hfs _
  let e₀ : p ⁻¹' s := ⟨e, he⟩
  have hsrc : ((γ.map f'.continuous : Path (f' x) (f' y)) : C(I, s)) 0 =
      s.restrictPreimage p e₀ := by
    apply Subtype.ext
    have := hΓ₁ 0
    rw [h10] at this
    simp [f', e₀, this]
  have hsrc' : ((γ'.map f'.continuous : Path (f' x) (f' y)) : C(I, s)) 0 =
      s.restrictPreimage p e₀ := by
    apply Subtype.ext
    have := hΓ₂ 0
    rw [h20] at this
    simp [f', e₀, this]
  have e1 : Γ₁' = cov.liftPath _ e₀ hsrc := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, Subtype.ext h10⟩
    funext t
    apply Subtype.ext
    simp [Γ₁', f', hΓ₁]
  have e2 : Γ₂' = cov.liftPath _ e₀ hsrc' := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, Subtype.ext h20⟩
    funext t
    apply Subtype.ext
    simp [Γ₂', f', hΓ₂]
  have hh : ((γ.map f'.continuous : Path (f' x) (f' y)) : C(I, s)).HomotopicRel
      ((γ'.map f'.continuous : Path (f' x) (f' y)) : C(I, s)) {0, 1} := hγ.map f'
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hh e₀ hsrc hsrc'
  rw [← e1, ← e2] at key
  have := congrArg Subtype.val key
  simpa [Γ₁', Γ₂', h11, h21] using this

end CoveringLift

namespace CoveringLift

variable {E B X : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace B]
  {p : E → B} {f : X → B} {x y : X}

/-- Over a set on which `p` is a covering map, every path lifts from any point above its
source. -/
theorem exists_lift {s : Set B} (hp : IsCoveringMapOn p s) (hf : Continuous f)
    (hfs : ∀ a, f a ∈ s) (γ : Path x y) (e : E) (he : p e = f x) :
    ∃ Γ : C(I, E), Γ 0 = e ∧ ∀ t, p (Γ t) = f (γ t) := by
  have cov : IsCoveringMap (s.restrictPreimage p) := hp.isCoveringMap_restrictPreimage
  let f' : C(X, s) := ⟨fun a => ⟨f a, hfs a⟩, hf.subtype_mk _⟩
  have hes : p e ∈ s := by rw [he]; exact hfs _
  let e₀ : p ⁻¹' s := ⟨e, hes⟩
  have hsrc : ((γ.map f'.continuous : Path (f' x) (f' y)) : C(I, s)) 0 =
      s.restrictPreimage p e₀ := by
    apply Subtype.ext
    simp [f', e₀, he]
  refine ⟨⟨fun t => (cov.liftPath _ e₀ hsrc t : E),
    continuous_subtype_val.comp (cov.liftPath _ e₀ hsrc).continuous⟩, ?_, fun t => ?_⟩
  · change ((cov.liftPath _ e₀ hsrc 0 : p ⁻¹' s) : E) = e
    rw [cov.liftPath_zero]
  · have h := congrFun (cov.liftPath_lifts _ e₀ hsrc) t
    have h2 := congrArg Subtype.val h
    simpa [f'] using h2

/-- If the lifts of two loops, composed in the two orders, end at different points, the loops do
not commute up to homotopy. -/
theorem not_homotopic_of_lifts {s : Set B} (hp : IsCoveringMapOn p s) (hf : Continuous f)
    (hfs : ∀ a, f a ∈ s) {α β : Path x x} {e e₁ e₂ e₁' e₂' : E}
    (hα : Lifts p f α e e₁) (hβ : Lifts p f β e₁ e₂) (hβ' : Lifts p f β e e₁')
    (hα' : Lifts p f α e₁' e₂') (hne : e₂ ≠ e₂') : ¬ (α.trans β).Homotopic (β.trans α) :=
  fun h => hne (Lifts.eq_of_homotopic hp hf hfs h (hα.trans hβ) (hβ'.trans hα'))

end CoveringLift
