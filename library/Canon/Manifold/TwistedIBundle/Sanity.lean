/-
Tests for the twisted `I`-bundle and the orientation double cover beneath it.
-/
import Canon.Manifold.TwistedIBundle
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.TwistedIBundle
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.Manifold.ModelSpace

/-!
# Tests for `Manifold.TwistedIBundle`

Examples. The open Möbius strip, a nonorientable surface: its orientation double cover has no
continuous section, and its twisted `I`-bundle is not homeomorphic over the strip to the product
with the interval. A model space, such as a normed space or a half-space, an orientable
manifold: its orientation double cover has a continuous section and its twisted `I`-bundle is
the product.

Properties of the orientation double cover `S'`, the helper `Manifold.TwistedIBundle.Cover`.
Its points are the pairs of a point and a local orientation; the projection is a surjective
covering map with fibres of two points, exchanged by the deck involution, which is continuous
and has no fixed point; the two points of a fibre are separated by open sets; the continuous
sections of the projection are the orientations of the manifold in the sense of
`Manifold.Orientation`, so that the manifold is orientable exactly when the cover has a
section.

Properties of the twisted `I`-bundle. Two pairs `(ξ, t)` give the same point exactly when they
are equal or exchanged by `(ξ, t) ↦ (τ ξ, 1 - t)`, and the space carries the quotient topology;
the projection to the manifold is continuous and surjective, each fibre is an embedded interval,
and the bundle is locally trivial with fibre the interval; the image of `S' × {0, 1}`, the
horizontal boundary, is an embedded copy of the orientation double cover; the level `1/2` is a
section; the bundle is homeomorphic over the manifold to the product with the interval exactly
when the manifold is orientable.
-/

namespace Manifold

open scoped Manifold Topology
open Module Set Bundle Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-! ### The orientation double cover -/

/-- The points of the orientation double cover are the pairs of a point of the manifold and a
local orientation there: every point is such a pair, and two pairs over the same point are equal
only if the local orientations are. -/
theorem orientationCover_mk :
    (∀ ξ : TwistedIBundle.Cover I S, ∃ x o, ξ = TwistedIBundle.Cover.mk x o) ∧
      (∀ (x : S) (o o' : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))),
        (TwistedIBundle.Cover.mk x o : TwistedIBundle.Cover I S) = TwistedIBundle.Cover.mk x o' ↔
          o = o') ∧
      ∀ (x : S) (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))),
        TwistedIBundle.Cover.proj (TwistedIBundle.Cover.mk x o : TwistedIBundle.Cover I S) = x :=
  ⟨fun ξ => ⟨ξ.1, ξ.2, rfl⟩,
    fun _ _ _ => ⟨fun h => congrArg (TwistedIBundle.Cover.orient (I := I)) h, fun h => h ▸ rfl⟩,
    fun _ _ => rfl⟩

/-- The projection of the orientation double cover is a covering map onto the manifold. -/
theorem orientationCover_isCoveringMap_proj :
    IsCoveringMap (TwistedIBundle.Cover.proj : TwistedIBundle.Cover I S → S) ∧
      Function.Surjective (TwistedIBundle.Cover.proj : TwistedIBundle.Cover I S → S) :=
  ⟨TwistedIBundle.Cover.isCoveringMap_proj, TwistedIBundle.Cover.surjective_proj⟩

/-- The cover is double: over every point of the manifold there are exactly two points. -/
theorem orientationCover_card_fibre (x : S) :
    Nat.card (TwistedIBundle.Cover.proj ⁻¹' {x} : Set (TwistedIBundle.Cover I S)) = 2 := by
  obtain ⟨ξ, rfl⟩ := TwistedIBundle.Cover.surjective_proj (I := I) x
  have h : (TwistedIBundle.Cover.proj ⁻¹' {TwistedIBundle.Cover.proj ξ} :
      Set (TwistedIBundle.Cover I S)) = {ξ, TwistedIBundle.Cover.deck ξ} := by
    ext η
    constructor
    · exact TwistedIBundle.Cover.eq_or_eq_deck_of_proj_eq
    · rintro (rfl | rfl) <;> rfl
  rw [h, Nat.card_coe_set_eq, Set.ncard_pair (TwistedIBundle.Cover.deck_ne ξ).symm]

/-- The deck involution reverses the local orientation: it is a continuous involution of the
cover over the manifold, without fixed points, and the two points of a fibre are exchanged by
it. -/
theorem orientationCover_deck :
    Continuous (TwistedIBundle.Cover.deck : TwistedIBundle.Cover I S → TwistedIBundle.Cover I S) ∧
      (∀ (x : S) (o : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))),
        TwistedIBundle.Cover.deck (TwistedIBundle.Cover.mk x o : TwistedIBundle.Cover I S) =
          TwistedIBundle.Cover.mk x (-o)) ∧
      (∀ ξ : TwistedIBundle.Cover I S,
        TwistedIBundle.Cover.deck (TwistedIBundle.Cover.deck ξ) = ξ) ∧
      (∀ ξ : TwistedIBundle.Cover I S, TwistedIBundle.Cover.deck ξ ≠ ξ) ∧
      ∀ ξ η : TwistedIBundle.Cover I S,
        TwistedIBundle.Cover.proj η = TwistedIBundle.Cover.proj ξ ↔
          η = ξ ∨ η = TwistedIBundle.Cover.deck ξ :=
  ⟨TwistedIBundle.Cover.continuous_deck, fun _ _ => rfl, TwistedIBundle.Cover.deck_deck,
    TwistedIBundle.Cover.deck_ne, fun _ _ => ⟨TwistedIBundle.Cover.eq_or_eq_deck_of_proj_eq, by
      rintro (rfl | rfl) <;> rfl⟩⟩

/-- The two points over a point of the manifold lie on different sheets: each has an open
neighbourhood that misses the other. -/
theorem orientationCover_exists_isOpen_deck_notMem (ξ : TwistedIBundle.Cover I S) :
    ∃ W : Set (TwistedIBundle.Cover I S), IsOpen W ∧ ξ ∈ W ∧ TwistedIBundle.Cover.deck ξ ∉ W :=
  TwistedIBundle.Cover.exists_isOpen_deck_notMem ξ

/-- The continuous sections of the orientation double cover are the orientations of the
manifold: a map `s` from the manifold to the cover is a continuous section exactly when it sends
each point `x` to the pair of `x` and the value at `x` of an orientation of the manifold. -/
theorem orientationCover_continuous_section_iff (s : S → TwistedIBundle.Cover I S) :
    (Continuous s ∧ ∀ x, TwistedIBundle.Cover.proj (s x) = x) ↔
      ∃ o : Orientation I S, ∀ x, s x = TwistedIBundle.Cover.mk x (o.toFun x) := by
  constructor
  · rintro ⟨hs, hpt⟩
    exact TwistedIBundle.Cover.exists_orientation_of_section hs hpt
  · rintro ⟨o, ho⟩
    have hs : s = fun x => TwistedIBundle.Cover.mk x (o.toFun x) := funext ho
    rw [hs]
    exact ⟨TwistedIBundle.Cover.continuous_mk_orientation o, fun _ => rfl⟩

/-- A manifold of finite dimension is orientable exactly when its orientation double cover has a
continuous section. -/
theorem orientationCover_exists_section_iff [FiniteDimensional ℝ E] :
    (∃ s : S → TwistedIBundle.Cover I S,
      Continuous s ∧ ∀ x, TwistedIBundle.Cover.proj (s x) = x) ↔ IsOrientableB I S := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨o, -⟩ := (orientationCover_continuous_section_iff s).1 hs
    exact ⟨o⟩
  · rintro ⟨o⟩
    exact ⟨fun x => TwistedIBundle.Cover.mk x (o.toFun x),
      (orientationCover_continuous_section_iff _).2 ⟨o, fun _ => rfl⟩⟩

/-! ### The twisted `I`-bundle -/

/-- Two pairs give the same point of the twisted `I`-bundle exactly when they are equal or the
second is `(τ ξ, 1 - t)` for the first `(ξ, t)`. -/
theorem twistedIBundle_mk_eq_mk_iff (a b : TwistedIBundle.Cover I S × unitInterval) :
    (TwistedIBundle.mk a : TwistedIBundle I S) = TwistedIBundle.mk b ↔
      b = a ∨ b = (TwistedIBundle.Cover.deck a.1, unitInterval.symm a.2) :=
  TwistedIBundle.mk_eq_mk_iff

/-- The twisted `I`-bundle carries the quotient topology of the product of the orientation double
cover with the interval, and the quotient map is open. -/
theorem twistedIBundle_isQuotientMap_mk :
    IsQuotientMap (TwistedIBundle.mk : TwistedIBundle.Cover I S × unitInterval →
        TwistedIBundle I S) ∧
      IsOpenMap (TwistedIBundle.mk : TwistedIBundle.Cover I S × unitInterval →
        TwistedIBundle I S) :=
  ⟨TwistedIBundle.isQuotientMap_mk, TwistedIBundle.isOpenMap_mk⟩

/-- The bundle projection sends the class of `(ξ, t)` to the point under `ξ`; it is continuous
and onto the manifold. -/
theorem twistedIBundle_proj :
    (∀ a : TwistedIBundle.Cover I S × unitInterval,
      TwistedIBundle.proj (TwistedIBundle.mk a) = TwistedIBundle.Cover.proj a.1) ∧
      Continuous (TwistedIBundle.proj : TwistedIBundle I S → S) ∧
      Function.Surjective (TwistedIBundle.proj : TwistedIBundle I S → S) :=
  ⟨fun _ => rfl, TwistedIBundle.continuous_proj, TwistedIBundle.surjective_proj⟩

/-- The fibres of the twisted `I`-bundle are copies of the interval: for every point `ξ` of the
orientation double cover, `t ↦ [(ξ, t)]` is an embedding of the interval onto the fibre over the
point under `ξ`. -/
theorem twistedIBundle_fibre (ξ : TwistedIBundle.Cover I S) :
    IsEmbedding (fun t : unitInterval => (TwistedIBundle.mk (ξ, t) : TwistedIBundle I S)) ∧
      range (fun t : unitInterval => (TwistedIBundle.mk (ξ, t) : TwistedIBundle I S)) =
        TwistedIBundle.proj ⁻¹' {TwistedIBundle.Cover.proj ξ} :=
  ⟨TwistedIBundle.isEmbedding_mk_left ξ, TwistedIBundle.range_mk_left ξ⟩

/-- The twisted `I`-bundle is an `I`-bundle over the manifold: it is locally trivial with fibre
the interval. -/
theorem twistedIBundle_exists_trivialization (x : S) :
    ∃ e : Trivialization unitInterval (TwistedIBundle.proj : TwistedIBundle I S → S),
      x ∈ e.baseSet :=
  TwistedIBundle.exists_trivialization x

/-- The horizontal boundary, the image of `S' × {0, 1}`, is a copy of the orientation double
cover `S'`: the map `ξ ↦ [(ξ, 0)]` is an embedding of `S'` with that image. -/
theorem twistedIBundle_horizontalBoundary :
    IsEmbedding (fun ξ : TwistedIBundle.Cover I S =>
        (TwistedIBundle.mk (ξ, 0) : TwistedIBundle I S)) ∧
      range (fun ξ : TwistedIBundle.Cover I S =>
          (TwistedIBundle.mk (ξ, 0) : TwistedIBundle I S)) =
        TwistedIBundle.mk '' (univ ×ˢ {0, 1}) :=
  ⟨TwistedIBundle.isEmbedding_mk_zero, TwistedIBundle.range_mk_zero⟩

/-- The level `1/2` is a copy of the manifold itself: there is a continuous section of the
bundle projection that sends the point under `ξ` to the class of `(ξ, 1/2)`, for every point `ξ`
of the orientation double cover. -/
theorem twistedIBundle_exists_midSection :
    ∃ z : S → TwistedIBundle I S, Continuous z ∧ (∀ x, TwistedIBundle.proj (z x) = x) ∧
      ∀ (ξ : TwistedIBundle.Cover I S) (t : unitInterval), (t : ℝ) = 1 / 2 →
        z (TwistedIBundle.Cover.proj ξ) = TwistedIBundle.mk (ξ, t) :=
  TwistedIBundle.exists_midSection

/-- The twisted `I`-bundle over a manifold of finite dimension is homeomorphic over the manifold
to the product with the interval exactly when the manifold is orientable. -/
theorem twistedIBundle_exists_homeomorph_prod_iff [FiniteDimensional ℝ E] :
    (∃ φ : TwistedIBundle I S ≃ₜ S × unitInterval, ∀ p, (φ p).1 = TwistedIBundle.proj p) ↔
      IsOrientableB I S := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact TwistedIBundle.isOrientable_of_homeomorph_prod φ hφ
  · rintro ⟨o⟩
    exact TwistedIBundle.exists_homeomorph_prod o

end General

/-! ### Examples -/

/-- The orientation double cover of the open Möbius strip has no continuous section. -/
theorem orientationCover_moebiusStrip_not_exists_section :
    ¬ ∃ s : MoebiusStrip → TwistedIBundle.Cover 𝓘(ℝ, ℝ × ℝ) MoebiusStrip,
      Continuous s ∧ ∀ x, TwistedIBundle.Cover.proj (s x) = x := by
  rw [orientationCover_exists_section_iff]
  rintro ⟨o⟩
  exact MoebiusStrip.not_exists_coherent_orientation ⟨o.toFun, o.locally_const⟩

/-- The twisted `I`-bundle over the open Möbius strip is twisted: no homeomorphism to the
product of the strip with the interval commutes with the projections to the strip. -/
theorem twistedIBundle_moebiusStrip_not_exists_homeomorph_prod :
    ¬ ∃ φ : TwistedIBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip ≃ₜ MoebiusStrip × unitInterval,
      ∀ p, (φ p).1 = TwistedIBundle.proj p := by
  rw [twistedIBundle_exists_homeomorph_prod_iff]
  rintro ⟨o⟩
  exact MoebiusStrip.not_exists_coherent_orientation ⟨o.toFun, o.locally_const⟩

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- Over a model space, such as a normed space or a half-space, the orientation double cover has
a continuous section and the twisted `I`-bundle is the product with the interval. -/
theorem twistedIBundle_modelSpace :
    (∃ s : H → TwistedIBundle.Cover I H,
      Continuous s ∧ ∀ x, TwistedIBundle.Cover.proj (s x) = x) ∧
      ∃ φ : TwistedIBundle I H ≃ₜ H × unitInterval, ∀ p, (φ p).1 = TwistedIBundle.proj p := by
  obtain ⟨w⟩ := nonempty_orientation_fin_finrank E
  exact ⟨⟨_, (orientationCover_continuous_section_iff _).2 ⟨Orientation.ofModel I w, fun _ => rfl⟩⟩,
    TwistedIBundle.exists_homeomorph_prod (Orientation.ofModel I w)⟩

end Model

end Manifold
