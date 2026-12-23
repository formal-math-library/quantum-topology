/-
Solutions of short isotopies near the cells of a grid.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Basic
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Grid.Cells

/-!
# Solutions near the cells of a grid

A grid solution of an isotopy that is short over the coordinates in a set is a move which is the
end of the isotopy near some cells well inside the set, stands still outside another set and, fibre
by fibre, near the cells over which the isotopy stands still, and displaces every point closely in
the grid.

## Main definitions

* `Topology.EuclideanFactor.IsStill`, `Topology.EuclideanFactor.GridSolution`.
* `Topology.EuclideanFactor.GridExtendable P a B S`: isotopies short over `B` have grid solutions
  near the cells in `S` well inside `B`, with a radius given by the heights and a bound given by
  the size asked for.

## Main results

* `Topology.EuclideanFactor.gridExtendable_empty`.
-/

open Set Filter

noncomputable section

namespace Topology

open PartialFamily CubicalGrid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

namespace EuclideanFactor

variable {m : ℕ}

/-- The isotopy stands still at the parameter `e` over the points of `B` near the cell of `z`. -/
def IsStill (P : EuclideanFactor (Fin m → ℝ) Y) (H : PartialFamily (ℝ × E) Y) (a : ℝ)
    (B : Set (Fin m → ℝ)) (z : Fin m → ℤ) (e : E) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ P.over (B ∩ box a z (a / 2)), H.fn ((τ, e), y) = y

theorem IsStill.of_isFace {P : EuclideanFactor (Fin m → ℝ) Y} {H : PartialFamily (ℝ × E) Y}
    {a : ℝ} {B : Set (Fin m → ℝ)} {f z : Fin m → ℤ} {e : E} (hz : P.IsStill H a B z e)
    (ha : 0 ≤ a) (h : IsFace f z) : P.IsStill H a B f e :=
  fun τ hτ _ hy => hz τ hτ _ (over_mono (inter_subset_inter_right _ (h.box_subset ha)) hy)

theorem IsStill.clamp_mulTime {P : EuclideanFactor (Fin m → ℝ) Y}
    {H : PartialFamily (ℝ × E) Y} {a : ℝ} {B : Set (Fin m → ℝ)} {z : Fin m → ℤ} {e : E}
    (hz : P.IsStill H a B z e) (σ : ℝ) : P.IsStill H.clamp.mulTime a B z (σ, e) :=
  fun τ _ y hy => by
    simpa [PartialFamily.mulTime] using
      hz _ ⟨Real.smoothTransition.nonneg (τ * σ), Real.smoothTransition.le_one _⟩ y hy

/-- The move `Ψ` solves the isotopy over `K` near the cells in `S` whose neighbourhoods of radius
`a / 2` lie in `B`, stands still outside `W` and near the cells over which the isotopy stands still
within `B`, and displaces closely. -/
structure GridSolution (P : EuclideanFactor (Fin m → ℝ) Y) (H : PartialFamily (ℝ × E) Y)
    (Ψ : PartialFamily E Y) (a : ℝ) (B : Set (Fin m → ℝ)) (S : Set (Fin m → ℤ)) (K : Set E)
    (W : Set Y.carrier) (r ε : ℝ) : Prop where
  /-- It is a move. -/
  isMove : Ψ.IsMove
  /-- It keeps the fibres which the isotopy does not move. -/
  trivial : ∀ e, H.TrivialAt e → ∀ y, Ψ.fn (e, y) = y
  /-- It stands still outside `W`. -/
  eq_self : ∀ e y, y ∉ W → Ψ.fn (e, y) = y
  /-- It displaces closely. -/
  close : ∀ e, ∀ y ∈ P.domain, ∀ i, Close a r ε (P.coord y i) (P.coord (Ψ.fn (e, y)) i)
  /-- It stands still near the cells over which the isotopy does. -/
  skip : ∀ e z, P.IsStill H a B z e → ∀ y ∈ P.over (box a z r), Ψ.fn (e, y) = y
  /-- It is the end of the isotopy near the cells in `S` which lie well inside `B`. -/
  exact_near : ∀ e ∈ K, ∀ z ∈ S, box a z (a / 2) ⊆ B → ∀ y ∈ P.over (box a z r),
    Ψ.fn (e, y) = H.fn ((1, e), y)

/-- Isotopies short over `B` have grid solutions near the cells in `S` well inside `B`. -/
def GridExtendable (P : EuclideanFactor (Fin m → ℝ) Y) (a : ℝ) (B : Set (Fin m → ℝ))
    (S : Set (Fin m → ℤ)) : Prop :=
  ∀ h h' : ℝ, h < h' → ∃ r > 0, r ≤ a / 2 ∧ ∀ ε > 0, ∃ δ > 0,
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : PartialFamily (ℝ × E) Y) (U K : Set E),
      IsOpen U → IsCompact K → K ⊆ U → P.IsShortIsotopy H U B ∅ h 1 δ →
        ∃ Ψ, P.GridSolution H Ψ a B S K (P.over B ∩ P.height ⁻¹' Iio h') r ε

theorem gridExtendable_empty (P : EuclideanFactor (Fin m → ℝ) Y) {a : ℝ} (ha : 0 < a)
    (B : Set (Fin m → ℝ)) : P.GridExtendable a B ∅ :=
  fun _ _ _ => ⟨a / 2, by positivity, le_rfl, fun _ε hε => ⟨1, one_pos,
    fun E _ _ _ _ _ _ _ _ _ _ => ⟨PartialFamily.refl E Y, isMove_refl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ _ => Close.refl hε _, fun _ _ _ _ _ => rfl,
      fun _ _ _ hz => hz.elim⟩⟩⟩

/-- A move which stands still outside a set in the part keeps the part. -/
theorem mem_domain_fn_iff (P : EuclideanFactor (Fin m → ℝ) Y) {Ψ : PartialFamily E Y}
    (hΨ : Ψ.IsMove) {W : Set Y.carrier} (hW : W ⊆ P.domain)
    (h : ∀ e y, y ∉ W → Ψ.fn (e, y) = y) (e : E) (y : Y.carrier) :
    Ψ.fn (e, y) ∈ P.domain ↔ y ∈ P.domain := by
  simpa using hΨ.mk_fn_mem_iff (W := univ ×ˢ P.domain)
    (fun z hz => h z.1 z.2 fun h' => hz ⟨True.intro, hW h'⟩) (e, y)

/-- A short isotopy with bent time and an inner time as a further parameter is short. -/
theorem IsShortIsotopy.clamp_mulTime {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : EuclideanFactor V Y} {H : PartialFamily (ℝ × E) Y} {U : Set E} {B : Set V}
    {h ρ δ : ℝ} (hs : P.IsShortIsotopy H U B ∅ h ρ δ) :
    P.IsShortIsotopy H.clamp.mulTime (univ ×ˢ U) B ∅ h ρ δ where
  startsAtId := hs.startsAtId.clamp.mulTime
  mem_source τ _ p hp y hy := by
    simpa [PartialFamily.mulTime, mem_pullback_source] using hs.mem_source _
      ⟨Real.smoothTransition.nonneg (τ * p.1), Real.smoothTransition.le_one _⟩ p.2 hp.2 y hy
  mem_domain τ _ p hp y hy := by
    simpa [PartialFamily.mulTime] using hs.mem_domain _
      ⟨Real.smoothTransition.nonneg (τ * p.1), Real.smoothTransition.le_one _⟩ p.2 hp.2 y hy
  dist_lt τ _ p hp y hy := by
    simpa [PartialFamily.mulTime] using hs.dist_lt _
      ⟨Real.smoothTransition.nonneg (τ * p.1), Real.smoothTransition.le_one _⟩ p.2 hp.2 y hy
  eq_of_le_height τ _ p hp y hy hy' := by
    simpa [PartialFamily.mulTime] using hs.eq_of_le_height _
      ⟨Real.smoothTransition.nonneg (τ * p.1), Real.smoothTransition.le_one _⟩ p.2 hp.2 y hy hy'
  eventually_eq _ hz := hz.elim

end EuclideanFactor

end Topology
