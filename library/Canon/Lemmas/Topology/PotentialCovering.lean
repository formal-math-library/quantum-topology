/-
Covering spaces built from local potentials with values in a group, and the monodromy of loops
that cross from one chart to another.
-/
import Canon.Lemmas.Topology.CoveringLift
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Group

/-!
# Coverings from local potentials

Let `B` be a space with an open cover `baseSet i` and, on each member of the cover, a function
`pot i` with values in a group `G`, a *potential*.  If the quotients `(pot j)⁻¹ * pot i` are
locally constant on the overlaps, the potentials glue the trivial bundles `baseSet i × F`, for
any space `F` on which `G` acts, to a bundle over `B`, a covering if `F` is discrete: the point with
coordinate `s` in the chart `i` has the coordinate `((pot j y)⁻¹ * pot i y) • s` in the chart `j`.

* `PotentialCovering.Atlas`: the cover with its potentials.
* `PotentialCovering.Atlas.core`: the bundle, as a `FiberBundleCore`.
* `PotentialCovering.Atlas.lifts_of_mem_baseSet`: a path inside one chart lifts with a constant
  coordinate.
* `PotentialCovering.Atlas.lifts_loop`: a loop that leaves a chart `i₀` with trivial potential,
  runs through a chart `i` from `p` to `q`, and returns through `i₀`, lifts to a path from the
  coordinate `s` to the coordinate `(pot i q * (pot i p)⁻¹) • s`.
* `PotentialCovering.Atlas.exists_not_homotopic`: two such loops whose group elements do not
  commute on some point of `F` do not commute up to homotopy.
-/

open Topology Set unitInterval

namespace PotentialCovering

/-- An open cover of `B` with a potential on each member, with values in the group `G`, whose
quotients are locally constant on the overlaps. -/
structure Atlas (ι : Type*) (B : Type*) [TopologicalSpace B] (G : Type*) [Group G] where
  /-- The members of the cover. -/
  baseSet : ι → Set B
  /-- The members of the cover are open. -/
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  /-- A member of the cover around each point. -/
  indexAt : B → ι
  /-- Each point lies in its member. -/
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  /-- The potentials. -/
  pot : ι → B → G
  /-- The quotients of the potentials are locally constant on the overlaps. -/
  pot_ratio : ∀ i j, ∀ y ∈ baseSet i ∩ baseSet j,
    ∀ᶠ y' in 𝓝 y, (pot j y')⁻¹ * pot i y' = (pot j y)⁻¹ * pot i y

namespace Atlas

variable {ι : Type*} {B : Type*} [TopologicalSpace B] {G : Type*} [Group G]
  (A : Atlas ι B G) (F : Type*) [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]

/-- The bundle with fibre `F` glued from the trivial bundles over the members of the cover by the
quotients of the potentials. -/
def core : FiberBundleCore ι B F where
  baseSet := A.baseSet
  isOpen_baseSet := A.isOpen_baseSet
  indexAt := A.indexAt
  mem_baseSet_at := A.mem_baseSet_at
  coordChange i j y s := ((A.pot j y)⁻¹ * A.pot i y) • s
  coordChange_self i y _ s := by simp
  continuousOn_coordChange i j := by
    rintro ⟨y, s⟩ ⟨hy, -⟩
    apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fun p : B × F => ((A.pot j y)⁻¹ * A.pot i y) • p.2) (y, s) :=
      (continuous_snd.const_smul _).continuousAt
    refine hc.congr ?_
    have h := (A.pot_ratio i j y hy).prod_inl_nhds s
    filter_upwards [h] with p hp
    exact (congrArg (· • p.2) hp).symm
  coordChange_comp i j k y _ s := by
    simp only [smul_smul]
    congr 1
    group

/-- The point of the bundle over `y` with coordinate `s` in the chart `i`. -/
def pt (i : ι) (y : B) (s : F) : (A.core F).TotalSpace :=
  ⟨y, (A.core F).coordChange i (A.indexAt y) y s⟩

variable {F}

/-- The point of the bundle over `y` with a given coordinate in a chart projects to `y`. -/
@[simp]
theorem proj_pt (i : ι) (y : B) (s : F) : (A.core F).proj (A.pt F i y s) = y := rfl

/-- The same point in another chart. -/
theorem pt_eq (i j : ι) (y : B) (s : F) :
    A.pt F i y s = A.pt F j y (((A.pot j y)⁻¹ * A.pot i y) • s) := by
  unfold pt
  congr 1
  change ((A.pot (A.indexAt y) y)⁻¹ * A.pot i y) • s =
    ((A.pot (A.indexAt y) y)⁻¹ * A.pot j y) • ((A.pot j y)⁻¹ * A.pot i y) • s
  rw [smul_smul]
  congr 1
  group

/-- Different coordinates in a chart give different points. -/
theorem pt_injective (i : ι) (y : B) : Function.Injective (A.pt F i y) := by
  intro s s' h
  have h2 : ((A.pot (A.indexAt y) y)⁻¹ * A.pot i y) • s =
      ((A.pot (A.indexAt y) y)⁻¹ * A.pot i y) • s' := by
    have := congrArg (fun p : (A.core F).TotalSpace => (A.core F).localTrivAt y p) h
    have h3 := congrArg Prod.snd this
    simp only [pt, FiberBundleCore.localTrivAt_apply_mk] at h3
    exact h3
  exact (MulAction.injective _) h2

/-- The projection of the bundle is a covering map. -/
theorem isCoveringMap_proj [DiscreteTopology F] : IsCoveringMap (A.core F).proj :=
  FiberBundle.isCoveringMap

/-- A path inside a chart lifts with a constant coordinate. -/
theorem lifts_of_mem_baseSet (i : ι) {a b : B} (γ : Path a b) (hγ : ∀ t, γ t ∈ A.baseSet i)
    (s : F) : CoveringLift.Lifts (A.core F).proj id γ (A.pt F i a s) (A.pt F i b s) := by
  have hc : Continuous fun t : I => A.pt F i (γ t) s := by
    have h1 : ContinuousOn ((A.core F).localTriv i).toOpenPartialHomeomorph.symm
        ((A.core F).localTriv i).target :=
      ((A.core F).localTriv i).toOpenPartialHomeomorph.continuousOn_symm
    have h2 : Continuous fun t : I => ((γ t, s) : B × F) := γ.continuous.prodMk continuous_const
    have h3 : ∀ t : I, ((γ t, s) : B × F) ∈ ((A.core F).localTriv i).target := fun t =>
      ((A.core F).mem_localTriv_target i _).2 (hγ t)
    exact h1.comp_continuous h2 h3
  refine ⟨⟨fun t => A.pt F i (γ t) s, hc⟩, ?_, ?_, fun t => rfl⟩
  · change A.pt F i (γ 0) s = _
    rw [γ.source]
  · change A.pt F i (γ 1) s = _
    rw [γ.target]

/-- A loop that leaves the base point through a chart `i₀` whose potential is trivial, runs
through a chart `i` from `p` to `q`, and returns through `i₀`, lifts to a path from the point with
coordinate `s` to the point with coordinate `(pot i q * (pot i p)⁻¹) • s`. -/
theorem lifts_loop (i₀ i : ι) (h₀ : ∀ y ∈ A.baseSet i₀, A.pot i₀ y = 1) {x₀ p q : B}
    (δ₁ : Path x₀ p) (hδ₁ : ∀ t, δ₁ t ∈ A.baseSet i₀) (β : Path p q)
    (hβ : ∀ t, β t ∈ A.baseSet i) (δ₂ : Path q x₀) (hδ₂ : ∀ t, δ₂ t ∈ A.baseSet i₀) (s : F) :
    CoveringLift.Lifts (A.core F).proj id ((δ₁.trans β).trans δ₂) (A.pt F i₀ x₀ s)
      (A.pt F i₀ x₀ ((A.pot i q * (A.pot i p)⁻¹) • s)) := by
  have hp₀ : p ∈ A.baseSet i₀ := by simpa using hδ₁ 1
  have hq₀ : q ∈ A.baseSet i₀ := by simpa using hδ₂ 0
  have l₁ := A.lifts_of_mem_baseSet i₀ δ₁ hδ₁ s
  have l₂ := A.lifts_of_mem_baseSet i β hβ ((A.pot i p)⁻¹ • s)
  have l₃ := A.lifts_of_mem_baseSet i₀ δ₂ hδ₂ ((A.pot i q * (A.pot i p)⁻¹) • s)
  have e₁ : A.pt F i₀ p s = A.pt F i p ((A.pot i p)⁻¹ • s) := by
    rw [A.pt_eq i₀ i p s, h₀ p hp₀, mul_one]
  have e₂ : A.pt F i q ((A.pot i p)⁻¹ • s) =
      A.pt F i₀ q ((A.pot i q * (A.pot i p)⁻¹) • s) := by
    rw [A.pt_eq i i₀ q, h₀ q hq₀, inv_one, one_mul, smul_smul]
  rw [e₁] at l₁
  rw [e₂] at l₂
  exact (l₁.trans l₂).trans l₃

omit [ContinuousConstSMul G F] in
/-- Two loops as in `lifts_loop`, through charts `i` and `j`, whose group elements do not commute
on some point of a discrete fibre, do not commute up to homotopy. -/
theorem exists_not_homotopic [DiscreteTopology F] (i₀ i j : ι)
    (h₀ : ∀ y ∈ A.baseSet i₀, A.pot i₀ y = 1) {x₀ : B}
    (hconn : ∀ y ∈ A.baseSet i₀, JoinedIn (A.baseSet i₀) x₀ y) {p q p' q' : B}
    (hp : p ∈ A.baseSet i₀) (hq : q ∈ A.baseSet i₀) (hpq : JoinedIn (A.baseSet i) p q)
    (hp' : p' ∈ A.baseSet i₀) (hq' : q' ∈ A.baseSet i₀) (hpq' : JoinedIn (A.baseSet j) p' q')
    (s : F)
    (hne : (A.pot j q' * (A.pot j p')⁻¹) • (A.pot i q * (A.pot i p)⁻¹) • s ≠
      (A.pot i q * (A.pot i p)⁻¹) • (A.pot j q' * (A.pot j p')⁻¹) • s) :
    ∃ a b : Path x₀ x₀, ¬ (a.trans b).Homotopic (b.trans a) := by
  have : ContinuousConstSMul G F := ⟨fun _ => continuous_of_discreteTopology⟩
  obtain ⟨δ₁, hδ₁⟩ := hconn p hp
  obtain ⟨δ₂, hδ₂⟩ := (hconn q hq).symm
  obtain ⟨β, hβ⟩ := hpq
  obtain ⟨δ₁', hδ₁'⟩ := hconn p' hp'
  obtain ⟨δ₂', hδ₂'⟩ := (hconn q' hq').symm
  obtain ⟨β', hβ'⟩ := hpq'
  refine ⟨(δ₁.trans β).trans δ₂, (δ₁'.trans β').trans δ₂', ?_⟩
  have la := A.lifts_loop (F := F) i₀ i h₀ δ₁ hδ₁ β hβ δ₂ hδ₂
  have lb := A.lifts_loop (F := F) i₀ j h₀ δ₁' hδ₁' β' hβ' δ₂' hδ₂'
  refine CoveringLift.not_homotopic_of_lifts (s := univ)
    (A.isCoveringMap_proj (F := F)).isCoveringMapOn continuous_id (fun _ => mem_univ _)
    (la s) (lb _) (lb s) (la _) ?_
  exact fun h => hne (A.pt_injective i₀ x₀ h)

end Atlas

end PotentialCovering
