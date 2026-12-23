/-
The numbers of rigid trajectories are sums over homotopy classes of paths.
-/
import Canon.Lemmas.Supplements.Monopole.PathClasses.Dimension
import Canon.Lemmas.Supplements.Monopole.PathClasses.Finite
import Canon.Lemmas.MonopoleFloer.DimensionUnique
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Rigid trajectories and homotopy classes of paths

Let `a` and `b` be classes of critical points and `z` a homotopy class of paths from `a` to `b`.
The trajectories in `z` that are not constant form the space `M̆_z(a, b)`, up to translations.  The
number `n_z(a, b)` is that of its points modulo two if its dimension is zero, and zero otherwise.

The rigid trajectories from `a` to `b` are the points of all `M̆_z(a, b)` of dimension zero.  So
their number modulo two is the sum of the numbers `n_z(a, b)`, of which finitely many do not vanish.

## Main definitions

* `Supplements.Monopole.classTrajectories hu0 z`: the space `M̆_z(a, b)`.
* `Supplements.Monopole.classNumber hu0 z`: the number `n_z(a, b)`.
* `Supplements.Monopole.classReducibleTrajectories hu0 z`,
  `Supplements.Monopole.classReducibleNumber hu0 z`: those of the reducible trajectories.

## Main results

* `Supplements.Monopole.parity_rigidTrajectories`: **the sum of the numbers** `n_z(a, b)`.
* `Supplements.Monopole.parity_rigidReducibleTrajectories`: **reducible trajectories**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace Supplements.Monopole

/-- The number modulo two of the elements of a finite disjoint union. -/
private theorem parity_iUnion {α ι : Type*} {M : ι → Set α}
    (hM : Pairwise fun i j => Disjoint (M i) (M j)) (h : (⋃ i, M i).Finite) :
    {i | (M i).Nonempty}.Finite ∧ parity (⋃ i, M i) = ∑ᶠ i, parity (M i) := by
  let I := {i | (M i).Nonempty}
  choose x hx using fun i : I => i.2
  have := h.to_subtype
  have hI : Finite I := Finite.of_injective (β := ⋃ i, M i)
    (fun i => ⟨x i, mem_iUnion.2 ⟨i, hx i⟩⟩) fun i j hij => Subtype.ext <| by_contra fun hne =>
      disjoint_left.1 (hM hne) (hx i) (mem_of_eq_of_mem (Subtype.ext_iff.1 hij) (hx j))
  have h1 : ⋃ i, M i = ⋃ i : I, M i :=
    Subset.antisymm (iUnion_subset fun i x hx => mem_iUnion.2 ⟨⟨i, x, hx⟩, hx⟩)
      (iUnion_subset fun i => subset_iUnion M i)
  have h2 := ncard_iUnion_of_finite (s := fun i : I => M i) (fun i => h.subset (subset_iUnion M i))
    fun i j hij => hM (Subtype.coe_injective.ne hij)
  refine ⟨toFinite I, ?_⟩
  rw [parity, h1, h2, Nat.cast_finsum]
  refine (finsum_set_coe_eq_finsum_mem (f := fun i => parity (M i)) I).trans ?_
  rw [← finsum_mem_univ fun i => parity (M i)]
  refine finsum_mem_inter_support_eq' _ _ _ fun i hi => iff_of_true ?_ (mem_univ i)
  exact nonempty_iff_ne_empty.2 fun h => hi (by simp [parity, h])

attribute [local instance] configurationTopology

section

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0)
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {a b : CriticalClass he u q}
  (z : Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b))

/-- The space `M̆_z(a, b)`: the trajectories in the homotopy class `z`, up to gauge transformations
and translations, without the constant ones. -/
def classTrajectories : Set (Set (ℝ → BlownUp Y)) :=
  {P | ∃ γ, IsTrajectory he u q a b γ ∧ ¬ IsConstantModuloGauge (e := e) he u γ ∧
    IsInClass hu0 z γ ∧ P = unparametrisedOrbit he u γ}

/-- The reducible part of the space `M̆_z(a, b)`. -/
def classReducibleTrajectories : Set (Set (ℝ → BlownUp Y)) :=
  {P | ∃ γ, IsTrajectory he u q a b γ ∧ ¬ IsConstantModuloGauge (e := e) he u γ ∧
    (∀ t, (γ t).radius = 0) ∧ IsInClass hu0 z γ ∧ P = unparametrisedOrbit he u γ}

open Classical in
/-- The number `n_z(a, b)`: that of the points of `M̆_z(a, b)` modulo two, if the parametrised
trajectories in the class `z` form a moduli space of dimension one, and zero otherwise. -/
def classNumber : ZMod 2 :=
  if ∀ γ, IsTrajectory he u q a b γ → IsInClass hu0 z γ → HasDimension he u q γ 1
  then parity (classTrajectories hu0 z) else 0

open Classical in
/-- The number `n̄_z(a, b)`: that of the points of the reducible part of `M̆_z(a, b)` modulo two, if
the reducible parametrised trajectories in the class `z` form a moduli space of dimension one, and
zero otherwise. -/
def classReducibleNumber : ZMod 2 :=
  if ∀ γ, IsTrajectory he u q a b γ → (∀ t, (γ t).radius = 0) → IsInClass hu0 z γ →
    HasReducibleDimension he u q γ 1
  then parity (classReducibleTrajectories hu0 z) else 0

/-- The trajectories with a property whose moduli spaces have dimension one, counted in each
homotopy class. -/
private theorem parity_eq_finsum {R : (ℝ → BlownUp Y) → Prop} {H : (ℝ → BlownUp Y) → ℕ → Prop}
    (hH : ∀ z : Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b), ∃ n,
      ∀ γ, IsTrajectory he u q a b γ → R γ → IsInClass hu0 z γ → H γ n)
    (hH' : ∀ {γ m n}, H γ m → H γ n → m = n)
    {M : Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b) → Set (Set (ℝ → BlownUp Y))}
    (hM : ∀ {z P}, P ∈ M z ↔ ∃ γ, IsTrajectory he u q a b γ ∧
      ¬ IsConstantModuloGauge (e := e) he u γ ∧ R γ ∧ IsInClass hu0 z γ ∧
        P = unparametrisedOrbit he u γ)
    {S : Set (Set (ℝ → BlownUp Y))} (hS : S.Finite) (hSM : ∀ {P}, P ∈ S ↔ ∃ γ,
      IsTrajectory he u q a b γ ∧ ¬ IsConstantModuloGauge (e := e) he u γ ∧ R γ ∧ H γ 1 ∧
        P = unparametrisedOrbit he u γ)
    {n : Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b) → ZMod 2}
    (hn : ∀ z, ((∀ γ, IsTrajectory he u q a b γ → R γ → IsInClass hu0 z γ → H γ 1) →
      n z = parity (M z)) ∧ (¬ (∀ γ, IsTrajectory he u q a b γ → R γ → IsInClass hu0 z γ → H γ 1) →
        n z = 0)) :
    {z | n z ≠ 0}.Finite ∧ parity S = ∑ᶠ z, n z := by
  let M' (z) := {P ∈ M z | ∀ γ, IsTrajectory he u q a b γ → R γ → IsInClass hu0 z γ → H γ 1}
  have h1 : n = fun z => parity (M' z) := funext fun z => by
    by_cases h : ∀ γ, IsTrajectory he u q a b γ → R γ → IsInClass hu0 z γ → H γ 1
    · rw [(hn z).1 h, show M' z = M z from ext fun P => and_iff_left h]
    · rw [(hn z).2 h, show M' z = ∅ from eq_empty_of_forall_notMem fun P hP => h hP.2]
      simp [parity]
  have h2 : S = ⋃ z, M' z := by
    refine Subset.antisymm (fun P hP => ?_) (iUnion_subset fun z P hP => ?_)
    · obtain ⟨γ, hγ, hc, hR, h1, rfl⟩ := hSM.1 hP
      have hz := (isInClass_iff hu0 hγ).2 rfl
      obtain ⟨m, hm⟩ := hH (trajectoryClass hu0 hγ)
      obtain rfl := hH' h1 (hm γ hγ hR hz)
      exact mem_iUnion.2 ⟨_, hM.2 ⟨γ, hγ, hc, hR, hz, rfl⟩, hm⟩
    · obtain ⟨γ, hγ, hc, hR, h, rfl⟩ := hM.1 hP.1
      exact hSM.2 ⟨γ, hγ, hc, hR, hP.2 γ hγ hR h, rfl⟩
  have h3 : Pairwise fun z z' => Disjoint (M' z) (M' z') := fun z z' hz =>
    disjoint_left.2 fun P hP hP' => by
      obtain ⟨γ, hγ, -, -, h, rfl⟩ := hM.1 hP.1
      obtain ⟨γ', hγ', -, -, h', hP'⟩ := hM.1 hP'.1
      refine hz (((isInClass_iff hu0 hγ).1 h).symm.trans ?_)
      rw [← (isInClass_iff hu0 hγ').1 h']
      exact trajectoryClass_eq_of_mem_unparametrisedOrbit hu0 hγ' hγ
        (hP' ▸ mem_unparametrisedOrbit_self hu0 γ)
  obtain ⟨h4, h5⟩ := parity_iUnion h3 (h2 ▸ hS)
  refine ⟨h4.subset fun z hz => nonempty_iff_ne_empty.2 fun h => hz ?_, h1 ▸ h2 ▸ h5⟩
  simp [h1, h, parity]

end

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) (a b : CriticalClass he u q)

include hu hq ha

/-- **The number of rigid trajectories** from `a` to `b` modulo two is the sum of the numbers
`n_z(a, b)` over the homotopy classes `z` of paths, of which finitely many do not vanish. -/
theorem parity_rigidTrajectories :
    {z : Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b) |
      classNumber hu0 z ≠ 0}.Finite ∧
    parity (rigidTrajectories he u q a b) =
      ∑ᶠ z : Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b), classNumber hu0 z :=
  parity_eq_finsum hu0 (R := fun _ => True) (H := HasDimension he u q)
    (fun z => (exists_hasDimension_class hu hu0 hq ha z).imp fun n hn γ hγ _ h =>
      hn γ hγ ((isInClass_iff hu0 hγ).1 h))
    (HasDimensionWithin.eq_of_hasDimensionWithin he u q) (M := classTrajectories hu0)
    (by simp [classTrajectories]) (finite_rigidTrajectories hu hu0 hq ha a b)
    (by simp [rigidTrajectories]) fun z => ⟨fun h => if_pos fun γ hγ => h γ hγ trivial,
      fun h => if_neg fun h' => h fun γ hγ _ => h' γ hγ⟩

/-- **The number of rigid reducible trajectories** from `a` to `b` modulo two is the sum of the
numbers `n̄_z(a, b)` over the homotopy classes `z`, of which finitely many do not vanish. -/
theorem parity_rigidReducibleTrajectories :
    {z : Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b) |
      classReducibleNumber hu0 z ≠ 0}.Finite ∧
    parity (rigidReducibleTrajectories he u q a b) =
      ∑ᶠ z : Path.Homotopic.Quotient (classPoint hu0 a) (classPoint hu0 b),
        classReducibleNumber hu0 z := by
  obtain ⟨n, hn⟩ := exists_hasReducibleDimension hu hu0 hq ha a b
  exact parity_eq_finsum hu0 (R := fun γ => ∀ t, (γ t).radius = 0)
    (H := HasReducibleDimension he u q) (fun z => ⟨n, fun γ hγ h0 _ => hn γ hγ h0⟩)
    (HasDimensionWithin.eq_of_hasDimensionWithin he u q) (M := classReducibleTrajectories hu0)
    .rfl (finite_rigidReducibleTrajectories hu hu0 hq ha a b) .rfl fun z =>
      ⟨fun h => if_pos h, fun h => if_neg h⟩

end Supplements.Monopole
