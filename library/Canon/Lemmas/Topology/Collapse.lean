/-
Collapsing a contractible cofibred subset is a homotopy equivalence.
-/
import Canon.Lemmas.Topology.CofibredAttach
import Canon.Lemmas.Topology.PairHomotopy

/-!
# Collapsing a cofibred subset

A map `q : X → Y` is a *collapse* of the subset `A` of `X` when it is a quotient map that
identifies exactly the points of `A` with each other, so that `Y` is the space `X / A`.  If `A`
is cofibred in `X` and is contracted to a point `x₀` of `A` by a homotopy fixing `x₀`, then the
collapse is a homotopy equivalence of pointed spaces from `(X, x₀)` to `(X / A, q x₀)`.  The
homotopies are explicit and no condition on the base point is needed.

## Main definitions

* `Topology.IsCollapse A q`: the map `q` is a collapse of the subset `A`.

## Main results

* `Topology.IsCollapse.exists_lift`, `Topology.IsCollapse.exists_lift_prod`: maps out of the
  collapsed space.
* `Topology.Cofibred.nonempty_basedHomotopyEquiv_collapse`: the collapse of a contractible
  cofibred subset is a homotopy equivalence of pointed spaces.
* `Topology.Cofibred.image_of_isCollapse`: the image of a cofibred subset under a collapse of
  a smaller subset is cofibred.
-/

universe u v

open unitInterval Set Topology ContinuousMap

namespace Topology

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The map `q : X → Y` is a *collapse* of the subset `A` of `X`: it is a quotient map, and two
points of `X` have the same image exactly when they are equal or both lie in `A`.  Then `Y` is
the space `X / A` obtained from `X` by identifying the points of `A`. -/
def IsCollapse (A : Set X) (q : X → Y) : Prop :=
  IsQuotientMap q ∧ ∀ x x', q x = q x' ↔ x = x' ∨ (x ∈ A ∧ x' ∈ A)

namespace IsCollapse

variable {A : Set X} {q : X → Y}

/-- A collapse is continuous. -/
theorem continuous (hq : IsCollapse A q) : Continuous q :=
  hq.1.continuous

/-- A collapse of `A` maps all points of `A` to one point. -/
theorem eq_of_mem (hq : IsCollapse A q) {a a' : X} (ha : a ∈ A) (ha' : a' ∈ A) : q a = q a' :=
  (hq.2 a a').2 (Or.inr ⟨ha, ha'⟩)

/-- A point with the same image as a point of `A` under a collapse of `A` lies in `A`. -/
theorem mem_of_eq (hq : IsCollapse A q) {x a : X} (ha : a ∈ A) (h : q x = q a) : x ∈ A := by
  rcases (hq.2 x a).1 h with rfl | ⟨hx, -⟩
  · exact ha
  · exact hx

/-- A map on `X` that is constant on `A` descends along a collapse of `A`. -/
theorem exists_lift (hq : IsCollapse A q) {W : Type*} [TopologicalSpace W] (G : C(X, W))
    (hG : ∀ a ∈ A, ∀ a' ∈ A, G a = G a') : ∃ g : C(Y, W), ∀ x, g (q x) = G x := by
  refine Topology.exists_lift hq.1 G fun z z' hzz => ?_
  rcases (hq.2 z z').1 hzz with rfl | ⟨hz, hz'⟩
  · rfl
  · exact hG z hz z' hz'

/-- A family of maps on `X` that are constant on `A`, continuous in a parameter from a locally
compact space, descends along a collapse of `A`. -/
theorem exists_lift_prod (hq : IsCollapse A q) {T W : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] [TopologicalSpace W] (G : C(T × X, W))
    (hG : ∀ t, ∀ a ∈ A, ∀ a' ∈ A, G (t, a) = G (t, a')) :
    ∃ g : C(T × Y, W), ∀ t x, g (t, q x) = G (t, x) := by
  obtain ⟨g, hg⟩ := Topology.exists_lift_prod hq.1
    (⟨fun p : X × T => G (p.2, p.1), by fun_prop⟩ : C(X × T, W)) fun z z' t hzz => by
      rcases (hq.2 z z').1 hzz with rfl | ⟨hz, hz'⟩
      · rfl
      · exact hG t z hz z' hz'
  exact ⟨⟨fun p : T × Y => g (p.2, p.1), by fun_prop⟩, fun t x => hg x t⟩

end IsCollapse

/-- **Collapsing a contractible cofibred subset.**  Let `A` be a cofibred subset of `X` that is
contracted to its point `x₀` by a homotopy `c` fixing `x₀`, and let `q : X → Y` be a collapse of
`A`.  Then `q` is a homotopy equivalence of pointed spaces from `(X, x₀)` to `(Y, q x₀)`. -/
theorem Cofibred.nonempty_basedHomotopyEquiv_collapse {A : Set X} (hA : Cofibred A) {q : X → Y}
    (hq : IsCollapse A q) {x₀ : X} (hx₀ : x₀ ∈ A) (c : C(I × A, A)) (hc0 : ∀ a, c (0, a) = a)
    (hc1 : ∀ a, c (1, a) = ⟨x₀, hx₀⟩) (hcb : ∀ t, c (t, ⟨x₀, hx₀⟩) = ⟨x₀, hx₀⟩) :
    Nonempty (BasedHomotopyEquiv x₀ (q x₀)) := by
  -- extend the contraction of `A` to a homotopy `E` of `X` that starts with the identity
  obtain ⟨E, hE0, hEA, -⟩ := hA.exists_extension (ContinuousMap.id X)
    (⟨fun p : A × I => ((c (p.2, p.1) : A) : X), by fun_prop⟩ : C(A × I, X)) (fun a => by
      change ((c (0, a) : A) : X) = a
      rw [hc0])
  have hEA' : ∀ a ∈ A, ∀ t, E (a, t) ∈ A := fun a ha t => by
    rw [hEA ⟨a, ha⟩ t]
    exact (c (t, ⟨a, ha⟩)).2
  have hE1 : ∀ a ∈ A, E (a, 1) = x₀ := fun a ha => by
    rw [hEA ⟨a, ha⟩ 1]
    change ((c (1, ⟨a, ha⟩) : A) : X) = x₀
    rw [hc1]
  have hEb : ∀ t, E (x₀, t) = x₀ := fun t => by
    rw [hEA ⟨x₀, hx₀⟩ t]
    change ((c (t, ⟨x₀, hx₀⟩) : A) : X) = x₀
    rw [hcb]
  -- the inverse map is induced by the end of `E`
  obtain ⟨g, hg⟩ := hq.exists_lift (⟨fun x => E (x, 1), by fun_prop⟩ : C(X, X))
    fun a ha a' ha' => (hE1 a ha).trans (hE1 a' ha').symm
  -- the homotopy `E` descends to the collapsed space
  obtain ⟨F, hF⟩ := hq.exists_lift_prod
    (⟨fun p : I × X => q (E (p.2, σ p.1)), by
      have := hq.continuous
      fun_prop⟩ : C(I × X, Y))
    fun t a ha a' ha' => hq.eq_of_mem (hEA' a ha _) (hEA' a' ha' _)
  refine ⟨⟨⟨⟨q, hq.continuous⟩, rfl⟩, ⟨g, (hg x₀).trans (hEb 1)⟩, ?_, ?_⟩⟩
  · refine homotopicOfPairs_of_map (⟨fun p : I × X => E (p.2, σ p.1), by fun_prop⟩ : C(I × X, X))
      (fun x => ?_) (fun x => ?_) fun t x hx => ?_
    · change E (x, σ 0) = g (q x)
      rw [unitInterval.symm_zero, hg]
      rfl
    · change E (x, σ 1) = x
      rw [unitInterval.symm_one, hE0]
      rfl
    · rw [mem_singleton_iff] at hx ⊢
      rw [hx]
      exact hEb _
  · refine homotopicOfPairs_of_map F (fun y => ?_) (fun y => ?_) fun t y hy => ?_
    · obtain ⟨x, rfl⟩ := hq.1.surjective y
      rw [hF]
      change q (E (x, σ 0)) = q (g (q x))
      rw [unitInterval.symm_zero, hg]
      rfl
    · obtain ⟨x, rfl⟩ := hq.1.surjective y
      rw [hF]
      change q (E (x, σ 1)) = q x
      rw [unitInterval.symm_one, hE0]
      rfl
    · rw [mem_singleton_iff] at hy ⊢
      rw [hy, hF]
      change q (E (x₀, σ t)) = q x₀
      rw [hEb]

/-- **The image of a cofibred subset under a collapse.**  Let `B` be a cofibred subset of `X`
and let `q : X → Y` be a collapse of a subset `A` of `B`.  Then the image of `B` is cofibred in
`Y`. -/
theorem Cofibred.image_of_isCollapse {A B : Set X} {q : X → Y} (hB : Cofibred B) (hAB : A ⊆ B)
    (hq : IsCollapse A q) : Cofibred (q '' B) := by
  have hqc := hq.continuous
  obtain ⟨u, h, h0, hfix, hu, hmem⟩ := hB
  obtain ⟨u', hu'⟩ := hq.exists_lift u fun a ha a' ha' => by
    rw [(hu a).2 (hAB ha), (hu a').2 (hAB ha')]
  obtain ⟨g, hg⟩ := hq.exists_lift_prod
    (⟨fun p : I × X => q (h (p.2, p.1)), by fun_prop⟩ : C(I × X, Y)) fun t a ha a' ha' => by
      change q (h (a, t)) = q (h (a', t))
      rw [hfix a (hAB ha), hfix a' (hAB ha')]
      exact hq.eq_of_mem ha ha'
  replace hg : ∀ (t : I) (x : X), g (t, q x) = q (h (x, t)) := hg
  have hmemB : ∀ x, q x ∈ q '' B ↔ x ∈ B := fun x => by
    constructor
    · rintro ⟨b, hb, hbx⟩
      rcases (hq.2 b x).1 hbx with rfl | ⟨-, hx⟩
      · exact hb
      · exact hAB hx
    · exact fun hx => mem_image_of_mem q hx
  refine ⟨u', ⟨fun p => g (p.2, p.1), by fun_prop⟩, fun y => ?_, ?_, fun y => ?_,
    fun y t hyt => ?_⟩
  · obtain ⟨x, rfl⟩ := hq.1.surjective y
    change g (0, q x) = q x
    rw [hg, h0]
  · rintro _ ⟨b, hb, rfl⟩ t
    change g (t, q b) = q b
    rw [hg, hfix b hb]
  · obtain ⟨x, rfl⟩ := hq.1.surjective y
    rw [hu', hu, hmemB]
  · obtain ⟨x, rfl⟩ := hq.1.surjective y
    rw [hu'] at hyt
    change g (t, q x) ∈ q '' B
    rw [hg]
    exact mem_image_of_mem q (hmem x t hyt)

end Topology
