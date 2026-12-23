/-
The universal cover of the product of the torus and the line, and maps of the torus with the same
action on the lattice.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# The universal cover of the product of the torus and the line

The map `((a, b), t) ↦ ((exp a, exp b), t)` covers `(S¹ × S¹) × ℝ`, with the translations by the
vectors of a lattice as deck transformations. Two maps of the torus whose lifts to the plane move
along the lattice in the same way are homotopic, and a preimage of a connected open set is
connected as soon as it contains a connected set that is invariant under the lattice.

## Main results

* `Manifold3.SeparatingTorus.eq_of_cover_comp_eq`: uniqueness of lifts.
* `Manifold3.SeparatingTorus.exists_lift`: existence of lifts.
* `Manifold3.SeparatingTorus.isPreconnected_preimage_cover`: connectedness of preimages.
* `Manifold3.SeparatingTorus.homotopic_of_lift`: maps of the torus with the same lattice action.
-/

noncomputable section

open Set Topology Filter
open scoped Real

namespace Manifold3.SeparatingTorus

/-- The covering of the torus by the plane. -/
def planeCover (v : ℝ × ℝ) : Circle × Circle := (Circle.exp v.1, Circle.exp v.2)

/-- The covering of the product of the torus and the line by space. -/
def cover (v : (ℝ × ℝ) × ℝ) : (Circle × Circle) × ℝ := (planeCover v.1, v.2)

/-- The lattice of periods of the covering of the torus, in the plane. -/
def period : ℤ × ℤ →+ ℝ × ℝ :=
  AddMonoidHom.mk' (fun n => ((n.1 : ℝ) * (2 * π), (n.2 : ℝ) * (2 * π)))
    fun m n => Prod.ext (by simp [add_mul]) (by simp [add_mul])

/-- The periods of the covering of the product of the torus and the line, as vectors of space. -/
def shift : ℤ × ℤ →+ (ℝ × ℝ) × ℝ :=
  (AddMonoidHom.inl (ℝ × ℝ) ℝ).comp period

/-- The periods of the torus are distinct vectors. -/
theorem period_injective : Function.Injective period := by
  intro m n h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [period, AddMonoidHom.mk'_apply] at h1 h2
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  exact Prod.ext (by exact_mod_cast mul_right_cancel₀ hπ h1)
    (by exact_mod_cast mul_right_cancel₀ hπ h2)

/-- The periods of the product are distinct vectors. -/
theorem shift_injective : Function.Injective shift := fun _ _ h =>
  period_injective (congrArg Prod.fst h)

/-- The plane covering identifies exactly the vectors that differ by a period. -/
theorem planeCover_eq_iff {v w : ℝ × ℝ} :
    planeCover v = planeCover w ↔ ∃ n : ℤ × ℤ, v = w + period n := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    exact ⟨(a, b), Prod.ext (by simpa [period] using ha) (by simpa [period] using hb)⟩
  · rintro ⟨n, rfl⟩
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨n.1, by simp [period]⟩)
      (Circle.exp_eq_exp.2 ⟨n.2, by simp [period]⟩)

/-- The covering identifies exactly the vectors that differ by a shift. -/
theorem cover_eq_iff {v w : (ℝ × ℝ) × ℝ} : cover v = cover w ↔ ∃ n, v = w + shift n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := planeCover_eq_iff.1 (congrArg Prod.fst h)
    exact ⟨n, Prod.ext hn (by simpa [shift, cover] using congrArg Prod.snd h)⟩
  · rintro ⟨n, rfl⟩
    exact Prod.ext (planeCover_eq_iff.2 ⟨n, rfl⟩) (by simp [shift, cover])

/-- The shifts are deck translations. -/
theorem cover_add_shift (v : (ℝ × ℝ) × ℝ) (n : ℤ × ℤ) : cover (v + shift n) = cover v :=
  cover_eq_iff.2 ⟨n, rfl⟩

/-- The plane covering is an open quotient map. -/
theorem isOpenQuotientMap_planeCover : IsOpenQuotientMap planeCover :=
  have h : IsOpenQuotientMap Circle.exp :=
    ⟨fun z => ⟨Complex.arg z, Circle.exp_arg z⟩, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  h.prodMap h

private theorem isLocalHomeomorph_prodMap {X Y X' Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'] {f : X → X'} {g : Y → Y'}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  intro p
  obtain ⟨e, he, rfl⟩ := hf p.1
  obtain ⟨e', he', rfl⟩ := hg p.2
  exact ⟨e.prod e', ⟨he, he'⟩, rfl⟩

/-- The covering is a local homeomorphism. -/
theorem isLocalHomeomorph_cover : IsLocalHomeomorph cover :=
  isLocalHomeomorph_prodMap (isLocalHomeomorph_prodMap
    Circle.isCoveringMap_exp.isLocalHomeomorph Circle.isCoveringMap_exp.isLocalHomeomorph)
    (Homeomorph.refl ℝ).isLocalHomeomorph

/-- The covering is surjective. -/
theorem surjective_cover : Function.Surjective cover := fun p =>
  ⟨((Complex.arg p.1.1, Complex.arg p.1.2), p.2),
    Prod.ext (Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)) rfl⟩

/-- Lifts of a map to space through the covering are determined by one value on a connected
space. -/
theorem eq_of_cover_comp_eq {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {f g : Z → (ℝ × ℝ) × ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, cover (f z) = cover (g z)) {z₀ : Z} (h₀ : f z₀ = g z₀) : f = g := by
  have h1 : (fun z => (f z).1.1) = fun z => (g z).1.1 :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun z => congrArg (fun p => p.1.1) (h z)) z₀ (congrArg (fun p => p.1.1) h₀)
  have h2 : (fun z => (f z).1.2) = fun z => (g z).1.2 :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
      (funext fun z => congrArg (fun p => p.1.2) (h z)) z₀ (congrArg (fun p => p.1.2) h₀)
  funext z
  exact Prod.ext (Prod.ext (congrFun h1 z) (congrFun h2 z)) (congrArg (fun p => p.2) (h z))

/-- Maps of a simply connected locally path connected space lift to space through the
covering. -/
theorem exists_lift {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] (f : C(Z, (Circle × Circle) × ℝ)) :
    ∃ F : Z → (ℝ × ℝ) × ℝ, Continuous F ∧ ∀ z, cover (F z) = f z := by
  let z₀ : Z := Classical.arbitrary Z
  obtain ⟨F₁, ⟨-, h₁⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun z => (f z).1.1, by fun_prop⟩ : C(Z, Circle)) z₀ (Complex.arg (f z₀).1.1)
    (Circle.exp_arg _)
  obtain ⟨F₂, ⟨-, h₂⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun z => (f z).1.2, by fun_prop⟩ : C(Z, Circle)) z₀ (Complex.arg (f z₀).1.2)
    (Circle.exp_arg _)
  exact ⟨fun z => ((F₁ z, F₂ z), (f z).2), by fun_prop, fun z =>
    Prod.ext (Prod.ext (congrFun h₁ z) (congrFun h₂ z)) rfl⟩

/-- The preimage of a preconnected open set is preconnected if it contains a preconnected set
that is invariant under the periods. -/
theorem isPreconnected_preimage_cover {A : Set ((Circle × Circle) × ℝ)} (hAo : IsOpen A)
    (hA : IsPreconnected A) {H : Set ((ℝ × ℝ) × ℝ)} (hH : IsPreconnected H) (hne : H.Nonempty)
    (hHA : H ⊆ cover ⁻¹' A) (hHinv : ∀ v ∈ H, ∀ n, v + shift n ∈ H) :
    IsPreconnected (cover ⁻¹' A) := by
  set A' := cover ⁻¹' A with hA'
  have hA'o : IsOpen A' := hAo.preimage isLocalHomeomorph_cover.continuous
  obtain ⟨h₀, hh₀⟩ := hne
  set K₀ := connectedComponentIn A' h₀
  have hHK : H ⊆ K₀ := hH.subset_connectedComponentIn hh₀ hHA
  suffices A' ⊆ K₀ by
    rw [subset_antisymm this (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  intro x hx
  set K := connectedComponentIn A' x
  have hKA : K ⊆ A' := connectedComponentIn_subset _ _
  have hclosed : ∀ y ∈ A, y ∈ closure (cover '' K) → y ∈ cover '' K := by
    intro y hy hcl
    obtain ⟨b, rfl⟩ := surjective_cover y
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hA'o b hy
    obtain ⟨_, ⟨k₀, hk₀, rfl⟩, k, hk, hkk⟩ := mem_closure_iff.1 hcl (cover '' Metric.ball b r)
      (isLocalHomeomorph_cover.isOpenMap _ Metric.isOpen_ball)
      ⟨b, Metric.mem_ball_self hr, rfl⟩
    obtain ⟨n, rfl⟩ := cover_eq_iff.1 hkk
    have hS : (fun v => v + shift n) '' Metric.ball b r ⊆ K := by
      rw [show K = connectedComponentIn A' (k₀ + shift n) from (connectedComponentIn_eq hk)]
      refine ((convex_ball b r).isPreconnected.image _ (by fun_prop)).subset_connectedComponentIn
        ⟨k₀, hk₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      show cover (v + shift n) ∈ A
      rw [cover_add_shift]
      exact hball hv
    exact ⟨b + shift n, hS ⟨b, Metric.mem_ball_self hr, rfl⟩, cover_add_shift _ _⟩
  have hsub : A ⊆ cover '' K ∪ (closure (cover '' K))ᶜ := fun y hy => by
    by_cases h : y ∈ closure (cover '' K)
    · exact Or.inl (hclosed y hy h)
    · exact Or.inr h
  have hall : A ⊆ cover '' K :=
    hA.subset_left_of_subset_union (isLocalHomeomorph_cover.isOpenMap _
      (hA'o.connectedComponentIn)) isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hsub
      ⟨cover x, hx, x, mem_connectedComponentIn hx, rfl⟩
  obtain ⟨k, hk, hkh⟩ := hall (hHA hh₀)
  obtain ⟨n, rfl⟩ := cover_eq_iff.1 hkh
  rw [show K₀ = K from (connectedComponentIn_eq (hHK (hHinv h₀ hh₀ n))).trans
    (connectedComponentIn_eq hk).symm]
  exact mem_connectedComponentIn hx

/-- Two maps of the torus whose lifts to the plane move along the periods in the same way are
homotopic. -/
theorem homotopic_of_lift {f f' : C(Circle × Circle, Circle × Circle)} {F F' : ℝ × ℝ → ℝ × ℝ}
    (hF : Continuous F) (hF' : Continuous F') (hf : ∀ v, planeCover (F v) = f (planeCover v))
    (hf' : ∀ v, planeCover (F' v) = f' (planeCover v)) (M : ℤ × ℤ → ℤ × ℤ)
    (hM : ∀ v n, F (v + period n) = F v + period (M n))
    (hM' : ∀ v n, F' (v + period n) = F' v + period (M n)) : f.Homotopic f' := by
  have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) planeCover) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_planeCover
  have : Continuous planeCover := isOpenQuotientMap_planeCover.continuous
  let q : C(unitInterval × (ℝ × ℝ), unitInterval × (Circle × Circle)) :=
    ⟨Prod.map id planeCover, hq.continuous⟩
  have hq' : IsQuotientMap q := hq.isQuotientMap
  let Φ : C(unitInterval × (ℝ × ℝ), Circle × Circle) :=
    ⟨fun p => planeCover ((1 - (p.1 : ℝ)) • F p.2 + (p.1 : ℝ) • F' p.2), by fun_prop⟩
  have hfac : Function.FactorsThrough Φ q := by
    rintro ⟨s, v⟩ ⟨t, w⟩ h
    simp only [q, ContinuousMap.coe_mk, Prod.map_apply, id_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨n, rfl⟩ := planeCover_eq_iff.1 h
    refine planeCover_eq_iff.2 ⟨M n, ?_⟩
    show (1 - (s : ℝ)) • F (w + period n) + (s : ℝ) • F' (w + period n) = _
    rw [hM, hM']
    module
  let H : C(unitInterval × (Circle × Circle), Circle × Circle) :=
    hq'.lift Φ hfac
  have hH : ∀ s v, H (s, planeCover v) = Φ (s, v) := fun s v =>
    congrFun (congrArg DFunLike.coe (hq'.lift_comp Φ hfac)) (s, v)
  refine ⟨⟨H, fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := isOpenQuotientMap_planeCover.surjective x
    show H (0, planeCover v) = _
    rw [hH, ← hf]
    simp [Φ]
  · obtain ⟨v, rfl⟩ := isOpenQuotientMap_planeCover.surjective x
    show H (1, planeCover v) = _
    rw [hH, ← hf']
    simp [Φ]

end Manifold3.SeparatingTorus
