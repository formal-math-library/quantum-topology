/-
A class of first cohomology which vanishes on two open sets with path-connected intersection.
-/
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.SingularCohomology.One
import Mathlib.Topology.Subpath

/-!
# Vanishing of a first cohomology class on a union

The lowest degree of the Mayer–Vietoris sequence: if a space is the union of two open sets whose
intersection is path-connected, a class of first cohomology which vanishes on the loops of each
of the two sets is zero.  The two sets need not be connected.

## Main results

* `AlgebraicTopology.singularCohomologyB.eq_zero_of_isOpen_union`: the criterion.
* `AlgebraicTopology.singularCohomologyB.evalLoop_eq_zero_of_map_eq_zero`: a class whose
  pull-back to a subset is zero vanishes on the loops in that subset.
-/

universe u v w

open CategoryTheory Simplicial Opposite Set unitInterval
open SingularSimplex SingularCochain

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- A class whose pull-back to a subset is zero takes the value `0` on the loops in that
subset. -/
theorem singularCohomologyB.evalLoop_eq_zero_of_map_eq_zero {U : Set X} (ι : C(↥U, X))
    (hι : ∀ y, ι y = y) {c : singularCohomologyB R X A 1}
    (hc : singularCohomologyB.map R A 1 ι c = 0) {x : X} (γ : Path x x) (hγ : ∀ t, γ t ∈ U) :
    singularCohomologyB.evalLoop R A γ c = 0 := by
  have hx : x ∈ U := γ.source ▸ hγ 0
  let δ : Path (⟨x, hx⟩ : ↥U) ⟨x, hx⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have h := congrArg (singularCohomologyB.evalLoop R A δ) hc
  rw [singularCohomologyB.evalLoop_map, map_zero] at h
  refine Eq.trans ?_ h
  have e : (δ.map ι.continuous).cast (hι ⟨x, hx⟩).symm (hι ⟨x, hx⟩).symm = γ :=
    Path.ext (funext fun t => hι (δ t))
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  change (φ : singularCochain X A 1) (ofPath γ) =
    (φ : singularCochain X A 1) (ofPath (δ.map ι.continuous))
  rw [← ofPath_cast (δ.map ι.continuous) (hι ⟨x, hx⟩).symm (hι ⟨x, hx⟩).symm, e]

/-- A cocycle which vanishes on the loops in a subset has a potential on that subset: its value
on a path in the subset is the difference of the values of a function at the two ends. -/
theorem exists_potential_of_forall_ofPath_eq_zero {φ : singularCochain X A 1}
    (hφ : φ ∈ oneCocycles X A) {U : Set X}
    (h : ∀ (x : X) (γ : Path x x), (∀ t, γ t ∈ U) → φ (ofPath γ) = 0) :
    ∃ f : X → A, ∀ (a b : X) (p : Path a b), (∀ t, p t ∈ U) → φ (ofPath p) = f b - f a := by
  classical
  let ι : C(↥U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hψ : singularCochainMap ℤ A 1 ι φ ∈ oneCocycles ↥U A := by
    have hmem : φ ∈ singularCocyclesB ℤ X A 1 :=
      (singularCocycles_one_eq ℤ X A).ge ((mem_oneCocyclesSubmodule ℤ).2 hφ)
    exact (mem_oneCocyclesSubmodule ℤ).1
      ((singularCocycles_one_eq ℤ ↥U A).le (singularCocycleMap ℤ A 1 ι ⟨φ, hmem⟩).2)
  have hval : ∀ {a b : ↥U} (p : Path a b), singularCochainMap ℤ A 1 ι φ (ofPath p) =
      φ (ofPath (p.map ι.continuous)) := fun p => by
    rw [singularCochainMap_apply, toSSet_map_ofPath]
  obtain ⟨ψ, hψe⟩ := mem_oneCoboundaries_of_forall_ofPath_eq_zero ⟨_, hψ⟩ fun x γ =>
    (hval γ).trans (h _ (γ.map ι.continuous) fun t => (γ t).2)
  refine ⟨fun x => if hx : x ∈ U then ψ (vertexAt (⟨x, hx⟩ : ↥U)) else 0, fun a b p hp => ?_⟩
  have ha : a ∈ U := p.source ▸ hp 0
  have hb : b ∈ U := p.target ▸ hp 1
  let q : Path (⟨a, ha⟩ : ↥U) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  have h1 := hψe (ofPath q)
  rw [δ_zero_ofPath, δ_one_ofPath] at h1
  replace h1 := (hval q).symm.trans h1
  have e : q.map ι.continuous = p := Path.ext (funext fun _ => rfl)
  rw [e] at h1
  simp only [dif_pos ha, dif_pos hb]
  exact h1

variable {U V : Set X}

/-- **A class which vanishes on two open sets with path-connected intersection is zero.** -/
theorem singularCohomologyB.eq_zero_of_isOpen_union (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hW : IsPathConnected (U ∩ V)) (c : singularCohomologyB R X A 1)
    (hcU : ∀ (x : X) (γ : Path x x), (∀ t, γ t ∈ U) →
      singularCohomologyB.evalLoop R A γ c = 0)
    (hcV : ∀ (x : X) (γ : Path x x), (∀ t, γ t ∈ V) →
      singularCohomologyB.evalLoop R A γ c = 0) : c = 0 := by
  classical
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have hφ : (φ : singularCochain X A 1) ∈ oneCocycles X A :=
    (mem_oneCocyclesSubmodule R).1 ((singularCocycles_one_eq R X A).le φ.2)
  obtain ⟨f, hf⟩ := exists_potential_of_forall_ofPath_eq_zero hφ hcU
  obtain ⟨g, hg⟩ := exists_potential_of_forall_ofPath_eq_zero hφ hcV
  obtain ⟨w, hw, hwj⟩ := hW
  have hk : ∀ x ∈ U ∩ V, g x + (f w - g w) = f x := fun x hx => by
    have hj := hwj hx
    have h1 := hf _ _ hj.somePath fun t => (hj.somePath_mem t).1
    have h2 := hg _ _ hj.somePath fun t => (hj.somePath_mem t).2
    have h3 := h1.symm.trans h2
    rw [sub_eq_iff_eq_add] at h3
    rw [h3]
    abel
  -- the potential on the union
  let F : X → A := fun x => if x ∈ U then f x else g x + (f w - g w)
  have hFV : ∀ x ∈ V, F x = g x + (f w - g w) := fun x hx => by
    by_cases hxU : x ∈ U
    · exact (if_pos hxU).trans (hk x ⟨hxU, hx⟩).symm
    · exact if_neg hxU
  have hstep : ∀ (a b : X) (p : Path a b), (∀ t, p t ∈ U) ∨ (∀ t, p t ∈ V) →
      (φ : singularCochain X A 1) (ofPath p) = F b - F a := by
    intro a b p hp
    rcases hp with hp | hp
    · rw [hf a b p hp, show F b = f b from if_pos (p.target ▸ hp 1),
        show F a = f a from if_pos (p.source ▸ hp 0)]
    · rw [hg a b p hp, hFV b (p.target ▸ hp 1), hFV a (p.source ▸ hp 0)]
      abel
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero R X A _ fun x γ => ?_
  change (φ : singularCochain X A 1) (ofPath γ) = 0
  let cover : Bool → Set I := fun i => if i then γ ⁻¹' U else γ ⁻¹' V
  have hc₁ : ∀ i, IsOpen (cover i) := by
    intro i
    cases i
    · exact hV.preimage γ.continuous
    · exact hU.preimage γ.continuous
  have hc₂ : (univ : Set I) ⊆ ⋃ i, cover i := by
    intro t _
    rcases hUV.ge (mem_univ (γ t)) with h | h
    · exact mem_iUnion.2 ⟨true, h⟩
    · exact mem_iUnion.2 ⟨false, h⟩
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  have key : ∀ m : ℕ, (φ : singularCochain X A 1) (ofPath (γ.subpath 0 (t m))) =
      F (γ (t m)) - F (γ 0) := by
    intro m
    induction m with
    | zero => rw [ht0, Path.subpath_self, map_ofPath_refl hφ, sub_self]
    | succ m ih =>
      have hsub : (φ : singularCochain X A 1) (ofPath (γ.subpath (t m) (t (m + 1)))) =
          F (γ (t (m + 1))) - F (γ (t m)) := by
        refine hstep _ _ _ ?_
        obtain ⟨i, hi⟩ := ht m
        have hr : ∀ s, γ.subpath (t m) (t (m + 1)) s ∈ γ '' Icc (t m) (t (m + 1)) := fun s => by
          rw [← Path.range_subpath_of_le _ _ _ (htm (Nat.le_succ m))]
          exact mem_range_self s
        cases i
        · exact Or.inr fun s => by
            obtain ⟨u, hu, hu'⟩ := hr s
            exact hu' ▸ hi hu
        · exact Or.inl fun s => by
            obtain ⟨u, hu, hu'⟩ := hr s
            exact hu' ▸ hi hu
      rw [← map_ofPath_eq_of_homotopic hφ
        ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩, map_ofPath_trans hφ, ih, hsub]
      abel
  have h1 := key n
  rw [hn n le_rfl, Path.subpath_zero_one, ofPath_cast, γ.source, γ.target, sub_self] at h1
  exact h1

end AlgebraicTopology
