/-
Arcs of curves modulo boundaries, and sums over the gaps of a parameter interval.
-/
import Canon.Models.FirstHomology
import Mathlib.Analysis.Convex.PathConnected

/-!
# Arcs of curves as singular chains modulo boundaries

An arc of a curve is a singular chain.  Modulo boundaries it is additive in the parameter interval,
unchanged by a change of the parameter, and over a part of the space that lifts to a contractible
space it is a difference of values at the ends.

## Main definitions and results

* `FurtherTheory.SkeinHomology.arc`: the arc of a curve between two parameters.
* `FurtherTheory.SkeinHomology.exists_potential`: an arc inside an embedded ball.
* `FurtherTheory.SkeinHomology.toOpc_clsMap`: the homology class of a loop is its arc.
* `FurtherTheory.SkeinHomology.sub_eq_sum_gaps`: a function which is constant off finitely many
  intervals grows by the sum of its growths over these.
-/

noncomputable section

namespace FurtherTheory.SkeinHomology

open FirstHomology FirstHomology.Singular Set Function

variable {M : Type} [TopologicalSpace M]

/-- The arc of the curve `γ` from the parameter `u` to the parameter `v`, as a singular chain modulo
boundaries. -/
def arc (γ : C(ℝ, M)) (u v : ℝ) : (singularComplex ℤ M).opcycles 1 :=
  opc ℤ M (ch ℤ ((Path.segment u v).map γ.continuous))

/-- Arcs are additive. -/
theorem arc_add (γ : C(ℝ, M)) (u v w : ℝ) : arc γ u v + arc γ v w = arc γ u w := by
  rw [arc, arc, ← opc_trans, ← Path.map_trans]
  exact opc_homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map γ)

/-- The arc over one parameter is zero. -/
theorem arc_self (γ : C(ℝ, M)) (u : ℝ) : arc γ u u = 0 :=
  left_eq_add.1 (arc_add γ u u u).symm

/-- The arc run backwards. -/
theorem arc_sub (γ : C(ℝ, M)) (t u v : ℝ) : arc γ t v - arc γ t u = arc γ u v := by
  rw [← arc_add γ t u v, add_sub_cancel_left]

/-- A change of the parameter. -/
theorem arc_comp (γ : C(ℝ, M)) (φ : C(ℝ, ℝ)) (u v : ℝ) :
    arc (γ.comp φ) u v = arc γ (φ u) (φ v) :=
  opc_homotopic (γ := ((Path.segment u v).map φ.continuous).map γ.continuous)
    ((SimplyConnectedSpace.paths_homotopic _ _).map γ)

/-- Inside the injective image of a subset `B` of a simply connected space an arc is the difference
of the values of one function at its ends. -/
theorem exists_potential {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (φ : C(Y, M))
    {B : Set Y} {ψ : M → Y} (hψ : ContinuousOn ψ (φ '' B)) (hψφ : ∀ y ∈ B, ψ (φ y) = y) :
    ∃ f : M → (singularComplex ℤ M).opcycles 1, ∀ (γ : C(ℝ, M)) (u v : ℝ), u ≤ v →
      (∀ s ∈ Icc u v, γ s ∈ φ '' B) → arc γ u v = f (γ v) - f (γ u) := by
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  let p : ∀ y : Y, Path y₀ y := fun y => (PathConnectedSpace.joined y₀ y).somePath
  refine ⟨fun x => opc ℤ M (ch ℤ ((p (ψ x)).map φ.continuous)), fun γ u v huv hγ => ?_⟩
  let c : C(ℝ, ℝ) := ⟨fun s => max u (min v s), by fun_prop⟩
  have hc : ∀ s, c s ∈ Icc u v := fun s => ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩
  have hcu : c u = u := by simp [c]
  have hcv : c v = v := by simp [c, huv]
  let w : C(ℝ, Y) := ⟨fun s => ψ (γ (c s)),
    hψ.comp_continuous (γ.continuous.comp c.continuous) fun s => hγ _ (hc s)⟩
  have hw : φ.comp w = γ.comp c := by
    ext s
    obtain ⟨y, hy, hys⟩ := hγ _ (hc s)
    simp only [ContinuousMap.comp_apply, w, ContinuousMap.coe_mk, ← hys, hψφ y hy]
  have h1 : arc γ u v =
      opc ℤ M (ch ℤ (((Path.segment u v).map w.continuous).map φ.continuous)) := by
    conv_lhs => rw [← hcu, ← hcv]
    rw [← arc_comp, ← hw]
    rfl
  have h2 : opc ℤ M (ch ℤ ((p (w u)).map φ.continuous)) + arc γ u v =
      opc ℤ M (ch ℤ ((p (w v)).map φ.continuous)) := by
    rw [h1, ← opc_trans, ← Path.map_trans]
    exact opc_homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map φ)
  have hwu : w u = ψ (γ u) := by simp [w, hcu]
  have hwv : w v = ψ (γ v) := by simp [w, hcv]
  rw [hwu, hwv] at h2
  exact eq_sub_of_add_eq' h2

/-- The homology class of a loop is the arc that runs once along it. -/
theorem toOpc_clsMap (κ : C(Circle, M)) {γ : C(ℝ, M)}
    (h : ∀ s, κ (Circle.exp (2 * Real.pi * s)) = γ s) : toOpc ℤ M (clsMap ℤ κ) = arc γ 0 1 := by
  rw [clsMap_eq, toOpc_cls, arc]
  have h0 : γ 0 = κ 1 := by simpa using (h 0).symm
  have h1 : γ 1 = κ 1 := by simpa using (h 1).symm
  rw [← opc_cast _ h0 h1]
  congr 2
  ext t
  simpa [circPath, AffineMap.lineMap_apply] using h t

/-- A function which is constant off finitely many disjoint intervals grows by the sum of its
growths over these. -/
theorem sub_eq_sum_gaps {A K : Type*} [AddCommGroup A] (ℓ : ℝ → A) (a b : K → ℝ)
    (hab : ∀ k, a k < b k) (s : Finset K) {t : ℝ}
    (hd : ∀ k ∈ s, ∀ l ∈ s, ∀ x, x ∈ Ioo (a k) (b k) → x ∈ Ioo (a l) (b l) → k = l) :
    ∀ t', t ≤ t' → (∀ k ∈ s, t ≤ a k ∧ b k ≤ t') →
      (∀ u v, t ≤ u → u ≤ v → v ≤ t' → (∀ k ∈ s, b k ≤ u ∨ v ≤ a k) → ℓ u = ℓ v) →
      ℓ t' - ℓ t = ∑ k ∈ s, (ℓ (b k) - ℓ (a k)) := by
  classical
  induction s using Finset.induction_on_max_value a with
  | empty =>
    intro t' ht _ hc
    rw [Finset.sum_empty, hc t t' le_rfl ht le_rfl (by simp), sub_self]
  | insert k s hk hmax ih =>
    intro t' ht hm hc
    have hle : ∀ l ∈ s, b l ≤ a k := by
      intro l hl
      by_contra hlt
      have hlk : l = k := hd l (Finset.mem_insert_of_mem hl) k (Finset.mem_insert_self k s)
        ((a k + min (b l) (b k)) / 2)
        ⟨by have := hmax l hl; have := lt_min (not_le.1 hlt) (hab k); linarith,
          by have := min_le_left (b l) (b k); linarith [not_le.1 hlt]⟩
        ⟨by have := lt_min (not_le.1 hlt) (hab k); linarith,
          by have := min_le_right (b l) (b k); linarith [hab k]⟩
      exact hk (hlk ▸ hl)
    obtain ⟨h1, h2⟩ := hm k (Finset.mem_insert_self k s)
    rw [Finset.sum_insert hk, ← ih (fun l hl l' hl' => hd l (Finset.mem_insert_of_mem hl) l'
      (Finset.mem_insert_of_mem hl')) (a k) h1
      (fun l hl => ⟨(hm l (Finset.mem_insert_of_mem hl)).1, hle l hl⟩)
      (fun u v hu huv hv h => hc u v hu huv (hv.trans ((hab k).le.trans h2)) fun l hl => ?_),
      hc (b k) t' (h1.trans (hab k).le) h2 le_rfl fun l hl => ?_]
    · abel
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact Or.inl le_rfl
      · exact Or.inl ((hle l hl).trans (hab k).le)
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact Or.inr hv
      · exact h l hl

end FurtherTheory.SkeinHomology

end
