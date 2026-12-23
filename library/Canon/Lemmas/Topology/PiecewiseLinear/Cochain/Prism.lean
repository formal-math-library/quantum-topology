/-
The prism on a cocycle of degree two between two vertex maps.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.OffCochain

/-!
# Prisms

Between two vertex maps that send each face into one face, a cocycle of degree two gives a function
of pairs.  It is closed where both maps pull the cocycle back to zero, and a point next to all the
images splits it into the values at that point and a difference.

## Main definitions and results

* `SimplicialCochain.prism`: the function.
* `SimplicialCochain.isClosedOn_prism`: it is closed.
* `SimplicialCochain.prism_eq_add`: it splits at a point next to the images.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex

namespace SimplicialCochain

variable {E F : Type*} [AddCommGroup F]
  [Module ℝ F] [DecidableEq F] {K L : SimplicialComplex ℝ F} {φ : (Fin 3 → F) → ℝ}

/-- The prism on `φ` between the maps `f` and `g` over a pair of points. -/
def prism (φ : (Fin 3 → F) → ℝ) (f g : E → F) (p q : E) : ℝ :=
  φ ![f p, g p, g q] - φ ![f p, f q, g q]

variable (hφ : φ ∈ cocycles K L 2) {t : Finset F} (ht : t ∈ K.faces)
include hφ ht

/-- The equation of a cocycle at four points of a face. -/
theorem cocycle_eq {a b c d : F} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hd : d ∈ t) :
    φ ![b, c, d] - φ ![a, c, d] + φ ![a, b, d] - φ ![a, b, c] = 0 := by
  have h : coboundary F 2 φ ![a, b, c, d] = 0 := by
    by_cases hi : Function.Injective ![a, b, c, d]
    · refine hφ.2 _ ⟨hi, K.down_closed ht (fun x hx => ?_) (univ_nonempty.image _)⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      fin_cases i <;> assumption
    · exact hφ.1.1.coboundary.eq_zero hi
  have e : ∀ (i : Fin 4) (u : Fin 3 → F), ![a, b, c, d] ∘ i.succAbove = u →
      φ (![a, b, c, d] ∘ i.succAbove) = φ u := fun _ _ h => h ▸ rfl
  rw [coboundary_apply, Fin.sum_univ_four,
    e 0 ![b, c, d] (funext fun k => by fin_cases k <;> rfl),
    e 1 ![a, c, d] (funext fun k => by fin_cases k <;> rfl),
    e 2 ![a, b, d] (funext fun k => by fin_cases k <;> rfl),
    e 3 ![a, b, c] (funext fun k => by fin_cases k <;> rfl)] at h
  norm_num at h
  linarith

/-- **A point next to the images splits the prism.** -/
theorem prism_eq_add {f g : E → F} {p q : E} {s : F} (hs : s ∈ t)
    (hfp : f p ∈ t) (hfq : f q ∈ t) (hgp : g p ∈ t) (hgq : g q ∈ t) :
    prism φ f g p q = φ ![s, g p, g q] - φ ![f p, f q, s] +
      (φ ![f q, s, g q] - φ ![f p, s, g p]) := by
  have h₁ := cocycle_eq hφ ht hfp hs hgp hgq
  have h₂ := cocycle_eq hφ ht hfp hfq hs hgq
  rw [prism]
  linarith

omit ht in
/-- **The prism between maps into the zeros of a cocycle is closed.** -/
theorem isClosedOn_prism [AddCommGroup E] [Module ℝ E] {M : SimplicialComplex ℝ E} {V : Set E} {f g : E → F}
    (hfg : ∀ s ∈ M.faces, ↑s ⊆ V → ∃ t ∈ K.faces, s.image f ∪ s.image g ⊆ t)
    (hf : ∀ s ∈ M.faces, ↑s ⊆ V → ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, φ ![f x, f y, f z] = 0)
    (hg : ∀ s ∈ M.faces, ↑s ⊆ V → ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, φ ![g x, g y, g z] = 0) :
    IsClosedOn M V (prism φ f g) := by
  intro s hs hsV x hx y hy z hz
  obtain ⟨t, ht, hst⟩ := hfg s hs hsV
  rw [union_subset_iff] at hst
  have mf : ∀ {u}, u ∈ s → f u ∈ t := fun hu => hst.1 (mem_image_of_mem f hu)
  have mg : ∀ {u}, u ∈ s → g u ∈ t := fun hu => hst.2 (mem_image_of_mem g hu)
  have h₁ := cocycle_eq hφ ht (mf hx) (mg hx) (mg hy) (mg hz)
  have h₂ := cocycle_eq hφ ht (mf hx) (mf hy) (mg hy) (mg hz)
  have h₃ := cocycle_eq hφ ht (mf hx) (mf hy) (mf hz) (mg hz)
  have h₄ := hf s hs hsV x hx y hy z hz
  have h₅ := hg s hs hsV x hx y hy z hz
  simp only [prism]
  linarith

end SimplicialCochain
