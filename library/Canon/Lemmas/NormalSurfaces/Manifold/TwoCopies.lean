/-
Two disjoint copies of a gluing of tetrahedra.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Two copies

A gluing repeated on two disjoint sets of tetrahedra has more than one tetrahedron.  It has no
reversed edge if the gluing has none, the same vertices twice, and as space two copies of the
space.

## Main results

* `NormalSurfaces.isSphericalVertex_twoCopies`, `NormalSurfaces.twoCopiesSpace`.
-/

open Equiv TetrahedralGluing Topology

namespace NormalSurfaces

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The gluing on two disjoint copies of the tetrahedra. -/
def twoCopies : TetrahedralGluing (τ × Bool) where
  partner f := (((g.partner (f.1.1, f.2)).1, f.1.2), (g.partner (f.1.1, f.2)).2)
  vertexMap f := g.vertexMap (f.1.1, f.2)
  partner_partner f := by simp [g.partner_partner]
  partner_ne f h := g.partner_ne (f.1.1, f.2)
    (Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2) h))
  vertexMap_self f := g.vertexMap_self (f.1.1, f.2)
  vertexMap_partner f := g.vertexMap_partner (f.1.1, f.2)

/-- The end pairs of the two copies are those of the gluing with the label of the copy. -/
def twoCopiesEndPair : (twoCopies g).EndPair ≃ g.EndPair × Bool where
  toFun := Quot.lift (fun x => (g.endPair (x.1.1, x.2), x.1.2)) (by
    rintro x y ⟨a, hi, hj, rfl⟩
    exact Prod.ext (g.endPair_map hi hj).symm rfl)
  invFun p := Quot.lift (fun x => (twoCopies g).endPair ((x.1, p.2), x.2)) (by
    rintro x y ⟨a, hi, hj, rfl⟩
    exact ((twoCopies g).endPair_map (t := (x.1, p.2)) hi hj).symm) p.1
  left_inv := by
    rintro ⟨x⟩
    rfl
  right_inv := by
    rintro ⟨⟨x⟩, b⟩
    rfl

/-- Tails are taken in each copy. -/
theorem twoCopiesEndPair_tail (e : (twoCopies g).EndPair) :
    twoCopiesEndPair g ((twoCopies g).tail e) =
      (g.tail (twoCopiesEndPair g e).1, (twoCopiesEndPair g e).2) := by
  obtain ⟨x, rfl⟩ := (twoCopies g).exists_endPair e
  rfl

/-- The copies have no reversed edge if the gluing has none. -/
theorem hasNoReversedEdge_twoCopies (hrev : g.HasNoReversedEdge) :
    (twoCopies g).HasNoReversedEdge := fun t i j hij h =>
  hrev t.1 i j hij (congrArg (fun e => (twoCopiesEndPair g e).1) h)

/-- The copies of spherical vertices are spherical. -/
theorem isSphericalVertex_twoCopies (h : ∀ v, g.tail v = v → g.IsSphericalVertex v)
    {w : (twoCopies g).EndPair} (hw : (twoCopies g).tail w = w) :
    (twoCopies g).IsSphericalVertex w := by
  let E := twoCopiesEndPair g
  have htail := twoCopiesEndPair_tail g
  have hv : g.tail (E w).1 = (E w).1 := by
    have := htail w
    rw [hw] at this
    exact (congrArg Prod.fst this).symm
  have hc : ∀ c : (τ × Bool) × Fin 4,
      (twoCopies g).endPair (c.1, c.2, c.2) = w ↔
        g.endPair (c.1.1, c.2, c.2) = (E w).1 ∧ c.1.2 = (E w).2 := fun c => by
    rw [← E.injective.eq_iff]
    exact Prod.ext_iff
  have h1 : Nat.card ((twoCopies g).CornerAt w) = Nat.card (g.CornerAt (E w).1) := by
    refine Nat.card_congr
      ⟨fun c => ⟨(c.1.1.1, c.1.2), ((hc c.1).1 c.2).1⟩,
        fun c => ⟨((c.1.1, (E w).2), c.1.2), (hc _).2 ⟨c.2, rfl⟩⟩, fun c => ?_, fun c => rfl⟩
    exact Subtype.ext (Prod.ext (Prod.ext rfl ((hc c.1).1 c.2).2.symm) rfl)
  have he : ∀ e, ((twoCopies g).tail e = w ∧ e ≠ w) ↔
      (g.tail (E e).1 = (E w).1 ∧ (E e).1 ≠ (E w).1) ∧ (E e).2 = (E w).2 := fun e => by
    rw [← E.injective.eq_iff (a := (twoCopies g).tail e), htail, Prod.ext_iff,
      ← E.injective.ne_iff]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, fun h' => c (Prod.ext h' b)⟩, b⟩,
      fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, fun h' => c (congrArg Prod.fst h')⟩⟩
  have h2 : Nat.card ((twoCopies g).EdgeFrom w) = Nat.card (g.EdgeFrom (E w).1) := by
    refine Nat.card_congr
      ⟨fun e => ⟨(E e.1).1, ((he e.1).1 e.2).1⟩,
        fun e => ⟨E.symm (e.1, (E w).2), (he _).2 (by simp [e.2.1, e.2.2])⟩,
        fun e => Subtype.ext ?_, fun e => Subtype.ext (by simp)⟩
    simp only [← ((he e.1).1 e.2).2, Prod.mk.eta, E.symm_apply_apply]
  unfold TetrahedralGluing.IsSphericalVertex
  rw [h1, h2]
  exact h _ hv

/-- The space of the two copies is two copies of the space. -/
def twoCopiesSpace : (twoCopies g).space ≃ₜ g.space × Bool where
  toFun := Quot.lift (fun p => (Quot.mk g.Glued ⟨p.1.1, p.2⟩, p.1.2)) (by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, ha, ht, hy⟩
    obtain rfl : ((g.partner (t.1, a)).1, t.2) = t' := ht
    exact Prod.ext (Quot.sound ⟨a, ha, rfl, hy⟩) rfl)
  invFun q := Quot.lift (fun p => Quot.mk (twoCopies g).Glued ⟨(p.1, q.2), p.2⟩) (by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨a, ha, ht, hy⟩
    obtain rfl : (g.partner (t, a)).1 = t' := ht
    exact Quot.sound ⟨a, ha, rfl, hy⟩) q.1
  left_inv := by
    rintro ⟨p⟩
    rfl
  right_inv := by
    rintro ⟨⟨p⟩, b⟩
    rfl
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun t => Continuous.prodMk
    (continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))
      (i := t.1))) (show Continuous fun _ : stdSimplex ℝ (Fin 4) => t.2 from continuous_const))
  continuous_invFun := continuous_prod_of_discrete_right.2 fun b => by
    let f : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → (twoCopies g).space :=
      fun p => Quot.mk _ ⟨(p.1, b), p.2⟩
    have hf : Continuous f := continuous_sigma fun t => continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : τ × Bool => stdSimplex ℝ (Fin 4)) (i := (t, b)))
    exact isQuotientMap_quot_mk.continuous_iff.2 hf

end NormalSurfaces
