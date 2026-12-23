import Canon.Other.Proofs.Lemmas.Knot.Closure.CrossinglessKnot
import Canon.Other.Proofs.Lemmas.Knot.Polygon.KnotType
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Planar polygons and triangles are unknotted

An embedded polygon in a horizontal plane has smoothings with embedded shadows, so it is
unknotted. Every triangle that is not degenerate moves to a horizontal one through such triangles.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Polygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- Knots of the type of an embedded polygon in a horizontal plane are unknots. -/
theorem isUnknot_of_horizontal {p : ℕ → E} (he : IsEmbedded m p) {c : ℝ}
    (hz : ∀ k ≤ m, p k 2 = c) {K : Knot} (hK : K.type = type p he) : K.1.IsUnknot := by
  have hm := he.pos
  obtain ⟨δ₀, hδ₀, H⟩ := exists_knot_type he (isTimed_uniformTime (p := p) hm he.closed)
  obtain ⟨K₀, hK₀, hK₀t⟩ := H (δ₀ / 2) ⟨half_pos hδ₀, half_lt_self hδ₀⟩
  suffices h₀ : K₀.1.IsUnknot by
    have hiso : K.1.IsIsotopic K₀.1 := Quotient.exact (hK.trans hK₀t.symm)
    exact Link.IsIsotopicUnoriented.trans hiso.isIsotopicUnoriented h₀
  have hvel : ∀ k, velocity m p (uniformTime m) k 2 = 0 := fun k => by
    simp [velocity, hz _ (Nat.mod_lt k hm : k % m < m), hz _ (Nat.mod_lt k hm).le]
  have hzero : ∀ t, K₀.curve t 2 = c := fun t => by
    rw [hK₀]
    simp [curve, hinged, bend, hvel, hz 0 (Nat.zero_le m)]
  have hone : ∀ i : Fin K₀.1.numComponents, K₀.1.curve i = K₀.curve := fun i => by
    have : Subsingleton (Fin K₀.1.numComponents) :=
      Fin.subsingleton_iff_le_one.2 (le_of_eq K₀.2)
    simp only [Knot.curve]
    congr 1
    exact Subsingleton.elim _ _
  refine Knot.isUnknot_of_shadow_injective K₀ (fun i t h => ?_) fun ⟨i, s⟩ ⟨j, t⟩ hs ht h => ?_
  · refine K₀.1.deriv_ne_zero i t (PiLp.ext fun k => ?_)
    have hdiff : DifferentiableAt ℝ (K₀.1.curve i) t :=
      ((K₀.1.smooth i).differentiable (by simp)).differentiableAt
    have hcoord : ∀ k, HasDerivAt (fun s => K₀.1.curve i s k) (deriv (K₀.1.curve i) t k) t :=
      fun k => by
        exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.comp_hasDerivAt t
          hdiff.hasDerivAt
    have e : deriv (K₀.1.shadow i) t =
        (deriv (K₀.1.curve i) t 0, deriv (K₀.1.curve i) t 1) :=
      ((hcoord 0).prodMk (hcoord 1)).deriv
    rw [e, Prod.mk_eq_zero] at h
    fin_cases k
    · exact h.1
    · exact h.2
    · show deriv (K₀.1.curve i) t 2 = 0
      rw [← (hcoord 2).deriv, hone i, funext hzero, deriv_const]
  · have e : K₀.1.curve i s = K₀.1.curve j t := by
      simp only [Link.shadow, Prod.mk.injEq] at h
      ext k
      fin_cases k
      · exact h.1
      · exact h.2
      · show K₀.1.curve i s 2 = K₀.1.curve j t 2
        rw [hone i, hone j, hzero, hzero]
    obtain ⟨rfl, n, hn⟩ := K₀.1.eq_imp i j s t e
    refine Prod.ext rfl (show s = t from ?_)
    obtain rfl : n = 0 := by
      have : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith [hs.2, ht.1, hs.1, ht.2],
        by linarith [hs.2, ht.1, hs.1, ht.2]⟩
      have h1 : (-1 : ℤ) < n := by exact_mod_cast this.1
      have h2 : n < (1 : ℤ) := by exact_mod_cast this.2
      omega
    simpa using hn.symm

/-- A triangle that is not degenerate is an embedded polygon. -/
theorem isEmbedded_triangle {p : ℕ → E} (hp : p 3 = p 0)
    (hv : LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0]) : IsEmbedded 3 p := by
  rw [LinearIndependent.pair_iff] at hv
  refine ⟨by norm_num, hp, fun i hi j hj a ha b hb e => ?_⟩
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  interval_cases i <;> interval_cases j <;>
    simp only [show (0 + 1 : ℕ) = 1 from rfl, show (1 + 1 : ℕ) = 2 from rfl,
      show (2 + 1 : ℕ) = 3 from rfl, hp] at e
  · obtain ⟨h1, -⟩ := hv (a - b) 0 (by linear_combination (norm := module) e)
    exact ⟨rfl, by linarith⟩
  · obtain ⟨h1, h2⟩ := hv (a - (1 - b)) (-b) (by linear_combination (norm := module) e)
    exact absurd ha1 (by linarith)
  · obtain ⟨h1, h2⟩ := hv a (b - 1) (by linear_combination (norm := module) e)
    exact absurd hb1 (by linarith)
  · obtain ⟨h1, h2⟩ := hv (1 - a - b) a (by linear_combination (norm := module) e)
    exact absurd hb1 (by linarith)
  · obtain ⟨h1, h2⟩ := hv (b - a) (a - b) (by linear_combination (norm := module) e)
    exact ⟨rfl, by linarith⟩
  · obtain ⟨h1, h2⟩ := hv (1 - a) (a - (1 - b)) (by linear_combination (norm := module) e)
    exact absurd ha1 (by linarith)
  · obtain ⟨h1, h2⟩ := hv (-b) (1 - a) (by linear_combination (norm := module) e)
    exact absurd ha1 (by linarith)
  · obtain ⟨h1, h2⟩ := hv (b - 1) (1 - a - b) (by linear_combination (norm := module) e)
    exact absurd hb1 (by linarith)
  · obtain ⟨-, h2⟩ := hv 0 (b - a) (by linear_combination (norm := module) e)
    exact ⟨rfl, by linarith⟩

/-- A point off the plane of two independent vectors completes them to an independent triple. -/
private theorem eq_zero_of_notMem_span {x y g : E} (h : LinearIndependent ℝ ![x, y])
    (hg : g ∉ Submodule.span ℝ ({x, y} : Set E)) {a b r : ℝ} (e : a • x + b • y + r • g = 0) :
    a = 0 ∧ b = 0 ∧ r = 0 := by
  obtain rfl : r = 0 := by
    by_contra hr
    refine hg (Submodule.mem_span_pair.2 ⟨-a / r, -b / r, ?_⟩)
    have e' := congrArg (r⁻¹ • ·) e
    simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hr, one_smul] at e'
    rw [div_eq_inv_mul, div_eq_inv_mul]
    linear_combination (norm := module) -e'
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 h a b (by simpa using e)
  exact ⟨ha, hb, rfl⟩

/-- The vertices of the triangle on two vectors at the origin. -/
private def triangle (v w : E) (k : ℕ) : E := if k = 1 then v else if k = 2 then w else 0

private theorem isEmbedded_triangle_pair {v w : E} (h : LinearIndependent ℝ ![v, w]) :
    IsEmbedded 3 (triangle v w) :=
  isEmbedded_triangle (by simp [triangle]) (by simpa [triangle] using h)

private theorem type_triangle_eq {v w v' w' : E} (h : LinearIndependent ℝ ![v, w])
    (h' : LinearIndependent ℝ ![v', w'])
    (hu : ∀ u : ℝ, LinearIndependent ℝ ![(1 - u) • v + u • v', (1 - u) • w + u • w']) :
    type (triangle v w) (isEmbedded_triangle_pair h) =
      type (triangle v' w') (isEmbedded_triangle_pair h') :=
  type_eq_of_motion _ _ fun u _ =>
    isEmbedded_triangle (by simp [triangle]) (by simpa [triangle] using hu u)

/-- Knots of the type of a triangle that is not degenerate are unknots. -/
theorem isUnknot_of_triangle {p : ℕ → E} (he : IsEmbedded 3 p)
    (hv : LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0]) {K : Knot} (hK : K.type = type p he) :
    K.1.IsUnknot := by
  set v := p 1 - p 0
  set w := p 2 - p 0
  let e₁ : E := EuclideanSpace.single 0 1
  let e₂ : E := EuclideanSpace.single 1 1
  have he₁₂ : LinearIndependent ℝ ![e₁, e₂] := LinearIndependent.pair_iff.2 fun s t e => by
    have a := congrArg (fun x : E => x 0) e
    have b := congrArg (fun x : E => x 1) e
    simp [e₁, e₂] at a b
    exact ⟨a, b⟩
  have avoid : ∀ {ι : Type} [Finite ι] (f : ι → E × E),
      ∃ g : E, ∀ i, g ∉ Submodule.span ℝ ({(f i).1, (f i).2} : Set E) := by
    intro ι _ f
    by_contra! hall
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
      (p := fun i => Submodule.span ℝ ({(f i).1, (f i).2} : Set E))
      (eq_univ_of_forall fun g => mem_iUnion.2 (hall g))
    classical
    have := finrank_span_le_card (R := ℝ) ({(f i).1, (f i).2} : Set E)
    rw [hi, finrank_top, finrank_euclideanSpace_fin] at this
    have h2 := (Finset.card_insert_le (f i).1 {(f i).2})
    simp at this h2
    omega
  obtain ⟨h, hh⟩ := avoid fun _ : Unit => (v, e₁)
  have hh' := hh ()
  have hvh : LinearIndependent ℝ ![v, h] :=
    linearIndependent_fin2.2 ⟨fun h0 => hh' (by simp [show h = 0 from h0]), fun a e => hh'
      (Submodule.mem_span_pair.2 ⟨a⁻¹, 0, by
        have ha : a ≠ 0 := by rintro rfl; exact hv.ne_zero 0 (by simpa using e.symm)
        simp at e
        simp [← e, ha]⟩)⟩
  have hhe : LinearIndependent ℝ ![h, e₁] :=
    linearIndependent_fin2.2 ⟨he₁₂.ne_zero 0, fun a e => hh'
      (Submodule.mem_span_pair.2 ⟨0, a, by simpa using e⟩)⟩
  obtain ⟨g, hg⟩ := avoid ![(v, w), (v, h), (h, e₁), (e₁, e₂)]
  have g₁ := hg 0; have g₂ := hg 1; have g₃ := hg 2; have g₄ := hg 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at g₁ g₂ g₃ g₄
  -- moving one vector between two, off the plane of which lies the other or its new place
  have step₂ : ∀ {x y z : E}, LinearIndependent ℝ ![x, y] →
      z ∉ Submodule.span ℝ ({x, y} : Set E) → ∀ u : ℝ,
      LinearIndependent ℝ ![(1 - u) • x + u • x, (1 - u) • y + u • z] := fun {x y z} hxy hz u => by
    refine LinearIndependent.pair_iff.2 fun s t e => ?_
    obtain ⟨h1, h2, h3⟩ := eq_zero_of_notMem_span hxy hz
      (a := s) (b := t * (1 - u)) (r := t * u) (by rw [← e]; module)
    exact ⟨h1, by linarith [h2, h3]⟩
  have step₁ : ∀ {x y z : E}, LinearIndependent ℝ ![x, y] →
      z ∉ Submodule.span ℝ ({x, y} : Set E) → ∀ u : ℝ,
      LinearIndependent ℝ ![(1 - u) • x + u • y, (1 - u) • z + u • z] := fun {x y z} hxy hz u => by
    refine LinearIndependent.pair_iff.2 fun s t e => ?_
    obtain ⟨h1, h2, h3⟩ := eq_zero_of_notMem_span hxy hz
      (a := s * (1 - u)) (b := s * u) (r := t) (by rw [← e]; module)
    exact ⟨by linarith [h1, h2], h3⟩
  have hvg : LinearIndependent ℝ ![v, g] := by simpa [← add_smul] using step₂ hv g₁ 1
  have hhg : LinearIndependent ℝ ![h, g] := by simpa [← add_smul] using step₁ hvh g₂ 1
  have heg : LinearIndependent ℝ ![e₁, g] := by simpa [← add_smul] using step₁ hhe g₃ 1
  refine isUnknot_of_horizontal (isEmbedded_triangle_pair he₁₂) (c := 0) (fun k _ => ?_) ?_
  · simp only [triangle]
    split_ifs <;> simp [e₁, e₂]
  rw [hK, type_triangle_eq he₁₂ heg (step₂ he₁₂ g₄), ← type_triangle_eq hhg heg (step₁ hhe g₃),
    ← type_triangle_eq hvg hhg (step₁ hvh g₂), ← type_triangle_eq hv hvg (step₂ hv g₁)]
  refine type_eq_of_motion _ _ fun u _ => isEmbedded_triangle ?_ ?_
  · simp [triangle, he.closed]
  · have e : ∀ k, (1 - u) • p k + u • triangle v w k -
        ((1 - u) • p 0 + u • triangle v w 0) = p k - p 0 + u • (triangle v w k - (p k - p 0)) :=
      fun k => by
        rw [show triangle v w 0 = 0 from rfl, smul_zero, add_zero]
        module
    rw [e 1, e 2]
    simpa [triangle, v, w] using hv

end Canon.Polygon
