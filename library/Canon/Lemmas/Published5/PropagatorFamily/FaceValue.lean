/-
Uniqueness of boundary values.
-/
import Canon.Lemmas.Manifold3.KKT.Family

/-!
# Uniqueness of boundary values

The values of a form at the boundary are the limits of its values inside, so they are determined by
the form.

## Main results

* `Manifold3.KKT.ExtendsAs.eq_of_mem_closure`: two boundary values agree at the points that can be
  reached from inside.
-/

open Set Filter Manifold Manifold3.KKT
open scoped ContDiff Topology

noncomputable section

namespace Published5

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
  {Ω : (q : ℝ × M × M) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ}
  {B B' : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ}

/-- A form that extends with one value extends with every value that agrees with it on the faces. -/
theorem _root_.Manifold3.KKT.ExtendsAs.congr_value (h : ExtendsAs Ω Q dom depth B)
    (hB : ∀ i, ∀ q : ℝ × P, q.2 ∈ dom → depth i q.2 = 0 → ∀ a b : ℝ × P, depth i a.2 = 0 →
      depth i b.2 = 0 → B q ![a, b] = B' q ![a, b]) : ExtendsAs Ω Q dom depth B' := by
  obtain ⟨F, hF, hin, hb⟩ := h
  exact ⟨F, hF, hin, fun i q hq h0 a b ha hb' =>
    (hb i q hq h0 a b ha hb').trans (hB i q hq h0 a b ha hb')⟩

/-- A form extends as another one that agrees with it at the points of positive depths. -/
theorem _root_.Manifold3.KKT.ExtendsAs.congr_form
    {Ω' : (q : ℝ × M × M) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ExtendsAs Ω Q dom depth B)
    (hΩ : ∀ (t : ℝ), ∀ q ∈ dom, (∀ i, 0 < depth i q) → Ω' (t, Q q) = Ω (t, Q q)) :
    ExtendsAs Ω' Q dom depth B := by
  obtain ⟨F, hF, hin, hb⟩ := h
  exact ⟨F, hF, fun q hq hpos => by rw [hin q hq hpos, hΩ q.1 q.2 hq hpos], hb⟩

/-- Two boundary values of a form agree at the points that are limits of points inside. -/
theorem _root_.Manifold3.KKT.ExtendsAs.eq_of_mem_closure (h : ExtendsAs Ω Q dom depth B)
    (h' : ExtendsAs Ω Q dom depth B') {i : Fin k} {t : ℝ} {q : P} (hq : q ∈ dom)
    (h0 : depth i q = 0) (hcl : q ∈ closure {x ∈ dom | ∀ j, 0 < depth j x}) {a b : ℝ × P}
    (ha : depth i a.2 = 0) (hb : depth i b.2 = 0) : B (t, q) ![a, b] = B' (t, q) ![a, b] := by
  obtain ⟨F, hF, hin, hf⟩ := h
  obtain ⟨F', hF', hin', hf'⟩ := h'
  rw [← hf i (t, q) hq h0 a b ha hb, ← hf' i (t, q) hq h0 a b ha hb]
  have hs : ∀ x ∈ {x ∈ dom | ∀ j, 0 < depth j x}, F (t, x) = F' (t, x) := fun x hx =>
    (hin (t, x) hx.1 hx.2).trans (hin' (t, x) hx.1 hx.2).symm
  have hc : ∀ {G : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ}, ContDiffOn ℝ ∞ G (univ ×ˢ dom) →
      ContinuousOn (fun x => G (t, x)) dom := fun hG =>
    hG.continuousOn.comp (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩
  have heq : EqOn (fun x => F (t, x)) (fun x => F' (t, x))
      (insert q {x ∈ dom | ∀ j, 0 < depth j x}) :=
    EqOn.of_subset_closure (s := {x ∈ dom | ∀ j, 0 < depth j x}) hs
      ((hc hF).mono (insert_subset hq fun x hx => hx.1))
      ((hc hF').mono (insert_subset hq fun x hx => hx.1)) (subset_insert _ _)
      (insert_subset hcl subset_closure)
  exact DFunLike.congr_fun (heq (mem_insert q _)) ![a, b]

end Published5
