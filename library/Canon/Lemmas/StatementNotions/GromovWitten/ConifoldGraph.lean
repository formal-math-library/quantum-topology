/-
The localisation graphs of the stable maps to the projective line.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant.FixedIntegral
import Canon.Lemmas.GopakumarVafa.ConifoldGeometry
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Localisation graphs of the projective line

A localisation graph is connected, so it has at most one vertex more than it has edges.  There are
finitely many graphs of the projective line with a given genus and degree.

## Main results

* `StatementNotions.GromovWitten.numVertices_le_numEdges_add_one`
* `StatementNotions.GromovWitten.finite_conifoldGraphs`: there are finitely many graphs.
-/

noncomputable section

open Finset GromovWitten

namespace StatementNotions.GromovWitten

/-- A sum over the ends at each vertex is a sum over all ends of edges. -/
theorem sum_flags {X : ToricTriangulation} (Γ : X.LocalizationGraph) {M : Type*} [AddCommMonoid M]
    (f : Fin Γ.numEdges × Bool → M) :
    ∑ v, ∑ j : Fin (Γ.flags v).length, f ((Γ.flags v).get j) = ∑ h, f h := by
  have hv : ∀ v, ∑ j : Fin (Γ.flags v).length, f ((Γ.flags v).get j) =
      ∑ h with Γ.endVertex h.1 h.2 = v, f h := fun v => by
    have hnd : (Γ.flags v).Nodup :=
      .filter _ (List.nodup_flatMap.2 ⟨fun e _ => by simp,
        (List.nodup_finRange _).imp fun hne => by simp [List.disjoint_left, hne]⟩)
    rw [← List.sum_ofFn, ← Function.comp_def f, ← List.map_ofFn, List.ofFn_get,
      ← List.sum_toFinset f hnd]
    refine sum_congr (ext fun h => ?_) fun _ _ => rfl
    rcases h with ⟨e, b⟩
    cases b <;> simp [ToricTriangulation.LocalizationGraph.flags]
  rw [sum_congr rfl fun v _ => hv v]
  exact sum_fiberwise _ _ _

/-- A connected graph has at most one vertex more than it has edges. -/
theorem numVertices_le_numEdges_add_one {X : ToricTriangulation} (Γ : X.LocalizationGraph) :
    Γ.numVertices ≤ Γ.numEdges + 1 := by
  let f : Fin Γ.numEdges → Sym2 (Fin Γ.numVertices) := fun e =>
    s(Γ.endVertex e false, Γ.endVertex e true)
  let G := SimpleGraph.fromEdgeSet (Set.range f)
  have hG : G.Connected :=
    { preconnected := fun v w => by
        induction Γ.connected v w with
        | rel a b h =>
          obtain ⟨e, rfl, rfl⟩ := h
          rcases eq_or_ne (Γ.endVertex e false) (Γ.endVertex e true) with hab | hab
          · rw [hab]
          · exact SimpleGraph.Adj.reachable ⟨⟨e, rfl⟩, hab⟩
        | refl a => exact .refl a
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih ih' => exact ih.trans ih'
      nonempty := ⟨Γ.endVertex ⟨0, Γ.numEdges_pos⟩ false⟩ }
  have h2 : Nat.card G.edgeSet ≤ Nat.card (Set.range f) :=
    Nat.card_mono (Set.toFinite _) (by simp [G, SimpleGraph.edgeSet_fromEdgeSet])
  have h3 : Nat.card (Set.range f) ≤ Γ.numEdges := by
    simpa using Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := f))
  simpa using hG.card_vert_le_card_edgeSet_add_one.trans (Nat.add_le_add_right (h2.trans h3) 1)

/-- The class of a graph of the line is its degree times the class of the line. -/
theorem sum_degree_eq {Γ : resolvedConifold.LocalizationGraph} {d : ℕ}
    (h : Γ.curveClass = conifoldClass d) : ∑ e, Γ.degree e = d := by
  refine GopakumarVafa.conifoldClass_injective (h ▸ ?_)
  simp only [ToricTriangulation.LocalizationGraph.curveClass,
    GopakumarVafa.curveClass_conifold, conifoldClass,
    sum_smul]

/-- Finitely many graphs of the line have a given genus and degree. -/
theorem finite_conifoldGraphs (g d : ℕ) :
    Finite {Γ : resolvedConifold.LocalizationGraph //
      Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d} := by
  have hb : ∀ Γ : {Γ : resolvedConifold.LocalizationGraph //
      Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d}, Γ.1.numEdges < d + 1 ∧
        Γ.1.numVertices < d + 2 ∧ (∀ e, Γ.1.degree e < d + 1) ∧ ∀ v, Γ.1.genus v < g + d + 2 := by
    rintro ⟨Γ, hg, hd⟩
    have h1 := sum_degree_eq hd
    have h2 := numVertices_le_numEdges_add_one Γ
    have h3 : Γ.numEdges ≤ ∑ e, Γ.degree e := by
      simpa using card_nsmul_le_sum univ Γ.degree 1 fun e _ => Γ.degree_pos e
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun e => ?_, fun v => ?_⟩
    · have := single_le_sum (fun e _ => Nat.zero_le (Γ.degree e)) (mem_univ e)
      dsimp only at *
      omega
    · have := single_le_sum (fun v _ => Nat.zero_le (Γ.genus v)) (mem_univ v)
      unfold ToricTriangulation.LocalizationGraph.totalGenus at hg
      dsimp only at *
      omega
  refine Finite.of_injective (β := Σ E : Fin (d + 1), Σ V : Fin (d + 2),
    (Fin V → Fin resolvedConifold.numTriangles × Fin (g + d + 2)) ×
      (Fin E → (Bool → Fin V × Fin 3) × Fin (d + 1))) (fun Γ => ⟨⟨_, (hb Γ).1⟩, ⟨_, (hb Γ).2.1⟩,
        fun v => (Γ.1.place v, ⟨_, (hb Γ).2.2.2 v⟩),
        fun e => (fun b => (Γ.1.endVertex e b, Γ.1.endAxis e b), ⟨_, (hb Γ).2.2.1 e⟩)⟩) ?_
  rintro ⟨⟨V, E, pl, ge, ev, ea, de, _, _, _, _, _⟩, _⟩
    ⟨⟨V', E', pl', ge', ev', ea', de', _, _, _, _, _⟩, _⟩ h
  simp only [Sigma.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Sigma.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq, funext_iff, Fin.mk.injEq] at h
  simp only [Subtype.mk.injEq, ToricTriangulation.LocalizationGraph.mk.injEq, heq_eq_eq, true_and,
    funext_iff]
  exact ⟨fun v => (h.1 v).1, fun v => (h.1 v).2, fun e b => ((h.2 e).1 b).1,
    fun e b => ((h.2 e).1 b).2, fun e => (h.2 e).2⟩

/-- The degree of a class on the fixed locus of a graph: `λ_(i+1)` has degree `i + 1`. -/
def localDegree (Γ : resolvedConifold.LocalizationGraph) (p : Σ v, Fin (Γ.genus v)) : ℕ :=
  p.2 + 1

end StatementNotions.GromovWitten
