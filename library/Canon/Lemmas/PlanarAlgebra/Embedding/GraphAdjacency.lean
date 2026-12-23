/-
The adjacency matrix of a system of vertices.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Completeness
import Canon.Lemmas.PlanarAlgebra.Embedding.VertexFacts

/-!
# The adjacency matrix of the principal graph

In a finite system of vertices the number of darts from one vertex to another is the number of
edges upwards plus the number downwards, and the weights, the closures of the representing
projections, form an eigenvector of this matrix with the loop value as eigenvalue.

## Main results

* `PlanarEmbedding.VertexSystem.sum_upCount_mul_lam`: the eigenvector equation.
* `PlanarEmbedding.VertexSystem.reflTransGen_root`: every vertex is joined to the root.
-/

noncomputable section

namespace PlanarEmbedding

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {K : SubfactorCalculus W} {Vtx : ℕ → Type*} (S : VertexSystem K Vtx)

namespace VertexSystem

/-- The number of edges from `v` up to `w`, zero when `w` is not one level higher. -/
def upCount (v w : Σ n, Vtx n) : ℕ :=
  if h : w.1 = v.1 + 1 then S.count v.2 (h ▸ w.2) else 0

/-- From a vertex up to one a level higher it is the number of edges. -/
theorem upCount_up {n : ℕ} (a : Vtx n) (b : Vtx (n + 1)) :
    S.upCount ⟨n, a⟩ ⟨n + 1, b⟩ = S.count a b :=
  dif_pos rfl

/-- It is zero unless the second vertex is one level higher. -/
theorem upCount_eq_zero {v w : Σ n, Vtx n} (h : w.1 ≠ v.1 + 1) : S.upCount v w = 0 :=
  dif_neg h

/-- Every vertex is joined to a vertex of depth zero by edges, so the graph is connected. -/
theorem reflTransGen_root (v : Σ n, Vtx n) :
    ∃ a : Vtx 0, Relation.ReflTransGen (fun x y => S.upCount x y + S.upCount y x ≠ 0) v ⟨0, a⟩ :=
  S.induction_on_root (P := fun v => ∃ a : Vtx 0,
      Relation.ReflTransGen (fun x y => S.upCount x y + S.upCount y x ≠ 0) v ⟨0, a⟩)
    (fun a => ⟨a, .refl⟩)
    (fun a b h ⟨r, hr⟩ => ⟨r, .head (by rw [S.upCount_up a b]; omega) hr⟩) v

/-- Any two vertices are joined by edges. -/
theorem reflTransGen (v w : Σ n, Vtx n) :
    Relation.ReflTransGen (fun x y => S.upCount x y + S.upCount y x ≠ 0) v w := by
  obtain ⟨a, ha⟩ := S.reflTransGen_root v
  obtain ⟨b, hb⟩ := S.reflTransGen_root w
  obtain rfl := S.root_eq a b
  refine ha.trans ?_
  induction hb using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head h _ ih => exact ih.tail (by omega)

/-- The weights are an eigenvector of the adjacency matrix with the loop value as eigenvalue. -/
theorem sum_upCount_mul_lam [Fintype (Σ n, Vtx n)] (v : Σ n, Vtx n) :
    ∑ w, ((S.upCount v w + S.upCount w v : ℕ) : ℝ) * S.lam w = K.δ * S.lam v := by
  classical
  have : ∀ n, Fintype (Vtx n) := fun n =>
    Fintype.ofInjective (Sigma.mk n) sigma_mk_injective
  have hup : ∀ g : (Σ n, Vtx n) → (Σ n, Vtx n) → ℝ,
      ∑ u : S.Up, g u.1 ⟨u.1.1 + 1, u.2.1⟩ = ∑ x, ∑ w, (S.upCount x w : ℝ) * g x w := by
    intro g
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_sigma]
    refine Fintype.sum_of_injective (fun b : Vtx (x.1 + 1) => (⟨x.1 + 1, b⟩ : Σ n, Vtx n))
      sigma_mk_injective _ _ (fun w hw => ?_) fun b => ?_
    · rw [S.upCount_eq_zero (fun h => ?_), Nat.cast_zero, zero_mul]
      obtain ⟨m, c⟩ := w
      obtain rfl : m = x.1 + 1 := h
      exact hw ⟨c, rfl⟩
    · simp [S.upCount_up x.2 b]
  have h := S.edgeFrame.eigen v
  rw [show S.edgeFrame.lam v = S.lam v from rfl] at h
  rw [← h, Finset.sum_filter, Fintype.sum_sum_type]
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (hup fun x w => if x = v then S.lam w else 0).symm
    (hup fun x w => if w = v then S.lam x else 0).symm)
  simp only [mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq' Finset.univ v, if_pos (Finset.mem_univ v)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]

end VertexSystem

end PlanarEmbedding

end
