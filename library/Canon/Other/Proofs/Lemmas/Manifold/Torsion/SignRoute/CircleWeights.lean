import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorValues
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CircleEdges
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CircleWinding

/-!
# The weights round a circle off a subcomplex

Along the edges of a circle off a subcomplex the linking values from the centre of an edge to its
tail less those to its head add up to the linking number of the circle.

## Main results

* `Canon.SmoothTriangulation.sum_linkingValues_circle`
-/

noncomputable section

open Set Function Topology
open scoped Manifold Real unitInterval

namespace Canon.SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {T : SmoothTriangulation 3 M} {C Q : Finset (Fin T.numVertices)}
  {cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces}}

omit [T2Space M] [RelCWComplex.Finite (univ : Set M)] in
/-- The linking values from the centre of an edge of a circle to its tail less those to its head
add up over the circle to its linking number. -/
theorem sum_linkingValues_circle
    (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
    {L : Link} (E : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (z w : ↥(T.simplex C)ᶜ) (γ : Path z w),
      (∀ l, (γ l : M) ∈ T.simplex s) → ∀ i, W z w i =
        -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map E.symm.continuous)) + θ w i - θ z i)
    {pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ}
    (hpt : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C → (pt (cell b) : M) = cellCenter b.1 b.2)
    {δ : C(Circle, M)} (hδ : Injective δ) (hδC : ∀ z, δ z ∉ T.simplex C)
    (hoff : ∀ b : Σ n, Cell M n, (cell b).1 ⊆ Q → ¬(cell b).1 ⊆ C)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ (t : ℝ) (y : ↥(T.simplex C)ᶜ), (y : M) = δ (Circle.exp (2 * π * t)) →
      (E.symm y : SphereThree) = toSphereThree (γ t))
    (i : Fin L.numComponents) (hd : AreDisjointLoops γ (L.curve i))
    [Fintype {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 1}]
    (tail : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 1} ≃
      {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 0})
    (next : Equiv.Perm {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 1})
    (a b : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 1} → ℝ)
    (hsum : ∑ x, (b x - a x) = 1)
    (hedge : ∀ x, a x < b x ∧
      δ (Circle.exp (2 * π * a x)) = cellCenter (tail x).1.1.1 (tail x).1.1.2 ∧
      δ (Circle.exp (2 * π * b x)) = cellCenter (tail (next x)).1.1.1 (tail (next x)).1.1.2 ∧
      (∀ t ∈ Icc (a x) (b x), δ (Circle.exp (2 * π * t)) ∈ T.simplex (cell x.1.1).1) ∧
      (cell (tail x).1.1).1 ⊆ (cell x.1.1).1 ∧
      (cell (tail (next x)).1.1).1 ⊆ (cell x.1.1).1) :
    ∑ x, (W (pt (cell x.1.1)) (pt (cell (tail x).1.1)) i -
      W (pt (cell x.1.1)) (pt (cell (tail (next x)).1.1)) i) = Canon.linkingNumber hd := by
  let F : C(ℝ, ↥(T.simplex C)ᶜ) := ⟨fun t => ⟨δ (Circle.exp (2 * π * t)), hδC _⟩, by fun_prop⟩
  have hF : ∀ s t, F s = F t ↔ ∃ m : ℤ, s = t + m := fun s t => by
    refine ⟨fun e => ?_, fun ⟨m, hm⟩ => Subtype.ext (congrArg δ ?_)⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hδ (congrArg Subtype.val e))
      refine ⟨m, mul_left_cancel₀ (Real.two_pi_pos.ne') ?_⟩
      linarith
    · exact Circle.exp_eq_exp.2 ⟨m, by rw [hm]; ring⟩
  have hpoint : ∀ (v : {s : {s : Σ n, Cell M n // (cell s).1 ⊆ Q} // s.1.1 = 0}) (t : ℝ),
      δ (Circle.exp (2 * π * t)) = cellCenter v.1.1.1 v.1.1.2 → F t = pt (cell v.1.1) :=
    fun v t ht => Subtype.ext (ht.trans (hpt _ (hoff _ v.1.2)).symm)
  have key := L.sum_linkingValues_loop E hW F hF (fun t => hγ t (F t) rfl) i hd next a b
    (fun x => (hedge x).1.le) hsum
    (fun x => (hpoint _ _ (hedge x).2.2.1).trans (hpoint _ _ (hedge (next x)).2.1).symm)
    fun x => ⟨_, (cell x.1.1).2, (hedge x).2.2.2.1⟩
  have hterm : ∀ x, W (pt (cell x.1.1)) (pt (cell (tail x).1.1)) i -
      W (pt (cell x.1.1)) (pt (cell (tail (next x)).1.1)) i = -W (F (a x)) (F (b x)) i
        := fun x => by
    obtain ⟨hab, ha, hb, hs, ht, ht'⟩ := hedge x
    rw [hpoint _ _ ha, hpoint _ _ hb]
    have hm : ∀ {v : Σ n, Cell M n}, ¬(cell v).1 ⊆ C → (cell v).1 ⊆ (cell x.1.1).1 →
        (pt (cell v) : M) ∈ T.simplex (cell x.1.1).1 := fun {v} hv hvx => by
      rw [hpt _ hv]
      exact (cellCenter_mem_simplex_iff hcell _ _).2 hvx
    have e1 := congrFun (IsFlagSubdivision.linkingValues_add hW (cell x.1.1).2
      (hm (hoff _ x.1.2) subset_rfl) (hm (hoff _ (tail x).1.2) ht)
      (hm (hoff _ (tail (next x)).1.2) ht')) i
    simp only [Pi.add_apply] at e1
    linarith
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_neg_distrib, key, neg_neg]

end Canon.SmoothTriangulation

end
