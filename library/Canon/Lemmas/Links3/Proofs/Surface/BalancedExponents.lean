import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.QuantumTrace.FareyHiatt.Balanced
import Canon.Surface.IdealTriangulation.Balanced

/-!
# Balanced weights on a Farey set and on the surface

Some proofs read the balanced weights of an ideal triangulation on the faces of its lift to the
universal cover. They are the balanced weights of the faces of the surface itself.

## Main results

* `Published3.Links.balancedExponents_eq_of_liesOver`
* `Published3.Links.exists_balancedExponents_eq`
-/

open FareySet FareySet.IdealTriangulation

namespace Published3.Links

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The balanced weights read on the lifted faces are the balanced weights of the triangles `F` of
the surface, with the edges `side f 0`, `side f 1`, `side f 2` as sides, over which the lifted
faces lie. -/
theorem balancedExponents_eq_of_liesOver (T : FareySet.IdealTriangulation G p cusp ι) {F : Type*}
    {side : F → Fin 3 → ι} (h : LiesOver G T.label side) :
    T.balancedExponents = Surface.balancedExponents side := by
  obtain ⟨π, h1, h2, h3, -⟩ := h
  have r : ∀ {v x y : C}, IsCorner T.label v x y → IsCorner T.label x y v :=
    fun ⟨o, p, q, r⟩ => ⟨sbtw_cyclic_left o, q, r, p⟩
  have key : ∀ {v x y : C}, IsCorner T.label v x y →
      T.label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2) ∧
      T.label s(x, y) = some (side (π (v, x, y)).1 ((π (v, x, y)).2 + 1)) ∧
      T.label s(y, v) = some (side (π (v, x, y)).1 ((π (v, x, y)).2 + 1 + 1)) := fun hc => by
    have e1 := h1 _ _ _ (r hc)
    have e2 := h1 _ _ _ (r (r hc))
    rw [h2 _ _ _ hc] at e1
    rw [h2 _ _ _ (r hc), h2 _ _ _ hc] at e2
    exact ⟨h1 _ _ _ hc, e1, e2⟩
  ext k
  constructor
  · intro hk f
    obtain ⟨v, x, y, hc, hπ⟩ := h3 (f, 0)
    obtain ⟨e0, e1, e2⟩ := key hc
    rw [hπ] at e0 e1 e2
    exact hk v x y _ _ _ hc.1 e0 e1 e2
  · intro hk v x y a b c hs ha hb hc
    have hcor : IsCorner T.label v x y :=
      ⟨hs, Option.isSome_of_eq_some ha, Option.isSome_of_eq_some hb, Option.isSome_of_eq_some hc⟩
    obtain ⟨e0, e1, e2⟩ := key hcor
    obtain rfl := Option.some_injective _ (ha.symm.trans e0)
    obtain rfl := Option.some_injective _ (hb.symm.trans e1)
    obtain rfl := Option.some_injective _ (hc.symm.trans e2)
    have hf := hk (π (v, x, y)).1
    generalize (π (v, x, y)).2 = j
    generalize (π (v, x, y)).1 = f at hf ⊢
    fin_cases j
    · exact hf
    · refine (iff_of_eq (congrArg Even ?_)).1 hf
      show k (side f 0) + k (side f 1) + k (side f 2) = k (side f 1) + k (side f 2) + k (side f 0)
      ring
    · refine (iff_of_eq (congrArg Even ?_)).1 hf
      show k (side f 0) + k (side f 1) + k (side f 2) = k (side f 2) + k (side f 0) + k (side f 1)
      ring

/-- Every ideal triangulation on a Farey set is the lift of an ideal triangulation of the surface,
and has its balanced weights. -/
theorem exists_balancedExponents_eq (T : FareySet.IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι), LiesOver G T.label T₀.side ∧
      T.balancedExponents = Surface.balancedExponents T₀.side := by
  obtain ⟨n, T₀, h⟩ := T.exists_liesOver
  exact ⟨n, T₀, h, balancedExponents_eq_of_liesOver T h⟩

end Published3.Links
