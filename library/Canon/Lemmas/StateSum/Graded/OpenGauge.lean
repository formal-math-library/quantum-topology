/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Gauge
import Canon.Lemmas.StateSum.Graded.FaceSum
import Canon.Lemmas.SimplicialComplex.Deletion
import Canon.Lemmas.TensorNetwork.OpenNetwork

/-!
# The open network of a manifold with boundary

An oriented manifold with boundary is the deletion of the apex `q` of a cone over its boundary
from an oriented singular manifold.  In the network of the deletion an interior triangle is used
once as a vector and once as a covector, and a boundary triangle once only; the side that is
free is decided by the positivity of the ordering that starts with `q`.

* `StateSum.LabelModel.finsum_deletion_eq`: the sum over the states may be computed in any dual
  pair of families at every triangle, if the weights of the states of the boundary triangles are
  replaced by the coordinates of the same vector or covector.
-/

open PreAbstractSimplicialComplex TensorNetwork

universe u v w x

namespace StateSum

variable {k : Type u} [Field k] {J : Type v} {I₀ : Type w} [Fintype I₀]
  (M : LabelModel.{u, v, w, x} k J I₀)
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} {q : V}

/-- **Change of dual pairs in an open network.**  On the deletion of `q` from an oriented
singular manifold, with labelled edges and a weight `β t` of the states at every triangle that
is one away from the cone at `q`, the weighted sum over the states is computed in any dual pairs
`c`, `c'` when at a triangle of the cone the weight is replaced by the pairing of `c'`, resp. of
`c`, with the vector, resp. the covector, with coordinates `β t` in the chosen families. -/
theorem LabelModel.finsum_deletion_eq (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (ℓ : (K.deletion q).OrdEdge → J)
    (c : ∀ t : (K.deletion q).OrdTriangle,
      I₀ → M.X (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (c' : ∀ t : (K.deletion q).OrdTriangle,
      I₀ → M.Y (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    (hc : ∀ t, IsDualPair (M.pairing (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) (c t) (c' t))
    (β β' : (K.deletion q).OrdTriangle → I₀ → k)
    (hX : ∀ t, coneTuple q t ∈ P → ∀ j, β' t j =
      M.pairing _ _ _ (∑ i, β t i • M.B (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) i) (c' t j))
    (hY : ∀ t, insert q t.verts ∈ K.faces → coneTuple q t ∉ P → ∀ j, β' t j =
      M.pairing _ _ _ (c t j) (∑ i, β t i • M.B' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) i))
    (h1 : ∀ t : (K.deletion q).OrdTriangle, insert q t.verts ∉ K.faces →
      (∀ i, β t i = 1) ∧ ∀ j, β' t j = 1) :
    ∑ᶠ m : (K.deletion q).OrdTriangle → I₀, (∏ᶠ σ : (K.deletion q).OrdTetrahedron,
        M.tetWeight (deleteOrderings P q) ℓ σ (fun t => c t (m t)) (fun t => c' t (m t))) *
        ∏ᶠ t, β' t (m t) =
      ∑ᶠ s : (K.deletion q).OrdTriangle → I₀, (∏ᶠ σ : (K.deletion q).OrdTetrahedron,
        tetScalar M.gp M.gn (deleteOrderings P q) ℓ s σ) * ∏ᶠ t, β t (s t) := by
  classical
  have hfin : (K.deletion q).faces.Finite := finite_faces_deletion hK.1
  have := finite_ordTriangle hfin
  have := finite_ordTetrahedron hfin
  let := Fintype.ofFinite (K.deletion q).OrdTriangle
  let := Fintype.ofFinite (K.deletion q).OrdTetrahedron
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, tetScalar_eq_tetWeight]
  let X := fun t : (K.deletion q).OrdTriangle => M.X (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)
  let Y := fun t : (K.deletion q).OrdTriangle => M.Y (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)
  let vt : ∀ t, X t := fun t => ∑ i, β t i • M.B _ _ _ i
  let ut : ∀ t, Y t := fun t => ∑ i, β t i • M.B' _ _ _ i
  let pr : ∀ t, X t →ₗ[k] Y t →ₗ[k] k := fun t => M.pairing _ _ _
  -- the factor at the free leg of a triangle
  let node : (K.deletion q).OrdTriangle → (∀ t, X t) → (∀ t, Y t) → k := fun t x y =>
    if coneTuple q t ∈ P then pr t (vt t) (y t)
    else if insert q t.verts ∈ K.faces then pr t (x t) (ut t) else 1
  let wp := fun σ : (K.deletion q).OrdTetrahedron =>
    M.Wp (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
      (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
  let wn := fun σ : (K.deletion q).OrdTetrahedron =>
    M.Wn (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
      (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
  let W : (K.deletion q).OrdTetrahedron → (∀ t, X t) → (∀ t, Y t) → k := fun σ x y =>
    weight (X := X) (Y := Y) (fun σ : (K.deletion q).OrdTetrahedron =>
      σ.toFun ∈ deleteOrderings P q) OrdTetrahedron.face0 OrdTetrahedron.face1
      OrdTetrahedron.face2 OrdTetrahedron.face3 wp wn σ x y
  let g : (K.deletion q).OrdTetrahedron ⊕ (K.deletion q).OrdTriangle →
      (∀ t, X t) → (∀ t, Y t) → k := Sum.elim W node
  have hd : ∀ σ : (K.deletion q).OrdTetrahedron, σ.face0 ≠ σ.face2 ∧ σ.face1 ≠ σ.face3 :=
    fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩
  have node_other : ∀ s t, s ≠ t → ∀ x y, (∀ v, node s (Function.update x t v) y = node s x y) ∧
      ∀ w, node s x (Function.update y t w) = node s x y := by
    intro s t hst x y
    exact ⟨fun v => by simp only [node, Function.update_of_ne hst],
      fun w => by simp only [node, Function.update_of_ne hst]⟩
  have Wv : ∀ σ t, ¬ IsVectorSlot (fun σ : (K.deletion q).OrdTetrahedron =>
      σ.toFun ∈ deleteOrderings P q) OrdTetrahedron.face0 OrdTetrahedron.face1
      OrdTetrahedron.face2 OrdTetrahedron.face3 σ t →
      ∀ x y v, W σ (Function.update x t v) y = W σ x y :=
    fun σ t h x y v => weight_update_vector_of_not (X := X) (Y := Y) wp wn σ t h x y v
  have Wc : ∀ σ t, ¬ IsCovectorSlot (fun σ : (K.deletion q).OrdTetrahedron =>
      σ.toFun ∈ deleteOrderings P q) OrdTetrahedron.face0 OrdTetrahedron.face1
      OrdTetrahedron.face2 OrdTetrahedron.face3 σ t →
      ∀ x y w, W σ x (Function.update y t w) = W σ x y :=
    fun σ t h x y w => weight_update_covector_of_not (X := X) (Y := Y) wp wn σ t h x y w
  have hgX : ∀ t, ∃ n, (∀ x y, IsLinearMap k fun v => g n (Function.update x t v) y) ∧
      ∀ m, m ≠ n → ∀ x y v, g m (Function.update x t v) y = g m x y := by
    intro t
    by_cases ht : insert q t.verts ∈ K.faces ∧ coneTuple q t ∉ P
    · refine ⟨Sum.inr t, fun x y => ?_, ?_⟩
      · simp only [g, Sum.elim_inr, node, if_neg ht.2, if_pos ht.1, Function.update_self]
        exact ⟨fun a b => by simp, fun a b => by simp⟩
      · rintro (σ | s) hm x y v
        · exact Wv σ t (not_vectorSlot_deletion hP t ht.1 ht.2 σ) x y v
        · exact (node_other s t (fun e => hm (congrArg Sum.inr e)) x y).1 v
    · obtain ⟨σ₀, hσ₀, huniq⟩ := existsUnique_vectorSlot_deletion hK hP t ht
      refine ⟨Sum.inl σ₀, fun x y =>
        isLinearMap_weight_update_vector (X := X) (Y := Y) wp wn hd σ₀ t hσ₀ x y, ?_⟩
      rintro (σ | s) hm x y v
      · exact Wv σ t (fun h => hm (congrArg Sum.inl (huniq σ h))) x y v
      · by_cases hst : s = t
        · subst hst
          simp only [g, Sum.elim_inr, node]
          by_cases h : coneTuple q s ∈ P
          · simp only [if_pos h]
          · simp only [if_neg h, if_neg (fun h' => ht ⟨h', h⟩)]
        · exact (node_other s t hst x y).1 v
  have hgY : ∀ t, ∃ n, (∀ x y, IsLinearMap k fun w => g n x (Function.update y t w)) ∧
      ∀ m, m ≠ n → ∀ x y w, g m x (Function.update y t w) = g m x y := by
    intro t
    by_cases ht : coneTuple q t ∈ P
    · refine ⟨Sum.inr t, fun x y => ?_, ?_⟩
      · simp only [g, Sum.elim_inr, node, if_pos ht, Function.update_self]
        exact ⟨fun a b => by simp, fun a b => by simp⟩
      · rintro (σ | s) hm x y w
        · exact Wc σ t (not_covectorSlot_deletion hP t ht σ) x y w
        · exact (node_other s t (fun e => hm (congrArg Sum.inr e)) x y).2 w
    · obtain ⟨σ₀, hσ₀, huniq⟩ := existsUnique_covectorSlot_deletion hK hP t ht
      refine ⟨Sum.inl σ₀, fun x y =>
        isLinearMap_weight_update_covector (X := X) (Y := Y) wp wn hd σ₀ t hσ₀ x y, ?_⟩
      rintro (σ | s) hm x y w
      · exact Wc σ t (fun h => hm (congrArg Sum.inl (huniq σ h))) x y w
      · by_cases hst : s = t
        · subst hst
          simp only [g, Sum.elim_inr, node, if_neg ht]
        · exact (node_other s t hst x y).2 w
  -- in the chosen families the free leg may carry `β`
  have hcong := sum_mul_prod_congr
    (fun s : (K.deletion q).OrdTriangle → I₀ =>
      ∏ σ, W σ (fun t => M.B _ _ _ (s t)) (fun t => M.B' _ _ _ (s t)))
    (fun t i => if coneTuple q t ∈ P then pr t (vt t) (M.B' _ _ _ i)
      else if insert q t.verts ∈ K.faces then pr t (M.B _ _ _ i) (ut t) else 1) β ?_
  · have hgauge := sum_prod_factors_eq g hgX hgY pr c c'
      (fun t => M.B (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
      (fun t => M.B' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) hc
      (fun t => M.isDualPair (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
    simp only [Fintype.prod_sum_type, g, Sum.elim_inl, Sum.elim_inr] at hgauge
    refine Eq.trans ?_ (hgauge.trans hcong)
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.prod_congr rfl fun t _ => ?_)
    simp only [node]
    by_cases ht : coneTuple q t ∈ P
    · rw [if_pos ht, hX t ht]
    · rw [if_neg ht]
      by_cases ht' : insert q t.verts ∈ K.faces
      · rw [if_pos ht', hY t ht' ht]
      · rw [if_neg ht', (h1 t ht').2]
  · intro t s
    by_cases ht : coneTuple q t ∈ P
    · simp only [if_pos ht]
      let x₀ : ∀ t, X t := fun t => M.B _ _ _ (s t)
      let y₀ : ∀ t, Y t := fun t => M.B' _ _ _ (s t)
      have hG : ∀ i, (∏ σ, W σ (fun u => M.B _ _ _ (Function.update s t i u))
          (fun u => M.B' _ _ _ (Function.update s t i u))) =
          ∏ σ, W σ (Function.update x₀ t (M.B _ _ _ i)) y₀ := by
        intro i
        refine Finset.prod_congr rfl fun σ _ => ?_
        have ex : (fun u => M.B (ℓ u.edge0) (ℓ u.edge1) (ℓ u.edge2) (Function.update s t i u)) =
            Function.update x₀ t (M.B _ _ _ i) :=
          funext fun u => Function.apply_update
                (fun u => M.B (ℓ u.edge0) (ℓ u.edge1) (ℓ u.edge2)) s t i u
        have ey : (fun u => M.B' (ℓ u.edge0) (ℓ u.edge1) (ℓ u.edge2) (Function.update s t i u)) =
            Function.update y₀ t (M.B' _ _ _ i) :=
          funext fun u => Function.apply_update
                (fun u => M.B' (ℓ u.edge0) (ℓ u.edge1) (ℓ u.edge2)) s t i u
        rw [ex, ey]
        exact Wc σ t (not_covectorSlot_deletion hP t ht σ) _ _ _
      obtain ⟨n, hn, hm⟩ := hgX t
      obtain ⟨σ₀, hσ₀, huniq⟩ := existsUnique_vectorSlot_deletion hK hP t fun h => h.2 ht
      have hL : IsLinearMap k fun v : X t => ∏ σ, W σ (Function.update x₀ t v) y₀ :=
        isLinearMap_prod_of_unique _ σ₀
          (isLinearMap_weight_update_vector (X := X) (Y := Y) wp wn hd σ₀ t hσ₀ x₀ y₀)
          fun σ hσ v v' => by
            rw [Wv σ t (fun h => hσ (huniq σ h)), Wv σ t (fun h => hσ (huniq σ h))]
      let L := IsLinearMap.mk' _ hL
      simp only [hG]
      have h2 : ∑ i, pr t (vt t) (M.B' _ _ _ i) • L (M.B _ _ _ i) = ∑ i, β t i • L (M.B _ _ _ i) := by
        have := congrArg L ((M.isDualPair (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)).1 (vt t))
        rw [map_sum] at this
        simp only [map_smul] at this
        rw [this]
        simp only [vt, map_sum, map_smul]
      exact h2
    · by_cases ht' : insert q t.verts ∈ K.faces
      · simp only [if_neg ht, if_pos ht']
        let x₀ : ∀ t, X t := fun t => M.B _ _ _ (s t)
        let y₀ : ∀ t, Y t := fun t => M.B' _ _ _ (s t)
        have hG : ∀ i, (∏ σ, W σ (fun u => M.B _ _ _ (Function.update s t i u))
            (fun u => M.B' _ _ _ (Function.update s t i u))) =
            ∏ σ, W σ x₀ (Function.update y₀ t (M.B' _ _ _ i)) := by
          intro i
          refine Finset.prod_congr rfl fun σ _ => ?_
          have ex : (fun u => M.B (ℓ u.edge0) (ℓ u.edge1) (ℓ u.edge2) (Function.update s t i u)) =
              Function.update x₀ t (M.B _ _ _ i) :=
            funext fun u => Function.apply_update
                (fun u => M.B (ℓ u.edge0) (ℓ u.edge1) (ℓ u.edge2)) s t i u
          have ey : (fun u => M.B' (ℓ u.edge0) (ℓ u.edge1) (ℓ u.edge2) (Function.update s t i u)) =
              Function.update y₀ t (M.B' _ _ _ i) :=
            funext fun u => Function.apply_update
                (fun u => M.B' (ℓ u.edge0) (ℓ u.edge1) (ℓ u.edge2)) s t i u
          rw [ex, ey]
          exact Wv σ t (not_vectorSlot_deletion hP t ht' ht σ) _ _ _
        obtain ⟨σ₀, hσ₀, huniq⟩ := existsUnique_covectorSlot_deletion hK hP t ht
        have hL : IsLinearMap k fun w : Y t => ∏ σ, W σ x₀ (Function.update y₀ t w) :=
          isLinearMap_prod_of_unique _ σ₀
            (isLinearMap_weight_update_covector (X := X) (Y := Y) wp wn hd σ₀ t hσ₀ x₀ y₀)
            fun σ hσ w w' => by
              rw [Wc σ t (fun h => hσ (huniq σ h)), Wc σ t (fun h => hσ (huniq σ h))]
        let L := IsLinearMap.mk' _ hL
        simp only [hG]
        have h2 : ∑ i, pr t (M.B _ _ _ i) (ut t) • L (M.B' _ _ _ i) =
            ∑ i, β t i • L (M.B' _ _ _ i) := by
          have := congrArg L ((M.isDualPair (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)).2 (ut t))
          rw [map_sum] at this
          simp only [map_smul] at this
          rw [this]
          simp only [ut, map_sum, map_smul]
        exact h2
      · simp only [if_neg ht, if_neg ht', (h1 t ht').1]

end StateSum
