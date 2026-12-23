/-
Oriented subdivisions by edge splittings keep the signature.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Invariance
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SignatureTransfer
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SplitOrientation
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws

/-!
# Oriented refinements

Subdividing edges of an oriented 4-complex with boundary gives one with the same polyhedron,
boundary and signature, whose simplices have positive volume for the old orientation exactly when
they are positive for the new.

## Main definitions and results

* `SimplicialCochain.IsOrientedRefinement`: the properties kept.
* `SimplicialCochain.exists_orientedRefinement`: refinements in which given polyhedra are
  subcomplexes.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex HandleCalculus

namespace SimplicialCochain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The complex `K` with the orientation `oK` has the polyhedron, the boundary, the signature and
the positive volumes of `W` with `oW`. -/
structure IsOrientedRefinement {W : SimplicialComplex ℝ E} (oW : W.Orientation 4)
    {K : SimplicialComplex ℝ E} (oK : K.Orientation 4) : Prop where
  /-- Finitely many faces. -/
  finite : K.faces.Finite
  /-- One polyhedron. -/
  space_eq : K.space = W.space
  /-- At most four dimensions. -/
  card_le : ∀ s ∈ K.faces, s.card ≤ 4 + 1
  /-- One boundary. -/
  boundary_space_eq : (K.boundary 4).space = (W.boundary 4).space
  /-- One signature. -/
  signature_eq : oK.signature = oW.signature
  /-- The listings have positive volume when they are positive. -/
  volume_pos : ∀ v, K.IsOrderedFace v → ∃ c, oW.HasSignedVolume v c ∧ 0 < c * oK.toFun v

theorem isOrientedRefinement_self {W : SimplicialComplex ℝ E} (hW : W.faces.Finite)
    (hdim : ∀ s ∈ W.faces, s.card ≤ 4 + 1) (oW : W.Orientation 4) :
    IsOrientedRefinement oW oW :=
  ⟨hW, rfl, hdim, rfl, rfl, fun v hv => ⟨oW.toFun v, ⟨v, 1, hv,
    fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h],
    fun i => by simp [Matrix.one_apply], fun i => by simp [Matrix.one_apply], by simp⟩, by
    rcases oW.toFun_eq_one_or v hv with h | h <;> simp [h]⟩⟩

/-- The volume of a half. -/
theorem exists_volume_half {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {u : Fin 5 → E}
    {c : ℝ} (hu : oW.HasSignedVolume u c) {i j : Fin 5} (hij : i ≠ j) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) :
    oW.HasSignedVolume (Function.update u i (s • u i + (1 - s) • u j)) (s * c) := by
  let Q : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.updateRow 1 i (s • (1 : Matrix (Fin 5) (Fin 5) ℝ) i + (1 - s) • (1 : Matrix _ _ ℝ) j)
  have hdet : Q.det = s := by
    have h0 : (Matrix.updateRow (1 : Matrix (Fin 5) (Fin 5) ℝ) i
        ((1 : Matrix (Fin 5) (Fin 5) ℝ) j)).det = 0 :=
      Matrix.det_zero_of_row_eq hij (by simp [hij.symm])
    simp only [Q, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, h0, mul_zero, add_zero,
      Matrix.updateRow_eq_self, Matrix.det_one, mul_one]
  have hQ : ∀ k, Q k ∈ _root_.stdSimplex ℝ (Fin 5) := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · refine ⟨fun l => ?_, ?_⟩
      · simp only [Q, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.one_apply]
        split_ifs <;> linarith
      · simp [Q, Matrix.one_apply, sum_add_distrib]
    · refine ⟨fun l => ?_, ?_⟩
      · simp only [Q, Matrix.updateRow_ne hk, Matrix.one_apply]
        split_ifs <;> simp
      · simp [Q, Matrix.updateRow_ne hk, Matrix.one_apply]
  have := hu.combination hQ
  rw [hdet] at this
  convert this using 1
  funext k
  rcases eq_or_ne k i with rfl | hk
  · simp [Q, Matrix.one_apply, add_smul, sum_add_distrib]
  · simp [Q, Matrix.one_apply, hk]

variable {W K : SimplicialComplex ℝ E} {oW : W.Orientation 4} {oK : K.Orientation 4}

/-- Subdividing an edge gives an oriented refinement. -/
theorem IsOrientedRefinement.exists_splitEdge (h : IsOrientedRefinement oW oK) (a b : E) (θ : ℝ)
    (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ o' : (K.splitEdge hab h0 h1).Orientation 4, IsOrientedRefinement oW o' := by
  by_cases he : ({a, b} : Finset E) ∈ K.faces
  swap
  · rw [splitEdge_eq_self hab h0 h1 he]
    exact ⟨oK, h⟩
  have hp : AffineMap.lineMap a b θ ∉ K.vertices := fun h' =>
    lineMap_notMem_of_edge_mem hab h0 h1 he h' (mem_singleton_self _)
  have hb := boundary_splitEdge (hab := hab) (h0 := h0) (h1 := h1) hp h.card_le
  have hfin := finite_faces_splitEdge h.finite hab h0 h1
  refine ⟨splitOrientation hp h.card_le (by norm_num) oK, hfin,
    (space_splitEdge hab h0 h1).trans h.space_eq, card_le_splitEdge hp h.card_le,
    by rw [hb, space_splitEdge hab h0 h1, h.boundary_space_eq], ?_, fun v hv => ?_⟩
  · have hpm : IsPairMap (K.splitEdge hab h0 h1) ((K.boundary 4).splitEdge hab h0 h1) K
        (K.boundary 4) (Function.update id (AffineMap.lineMap a b θ) a) :=
      isPairMap_splitEdge (fun _ h' => h'.1) hp
    have hpm' : IsPairMap (K.splitEdge hab h0 h1) ((K.splitEdge hab h0 h1).boundary 4) K
        (K.boundary 4) (Function.update id (AffineMap.lineMap a b θ) a) := hb.symm ▸ hpm
    have hbij : Function.Bijective (hpm'.map 1) := by
      have key : ∀ L' : SimplicialComplex ℝ E, L' = (K.boundary 4).splitEdge hab h0 h1 →
          ∀ h' : IsPairMap (K.splitEdge hab h0 h1) L' K (K.boundary 4)
            (Function.update id (AffineMap.lineMap a b θ) a),
          Function.Bijective (h'.map 1) := by
        rintro _ rfl _
        exact bijective_map_splitEdge (K := K) (L := K.boundary 4) (fun _ h' => h'.1) hp
      exact key _ hb hpm'
    rw [← h.signature_eq]
    exact signature_eq_of_pullback hfin h.finite _ oK hpm' hbij fun w hw =>
      sum_splitOrientation hp h.card_le oK hw _ fun v => mem_listings
  · by_cases hex : ∃ i, v i = AffineMap.lineMap a b θ
    · obtain ⟨ip, hip⟩ := hex
      obtain ⟨x, y, hxy, ⟨iy, hiy⟩, -⟩ := exists_half hp h.card_le hv hip
      obtain ⟨e, hu⟩ := splitSign_half hp h.card_le oK hv hip hxy ⟨iy, hiy⟩
      obtain ⟨c, hc, hpos⟩ := h.volume_pos _ hu
      have hne : ip ≠ iy := fun e => notMem_of_notMem_vertices hp he (by
        rw [← hip, e, hiy]
        rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp)
      obtain ⟨s, hs, hs1, hsum⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
          s • x + (1 - s) • y = AffineMap.lineMap a b θ := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨1 - θ, by linarith, by linarith, by rw [AffineMap.lineMap_apply_module]; simp⟩
        · exact ⟨θ, h0, h1.le, by rw [AffineMap.lineMap_apply_module]; abel⟩
      have hw := exists_volume_half hc hne hs hs1
      have hvy : v iy ≠ AffineMap.lineMap a b θ := fun e => hne (hv.1 (hip.trans e.symm))
      have hv' : Function.update (Function.update id (AffineMap.lineMap a b θ) x ∘ v) ip
          (s • (Function.update id (AffineMap.lineMap a b θ) x ∘ v) ip +
            (1 - s) • (Function.update id (AffineMap.lineMap a b θ) x ∘ v) iy) = v := by
        have hy' : Function.update id (AffineMap.lineMap a b θ) x y = y := by
          rw [Function.update_of_ne (hiy ▸ hvy)]; rfl
        funext k
        rcases eq_or_ne k ip with rfl | hk
        · simp only [Function.update_self, Function.comp_apply]
          rw [hip, hiy, Function.update_self, hy', hsum]
        · rw [Function.update_of_ne hk, Function.comp_apply,
            Function.update_of_ne fun e => hk (hv.1 (e.trans hip.symm))]
          rfl
      rw [hv'] at hw
      refine ⟨s * c, hw, ?_⟩
      show 0 < s * c * (splitSign K a b θ hab h0 h1 oK.toFun v : ℤ)
      rw [e, mul_assoc]
      exact mul_pos hs hpos
    · push Not at hex
      obtain ⟨c, hc, hpos⟩ := h.volume_pos v (isOrderedFace_of_avoid hp hv hex)
      refine ⟨c, hc, ?_⟩
      show 0 < c * (splitSign K a b θ hab h0 h1 oK.toFun v : ℤ)
      rwa [splitSign, if_pos hv, if_neg fun ⟨i, hi⟩ => hex i hi]

/-- **Refinement.** An oriented complex has a refinement in which given finite complexes become
subcomplexes, up to subdivision. -/
theorem exists_orientedRefinement {ι : Type*} [Finite ι] (hW : W.faces.Finite)
    (hdim : ∀ s ∈ W.faces, s.card ≤ 4 + 1) (oW : W.Orientation 4)
    (T : ι → SimplicialComplex ℝ E) (hT : ∀ i, (T i).faces.Finite) :
    ∃ (K : SimplicialComplex ℝ E) (oK : K.Orientation 4) (A : ι → SimplicialComplex ℝ E),
      IsOrientedRefinement oW oK ∧
      (∀ σ ∈ K.faces, ∃ s ∈ W.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      ∀ i, (A i).faces ⊆ K.faces ∧ (A i).space = W.space ∩ (T i).space ∧
        (∀ σ ∈ (A i).faces, ∃ u ∈ (T i).faces,
          convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (u : Set E)) ∧
        ∀ σ ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ (T i).space → σ ∈ (A i).faces := by
  obtain ⟨K, A, ⟨oK, hK⟩, -, -, href, hA⟩ := exists_adapted_subdivision
    (fun K => ∃ oK : K.Orientation 4, IsOrientedRefinement oW oK)
    (fun _ ⟨_, h⟩ a b θ hab h0 h1 => h.exists_splitEdge a b θ hab h0 h1)
    W hW ⟨oW, isOrientedRefinement_self hW hdim oW⟩ T hT
  exact ⟨K, oK, A, hK, href, hA⟩

end SimplicialCochain
