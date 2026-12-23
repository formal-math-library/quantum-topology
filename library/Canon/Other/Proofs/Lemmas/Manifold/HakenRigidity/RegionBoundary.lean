import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Region

/-!
# The closed region of a piece is a manifold with boundary

In the universal cover of a 3-manifold without boundary, cut by a collared surface, the closed
region of a piece is a manifold whose boundary lies over the surface.

## Main results

* `Canon.TwoSidedCut.isTopologicalManifoldWithBoundary_region`
-/

noncomputable section

open Set Topology Filter
open scoped Manifold

namespace Canon.TwoSidedCut

/-- The plane times the line as space, the line first. -/
private def heightFirst : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun z := !₂[z.2, z.1 0, z.1 1]
  invFun y := (!₂[y 1, y 2], y 0)
  left_inv z := Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp) (by simp)
  right_inv y := PiLp.ext fun i => by fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> dsimp <;> fun_prop)
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> dsimp <;> fun_prop)).prodMk (by fun_prop)

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] [LocallyPathConnectedSpace W]
  [T2Space W] [SecondCountableTopology W]

/-- The closed region of a piece is a manifold, its boundary what it has over the surface. -/
theorem isTopologicalManifoldWithBoundary_region (hM : manifoldInterior 3 M = univ)
    (C : TwoSidedCut M) (hS : manifoldInterior 2 C.surface = univ) (hp : IsUniversalCover p)
    (w₀ : W)
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (r : Piece (p w₀) C.surfaceᶜ) :
    IsTopologicalManifoldWithBoundary 3 (C.region hp w₀ r) ∧
      manifoldBoundary 3 (C.region hp w₀ r) = {z : C.region hp w₀ r | p z ∈ C.surface} := by
  classical
  set R := C.region hp w₀ r
  -- the points over the surface have charts of the half-space with them on the edge
  have hedge : ∀ z : R, p z ∈ C.surface → ∃ c : OpenPartialHomeomorph R (EuclideanHalfSpace 3),
      z ∈ c.source ∧ (c z).val 0 = 0 := fun z hz => by
    set e := hp.pieceAt w₀ C.surface z hz
    have hzs : (z : W) ∈ C.slab hp w₀ e :=
      ⟨C.surface_subset_range hz, C.edgeOver_of_mem hp w₀ hz⟩
    have hinc : C.minus e = r ∨ C.plus e = r :=
      ((C.mem_region_iff_of_mem_slab hp w₀ hzs.1 hzs.2).1 z.2).imp And.right And.right
    obtain ⟨φ, hzφ, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph z
    obtain ⟨c, hc⟩ : (⟨p z, hz⟩ : C.surface) ∈ manifoldInterior 2 C.surface := hS ▸ mem_univ _
    have : Nonempty (C.surface × ℝ) := ⟨(⟨p z, hz⟩, 0)⟩
    let K := C.isOpenEmbedding.toOpenPartialHomeomorph C.collar
    let σ : ℝ ≃ₜ ℝ := if C.plus e = r then Homeomorph.refl ℝ else Homeomorph.neg ℝ
    let g := ((φ.restrOpen _ (C.isOpen_slab hp w₀ e)).trans K.symm).trans
      ((c.prod σ.toOpenPartialHomeomorph).trans heightFirst.toOpenPartialHomeomorph)
    have hK : ∀ (w : W) (hw : p w ∈ range C.collar), K.symm (φ w) = C.coord ⟨p w, hw⟩ :=
      fun w hw => by
        rw [← congrFun hφ w]
        have h : p w = K (C.coord ⟨p w, hw⟩) := (C.collar_coord ⟨p w, hw⟩).symm
        refine (congrArg K.symm h).trans ?_
        exact K.left_inv (mem_univ _)
    have hval : ∀ w (hw : p w ∈ range C.collar), g w 0 = σ (C.height w hw) := fun w hw => by
      show heightFirst (c (K.symm (φ w)).1, σ (K.symm (φ w)).2) 0 = _
      rw [hK w hw]
      simp [heightFirst, height]
    have hside : ∀ y ∈ g.source, y ∈ R ↔ 0 ≤ g y 0 := fun y hy => by
      obtain ⟨hyr, hye⟩ := hy.1.1.2
      rw [C.mem_region_iff_of_mem_slab hp w₀ hyr hye, hval y hyr]
      by_cases h : C.plus e = r
      · have hm : C.minus e ≠ r := fun h' => C.minus_ne_plus_self hloc e (h'.trans h.symm)
        simp [σ, h, hm]
      · simp [σ, h, hinc.resolve_right h]
    have hK0 : K.symm (φ z) = (⟨p z, hz⟩, 0) :=
      (hK z hzs.1).trans (C.isOpenEmbedding.injective
        ((C.collar_coord _).trans (C.collar_zero ⟨p z, hz⟩).symm))
    have hzg : (z : W) ∈ g.source :=
      ⟨⟨⟨hzφ, hzs⟩, show φ (z : W) ∈ K.target by
        rw [← congrFun hφ z]; simpa [K] using hzs.1⟩,
        ⟨⟨show (K.symm (φ z)).1 ∈ c.source by rw [hK0]; exact hc, trivial⟩, trivial⟩⟩
    refine ⟨halfChart g z hside, hzg, ?_⟩
    have h0 : C.height (z : W) hzs.1 = 0 := (C.height_eq_zero_iff hzs.1).2 hz
    have hg0 : g z 0 = 0 := by
      rw [hval z hzs.1, h0]
      by_cases h : C.plus e = r <;> simp [σ, h]
    show ((𝓡∂ 3).symm (g z)).val 0 = 0
    rw [show ((𝓡∂ 3).symm (g z)).val = g z from (𝓡∂ 3).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]; exact hg0.ge), hg0]
  -- the others are interior
  have hint : ∀ z : R, p z ∉ C.surface → z ∈ manifoldInterior 3 R := fun z hz => by
    have hzr : (z : W) ∈ hp.pieceSet w₀ r := z.2.resolve_right fun ⟨h, _⟩ => hz h
    have hUo := C.isOpen_pieceSet_compl hp w₀ r
    obtain ⟨φ, hzφ, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph z
    obtain ⟨c, hc⟩ : p z ∈ manifoldInterior 3 M := hM ▸ mem_univ _
    have : Nonempty (hp.pieceSet w₀ r) := ⟨⟨z, hzr⟩⟩
    have hUR : hp.pieceSet w₀ r ⊆ R := fun _ h => .inl h
    let j : hp.pieceSet w₀ r → R := inclusion hUR
    have hj : IsOpenEmbedding j := ⟨IsEmbedding.inclusion hUR, by
      rw [range_inclusion]
      exact hUo.preimage continuous_subtype_val⟩
    refine ⟨((hj.toOpenPartialHomeomorph j).symm.trans
      (hUo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)).trans (φ.trans c), ?_⟩
    have hjz : (hj.toOpenPartialHomeomorph j).symm z = ⟨(z : W), hzr⟩ :=
      (hj.toOpenPartialHomeomorph j).left_inv (mem_univ (⟨(z : W), hzr⟩ : hp.pieceSet w₀ r))
    refine ⟨⟨?_, mem_univ _⟩, ?_, ?_⟩
    · show z ∈ (hj.toOpenPartialHomeomorph j).target
      simp only [IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨⟨z, hzr⟩, rfl⟩
    · show ((hj.toOpenPartialHomeomorph j).symm z : W) ∈ φ.source
      rwa [hjz]
    · show φ ((hj.toOpenPartialHomeomorph j).symm z : W) ∈ c.source
      rwa [hjz, ← congrFun hφ]
  have hRm : IsTopologicalManifoldWithBoundary 3 R := ⟨inferInstance, inferInstance, fun z =>
    if hz : p z ∈ C.surface then (hedge z hz).imp fun c hc => hc.1
    else exists_halfSpace_chart_of_mem_manifoldInterior (hint z hz)⟩
  refine ⟨hRm, ext fun z => ⟨fun h => by_contra fun hz => h (hint z hz), fun hz => ?_⟩⟩
  exact hRm.mem_manifoldBoundary_iff.2 (hedge z hz)

end Canon.TwoSidedCut

end
