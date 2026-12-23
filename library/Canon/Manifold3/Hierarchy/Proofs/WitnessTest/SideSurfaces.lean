/-
The old boundary of a manifold off the band of a proper surface.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Surface.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# The old boundary off the band of a surface

A collar of a proper surface in a 3-manifold meets the boundary of the manifold in the lines over
the boundary circles of the surface.  So the boundary without the open band is a surface with
boundary.

## Main results

* `NormalSurfaces.Haken.Hierarchy.collar_mem_boundary_iff`
* `NormalSurfaces.Haken.Hierarchy.isTopologicalManifoldWithBoundary_boundary_compl`
-/

open Set Function Topology

noncomputable section

namespace NormalSurfaces.Haken.Hierarchy

variable {M : Type} [TopologicalSpace M]

/-- A point of the collar of a proper surface is in the boundary exactly when it is over the
boundary of the surface. -/
theorem collar_mem_boundary_iff (C : Canon.TwoSidedCut M)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface) (s : C.surface) (t : ℝ) :
    C.collar (s, t) ∈ Canon.manifoldBoundary 3 M ↔ s ∈ Canon.manifoldBoundary 2 C.surface := by
  obtain ⟨ψ, hψ⟩ := hS.exists_surfaceChart s
  have : Nonempty (C.surface × ℝ) := ⟨(s, t)⟩
  let K := C.isOpenEmbedding.toOpenPartialHomeomorph C.collar
  let e : OpenPartialHomeomorph M (EuclideanHalfSpace 3) :=
    K.symm.trans ((ψ.prod (OpenPartialHomeomorph.refl ℝ)).trans
      (Canon.halfSpaceProdLine (n := 2)).toOpenPartialHomeomorph)
  have hK : K.symm (C.collar (s, t)) = (s, t) := K.left_inv (x := (s, t)) trivial
  have hmem : C.collar (s, t) ∈ e.source := by
    refine ⟨⟨(s, t), trivial, rfl⟩, ?_⟩
    show K.symm (C.collar (s, t)) ∈ ((ψ.prod (OpenPartialHomeomorph.refl ℝ)).trans
      (Canon.halfSpaceProdLine (n := 2)).toOpenPartialHomeomorph).source
    rw [hK]
    exact ⟨⟨hψ, trivial⟩, trivial⟩
  have he : (e (C.collar (s, t))).1 0 = (ψ s).1 0 := by
    show (Canon.halfSpaceProdLine (n := 2)
      ((ψ.prod (OpenPartialHomeomorph.refl ℝ)) (K.symm (C.collar (s, t))))).1 0 = _
    rw [hK]
    show (Fin.snoc (α := fun _ : Fin 3 => ℝ) (ψ s).1 t) (Fin.castSucc 0) = _
    rw [Fin.snoc_castSucc]
  rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff e hmem,
    Canon.mem_manifoldBoundary_halfSpace_iff, he,
    Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff ψ hψ,
    Canon.mem_manifoldBoundary_halfSpace_iff]

/-- At an end of the band the boundary without the open band has a half-plane chart. -/
theorem exists_chart_end [T2Space M] [SecondCountableTopology M] (C : Canon.TwoSidedCut M)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    (p₀ : ↥(Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ :
      Set (Canon.manifoldBoundary 3 M)))
    (hy : ((p₀ : Canon.manifoldBoundary 3 M) : M) ∈ C.collar '' (univ ×ˢ Icc (-1) 1)) :
    ∃ φ : OpenPartialHomeomorph
      ↥(Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ : Set (Canon.manifoldBoundary 3 M))
      (EuclideanHalfSpace 2), p₀ ∈ φ.source := by
  obtain ⟨⟨s, σ⟩, ⟨-, hσ⟩, hp⟩ := hy
  let P : Set (Canon.manifoldBoundary 3 M) :=
    Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ
  have hσ' : σ = 1 ∨ σ = -1 := by
    by_contra hne
    rw [not_or] at hne
    exact p₀.2 ⟨(s, σ), ⟨trivial, hσ.1.lt_of_ne' hne.2, hσ.2.lt_of_ne hne.1⟩, hp⟩
  have hσ0 : σ ≠ 0 := by rcases hσ' with rfl | rfl <;> norm_num
  let q : Canon.manifoldBoundary 2 C.surface :=
    ⟨s, (collar_mem_boundary_iff C hS s σ).1 (hp ▸ p₀.1.2)⟩
  have hS2 : Canon.IsTopologicalManifoldWithBoundary 2 C.surface :=
    ⟨inferInstance, inferInstance, fun x => hS.exists_surfaceChart x⟩
  obtain ⟨k, hk⟩ : q ∈ Canon.manifoldInterior 1 (Canon.manifoldBoundary 2 C.surface) :=
    (hS2.manifoldInterior_boundary_eq_univ (m := 0)).symm ▸ mem_univ q
  let d : Canon.manifoldBoundary 2 C.surface × ℝ → Canon.manifoldBoundary 3 M := fun z =>
    ⟨C.collar (z.1.1, z.2), (collar_mem_boundary_iff C hS _ _).2 z.1.2⟩
  let j : Canon.manifoldBoundary 2 C.surface × ℝ ≃ₜ C.collar ⁻¹' Canon.manifoldBoundary 3 M :=
    { toFun := fun z => ⟨(z.1.1, z.2), (collar_mem_boundary_iff C hS _ _).2 z.1.2⟩
      invFun := fun z => (⟨z.1.1, (collar_mem_boundary_iff C hS _ _).1 z.2⟩, z.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val) }
  have hd : IsOpenEmbedding d :=
    (C.isOpenEmbedding.restrictPreimage (Canon.manifoldBoundary 3 M)).comp j.isOpenEmbedding
  have : Nonempty (Canon.manifoldBoundary 2 C.surface × ℝ) := ⟨(q, σ)⟩
  let L : EuclideanSpace ℝ (Fin 1) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun a => !₂[a.2, a.1 0]
      invFun := fun v => (!₂[v 1], v 0)
      left_inv := fun a => Prod.ext (PiLp.ext fun l => by fin_cases l; simp) (by simp)
      right_inv := fun v => PiLp.ext fun l => by fin_cases l <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let h : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ σ hσ0).trans (Homeomorph.addRight (-1))
  let K := hd.toOpenPartialHomeomorph d
  have hK : ∀ z, K.symm (d z) = z := fun z => K.left_inv (x := z) trivial
  let e : OpenPartialHomeomorph (Canon.manifoldBoundary 3 M) (EuclideanSpace ℝ (Fin 2)) :=
    (K.symm.trans ((k.prod h.toOpenPartialHomeomorph).trans L.toOpenPartialHomeomorph)).restrOpen
      (d '' {z | 0 < σ * z.2}) (hd.isOpenMap _ (isOpen_lt continuous_const (by fun_prop)))
  have hiff : ∀ z ∈ e.source, z ∈ P ↔ 0 ≤ e z 0 := by
    rintro _ ⟨-, ⟨u, t⟩, ht, rfl⟩
    have he0 : e (d (u, t)) 0 = σ * t - 1 := by
      show L ((k.prod h.toOpenPartialHomeomorph) (K.symm (d (u, t)))) 0 = σ * t - 1
      rw [hK]
      simp [L, h, sub_eq_add_neg]
    replace ht : 0 < σ * t := ht
    rw [he0, sub_nonneg]
    constructor
    · intro hz
      by_contra hlt
      refine hz ⟨(u.1, t), ⟨trivial, ?_⟩, rfl⟩
      rcases hσ' with rfl | rfl <;> constructor <;> linarith
    · rintro hle ⟨z, ⟨-, hz⟩, hze⟩
      have hzt : z.2 = t := congrArg Prod.snd (C.isOpenEmbedding.injective
        (hze : C.collar z = C.collar (u.1, t)))
      rcases hσ' with rfl | rfl <;> linarith [hz.1, hz.2]
  refine ⟨Canon.halfChart e p₀ hiff, ?_⟩
  show (p₀ : Canon.manifoldBoundary 3 M) ∈ e.source
  rw [show (p₀ : Canon.manifoldBoundary 3 M) = d (q, σ) from Subtype.ext hp.symm]
  refine ⟨?_, (q, σ), by rcases hσ' with rfl | rfl <;> simp, rfl⟩
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage, hK]
  exact ⟨⟨(q, σ), trivial, rfl⟩, ⟨⟨hk, trivial⟩, trivial⟩⟩

/-- Off the closed band the boundary without the open band has a half-plane chart. -/
theorem exists_chart_off (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (C : Canon.TwoSidedCut M)
    (hclosed : IsClosed (C.collar '' (univ ×ˢ Icc (-1) 1)))
    (p₀ : ↥(Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ :
      Set (Canon.manifoldBoundary 3 M)))
    (hy : ((p₀ : Canon.manifoldBoundary 3 M) : M) ∉ C.collar '' (univ ×ˢ Icc (-1) 1)) :
    ∃ φ : OpenPartialHomeomorph
      ↥(Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ : Set (Canon.manifoldBoundary 3 M))
      (EuclideanHalfSpace 2), p₀ ∈ φ.source := by
  let P : Set (Canon.manifoldBoundary 3 M) :=
    Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ
  obtain ⟨e₀, he₀⟩ : (p₀ : Canon.manifoldBoundary 3 M) ∈
      Canon.manifoldInterior 2 (Canon.manifoldBoundary 3 M) :=
    (hM.manifoldInterior_boundary_eq_univ (m := 1)).symm ▸ mem_univ _
  let a : EuclideanSpace ℝ (Fin 2) := !₂[1 - e₀ p₀.1 0, 0]
  let e₁ := e₀.transHomeomorph (Homeomorph.addRight a)
  let e := (e₁.restrOpen (Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Icc (-1) 1))ᶜ)
    (hclosed.isOpen_compl.preimage continuous_subtype_val)).trans
      (OpenPartialHomeomorph.ofSet {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0}
        (isOpen_lt continuous_const (by fun_prop)))
  have hiff : ∀ z ∈ e.source, z ∈ P ↔ 0 ≤ e z 0 := fun z hz =>
    iff_of_true (fun hzb => hz.1.2 (image_mono (prod_mono_right Ioo_subset_Icc_self) hzb))
      (le_of_lt (show 0 < e z 0 from hz.2))
  refine ⟨Canon.halfChart e p₀ hiff, ⟨?_, hy⟩, ?_⟩
  · exact he₀
  · show 0 < (e₁ p₀.1) 0
    simp [e₁, a]

/-- The boundary without the open band of a proper surface is a surface with boundary. -/
theorem isTopologicalManifoldWithBoundary_boundary_compl
    (hor : Canon.IsOrientableManifold 3 M) (C : Canon.TwoSidedCut M)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface) :
    Canon.IsTopologicalManifoldWithBoundary 2
      ↥(Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1)) := by
  have hM := hor.1
  have := hM.t2Space
  have := hM.secondCountable
  refine ⟨inferInstance, inferInstance, fun y => ?_⟩
  let P : Set (Canon.manifoldBoundary 3 M) :=
    Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ
  let p₀ : P := ⟨⟨y, y.2.1⟩, y.2.2⟩
  let g : ↥(Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1)) ≃ₜ P :=
    { toFun := fun z => ⟨⟨z, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  suffices h : ∃ φ : OpenPartialHomeomorph P (EuclideanHalfSpace 2), p₀ ∈ φ.source by
    obtain ⟨φ, hφ⟩ := h
    exact ⟨g.toOpenPartialHomeomorph.trans φ, trivial, hφ⟩
  have hclosed : IsClosed (C.collar '' (univ ×ˢ Icc (-1) 1)) := by
    have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
    exact ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  by_cases hy : (y : M) ∈ C.collar '' (univ ×ˢ Icc (-1) 1)
  exacts [exists_chart_end C hS p₀ hy, exists_chart_off hM C hclosed p₀ hy]

end NormalSurfaces.Haken.Hierarchy

end
