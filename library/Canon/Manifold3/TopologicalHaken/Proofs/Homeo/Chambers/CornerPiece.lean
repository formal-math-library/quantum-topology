/-
Pieces beside a collared surface with rims on the boundary.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.VertexFibre
import Canon.Manifold3.TorusDecomposition.Proofs.PieceManifold
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# Chambers with straightened corners

The pieces beside a collared surface that meets the boundary have corners along the rims of the
ends of the band.  A quadrant is a half plane after a change of coordinates, so they are manifolds
with boundary, orientable with the manifold, and irreducible with it when every component of the
surface has a loop that is not trivial in the manifold.

## Main results

* `LowDimensionalTopology.Chambers.isTopologicalManifoldWithBoundary_cornerPiece`: the charts.
* `LowDimensionalTopology.Chambers.isOrientableManifold_cornerPiece`: the orientation.
* `LowDimensionalTopology.Chambers.isIrreducible_cornerPiece`: spheres bound balls.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold
open Canon (TwoSidedCut manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)
open NormalSurfaces.TorusUniqueness (cutSet isClosed_ends isClosed_piece mem_nhds_piece
  exists_isOpen_inter_cut exists_partialHomeomorph_piece mem_manifoldBoundary_piece_of_mem_ends
  mem_manifoldInterior_of_sphere_prod)
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

namespace LowDimensionalTopology.Chambers

/-- A half plane times a half line is a half space. -/
def straighten : EuclideanHalfSpace 2 × Ici (0 : ℝ) ≃ₜ EuclideanHalfSpace 3 where
  toFun p := ⟨!₂[min (p.1.1 0) p.2.1, p.1.1 0 - p.2.1, p.1.1 1], by
    simpa using le_min p.1.2 p.2.2⟩
  invFun v := (⟨!₂[v.1 0 + max (v.1 1) 0, v.1 2], by simpa using add_nonneg v.2 (le_max_right _ _)⟩,
    ⟨v.1 0 + max (-v.1 1) 0, mem_Ici.2 (add_nonneg v.2 (le_max_right _ _))⟩)
  left_inv p := by
    refine Prod.ext (Subtype.ext (PiLp.ext fun l => ?_)) (Subtype.ext ?_)
    · fin_cases l
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.isValue]
        rcases le_total (p.1.1 0) p.2.1 with h | h <;> simp [h]
      · simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rcases le_total (p.1.1 0) p.2.1 with h | h <;> simp [h]
  right_inv v := by
    refine Subtype.ext (PiLp.ext fun l => ?_)
    have h := v.2
    rcases le_total (v.1 1) 0 with h1 | h1 <;> fin_cases l <;> simp [h1]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (EuclideanHalfSpace 3) X] {C : TwoSidedCut X} {x : X} (hx : x ∈ cutSet C.collar)

include hx in
/-- **A chamber is a manifold with boundary.** -/
theorem isTopologicalManifoldWithBoundary_cornerPiece
    (hsurf : IsTopologicalManifoldWithBoundary 2 C.surface) :
    IsTopologicalManifoldWithBoundary 3 ↥(piece C x) := by
  have hc := C.isOpenEmbedding
  refine ⟨inferInstance, inferInstance, fun y => ?_⟩
  by_cases hy : (y : X) ∈ C.collar '' {p | p.2 = 1 ∨ p.2 = -1}
  swap
  · obtain ⟨ι, hι, -⟩ := exists_partialHomeomorph_piece C.isCompact hc hx
    exact ⟨ι.trans (chartAt (EuclideanHalfSpace 3) (ι y)), by simp [hι, hy]⟩
  obtain ⟨⟨s, σ⟩, hσ, hp⟩ := hy
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> simp only at h <;> subst h <;> norm_num
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_inter_cut C.isCompact hc hx
  obtain ⟨k, hk⟩ := hsurf.exists_chart s
  let g₀ : C.surface × Ici (0 : ℝ) → X := fun q => C.collar (q.1, σ * (1 + q.2.1))
  have hg₀ : Continuous g₀ := hc.continuous.comp (by fun_prop)
  have hcut : ∀ q, g₀ q ∈ cutSet C.collar := fun q => by
    rintro ⟨q', hq', e⟩
    rw [hc.injective e] at hq'
    have h0 := mem_Ici.1 q.2.2
    rcases hσ with h | h <;> simp only at h <;> subst h <;> linarith [hq'.1, hq'.2]
  let W := g₀ ⁻¹' O
  have hW : IsOpen W := hO.preimage hg₀
  let g : W → piece C x := fun q => ⟨g₀ q, hOeq.subset ⟨q.2, hcut q⟩⟩
  have hgi : IsEmbedding g := by
    refine IsEmbedding.of_comp ((hg₀.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val ?_
    refine (hc.isEmbedding.comp (?_ : IsEmbedding fun q : C.surface × Ici (0 : ℝ) =>
      (q.1, σ * (1 + q.2.1)))).comp IsEmbedding.subtypeVal
    refine IsEmbedding.of_leftInverse (f := fun q : C.surface × ℝ =>
      (q.1, projIci (0 : ℝ) (σ * q.2 - 1))) ?_
      (continuous_fst.prodMk ((continuous_const.max (by fun_prop)).subtype_mk _)) (by fun_prop)
    exact fun q => Prod.ext rfl (by
      show projIci 0 (σ * (σ * (1 + q.2.1)) - 1) = q.2
      rw [← mul_assoc, hσσ, one_mul, add_sub_cancel_left, projIci_of_mem (mem_Ici.1 q.2.2)])
  have hgr : range g = Subtype.val ⁻¹' (O ∩ C.collar '' {q | 0 < σ * q.2}) := by
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨q.2, _, ?_, rfl⟩) ?_
    · show 0 < σ * (σ * (1 + q.1.2.1))
      rw [← mul_assoc, hσσ, one_mul]
      linarith [mem_Ici.1 q.1.2.2]
    · rintro ⟨z, hz⟩ ⟨hzO, ⟨u, t⟩, ht, rfl⟩
      have ht1 : 0 ≤ σ * t - 1 := by
        by_contra hlt
        refine (connectedComponentIn_subset _ _ hz) ⟨(u, t), ?_, rfl⟩
        have ht' : 0 < σ * t := ht
        rcases hσ with h | h <;> simp only at h <;> subst h <;> constructor <;> linarith
      have he : g₀ (u, ⟨σ * t - 1, mem_Ici.2 ht1⟩) = C.collar (u, t) := by
        show C.collar (u, σ * (1 + (σ * t - 1))) = _
        rw [add_sub_cancel, ← mul_assoc, hσσ, one_mul]
      exact ⟨⟨_, show g₀ _ ∈ O from he.symm ▸ hzO⟩, Subtype.ext he⟩
  have hgo : IsOpenEmbedding g := ⟨hgi, hgr ▸ (hO.inter (hc.isOpenMap _
    (isOpen_lt continuous_const (by fun_prop)))).preimage continuous_subtype_val⟩
  let q₀ : W := ⟨(s, ⟨0, mem_Ici.2 le_rfl⟩), by
    show C.collar (s, σ * (1 + 0)) ∈ O
    rw [add_zero, mul_one, hp]
    exact (hOeq.symm.subset y.2).1⟩
  have : Nonempty W := ⟨q₀⟩
  refine ⟨(hgo.toOpenPartialHomeomorph g).symm.trans
    ((hW.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans
      ((k.prod (OpenPartialHomeomorph.refl _)).trans straighten.toOpenPartialHomeomorph)), ?_⟩
  have hy₀ : g q₀ = y := Subtype.ext (by simp [g, g₀, q₀, hp])
  rw [← hy₀]
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
    hgo.toOpenPartialHomeomorph_left_inv]
  exact ⟨⟨q₀, trivial, rfl⟩, trivial, ⟨hk, trivial⟩, trivial⟩

include hx in
/-- **A chamber of an orientable manifold is orientable.** -/
theorem isOrientableManifold_cornerPiece (hsurf : IsTopologicalManifoldWithBoundary 2 C.surface)
    (hX : Canon.IsOrientableManifold 3 X) : Canon.IsOrientableManifold 3 ↥(piece C x) := by
  obtain ⟨ι, hι, -⟩ := exists_partialHomeomorph_piece C.isCompact C.isOpenEmbedding hx
  refine Canon.isOrientableManifold_of_partialHomeomorph
    (isTopologicalManifoldWithBoundary_cornerPiece hx hsurf) hX ι fun y hy => ?_
  rw [hι]
  exact fun hye => mem_manifoldBoundary_piece_of_mem_ends C.isOpenEmbedding hye hy

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- A ball holds no end over a loop that is not trivial. -/
theorem not_range_pushMap_subset_ball {y : C.surface} {a : FundamentalGroup C.surface y}
    (ha : FundamentalGroup.map (subVal C.surface) y a ≠ 1) {σ : ℝ}
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hf : IsEmbedding f) :
    ¬ pushMap C σ '' connectedComponent y ⊆ range f := by
  intro hsub
  refine ha ((fundamentalGroupMulEquivOfPath _).injective
    (((map_pushMap y σ a).trans ?_).trans (map_one _).symm))
  induction a using Path.Homotopic.Quotient.ind with | mk l => ?_
  have hl : ∀ t, pushMap C σ (l t) ∈ range f := fun t => hsub <| mem_image_of_mem _ <|
    (isPreconnected_range l.continuous).subset_connectedComponent ⟨0, l.source⟩ ⟨t, rfl⟩
  choose v hv using hl
  have hvc : Continuous v :=
    hf.continuous_iff.2 (((pushMap C σ).continuous.comp l.continuous).congr fun t => (hv t).symm)
  have h01 : v 1 = v 0 := hf.injective (by rw [hv, hv, l.source, l.target])
  have : SimplyConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  let lv : Path (v 0) (v 0) := ⟨⟨v, hvc⟩, rfl, h01⟩
  have hnull := (SimplyConnectedSpace.paths_homotopic lv (Path.refl _)).map ⟨f, hf.continuous⟩
  have e0 : f (v 0) = pushMap C σ y := by rw [hv, l.source]
  refine Quotient.sound ?_
  have h := hnull.pathCast e0.symm e0.symm
  have e1 : l.map (pushMap C σ).continuous =
      (lv.map hf.continuous).cast e0.symm e0.symm := Path.ext (funext fun t => (hv t).symm)
  have e2 : Path.refl (pushMap C σ y) =
      ((Path.refl (v 0)).map hf.continuous).cast e0.symm e0.symm :=
    Path.ext (funext fun _ => e0.symm)
  show (l.map (pushMap C σ).continuous).Homotopic (Path.refl (pushMap C σ y))
  rw [e1, e2]
  exact h

/-- A closed part of an irreducible manifold, open off a closed part of its boundary of which no
component lies in a ball, has the balls of its spheres. -/
theorem boundsBall_of_closed {L E : Set X} (hL : IsClosed L)
    (hLE : IsOpen (L \ E)) (hbd : ∀ y : L, (y : X) ∈ E → y ∈ manifoldBoundary 3 L)
    (hball : ∀ z ∈ E, ∀ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X, IsEmbedding f →
      ¬ connectedComponentIn E z ⊆ range f)
    (hX : Canon.IsIrreducible X) (S : Set L)
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hS' : Canon.IsTwoSided S) :
    Canon.BoundsBall S := by
  obtain ⟨b, hb, hb0⟩ := hS'
  obtain ⟨σ⟩ := hS
  have hbE : ∀ q, (b q : X) ∉ E := fun q hq =>
    hbd _ hq (mem_manifoldInterior_of_sphere_prod σ hb q)
  have hb' : IsOpenEmbedding fun q => (b q : X) := by
    refine ⟨IsEmbedding.subtypeVal.comp hb.isEmbedding, ?_⟩
    obtain ⟨O, hO, hOr⟩ := isOpen_induced_iff.1 hb.isOpen_range
    rw [range_comp' (Subtype.val : L → X) b, ← hOr, Subtype.image_preimage_coe]
    convert hO.inter hLE using 1
    refine Set.ext fun z => ⟨fun ⟨hzL, hzO⟩ => ⟨hzO, hzL, ?_⟩, fun h => ⟨h.2.1, h.1⟩⟩
    obtain ⟨q, hq⟩ := hOr.subset (show (⟨z, hzL⟩ : L) ∈ Subtype.val ⁻¹' O from hzO)
    exact fun hzE => hbE q (by rwa [hq])
  let e₀ : S ≃ₜ ↥(Subtype.val '' S) := IsEmbedding.subtypeVal.homeomorphImage S
  obtain ⟨f, hf, hfS⟩ := hX.2 (Subtype.val '' S) ⟨e₀.symm.trans σ⟩
    ⟨fun q => (b (e₀.symm q.1, q.2) : X), hb'.comp
      (e₀.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding, fun y => by
        show (b (e₀.symm y, _) : X) = y
        rw [hb0]
        exact congrArg Subtype.val (e₀.apply_symm_apply y)⟩
  have hSLE : ∀ z ∈ (Subtype.val : L → X) '' S, z ∈ L \ E := by
    rintro _ ⟨y, hy, rfl⟩
    have h := hbE (⟨y, hy⟩, ⟨0, by simp⟩)
    rw [hb0] at h
    exact ⟨y.2, h⟩
  -- the open ball
  let r : EuclideanSpace ℝ (Fin 3) → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v =>
    ⟨(max 1 ‖v‖)⁻¹ • v, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left zero_le_one)]
      exact inv_mul_le_one_of_le₀ (le_max_right _ _) (le_max_of_le_left zero_le_one))⟩
  have hr : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, r v = v := fun v =>
    Subtype.ext (by simp [r, max_eq_left (mem_closedBall_zero_iff.1 v.2)])
  have hrc : Continuous r := by
    refine ((Continuous.inv₀ (continuous_const.max continuous_norm) fun v => ?_).smul
      continuous_id).subtype_mk _
    exact (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hopen : IsOpen ((f ∘ r) '' ball 0 1) := (Canon.isOpen_image_and_subset_manifoldInterior
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace isOpen_ball
    (hf.continuous.comp hrc).continuousOn fun v hv w hw h => by
      simpa [hr ⟨v, ball_subset_closedBall hv⟩, hr ⟨w, ball_subset_closedBall hw⟩] using
        congrArg Subtype.val (hf.injective h)).1
  have hsplit : ∀ p, f p ∈ (f ∘ r) '' ball 0 1 ∨ f p ∈ Subtype.val '' S := fun p =>
    (mem_closedBall_zero_iff.1 p.2).lt_or_eq.imp
      (fun h => ⟨p, mem_ball_zero_iff.2 h, congrArg f (hr p)⟩)
      fun h => hfS ▸ mem_image_of_mem f h
  have hmiss : ∀ z ∈ range f, z ∉ E := by
    intro z hz hzE
    refine hball z hzE f hf fun w hw => ?_
    have hcov : connectedComponentIn E z ⊆ (f ∘ r) '' ball 0 1 ∪ (range f)ᶜ := fun u hu => by
      by_cases hur : u ∈ range f
      · obtain ⟨p, rfl⟩ := hur
        exact .inl ((hsplit p).resolve_right fun h =>
          (hSLE _ h).2 (connectedComponentIn_subset _ _ hu))
      · exact .inr hur
    have hzo : z ∈ (f ∘ r) '' ball 0 1 :=
      (hcov (mem_connectedComponentIn hzE)).resolve_right fun h => h hz
    obtain ⟨v, -, rfl⟩ := (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hopen (isCompact_range hf.continuous).isClosed.isOpen_compl
      (disjoint_left.2 fun u ⟨v, _, e⟩ hu => hu ⟨r v, e⟩)
      hcov ⟨z, mem_connectedComponentIn hzE, hzo⟩) hw
    exact ⟨r v, rfl⟩
  have : ConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall 0 1).isConnected
      ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 3)) (x := 0)
    (r := 1)).2 zero_le_one
  have hfL : range f ⊆ L \ E := (isPreconnected_range hf.continuous).subset_left_of_subset_union
    hLE hL.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset)
    (fun z hz => (em (z ∈ L)).imp (fun h => ⟨h, hmiss z hz⟩) id)
    ⟨f ⟨v, sphere_subset_closedBall hv⟩, mem_range_self _,
      hSLE _ (hfS ▸ mem_image_of_mem f (mem_sphere_zero_iff_norm.1 hv))⟩
  refine ⟨fun p => ⟨f p, (hfL (mem_range_self p)).1⟩, hf.codRestrict _ _,
    image_injective.2 Subtype.val_injective ?_⟩
  rw [image_image]
  exact hfS

include hx in
/-- **A chamber of an irreducible manifold is irreducible**, if every component of the surface
has a loop that is not trivial in the manifold. -/
theorem isIrreducible_cornerPiece (hsurf : IsTopologicalManifoldWithBoundary 2 C.surface)
    (hess : ∀ y : C.surface, ∃ a, FundamentalGroup.map (subVal C.surface) y a ≠ 1)
    (hX : Canon.IsIrreducible X) : Canon.IsIrreducible ↥(piece C x) := by
  have hS := C.isCompact
  have hc := C.isOpenEmbedding
  refine ⟨isTopologicalManifoldWithBoundary_cornerPiece hx hsurf,
    boundsBall_of_closed (isClosed_piece hc hx)
      (isOpen_iff_mem_nhds.2 fun z hz => Filter.inter_mem (mem_nhds_piece hS hc hx hz.1 hz.2)
        ((isClosed_ends hS hc).isOpen_compl.mem_nhds hz.2))
      (fun y hy => mem_manifoldBoundary_piece_of_mem_ends hc hy) ?_ hX⟩
  rintro _ ⟨⟨y, σ⟩, hσ, rfl⟩ f hf hsub
  obtain ⟨a, ha⟩ := hess y
  refine not_range_pushMap_subset_ball ha hf (σ := σ) (Subset.trans ?_ hsub)
  refine (isPreconnected_connectedComponent.image _
    (pushMap C σ).continuous.continuousOn).subset_connectedComponentIn
      ⟨y, mem_connectedComponent, rfl⟩ ?_
  rintro _ ⟨u, -, rfl⟩
  exact ⟨(u, σ), hσ, rfl⟩

end LowDimensionalTopology.Chambers

end
