/-
The two sides of the sutures as compact surfaces.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Port.Manifold.InvarianceOfDomain
import Canon.Sutured.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# The two sides of the sutures

A side of the sutures of a sutured manifold `M` is a closed part `P` of the boundary which lies
in each collar on one side `1 ≤ σ t` of the annulus and is a neighbourhood in the boundary of its
points off the annuli; `R₊` and `R₋` are the sides for `σ = 1` and `σ = -1`.  A side is a compact
surface whose boundary has the collar `(s, z) ↦ collar (z, σ (1 + s))`.

## Main results

* `Sutured.SuturedManifold.IsSide.exists_collar`: the collar.
* `Sutured.SuturedManifold.IsSide.exists_isHomologyFinite`: the homology is of finite type.
* `Sutured.SuturedManifold.IsSide.exists_collar_mem_connectedComponentIn`: if every component of
  the boundary of `M` meets an annulus then every component of a side has an edge.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- The union of the annuli is closed. -/
theorem isClosed_annuli : IsClosed γ.annuli := by
  refine isClosed_iUnion_of_finite fun i => ?_
  have h : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by
    ext p
    simp
  rw [h]
  exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed

/-- A side of the sutures: a closed part of the boundary which lies in each collar at `1 ≤ σ t`
and is a neighbourhood in the boundary of its points off the annuli. -/
structure IsSide (σ : ℝ) (P : Set M) : Prop where
  sq_eq_one : σ * σ = 1
  isClosed : IsClosed P
  subset_boundary : P ⊆ (𝓡∂ 3).boundary M
  mem_iff : ∀ i p, γ.collar i p ∈ P ↔ 1 ≤ σ * p.2
  mem_nhds_boundary : ∀ x ∈ P, x ∉ γ.annuli → P ∈ 𝓝[(𝓡∂ 3).boundary M] x

/-- The part of the boundary off the annuli, the tori and one of `R₊`, `R₋` lies in the other. -/
theorem mem_or_mem_of_mem_boundary {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) (ha : x ∉ γ.annuli)
    (ht : x ∉ γ.tori) : x ∈ γ.rPlus ∨ x ∈ γ.rMinus := by
  rw [γ.boundary_eq] at hx
  rcases hx with ((h | h) | h) | h
  · exact .inl h
  · exact .inr h
  · exact absurd h ht
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    refine absurd ?_ ha
    exact mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩

/-- `R₊` is the side with sign `1`. -/
theorem isSide_rPlus : γ.IsSide 1 γ.rPlus where
  sq_eq_one := one_mul 1
  isClosed := γ.isClosed_rPlus
  subset_boundary x hx := by
    rw [γ.boundary_eq]
    exact .inl (.inl (.inl hx))
  mem_iff i p := by rw [one_mul]; exact γ.mem_rPlus_iff i p
  mem_nhds_boundary x hx ha := by
    have h : (γ.annuli ∪ γ.rMinus ∪ γ.tori)ᶜ ∈ 𝓝 x :=
      ((γ.isClosed_annuli.union γ.isClosed_rMinus).union γ.isClosed_tori).isOpen_compl.mem_nhds
        (by
          rintro ((h | h) | h)
          · exact ha h
          · exact disjoint_left.1 γ.disjoint_rPlus_rMinus hx h
          · exact disjoint_left.1 γ.disjoint_tori h (.inl hx))
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hyb
    simp only [mem_compl_iff, mem_union, not_or] at hy
    exact (γ.mem_or_mem_of_mem_boundary hyb hy.1.1 hy.2).resolve_right hy.1.2

/-- `R₋` is the side with sign `-1`. -/
theorem isSide_rMinus : γ.IsSide (-1) γ.rMinus where
  sq_eq_one := by norm_num
  isClosed := γ.isClosed_rMinus
  subset_boundary x hx := by
    rw [γ.boundary_eq]
    exact .inl (.inl (.inr hx))
  mem_iff i p := by
    rw [γ.mem_rMinus_iff i p, neg_one_mul, le_neg]
  mem_nhds_boundary x hx ha := by
    have h : (γ.annuli ∪ γ.rPlus ∪ γ.tori)ᶜ ∈ 𝓝 x :=
      ((γ.isClosed_annuli.union γ.isClosed_rPlus).union γ.isClosed_tori).isOpen_compl.mem_nhds
        (by
          rintro ((h | h) | h)
          · exact ha h
          · exact disjoint_left.1 γ.disjoint_rPlus_rMinus h hx
          · exact disjoint_left.1 γ.disjoint_tori h (.inr hx))
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hyb
    simp only [mem_compl_iff, mem_union, not_or] at hy
    exact (γ.mem_or_mem_of_mem_boundary hyb hy.1.1 hy.2).resolve_left hy.1.2

/-- The collars make an open embedding into the boundary. -/
theorem isOpenEmbedding_collars :
    IsOpenEmbedding fun q : (Fin γ.numAnnuli × Circle) × ℝ =>
      (⟨γ.collar q.1.1 (q.1.2, q.2), γ.collar_subset _ (mem_range_self _)⟩ :
        (𝓡∂ 3).boundary M) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin (3 - 1))) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  let F : Fin γ.numAnnuli → Circle × ℝ → (𝓡∂ 3).boundary M := fun i p =>
    ⟨γ.collar i p, γ.collar_subset _ (mem_range_self _)⟩
  have hFc : ∀ i, Continuous (F i) := fun i => (γ.collar i).contMDiff.continuous.subtype_mk _
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × ℝ) (Circle × ℝ) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle ℝ ℝ
  have hFo : ∀ i, IsOpenMap (F i) := fun i W hW => by
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    set e := chartAt (EuclideanSpace ℝ (Fin 1) × ℝ) p
    refine ⟨(fun v => F i (e.symm v)) '' (e.target ∩ e.symm ⁻¹' W), ?_, ?_,
      e p, ⟨e.map_source (mem_chart_source _ p), ?_⟩, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact mem_image_of_mem _ hv.2
    · exact Port.isOpen_image_of_injOn_of_chartedSpace (n := 3 - 1)
        (V := EuclideanSpace ℝ (Fin 1) × ℝ) (by simp) (e.isOpen_inter_preimage_symm hW)
        ((hFc i).comp_continuousOn (e.continuousOn_symm.mono inter_subset_left))
        fun a ha b hb h => e.symm.injOn ha.1 hb.1
          ((γ.collar_isEmbedding i).injective (congrArg Subtype.val h))
    · rwa [mem_preimage, e.left_inv (mem_chart_source _ p)]
    · exact congrArg (F i) (e.left_inv (mem_chart_source _ p))
  have hc : Continuous fun q : (Fin γ.numAnnuli × Circle) × ℝ => F q.1.1 (q.1.2, q.2) :=
    (continuous_prod_of_discrete_left
      (f := fun r : Fin γ.numAnnuli × Circle × ℝ => F r.1 r.2)).2 hFc |>.comp
      ((continuous_fst.fst).prodMk ((continuous_fst.snd).prodMk continuous_snd))
  refine .of_continuous_injective_isOpenMap hc ?_ ?_
  · rintro ⟨⟨i, z⟩, t⟩ ⟨⟨j, w⟩, s⟩ h
    have h' : γ.collar i (z, t) = γ.collar j (w, s) := congrArg Subtype.val h
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (γ.collar_disjoint hij) (mem_range_self (z, t)) ⟨(w, s), h'.symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((γ.collar_isEmbedding i).injective h')
    rfl
  · intro V hV
    change IsOpen ((fun q : (Fin γ.numAnnuli × Circle) × ℝ => F q.1.1 (q.1.2, q.2)) '' V)
    rw [show (fun q : (Fin γ.numAnnuli × Circle) × ℝ => F q.1.1 (q.1.2, q.2)) '' V =
        ⋃ i, F i '' ((fun p : Circle × ℝ => ((i, p.1), p.2)) ⁻¹' V) by
      ext y
      simp only [mem_image, mem_iUnion, mem_preimage]
      exact ⟨fun ⟨q, hq, e⟩ => ⟨q.1.1, (q.1.2, q.2), hq, e⟩,
        fun ⟨i, p, hp, e⟩ => ⟨((i, p.1), p.2), hp, e⟩⟩]
    exact isOpen_iUnion fun i => hFo i _ (hV.preimage (by fun_prop))

namespace IsSide

variable {γ} {σ : ℝ} {P : Set M} (hP : γ.IsSide σ P)

include hP

theorem neg_one_le : -1 ≤ σ ∧ σ ≤ 1 := by
  rcases mul_self_eq_one_iff.1 hP.sq_eq_one with rfl | rfl <;> norm_num

theorem mem_edge (i : Fin γ.numAnnuli) (z : Circle) : γ.collar i (z, σ) ∈ P :=
  (hP.mem_iff i _).2 hP.sq_eq_one.ge

/-- A side meets the annuli only in their edges at height `σ`. -/
theorem exists_eq_collar_of_mem_annuli {x : M} (hx : x ∈ P) (ha : x ∈ γ.annuli) :
    ∃ i z, x = γ.collar i (z, σ) := by
  obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 ha
  refine ⟨i, z, ?_⟩
  have h1 : 1 ≤ σ * t := (hP.mem_iff i _).1 hx
  have h2 : -1 ≤ t ∧ t ≤ 1 := ht
  obtain rfl : t = σ := by
    rcases mul_self_eq_one_iff.1 hP.sq_eq_one with rfl | rfl <;> linarith
  rfl

/-- **The collar of a side.** -/
theorem exists_collar :
    ∃ c : EuclideanHalfSpace 1 × (Fin γ.numAnnuli × Circle) → P, IsOpenEmbedding c ∧
      ∀ i z, (c (halfLineMk 0, (i, z)) : M) = γ.collar i (z, σ) := by
  let P' : Set ((𝓡∂ 3).boundary M) := Subtype.val ⁻¹' P
  let G := fun q : (Fin γ.numAnnuli × Circle) × ℝ =>
    (⟨γ.collar q.1.1 (q.1.2, q.2), γ.collar_subset _ (mem_range_self _)⟩ : (𝓡∂ 3).boundary M)
  have hG : IsOpenEmbedding G := γ.isOpenEmbedding_collars
  have hσ : σ * σ = 1 := hP.sq_eq_one
  let e : EuclideanHalfSpace 1 × (Fin γ.numAnnuli × Circle) ≃ₜ ↥(G ⁻¹' P') :=
    { toFun := fun p => ⟨(p.2, σ * (1 + halfLineCoord p.1)), (hP.mem_iff _ _).2 (by
        show 1 ≤ σ * (σ * (1 + halfLineCoord p.1))
        rw [← mul_assoc, hσ, one_mul]
        linarith [halfLineCoord_nonneg p.1])⟩
      invFun := fun q => (halfLineMk (σ * q.1.2 - 1), q.1.1)
      left_inv := fun p => by
        refine Prod.ext ?_ rfl
        show halfLineMk (σ * (σ * (1 + halfLineCoord p.1)) - 1) = p.1
        rw [← mul_assoc, hσ, one_mul, add_sub_cancel_left, halfLineMk_coord]
      right_inv := fun q => by
        have h : 1 ≤ σ * q.1.2 := (hP.mem_iff _ _).1 q.2
        refine Subtype.ext (Prod.ext rfl ?_)
        show σ * (1 + halfLineCoord (halfLineMk (σ * q.1.2 - 1))) = q.1.2
        rw [halfLineCoord_mk_of_nonneg (by linarith), add_sub_cancel, ← mul_assoc, hσ, one_mul]
      continuous_toFun := (continuous_snd.prodMk (continuous_const.mul (continuous_const.add
        (continuous_halfLineCoord.comp continuous_fst)))).subtype_mk _
      continuous_invFun := (continuous_halfLineMk.comp (by fun_prop)).prodMk (by fun_prop) }
  let e' : ↥P' ≃ₜ P :=
    { toFun := fun q => ⟨q.1.1, q.2⟩
      invFun := fun x => ⟨⟨x.1, hP.subset_boundary x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨fun p => e' (P'.restrictPreimage G (e p)),
    e'.isOpenEmbedding.comp ((Set.restrictPreimage_isOpenEmbedding P' hG).comp e.isOpenEmbedding), fun i z => ?_⟩
  show γ.collar i (z, σ * (1 + halfLineCoord (halfLineMk 0))) = _
  rw [halfLineCoord_mk_of_nonneg le_rfl, add_zero, mul_one]

/-- Every point of a side has a neighbourhood homeomorphic to an open subset of the product of a
half line and a line. -/
theorem exists_chart (x : P) :
    ∃ φ : OpenPartialHomeomorph P (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 1))),
      x ∈ φ.source := by
  obtain ⟨c, hc, hc0⟩ := hP.exists_collar
  by_cases hx : (x : M) ∈ γ.annuli
  · obtain ⟨i, z, hiz⟩ := hP.exists_eq_collar_of_mem_annuli x.2 hx
    let d : EuclideanHalfSpace 1 × Circle → P := fun p => c (p.1, (i, p.2))
    have hd : IsOpenEmbedding d := hc.comp (((Homeomorph.refl _).isOpenEmbedding).prodMap
      (.of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => (Prod.ext_iff.1 h).2)
        fun V hV => by
          rw [show (fun w : Circle => (i, w)) '' V = {i} ×ˢ V by ext ⟨j, w⟩; simp [eq_comm, and_comm]]
          exact (isOpen_discrete _).prod hV))
    have : Nonempty (EuclideanHalfSpace 1 × Circle) := ⟨(halfLineMk 0, 1)⟩
    have hdx : x = d (halfLineMk 0, z) := Subtype.ext (hiz.trans (hc0 i z).symm)
    refine ⟨(hd.toOpenPartialHomeomorph d).symm.trans
      ((OpenPartialHomeomorph.refl _).prod (chartAt (EuclideanSpace ℝ (Fin 1)) z)), ?_⟩
    rw [hdx, OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    rw [mem_preimage, hd.toOpenPartialHomeomorph_left_inv]
    exact ⟨mem_univ _, mem_chart_source _ z⟩
  · let cs : ChartedSpace (EuclideanSpace ℝ (Fin (3 - 1))) ((𝓡∂ 3).boundary M) :=
      Manifold.BoundaryChart.boundaryChartedSpace 3 M
    let y : (𝓡∂ 3).boundary M := ⟨x, hP.subset_boundary x.2⟩
    -- an open set of the boundary inside the side
    obtain ⟨O, hO, hxO, hOP⟩ := mem_nhdsWithin.1 (hP.mem_nhds_boundary x x.2 hx)
    let U : TopologicalSpace.Opens ((𝓡∂ 3).boundary M) :=
      ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val⟩
    let j : U → P := fun u => ⟨u.1.1, hOP ⟨u.2, u.1.2⟩⟩
    have hj : IsOpenEmbedding j := by
      refine .of_continuous_injective_isOpenMap
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
        (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun w : P => (w : M)) h))) fun V hV => ?_
      obtain ⟨V₁, hV₁, rfl⟩ := isOpen_induced_iff.1 hV
      obtain ⟨V₂, hV₂, rfl⟩ := isOpen_induced_iff.1 hV₁
      rw [show j '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' V₂)) = Subtype.val ⁻¹' (O ∩ V₂) by
        ext w
        simp only [mem_image, mem_preimage, mem_inter_iff]
        exact ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨u.2, hu⟩,
          fun ⟨h₁, h₂⟩ => ⟨⟨⟨w, hP.subset_boundary w.2⟩, h₁⟩, h₂, rfl⟩⟩]
      exact (hO.inter hV₂).preimage continuous_subtype_val
    let g : EuclideanSpace ℝ (Fin (3 - 1)) →
        EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 1) := fun v =>
      (halfLineMk (Real.exp (v 0)), EuclideanSpace.single 0 (v 1))
    have hg : IsOpenEmbedding g := by
      let e₂ : EuclideanSpace ℝ (Fin (3 - 1)) ≃ₜ ℝ × EuclideanSpace ℝ (Fin 1) :=
        { toFun := fun v => (v 0, EuclideanSpace.single 0 (v 1))
          invFun := fun p => WithLp.toLp 2 ![p.1, p.2 0]
          left_inv := fun v => by
            ext k
            fin_cases k <;> simp
          right_inv := fun p => by
            refine Prod.ext (by simp) ?_
            ext k
            rw [Subsingleton.elim k 0]
            simp
          continuous_toFun := Continuous.prodMk (by fun_prop)
            ((PiLp.continuous_toLp 2 _).comp ((continuous_single (0 : Fin 1)).comp (by fun_prop)))
          continuous_invFun := by fun_prop }
      have hexp : IsOpenEmbedding fun s : ℝ => halfLineMk (Real.exp s) := by
        refine .of_continuous_injective_isOpenMap (continuous_halfLineMk.comp Real.continuous_exp)
          (fun s t h => Real.exp_injective ?_) fun V hV => ?_
        · simpa [(Real.exp_pos s).le, (Real.exp_pos t).le] using congrArg halfLineCoord h
        · rw [show (fun s : ℝ => halfLineMk (Real.exp s)) '' V =
              halfLineCoord ⁻¹' (Real.exp '' V) by
            ext p
            simp only [mem_image, mem_preimage]
            exact ⟨fun ⟨s, hs, e⟩ => ⟨s, hs, by simp [← e, (Real.exp_pos s).le]⟩,
              fun ⟨s, hs, e⟩ => ⟨s, hs, by rw [e, halfLineMk_coord]⟩⟩]
          exact (Real.isOpenEmbedding_exp.isOpenMap _ hV).preimage continuous_halfLineCoord
      exact (hexp.prodMap (Homeomorph.refl _).isOpenEmbedding).comp e₂.isOpenEmbedding
    have : Nonempty U := ⟨⟨y, hxO⟩⟩
    refine ⟨(hj.toOpenPartialHomeomorph j).symm.trans
      ((chartAt (EuclideanSpace ℝ (Fin (3 - 1))) (⟨y, hxO⟩ : U)).trans
        (hg.toOpenPartialHomeomorph g)), ?_⟩
    have hjx : x = j ⟨y, hxO⟩ := rfl
    rw [hjx, OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    rw [mem_preimage, hj.toOpenPartialHomeomorph_left_inv, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source _ _, by simp⟩

/-- A side is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace P := by
  choose φ hφ using hP.exists_chart
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 1))) P :=
    { atlas := range φ, chartAt := φ, mem_chart_source := hφ, chart_mem_atlas := mem_range_self }
  have : LocallyPathConnectedSpace
      (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 1))) :=
    inferInstanceAs
      (LocallyPathConnectedSpace (EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 1)))
  exact ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 1))) P

/-- **The homology of a side is of finite type.** -/
theorem exists_isHomologyFinite : ∃ N, AlgebraicTopology.IsHomologyFinite P N := by
  choose φ hφ using hP.exists_chart
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 1))) P :=
    { atlas := range φ, chartAt := φ, mem_chart_source := hφ, chart_mem_atlas := mem_range_self }
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  exact AlgebraicTopology.exists_isHomologyFinite_of_compactSpace ((𝓡∂ 1).prod (𝓡 1)) P

/-- If every component of the boundary of `M` meets an annulus, every component of a side
contains a point of an edge. -/
theorem exists_collar_mem_connectedComponentIn
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {x : M} (hx : x ∈ P) : ∃ i z, γ.collar i (z, σ) ∈ connectedComponentIn P x := by
  have := hP.locallyConnectedSpace
  set K := connectedComponentIn P x
  have hKP : K ⊆ P := connectedComponentIn_subset P x
  by_contra hne
  have hKa : Disjoint K γ.annuli := disjoint_left.2 fun y hy ha => by
    obtain ⟨i, z, rfl⟩ := hP.exists_eq_collar_of_mem_annuli (hKP hy) ha
    exact hne ⟨i, z, hy⟩
  -- the component is clopen in the boundary
  have hKopen : ∀ y ∈ K, K ∈ 𝓝[(𝓡∂ 3).boundary M] y := fun y hy => by
    have h1 : K ∈ 𝓝[P] y := by
      rw [← preimage_coe_mem_nhds_subtype (a := ⟨y, hKP hy⟩)]
      have : (Subtype.val ⁻¹' K : Set P) = connectedComponent (⟨x, hx⟩ : P) := by
        simp only [K, connectedComponentIn_eq_image hx]
        exact preimage_image_eq _ Subtype.val_injective
      rw [this]
      refine isOpen_connectedComponent.mem_nhds ?_
      rw [← this]
      exact hy
    exact nhdsWithin_le_of_mem (hP.mem_nhds_boundary y (hKP hy) (disjoint_left.1 hKa hy)) h1
  have hKclosed : IsClosed K := by
    simp only [K, connectedComponentIn_eq_image hx]
    exact hP.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hxb := hP.subset_boundary hx
  have hsub : connectedComponentIn ((𝓡∂ 3).boundary M) x ⊆ K := by
    set B := (𝓡∂ 3).boundary M
    have hclopen : IsClopen (Subtype.val ⁻¹' K : Set B) :=
      ⟨hKclosed.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun y hy => by
        rw [preimage_coe_mem_nhds_subtype]
        exact hKopen y hy⟩
    rw [connectedComponentIn_eq_image hxb, image_subset_iff]
    exact hclopen.connectedComponent_subset (mem_connectedComponentIn hx)
  obtain ⟨y, hy, hya⟩ := hb x hxb
  exact disjoint_left.1 hKa (hsub hy) hya

end IsSide

end Sutured.SuturedManifold
