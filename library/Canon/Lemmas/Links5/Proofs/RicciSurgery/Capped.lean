/-
Capping off the part of a three-manifold that a surgery keeps: the two definitions agree.
-/
import Canon.Lemmas.Links5.CappedBalls
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Riemannian.Surgery.Existence.PostManifold

/-!
# Two definitions of capping off

`Published5.RicciSurgery.IsCapped` and `Riemannian.Surgery.IsCapped` both say that a three-manifold
is a part `K` of another one, closed off by balls along the outer halves of necks. The first gives
charts of the necks and of the balls and an embedding of `K`; the second gives maps the other way,
of space and of the new manifold. The first also asks that the necks be disjoint and that `K` end
exactly at their middle spheres. The second says nothing about the necks and leaves this to the
theorems that use it. Given this, the two agree.

## Main definitions

* `Links5.IsCutAlong`: a part of a manifold ends at the middle spheres of disjoint necks.

## Main results

* `Links5.isCapped_of_leftInverse`: a capped part in the first sense is one in the second.
* `Links5.exists_isCapped_iff`: for a part cut along necks the two definitions agree.
-/

open Set Metric Function
open scoped Manifold ContDiff

namespace Links5

variable {M N ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A partial homeomorphism that is smooth both ways is a local diffeomorphism. -/
theorem isLocalDiffeomorphOn_of_contMDiffOn {E F H G P Q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace P]
    [ChartedSpace H P] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace Q] [ChartedSpace G Q]
    {f : OpenPartialHomeomorph P Q} (hf : ContMDiffOn I J ∞ f f.source)
    (hf' : ContMDiffOn J I ∞ f.symm f.target) : IsLocalDiffeomorphOn I J ∞ f f.source := fun x =>
  ⟨{ f.toPartialEquiv with
      open_source := f.open_source
      open_target := f.open_target
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := hf' }, x.2, fun _ _ => rfl⟩

/-- The inverse of a chart of the smooth atlas is a local diffeomorphism. -/
theorem isLocalDiffeomorphOn_symm_of_mem [IsManifold (𝓡 3) ∞ M]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) :
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e.symm e.target :=
  isLocalDiffeomorphOn_of_contMDiffOn (f := e.symm) (contMDiffOn_symm_of_mem_maximalAtlas he)
    (contMDiffOn_of_mem_maximalAtlas he)

/-- The part `K` of the manifold `M` ends at the middle spheres of necks. The necks are disjoint and
have charts `e i` onto the shell `1 / ρ < |y| < ρ`, the outer half `1 < |y|` lies in `K` and the
rest does not. -/
structure IsCutAlong (ρ : ℝ) (e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (K : Set M) : Prop where
  neck_mem (i : ι) : e i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  neck_target (i : ι) : (e i).target = ball 0 ρ \ closedBall 0 ρ⁻¹
  neck_disjoint : Pairwise fun i j => Disjoint (e i).source (e j).source
  neck_inter (i : ι) : ∀ x ∈ (e i).source, x ∈ K ↔ 1 < ‖e i x‖
  frontier_eq : frontier K = ⋃ i, (e i).source ∩ e i ⁻¹' sphere 0 1

open TopologicalSpace
open Published5.RicciSurgery (IsCapped)

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] [T2Space N] [IsManifold (𝓡 3) ∞ N] {ρ : ℝ}
  {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {K : Opens M} {φ : K → N}
  {c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}

/-- A capped part is cut along its necks. -/
theorem isCutAlong_of_isCapped (h : IsCapped ρ e φ c) : IsCutAlong ρ e (K : Set M) :=
  ⟨h.neck_mem, h.neck_target, h.neck_disjoint, h.neck_inter, h.frontier_eq⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The part of a chart onto a ball over the closed unit ball is the image of that ball under the
inverse. -/
theorem source_inter_preimage_closedBall (hρ : 1 < ρ)
    {f : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} (hf : f.target = ball 0 ρ) :
    f.source ∩ f ⁻¹' closedBall 0 1 = f.symm '' closedBall 0 1 :=
  (f.symm_image_eq_source_inter_preimage (hf ▸ closedBall_subset_ball hρ)).symm

/-- The closed unit balls fill what the kept part leaves free. -/
theorem compl_iUnion_eq_range (h : IsCapped ρ e φ c) :
    (⋃ i, (c i).symm '' closedBall 0 1)ᶜ = range φ := by
  rw [← compl_compl (range φ), h.compl_range]
  exact congrArg compl (iUnion_congr fun i =>
    (source_inter_preimage_closedBall h.one_lt (h.cap_target i)).symm)

/-- Points of the outer half of the shell are points of the shell. -/
theorem mem_shell_of_one_lt (hρ : 1 < ρ) {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 < ‖x‖)
    (hx' : ‖x‖ < ρ) : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ \ closedBall 0 ρ⁻¹ :=
  ⟨mem_ball_zero_iff.2 hx', fun h => ((mem_closedBall_zero_iff.1 h).trans_lt
    ((inv_lt_one_of_one_lt₀ hρ).trans hx)).false⟩

/-- **A part capped in charts is capped by the inverse maps.** -/
theorem isCapped_of_leftInverse (h : IsCapped ρ e φ c) {j : N → M} (hj : ∀ x, j (φ x) = x) :
    Riemannian.Surgery.IsCapped ρ (fun i => (e i).symm) K j fun i => (c i).symm := by
  have hr := compl_iUnion_eq_range h
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, fun i x hx hx' => ?_⟩
  · exact h.cap_target i ▸ isLocalDiffeomorphOn_symm_of_mem (h.cap_mem i)
  · rintro ⟨i, x⟩ ⟨-, hx⟩ ⟨k, y⟩ ⟨-, hy⟩ hxy
    rw [← h.cap_target i] at hx
    rw [← h.cap_target k] at hy
    obtain rfl : i = k := by
      by_contra hik
      exact disjoint_left.1 (disjoint_source_of_isCapped h hik) ((c i).map_target hx)
        ((show (c i).symm x = (c k).symm y from hxy) ▸ (c k).map_target hy)
    exact congrArg (Prod.mk i) ((c i).symm.injOn hx hy hxy)
  · rw [hr]
    rintro ⟨_, x, rfl⟩
    show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j (φ x)
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (h.isLocalDiffeomorph x)
      (Manifold.isLocalDiffeomorph_subtype_val K x) (.of_forall hj)
  · rw [hr]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [hj, hj] at hxy
    rw [Subtype.ext hxy]
  · rw [hr, ← range_comp, show j ∘ φ = Subtype.val from funext hj, Subtype.range_coe]
  · have hxt : x ∈ (e i).target := h.neck_target i ▸ mem_shell_of_one_lt h.one_lt hx hx'
    have hK : (e i).symm x ∈ K :=
      (h.neck_inter i _ ((e i).map_target hxt)).2 (by rwa [(e i).right_inv hxt])
    obtain ⟨hs, he⟩ := h.cap_eq i ⟨_, hK⟩ ((e i).map_target hxt)
    rw [(e i).right_inv hxt] at he
    show j ((c i).symm x) = (e i).symm x
    conv_lhs => rw [← he, (c i).left_inv hs, hj]

/-- An injective local diffeomorphism on an open set, as a partial homeomorphism. -/
theorem exists_openPartialHomeomorph {E F H G P Q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace P]
    [ChartedSpace H P] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace Q] [ChartedSpace G Q] [Nonempty P]
    {f : P → Q} {s : Set P} (hs : IsOpen s) (hf : IsLocalDiffeomorphOn I J ∞ f s)
    (hinj : InjOn f s) :
    ∃ g : OpenPartialHomeomorph P Q, g.source = s ∧ ⇑g = f ∧ ContMDiffOn I J ∞ g g.source ∧
      ContMDiffOn J I ∞ g.symm g.target := by
  have himg : IsOpen (f '' s) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hf.isLocalHomeomorphOn.map_nhds_eq hx]
    exact Filter.image_mem_map (hs.mem_nhds hx)
  have hcf : ContMDiffOn I J ∞ f s := fun x hx => (hf ⟨x, hx⟩).contMDiffAt.contMDiffWithinAt
  have hcinv : ContMDiffOn J I ∞ (invFunOn f s) (f '' s) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Manifold.isLocalDiffeomorphAt_invFunOn hs hinj hx
      (hf ⟨x, hx⟩)).contMDiffAt.contMDiffWithinAt
  exact ⟨{ hinj.toPartialEquiv f s with
      open_source := hs
      open_target := himg
      continuousOn_toFun := hcf.continuousOn
      continuousOn_invFun := hcinv.continuousOn }, rfl, rfl, hcf, hcinv⟩

/-- **A part capped by maps is capped in charts.** -/
theorem exists_isCapped [Finite ι] (hρ : 1 < ρ) (hK : IsCutAlong ρ e (K : Set M)) {j : N → M}
    {ψ : ι → EuclideanSpace ℝ (Fin 3) → N}
    (h : Riemannian.Surgery.IsCapped ρ (fun i => (e i).symm) K j ψ) :
    ∃ (φ : K → N) (c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))),
      IsCapped ρ e φ c ∧ (∀ x, j (φ x) = x) ∧ ∀ i, ⇑(c i).symm = ψ i := by
  have hball (i : ι) : InjOn (ψ i) (ball 0 ρ) := fun x hx y hy hxy =>
    (Prod.mk.inj (h.injOn_cap (x₁ := (i, x)) (x₂ := (i, y)) ⟨trivial, hx⟩ ⟨trivial, hy⟩ hxy)).2
  choose g hgs hgf hg hg' using fun i =>
    exists_openPartialHomeomorph isOpen_ball (h.isLocalDiffeomorphOn_cap i) (hball i)
  choose φ hφ hφj using fun x : K => h.image_eq.superset x.2
  have hr : range φ = (⋃ i, ψ i '' closedBall 0 1)ᶜ := by
    refine Subset.antisymm (range_subset_iff.2 hφ) fun n hn => ?_
    let x : K := ⟨j n, h.image_eq.subset (mem_image_of_mem j hn)⟩
    exact ⟨x, h.injOn (hφ x) hn (hφj x)⟩
  refine ⟨φ, fun i => (g i).symm, ⟨hρ, hK.neck_mem, hK.neck_target, hK.neck_disjoint,
    hK.neck_inter, hK.frontier_eq, fun x => ?_, fun x y hxy => Subtype.ext ?_,
    fun i => (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2 ⟨hg' i, hg i⟩, hgs,
    fun i x hx => ?_, ?_⟩, hφj, hgf⟩
  · have : Nonempty N := ⟨φ x⟩
    obtain ⟨old, hs, ht, hold, hold₁, hold₂, -⟩ := h.exists_old hρ
    have hφ' : φ = old.symm ∘ Subtype.val := funext fun y => by
      rw [comp_apply, ← hφj y, ← hold, old.left_inv (hs.symm ▸ hφ y)]
    rw [hφ']
    exact (Manifold.isLocalDiffeomorph_subtype_val K x).comp _ _
      (isLocalDiffeomorphOn_of_contMDiffOn (f := old.symm) hold₂ hold₁ ⟨x, ht.superset x.2⟩)
  · rw [← hφj x, hxy, hφj]
  · have hn := (hK.neck_inter i x hx).1 x.2
    have hb : e i x ∈ ball 0 ρ := ((hK.neck_target i).subset ((e i).map_source hx)).1
    have hφx : φ x = ψ i (e i x) := h.injOn (hφ x) (h.apply_notMem hρ hn (mem_ball_zero_iff.1 hb))
      (by rw [hφj, h.apply_cap i _ hn (mem_ball_zero_iff.1 hb), (e i).left_inv hx])
    rw [← hgs i] at hb
    rw [hφx, ← hgf i]
    exact ⟨(g i).map_source hb, (g i).left_inv hb⟩
  · rw [hr, compl_compl]
    exact iUnion_congr fun i => by
      rw [source_inter_preimage_closedBall hρ (f := (g i).symm) (hgs i)]
      exact congrArg (· '' closedBall 0 1) (hgf i).symm

/-- **The two definitions of capping off agree.** A part of a three-manifold that ends at the middle
spheres of disjoint necks is capped off to a given three-manifold in the one sense exactly when it
is in the other. -/
theorem exists_isCapped_iff [Finite ι] (hρ : 1 < ρ) (hK : IsCutAlong ρ e (K : Set M)) :
    (∃ (φ : K → N) (c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))),
      IsCapped ρ e φ c) ↔
      ∃ (j : N → M) (ψ : ι → EuclideanSpace ℝ (Fin 3) → N),
        Riemannian.Surgery.IsCapped ρ (fun i => (e i).symm) K j ψ := by
  constructor
  · rintro ⟨φ, c, h⟩
    have (n : N) : ∃ m : M, ∀ x, φ x = n → m = x := by
      by_cases hn : n ∈ range φ
      · obtain ⟨x, rfl⟩ := hn
        exact ⟨x, fun y hy => congrArg _ (h.injective hy).symm⟩
      · obtain ⟨i, -⟩ := mem_iUnion.1 (h.compl_range.subset hn)
        exact ⟨(e i).symm 0, fun x hx => absurd ⟨x, hx⟩ hn⟩
    choose j hj using this
    exact ⟨j, _, isCapped_of_leftInverse h fun x => hj _ x rfl⟩
  · rintro ⟨j, ψ, h⟩
    obtain ⟨φ, c, hc, -⟩ := exists_isCapped hρ hK h
    exact ⟨φ, c, hc⟩

end Links5
