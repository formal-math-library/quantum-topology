/-
Lifted tetrahedra as simplices of the cover completed by ideal points.
-/
import Canon.Lemmas.ExtendedBloch.CuspChains
import Canon.Lemmas.Ptolemy.LiftedTetrahedra

/-!
# Lifted tetrahedra in the completed cover

Let balls over punctured neighbourhoods of the cone points be given in the universal cover over the
interior of a manifold, with deep neighbourhoods cut out by the neighbourhoods of the cone points.
Then a lift of a tetrahedron runs, near each of its points over a cone point, into one ball, and
so extends continuously to a simplex of the completed space. These simplices agree across faces up
to the loop comparing the classes.

Route: a convex neighbourhood of such a point has connected lift, which lies in one ball.

## Main definitions and results

* `TetrahedralGluing.IsCollarSystem`: the hypotheses on the balls.
* `TetrahedralGluing.coverCell`, with `TetrahedralGluing.coverCell_smul` and
  `TetrahedralGluing.coverCell_acrossPoint`
  and `TetrahedralGluing.smul_cell_face`: the simplices.
-/

noncomputable section

open Set Topology Filter CuspChains
open scoped Manifold unitInterval

universe u v w w'

namespace TetrahedralGluing

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M}
  {H : Type w} {P : Type w'} [TopologicalSpace H] [MulAction (FundamentalGroup M x₀) H]
  [MulAction (FundamentalGroup M x₀) P]

/-- The point of the collapsed manifold under a point of the cover. -/
def collapsePoint (j : H → UniversalCover M x₀) (z : H) : BoundaryCollapse M :=
  Quot.mk _ (j z).proj

/-- The points of a ball over small neighbourhoods of its cone point. -/
def deepFilter (S : BallSystem (FundamentalGroup M x₀) H P) (j : H → UniversalCover M x₀)
    (cone : P → BoundaryCollapse M) (q : P) : Filter H :=
  comap (collapsePoint j) (𝓝 (cone q)) ⊓ 𝓟 (S.ball q)

/-- The space is the universal cover over the interior, with loops acting as on lifted
tetrahedra, and the balls lie over collars of the cone points. -/
structure IsCollarSystem (S : BallSystem (FundamentalGroup M x₀) H P)
    (j : H → UniversalCover M x₀) (cone : P → BoundaryCollapse M) : Prop where
  /-- The space is a subspace of the cover. -/
  isEmbedding : IsEmbedding j
  /-- It is the part over the interior. -/
  range_eq : range j = {z | z.proj ∉ (𝓡∂ 3).boundary M}
  /-- A loop is put in front, inverted. -/
  map_smul : ∀ (p : FundamentalGroup M x₀) z,
    j (p • z) = UniversalCover.loopTrans (MulOpposite.op p⁻¹) (j z)
  /-- Every ball has a cone point. -/
  cone_mem : ∀ q, cone q ∈ BoundaryCollapse.conePoints M
  /-- Translates of a ball have one cone point. -/
  cone_smul : ∀ (p : FundamentalGroup M x₀) q, cone (p • q) = cone q
  /-- Near a cone point every point is in a ball of that cone point. -/
  exists_ball : ∀ c ∈ BoundaryCollapse.conePoints M, ∀ᶠ b in 𝓝 c,
    ∀ z, collapsePoint j z = b → ∃ q, cone q = c ∧ z ∈ S.ball q
  /-- The deep neighbourhoods are cut out by neighbourhoods of the cone point. -/
  deep_le_nhd : ∀ q, deepFilter S j cone q ≤ S.nhd q
  /-- Balls reach down to their cone points. -/
  neBot : ∀ q, (deepFilter S j cone q).NeBot
  /-- Small neighbourhoods of the cone point contain connected deep sets. -/
  exists_deep : ∀ q, ∀ W ∈ 𝓝 (cone q), ∃ D ∈ deepFilter S j cone q,
    IsPreconnected D ∧ D ⊆ collapsePoint j ⁻¹' W

variable {τ : Type v} (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)

/-- The filter of the points off the cone points near a point. -/
def punctured (t : τ) (x : stdSimplex ℝ (Fin 4)) : Filter ↥(g.offCones h t) :=
  comap Subtype.val (𝓝 x)

omit g h in
/-- The point at time `s` of the segment from `x` to `y`. -/
def segPoint (x y : stdSimplex ℝ (Fin 4)) (s : I) : stdSimplex ℝ (Fin 4) :=
  ⟨(1 - (s : ℝ)) • x.1 + (s : ℝ) • y.1,
    convex_stdSimplex ℝ (Fin 4) x.2 y.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩

omit g h in
lemma continuous_segPoint (x y : stdSimplex ℝ (Fin 4)) : Continuous (segPoint x y) :=
  Continuous.subtype_mk (f := fun s : I => (1 - (s : ℝ)) • x.1 + (s : ℝ) • y.1) (by fun_prop) _

variable (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices)
include hcone

lemma segPoint_mem_offCones {t : τ} (x : stdSimplex ℝ (Fin 4)) {y : stdSimplex ℝ (Fin 4)}
    (hy : ∀ i, (y : Fin 4 → ℝ) i ≠ 1) {s : I} (hs : 0 < s) :
    segPoint x y s ∈ g.offCones h t := g.mem_offCones h hcone fun i => ne_of_lt (by
  have hx1 : x.1 i ≤ 1 :=
    (Finset.single_le_sum (fun k _ => x.2.1 k) (Finset.mem_univ i)).trans_eq x.2.2
  have hy1 : y.1 i < 1 := lt_of_le_of_ne
    ((Finset.single_le_sum (fun k _ => y.2.1 k) (Finset.mem_univ i)).trans_eq y.2.2) (hy i)
  show (1 - (s : ℝ)) * x.1 i + (s : ℝ) * y.1 i < 1
  nlinarith [mul_lt_mul_of_pos_left hy1 (show (0 : ℝ) < s from hs),
    mul_le_mul_of_nonneg_left hx1 (sub_nonneg.2 s.2.2)])

/-- Points off the cone points are dense towards every point, along segments. -/
lemma neBot_punctured (t : τ) (x : stdSimplex ℝ (Fin 4)) : (g.punctured h t x).NeBot := by
  refine comap_neBot fun W hW => ?_
  have h0 : segPoint x simplexCentre 0 = x := Subtype.ext (by simp [segPoint])
  have hW' := (continuous_segPoint x simplexCentre).continuousAt.preimage_mem_nhds (x := (0 : I))
    (h0.symm ▸ hW)
  obtain ⟨s, hs, hs0⟩ :=
    (((nhdsGT_neBot_of_exists_gt (a := (0 : I)) ⟨1, zero_lt_one⟩).nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds hW') self_mem_nhdsWithin)))
  exact ⟨⟨_, g.segPoint_mem_offCones h hcone x (y := simplexCentre)
    (fun _ => show (1 : ℝ) / 4 ≠ 1 by norm_num) hs0⟩, hs⟩

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  {S : BallSystem (FundamentalGroup M x₀) H P} {j : H → UniversalCover M x₀}
  {cone : P → BoundaryCollapse M} (hS : IsCollarSystem S j cone)
include hS

/-- A lift as a map into the part of the cover over the interior. -/
def liftH (t : τ) (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) :
    C(↥(g.offCones h t), H) :=
  have hmem : ∀ x, g.liftCell h hcone t ξ x ∈ range j := fun x => by
    rw [hS.range_eq]
    show (g.liftCell h hcone t ξ x).proj ∉ _
    rw [g.proj_liftCell h hcone t ξ x]
    exact g.offConesMap_notMem_boundary h hcone t x
  ⟨fun x => (hmem x).choose, hS.isEmbedding.continuous_iff.2
    ((g.liftCell h hcone t ξ).continuous.congr fun x => (hmem x).choose_spec.symm)⟩

lemma j_liftH (t : τ) (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : ↥(g.offCones h t)) : j (g.liftH h hcone hS t ξ x) = g.liftCell h hcone t ξ x :=
  Exists.choose_spec (p := fun z => j z = g.liftCell h hcone t ξ x) _

lemma collapsePoint_liftH (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : ↥(g.offCones h t)) :
    collapsePoint j (g.liftH h hcone hS t ξ x) = h (Quot.mk g.Glued ⟨t, x.1⟩) := by
  rw [collapsePoint, g.j_liftH h hcone hS, proj_liftCell, mk_offConesMap]

/-- A translate of a lift is the lift of the translated class. -/
lemma smul_liftH (p : FundamentalGroup M x₀) (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : ↥(g.offCones h t)) :
    p • g.liftH h hcone hS t ξ x =
      g.liftH h hcone hS t ((FundamentalGroup.toPath p⁻¹).trans ξ) x := by
  refine hS.isEmbedding.injective ?_
  rw [hS.map_smul, g.j_liftH h hcone hS, g.j_liftH h hcone hS, liftCell_loopTrans]
  rfl

/-- Near a point over a cone point a lift stays in one ball of that cone point. -/
lemma exists_tendsto_liftH (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : stdSimplex ℝ (Fin 4)) (hx : x ∉ g.offCones h t) :
    ∃ q, cone q = h (Quot.mk g.Glued ⟨t, x⟩) ∧
      Tendsto (g.liftH h hcone hS t ξ) (g.punctured h t x) (deepFilter S j cone q) := by
  have hF : Continuous fun y : stdSimplex ℝ (Fin 4) => h (Quot.mk g.Glued ⟨t, y⟩) :=
    h.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)
  have hev := hS.exists_ball _ (not_not.1 hx)
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (hF.continuousAt.preimage_mem_nhds hev)
  let C : Set ↥(g.offCones h t) := {y | y.1 ∈ Metric.ball x r}
  have hC : C ∈ g.punctured h t x := preimage_mem_comap (Metric.ball_mem_nhds x hr)
  have hCc : IsPreconnected C := by
    rw [← (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toIsInducing.isPreconnected_image]
    have e : (Subtype.val ∘ Subtype.val) '' C =
        Metric.ball x.1 r ∩ Subtype.val '' g.offCones h t :=
      Set.ext fun y => ⟨fun ⟨z, hz, e⟩ => ⟨e ▸ hz, z.1, z.2, e⟩,
        fun ⟨h1, z, hz, e⟩ => ⟨⟨z, hz⟩, show dist z.1 x.1 < r from e ▸ h1, e⟩⟩
    rw [e]
    exact ((convex_ball x.1 r).inter (g.convex_offCones h hcone t)).isPreconnected
  have := isPreconnected_iff_preconnectedSpace.1 hCc
  have hball : ∀ y : C, ∃ q, cone q = h (Quot.mk g.Glued ⟨t, x⟩) ∧
      g.liftH h hcone hS t ξ y.1 ∈ S.ball q := fun y =>
    hrW y.2 _ (g.collapsePoint_liftH h hcone hS t ξ y.1)
  choose q hqc hq using hball
  have hloc : IsLocallyConstant q := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    filter_upwards [((S.isOpen_ball (q y)).preimage ((g.liftH h hcone hS t ξ).continuous.comp
      continuous_subtype_val)).mem_nhds (hq y)] with z hz
    exact S.eq_of_mem (hq z) hz
  obtain ⟨y₀, hy₀⟩ := (g.neBot_punctured h hcone t x).nonempty_of_mem hC
  refine ⟨q ⟨y₀, hy₀⟩, hqc _, tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩⟩
  · rw [hqc]
    exact ((hF.tendsto x).comp tendsto_comap).congr
      fun y => (g.collapsePoint_liftH h hcone hS t ξ y).symm
  · filter_upwards [hC] with y hy
    rw [hloc.apply_eq_of_preconnectedSpace ⟨y₀, hy₀⟩ ⟨y, hy⟩]
    exact hq ⟨y, hy⟩

/-- The ideal point that a lift gives to a point over a cone point. -/
def idealAt (t : τ) (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : stdSimplex ℝ (Fin 4)) (hx : x ∉ g.offCones h t) : P :=
  (g.exists_tendsto_liftH h hcone hS t ξ x hx).choose

lemma cone_idealAt (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : stdSimplex ℝ (Fin 4)) (hx : x ∉ g.offCones h t) :
    cone (g.idealAt h hcone hS t ξ x hx) = h (Quot.mk g.Glued ⟨t, x⟩) :=
  (g.exists_tendsto_liftH h hcone hS t ξ x hx).choose_spec.1

lemma tendsto_liftH (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : stdSimplex ℝ (Fin 4)) (hx : x ∉ g.offCones h t) :
    Tendsto (g.liftH h hcone hS t ξ) (g.punctured h t x)
      (deepFilter S j cone (g.idealAt h hcone hS t ξ x hx)) :=
  (g.exists_tendsto_liftH h hcone hS t ξ x hx).choose_spec.2

lemma eventually_mem_ball (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : stdSimplex ℝ (Fin 4)) (hx : x ∉ g.offCones h t) :
    ∀ᶠ y in g.punctured h t x,
      g.liftH h hcone hS t ξ y ∈ S.ball (g.idealAt h hcone hS t ξ x hx) :=
  g.tendsto_liftH h hcone hS t ξ x hx (mem_inf_of_right (mem_principal_self _))

open scoped Classical in
/-- A lift extended by the ideal points. -/
def cellFun (t : τ) (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : stdSimplex ℝ (Fin 4)) : S.Hat :=
  if hx : x ∈ g.offCones h t then S.incl (g.liftH h hcone hS t ξ ⟨x, hx⟩)
  else S.ideal (g.idealAt h hcone hS t ξ x hx)

lemma cellFun_of_mem {t : τ} {ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))}
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ g.offCones h t) :
    g.cellFun h hcone hS t ξ x = S.incl (g.liftH h hcone hS t ξ ⟨x, hx⟩) :=
  dif_pos hx

lemma cellFun_of_notMem {t : τ}
    {ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))}
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∉ g.offCones h t) :
    g.cellFun h hcone hS t ξ x = S.ideal (g.idealAt h hcone hS t ξ x hx) :=
  dif_neg hx

lemma continuous_cellFun (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) :
    Continuous (g.cellFun h hcone hS t ξ) := by
  classical
  have hopen : IsOpen (g.offCones h t) := (g.isOpen_compl_conePoints h hcone).preimage
    (h.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk))
  refine continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 fun x (hxU : _ ∈ U) => ?_
  by_cases hx : x ∈ g.offCones h t
  · rw [g.cellFun_of_mem h hcone hS hx] at hxU
    filter_upwards [(hopen.isOpenEmbedding_subtypeVal.isOpenMap _
      ((hU.1).preimage (g.liftH h hcone hS t ξ).continuous)).mem_nhds
        ⟨⟨x, hx⟩, hxU, rfl⟩]
    rintro _ ⟨y, hy, rfl⟩
    show g.cellFun h hcone hS t ξ y ∈ U
    rw [g.cellFun_of_mem h hcone hS y.2]
    exact hy
  · rw [g.cellFun_of_notMem h hcone hS hx] at hxU
    obtain ⟨W, hW, hWU⟩ := mem_comap.1
      (g.tendsto_liftH h hcone hS t ξ x hx (hS.deep_le_nhd _ (hU.2 _ hxU)))
    filter_upwards [hW, Metric.ball_mem_nhds x (show (0 : ℝ) < 1 / 2 by norm_num)] with y hyW hyx
    show g.cellFun h hcone hS t ξ y ∈ U
    by_cases hy : y ∈ g.offCones h t
    · rw [g.cellFun_of_mem h hcone hS hy]
      exact hWU (show (⟨y, hy⟩ : ↥(g.offCones h t)).1 ∈ W from hyW)
    · obtain rfl : y = x := by
        obtain ⟨i, hi⟩ := not_forall_not.1 fun hh => hx (g.mem_offCones h hcone hh)
        obtain ⟨k, hk⟩ := not_forall_not.1 fun hh => hy (g.mem_offCones h hcone hh)
        have hd := lt_of_le_of_lt (dist_le_pi_dist y.1 x.1 k) hyx
        rw [Real.dist_eq, show y.1 k = 1 from hk] at hd
        have hik : i = k := by
          by_contra hne
          rw [show x.1 k = 0 from coord_eq_zero_of_eq_one hi (Ne.symm hne)] at hd
          norm_num at hd
        subst hik
        refine Subtype.ext (funext fun c => ?_)
        rcases eq_or_ne c i with rfl | hc
        · exact hk.trans hi.symm
        · exact (coord_eq_zero_of_eq_one hk hc).trans (coord_eq_zero_of_eq_one hi hc).symm
      rw [g.cellFun_of_notMem h hcone hS hy]
      exact hxU

/-- The simplex of the completed space of a lifted tetrahedron. -/
def coverCell (t : τ) (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) :
    C(SingularSubdivision.Splx 3, S.Hat) :=
  ⟨g.cellFun h hcone hS t ξ, g.continuous_cellFun h hcone hS t ξ⟩

/-- A point with two nonzero coordinates is not ideal. -/
lemma coverCell_mem_range_incl (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : stdSimplex ℝ (Fin 4))
    (hx : ∃ a b, a ≠ b ∧ (x : Fin 4 → ℝ) a ≠ 0 ∧ (x : Fin 4 → ℝ) b ≠ 0) :
    g.coverCell h hcone hS t ξ x ∈ range S.incl := by
  obtain ⟨a, b, hab, ha, hb⟩ := hx
  refine ⟨_, (g.cellFun_of_mem h hcone hS (g.mem_offCones h hcone fun i hi => ?_)).symm⟩
  rcases eq_or_ne a i with rfl | hne
  · exact hb (coord_eq_zero_of_eq_one hi hab.symm)
  · exact ha (coord_eq_zero_of_eq_one hi hne)

/-- Over the collapsed manifold a cell is the tetrahedron. -/
lemma elim_coverCell (t : τ) (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : stdSimplex ℝ (Fin 4)) :
    Sum.elim (collapsePoint j) cone (g.coverCell h hcone hS t ξ x) =
      h (Quot.mk g.Glued ⟨t, x⟩) := by
  show Sum.elim _ _ (g.cellFun h hcone hS t ξ x) = _
  by_cases hx : x ∈ g.offCones h t
  · rw [g.cellFun_of_mem h hcone hS hx]
    exact g.collapsePoint_liftH h hcone hS t ξ ⟨x, hx⟩
  · rw [g.cellFun_of_notMem h hcone hS hx]
    exact g.cone_idealAt h hcone hS t ξ x hx

/-- A translate of a cell is the cell of the translated class. -/
theorem coverCell_smul (p : FundamentalGroup M x₀) (t : τ)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)))
    (x : stdSimplex ℝ (Fin 4)) :
    g.coverCell h hcone hS t ((FundamentalGroup.toPath p⁻¹).trans ξ) x =
      p • g.coverCell h hcone hS t ξ x := by
  show g.cellFun h hcone hS t _ x = p • g.cellFun h hcone hS t ξ x
  by_cases hx : x ∈ g.offCones h t
  · rw [g.cellFun_of_mem h hcone hS hx, g.cellFun_of_mem h hcone hS hx, ← smul_liftH]
    rfl
  · rw [g.cellFun_of_notMem h hcone hS hx, g.cellFun_of_notMem h hcone hS hx]
    refine congrArg Sum.inr ?_
    have := g.neBot_punctured h hcone t x
    obtain ⟨y, hy, hy'⟩ := ((g.eventually_mem_ball h hcone hS t _ x hx).and
      (g.eventually_mem_ball h hcone hS t ξ x hx)).exists
    refine S.eq_of_mem hy ?_
    rw [← g.smul_liftH h hcone hS p t ξ y]
    exact (S.smul_mem_ball p _ _).2 hy'

/-- The cells agree across a face when the classes differ by the crossing. -/
theorem coverCell_acrossPoint (f : τ × Fin 4)
    (ξ : Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre f.1)))
    (x : stdSimplex ℝ (Fin 4)) (hx : (x : Fin 4 → ℝ) f.2 = 0) :
    g.coverCell h hcone hS (g.partner f).1
        (ξ.trans (Path.Homotopic.Quotient.mk
          ((g.crossing f).map (g.complementMap h hcone).continuous)))
        (g.acrossPoint f x) =
      g.coverCell h hcone hS f.1 ξ x := by
  have key : ∀ (y : stdSimplex ℝ (Fin 4)) (hy : (y : Fin 4 → ℝ) f.2 = 0)
      (hm : y ∈ g.offCones h f.1),
      g.liftH h hcone hS (g.partner f).1 (ξ.trans (Path.Homotopic.Quotient.mk
          ((g.crossing f).map (g.complementMap h hcone).continuous)))
          ⟨g.acrossPoint f y, g.acrossPoint_mem_offCones h hy hm⟩ =
        g.liftH h hcone hS f.1 ξ ⟨y, hm⟩ := fun y hy hm => hS.isEmbedding.injective (by
    rw [g.j_liftH h hcone hS, g.j_liftH h hcone hS, g.liftCell_crossing h hcone f ξ y hy hm])
  show g.cellFun h hcone hS _ _ _ = g.cellFun h hcone hS _ _ _
  by_cases hm : x ∈ g.offCones h f.1
  · rw [g.cellFun_of_mem h hcone hS hm,
      g.cellFun_of_mem h hcone hS (g.acrossPoint_mem_offCones h hx hm), key x hx hm]
  · have hm' : g.acrossPoint f x ∉ g.offCones h (g.partner f).1 := fun hh => hm (by
      show h _ ∉ _
      rw [g.mk_acrossPoint hx]
      exact hh)
    rw [g.cellFun_of_notMem h hcone hS hm, g.cellFun_of_notMem h hcone hS hm']
    refine congrArg S.ideal ?_
    let y : {s : I // 0 < s} → stdSimplex ℝ (Fin 4) := fun s => segPoint x (towardsFace f.2 1) s.1
    have hy : ∀ s, y s ∈ g.offCones h f.1 := fun s =>
      g.segPoint_mem_offCones h hcone x (towardsFace_ne_one _ _) s.2
    have hyf : ∀ s, (y s : Fin 4 → ℝ) f.2 = 0 := fun s => by
      show (1 - (s.1 : ℝ)) * x.1 f.2 +
        (s.1 : ℝ) * ((1 - ((1 : I) : ℝ)) / 4 + if f.2 = f.2 then (0 : ℝ) else _) = 0
      rw [show x.1 f.2 = 0 from hx]
      simp
    let L : Filter {s : I // 0 < s} := comap Subtype.val (𝓝 0)
    have : L.NeBot := comap_neBot fun W hW => by
      obtain ⟨s, hs, hs0⟩ :=
        ((nhdsGT_neBot_of_exists_gt (a := (0 : I)) ⟨1, zero_lt_one⟩).nonempty_of_mem
          (inter_mem (mem_nhdsWithin_of_mem_nhds hW) self_mem_nhdsWithin))
      exact ⟨⟨s, hs0⟩, hs⟩
    have hlim : Tendsto y L (𝓝 x) := by
      have e : segPoint x (towardsFace f.2 1) 0 = x := Subtype.ext (by simp [segPoint])
      exact ((continuous_segPoint x (towardsFace f.2 1)).tendsto' 0 x e).comp tendsto_comap
    have h1 : Tendsto (fun s => (⟨y s, hy s⟩ : ↥(g.offCones h f.1))) L
        (g.punctured h f.1 x) := tendsto_comap_iff.2 hlim
    have h2 : Tendsto (fun s => (⟨g.acrossPoint f (y s),
        g.acrossPoint_mem_offCones h (hyf s) (hy s)⟩ : ↥(g.offCones h (g.partner f).1))) L
        (g.punctured h (g.partner f).1 (g.acrossPoint f x)) :=
      tendsto_comap_iff.2 (((g.continuous_acrossPoint f).tendsto x).comp hlim)
    obtain ⟨s, hs, hs'⟩ := ((h1.eventually (g.eventually_mem_ball h hcone hS f.1 ξ x hm)).and
      (h2.eventually (g.eventually_mem_ball h hcone hS _ _ _ hm'))).exists
    rw [key (y s) (hyf s) (hy s)] at hs'
    exact S.eq_of_mem hs' hs

omit hS [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] in
/-- An element compares chosen classes across a face. -/
theorem exists_translation
    (ξ : ∀ t, Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) (f : τ × Fin 4) :
    ∃ p : FundamentalGroup M x₀, ξ (g.partner f).1 = (FundamentalGroup.toPath p⁻¹).trans
      ((ξ f.1).trans (Path.Homotopic.Quotient.mk
        ((g.crossing f).map (g.complementMap h hcone).continuous))) := by
  set η := (ξ f.1).trans (Path.Homotopic.Quotient.mk
    ((g.crossing f).map (g.complementMap h hcone).continuous))
  refine ⟨(FundamentalGroup.fromPath ((ξ (g.partner f).1).trans η.symm))⁻¹, ?_⟩
  rw [inv_inv]
  show ξ (g.partner f).1 = ((ξ (g.partner f).1).trans η.symm).trans η
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

omit hcone hS [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] in
/-- In an ordered gluing the labels of a face correspond in order. -/
theorem vertexMap_succAbove (hord : g.IsOrdered) (f : τ × Fin 4) :
    g.vertexMap f ∘ f.2.succAbove = (g.partner f).2.succAbove := by
  have h1 : StrictMono (g.vertexMap f ∘ f.2.succAbove) := fun a b hab =>
    hord f _ _ (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) (Fin.strictMono_succAbove _ hab)
  refine (h1.range_inj (Fin.strictMono_succAbove _)).1 ?_
  rw [range_comp, Fin.range_succAbove, image_compl_eq (g.vertexMap f).bijective, image_singleton,
    g.vertexMap_self, Fin.range_succAbove]

omit hcone hS [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] in
/-- The face of a tetrahedron is carried to the face of its partner. -/
theorem acrossPoint_face (hord : g.IsOrdered) (f : τ × Fin 4)
    (u : SingularSubdivision.Splx 2) :
    g.acrossPoint f (SingularSubdivision.face 2 f.2 u) =
      SingularSubdivision.face 2 (g.partner f).2 u := by
  refine Subtype.ext (funext fun c => ?_)
  show stdSimplex.map f.2.succAbove u ((g.vertexMap f).symm c) =
    stdSimplex.map (g.partner f).2.succAbove u c
  rcases Fin.eq_self_or_eq_succAbove (g.partner f).2 c with rfl | ⟨a, rfl⟩
  · rw [← g.vertexMap_self, Equiv.symm_apply_apply, stdSimplex.map_coe, stdSimplex.map_coe,
      g.vertexMap_self, FunOnFinite.linearMap_apply_apply, FunOnFinite.linearMap_apply_apply]
    simp [Fin.succAbove_ne]
  · have e := congrFun (g.vertexMap_succAbove hord f) a
    rw [show (g.vertexMap f).symm ((g.partner f).2.succAbove a) = f.2.succAbove a from
      (Equiv.symm_apply_eq _).2 e.symm, stdSimplex.map_coe, stdSimplex.map_coe,
      FunOnFinite.linearMap_apply_apply, FunOnFinite.linearMap_apply_apply]
    simp

/-- **Paired faces of cells differ by the comparing element.** -/
theorem smul_cell_face [ContinuousConstSMul (FundamentalGroup M x₀) H] (hord : g.IsOrdered)
    (ξ : ∀ t, Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) (f : τ × Fin 4)
    (p : FundamentalGroup M x₀)
    (hp : ξ (g.partner f).1 = (FundamentalGroup.toPath p⁻¹).trans
      ((ξ f.1).trans (Path.Homotopic.Quotient.mk
        ((g.crossing f).map (g.complementMap h hcone).continuous)))) :
    p • (g.coverCell h hcone hS f.1 (ξ f.1)).comp (SingularSubdivision.face 2 f.2) =
      (g.coverCell h hcone hS (g.partner f).1 (ξ (g.partner f).1)).comp
        (SingularSubdivision.face 2 (g.partner f).2) := by
  refine ContinuousMap.ext fun u => ?_
  show p • g.coverCell h hcone hS f.1 (ξ f.1) _ =
    g.coverCell h hcone hS (g.partner f).1 (ξ (g.partner f).1) _
  rw [hp, g.coverCell_smul h hcone hS p, ← g.acrossPoint_face hord f u,
    g.coverCell_acrossPoint h hcone hS]
  show stdSimplex.map f.2.succAbove u f.2 = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_ne]

end TetrahedralGluing

end
