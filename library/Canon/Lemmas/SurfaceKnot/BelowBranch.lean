/-
The lines below the branch points of a projection.
-/
import Canon.Lemmas.SurfaceKnot.Fibres
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product

/-!
# The lines below the branch points

The vertical half-lines below the branch points are where the complement of a surface is seen
through no transverse sheets.  They have codimension three: when the branch points are finitely
many, each of their points has arbitrarily small neighbourhoods whose part off the lines is a
punctured ball times an interval, hence simply connected.

## Main results

* `SurfaceKnot.Family.belowBranch`: the half-lines, in the complement of the surface;
* `SurfaceKnot.Family.isClosed_belowBranch`: they form a closed subset;
* `SurfaceKnot.Family.exists_nhds_belowBranch`: the small neighbourhoods.
-/

noncomputable section

open Set Filter Topology Metric

namespace SurfaceKnot

/-- Four-space as the product of three-space and the line. -/
def splitHeight : E4 ≃ₜ E3 × ℝ where
  toFun y := (proj y, lastCoord y)
  invFun p := lift p.1 p.2
  left_inv := lift_proj_lastCoord
  right_inv p := Prod.ext (proj_lift p.1 p.2) (lastCoord_lift p.1 p.2)
  continuous_toFun := proj.continuous.prodMk lastCoord.continuous
  continuous_invFun := continuous_lift

/-- A ball of three-space without its centre is simply connected. -/
theorem simplyConnectedSpace_ball_diff_center (p : E3) {r : ℝ} (hr : 0 < r) :
    SimplyConnectedSpace ↥(ball p r \ {p}) := by
  have hsphere : SimplyConnectedSpace (sphere (0 : E3) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hIoi : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
  have hprod : SimplyConnectedSpace (sphere (0 : E3) 1 × Ioi (0 : ℝ)) := SimplyConnectedSpace.prod
  have hne : SimplyConnectedSpace ({0}ᶜ : Set E3) :=
    (homeomorphUnitSphereProd E3).toHomotopyEquiv.simplyConnectedSpace
  let u := OpenPartialHomeomorph.univBall p r
  have hsrc : u.source = univ := OpenPartialHomeomorph.univBall_source p r
  have htgt : u.target = ball p r := OpenPartialHomeomorph.univBall_target p hr
  have h0 : u 0 = p := OpenPartialHomeomorph.univBall_apply_zero p r
  have hs : ∀ x, x ∈ u.source := fun x => by rw [hsrc]; trivial
  have ht : ∀ x ∈ ball p r, x ∈ u.target := fun x hx => by rw [htgt]; exact hx
  have hu : ∀ x, u x ∈ ball p r := fun x => htgt ▸ u.map_source (hs x)
  let f : ↥(ball p r \ {p}) ≃ₜ ({0}ᶜ : Set E3) :=
    { toFun := fun x => ⟨u.symm x, fun h => x.2.2 (by
        show (x : E3) = p
        rw [← u.right_inv (ht _ x.2.1), show u.symm x = 0 from h, h0])⟩
      invFun := fun x => ⟨u x, hu _, fun h => x.2 (by
        show (x : E3) = 0
        rw [← u.left_inv (hs (x : E3)), show u x = p from h, ← h0, u.left_inv (hs 0)])⟩
      left_inv := fun x => Subtype.ext (u.right_inv (ht _ x.2.1))
      right_inv := fun x => Subtype.ext (u.left_inv (hs _))
      continuous_toFun := (u.continuousOn_symm.comp_continuous continuous_subtype_val
        fun x => ht _ x.2.1).subtype_mk _
      continuous_invFun := (u.continuousOn.comp_continuous continuous_subtype_val
        fun _ => hs _).subtype_mk _ }
  exact f.toHomotopyEquiv.simplyConnectedSpace

/-- A product set in a subset of four-space, split into its factors. -/
def subtypeSplit {U : Set E4} {S : Set E3} {T : Set ℝ}
    (h : ∀ q ∈ S ×ˢ T, splitHeight.symm q ∈ U) :
    ↥(Subtype.val ⁻¹' (splitHeight ⁻¹' S ×ˢ T) : Set ↥U) ≃ₜ ↥S × ↥T where
  toFun z := (⟨(splitHeight z.1.1).1, z.2.1⟩, ⟨(splitHeight z.1.1).2, z.2.2⟩)
  invFun q := ⟨⟨splitHeight.symm (q.1.1, q.2.1), h _ ⟨q.1.2, q.2.2⟩⟩, by
    simp [Set.mem_prod, q.1.2, q.2.2]⟩
  left_inv z := Subtype.ext (Subtype.ext (splitHeight.symm_apply_apply z.1.1))
  right_inv q := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
  continuous_toFun :=
    ((continuous_fst.comp (splitHeight.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).prodMk
      ((continuous_snd.comp (splitHeight.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _)
  continuous_invFun := ((splitHeight.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} (e : Family A) (t : ℝ)

/-- The points of the complement that lie vertically below a branch point. -/
def belowBranch : Set ↥(e.surface t)ᶜ :=
  {y | ∃ b, ¬ e.IsImmersedAt t b ∧ proj y.1 = e.shadow t b ∧ lastCoord y.1 < e.level t b}

variable {e t}

/-- With finitely many branch points the lines below them form a closed set. -/
theorem isClosed_belowBranch (hfin : {b | ¬ e.IsImmersedAt t b}.Finite) :
    IsClosed (e.belowBranch t) := by
  have : e.belowBranch t = ⋃ b ∈ {b | ¬ e.IsImmersedAt t b},
      {y : ↥(e.surface t)ᶜ | proj y.1 = e.shadow t b ∧ lastCoord y.1 ≤ e.level t b} := by
    ext y
    simp only [belowBranch, mem_iUnion, exists_prop]
    refine exists_congr fun b => and_congr_right fun _ => and_congr_right fun hp => ?_
    refine ⟨le_of_lt, fun hle => hle.lt_of_ne fun heq => y.2 ⟨b, ?_⟩⟩
    exact (eq_of_proj_lastCoord hp heq).symm
  rw [this]
  exact hfin.isClosed_biUnion fun b _ =>
    (isClosed_eq (proj.continuous.comp continuous_subtype_val) continuous_const).inter
      (isClosed_le (lastCoord.continuous.comp continuous_subtype_val) continuous_const)

/-- A point below a branch point has arbitrarily small neighbourhoods that are simply connected
off the lines below the branch points. -/
theorem exists_nhds_belowBranch [CompactSpace M] (hfin : {b | ¬ e.IsImmersedAt t b}.Finite)
    {y : ↥(e.surface t)ᶜ} (hy : y ∈ e.belowBranch t) {N : Set ↥(e.surface t)ᶜ} (hN : N ∈ 𝓝 y) :
    ∃ W : Set ↥(e.surface t)ᶜ, W ⊆ N ∧ IsOpen W ∧ y ∈ W ∧
      SimplyConnectedSpace ↥(W \ e.belowBranch t) ∧
        LocallyPathConnectedSpace ↥(W \ e.belowBranch t) := by
  obtain ⟨b, hb, hbp, hbh⟩ := hy
  obtain ⟨O, hO, hON⟩ := mem_nhds_subtype _ y N |>.1 hN
  have hopen : O ∩ (e.surface t)ᶜ ∈ 𝓝 y.1 :=
    inter_mem hO (isClosed_surface.isOpen_compl.mem_nhds y.2)
  -- a box round the point that meets no other line and stays below the branch point
  have hother : IsClosed (e.shadow t '' {c | ¬ e.IsImmersedAt t c} \ {proj y.1}) :=
    ((hfin.image _).sdiff).isClosed
  have hbox : ∀ᶠ q in 𝓝 (proj y.1, lastCoord y.1),
      splitHeight.symm q ∈ O ∩ (e.surface t)ᶜ ∧
        q.1 ∉ e.shadow t '' {c | ¬ e.IsImmersedAt t c} \ {proj y.1} ∧ q.2 < e.level t b := by
    refine (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · exact splitHeight.symm.continuous.continuousAt.preimage_mem_nhds (by
        rw [show splitHeight.symm (proj y.1, lastCoord y.1) = y.1 from lift_proj_lastCoord y.1]
        exact hopen)
    · exact continuous_fst.continuousAt.preimage_mem_nhds
        (hother.isOpen_compl.mem_nhds fun h => h.2 (mem_singleton _))
    · exact continuous_snd.continuousAt.eventually_lt continuousAt_const hbh
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hbox
  let B : Set E4 := splitHeight ⁻¹' (ball (proj y.1) r ×ˢ ball (lastCoord y.1) r)
  have hB : ∀ z ∈ B, z ∈ O ∧ z ∉ e.surface t ∧
      proj z ∉ e.shadow t '' {c | ¬ e.IsImmersedAt t c} \ {proj y.1} ∧
        lastCoord z < e.level t b := by
    intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hball (splitHeight z) (by
      rw [← ball_prod_same]; exact hz)
    rw [Homeomorph.symm_apply_apply] at h1 h2
    exact ⟨h1, h2, h3, h4⟩
  have hline : ∀ z : ↥(e.surface t)ᶜ, z.1 ∈ B → (z ∈ e.belowBranch t ↔ proj z.1 = proj y.1) := by
    intro z hz
    refine ⟨fun ⟨c, hc, hcp, _⟩ => ?_, fun h => ⟨b, hb, h.trans hbp, (hB z hz).2.2.2⟩⟩
    by_contra hne
    exact (hB z hz).2.2.1 ⟨⟨c, hc, hcp.symm⟩, hne⟩
  have hmem : ∀ x h, x ∈ ball (proj y.1) r → h ∈ ball (lastCoord y.1) r → lift x h ∈ B :=
    fun x h hx hh => by
      show splitHeight (splitHeight.symm (x, h)) ∈ ball (proj y.1) r ×ˢ ball (lastCoord y.1) r
      rw [Homeomorph.apply_symm_apply]
      exact ⟨hx, hh⟩
  refine ⟨Subtype.val ⁻¹' B, fun z hz => hON (hB z.1 hz).1,
    ((isOpen_ball.prod isOpen_ball).preimage splitHeight.continuous).preimage
      continuous_subtype_val, ?_, ?_, ?_⟩
  · exact ⟨mem_ball_self hr, mem_ball_self hr⟩
  · have heq : Subtype.val ⁻¹' B \ e.belowBranch t =
        Subtype.val ⁻¹' (splitHeight ⁻¹'
          ((ball (proj y.1) r \ {proj y.1}) ×ˢ ball (lastCoord y.1) r)) := by
      ext z
      exact ⟨fun h => ⟨⟨h.1.1, fun h' => h.2 ((hline z h.1).2 h')⟩, h.1.2⟩,
        fun h => ⟨⟨h.1.1, h.2⟩, fun h' => h.1.2 ((hline z ⟨h.1.1, h.2⟩).1 h')⟩⟩
    let f : ↥(Subtype.val ⁻¹' B \ e.belowBranch t) ≃ₜ
        ↥(ball (proj y.1) r \ {proj y.1}) × ↥(ball (lastCoord y.1) r) :=
      (Homeomorph.setCongr heq).trans (subtypeSplit fun q hq =>
        (hB _ (hmem q.1 q.2 hq.1.1 hq.2)).2.1)
    have h1 := simplyConnectedSpace_ball_diff_center (proj y.1) hr
    have h2 : ContractibleSpace ↥(ball (lastCoord y.1) r) :=
      (convex_ball _ _).contractibleSpace ⟨_, mem_ball_self hr⟩
    have h3 : SimplyConnectedSpace
        (↥(ball (proj y.1) r \ {proj y.1}) × ↥(ball (lastCoord y.1) r)) := SimplyConnectedSpace.prod
    exact f.toHomotopyEquiv.simplyConnectedSpace
  · have hc : LocallyPathConnectedSpace ↥(e.surface t)ᶜ :=
      isClosed_surface.isOpen_compl.locallyPathConnectedSpace
    exact ((((isOpen_ball.prod isOpen_ball).preimage splitHeight.continuous).preimage
      continuous_subtype_val).sdiff (isClosed_belowBranch hfin)).locallyPathConnectedSpace

end Family

end SurfaceKnot
