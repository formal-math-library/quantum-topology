/-
Ribbon diagrams over a surface given by normals, as diagrams given by vectors in the bands.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.BandedGraph
import Canon.Lemmas.RibbonGraph.Surface.EndCollar

/-!
# The diagram given by the vectors in the bands

A `RibbonGraphB.SurfaceDiagram` with changes of parameters of its coupons and vectors in its bands,
as in `Links5.SurfaceSkein.IsBanded`, gives a `Canon.SkeinDiagram`: its annuli are the circles, its
other ribbons the arcs, both run in their directions.

## Main definitions and results

* `Links5.SurfaceSkein.IsBanded.diagram`: the diagram given by the vectors in the bands.
* `Links5.SurfaceSkein.IsBanded.isDrawnFrom_diagram`: it is drawn from the one given by normals.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Function
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram)
open Canon.Skein (RibbonPicture RibbonPoint)
open FurtherNotions.CouponTurn (forgetParameters_eq_iff isSameCoupon_iff)
open RibbonGraphB (SurfaceDiagram IsOrientedAtlas det3 dirParam level outward shear spaceDeriv
  unitSquare)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}
  {S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y)}
  {g : Fin S.graph.coupons → ℝ × ℝ → ℝ} {w : Fin S.graph.ribbons → ℝ → (ℝ × ℝ) × ℝ}

variable (S w) in
/-- A point of a ribbon with the vector in the band, a vector in the direction of the ribbon and
the colour. -/
def bandPoint (r : Fin S.graph.ribbons) (s a : ℝ) :
    RibbonPoint C (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ) :=
  (⟨S.strand r s, w r s⟩, ⟨S.strand r s,
    triple.symm ((a * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1)⟩,
    S.colouring.ribbon r)

variable (S w) in
/-- A point of a ribbon run in its direction, with what it carries. -/
theorem mk_directedBand (r : Fin S.graph.ribbons) {J : Set ℝ} {t : ℝ}
    (hJ : UniqueMDiffWithinAt 𝓘(ℝ) J t) (a : ℝ) :
    ((directedBand S w r t, ⟨(directedBand S w r t).proj,
      a • (mfderivWithin 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (fun u => (directedBand S w r u).proj) J t
        (1 : ℝ) : (ℝ × ℝ) × ℝ)⟩, S.colouring.ribbon r) :
          RibbonPoint C (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)) =
      bandPoint S w r (dirParam (S.graph.dir r) t) a := by
  refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (triple.injective ?_))) rfl)
  refine (map_smul triple a _).trans
    ((congrArg (a • ·) (triple_velocity_directedBand S w r hJ)).trans ?_)
  exact (smul_smul a _ _).trans (triple.apply_symm_apply _).symm

/-- What holds for a ribbon near its ends at the bottom or at the top holds wherever it comes close
to the height of that boundary. -/
theorem eventually_forall_of_ends (top : Bool) {r : Fin S.graph.ribbons} {P : ℝ → Prop}
    (hP : ∀ e, S.graph.IsFree (r, e) → (S.strand r (level e)).2 = level top →
      ∀ᶠ s in 𝓝[Icc 0 1] level e, P s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, |(S.strand r s).2 - level top| ≤ δ → P s := by
  set O : Set ℝ := {s | ∀ᶠ y in 𝓝 s, y ∈ Icc (0 : ℝ) 1 → P y}
  have hcont : Continuous fun s => |(S.strand r s).2 - level top| :=
    ((S.strand_contMDiff r).2.continuous.sub continuous_const).abs
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1 \ O, 0 < |(S.strand r s).2 - level top| := by
    rintro s ⟨hs, hsO⟩
    refine abs_pos.2 (sub_ne_zero.2 fun h => hsO ?_)
    by_cases hfree : ∀ e, S.graph.IsFree (r, e) → s ≠ level e
    · exact absurd (h ▸ (S.strand_mem r s hs hfree).2) (RibbonGraphB.level_notMem_openUnit top)
    · push Not at hfree
      obtain ⟨e, he, rfl⟩ := hfree
      exact eventually_nhdsWithin_iff.1 (hP e he h)
  obtain ⟨δ₀, hδ₀, hle⟩ := (isCompact_Icc.diff isOpen_setOfPred_eventually_nhds).exists_forall_le'
    hcont.continuousOn hpos
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ₀)] with δ hδ s hs hsδ
  by_contra hcon
  exact absurd (hle s ⟨hs, fun hsO => hcon (hsO.self_of_nhds hs)⟩) (by linarith)

/-- A point of the vertical ribbon over a point of an object, with what it carries. -/
def columnPoint (Z : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M) (i : Fin Z.size) (t a : ℝ) :
    RibbonPoint C (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ) :=
  (⟨((Z.point i).proj, t), ((Z.point i).2, (0 : ℝ))⟩,
    ⟨((Z.point i).proj, t), ((0 : ℝ × ℝ), if Z.upward i then a else -a)⟩, Z.colour i)

/-- Where a ribbon is vertical over a point of an object, with its framing vector in the band, it
is the vertical ribbon over that point. -/
theorem exists_bandPoint_iff {Z : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M} {r : Fin S.graph.ribbons} {s : ℝ}
    {i : Fin Z.size} (hv : S.IsVerticalOver r s (framedPoint Z i))
    (hw : w r s = ((Z.point i).2, 0)) (d : RibbonPoint C (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ)) :
    (∃ a > 0, d = bandPoint S w r s a) ↔
      ∃ a > 0, d = columnPoint Z i (S.strand r s).2 a := by
  obtain ⟨hcol, hp, -, hvel, hpos⟩ := hv
  have key : ∀ a, bandPoint S w r s a = columnPoint Z i (S.strand r s).2
      (a * (outward (S.graph.dir r) * outward (Z.upward i) * S.speed r s)) := fun a => by
    refine Prod.ext (Bundle.TotalSpace.ext (Prod.ext hp rfl) (heq_of_eq hw))
      (Prod.ext (Bundle.TotalSpace.ext (Prod.ext hp rfl) (heq_of_eq ?_)) hcol)
    refine triple.injective ((triple.apply_symm_apply _).trans ?_)
    rw [hvel]
    refine Prod.ext (mul_zero _) (Prod.ext (mul_zero _) ?_)
    show a * outward (S.graph.dir r) * S.speed r s = if Z.upward i then _ else _
    cases Z.upward i <;> simp [outward]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, mul_pos ha hpos, key a⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a / _, div_pos ha hpos, (Eq.trans (key _) ?_).symm⟩
    exact congrArg _ (div_mul_cancel₀ a hpos.ne')

variable (w) in
/-- **A diagram near its bottom or its top, with the vectors in its bands.** When these are the
framing vectors of the points of an object near the ends there, the points of the ribbons are those
of the vertical ribbons over that object. -/
theorem eventually_exists_bandPoint_iff {Z : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M} {top : Bool}
    (hZ : (if top then boundaryOf Y else boundaryOf X) = boundaryOf Z)
    (hend : ∀ b, S.graph.IsFree b → ∀ i,
      S.strand b.1 (level b.2) = ((Z.point i).proj, level top) →
        ∀ᶠ s in 𝓝[Icc 0 1] level b.2, w b.1 s = ((Z.point i).2, 0)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ d : RibbonPoint C (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ),
      |d.framed.proj.2 - level top| ≤ δ →
        ((∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > 0, d = bandPoint S w r s a) ↔
          ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a > 0, d = columnPoint Z i t a) := by
  have hall := Filter.eventually_all.2 fun r => eventually_forall_of_ends (S := S) top (r := r)
    (P := fun s => ∃ i, S.IsVerticalOver r s (framedPoint Z i) ∧ w r s = ((Z.point i).2, 0))
    fun e he hl => by
      obtain ⟨top', a, ha, h1, h2, h3⟩ := S.free_end (r, e) he
      obtain rfl := RibbonGraphB.level_injective (hl.symm.trans (congrArg Prod.snd h3.1))
      rw [hZ] at ha
      obtain ⟨i, rfl⟩ := ha
      filter_upwards [RibbonGraphB.SurfaceDiagram.eventually_isVerticalOver h1 h2 h3,
        hend (r, e) he i h3.1] with s hs hs'
      exact ⟨i, hs, hs'⟩
  have hex := Filter.eventually_all.2 fun i => S.eventually_exists_isVerticalOver top
    (a := framedPoint Z i) (by rw [hZ]; exact ⟨i, rfl⟩)
  filter_upwards [hall, hex] with δ h1 h2 d hd
  constructor
  · rintro ⟨r, s, hs, a, ha, rfl⟩
    obtain ⟨i, hv, hw⟩ := h1 r s hs hd
    obtain ⟨b, hb, e⟩ := (exists_bandPoint_iff hv hw _).1 ⟨a, ha, rfl⟩
    exact ⟨i, _, S.snd_mem_Icc_of_mem_support (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)), b, hb, e⟩
  · rintro ⟨i, t, ht, a, ha, rfl⟩
    obtain ⟨r, s, hs, rfl, hv⟩ := h2 i t ht hd
    obtain ⟨i', hv', hw⟩ := h1 r s hs hd
    obtain rfl : i = i' := Z.injective_proj (hv.2.1.symm.trans hv'.2.1)
    obtain ⟨b, hb, e⟩ := (exists_bandPoint_iff hv hw _).2 ⟨a, ha, rfl⟩
    exact ⟨r, s, hs, b, hb, e⟩

namespace IsBanded

/-- The points of the picture of the graph given by the vectors in the bands. -/
theorem ribbons_ofGraph (h : IsBanded S g w) : (RibbonPicture.ofGraph h.graph).ribbons =
    {d | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > 0, d = bandPoint S w r s a} := by
  refine Subset.antisymm ?_ ?_
  · have key : ∀ (r : Fin S.graph.ribbons) (t a : ℝ), 0 < a →
        (S.graph.annular r = true ∨ t ∈ Icc (0 : ℝ) 1) → ∃ s ∈ Icc (0 : ℝ) 1, ∃ b > 0,
          bandPoint S w r (dirParam (S.graph.dir r) t) a = bandPoint S w r s b := by
      intro r t a ha ht
      obtain ⟨k, -, hI, hS, hw, hv⟩ := h.exists_parameter
        (ht.imp_right (RibbonGraphB.dirParam_mem_Icc (d := S.graph.dir r)))
      exact ⟨_, hI, a, ha, by rw [bandPoint, bandPoint, hS, hw, hv]⟩
    rintro _ ⟨i | i, t, ht, a, ha, rfl⟩
    · obtain ⟨s, hs, b, hb, e⟩ := key _ t a ha (.inl (loopIndex S.graph i).2)
      exact ⟨_, s, hs, b, hb, (mk_directedBand S w _ (uniqueMDiffWithinAt_univ 𝓘(ℝ)) a).trans e⟩
    · obtain ⟨s, hs, b, hb, e⟩ := key _ t a ha (.inr ht)
      exact ⟨_, s, hs, b, hb, (mk_directedBand S w _
        (uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt a).trans e⟩
  · rintro _ ⟨r, s, hs, a, ha, rfl⟩
    have hs' := RibbonGraphB.dirParam_mem_Icc (d := S.graph.dir r) hs
    cases hr : S.graph.annular r
    · obtain ⟨i, rfl⟩ : ∃ i, (edgeIndex S.graph i).1 = r :=
        ⟨(edgeIndex S.graph).symm ⟨r, hr⟩, by simp⟩
      refine ⟨Sum.inr i, _, hs', a, ha, Eq.trans ?_ (mk_directedBand S w _
        (uniqueDiffOn_Icc zero_lt_one _ hs').uniqueMDiffWithinAt a).symm⟩
      rw [RibbonGraphB.dirParam_dirParam]
    · obtain ⟨i, rfl⟩ : ∃ i, (loopIndex S.graph i).1 = r :=
        ⟨(loopIndex S.graph).symm ⟨r, hr⟩, by simp⟩
      refine ⟨Sum.inl i, dirParam (S.graph.dir (loopIndex S.graph i).1) s, mem_univ _, a, ha,
        Eq.trans ?_ (mk_directedBand S w _ (uniqueMDiffWithinAt_univ 𝓘(ℝ)) a).symm⟩
      rw [RibbonGraphB.dirParam_dirParam]

/-- The diagram given by the vectors in the bands. -/
def diagram (h : IsBanded S g w) : SkeinDiagram X Y where
  graph := h.graph
  free_end i b e he := by
    obtain ⟨top, a, -, -, -, h3⟩ := S.free_end _ (isFree_of_endpointEquiv he)
    have e' : (S.strand (edgeIndex S.graph i).1
        (dirParam (S.graph.dir (edgeIndex S.graph i).1) ((b : ℕ) : ℝ))).2 = level top := by
      rw [RibbonGraphB.dirParam_end]
      exact congrArg Prod.snd h3.1
    cases top
    exacts [.inl e', .inr e']
  collar := by
    obtain ⟨δ₀, hδ₀, -, -, hplaque⟩ := S.exists_end_collar
    have hX := eventually_exists_bandPoint_iff w (S := S) (top := false) rfl h.bottom
    have hY := eventually_exists_bandPoint_iff w (S := S) (top := true) rfl h.top
    obtain ⟨η, ⟨⟨⟨hX, hY⟩, hη₀⟩, hη2⟩, hη⟩ := (((hX.and hY).and
      (nhdsWithin_le_nhds (eventually_le_nhds hδ₀))).and (nhdsWithin_le_nhds
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).and self_mem_nhdsWithin |>.exists
    have hη0 : 0 < η := hη
    refine ⟨η, hη0, hη2, Prod.ext ?_ ?_⟩
    · show {d ∈ (RibbonPicture.ofGraph h.graph).ribbons | d.framed.proj.2 ∉ Ioo η (1 - η)} =
        {d | ∃ i, ∃ t ∈ Icc 0 η, ∃ a > 0, d = columnPoint X i t a} ∪
          {d | ∃ i, ∃ t ∈ Icc (1 - η) 1, ∃ a > 0, d = columnPoint Y i t a}
      rw [h.ribbons_ofGraph]
      refine Subset.antisymm ?_ ?_
      · rintro d ⟨hd, hη⟩
        have hI : d.framed.proj.2 ∈ Icc (0 : ℝ) 1 := by
          obtain ⟨r, s, hs, a, -, rfl⟩ := hd
          exact S.snd_mem_Icc_of_mem_support (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))
        by_cases hd' : d.framed.proj.2 ≤ η
        · obtain ⟨i, t, ht, a, ha, rfl⟩ :=
            (hX d (by simpa [level, abs_of_nonneg hI.1] using hd')).1 hd
          exact .inl ⟨i, t, ⟨ht.1, hd'⟩, a, ha, rfl⟩
        · have h1 : 1 - η ≤ d.framed.proj.2 := not_lt.1 fun h1 => hη ⟨not_le.1 hd', h1⟩
          obtain ⟨i, t, ht, a, ha, rfl⟩ := (hY d (by
            rw [abs_sub_comm, level, if_pos rfl, abs_of_nonneg (sub_nonneg.2 hI.2)]
            linarith)).1 hd
          exact .inr ⟨i, t, ⟨h1, ht.2⟩, a, ha, rfl⟩
      · rintro _ (⟨i, t, ht, a, ha, rfl⟩ | ⟨i, t, ht, a, ha, rfl⟩)
        · refine ⟨(hX _ ?_).2 ⟨i, t, ⟨ht.1, by linarith [ht.2]⟩, a, ha, rfl⟩,
            fun h' => h'.1.not_ge ht.2⟩
          show |t - level false| ≤ η
          simpa [level, abs_of_nonneg ht.1] using ht.2
        · refine ⟨(hY _ ?_).2 ⟨i, t, ⟨by linarith [ht.1], ht.2⟩, a, ha, rfl⟩,
            fun h' => h'.2.not_ge ht.1⟩
          show |t - level true| ≤ η
          rw [abs_sub_comm, level, if_pos rfl, abs_of_nonneg (sub_nonneg.2 ht.2)]
          linarith [ht.1]
    · refine (eq_empty_of_forall_notMem ?_).trans (union_empty ∅).symm
      rintro _ ⟨⟨c, rfl⟩, p, hp⟩
      have hq := (h.bijOn_shear c).mapsTo ((Icc_prod_eq (0 : ℝ × ℝ) 1).subset p.2)
      have := hplaque _ ⟨c, rfl⟩ ⟨_, hq⟩
      exact hp ⟨hη₀.trans_lt this.1, this.2.trans_le (by linarith)⟩

/-- Direction, vector in the band and normal form positive frames. -/
theorem det3_figure_pos (h : IsBanded S g w) (r : Fin S.graph.ribbons) {s a b : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    0 < det3 ((a * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1) (triple (w r s))
      (b • S.framing r s + c • spaceDeriv (S.strand r) s 1) := by
  have e : det3 ((a * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1) (triple (w r s))
      (b • S.framing r s + c • spaceDeriv (S.strand r) s 1) =
        a * b * det3 (outward (S.graph.dir r) • spaceDeriv (S.strand r) s 1) (triple (w r s))
          (S.framing r s) := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  rw [e]
  exact mul_pos (mul_pos ha hb) (h.det3_pos r s hs)

/-- **The diagram given by the vectors in the bands is drawn from the one given by normals.** -/
theorem isDrawnFrom_diagram (h : IsBanded S g w) : IsDrawnFrom h.diagram S where
  isFigureOf :=
    { exists_ribbon := by
        rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
        exact ⟨bandPoint S w r s a, h.ribbons_ofGraph.superset ⟨r, s, hs, a, ha, rfl⟩, rfl,
          triple.apply_symm_apply _, rfl, h.det3_figure_pos r hs ha hb c⟩
      exists_normal := by
        intro d hd
        obtain ⟨r, s, hs, a, ha, rfl⟩ := h.ribbons_ofGraph.subset hd
        exact ⟨_, ⟨r, s, hs, a, ha, 1, one_pos, 0, rfl⟩, rfl, triple.apply_symm_apply _, rfl,
          h.det3_figure_pos r hs ha one_pos 0⟩
      coupons_eq := by
        have key : ∀ c, RibbonGraphB.IsSameCoupon (unitSquare.domRestrict (S.plaque c))
            fun q : unitSquare => S.plaque c (shear (g c) q) := fun c =>
          RibbonGraphB.Diagram.isSameCoupon_shear (h.shift c).contDiff (h.shift c).side
            (h.shift c).pos _
        refine forgetParameters_eq_iff.2 ⟨rfl, ?_, ?_⟩
        · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
          obtain ⟨ρ, hρ, e⟩ := isSameCoupon_iff.1 (key c).symm
          exact ⟨ρ, hρ, c, Prod.ext e.symm (labelArrow_couponLabel S.colouring c).symm⟩
        · rintro _ ⟨c, rfl⟩
          obtain ⟨ρ, hρ, e⟩ := isSameCoupon_iff.1 (key c)
          exact ⟨ρ, hρ, _, ⟨c, rfl⟩, Prod.ext e.symm (labelArrow_couponLabel S.colouring c)⟩ }
  coupon c := ⟨c, g c, h.shift c, fun _ _ => rfl⟩

end IsBanded

end Links5.SurfaceSkein

end
