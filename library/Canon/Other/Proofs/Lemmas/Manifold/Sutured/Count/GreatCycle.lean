import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.MarkExits
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Maps
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.GoodLevelExists
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.Passage

/-!
# Every label leaves the inner cap

Read through the filling, a level without a low and without a high disc is a good level for the
sphere, and the drawing on the sphere has no great web. An arc of the drawing that does not run
in the inner cap starts at an exit point, so there are at least as many exit points as points of
the knot on the level.

## Main results

* `Canon.ThinPosition.levelCount_le_ncard_core`
* `Canon.Sutured.Piece.levelCount_le_ncard_exitPoints`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.ThinPosition

/-- The points of a knot at a height are no more than those of the core of a tube about it. -/
theorem levelCount_le_ncard_core {K : Knot} {f : Circle × ℂ → SphereThree}
    (hcore : coreCircle f = K.1.sphereImage) {r : ℝ}
    (hfin : {θ : Circle | (f (θ, 0)).1 3 = r}.Finite) :
    levelCount K r ≤ {θ : Circle | (f (θ, 0)).1 3 = r}.ncard := by
  have hmem : ∀ t, ∃ θ, f (θ, 0) = toSphereThree (K.curve t) := fun t => by
    obtain ⟨θ, hθ⟩ : toSphereThree (K.curve t) ∈ coreCircle f := by
      rw [hcore]
      exact ⟨K.curve t, by rw [Knot.image_eq_range]; exact mem_range_self t, rfl⟩
    exact ⟨θ, hθ⟩
  choose θ hθ using hmem
  refine ncard_le_ncard_of_injOn θ (fun t ht => ?_) ?_ hfin
  · show (f (θ t, 0)).1 3 = r
    rw [hθ]
    exact ht.2
  · intro s hs t ht e
    have he := toSphereThree_injective ((hθ s).symm.trans ((congrArg (f ⟨·, 0⟩) e).trans (hθ t)))
    obtain ⟨-, k, hk⟩ := K.1.eq_imp _ _ _ _ he
    have hs₁ := hs.1.1; have hs₂ := hs.1.2; have ht₁ := ht.1.1; have ht₂ := ht.1.2
    have hk₁ : (k : ℝ) < 1 := by linarith
    have hk₂ : (-1 : ℝ) < k := by linarith
    have hk₁' : k < 1 := by exact_mod_cast hk₁
    have hk₂' : -1 < k := by exact_mod_cast hk₂
    obtain rfl : k = 0 := by omega
    simpa using hk.symm

end Canon.ThinPosition

namespace Canon.Sutured.Piece

open PropertyR ThinPosition

variable {K : Knot}

variable {S : SurgerySphere K} {P : Piece SphereThree} {r : ℝ} {inner outer : Set SphereThree}
  {pull : SphereThree → SphereThree} {rim : Circle → Circle → SphereThree}
  {band : Circle × ℝ → SphereThree} {j : ℕ}

/-- **Without a low and without a high disc every label leaves the inner cap.** -/
theorem levelCount_le_ncard_exitPoints (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hcap : P.IsConcentric j band inner outer) (hfill : P.IsFilledBy S r pull rim inner outer)
    (hcore : ∀ θ, tubeHeight S.tube (θ, 0) = r →
      deriv (fun t => tubeHeight S.tube (t, 0)) θ ≠ 0)
    (hpiece : ∀ x : S.domain, S.paramHeight x = r → ¬ IsCriticalPoint (𝓡 2) S.paramHeight x)
    (B : S.Blowup) (hlevel : Canon.IsRegularLevel B.domain fun w => (B.toSphere w).1 3 - r)
    (hlow : ∀ D, ¬ IsLowDisc B.domain (fun w => (B.toSphere w).1 3 - r) D)
    (hhigh : ∀ D, ¬ IsLowDisc B.domain (fun w => r - (B.toSphere w).1 3) D) :
    levelCount K r ≤ (P.exitPoints (fun x => x.1 3) r inner).ncard := by
  classical
  by_cases hmeet : ∃ θ, tubeHeight S.tube (θ, 0) = r
  swap
  · have hempty : {θ : Circle | (S.tube (θ, 0)).1 3 = r} = ∅ := eq_empty_of_forall_notMem
      fun z hz => hmeet ⟨Complex.arg z, by
        show (S.tube (Circle.exp (Complex.arg z), 0)).1 3 = r
        rwa [Circle.exp_arg]⟩
    refine (levelCount_le_ncard_core S.coreCircle_tube (r := r) (by simp [hempty])).trans ?_
    simp [hempty]
  obtain ⟨L, H, ζ, c, hζ, hc, hc0, hc1, hH, hfix, hside⟩ :=
    S.exists_goodLevel B hr hmeet hcore hpiece hlevel hlow hhigh
  have hinj := S.seifert.1.isOpenEmbedding.injective
  have hplanar := S.mem_planar_iff_of_tube (H := ⇑H) hc0 hH hfix
  -- the points of the knot on the level
  have hH0 : ∀ z, H (S.tube (z, 0)) = S.tube (ζ (z, 0), 0) := fun z => by rw [hH, smul_zero]
  have hζinj : Injective fun z => ζ (z, 0) := fun z z' e => by
    have : S.tube (z, 0) = S.tube (z', 0) := H.injective <|
      (hH0 z).trans ((congrArg (fun w => S.tube (w, 0)) e).trans (hH0 z').symm)
    exact congrArg Prod.fst (hinj this)
  have hΘ : {θ : Circle | (S.tube (θ, 0)).1 3 = r} = (fun z => ζ (z, 0)) '' L.points := by
    ext θ
    constructor
    · intro hθ
      obtain ⟨x, hx⟩ : ∃ x, H x = S.tube (θ, 0) := H.surjective _
      by_cases hxr : x ∈ range S.tube
      swap
      · exact absurd ⟨_, ((hfix x hxr).symm.trans hx).symm⟩ hxr
      obtain ⟨⟨z, w⟩, rfl⟩ := hxr
      have he := hinj ((hH z w).symm.trans hx)
      obtain rfl : w = 0 :=
        (smul_eq_zero.1 (congrArg Prod.snd he)).resolve_left (hc0 w).ne'
      refine ⟨z, (L.tube_mem_iff z 0 (by simp)).1 ?_, congrArg Prod.fst he⟩
      rw [hside, hx]
      exact sub_eq_zero.2 hθ
    · rintro ⟨z, hz, rfl⟩
      have := (L.tube_mem_iff z 0 (by simp)).2 hz
      rw [hside, sub_eq_zero] at this
      exact (congrArg (fun x : SphereThree => x.1 3) (hH0 z)).symm.trans this
  have hΘfin : {θ : Circle | (S.tube (θ, 0)).1 3 = r}.Finite :=
    hΘ ▸ (L.points.finite_toSet.image _)
  refine (levelCount_le_ncard_core S.coreCircle_tube hΘfin).trans ?_
  rw [hΘ, ncard_image_of_injective _ hζinj, ncard_coe_finset]
  obtain ⟨u₁, hu₁, hsign₁⟩ := hfill.exists_mark
  have : NeZero S.marks.card := ⟨Finset.card_ne_zero_of_mem hu₁⟩
  have : NeZero L.points.card := ⟨L.points_nonempty.card_ne_zero⟩
  obtain ⟨D⟩ := L.nonempty_drawing
  obtain ⟨push, hpush, hpushinv⟩ := hfill.exists_push
  let φ : SphereThree → SphereThree := fun x => pull (H x)
  have hφc : ContinuousOn φ S.planar :=
    hfill.continuousOn_pull.comp H.continuous.continuousOn fun x hx => (hplanar x).2 hx
  have hφm : MapsTo φ S.planar (P.edge \ P.filled) := fun x hx =>
    hfill.bijOn_pull.mapsTo ((hplanar x).2 hx)
  have hback : ∀ y ∈ P.edge \ P.filled, H.symm (push y) ∈ S.planar ∧ φ (H.symm (push y)) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hfill.bijOn_pull.surjOn hy
    rw [hpushinv hx]
    exact ⟨(hplanar _).1 (by rwa [H.apply_symm_apply]), by simp [φ]⟩
  have hφr : ∀ x ∈ S.planar, (φ x).1 3 = r ↔ L.side x = 0 := fun x hx => by
    rw [hside, sub_eq_zero]
    exact hfill.height_pull _ ((hplanar x).2 hx)
  -- the part in the inner cap and the part in the outer one
  set W := φ ⁻¹' inner
  set O := S.planar ∩ φ ⁻¹' outer
  have houter : outer ⊆ P.edge \ P.filled := by
    obtain ⟨U, -, rfl⟩ := hcap.isOpen_outer
    exact inter_subset_left
  have hO : IsPreconnected O := by
    have hO' : O = (fun y => H.symm (push y)) '' outer := by
      ext x
      constructor
      · rintro ⟨hx, hxo⟩
        refine ⟨φ x, hxo, ?_⟩
        show H.symm (push (pull (H x))) = x
        rw [hpushinv ((hplanar x).2 hx), H.symm_apply_apply]
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(hback y (houter hy)).1, by rw [mem_preimage, (hback y (houter hy)).2]; exact hy⟩
    rw [hO']
    exact hfill.isPreconnected_outer.image _
      (H.symm.continuous.comp_continuousOn (hpush.mono houter))
  have hray : ∀ u : Circle, ∀ z, ∀ t : ℝ, φ (S.tube (z, (t : ℂ) * u)) =
      pull (S.tube (ζ (z, (t : ℂ) * u), ((c ((t : ℂ) * u) * t : ℝ) : ℂ) * u)) := fun u z t => by
    simp only [φ, hH]
    rw [Complex.real_smul, ← mul_assoc, Complex.ofReal_mul]
  have hcu : ∀ u : Circle, ∀ t ∈ Icc (0 : ℝ) 1,
      c ((t : ℂ) * u) * t ∈ Icc (0 : ℝ) 1 := fun u t ht =>
    ⟨mul_nonneg (hc0 _).le ht.1, (mul_le_of_le_one_left ht.1 (hc1 _ (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2))).trans ht.2⟩
  have hW : ∀ u ∈ S.marks, S.markSign u = 1 → ∀ z, ∀ t ∈ Ioc (0 : ℝ) 1,
      S.tube (z, (t : ℂ) * u) ∈ W := fun u hu hs z t ht => by
    rw [mem_preimage, hray]
    exact hfill.inner_half u hu hs _ _
      ⟨mul_pos (hc0 _) ht.1, (hcu u t (Ioc_subset_Icc_self ht)).2⟩
  have hneg : ∀ u ∈ S.marks, S.markSign u = -1 → ∀ z, ∀ t ∈ Ioc (0 : ℝ) 1,
      S.tube (z, (t : ℂ) * u) ∈ O := fun u hu hs z t ht => by
    refine ⟨(S.tube_mem_planar_iff _ _ ht.1).2 hu, ?_⟩
    rw [mem_preimage, hray]
    exact hfill.outer_half u hu hs _ _
      ⟨mul_pos (hc0 _) ht.1, (hcu u t (Ioc_subset_Icc_self ht)).2⟩
  refine (D.card_points_le_ncard_exits (W := W) (O := O) ?_
    (disjoint_left.2 fun x hx hxo => hcap.disjoint.ne_of_mem hx hxo.2 rfl) hO inter_subset_left
    (fun u hu hs z t ht => hW u hu hs z t (Ioo_subset_Ioc_self ht))
    fun u hu hs z t ht => hneg u hu hs z t (Ioo_subset_Ioc_self ht)).trans ?_
  · obtain ⟨i, -, hi⟩ := D.marks_gaps.bijOn.surjOn hu₁
    exact ⟨i, by rw [show D.mark i = u₁ from hi]; exact hsign₁⟩
  -- the exit point at the start of an arc
  let start : GraphDart (ZMod S.marks.card) L.points.card → SphereThree := fun d =>
    rim (D.mark d.1) (ζ (D.knotPoint d.2, 0))
  have hfilled : P.filled = uncurry rim ''
      ({u | u ∈ S.marks ∧ (S.markSign u : ℤ) = 1} ×ˢ univ) := hfill.filled_eq 1 (Or.inl rfl)
  have hfin : (P.exitPoints (fun x => x.1 3) r inner).Finite := by
    refine ((S.marks.finite_toSet.prod hΘfin).image (uncurry rim)).subset fun x hx => ?_
    obtain ⟨⟨u, θ⟩, ⟨⟨hu, -⟩, -⟩, rfl⟩ := hfilled.subset hx.1
    exact mem_image_of_mem _ ⟨hu, (hfill.height_rim u hu θ).1 hx.2.1⟩
  refine ncard_le_ncard_of_injOn start (fun d hd => ?_) (fun d hd d' hd' e => ?_) hfin
  swap
  · have he : ((D.mark d.1, ζ (D.knotPoint d.2, 0)) : Circle × Circle) =
        (D.mark d'.1, ζ (D.knotPoint d'.2, 0)) := hfill.injOn_rim 1
      ⟨⟨D.mark_mem _, by rw [hd.1]; rfl⟩, mem_univ _⟩
      ⟨⟨D.mark_mem _, by rw [hd'.1]; rfl⟩, mem_univ _⟩ e
    exact Prod.ext (D.marks_gaps.bijOn.injOn (mem_univ _) (mem_univ _) (congrArg Prod.fst he :))
      (D.knotPoint_injective (hζinj (congrArg Prod.snd he :)))
  obtain ⟨hpos, hout⟩ := hd
  set u₀ := D.mark d.1
  set z₀ := D.knotPoint d.2
  have hu₀ : u₀ ∈ S.marks := D.mark_mem _
  have hzero : (S.tube (ζ (z₀, 0), 0)).1 3 = r :=
    hΘ.symm.subset (mem_image_of_mem _ (D.knotPoint_mem d.2))
  refine ⟨hfilled.symm.subset ⟨(u₀, ζ (z₀, 0)), ⟨⟨hu₀, by rw [hpos]; rfl⟩, mem_univ _⟩, rfl⟩,
    (hfill.height_rim u₀ hu₀ _).2 hzero, fun y hy hC hcl => hout fun t ht => ?_⟩
  set E := (P.edge \ P.filled) ∩ (fun x : SphereThree => x.1 3) ⁻¹' {r}
  set C := connectedComponentIn E y
  have hCE : C ⊆ E := connectedComponentIn_subset _ _
  have hφE : ∀ x ∈ S.planar, L.side x = 0 → φ x ∈ E := fun x hx h0 =>
    ⟨hφm hx, (hφr x hx).2 h0⟩
  -- the segments of the level in the tube
  let seg : Circle → Circle → ℝ → SphereThree := fun u z t =>
    (fun p : Circle × ℝ => if p.2 = 0 then rim u p.1 else pull (S.tube (p.1, (p.2 : ℂ) * u)))
      (ζ (z, (t : ℂ) * u), c ((t : ℂ) * u) * t)
  have hseg : ∀ u z, ∀ t : ℝ, 0 < t → seg u z t = φ (S.tube (z, (t : ℂ) * u)) :=
    fun u z t ht => (if_neg (mul_pos (hc0 _) ht).ne').trans (hray u z t).symm
  have hseg0 : ∀ u z, seg u z 0 = rim u (ζ (z, 0)) := fun u z => by simp [seg]
  have hsegc : ∀ u ∈ S.marks, ∀ z, ContinuousOn (seg u z) (Icc 0 1) := fun u hu z =>
    (hfill.continuousOn_collar u hu).comp (Continuous.continuousOn (by fun_prop))
      fun t ht => ⟨mem_univ _, hcu u t ht⟩
  have hsegE : ∀ u ∈ S.marks, ∀ z ∈ L.points, ∀ t ∈ Ioc (0 : ℝ) 1, seg u z t ∈ E := by
    intro u hu z hz t ht
    rw [hseg u z t ht.1]
    exact hφE _ ((S.tube_mem_planar_iff _ _ ht.1).2 hu)
      ((L.tube_mem_iff _ _ (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        exact ht.2)).2 hz)
  -- some point of the component is on the segment at the start
  obtain ⟨t₁, ht₁, hy₁⟩ : ∃ t₁ ∈ Ioc (0 : ℝ) 1, seg u₀ z₀ t₁ ∈ C := by
    by_contra! hno
    set T := (S.planar ∪ coreCircle S.tube) ∩ L.side ⁻¹' {0} ∩
      (S.tube '' (univ ×ˢ ball (0 : ℂ) (1 / 2)))ᶜ
    have : CompactSpace SphereThree :=
      isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
    have hT : IsCompact T := ((S.isClosed_planar_union.inter
      (isClosed_singleton.preimage L.contMDiff_side.continuous)).inter
        (S.seifert.1.isOpenEmbedding.isOpenMap _
          (isOpen_univ.prod isOpen_ball)).isClosed_compl).isCompact
    have hTp : T ⊆ S.planar := fun x hx => hx.1.1.resolve_right fun ⟨z, hz⟩ =>
      hx.2 ⟨(z, 0), ⟨mem_univ _, mem_ball_self (by norm_num)⟩, hz⟩
    let I : Set (Circle × Circle) :=
      {q ∈ (S.marks ×ˢ L.points : Finset _) | S.markSign q.1 = 1 ∧ q ≠ (u₀, z₀)}
    have hI : I.Finite := (Finset.finite_toSet _).subset fun q hq => hq.1
    have hclosed : IsClosed (φ '' T ∪ ⋃ q ∈ I, seg q.1 q.2 '' Icc 0 (1 / 2)) :=
      (hT.image_of_continuousOn (hφc.mono hTp)).isClosed.union (hI.isClosed_biUnion fun q hq =>
        (isCompact_Icc.image_of_continuousOn ((hsegc _ (Finset.mem_product.1 hq.1).1 _).mono
          (Icc_subset_Icc_right (by norm_num)))).isClosed)
    have hsub : C ⊆ φ '' T ∪ ⋃ q ∈ I, seg q.1 q.2 '' Icc 0 (1 / 2) := by
      intro y' hy'
      obtain ⟨hx, hxy⟩ := hback y' (hCE hy').1
      set x := H.symm (push y')
      have h0 : L.side x = 0 := (hφr x hx).1 (hxy.symm ▸ (hCE hy').2)
      by_cases hxt : x ∈ S.tube '' (univ ×ˢ ball (0 : ℂ) (1 / 2))
      swap
      · exact Or.inl ⟨x, ⟨⟨Or.inl hx, h0⟩, hxt⟩, hxy⟩
      obtain ⟨⟨z, w⟩, ⟨-, hw⟩, hzw⟩ := hxt
      rw [mem_ball_zero_iff] at hw
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => hx.1 ⟨z, by rw [← hzw, h]⟩
      set u := Circle.exp (Complex.arg w)
      have hwu : (‖w‖ : ℂ) * u = w := by
        rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      rw [← hzw, ← hwu] at hx h0 hxy
      have hu : u ∈ S.marks := (S.tube_mem_planar_iff _ _ hw0).1 hx
      have hz : z ∈ L.points :=
        (L.tube_mem_iff _ _ (by rw [hwu]; linarith)).1 h0
      have hys : seg u z ‖w‖ = y' := (hseg u z _ hw0).trans hxy
      have hpos' : S.markSign u = 1 := (Int.units_eq_one_or _).resolve_right fun h =>
        hcap.disjoint.ne_of_mem (hC hy') (hneg u hu h z ‖w‖ ⟨hw0, by linarith⟩).2 hxy.symm
      refine Or.inr (mem_biUnion (x := (u, z)) ⟨Finset.mem_product.2 ⟨hu, hz⟩, hpos', fun e => ?_⟩
        ⟨‖w‖, ⟨hw0.le, hw.le⟩, hys⟩)
      rw [show u = u₀ from congrArg Prod.fst e, show z = z₀ from congrArg Prod.snd e] at hys
      exact hno ‖w‖ ⟨hw0, by linarith⟩ (hys.symm ▸ hy')
    have hxf : start d ∈ P.filled := by
      rw [hfilled]
      exact ⟨(u₀, ζ (z₀, 0)), ⟨⟨hu₀, by rw [hpos]; rfl⟩, mem_univ _⟩, rfl⟩
    rcases closure_minimal hsub hclosed hcl with ⟨x, hx, hxe⟩ | h
    · exact (hφm (hTp hx)).2 (hxe ▸ hxf)
    obtain ⟨⟨u, z⟩, ⟨hq, hq1, hq2⟩, t, ht, hte⟩ := mem_iUnion₂.1 h
    obtain ⟨hu, hz⟩ := Finset.mem_product.1 hq
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [hseg0] at hte
      have he : ((u, ζ (z, 0)) : Circle × Circle) = (u₀, ζ (z₀, 0)) :=
        hfill.injOn_rim 1 (x₁ := (u, ζ (z, 0))) (x₂ := (u₀, ζ (z₀, 0)))
          ⟨⟨hu, by rw [hq1]; rfl⟩, mem_univ _⟩ ⟨⟨hu₀, by rw [hpos]; rfl⟩, mem_univ _⟩ hte
      exact hq2 (Prod.ext (congrArg Prod.fst he :) (hζinj (congrArg Prod.snd he :)))
    · exact (hsegE u hu z hz t ⟨ht0, by linarith [ht.2]⟩).1.2 (hte ▸ hxf)
  -- so it holds the whole arc
  let γ : ℝ → SphereThree := fun t => φ (L.collar (D.pointDraw.arc d.swap t, 0))
  have hγc : ContinuousOn γ (Icc 0 1) :=
    hφc.comp (L.collar_isOpenEmbedding.continuous.comp_continuousOn
      ((D.pointDraw.continuousOn_arc _).prodMk continuousOn_const)) (D.arc_mem_planar d.swap)
  have hγE : γ '' Icc 0 1 ⊆ E := by
    rintro _ ⟨s, hs, rfl⟩
    exact hφE _ (D.arc_mem_planar d.swap s hs) ((L.side_eq_zero_iff _).2 (mem_range_self _))
  have hγ0 : γ 0 = seg u₀ z₀ (1 / 2) := by
    rw [hseg _ _ _ (by norm_num)]
    show φ _ = _
    rw [D.collar_arc_zero]
  have hA : IsPreconnected (seg u₀ z₀ '' Ioc 0 1 ∪ γ '' Icc 0 1) :=
    IsPreconnected.union (γ 0) (hγ0 ▸ mem_image_of_mem _ ⟨by norm_num, by norm_num⟩)
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
      (isPreconnected_Ioc.image _ ((hsegc u₀ hu₀ z₀).mono Ioc_subset_Icc_self))
      (isPreconnected_Icc.image _ hγc)
  have hAE : seg u₀ z₀ '' Ioc 0 1 ∪ γ '' Icc 0 1 ⊆ E := union_subset
    (image_subset_iff.2 fun s hs => hsegE u₀ hu₀ z₀ (D.knotPoint_mem _) s hs) hγE
  have hin := hA.subset_connectedComponentIn (Or.inl (mem_image_of_mem _ ht₁)) hAE
  rw [← connectedComponentIn_eq hy₁] at hin
  exact hC (hin (Or.inr (mem_image_of_mem _ ht)))

end Canon.Sutured.Piece

end
