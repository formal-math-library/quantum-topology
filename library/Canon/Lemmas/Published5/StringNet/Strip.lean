import Canon.Lemmas.Published5.StringNet.AnnulusCut

/-!
# String nets on a disc with legs

The open annulus without its base radius is an open square. Its string-net space for a boundary
value `V` above and `W` below is the space of morphisms from the product of the objects of `V` to
that of `W`: a graph goes to its value in a rectangle around it.
-/

open CategoryTheory MonoidalCategory Autonomous Set Topology TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe w v u

namespace Published5.StringNet

/-- The open annulus without its base radius. -/
def strip : Set Cylinder :=
  {x | x.1 ≠ 0 ∧ x.2 ∈ Ioo (0 : ℝ) 1}

/-- A boundary value off the base point. -/
def CircleValue.offBase {C : Type u} (V : CircleValue C) (h : ∀ x ∈ V.points, 0 < x.1) :
    CirclePoints C where
  points := V.points
  pairwise := V.pairwise
  mem x hx := ⟨h x hx, (V.mem x hx).2⟩

section Empty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The value of a column without graph. -/
theorem isSquareValue_empty {G : GraphData C Cylinder} {h : ℂ → Cylinder}
    (H : Disjoint G.support (h '' unitSquare)) :
    IsSquareValue G h [] [] [] [] (linePairing.cup [] ≫ castLine rfl) := by
  refine ⟨[], [], [], [], ⟨.nil, .nil, .nil, .nil, by simp, by simp, by simp, by simp⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  exact (congrArg (HasValue G _ _ _) ((Category.comp_id _).trans (Category.comp_id _))).mpr
    (HasValue.empty H)

variable (G : ColouredGraph C orientation univ) {a b m s t : ℝ} {w r u l : List (C × Bool)}
  {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (u ++ l)))}

/-- The left side of a rectangle moved to the left through a part without graph. -/
theorem extend_left_of_empty (H : Disjoint G.support (patch a m s t '' unitSquare)) (ham : a < m)
    (hmb : m < b) (hb : b < a + 1) (hst : s < t)
    (hc : IsSquareValue G.toGraphData (patch m b s t) w r u l c) :
    l = [] ∧ IsSquareValue G.toGraphData (patch a b s t) w r u l c := by
  obtain ⟨eX, H'⟩ := hcomp_patch G ham hmb hb hst (isSquareValue_empty H) hc
  obtain rfl : l = [] := eX
  exact ⟨rfl, isSquareValue_congr H' rfl rfl (List.append_nil u) rfl
    (hGlue_parallel_left (X' := []) rfl rfl c)⟩

/-- The right side of a rectangle moved to the right through a part without graph. -/
theorem extend_right_of_empty (H : Disjoint G.support (patch m b s t '' unitSquare)) (ham : a < m)
    (hmb : m < b) (hb : b < a + 1) (hst : s < t)
    (hc : IsSquareValue G.toGraphData (patch a m s t) w r u l c) :
    r = [] ∧ IsSquareValue G.toGraphData (patch a b s t) w r u l c := by
  obtain ⟨eX, H'⟩ := hcomp_patch G ham hmb hb hst hc (isSquareValue_empty H)
  have hr : r = [] := by
    rw [← linePairing.revFlip_revFlip' r]
    exact congrArg (revFlip opposite) eX.symm
  subst hr
  exact ⟨rfl, isSquareValue_congr H' (List.append_nil w) rfl rfl rfl
    (hGlue_parallel_right (X' := []) rfl rfl c)⟩

end Empty

/-- The points of a boundary value off the base point are in every large interval. -/
theorem CircleValue.exists_isPart {C : Type u} (V : CircleValue C) (h : ∀ x ∈ V.points, 0 < x.1) :
    ∃ η > (0 : ℝ), ∀ a b, 0 < a → a ≤ η → 1 - η ≤ b → b < 1 → IsPart V.points a b V.points := by
  obtain ⟨η, hη, hη0⟩ := ((Filter.eventually_all_finite V.points.finite_toSet).2 fun x hx =>
    Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_min (h x hx) (sub_pos.2 (V.mem x hx).2)))
      fun η (hη : η ∈ Ioo 0 (min x.1 (1 - x.1))) =>
        (lt_min_iff.1 hη.2 : η < x.1 ∧ η < 1 - x.1)).and self_mem_nhdsWithin |>.exists
  refine ⟨η, hη0, fun a b ha haη hbη hb => ⟨V.pairwise, fun x hx => ⟨hx, haη.trans_lt (hη x hx).1,
    by linarith [(hη x hx).2]⟩, fun x hx m hm => ⟨?_, hx⟩⟩⟩
  have h1 : (m : ℝ) < 1 := by linarith [hm.2, (h x hx)]
  have h2 : (-1 : ℝ) < m := by linarith [hm.1, (V.mem x hx).2]
  norm_cast at h1 h2
  omega

section Room

/-- The distance of a point from the base radius is less than that along the circle. -/
theorem norm_proj_le (z : ℂ) (m : ℤ) : ‖(proj z).1‖ ≤ |z.re - m| :=
  UnitAddCircle.norm_eq.trans_le (round_le z.re m)

/-- The points over the middle of the circle keep away from the base radius. -/
theorem lt_norm_proj {δ : ℝ} {z : ℂ} (h : z.re ∈ Ioo δ (1 - δ)) : δ < ‖(proj z).1‖ := by
  refine lt_of_lt_of_eq ?_ UnitAddCircle.norm_eq.symm
  rcases le_or_gt (round z.re) 0 with hn | hn
  · have : (round z.re : ℝ) ≤ 0 := by exact_mod_cast hn
    exact (show δ < z.re - round z.re by linarith [h.1]).trans_le (le_abs_self _)
  · have : (1 : ℝ) ≤ round z.re := by exact_mod_cast hn
    exact (show δ < -(z.re - round z.re) by linarith [h.2]).trans_le (neg_le_abs _)

/-- A compact set off the base radius keeps away from it. -/
theorem exists_lt_norm {K : Set Cylinder} (hK : IsCompact K) (h : ∀ x ∈ K, x.1 ≠ 0) :
    ∃ η > (0 : ℝ), ∀ x ∈ K, η < ‖x.1‖ := by
  obtain ⟨η, hη, h'⟩ := hK.exists_forall_le' (a := 0) (f := fun x : Cylinder => ‖x.1‖)
    (continuous_fst.norm.continuousOn) fun x hx => norm_pos_iff.2 (h x hx)
  exact ⟨η / 2, half_pos hη, fun x hx => (half_lt_self hη).trans_le (h' x hx)⟩

end Room

/-- Points over the open unit interval are off the base radius. -/
theorem proj_fst_ne_zero {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) : (proj z).1 ≠ 0 := fun h => by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (0 : ℝ) < n := hn ▸ h0
  have h3 : (n : ℝ) < 1 := hn ▸ h1
  norm_cast at h2 h3
  omega

/-- Two boundary values off the base point as a boundary value of the strip. -/
noncomputable abbrev stripLegs {C : Type u} {V W : CircleValue C} (hV : ∀ x ∈ V.points, 0 < x.1)
    (hW : ∀ x ∈ W.points, 0 < x.1) : LegFamily C strip :=
  ⟨annulusLegs V W, (isOpen_compl_singleton.preimage continuous_fst).inter
    (isOpen_Ioo.preimage continuous_snd), (isLegFamily_annulusLegs V W).2.1, fun p hp => by
      obtain ⟨h1, h2, -⟩ := (isLegFamily_annulusLegs V W).2.2 p hp
      refine ⟨h1, h2, ?_⟩
      rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      · right
        simpa only [vertical, AffineMap.lineMap_apply_one_sub] using
          leavesAcross_vertical (U := strip) (fun _ h => h.2)
            (fun _ h => ⟨proj_fst_ne_zero (hV x hx) (V.mem x hx).2, h⟩) (by norm_num) (by norm_num)
      · exact .inl (leavesAcross_vertical (fun _ h => h.2)
          (fun _ h => ⟨proj_fst_ne_zero (hW x hx) (W.mem x hx).2, h⟩) (by norm_num) (by norm_num))⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {V W : CircleValue C}

/-- A graph in the strip as a net on the annulus. -/
def stripNet (hV : ∀ x ∈ V.points, 0 < x.1) (hW : ∀ x ∈ W.points, 0 < x.1)
    (G : GraphWithLegs orientation strip (stripLegs hV hW)) :
    Net (V.offBase hV) (W.offBase hW) where
  toColouredGraph := G.toColouredGraph
  agree := by
    obtain ⟨K, hK, hc, ha⟩ := G.agree
    obtain ⟨ε, hε, h⟩ := exists_heights_of_isCompact hc (hK.trans fun x hx => hx.2)
    rw [strands_annulusLegs] at ha
    exact ⟨ε, hε, agreeOutside_mono h ha⟩

/-- A graph in the strip does not meet the base radius. -/
theorem ne_zero_of_mem_support (hV : ∀ x ∈ V.points, 0 < x.1) (hW : ∀ x ∈ W.points, 0 < x.1)
    (G : GraphWithLegs orientation strip (stripLegs hV hW)) {x : Cylinder} (hx : x ∈ G.support) :
    x.1 ≠ 0 := by
  obtain ⟨K, hK, hc, ha⟩ := G.agree
  by_cases hxK : x ∈ K
  · exact (hK hxK).1
  rw [strands_annulusLegs] at ha
  obtain ⟨q, hq, τ, -, rfl⟩ := exists_of_mem_support_segments (mem_support_of_occursOutside
    G.toColouredGraph hc.isClosed ha.1 hx hxK)
  have key : ∀ y : ℝ, 0 < y → y < 1 → ∀ s t : ℝ,
      (proj (AffineMap.lineMap (⟨y, s⟩ : ℂ) ⟨y, t⟩ τ)).1 ≠ 0 := fun y h0 h1 s t =>
    proj_fst_ne_zero (by rw [lineMap_re]; simpa) (by rw [lineMap_re]; simpa)
  rcases List.mem_append.1 hq with h | h <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  · exact key _ (hV y hy) (V.mem y hy).2 _ _
  · exact key _ (hW y hy) (W.mem y hy).2 _ _

/-- The points of the strip near the base radius are off a graph that keeps away from it. -/
theorem disjoint_patch {A : Set Cylinder} {η a b : ℝ} (h : ∀ x ∈ A, η < ‖x.1‖) (m : ℤ)
    (hab : a ≤ b) (ha : m - η ≤ a) (hb : b ≤ m + η) (s t : ℝ) :
    Disjoint A (patch a b s t '' unitSquare) := by
  refine disjoint_left.2 ?_
  rintro _ hx ⟨z, hz, rfl⟩
  rw [patch_apply] at hx
  refine absurd (norm_proj_le _ m) (not_le.2 ((abs_le.2 ⟨?_, ?_⟩).trans_lt (h _ hx)))
  · simp only
    nlinarith [hz.1.1]
  · simp only
    nlinarith [hz.1.2]

variable [PivotalCategoryB C]

/-- The value of a graph in a rectangle around it that reaches from one circle to the other. -/
def IsStripValue (G : GraphData C Cylinder) (V W : CircleValue C)
    (c : 𝟙_ C ⟶ lineObj (downLine W.points ++
      ([] ++ (oppositeLine (downLine V.points) ++ [])))) : Prop :=
  ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ a b, 0 < a → a ≤ η → 1 - η ≤ b → b < 1 →
    IsSquareValue G (patch a b 0 1) (downLine W.points) [] (oppositeLine (downLine V.points)) [] c

omit [Preadditive C] in
/-- The value is unique. -/
theorem IsStripValue.eq (hC : IsUnitCentral C) (G : ColouredGraph C orientation univ)
    {c c' : 𝟙_ C ⟶ lineObj (downLine W.points ++
      ([] ++ (oppositeLine (downLine V.points) ++ [])))}
    (H : IsStripValue G.toGraphData V W c) (H' : IsStripValue G.toGraphData V W c') : c = c' := by
  obtain ⟨η, ⟨h0, h1⟩, h⟩ := H
  obtain ⟨η', ⟨h0', h1'⟩, h'⟩ := H'
  have h2 := min_le_left η η'
  have h3 := min_le_right η η'
  have h4 := lt_min h0 h0'
  exact eq_of_heq ((h _ (1 - min η η') h4 h2 (by linarith) (by linarith)).eq hC G
    (isEmbeddedDisc_patch (U := univ) (by linarith) (by linarith) one_pos fun _ _ _ _ => trivial)
    (h' _ (1 - min η η') h4 h3 (by linarith) (by linarith))).2.2.2.2

omit [Preadditive C] in
/-- The value in one rectangle that contains the graph. -/
theorem isStripValue_of_isSquareValue {G : ColouredGraph C orientation univ} {η a b : ℝ}
    (hG : ∀ x ∈ G.support, η < ‖x.1‖) (ha : 0 < a) (haη : a ≤ η) (hab : a < b) (hbη : 1 - η ≤ b)
    (hb : b < 1) {r l : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (downLine W.points ++ (r ++ (oppositeLine (downLine V.points) ++ l)))}
    (hc : IsSquareValue G.toGraphData (patch a b 0 1) (downLine W.points) r
      (oppositeLine (downLine V.points)) l c) :
    ∃ c', HEq c c' ∧ IsStripValue G.toGraphData V W c' := by
  have key : ∀ a' b', 0 < a' → a' < a → b < b' → b' < 1 → l = [] ∧ r = [] ∧
      IsSquareValue G.toGraphData (patch a' b' 0 1) (downLine W.points) r
        (oppositeLine (downLine V.points)) l c := fun a' b' h1 h2 h3 h4 => by
    obtain ⟨hl, H⟩ := extend_left_of_empty G (disjoint_patch hG 0 h2.le
      (by simp; linarith) (by simp; linarith) 0 1) h2 hab (by linarith) one_pos hc
    obtain ⟨hr, H'⟩ := extend_right_of_empty G (disjoint_patch hG 1 h3.le
      (by simp; linarith) (by simp; linarith) 0 1) (show a' < b by linarith) h3 (by linarith)
      one_pos H
    exact ⟨hl, hr, H'⟩
  obtain ⟨η', hη', hη⟩ := exists_between (lt_min (lt_min ha (sub_pos.2 hb)) one_half_pos)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hη
  obtain ⟨h3, h4⟩ := lt_min_iff.1 h1
  obtain ⟨rfl, rfl, -⟩ := key η' (1 - η') hη' h3 (by linarith) (by linarith)
  exact ⟨c, .rfl, η', ⟨hη', h2⟩, fun a' b' h5 h6 h7 h8 =>
    (key a' b' h5 (by linarith) (by linarith) h8).2.2⟩

/-- **Every graph in the strip has a value.** -/
theorem exists_isStripValue (hV : ∀ x ∈ V.points, 0 < x.1) (hW : ∀ x ∈ W.points, 0 < x.1)
    (G : GraphWithLegs orientation strip (stripLegs hV hW)) :
    ∃ c, IsStripValue G.toGraphData V W c := by
  obtain ⟨η₀, hη₀, hG⟩ := exists_lt_norm (isCompact_support G.toColouredGraph)
    fun x hx => ne_zero_of_mem_support hV hW G hx
  obtain ⟨ηV, hηV, hpV⟩ := V.exists_isPart hV
  obtain ⟨ηW, hηW, hpW⟩ := W.exists_isPart hW
  obtain ⟨η, hη, hηη⟩ := exists_between
    (lt_min (lt_min hη₀ one_half_pos) (lt_min hηV hηW))
  obtain ⟨hη1, hη2⟩ := lt_min_iff.1 hηη
  obtain ⟨hη1, hη3⟩ := lt_min_iff.1 hη1
  obtain ⟨hη4, hη5⟩ := lt_min_iff.1 hη2
  replace hG : ∀ x ∈ G.support, η < ‖x.1‖ := fun x hx => hη1.trans (hG x hx)
  obtain ⟨B, hB, hcol⟩ := (stripNet hV hW G).exists_column (p := 0) (q := 1 - η / 4)
    (by linarith) (by linarith)
  obtain ⟨a, ha, haB⟩ := ((Ioo_infinite (show η / 2 < η by linarith)).sdiff hB).nonempty
  obtain ⟨b, hb, hbB⟩ := ((Ioo_infinite (show 1 - η < 1 - η / 2 by linarith)).sdiff hB).nonempty
  have ha1 := ha.1
  have ha2 := ha.2
  have hb1 := hb.1
  have hb2 := hb.2
  obtain ⟨r, l, c, hc⟩ := hcol a b haB hbB (by linarith) (by linarith) (by linarith)
    (hpV a b (by linarith) (by linarith) (by linarith) (by linarith))
    (hpW a b (by linarith) (by linarith) (by linarith) (by linarith))
  obtain ⟨c', -, H⟩ := isStripValue_of_isSquareValue hG (by linarith) ha2.le (by linarith)
    hb1.le (by linarith) hc
  exact ⟨c', H⟩

end Published5.StringNet
