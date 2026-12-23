import Canon.Lemmas.Published5.StringNet.Strip

/-!
# The string-net space of a disc with legs

The value of the graphs in the strip identifies their string-net space with the space of morphisms
from the product of the objects above to the product of the objects below.

## Main definitions and results

* `Published5.StringNet.stripEquiv`: the isomorphism.
-/

open CategoryTheory MonoidalCategory Autonomous Set Topology TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe w v u

namespace Published5.StringNet

/-- The sides of the strip. -/
theorem strip_line {C : Type u} (T B : List (C × Bool)) :
    B ++ ([] ++ (oppositeLine T ++ [])) = (B ++ []) ++ oppositeLine ([] ++ T) := by
  simp

/-- A compact part of the strip lies in every large rectangle. -/
theorem exists_patch_of_isCompact {K : Set Cylinder} (hK : IsCompact K) (h : K ⊆ strip) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ a b s t, a ≤ η → 1 - η ≤ b → s ≤ η → 1 - η ≤ t →
      K ⊆ patch a b s t '' openUnitSquare := by
  obtain ⟨ε, hε, h1⟩ := exists_heights_of_isCompact hK fun x hx => (h hx).2
  obtain ⟨ε', hε', h2⟩ := exists_lt_norm hK fun x hx => (h hx).1
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min hε (lt_min hε' one_half_pos))
  obtain ⟨h3, hη'⟩ := lt_min_iff.1 hη'
  obtain ⟨h4, h5⟩ := lt_min_iff.1 hη'
  refine ⟨η, ⟨hη, h5⟩, fun a b s t ha hb hs ht x hx => ?_⟩
  obtain ⟨z, rfl⟩ := surjective_proj x
  have e : proj ⟨Int.fract z.re, z.im⟩ = proj z :=
    proj_eq_iff.2 ⟨⟨-⌊z.re⌋, by rw [Int.fract]; push_cast; ring⟩, rfl⟩
  have h6 := (h2 _ hx).trans_le (e ▸ norm_proj_le ⟨Int.fract z.re, z.im⟩ 0)
  have h7 := (h2 _ hx).trans_le (e ▸ norm_proj_le ⟨Int.fract z.re, z.im⟩ 1)
  have h8 : z.im ∈ Icc ε (1 - ε) := h1 hx
  rw [Int.cast_zero, sub_zero, abs_of_nonneg (Int.fract_nonneg _)] at h6
  rw [Int.cast_one, abs_of_neg (sub_neg.2 (Int.fract_lt_one _))] at h7
  simp only at h6 h7
  exact e ▸ proj_mem_patch ⟨by linarith, by linarith⟩ ⟨by linarith [h8.1], by linarith [h8.2]⟩

/-- A rectangle in the strip. -/
theorem isEmbeddedDisc_strip {a b s t : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hs : 0 < s)
    (hst : s < t) (ht : t < 1) : IsEmbeddedDisc orientation strip (patch a b s t) :=
  isEmbeddedDisc_patch hab (by linarith) hst fun x hx y hy =>
    ⟨proj_fst_ne_zero (z := ⟨x, y⟩) (ha.trans_le hx.1) (hx.2.trans_lt hb), hs.trans_le hy.1,
      hy.2.trans_lt ht⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {V W : CircleValue C} (hV : ∀ x ∈ V.points, 0 < x.1)
  (hW : ∀ x ∈ W.points, 0 < x.1)

/-- The value of a graph in the strip. -/
noncomputable def stripValue (G : GraphWithLegs orientation strip (stripLegs hV hW)) :
    𝟙_ C ⟶ lineObj (downLine W.points ++ ([] ++ (oppositeLine (downLine V.points) ++ []))) :=
  (exists_isStripValue hV hW G).choose

theorem isStripValue_stripValue (G : GraphWithLegs orientation strip (stripLegs hV hW)) :
    IsStripValue G.toGraphData V W (stripValue hV hW G) :=
  (exists_isStripValue hV hW G).choose_spec

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (hC : IsUnitCentral C)

include hC in
/-- **The values of a null combination** add up to zero. -/
theorem sum_stripValue_eq_zero {n : ℕ} {x : Fin n → k}
    {G : Fin n → GraphWithLegs orientation strip (stripLegs hV hW)} {M : List (Leg C)}
    {h : ℂ → Cylinder} {y : Fin n → (𝟙_ C ⟶ legsObj M)} (hd : IsEmbeddedDisc orientation strip h)
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare M (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • stripValue hV hW (G i) = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨i₀⟩⟩
  · exact Fintype.sum_empty _
  obtain ⟨η, hη, hsub⟩ := exists_patch_of_isCompact
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)) hd.mapsTo.image_subset
  choose η' hη' hval using fun i => isStripValue_stripValue hV hW (G i)
  obtain ⟨δ, ⟨hδ0, hδη⟩, hδ⟩ : ∃ δ ∈ Ioo 0 η, ∀ i, δ < η' i :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hη.1) (Filter.eventually_all.2 fun i =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (hη' i).1) fun _ h => h.2)).exists
  have hd' : IsEmbeddedDisc orientation univ (patch δ (1 - δ) 0 1) :=
    isEmbeddedDisc_patch (by linarith [hη.2]) (by linarith) one_pos fun _ _ _ _ => trivial
  have hi : ∀ i, IsSquareValue (G i).toGraphData (patch δ (1 - δ) 0 1) (downLine W.points) []
      (oppositeLine (downLine V.points)) [] (stripValue hV hW (G i)) := fun i =>
    hval i δ (1 - δ) hδ0 (hδ i).le (by linarith [hδ i]) (by linarith)
  obtain ⟨f, hf⟩ := exists_linear_squareValue (k := k) hC hd' (hd.mono (subset_univ _))
    (hsub δ (1 - δ) 0 1 hδη.le (by linarith) hη.1.le (by linarith [hη.1]))
    (fun i => (G i).toColouredGraph) hy ha (hi i₀)
  have : ∀ i, stripValue hV hW (G i) = f (y i) := fun i =>
    eq_of_heq ((hi i).eq hC (G i).toColouredGraph hd' (hf i)).2.2.2.2
  simp only [this, ← map_smul, ← map_sum, h0, map_zero]

/-- A disc around a compact set meets it in no boundary point. -/
theorem disjoint_frontier {U K : Set Cylinder} {h : ℂ → Cylinder}
    (hd : IsEmbeddedDisc orientation U h) (hK : K ⊆ h '' openUnitSquare) :
    Disjoint (h '' frontier unitSquare) K := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ hzK
  obtain ⟨w, hw, hwz⟩ := hK hzK
  obtain ⟨h1, h2⟩ := frontier_unitSquare_subset hz
  exact h2 (hd.injOn (openUnitSquare_subset hw) h1 hwz ▸ hw)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hC in
/-- **The value determines the class.** -/
theorem sum_mk_eq_zero_of_stripValue {n : ℕ} {x : Fin n → k}
    {G : Fin n → GraphWithLegs orientation strip (stripLegs hV hW)}
    (h0 : ∑ i, x i • stripValue hV hW (G i) = 0) : ∑ i, x i • SpaceWithLegs.mk k (G i) = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨i₀⟩⟩
  · exact Fintype.sum_empty _
  choose K hK hKc hKa using fun i => (G i).agree
  have hKc' : IsCompact (⋃ i, K i) := isCompact_iUnion hKc
  obtain ⟨η, hη, hsub⟩ := exists_patch_of_isCompact hKc' (iUnion_subset hK)
  choose η' hη' hval using fun i => isStripValue_stripValue hV hW (G i)
  choose ε hε hheight using fun i => (stripNet hV hW (G i)).exists_heights hC
  obtain ⟨ηV, hηV, hpV⟩ := V.exists_isPart hV
  obtain ⟨ηW, hηW, hpW⟩ := W.exists_isPart hW
  obtain ⟨δ, ⟨hδ0, hδη⟩, hδ⟩ : ∃ δ ∈ Ioo 0 (min η (min ηV ηW)), ∀ i, δ < η' i ∧ δ < ε i :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hη.1 (lt_min hηV hηW)))
      (Filter.eventually_all.2 fun i => Filter.mem_of_superset
        (Ioo_mem_nhdsGT (lt_min (hη' i).1 (hε i))) fun _ h => lt_min_iff.1 h.2)).exists
  obtain ⟨hδη, hδ'⟩ := lt_min_iff.1 hδη
  obtain ⟨hδV, hδW⟩ := lt_min_iff.1 hδ'
  have h1 := hη.2
  have hd : IsEmbeddedDisc orientation strip (patch δ (1 - δ) δ (1 - δ)) :=
    isEmbeddedDisc_strip hδ0 (by linarith) (by linarith) hδ0 (by linarith) (by linarith)
  have hi : ∀ i, IsSquareValue (G i).toGraphData (patch δ (1 - δ) δ (1 - δ)) (downLine W.points) []
      (oppositeLine (downLine V.points)) [] (stripValue hV hW (G i)) := fun i =>
    hheight i (by linarith) (by linarith) (hpV _ _ hδ0 hδV.le (by linarith) (by linarith))
      (hpW _ _ hδ0 hδW.le (by linarith) (by linarith)) ⟨by norm_num, hε i⟩
      ⟨by linarith [hε i], by norm_num⟩ ⟨by linarith, (hδ i).2⟩
      ⟨by linarith [(hδ i).2], by linarith⟩
      (hval i δ (1 - δ) hδ0 (hδ i).1.le (by linarith [(hδ i).1]) (by linarith))
  have hag : ∀ i j, (G i).AgreeOutside (G j).toGraphData (⋃ i, K i) := fun i j =>
    AgreeOutside.trans (agreeOutside_mono (subset_iUnion K i) (hKa i))
      (agreeOutside_mono (subset_iUnion K j) ⟨(hKa j).2, (hKa j).1⟩)
  have hK' := hsub δ (1 - δ) δ (1 - δ) hδη.le (by linarith) hδη.le (by linarith)
  obtain ⟨L, e, hL⟩ := exists_common_legs hC (hd.mono (subset_univ _))
    (fun i => (G i).toColouredGraph) hKc'.isClosed (disjoint_frontier hd hK') hag hi i₀
  refine SpaceWithLegs.sum_smul_mk k hd hL (fun i j => agreeOutside_mono
    (hK'.trans (image_mono openUnitSquare_subset)) (hag i j)) ?_
  simp only [← Linear.smul_comp, ← Preadditive.sum_comp, h0, Limits.zero_comp]

omit [MonoidalPreadditive C] in
include hC in
/-- **Every morphism is the value of a graph.** -/
theorem exists_stripValue_eq
    (c : 𝟙_ C ⟶ lineObj (downLine W.points ++ ([] ++ (oppositeLine (downLine V.points) ++ [])))) :
    ∃ G, stripValue hV hW G = c := by
  obtain ⟨G, hG⟩ := exists_legsGraph V W
  set G₀ : GraphWithLegs orientation strip (stripLegs hV hW) :=
    ⟨G, ∅, empty_subset _, isCompact_empty, hG ▸ agreeOutside_self _ _⟩
  obtain ⟨η₀, hη₀, hs⟩ := exists_lt_norm (isCompact_support G)
    fun x hx => ne_zero_of_mem_support hV hW G₀ hx
  obtain ⟨η, hη, hval⟩ := isStripValue_stripValue hV hW G₀
  obtain ⟨ηV, hηV, hpV⟩ := V.exists_isPart hV
  obtain ⟨ηW, hηW, hpW⟩ := W.exists_isPart hW
  obtain ⟨δ, hδ, hδη⟩ := exists_between (lt_min (lt_min hη₀ hη.1) (lt_min hηV hηW))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hδη
  obtain ⟨hδ1, hδ2⟩ := lt_min_iff.1 h1
  obtain ⟨hδ3, hδ4⟩ := lt_min_iff.1 h2
  have hη2 := hη.2
  obtain ⟨N, ha, hN, hc⟩ := (stripNet hV hW G₀).exists_replace hC (a := δ) (b := 1 - δ)
    (by linarith) (by linarith) (hpV _ _ hδ hδ3.le (by linarith) (by linarith))
    (hpW _ _ hδ hδ4.le (by linarith) (by linarith))
    (hval _ _ hδ hδ2.le (by linarith) (by linarith)) c
  have hcol : ∀ x ∈ column δ (1 - δ), δ < ‖x.1‖ := by
    rintro _ ⟨z, hz, rfl⟩
    exact lt_norm_proj hz
  have hsup : ∀ x ∈ N.support, δ < ‖x.1‖ := fun x hx => by
    by_cases hxc : x ∈ column δ (1 - δ)
    · exact hcol x hxc
    · exact hδ1.trans (hs x (hN ⟨hx, hxc⟩))
  obtain ⟨ε, hε, hNa⟩ := N.agree
  have hG' : G.toGraphData = legs (V.offBase hV) (W.offBase hW) :=
    hG.trans (strands_annulusLegs V W)
  have hcl : IsClosed {x : Cylinder | δ ≤ ‖x.1‖} :=
    isClosed_le continuous_const continuous_fst.norm
  have hch : IsClosed {x : Cylinder | height x ∈ Icc ε (1 - ε)} :=
    isClosed_Icc.preimage continuous_snd
  let G' : GraphWithLegs orientation strip (stripLegs hV hW) :=
    { N.toColouredGraph with
      agree := ⟨{x | δ ≤ ‖x.1‖} ∩ {x | height x ∈ Icc ε (1 - ε)}, fun x hx =>
        ⟨norm_pos_iff.1 (hδ.trans_le hx.1), hε.trans_le hx.2.1,
          (show x.2 ≤ 1 - ε from hx.2.2).trans_lt (sub_lt_self _ hε)⟩,
        (isCompact_annulus ε (1 - ε)).of_isClosed_subset (hcl.inter hch) fun x hx => hx.2,
        hG ▸ agreeOutside_inter N.toColouredGraph G hcl hch
          (agreeOutside_mono (fun x hx => (hcol x hx).le) ⟨ha.2, ha.1⟩) (hG' ▸ hNa)⟩ }
  obtain ⟨c', hcc, H⟩ := isStripValue_of_isSquareValue (G := N.toColouredGraph) hsup hδ le_rfl
    (by linarith) le_rfl (by linarith) hc
  obtain rfl := eq_of_heq hcc
  exact ⟨G', (isStripValue_stripValue hV hW G').eq hC N.toColouredGraph H⟩

/-- The values of the graphs in the strip as a map on their string-net space. -/
noncomputable def stripMap : SpaceWithLegs k orientation strip (stripLegs hV hW) →ₗ[k]
    (𝟙_ C ⟶ lineObj (downLine W.points ++ ([] ++ (oppositeLine (downLine V.points) ++ [])))) :=
  Submodule.liftQ _ (Finsupp.linearCombination k (stripValue hV hW))
    (Submodule.span_le.2 fun c hc => by
    obtain ⟨n, x, G, M, h, y, hd, hy, ha, h0, rfl⟩ := hc
    simpa using sum_stripValue_eq_zero hV hW k hC hd hy ha h0)

theorem stripMap_mk (G : GraphWithLegs orientation strip (stripLegs hV hW)) :
    stripMap hV hW k hC (SpaceWithLegs.mk k G) = stripValue hV hW G :=
  (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single k 1 G).trans (one_smul k _))

theorem stripMap_bijective : Function.Bijective (stripMap hV hW k hC) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun c => ?_⟩
  · obtain ⟨n, x, G, rfl⟩ := z.exists_sum
    refine sum_mk_eq_zero_of_stripValue hV hW k hC ?_
    simpa only [map_sum, map_smul, stripMap_mk] using hz
  · obtain ⟨G, rfl⟩ := exists_stripValue_eq hV hW hC c
    exact ⟨_, stripMap_mk hV hW k hC G⟩

/-- **The string-net space of a disc with legs** is the space of morphisms from the product of the
objects above to the product of the objects below. -/
noncomputable def stripEquiv : SpaceWithLegs k orientation strip (stripLegs hV hW) ≃ₗ[k]
    (listObj (fun X => X) V.colours ⟶ listObj (fun X => X) W.colours) :=
  (LinearEquiv.ofBijective _ (stripMap_bijective hV hW k hC)).trans
    ((squareEquiv k [] (downLine V.points) (downLine W.points) [] (strip_line _ _)).trans
      (Linear.homCongr k (eqToIso (lineObj_points V)) (eqToIso (by
        rw [List.append_nil, lineObj_points]))))

variable {k} in
/-- **Vertical strands are the identity.** -/
theorem stripEquiv_vertical {G : GraphWithLegs orientation strip (stripLegs hV hV)}
    (hG : G.toGraphData = strands (V.points.map (vertical 2 (-1)))) :
    stripEquiv hV hV k hC (SpaceWithLegs.mk k G) = 𝟙 _ := by
  have H : IsStraight G.toGraphData V.points 0 1 :=
    isStraight_vertical (G := G.toColouredGraph) (hG.trans (strands_map_vertical _ _ _))
      (by norm_num) one_pos (by norm_num)
  obtain ⟨η, hη, hval⟩ := isStripValue_stripValue hV hV G
  obtain ⟨ηV, hηV, hpV⟩ := V.exists_isPart hV
  obtain ⟨δ, hδ, hδη⟩ := exists_between (lt_min hη.1 hηV)
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hδη
  have hη2 := hη.2
  have hp := H.isParallel G.toColouredGraph one_pos (a := δ) (b := 1 - δ) (by linarith)
    (by linarith) (hpV _ _ hδ h2.le (by linarith) (by linarith))
  have e := eq_of_heq ((hval δ (1 - δ) hδ h1.le (by linarith) (by linarith)).eq hC
    G.toColouredGraph (isEmbeddedDisc_patch (U := univ) (by linarith) (by linarith) one_pos
      fun _ _ _ _ => trivial) hp).2.2.2.2
  have e' : ([] : List (C × Bool)) ++ downLine V.points = downLine V.points ++ [] := by simp
  have h3 := congrArg (squareHom [] _ _ [] (strip_line (downLine V.points) (downLine V.points)))
    (squareVal_castIso (strip_line _ _) e'
      (by simp [revFlip, Function.comp_def, opposite_opposite]))
  rw [squareHom_squareVal] at h3
  change Linear.homCongr k _ _ (squareHom [] _ _ [] (strip_line _ _)
    (stripMap hV hV k hC (SpaceWithLegs.mk k G))) = _
  rw [stripMap_mk, e]
  refine (congrArg (Linear.homCongr k _ _) h3.symm).trans ?_
  simp [Linear.homCongr_apply, castIso]

end Published5.StringNet
