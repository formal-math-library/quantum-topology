/-
Making a family fix a line, given a homotopy in a larger surface.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.Absorb
import Canon.Lemmas.StableMappingClass.EarleEells.IsotopyExtension
import Canon.Lemmas.StableMappingClass.EarleEells.MoveLift

/-!
# Families fixing a line

Let a gate surface be embedded, with the same intervals of gates, in a larger one. If a loop of
families of the smaller surface is homotopic in the larger one to a family fixing a line, then it
is homotopic in the smaller surface to a family fixing this line: the homotopy is lifted to the
covering whose root piece is the smaller surface, extended with compact support there and absorbed
into the root piece.

## Main results

* `StableMappingClass.EarleEells.GateData.isClosed_line`: lines are closed.
* `StableMappingClass.EarleEells.GateData.exists_homotopic_fixing_line`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells.GateData

variable {D₀ D : GateData}

/-- The line of a gate. -/
def line (D : GateData) (g : D.Gate) : Set D.Point := D.linePoint g '' D.interval g

/-- A point of a line has height zero. -/
theorem height_of_mem_line {g : D.Gate} {p : D.Point} (hp : p ∈ D.line g) : D.height p = 0 := by
  obtain ⟨x, hx, rfl⟩ := hp
  simp [height, linePoint, hx]

/-- Lines are closed. -/
theorem isClosed_line (D : GateData) (g : D.Gate) : IsClosed (D.line g) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  rcases D.exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨g', x, hx, rfl⟩
  · refine mem_of_superset ((D.isOpen_param_image (Sum.inl j) (D.isOpen_dom _) subset_rfl).mem_nhds
      ⟨z, hz, rfl⟩) ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨y, hy, e⟩
    exact D.linePoint_ne_sheetPoint hy j u e
  · refine mem_of_superset ((D.isOpen_param_image (Sum.inr g') (D.isOpen_dom _) subset_rfl).mem_nhds
      ⟨x, by simpa [dom] using hx, D.gateMap_of_zero (by simp)⟩) ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨y, hy, e⟩
    replace e : D.linePoint g y = D.gateMap g' u := e
    rcases lt_trichotomy u.im 0 with h | h | h
    · rw [gateMap_of_neg D h] at e
      exact D.linePoint_ne_sheetPoint hy _ _ e
    · rw [gateMap_of_zero D h, D.linePoint_eq_iff hy hu] at e
      rcases e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hp ⟨x, hx, rfl⟩
      · refine hp ⟨D.shift (D.mate g) - x, ?_, ?_⟩
        · simpa [D.mate_mate] using D.shift_sub_mem hx
        · have := D.linePoint_mate hx
          rwa [D.mate_mate] at this
    · rw [gateMap_of_pos D h] at e
      exact D.linePoint_ne_sheetPoint hy _ _ e

/-- A map of gate data carries lines to lines of gates with the same interval. -/
theorem Hom.image_line (F : Hom D₀ D) {e : D₀.Gate}
    (he : D.interval (F.onGate e) = D₀.interval e) :
    F.toFun '' D₀.line e = D.line (F.onGate e) := by
  rw [line, line, image_image, he]
  exact image_congr fun x hx => F.toFun_linePoint hx

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [Nontrivial Q]

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [Nontrivial Q] in
/-- A move over `ℝ × Q` is normalised to start at the identity. -/
theorem exists_normalised [NormedSpace ℝ Q] (K : Move 𝓘(ℝ, ℂ) (ℝ × Q) D.Point) :
    ∃ κ : Move 𝓘(ℝ, ℂ) (ℝ × Q) D.Point,
      ∀ s q x, κ.toFun ((s, q), x) = K.toFun ((s, q), K.invFun ((0, q), x)) :=
  ⟨K.mul (K.comap (fun w : ℝ × Q => (0, w.2)) (contDiff_const.prodMk contDiff_snd)).symm,
    fun _ _ _ => rfl⟩

variable [Subsingleton D.Sheet] [Nonempty D₀.Sheet] [Subsingleton D₀.Sheet] [Countable D.Gate]

/-- A loop of a gate surface which is homotopic, in a larger one, to a family fixing a line is
homotopic to a family fixing this line. -/
theorem exists_homotopic_fixing_line (F : Hom D₀ D)
    (hint : ∀ g, D.interval (F.onGate g) = D₀.interval g) (e : D₀.Gate)
    (φ : Move 𝓘(ℝ, ℂ) Q D₀.Point) (hφ : φ.IsLoop) (K : Move 𝓘(ℝ, ℂ) (ℝ × Q) D.Point)
    {R₀ : ℝ} (hR₀ : ∀ t q x, R₀ ≤ ‖q‖ → K.toFun ((t, q), x) = x)
    (h1 : ∀ q y, K.toFun ((1, q), F.toFun y) = F.toFun (φ.toFun (q, y)))
    (h0 : ∃ W, IsOpen W ∧ D.line (F.onGate e) ⊆ W ∧
      ∀ q, ∀ x ∈ W, K.toFun ((0, q), x) = x) :
    ∃ φ₂ : Move 𝓘(ℝ, ℂ) Q D₀.Point, φ.Homotopic φ₂ ∧
      ∃ W, IsOpen W ∧ D₀.line e ⊆ W ∧ ∀ q, ∀ y ∈ W, φ₂.toFun (q, y) = y := by
  obtain ⟨W, hW, hWα, hWK⟩ := h0
  obtain ⟨Rφ, hRφ⟩ := hφ
  set R₁ := max R₀ Rφ
  have hFinj : Injective F.toFun := F.injective_toFun fun _ _ _ => Subsingleton.elim _ _
  -- the covering
  set R := range F.onGate
  have hR : ∀ g ∈ R, D.mate g ∈ R := by
    rintro _ ⟨g, rfl⟩
    exact ⟨D₀.mate g, (F.mate_onGate g).symm⟩
  have hF : ∀ g, F.onGate g ∈ R := fun g => mem_range_self g
  obtain ⟨j₀⟩ : Nonempty D.Sheet := ⟨F.onSheet (Classical.arbitrary _)⟩
  let π := D.treeProj R hR j₀
  let ι := F.toTree hR hF
  have hιinj : Injective ι.toFun := F.injective_toTree hR hF
  have hπι : ∀ p, π.toFun (ι.toFun p) = F.toFun p := F.treeProj_toTree hR j₀ hF
  have hιemb : IsOpenEmbedding ι.toFun :=
    ι.isLocalDiffeomorph_toFun.isLocalHomeomorph.isOpenEmbedding_of_injective hιinj
  have hFemb : IsOpenEmbedding F.toFun :=
    F.isLocalDiffeomorph_toFun.isLocalHomeomorph.isOpenEmbedding_of_injective hFinj
  have : SigmaCompactSpace (D.tree R hR).Point := by
    have : LocallyCompactSpace (D.tree R hR).Point := ChartedSpace.locallyCompactSpace ℂ _
    infer_instance
  have : LocallyCompactSpace (D.tree R hR).Point := ChartedSpace.locallyCompactSpace ℂ _
  have : LocallyCompactSpace D₀.Point := ChartedSpace.locallyCompactSpace ℂ _
  -- the homotopy from the identity, and its lift
  obtain ⟨κ, hκ⟩ := exists_normalised K
  have hκ0 : ∀ q x, κ.toFun ((0, q), x) = x := fun q x => by rw [hκ, K.right_inv]
  have hκR : ∀ t q x, R₁ ≤ ‖q‖ → κ.toFun ((t, q), x) = x := fun t q x hq => by
    have hi : K.invFun ((0, q), x) = x := by
      conv_lhs => rw [← hR₀ 0 q x (le_of_max_le_left hq), K.left_inv]
    rw [hκ, hi, hR₀ t q x (le_of_max_le_left hq)]
  obtain ⟨C, hC, hκC⟩ := κ.exists_support
  obtain ⟨L, L', hL, hL', hL'L, hLL', hLπ, hL0, hLrest⟩ :=
    κ.exists_lift (π.isCoveringMap_toFun (D.isCovering_treeProj R hR j₀))
      π.isLocalDiffeomorph_toFun hκ0
  have hLR : ∀ u q y, R₁ ≤ ‖q‖ → L ((u, q), y) = y := fun u q y hq =>
    hLrest q y (fun s => hκR s q _ hq) u
  -- at time one the lift is the family of the smaller surface near the line
  set W₀ := F.toFun ⁻¹' W
  have hW₀ : IsOpen W₀ := hW.preimage F.contMDiff_toFun.continuous
  have hW₀α : D₀.line e ⊆ W₀ := fun p hp =>
    hWα (F.image_line (hint e) ▸ mem_image_of_mem _ hp)
  have hend : ∀ q, ∀ y ∈ W₀, L ((1, q), ι.toFun y) = ι.toFun (φ.toFun (q, y)) := by
    intro q y hy
    obtain ⟨q₀, hq₀⟩ := NormedSpace.exists_lt_norm ℝ Q R₁
    have hc := (π.isCoveringMap_toFun (D.isCovering_treeProj R hR j₀)).eq_of_comp_eq
      (g₁ := fun q => L ((1, q), ι.toFun y)) (g₂ := fun q => ι.toFun (φ.toFun (q, y)))
      (hL.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const))
      (ι.contMDiff_toFun.continuous.comp
        (φ.contMDiff_toFun.continuous.comp (continuous_id.prodMk continuous_const)))
      (funext fun q => by
        have hi : K.invFun ((0, q), F.toFun y) = F.toFun y := by
          conv_lhs => rw [← hWK q _ hy, K.left_inv]
        simp only [comp_apply, hLπ, hπι, Real.smoothTransition.one, hκ, hi, h1]) q₀ (by
        show L ((1, q₀), ι.toFun y) = ι.toFun (φ.toFun (q₀, y))
        rw [hLR 1 q₀ _ hq₀.le, hRφ q₀ y ((le_max_right _ _).trans hq₀.le)])
    exact congrFun hc q
  -- a compact part of the line
  set A := F.toFun ⁻¹' (C ∩ D.line (F.onGate e))
  have hlineF : D.line (F.onGate e) ⊆ range F.toFun := by
    rw [← F.image_line (hint e)]
    exact image_subset_range _ _
  have hA : IsCompact A := hFemb.isInducing.isCompact_preimage'
    (hC.inter_right (D.isClosed_line _)) (inter_subset_right.trans hlineF)
  have hAα : A ⊆ W₀ := fun y hy => hWα hy.2
  obtain ⟨J, hJ, hAJ, hJW⟩ := exists_compact_between hA hW₀ hAα
  -- extension and absorption
  set Cx : Set ((ℝ × Q) × (D.tree R hR).Point) :=
    (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Q) R₁) ×ˢ (ι.toFun '' J)
  have hCx : IsCompact Cx := (isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    (hJ.image ι.contMDiff_toFun.continuous)
  let G : ((ℝ × Q) × (D.tree R hR).Point) ≃ₘ⟮𝓘(ℝ, ℝ × Q).prod 𝓘(ℝ, ℂ),
      𝓘(ℝ, ℝ × Q).prod 𝓘(ℝ, ℂ)⟯ ((ℝ × Q) × (D.tree R hR).Point) :=
    { toFun := fun w => (w.1, L w)
      invFun := fun w => (w.1, L' w)
      left_inv := fun w => Prod.ext rfl (hL'L w.1 w.2)
      right_inv := fun w => Prod.ext rfl (hLL' w.1 w.2)
      contMDiff_toFun := contMDiff_fst.prodMk hL
      contMDiff_invFun := contMDiff_fst.prodMk hL' }
  obtain ⟨Ξ, hΞ0, hΞC, hΞrest⟩ := exists_move_extending isOpen_univ hL.contMDiffOn
    G.injective.injOn (fun w _ => G.isLocalDiffeomorph w) hCx (subset_univ _)
  have hΞR : ∀ u q y, R₁ ≤ ‖q‖ → Ξ.toFun ((u, q), y) = y := fun u q y hq =>
    hΞrest q y (fun s z _ _ => Eventually.of_forall fun s' => by
      rw [hLR s' q z hq, hLR s q z hq]) u
  obtain ⟨S, hS, hΞS⟩ := Ξ.exists_support
  set K₀ := ι.toFun '' J ∪
    ι.toFun '' (φ.toFun '' (Metric.closedBall (0 : Q) R₁ ×ˢ J))
  have hK₀ : IsCompact K₀ := (hJ.image ι.contMDiff_toFun.continuous).union
    ((((isCompact_closedBall _ _).prod hJ).image φ.contMDiff_toFun.continuous).image
      ι.contMDiff_toFun.continuous)
  obtain ⟨pv, Lp, hLp, hLK, hp'L, hp'S⟩ := exists_absorb (P := ℝ × Q) (F := F) (hF := hF)
    (hR := hR) subset_rfl (fun g => (hint g).le) hS hK₀
    (union_subset (image_subset_range _ _) (image_subset_range _ _))
  let G₁ := (pv.comap (fun _ => 0) contDiff_const).mul
    (Ξ.mul (pv.comap (fun _ => 0) contDiff_const).symm)
  have hG₁S : ∀ w, ∀ x ∉ (fun x => pv.toFun (0, x)) '' S, G₁.toFun (w, x) = x := by
    intro w x hx
    change pv.toFun (0, Ξ.toFun (w, pv.invFun (0, x))) = x
    rw [hΞS w _ fun h => hx ⟨_, h, pv.right_inv 0 x⟩, pv.right_inv]
  obtain ⟨G₂, hG₂, -⟩ := Move.exists_restrict (f := G₁) hιinj ι.isLocalDiffeomorph_toFun
    (hS.image (pv.contMDiff_toFun.continuous.comp (continuous_const.prodMk continuous_id)))
    (by rintro _ ⟨x, hx, rfl⟩; exact hp'S 0 x hx) hG₁S
  -- the new family
  let g := G₂.comap (fun q : Q => ((1 : ℝ), q)) (contDiff_const.prodMk contDiff_id)
  have hG₂R : ∀ u q y, R₁ ≤ ‖q‖ → G₂.toFun ((u, q), y) = y := fun u q y hq => hιinj <| by
    rw [hG₂]
    change pv.toFun (0, Ξ.toFun ((u, q), pv.invFun (0, ι.toFun y))) = ι.toFun y
    rw [hΞR u q _ hq, pv.right_inv]
  have hG₂0 : ∀ q y, G₂.toFun ((0, q), y) = y := fun q y => hιinj <| by
    rw [hG₂]
    change pv.toFun (0, Ξ.toFun ((0, q), pv.invFun (0, ι.toFun y))) = ι.toFun y
    rw [hΞ0, pv.right_inv]
  refine ⟨g.symm.mul φ, ⟨G₂.symm.mul (φ.comap Prod.snd contDiff_snd), fun q y => ?_,
    fun q y => rfl, R₁, fun u q y hq => ?_⟩,
    W₀ ∩ (interior J ∪ F.toFun ⁻¹' Cᶜ) ∩ ι.toFun ⁻¹' Lpᶜ, ?_, ?_, fun q y hy => ?_⟩
  · change G₂.invFun ((0, q), φ.toFun (q, y)) = φ.toFun (q, y)
    conv_lhs => rw [← hG₂0 q (φ.toFun (q, y)), G₂.left_inv]
  · change G₂.invFun ((u, q), φ.toFun (q, y)) = y
    rw [hRφ q y ((le_max_right _ _).trans hq)]
    conv_lhs => rw [← hG₂R u q y hq, G₂.left_inv]
  · exact (hW₀.inter (isOpen_interior.union
      (hC.isClosed.isOpen_compl.preimage F.contMDiff_toFun.continuous))).inter
      (hLp.isClosed.isOpen_compl.preimage ι.contMDiff_toFun.continuous)
  · intro p hp
    refine ⟨⟨hW₀α hp, ?_⟩, fun h => ?_⟩
    · by_cases h : F.toFun p ∈ C
      · exact Or.inl (hAJ ⟨h, F.image_line (hint e) ▸ mem_image_of_mem _ hp⟩)
      · exact Or.inr h
    · refine (hLK _ h).2 (mem_range_self p) ?_
      obtain ⟨x, hx, rfl⟩ := hp
      exact height_of_mem_line ⟨x, ι.interval_subset e hx, (ι.toFun_linePoint hx).symm⟩
  obtain ⟨⟨hyW, hyJ⟩, hyL⟩ := hy
  have hend' := hend q y hyW
  -- the absorption fixes the point and its image
  have hp'fix : ∀ x ∉ Lp, pv.invFun (0, x) = x := fun x hx => pv.invFun_eq_self hp'L hx
  have key : Ξ.toFun ((1, q), ι.toFun y) = ι.toFun (φ.toFun (q, y)) ∧
      ι.toFun (φ.toFun (q, y)) ∉ Lp := by
    by_cases hq : R₁ ≤ ‖q‖
    · rw [hRφ q y ((le_max_right _ _).trans hq), hΞR 1 q _ hq]
      exact ⟨rfl, hyL⟩
    push Not at hq
    have hqB : q ∈ Metric.closedBall (0 : Q) R₁ := mem_closedBall_zero_iff.2 hq.le
    rcases hyJ with hJy | hCy
    · refine ⟨?_, fun h => (hLK _ h).1 (Or.inr ⟨_, ⟨(q, y), ⟨hqB, interior_subset hJy⟩, rfl⟩, rfl⟩)⟩
      have h2 := hΞC q (ι.toFun y) (fun s hs =>
        ⟨⟨hs, hqB⟩, mem_image_of_mem _ (interior_subset hJy)⟩) 1
      rw [hL0 0 q _ le_rfl, Real.smoothTransition.one] at h2
      exact h2.trans hend'
    · have hrest : ∀ u, L ((u, q), ι.toFun y) = ι.toFun y := hLrest q _ fun s => by
        rw [hπι]
        exact hκC _ _ hCy
      have hφy : φ.toFun (q, y) = y := hιinj (hend'.symm.trans (hrest 1))
      rw [hφy]
      refine ⟨hΞrest q _ (fun s z _ hz => Eventually.of_forall fun s' => ?_) 1, hyL⟩
      have hzy : z = ι.toFun y := by
        rw [← hL'L (s, q) z, hz]
        conv_lhs => rw [← hrest s]
        exact hL'L _ _
      rw [hzy, hrest, hrest]
  change g.invFun (q, φ.toFun (q, y)) = y
  have hG₂y : G₂.toFun ((1, q), y) = φ.toFun (q, y) := hιinj <| by
    rw [hG₂]
    change pv.toFun (0, Ξ.toFun ((1, q), pv.invFun (0, ι.toFun y))) = ι.toFun (φ.toFun (q, y))
    rw [hp'fix _ hyL, key.1, hp'L 0 _ key.2]
  change G₂.invFun ((1, q), φ.toFun (q, y)) = y
  rw [← hG₂y, G₂.left_inv]

end StableMappingClass.EarleEells.GateData
