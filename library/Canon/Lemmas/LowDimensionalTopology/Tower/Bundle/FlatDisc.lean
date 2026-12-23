/-
The defect of a flat disc is bounded.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatEuler
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CornerLabels
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Manifold3.EssentialDisc
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The defect of a flat disc

Over a disc the band ends are two discs.  The closures of the classes of polygons meet only in
corners, and a disc less finitely many points is connected, so there are at most two classes; the
alternating count is two.

## Main results

* `LowDimensionalTopology.Tower.card_endClass_le_two`: at most two classes.
* `LowDimensionalTopology.Tower.flatDefect_le_four`: the defect of a disc is at most four.
* `LowDimensionalTopology.Tower.flatDefect_le_four_of_isEssentialDisc`: the same for an essential disc of
  the space of a list.
-/

open Set Metric Manifold3 NormalSurface NormalSurfaces NormalSurfaces.Haken
  NormalSurfaces.Haken.Hierarchy NormalSurfaces.Retriangulate TetrahedralGluing

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A closed disc less finitely many points is connected. -/
theorem isPreconnected_closedBall_diff {F : Set ℂ} (hF : F.Finite) :
    IsPreconnected (closedBall (0 : ℂ) 1 \ F) := by
  let u : ℂ ≃ₜ ball (0 : ℂ) 1 := Homeomorph.unitBall
  have hinj : Function.Injective fun z : ℂ => (u z : ℂ) :=
    Subtype.val_injective.comp u.injective
  have hopen : IsPreconnected (ball (0 : ℂ) 1 ∩ Fᶜ) := by
    have hpre := ((hF.preimage hinj.injOn).countable.isPathConnected_compl_of_one_lt_rank
      (E := ℂ) (by simp [Complex.rank_real_complex])).isConnected.isPreconnected.image
      (fun z : ℂ => (u z : ℂ)) (continuous_subtype_val.comp u.continuous).continuousOn
    rwa [← preimage_compl, image_preimage_eq_range_inter,
      show range (fun z : ℂ => (u z : ℂ)) = ball (0 : ℂ) 1 by
        rw [show (fun z : ℂ => (u z : ℂ)) = Subtype.val ∘ u from rfl,
          range_comp, u.surjective.range_eq, image_univ, Subtype.range_coe]] at hpre
  refine hopen.subset_closure (fun z hz => ⟨ball_subset_closedBall hz.1, hz.2⟩) ?_
  have hdense : Dense Fᶜ := (hF.countable.dense_compl ℝ)
  calc closedBall (0 : ℂ) 1 \ F ⊆ closedBall 0 1 := sdiff_subset
    _ = closure (ball 0 1) := (closure_ball 0 one_ne_zero).symm
    _ ⊆ closure (ball 0 1 ∩ Fᶜ) :=
      closure_minimal (hdense.open_subset_closure_inter isOpen_ball) isClosed_closure

variable {τ : Type} [Finite τ] {x : τ × Fin 10 → ℕ} {N : ℕ} {V : τ → Fin 4 → Fin N}

/-- **A flat disc has at most two classes of polygons.** -/
theorem card_endClass_le_two (h : IsLabelledNumbers V x)
    (e : placedBand V x {0} ≃ₜ closedBall (0 : ℂ) 1) : Nat.card (EndClass V x) ≤ 2 := by
  classical
  have : Fintype (CutFace V x) := Fintype.ofFinite _
  have : Finite (endFaces V x 2) := (endFaces_finite 2).to_subtype
  obtain ⟨g⟩ := nonempty_endWeights_homeomorph h e
  let cls : endFaces V x 2 → EndClass V x := Quotient.mk _
  let face : endFaces V x 2 → CutFace V x := fun C => ⟨C.1, C.2.1⟩
  let part : EndClass V x → Set (CutFace V x → ℝ) := fun K =>
    ⋃ C ∈ {C : endFaces V x 2 | cls C = K}, {y | ∀ a : CutFace V x, ¬a.1 ⊆ C.1 → y a = 0}
  have hmem : ∀ {y K}, y ∈ part K ↔
      ∃ C, cls C = K ∧ ∀ a : CutFace V x, ¬a.1 ⊆ C.1 → y a = 0 := fun {y K} => by
    simp [part]
  have hclosed : ∀ K, IsClosed (part K) := fun K => (Set.toFinite _).isClosed_biUnion fun C _ => by
    rw [show {y : CutFace V x → ℝ | ∀ a : CutFace V x, ¬a.1 ⊆ C.1 → y a = 0} =
      ⋂ a ∈ {a : CutFace V x | ¬a.1 ⊆ C.1}, (fun y => y a) ⁻¹' {0} by ext; simp]
    exact isClosed_biInter fun a _ => isClosed_singleton.preimage (continuous_apply a)
  have hcover : ∀ y ∈ endWeights (V := V) (x := x), ∃ K, y ∈ part K := by
    rintro y ⟨hy, hband⟩
    obtain ⟨a₀, -, ha₀⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (hy.1.2.trans_ne one_ne_zero)
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun a => y a ≠ 0)
      (fun a => a.1.card) ⟨a₀, by simp [ha₀]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmax
    obtain ⟨k, hk⟩ := exists_mem_endFaces h a (hband a ha)
    obtain ⟨D, hD, haD⟩ := exists_polygon_above h hk
    refine ⟨cls ⟨D, hD⟩, hmem.2 ⟨⟨D, hD⟩, rfl, fun b hb => by_contra fun g => hb ?_⟩⟩
    rcases hy.2.2 b a g ha with hsub | hsub
    · exact hsub.trans haD
    · rw [← Finset.eq_of_subset_of_card_le hsub (hmax b g)]
      exact haD
  -- two parts meet in corners alone
  set corners : Set (CutFace V x → ℝ) :=
    (fun a => Pi.single a (1 : ℝ)) '' {a : CutFace V x | a.1 ∈ endFaces V x 0} with hcorners
  have hsep : ∀ y ∈ endWeights (V := V) (x := x), y ∉ corners → ∀ K K', y ∈ part K →
      y ∈ part K' → K = K' := by
    rintro y ⟨hy, hband⟩ hnc K K' hK hK'
    obtain ⟨C, rfl, hC⟩ := hmem.1 hK
    obtain ⟨C', rfl, hC'⟩ := hmem.1 hK'
    by_contra hne
    have hzero : ∀ a, y a ≠ 0 → a.1 ∈ endFaces V x 0 := fun a ha => by
      have hs : a.1 ⊆ C.1 := by_contra fun g => ha (hC a g)
      have hs' : a.1 ⊆ C'.1 := by_contra fun g => ha (hC' a g)
      obtain ⟨k, hk⟩ := exists_mem_endFaces h a (hband a ha)
      rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl | rfl | rfl
      · exact hk
      · exact absurd (Quotient.sound (Relation.EqvGen.rel _ _ ⟨a.1, hk, hs, hs'⟩)) hne
      · refine absurd (congrArg cls (Subtype.ext ?_)) hne
        exact ((eq_of_endFaces_subset h hk C.2 hs).2 rfl).symm.trans
          ((eq_of_endFaces_subset h hk C'.2 hs').2 rfl)
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hy.1.2.trans_ne one_ne_zero)
    have honly : ∀ b, b ≠ a → y b = 0 := fun b hb => by_contra fun g => hb (Subtype.ext (by
      rcases hy.2.2 b a g ha with hsub | hsub
      · exact (eq_of_endFaces_subset h (hzero b g) (hzero a ha) hsub).2 rfl
      · exact ((eq_of_endFaces_subset h (hzero a ha) (hzero b g) hsub).2 rfl).symm))
    refine hnc ⟨a, hzero a ha, ?_⟩
    have h1 : y a = 1 := by
      rw [← hy.1.2, Finset.sum_eq_single a (fun b _ hb => honly b hb) (by simp)]
    funext b
    by_cases hb : b = a
    · subst hb; simp [h1]
    · simp [Pi.single_eq_of_ne hb, honly b hb]
  choose class' hclass using hcover
  have hfin : ∀ s : Bool, (((fun z => (g (bif s then .inl z else .inr z)).1) ⁻¹' corners) :
      Set (closedBall (0 : ℂ) 1)).Finite := fun s => (Set.toFinite _).preimage
    (Set.injOn_of_injective (Subtype.val_injective.comp (g.injective.comp (by
      cases s
      exacts [Sum.inr_injective, Sum.inl_injective]))))
  -- the class is constant on each disc off the corners
  have hconst : ∀ (s : Bool) (z z' : closedBall (0 : ℂ) 1),
      (g (bif s then .inl z else .inr z)).1 ∉ corners →
      (g (bif s then .inl z' else .inr z')).1 ∉ corners →
        class' _ (g (bif s then .inl z else .inr z)).2 =
          class' _ (g (bif s then .inl z' else .inr z')).2 := by
    intro s z z' hz hz'
    set φ : closedBall (0 : ℂ) 1 → endWeights (V := V) (x := x) :=
      fun z => g (bif s then .inl z else .inr z) with hφ
    have hcont : Continuous φ := by
      cases s
      exacts [g.continuous.comp continuous_inr, g.continuous.comp continuous_inl]
    let X : Set ℂ := closedBall (0 : ℂ) 1 \ Subtype.val '' (Subtype.val ∘ φ ⁻¹' corners)
    have hin : ∀ z : closedBall (0 : ℂ) 1, (φ z).1 ∉ corners → (z : ℂ) ∈ X := fun z hz =>
      ⟨z.2, fun ⟨w, hw, he⟩ => hz (Subtype.ext he ▸ hw)⟩
    have : PreconnectedSpace X := Subtype.preconnectedSpace
      (isPreconnected_closedBall_diff ((hfin s).image _))
    let ψ : X → endWeights (V := V) (x := x) := fun w => φ ⟨w.1, w.2.1⟩
    have hψ : Continuous ψ := hcont.comp (continuous_subtype_val.subtype_mk _)
    have hoff : ∀ w, (ψ w).1 ∉ corners := fun w hw => w.2.2 ⟨_, hw, rfl⟩
    let f : X → EndClass V x := fun w => class' _ (ψ w).2
    have hfib : ∀ K, f ⁻¹' {K} = (fun w => (ψ w).1) ⁻¹' part K := fun K => by
      ext w
      exact ⟨fun hw => (show f w = K from hw) ▸ hclass _ (ψ w).2,
        fun hw => hsep _ (ψ w).2 (hoff w) _ _ (hclass _ (ψ w).2) hw⟩
    have hloc : IsLocallyConstant f := IsLocallyConstant.iff_isOpen_fiber.2 fun K => by
      have : f ⁻¹' {K} = (⋃ K' ∈ {K' | K' ≠ K}, f ⁻¹' {K'})ᶜ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq, not_exists]
        exact ⟨fun hw K' hne g => hne (g.symm.trans hw), fun hw => by_contra fun g => hw _ g rfl⟩
      rw [this]
      refine ((Set.toFinite _).isClosed_biUnion fun K' _ => ?_).isOpen_compl
      rw [hfib]
      exact (hclosed K').preimage (continuous_subtype_val.comp hψ)
    exact hloc.apply_eq_of_preconnectedSpace ⟨z, hin z hz⟩ ⟨z', hin z' hz'⟩
  -- so each class is that of one of the two discs
  have hsingle : ∀ C : endFaces V x 2, ∃ (s : Bool) (z : closedBall (0 : ℂ) 1),
      (g (bif s then .inl z else .inr z)).1 ∉ corners ∧
        class' _ (g (bif s then .inl z else .inr z)).2 = cls C := by
    intro C
    have hband : Pi.single (face C) (1 : ℝ) ∈ endWeights (V := V) (x := x) := by
      have hs : ∀ a, (Pi.single (face C) (1 : ℝ) : CutFace V x → ℝ) a ≠ 0 → a = face C :=
        fun a ha => by_contra fun g => ha (Pi.single_eq_of_ne g _)
      exact ⟨⟨single_mem_stdSimplex ℝ _, fun a _ => a.2, fun a b ha hb =>
        Or.inl (by rw [hs a ha, hs b hb])⟩, fun a ha => hs a ha ▸ C.2.2.1⟩
    have hnc : Pi.single (face C) (1 : ℝ) ∉ corners := fun ⟨a, ha, he⟩ => by
      obtain rfl : a = face C := by_contra fun g => by
        have := congrFun he a
        simp [Pi.single_eq_of_ne g] at this
      exact absurd (eq_of_mem_endFaces C.2 ha) (by decide)
    obtain ⟨z | z, hz⟩ := g.surjective ⟨_, hband⟩
    · refine ⟨true, z, ?_⟩
      simp only [cond_true, hz]
      exact ⟨hnc, hsep _ hband hnc _ _ (hclass _ hband) (hmem.2 ⟨C, rfl, fun a ha =>
        Pi.single_eq_of_ne (fun g' => ha (by rw [g'])) _⟩)⟩
    · refine ⟨false, z, ?_⟩
      simp only [cond_false, hz]
      exact ⟨hnc, hsep _ hband hnc _ _ (hclass _ hband) (hmem.2 ⟨C, rfl, fun a ha =>
        Pi.single_eq_of_ne (fun g' => ha (by rw [g'])) _⟩)⟩
  choose side pt hpt hside using fun K : EndClass V x => hsingle K.out
  refine (Nat.card_le_card_of_injective side fun K K' he => ?_).trans (by simp)
  have hK := hside K
  have hK' := hside K'
  have hp' := hpt K'
  rw [show cls K.out = K from Quotient.out_eq K] at hK
  rw [show cls K'.out = K' from Quotient.out_eq K', ← he] at hK'
  rw [← he] at hp'
  rw [← hK, ← hK']
  exact hconst _ _ _ (hpt K) hp'

/-- **The defect of a flat disc is at most four.** -/
theorem flatDefect_le_four (h : IsLabelledNumbers V x)
    (e : placedBand V x {0} ≃ₜ closedBall (0 : ℂ) 1) : flatDefect V x ≤ 4 := by
  have h₁ := ncard_endFaces_eq_two h e
  have h₂ := card_endClass_le_two h e
  unfold flatDefect
  omega

/-- **The defect of an essential flat disc of the space of a list is at most four.** -/
theorem flatDefect_le_four_of_isEssentialDisc {d : ℕ × List (List ℕ)}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hd : IsTetrahedronList d)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hy : IsLabelledNumbers V y) (hD : IsEssentialDisc (flatSet V y)) :
    flatDefect V y ≤ 4 := by
  obtain ⟨V', hV', -, -, -, -, hplace⟩ := exists_cornerLabels hd
  obtain rfl : V = V' := funext fun t => funext fun b => Fin.ext ((hV t b).symm.trans (hV' t b))
  obtain ⟨⟨f, hf, hrange, -⟩, -⟩ := hD
  have hband : range (Subtype.val ∘ f) = placedBand V y {0} := by
    rw [range_comp, hrange]
    ext z
    constructor
    · rintro ⟨p, ⟨t, u, hu, he⟩, rfl⟩
      exact mem_iUnion.2 ⟨t, u, hu, he⟩
    · intro hz
      obtain ⟨t, u, hu, rfl⟩ := mem_iUnion.1 hz
      refine ⟨⟨placeMap V t u, ?_⟩, ⟨t, u, hu, rfl⟩, rfl⟩
      rw [hplace]
      simp only [mem_iUnion, image_univ, Set.mem_range]
      exact ⟨t, u, rfl⟩
  exact flatDefect_le_four hy ((Topology.IsEmbedding.subtypeVal.comp hf).toHomeomorph.trans
    (Homeomorph.setCongr hband)).symm

end LowDimensionalTopology.Tower
