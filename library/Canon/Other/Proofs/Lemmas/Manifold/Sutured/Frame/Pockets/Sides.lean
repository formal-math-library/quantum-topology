import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSideOfRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.BoundedSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Groups
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Incompressible

/-!
# What a group without sutures and cores cuts off

In a taut piece the rim of a group that meets neither sutures nor cores bounds a disc in the edge
off the sutures. With the group it bounds a part of the piece, which holds no core. So this part
lies on the other side of the group than the pocket and its piece.

## Main results

* `Canon.Sutured.Frame.IsPocket.exists_groupSide`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.IsPocket

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}
  {n : ℕ} {arc part : Fin n → Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
  (hd : Disjoint R (discSet P F.core F.disc)) (A : F.HasOuterParts φ z arc part)
include h hφ hpos hd A

/-- Off a group the side read by the constraint and the pocket is locally constant near it. -/
private theorem eventually_side_const {e : N → ℝ} (he : Continuous e)
    (heA : ∀ x ∈ discSet P F.core F.disc, e =ᶠ[𝓝 x] fun y => s * (F.disc y).im)
    (hepos : ∀ x ∈ closure R ∩ φ ⁻¹' {1}, x ∉ closure (F.openPiece φ z) → 0 < e x)
    {x y : N} (hy : y ∈ patchGroup φ R arc part x) (hcore : ∀ i, F.core i y < 0) :
    ∀ᶠ v in 𝓝 y, 0 ≤ P.height v → v ∉ patchGroup φ R arc part x →
      ∀ᶠ w in 𝓝 v, 0 ≤ P.height w →
        (0 < e w ∧ w ∉ closure R ↔ 0 < e v ∧ v ∉ closure R) := by
  have hv : Continuous fun w => σ * (φ w).im :=
    continuous_const.mul (Complex.continuous_im.comp hφ.contMDiff.continuous)
  have hσ : σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  -- it suffices to treat the closure of the pocket on the positive side and the zeros
  have key : ∀ v, 0 ≤ P.height v →
      (0 < e v → v ∈ closure R → ∀ᶠ w in 𝓝 v, 0 ≤ P.height w → w ∈ closure R) →
      (e v = 0 → ∀ᶠ w in 𝓝 v, 0 ≤ P.height w → 0 < e w → w ∈ closure R) →
      ∀ᶠ w in 𝓝 v, 0 ≤ P.height w →
        (0 < e w ∧ w ∉ closure R ↔ 0 < e v ∧ v ∉ closure R) := by
    intro v _ hin hzero
    rcases lt_trichotomy (e v) 0 with h0 | h0 | h0
    · filter_upwards [he.continuousAt.eventually_lt_const h0] with w hw _
      exact iff_of_false (fun h => lt_asymm h.1 hw) (fun h => lt_asymm h.1 h0)
    · filter_upwards [hzero h0] with w hw hw0
      exact iff_of_false (fun h => h.2 (hw hw0 h.1)) fun h => h.1.ne' h0
    · by_cases hvR : v ∈ closure R
      · filter_upwards [hin h0 hvR] with w hw hw0
        exact iff_of_false (fun h => h.2 (hw hw0)) fun h => h.2 hvR
      · filter_upwards [he.continuousAt.eventually_const_lt h0,
          isClosed_closure.isOpen_compl.mem_nhds hvR] with w hw hw' _
        exact iff_of_true ⟨hw, hw'⟩ ⟨h0, hvR⟩
  have harc : ∀ {j}, arc j ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x → y ∈ arc j →
      ∀ᶠ v in 𝓝 y, 0 ≤ P.height v → v ∉ patchGroup φ R arc part x →
        ∀ᶠ w in 𝓝 v, 0 ≤ P.height w →
          (0 < e w ∧ w ∉ closure R ↔ 0 < e v ∧ v ∉ closure R) := by
    intro j hjC hyj
    have hyK := A.arc_subset_closure j hyj
    have hy1 := A.eq_one_of_mem_arc hyj
    have hyS := A.part_subset_discSet j (A.arc_subset_part j hyj)
    filter_upwards [h.eventually_mem_group_arc hφ hpos hd A hjC hyj,
      (F.eventually_mem_discSet_iff hyS), (heA y hyS).eventually_nhds,
      (h.eventually_mem_closure_arc hφ hpos hyK hy1).eventually_nhds]
      with v hvT hvS hve hvR hv0 hvn
    have hve' : e v = s * (F.disc v).im := hve.self_of_nhds
    have hout : σ * (φ v).im < 0 → ∀ᶠ w in 𝓝 v, 0 ≤ P.height w → 0 < e w → w ∈ closure R := by
      intro hlt
      filter_upwards [hv.continuousAt.eventually_lt_const hlt, hve, hvR] with w hw hwe hwR hw0 hwp
      exact hwR.2 ⟨hw0, le_of_lt hw, by rw [← show e w = s * (F.disc w).im from hwe]; exact hwp.le⟩
    have hne : 0 ≤ s * (F.disc v).im → σ * (φ v).im ≠ 0 := fun hsd hv' =>
      hvn (hvT.2 (.inl ⟨(mul_eq_zero.1 hv').resolve_left hσ, hv0, hsd⟩))
    refine key v hv0 (fun hep hvc => ?_) fun he0 => hout ?_
    · have hlt : σ * (φ v).im < 0 :=
        lt_of_le_of_ne (hvR.self_of_nhds.1 hvc).2.1 (hne (hve' ▸ hep.le))
      filter_upwards [hout hlt, he.continuousAt.eventually_const_lt hep] with w hw hwe hw0
      exact hw hw0 hwe
    · rw [hve'] at he0
      have hvS' : v ∈ discSet P F.core F.disc :=
        hvS.2 ⟨hv0, fun i hi => absurd hi (hcore i).ne, (mul_eq_zero.1 he0).resolve_left hs⟩
      exact not_le.1 fun hle => hvn (hvT.2 (.inr ⟨hvS', hle⟩))
  rcases hy with hy | hy
  · by_cases hyK : y ∈ closure (F.openPiece φ z)
    · obtain ⟨j, hyj, hjC⟩ := h.exists_arc_of_mem_patch hφ A hy hyK
      exact harc hjC hyj
    · have hyG := connectedComponentIn_subset _ _ hy
      filter_upwards [h.eventually_mem_group_patch hφ hpos hd A hy hyK,
        he.continuousAt.eventually_const_lt (hepos y hyG hyK),
        (h.eventually_mem_closure_sheet hφ hpos hyG.1 hyG.2 hyK).eventually_nhds]
        with v hvT hve hvR hv0 hvn
      refine key v hv0 (fun _ hvc => ?_) fun he0 => absurd he0 hve.ne'
      have hlt : σ * (φ v).im < 0 := lt_of_le_of_ne (hvR.self_of_nhds.1 hvc).2 fun hv' =>
        hvn (hvT.2 ⟨(mul_eq_zero.1 hv').resolve_left hσ, hv0⟩)
      filter_upwards [hv.continuousAt.eventually_lt_const hlt, hvR] with w hw hwR hw0
      exact hwR.2 ⟨hw0, le_of_lt hw⟩
  · obtain ⟨j, hjC, hyj⟩ := mem_iUnion₂.1 hy
    by_cases hya : y ∈ arc j
    · exact harc hjC hya
    · have hyS := A.part_subset_discSet j hyj
      have hyR : y ∉ closure R := fun hR => hya (A.part_inter j ▸
        ⟨hyj, h.mem_closure_piece_of_mem_discSet hφ hpos hd hR hyS⟩)
      filter_upwards [h.eventually_mem_group_part hφ hpos hd A hjC hyj hya,
        F.eventually_mem_discSet_iff hyS, heA y hyS, isClosed_closure.isOpen_compl.mem_nhds hyR]
        with v hvT hvS hve hvR hv0 hvn
      refine key v hv0 (fun _ hvc => absurd hvc hvR) fun he0 => ?_
      rw [show e v = s * (F.disc v).im from hve] at he0
      exact absurd (hvT.2 (hvS.2
        ⟨hv0, fun i hi => absurd hi (hcore i).ne, (mul_eq_zero.1 he0).resolve_left hs⟩)) hvn

/-- The two sides of a group in the edge are connected near each point of its rim. -/
private theorem exists_edge_sides {e : N → ℝ}
    (heA : ∀ x ∈ discSet P F.core F.disc, e =ᶠ[𝓝 x] fun y => s * (F.disc y).im)
    (hepos : ∀ x ∈ closure R ∩ φ ⁻¹' {1}, x ∉ closure (F.openPiece φ z) → 0 < e x)
    (he : Continuous e) {x y : N} (hy : y ∈ patchGroup φ R arc part x) (hy0 : P.height y = 0)
    (hcore : ∀ i, F.core i y < 0) {rim : Set N}
    (hrim : ∀ v, P.height v = 0 → (v ∈ rim ↔ v ∈ patchGroup φ R arc part x)) :
    ∃ V ∈ 𝓝 y,
      IsPreconnected ((V ∩ P.edge ∩ {v | 0 < e v ∧ v ∉ closure R}) \ rim) ∧
      IsPreconnected ((V ∩ P.edge ∩ {v | 0 < e v ∧ v ∉ closure R}ᶜ) \ rim) := by
  set T := patchGroup φ R arc part x
  have hσ : σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  have hhalf : ∀ c : ℝ, Convex ℝ {a : ℝ | 0 < c * a} := fun c =>
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c)
  have hadh : ∀ c : ℝ, c ≠ 0 → (0 : ℝ) ∈ closure {a : ℝ | 0 < c * a} := fun c hc => by
    refine mem_closure_of_tendsto (f := fun t => t * c) (b := 𝓝[>] (0 : ℝ))
      (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul c)).mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    show 0 < c * (t * c)
    nlinarith [mul_pos ht (mul_self_pos.2 hc)]
  have hd' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun v => (F.disc v).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have harc : ∀ {j}, arc j ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x → y ∈ arc j →
      ∃ V ∈ 𝓝 y, IsPreconnected ((V ∩ P.edge ∩ {v | 0 < e v ∧ v ∉ closure R}) \ rim) ∧
        IsPreconnected ((V ∩ P.edge ∩ {v | 0 < e v ∧ v ∉ closure R}ᶜ) \ rim) := by
    intro j hjC hyj
    have hyK := A.arc_subset_closure j hyj
    have hy1 := A.eq_one_of_mem_arc hyj
    have hyS := A.part_subset_discSet j (A.arc_subset_part j hyj)
    obtain ⟨W, hW, hyW, hWU, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space (hφ.contMDiff_im.prodMk_space hd'))
      (hpos.transverse_edge y hyS hy0 hy1)
      ((h.eventually_mem_group_arc hφ hpos hd A hjC hyj).and ((F.eventually_mem_discSet_iff hyS).and
        ((heA y hyS).and (h.eventually_mem_closure_arc hφ hpos hyK hy1))))
    set G : N → ℝ × ℝ × ℝ := fun v => (P.height v, (φ v).im, (F.disc v).im)
    have hA' : ∀ v ∈ W, P.height v = 0 → (0 < e v ∧ v ∉ closure R ↔
        0 < σ * (φ v).im ∧ 0 < s * (F.disc v).im) := fun v hv hv0 => by
      obtain ⟨-, -, hve, hvR⟩ := hWU hv
      rw [show e v = s * (F.disc v).im from hve, hvR]
      exact ⟨fun h' => ⟨not_le.1 fun hle => h'.2 ⟨hv0.ge, hle, h'.1.le⟩, h'.1⟩,
        fun h' => ⟨h'.2, fun h'' => h''.2.1.not_gt h'.1⟩⟩
    have hT' : ∀ v ∈ W, P.height v = 0 → (v ∈ rim ↔
        (σ * (φ v).im = 0 ∧ 0 ≤ s * (F.disc v).im) ∨
          ((F.disc v).im = 0 ∧ 0 ≤ σ * (φ v).im)) := fun v hv hv0 => by
      obtain ⟨hvT, hvS, -, -⟩ := hWU hv
      rw [hrim v hv0, hvT, hvS, mul_eq_zero, or_iff_right hσ]
      exact or_congr ⟨fun h' => ⟨h'.1, h'.2.2⟩, fun h' => ⟨h'.1, hv0.ge, h'.2⟩⟩
        ⟨fun h' => ⟨h'.1.2.2, h'.2⟩,
          fun h' => ⟨⟨hv0.ge, fun i hi => absurd hi (hcore i).ne, h'.1⟩, h'.2⟩⟩
    refine ⟨W, hW.mem_nhds hyW, ?_, ?_⟩
    · convert (hbox ({0} ×ˢ {a | 0 < σ * a} ×ˢ {a | 0 < s * a})
        ((convex_singleton 0).prod ((hhalf σ).prod (hhalf s)))).1 using 1
      ext v
      refine ⟨fun ⟨⟨⟨hv, hv0⟩, hvA⟩, _⟩ => ⟨hv, hv0, (hA' v hv hv0).1 hvA⟩,
        fun ⟨hv, hv0, hvA⟩ => ⟨⟨⟨hv, hv0⟩, (hA' v hv hv0).2 hvA⟩, fun hr => ?_⟩⟩
      rcases (hT' v hv hv0).1 hr with h' | h'
      · exact hvA.1.ne' h'.1
      · exact (show 0 < s * (F.disc v).im from hvA.2).ne' (by rw [h'.1, mul_zero])
    · obtain ⟨h₁, hcl₁⟩ := hbox ({0} ×ˢ {a | 0 < -σ * a} ×ˢ (univ : Set ℝ))
        ((convex_singleton 0).prod ((hhalf (-σ)).prod convex_univ))
      obtain ⟨h₂, hcl₂⟩ := hbox ({0} ×ˢ (univ : Set ℝ) ×ˢ {a | 0 < -s * a})
        ((convex_singleton 0).prod (convex_univ.prod (hhalf (-s))))
      obtain ⟨w, hwW, hw0, hwσ, hws⟩ := closure_nonempty_iff.1 ⟨y,
        (hbox ({0} ×ˢ {a | 0 < -σ * a} ×ˢ {a | 0 < -s * a})
          ((convex_singleton 0).prod ((hhalf _).prod (hhalf _)))).2 y hyW (by
        rw [closure_prod_eq, closure_prod_eq]
        refine ⟨subset_closure hy0, ?_, ?_⟩
        · simpa [G, hy1] using hadh (-σ) (neg_ne_zero.2 hσ)
        · simpa [G, show F.disc y = 1 from hyS.2] using hadh (-s) (neg_ne_zero.2 hs))⟩
      convert h₁.union w (show w ∈ W ∩ G ⁻¹' ({0} ×ˢ {a : ℝ | 0 < -σ * a} ×ˢ (univ : Set ℝ)) from
          ⟨hwW, hw0, hwσ, mem_univ _⟩)
        (show w ∈ W ∩ G ⁻¹' ({0} ×ˢ (univ : Set ℝ) ×ˢ {a : ℝ | 0 < -s * a}) from
          ⟨hwW, hw0, mem_univ _, hws⟩) h₂ using 1
      ext v
      constructor
      · rintro ⟨⟨⟨hv, hv0⟩, hvA⟩, hvr⟩
        by_contra hno
        simp only [mem_union, not_or] at hno
        have hv1 : 0 ≤ σ * (φ v).im := by
          by_contra! hlt
          exact hno.1 ⟨hv, hv0, show 0 < -σ * (φ v).im by linarith, mem_univ _⟩
        have hv2 : 0 ≤ s * (F.disc v).im := by
          by_contra! hlt
          exact hno.2 ⟨hv, hv0, mem_univ _, show 0 < -s * (F.disc v).im by linarith⟩
        rcases hv1.lt_or_eq with h1 | h1
        · rcases hv2.lt_or_eq with h2 | h2
          · exact hvA ((hA' v hv hv0).2 ⟨h1, h2⟩)
          · exact hvr ((hT' v hv hv0).2 (.inr ⟨(mul_eq_zero.1 h2.symm).resolve_left hs, hv1⟩))
        · exact hvr ((hT' v hv hv0).2 (.inl ⟨h1.symm, hv2⟩))
      · rintro (⟨hv, hv0, hlt, -⟩ | ⟨hv, hv0, -, hlt⟩)
        · have hlt' : σ * (φ v).im < 0 := by
            linarith [show 0 < -σ * (φ v).im from hlt]
          refine ⟨⟨⟨hv, hv0⟩, fun hvA => lt_asymm hlt' ((hA' v hv hv0).1 hvA).1⟩, fun hr => ?_⟩
          rcases (hT' v hv hv0).1 hr with h' | h'
          exacts [hlt'.ne h'.1, hlt'.not_ge h'.2]
        · have hlt' : s * (F.disc v).im < 0 := by
            linarith [show 0 < -s * (F.disc v).im from hlt]
          refine ⟨⟨⟨hv, hv0⟩, fun hvA => lt_asymm hlt' ((hA' v hv hv0).1 hvA).2⟩, fun hr => ?_⟩
          rcases (hT' v hv hv0).1 hr with h' | h'
          · exact hlt'.not_ge h'.2
          · exact hlt'.ne (by rw [h'.1, mul_zero])
  -- off the arcs a line
  have hline : ∀ (g : N → ℝ) (c : ℝ), c ≠ 0 → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → g y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun v => (P.height v, g v)) y) →
      (∀ᶠ v in 𝓝 y, P.height v = 0 →
        (v ∈ T ↔ g v = 0) ∧ (0 < e v ∧ v ∉ closure R ↔ 0 < c * g v)) →
      ∃ V ∈ 𝓝 y, IsPreconnected ((V ∩ P.edge ∩ {v | 0 < e v ∧ v ∉ closure R}) \ rim) ∧
        IsPreconnected ((V ∩ P.edge ∩ {v | 0 < e v ∧ v ∉ closure R}ᶜ) \ rim) := by
    intro g c hc hg hgy hsurj hloc
    obtain ⟨W, hW, hyW, hWU, -, -, hbox⟩ :=
      exists_submersion_box (P.isCompactSide.contMDiff.prodMk_space hg) hsurj hloc
    refine ⟨W, hW.mem_nhds hyW, ?_, ?_⟩
    · convert (hbox ({0} ×ˢ {a | 0 < c * a}) ((convex_singleton 0).prod (hhalf c))).1 using 1
      ext v
      refine ⟨fun ⟨⟨⟨hv, hv0⟩, hvA⟩, _⟩ => ⟨hv, hv0, (hWU hv hv0).2.1 hvA⟩,
        fun ⟨hv, hv0, hlt⟩ => ⟨⟨⟨hv, hv0⟩, (hWU hv hv0).2.2 hlt⟩, fun hr => ?_⟩⟩
      replace hlt : 0 < c * g v := hlt
      rw [(hWU hv hv0).1.1 ((hrim v hv0).1 hr), mul_zero] at hlt
      exact lt_irrefl _ hlt
    · convert (hbox ({0} ×ˢ {a | 0 < -c * a}) ((convex_singleton 0).prod (hhalf _))).1 using 1
      ext v
      constructor
      · rintro ⟨⟨⟨hv, hv0⟩, hvA⟩, hvr⟩
        refine ⟨hv, hv0, show 0 < -c * g v from ?_⟩
        have h1 := not_lt.1 fun h' => hvA ((hWU hv hv0).2.2 h')
        have h2 : c * g v ≠ 0 := mul_ne_zero hc fun h' =>
          hvr ((hrim v hv0).2 ((hWU hv hv0).1.2 h'))
        linarith [lt_of_le_of_ne h1 h2]
      · rintro ⟨hv, hv0, hlt⟩
        have hlt' : c * g v < 0 := by linarith [show 0 < -c * g v from hlt]
        refine ⟨⟨⟨hv, hv0⟩, fun hvA => lt_asymm hlt' ((hWU hv hv0).2.1 hvA)⟩, fun hr => ?_⟩
        exact hlt'.ne (by rw [(hWU hv hv0).1.1 ((hrim v hv0).1 hr), mul_zero])
  rcases hy with hy | hy
  · by_cases hyK : y ∈ closure (F.openPiece φ z)
    · obtain ⟨j, hyj, hjC⟩ := h.exists_arc_of_mem_patch hφ A hy hyK
      exact harc hjC hyj
    · have hyG := connectedComponentIn_subset _ _ hy
      refine hline (fun v => (φ v).im) σ hσ hφ.contMDiff_im (by simp [show φ y = 1 from hyG.2])
        (hφ.transverse y hy0 hyG.2) ?_
      filter_upwards [h.eventually_mem_group_patch hφ hpos hd A hy hyK,
        he.continuousAt.eventually_const_lt (hepos y hyG hyK),
        h.eventually_mem_closure_sheet hφ hpos hyG.1 hyG.2 hyK] with v hvT hve hvR hv0
      rw [hvT, hvR]
      exact ⟨⟨fun h' => h'.1, fun h' => ⟨h', hv0.ge⟩⟩,
        fun h' => not_le.1 fun hle => h'.2 ⟨hv0.ge, hle⟩,
        fun h' => ⟨hve, fun h'' => h''.2.not_gt h'⟩⟩
  · obtain ⟨j, hjC, hyj⟩ := mem_iUnion₂.1 hy
    by_cases hya : y ∈ arc j
    · exact harc hjC hya
    · have hyS := A.part_subset_discSet j hyj
      have hyR : y ∉ closure R := fun hR => hya (A.part_inter j ▸
        ⟨hyj, h.mem_closure_piece_of_mem_discSet hφ hpos hd hR hyS⟩)
      refine hline (fun v => (F.disc v).im) s hs hd' (by simp [show F.disc y = 1 from hyS.2])
        (F.transverse_edge y hyS hy0) ?_
      filter_upwards [h.eventually_mem_group_part hφ hpos hd A hjC hyj hya,
        F.eventually_mem_discSet_iff hyS, heA y hyS, isClosed_closure.isOpen_compl.mem_nhds hyR]
        with v hvT hvS hve hvR hv0
      rw [hvT, hvS, show e v = s * (F.disc v).im from hve]
      exact ⟨⟨fun h' => h'.2.2, fun h' => ⟨hv0.ge, fun i hi => absurd hi (hcore i).ne, h'⟩⟩,
        fun h' => h'.1, fun h' => ⟨h', hvR⟩⟩

/-- A group free of cores and sutures bounds with a disc in the edge a part of the piece off the
cores and sutures, on the other side of it than the pocket and its piece. -/
theorem exists_groupSide (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) {e : N → ℝ} (he : Continuous e)
    (heA : ∀ x ∈ discSet P F.core F.disc, e =ᶠ[𝓝 x] fun y => s * (F.disc y).im)
    (hepos : ∀ x ∈ closure R ∩ φ ⁻¹' {1}, x ∉ closure (F.openPiece φ z) → 0 < e x) {x : N}
    (hx : x ∈ closure R ∩ φ ⁻¹' {1})
    (hcore : ∀ i, Disjoint (patchGroup φ R arc part x) {y | F.core i y = 0})
    (hsut : Disjoint (patchGroup φ R arc part x) P.sutures) :
    ∃ W, IsClosed W ∧ W ⊆ P.side ∧ patchGroup φ R arc part x ⊆ W ∧ Disjoint W P.sutures ∧
      (∀ i, Disjoint W {y | 0 ≤ P.height y ∧ 0 ≤ F.core i y}) ∧
      Disjoint W (F.openPiece φ z) ∧ Disjoint W R ∧
      (∀ y ∈ patchGroup φ R arc part x, ∀ᶠ v in 𝓝 y, 0 ≤ P.height v →
        v ∉ patchGroup φ R arc part x → (v ∈ W ↔ 0 < e v ∧ v ∉ closure R)) ∧
      ∀ y ∈ P.side, y ∉ patchGroup φ R arc part x →
        ∀ᶠ v in 𝓝 y, 0 ≤ P.height v → (v ∈ W ↔ y ∈ W) := by
  classical
  have := Manifold.metrizableSpace (𝓡 3) N
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hφc := hφ.contMDiff.continuous
  obtain ⟨f, hf, hfi, hfr⟩ := h.exists_groupDisc hφ hpos hd A hm hinc hx
  set T := patchGroup φ R arc part x
  have hTside : ∀ y ∈ T, y ∈ P.side ∧ ∀ i, F.core i y < 0 := fun y hy => by
    rcases hy with hy | hy
    · have hyG := connectedComponentIn_subset _ _ hy
      exact ⟨closure_minimal (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
        (isClosed_le continuous_const P.continuous_height) hyG.1,
        h.core_neg_of_mem_closure hφ hpos hyG.1⟩
    · obtain ⟨j, hjC, hyj⟩ := mem_iUnion₂.1 hy
      have hyS := A.part_subset_discSet j hyj
      exact ⟨hyS.1.1, fun i => lt_of_le_of_ne (hyS.1.2 i) fun h0 =>
        disjoint_left.1 (hcore i) (.inr (mem_biUnion hjC hyj)) h0⟩
  have hTc : IsClosed T := hfi ▸ hf.isCompact_image.isClosed
  have hrimT : f '' sphere 0 1 = T ∩ P.edge := by
    refine hfr.trans (Subset.antisymm (fun y hy => ⟨hy.1, hy.2.resolve_right fun hc => ?_⟩)
      fun y hy => ⟨hy.1, .inl hy.2⟩)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exact ((hTside y hy.1).2 i).ne hi
  have hrimS : MapsTo f (sphere 0 1) (P.edge \ P.sutures) := fun w hw => by
    have hmem := hrimT.le (mem_image_of_mem f hw)
    exact ⟨hmem.2, fun hs => disjoint_left.1 hsut hmem.1 hs⟩
  obtain ⟨E', hD, hDm, hDrim⟩ := hP.exists_disc_edge hN hne hf.continuousOn
    (fun w hw => (hTside _ (hfi.le (mem_image_of_mem f hw))).1)
    (hf.injOn.mono sphere_subset_closedBall) hrimS
  have hDe : MapsTo E' (closedBall 0 1) P.edge := fun w hw => (hDm hw).1
  have hedgeT : T ∩ P.edge = E' '' sphere 0 1 := hrimT.symm.trans hDrim.symm
  set A' : Set N := {v | 0 < e v ∧ v ∉ closure R}
  have hside := hD.exists_side_of_rim (A := A') P.hasPlaneCharts_edge hDe fun y hy => by
    obtain ⟨hyT, hy0⟩ := hedgeT.ge hy
    exact h.exists_edge_sides hφ hpos hd A heA hepos he hyT hy0 (hTside y hyT).2
      fun v hv0 => ⟨fun hv => (hedgeT.ge hv).1, fun hv => hedgeT.le ⟨hv, hv0⟩⟩
  have hconst : ∀ B : Set N, B = A' ∨ B = A'ᶜ →
      ∀ᶠ v in 𝓝ˢ T, 0 ≤ P.height v → v ∉ T → ∀ᶠ w in 𝓝 v, 0 ≤ P.height w → (w ∈ B ↔ v ∈ B) := by
    intro B hB
    refine eventually_nhdsSet_iff_forall.2 fun y hy => ?_
    filter_upwards [h.eventually_side_const hφ hpos hd A he heA hepos hy (hTside y hy).2]
      with v hv hv0 hvn
    rcases hB with rfl | rfl
    · exact hv hv0 hvn
    · exact (hv hv0 hvn).mono fun w hw hw0 => not_congr (hw hw0)
  -- what the group bounds with the disc on a side holds neither cores, the piece, nor the pocket
  have bound : ∀ B : Set N, (B = A' ∨ B = A'ᶜ) →
      (∀ y ∈ E' '' sphere 0 1, ∀ᶠ v in 𝓝 y, v ∈ P.edge → v ∉ E' '' sphere 0 1 →
        (v ∈ E' '' closedBall 0 1 ↔ v ∈ B)) →
      ∃ W, IsClosed W ∧ W ⊆ P.side ∧ T ⊆ W ∧ Disjoint W P.sutures ∧
        (∀ i, Disjoint W {y | 0 ≤ P.height y ∧ 0 ≤ F.core i y}) ∧
        Disjoint W (F.openPiece φ z) ∧ Disjoint W R ∧
        (∀ y ∈ T, ∀ᶠ v in 𝓝 y, 0 ≤ P.height v → v ∉ T → (v ∈ W ↔ v ∈ B)) ∧
        ∀ y ∈ P.side, y ∉ T → ∀ᶠ v in 𝓝 y, 0 ≤ P.height v → (v ∈ W ↔ y ∈ W) := by
    intro B hB hBrim
    obtain ⟨W, hWc, hWs, hTW, -, hWs', hWcore, hWA, hWloc, hsub⟩ := F.exists_boundedSide hE hf
      (fun y hy => hTside y (hfi.le hy)) (by rw [hfi]; exact hrimT) hD hDm hDrim
      (by rw [hfi]; exact hconst B hB) hBrim
    rw [hfi] at hTW hWA hWloc hsub
    -- so the piece, joined to a core or a suture by a part off the group, is outside
    set K := F.openPiece φ z
    have hKT : Disjoint K T := disjoint_left.2 fun v hv hvT => by
      have hv1 := Piece.ne_one_of_mem_openCut (F.openPiece_subset φ z hv).2
      rcases hvT with hvC | hvC
      · exact hv1 (connectedComponentIn_subset _ _ hvC).2
      · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hvC
        exact hv1 (A.eq_one_of_mem_arc ((A.part_inter j).le ⟨hj, subset_closure hv⟩))
    have hWK : Disjoint W K := disjoint_right.2 fun k hk hkW => by
      set D₀ := connectedComponentIn (discSet P F.core F.disc) z
      have hzS := h.mem.1
      have hD₀ : D₀ ∈ F.discs := mem_image_of_mem _ hzS
      obtain ⟨q, hqD, hq⟩ : ∃ q ∈ D₀, q ∈ P.sutures ∨ ∃ i, F.core i q = 0 := by
        by_contra! hno
        have h2 := F.two_le_crossings z hzS fun i => disjoint_left.2 fun v hv hv0 =>
          (hno v hv).2 i hv0
        obtain ⟨q, hq⟩ := nonempty_of_ncard_ne_zero (two_pos.trans_le h2).ne'
        exact (hno q hq.1).1 hq.2
      have hqK : q ∉ closure K := fun hqK => by
        rcases hq with ⟨hq0, hqs⟩ | ⟨i, hi⟩
        · simpa [hqs] using h.sign_pos_of_mem_closure hφ hpos (h.closure_piece_subset hφ hqK) hq0
        · exact (h.core_neg_of_mem_closure_piece hpos hφc hqK i).ne hi
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((A.disc_eq.le hqD).resolve_left hqK)
      have hjC : ¬ arc j ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x := fun hjC => by
        have hqT : q ∈ T := .inr (mem_biUnion hjC hj)
        rcases hq with hq | ⟨i, hi⟩
        exacts [disjoint_left.1 hsut hqT hq, ((hTside q hqT).2 i).ne hi]
      have hpT : Disjoint (part j) T := disjoint_left.2 fun v hv hvT => by
        rcases hvT with hvC | hvC
        · exact hjC (h.arc_subset_patch hφ A
            (h.part_inter_patches hφ hpos hd A j ⟨hv, connectedComponentIn_subset _ _ hvC⟩) hvC)
        · obtain ⟨i, hiC, hi⟩ := mem_iUnion₂.1 hvC
          exact disjoint_left.1 (A.disjoint (show j ≠ i from fun e => hjC (e ▸ hiC))) hv hi
      obtain ⟨a, ha⟩ := (A.isConnected_arc j).nonempty
      have hpre : IsPreconnected (K ∪ part j) := by
        have h₁ : IsPreconnected (K ∪ arc j) := (F.isPreconnected_openPiece φ z).subset_closure
          subset_union_left (union_subset subset_closure (A.arc_subset_closure j))
        have h₂ := h₁.union a (.inr ha) (A.arc_subset_part j ha) (A.isPreconnected_part j)
        rwa [union_assoc, union_eq_self_of_subset_left (A.arc_subset_part j)] at h₂
      have hqW := hsub _ hpre (union_subset (fun v hv => (F.openPiece_subset φ z hv).1.1.1)
        fun v hv => (A.part_subset_discSet j hv).1.1) (disjoint_union_left.2 ⟨hKT, hpT⟩)
        ⟨k, .inl hk, hkW⟩ (.inr hj)
      rcases hq with hq | ⟨i, hi⟩
      exacts [disjoint_left.1 hWs' hqW hq,
        disjoint_left.1 (hWcore i) hqW ⟨(A.part_subset_discSet j hj).1.1, hi.ge⟩]
    -- and the pocket, all parts of which come to the piece
    have hWR : Disjoint W R := disjoint_right.2 fun r hr hrW => by
      set C := connectedComponentIn R r
      have hCR : C ⊆ R := connectedComponentIn_subset _ _
      have hCs : C ⊆ P.side := fun v hv => (Piece.pos_of_mem_openCut (h.subset (hCR hv)).1).le
      have hCT : Disjoint C T := disjoint_left.2 fun v hv hvT => by
        rcases hvT with hvC | hvC
        · exact Piece.ne_one_of_mem_openCut (h.subset (hCR hv)).1
            (connectedComponentIn_subset _ _ hvC).2
        · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hvC
          exact disjoint_left.1 hd (hCR hv) (A.part_subset_discSet j hj)
      have hCW := hsub _ isPreconnected_connectedComponentIn hCs hCT
        ⟨r, mem_connectedComponentIn hr, hrW⟩
      have hcl : closure C ⊆ W := closure_minimal hCW hWc
      have hrU := (h.subset hr).1
      set Z := connectedComponentIn (P.openCut φ) r
      have hzZ : z ∈ Z := by
        show z ∈ connectedComponentIn (P.openCut φ) r
        rw [← connectedComponentIn_eq (h.subset_component hr)]
        exact mem_connectedComponentIn h.mem.2
      have hZC : Z ⊆ C := fun v hv => by
        by_contra hvC
        obtain ⟨w, hwZ, hw1, hw2⟩ := isPreconnected_connectedComponentIn C (closure C)ᶜ
          (h.isOpen hφc).connectedComponentIn isClosed_closure.isOpen_compl
          (fun w hw => (em (w ∈ closure C)).imp (fun hwc => by
            have hwU := connectedComponentIn_subset _ _ hw
            rcases h.closure_inter_openCut hφc ⟨closure_mono hCR hwc, hwU⟩ with hwR | hwK
            · obtain ⟨u, hu1, hu2⟩ := mem_closure_iff_nhds.1 hwc _
                ((h.isOpen hφc).connectedComponentIn.mem_nhds (mem_connectedComponentIn hwR))
              show w ∈ connectedComponentIn R r
              rw [connectedComponentIn_eq hu2, ← connectedComponentIn_eq hu1]
              exact mem_connectedComponentIn hwR
            · exact absurd hwK fun hwK => disjoint_left.1 hWK (hcl hwc) hwK) id)
          ⟨r, mem_connectedComponentIn hrU, mem_connectedComponentIn hr⟩
          ⟨v, hv, fun hvc => hvC (by
            have hvU := connectedComponentIn_subset _ _ hv
            rcases h.closure_inter_openCut hφc ⟨closure_mono hCR hvc, hvU⟩ with hvR | hvK
            · obtain ⟨u, hu1, hu2⟩ := mem_closure_iff_nhds.1 hvc _
                ((h.isOpen hφc).connectedComponentIn.mem_nhds (mem_connectedComponentIn hvR))
              show v ∈ connectedComponentIn R r
              rw [connectedComponentIn_eq hu2, ← connectedComponentIn_eq hu1]
              exact mem_connectedComponentIn hvR
            · exact absurd hvK fun hvK => disjoint_left.1 hWK (hcl hvc) hvK)⟩
        exact hw2 (subset_closure hw1)
      exact (h.subset (hCR (hZC hzZ))).2 (mem_openPiece h.mem)
    exact ⟨W, hWc, hWs, hTW, hWs', hWcore, hWK, hWR, hWA, hWloc⟩
  rcases hside with hside | hside
  · exact bound A' (.inl rfl) hside
  · exfalso
    obtain ⟨W, -, -, -, -, -, -, hWR, hWA, -⟩ := bound A'ᶜ (.inr rfl) hside
    have hxT : x ∈ T := .inl (mem_connectedComponentIn hx)
    obtain ⟨v, hv, hvR⟩ := mem_closure_iff_nhds.1 hx.1 _ (hWA x hxT)
    refine disjoint_left.1 hWR ((hv (Piece.pos_of_mem_openCut (h.subset hvR).1).le fun hvT => ?_).2
      fun hvA => hvA.2 (subset_closure hvR)) hvR
    rcases hvT with hvC | hvC
    · exact Piece.ne_one_of_mem_openCut (h.subset hvR).1 (connectedComponentIn_subset _ _ hvC).2
    · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hvC
      exact disjoint_left.1 hd hvR (A.part_subset_discSet j hj)

end Canon.Sutured.Frame.IsPocket

end
