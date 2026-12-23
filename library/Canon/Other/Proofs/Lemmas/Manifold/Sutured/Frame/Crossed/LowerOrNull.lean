import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Least
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Slide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.StrictChildren
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ExistsPosition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.LowerOrNull
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.EqOn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents

/-!
# The crossing case

Let a sheet with a normal rim meet the cores of a frame in cross-sections. A least frame for a
swap of it slides to one whose body bounds the collar index of the children. If the bound is
strict, the children are lower. Otherwise the part off the screen is brought into position: the
children are lower, or they are no higher and the class dies off the discs of index zero of a
frame of the same measure.

## Main results

* `Canon.Sutured.Frame.exists_lower_or_null_crossed`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
variable {O : Set N} {P : Piece N}

/-- **The crossing case.** Some frame is lower in the leading entries, or some swap of the sheet
lowers all children or dies off the discs of index zero of a frame of the same measure and has
children no higher in the leading entries. -/
theorem Frame.exists_lower_or_null_crossed [SimplyConnectedSpace N]
    (hN : IsOrientableManifold 3 N) {F : Frame O P} {φ : N → ℂ} (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hn : P.HasNormalRim φ) (hP : P.IsTaut) (hne : P.sutures.Nonempty)
    (hE : IsConnected P.edge) (hsec : ∀ i, F.IsSectioned φ i)
    (hgood : ∀ φ', P.IsSheet φ' → P.MeetsEdge φ' → EqOn φ' φ P.edge →
      (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) →
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') →
      (∀ Q, P.IsChild φ' Q → Q.IsTaut ∧ Q.sutures.Nonempty) ∧
      ∀ a : {y | 0 < P.height y ∧ φ' y = 1}, Injective (FundamentalGroup.map
        (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
          C({y | 0 < P.height y ∧ φ' y = 1}, {y | 0 < P.height y})) a)) :
    (∃ F' : Frame O P, Frame.LeadingLT O F'.leading F.leading) ∨
    ∃ φ', P.IsSheet φ' ∧ P.MeetsEdge φ' ∧ EqOn φ' φ P.edge ∧
      (∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) ∧
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      ∃ ε, P.IsAdmissibleWidth φ' ε ∧
        ((∀ P', P.IsChildOfWidth φ' ε P' →
            ∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) ∨
          (∀ P', P.IsChildOfWidth φ' ε P' → ∃ F' : Frame O P',
            Relation.ReflGen (Frame.LeadingLT O) F'.leading F.leading) ∧
          ∃ F' : Frame O P, F'.measure = F.measure ∧ F'.IsNullOffBands φ') := by
  classical
  rcases F.exists_isLeast_or_lower hN hφ hm hsec with hlow | ⟨φ₁, F₁, hswap, hF₁, hleast⟩
  · exact .inl hlow
  refine .inr ⟨φ₁, hswap.isSheet, hswap.meetsEdge, hswap.eqOn_edge, hswap.exists_lift, ?_⟩
  obtain ⟨hφ₁, hm₁⟩ := And.intro hswap.isSheet hswap.meetsEdge
  have hfree : ∀ x ∈ P.sheet φ₁, IsEmpty (connectedComponentIn (P.sheet φ₁) x ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x hx => ⟨fun e => by
    obtain ⟨y, hy, hye⟩ := hm₁ x hx
    exact hφ₁.height_ne_zero_of_sphere hy e hye⟩
  obtain ⟨hchild, hinc⟩ := hgood φ₁ hφ₁ hm₁ hswap.eqOn_edge hswap.exists_lift hfree hswap.chi_le
  refine ⟨hfree, hswap.chi_le, ?_⟩
  obtain ⟨F₂, htr, hlab₂, T, hT, hTc, harcs, hvis₂, ι, _, i, n, c, e, hpat, hdisj, hbound, hcase⟩ :=
    hleast.exists_slide hN hφ₁ hm₁ hP hne hE (hn.of_eqOn_edge hswap.eqOn_edge) hchild hinc
  have hlead₁ : F₁.leading = F.leading := by
    simp only [Frame.measure, Prod.mk.injEq] at hF₁
    simp only [Frame.leading, Prod.mk.injEq]
    exact ⟨hF₁.1, hF₁.2.1, hF₁.2.2.1, hF₁.2.2.2.1, hF₁.2.2.2.2.1⟩
  rcases hcase with ⟨hlt, hbody₂⟩ | ⟨hm₂, hlead, hnull₂, K, hK, heK⟩
  · obtain ⟨η, hη, hηev⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      (htr.eventually_exists_lower_of_bodyIndex_lt hφ₁ hN hm₁ hE hchild hinc hlab₂ hT hTc harcs
        hvis₂ hbody₂ hpat hdisj hlt)
    obtain ⟨ε, hεη, hε⟩ := hφ₁.exists_isAdmissibleWidth hη
    refine ⟨ε, hε, .inl fun P' hP' => ?_⟩
    obtain ⟨F', hF'⟩ := hηev ⟨hε.1, hεη⟩ P' hP'
    exact ⟨F', hF₁ ▸ Frame.measureLT_of_leadingLT hF'⟩
  obtain ⟨F₃, hpos, hagree, hle₃, hnull₃, hvis, U, hU, hKU, hbody⟩ :=
    htr.exists_position_keeping hφ₁ hN hm₁ hP hne hE hchild hinc hK
  obtain ⟨hT₃, harcs₃⟩ := hagree.arcs hK
  have hpat₃ := fun a => hagree.hasPushPattern (hpat a) (heK a)
  choose i₃ hp₃ hi₃ hset₃ using hpat₃
  have hfin : (T ∩ P.edge).Finite := by
    refine (F₃.finite_discs.biUnion fun D hD => F₃.finite_sutures_union_rim (φ := φ₁) hφ₁ hD
      hpos.off_cores (fun x hx => hpos.off_sutures x (F₃.subset_discSet hD hx.1) hx.2)
      fun x hx => hpos.transverse_edge x (F₃.subset_discSet hD hx)).subset fun x hx => ?_
    exact mem_biUnion (mem_image_of_mem _ (hT₃ hx.1).1)
      (.inr ⟨mem_connectedComponentIn (hT₃ hx.1).1, hx.2, (hT₃ hx.1).2⟩)
  have hidx : F₃.bodyIndex φ₁ T ≤ F₂.bodyIndex φ₁ T :=
    Frame.bodyIndex_le hfin hU (fun x hx => hKU (hK.screen_subset hx).1) hbody
  have hev := ((((hpos.eventually_exists_childFrame hφ₁ hinc).and
    (hpos.toIsTransversal.eventually_collarIndex_le_bodyIndex hφ₁ hT₃ hK.isClosed_screen harcs₃
      hN hm₁ hE hchild hvis fun z _ => hpos.not_isPocket z)).and
    (hpos.eventually_leading_childFrame hφ₁ hinc)).and
    (Filter.eventually_all.2 fun a => (hp₃ a).eventually_hasPushBox hφ₁ hpos.toIsTransversal))
  obtain ⟨η, hη, hηev⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  obtain ⟨ε, hεη, hε⟩ := hφ₁.exists_isAdmissibleWidth hη
  -- not higher, and lower unless position cost nothing and the class dies
  suffices key : ∀ P', P.IsChildOfWidth φ₁ ε P' → ∃ F' : Frame O P',
      Relation.ReflGen (Frame.LeadingLT O) F'.leading F₁.leading ∧
        (¬ (F₃.leading = F₂.leading ∧ F₃.IsNullOffBands φ₁) →
          Frame.LeadingLT O F'.leading F₁.leading) by
    refine ⟨ε, hε, ?_⟩
    by_cases hA : F₃.leading = F₂.leading ∧ F₃.IsNullOffBands φ₁
    · refine .inr ⟨fun P' hP' => ?_, F₁, hF₁, hnull₂ (hnull₃ hA.1 hA.2)⟩
      obtain ⟨F', hle, -⟩ := key P' hP'
      exact ⟨F', hlead₁ ▸ hle⟩
    · refine .inl fun P' hP' => ?_
      obtain ⟨F', -, hlt⟩ := key P' hP'
      exact ⟨F', hF₁ ▸ Frame.measureLT_of_leadingLT (hlt hA)⟩
  intro P' hP'
  obtain ⟨⟨⟨hexists, hcollar⟩, hlow⟩, hbox⟩ := hηev ⟨hε.1, hεη⟩
  obtain ⟨G, hG : F₃.IsFrameOfChild G⟩ := hexists P' hP'
  obtain ⟨-, ⟨σ, hσinj, hσ, -⟩, -⟩ := id hG
  obtain ⟨hGle, hGlt⟩ := hlow P' hP' G hG
  obtain ⟨ρ, hρ⟩ := id hagree.1
  have hlab₃ := map_label_eq ρ.bijective fun k => (hρ k).2.2
  by_cases hall : Surjective σ
  swap
  · obtain ⟨k₀, hk₀⟩ := not_forall.1 hall
    have h : Frame.LeadingLT O G.leading F₁.leading := leadingLT_of_not_surjective hσinj
      (fun j => (hσ j).2) (not_exists.1 hk₀) (hlab₃.trans hlab₂)
    exact ⟨G, .single h, fun _ => h⟩
  have hlab : Finset.univ.val.map G.label = Finset.univ.val.map F₂.label :=
    (map_label_eq ⟨hσinj, hall⟩ fun j => (hσ j).2).trans hlab₃
  choose j hj using fun a => hall (i₃ a)
  choose c' e' hbox' hsub using fun a =>
    hbox a P' hP' G hG.isPruned (j a) (by rw [(hσ (j a)).1, hj a])
  obtain ⟨G', hlab', hcol', htot', hposd', hposr'⟩ := Frame.exists_pushAcross hbox'
    fun a b hab => (hdisj hab).mono (hsub a) (hsub b)
  have hub : G.collarIndex ≤ F₂.bodyIndex φ₁ T := (hcollar P' hP' G hG.isPruned).trans hidx
  rcases lt_or_eq_of_le (show G'.collarIndex ≤ F₁.collarIndex by omega) with hlt | heq
  · suffices h : Frame.LeadingLT O G'.leading F₁.leading from ⟨G', .single h, fun _ => h⟩
    simp only [Frame.LeadingLT, Frame.leading, Prod.lex_def, hlab', hlab, hlab₂]
    exact .inr ⟨trivial, .inl hlt⟩
  obtain ⟨hle', heq'⟩ := Frame.leading_trans_of_label hlab₃ (hlab.trans hlab₃.symm) hle₃ hGle
  simp only [Frame.leading, Prod.mk.injEq] at hlead
  obtain ⟨-, -, e3, e4, e5⟩ := hlead
  -- the pushes carry a drop below the slid frame to one below the least frame
  have hdrop : Frame.LeadingLT O G.leading F₂.leading →
      Frame.LeadingLT O G'.leading F₁.leading := by
    intro h
    simp only [Frame.LeadingLT, Frame.leading, Prod.lex_def, hlab, not_coreFamilyLT_self,
      false_or, true_and] at h
    simp only [Frame.LeadingLT, Frame.leading, Prod.lex_def, hlab', hlab, hlab₂,
      not_coreFamilyLT_self, false_or, true_and]
    omega
  refine ⟨G', ?_, fun hA => hdrop ?_⟩
  · rcases Relation.reflGen_iff _ _ _ |>.1 hle' with he | hlt
    · simp only [Frame.leading, Prod.mk.injEq] at he
      obtain ⟨-, -, g3, g4, g5⟩ := he
      suffices h : G'.leading = F₁.leading from h ▸ .refl
      simp only [Frame.leading, Prod.mk.injEq]
      exact ⟨by rw [hlab', hlab, hlab₂], heq, by omega, by omega, by omega⟩
    · exact .single (hdrop hlt)
  · rcases Relation.reflGen_iff _ _ _ |>.1 hle' with he | hlt
    · obtain ⟨-, h32⟩ := heq' he.symm
      have h3 := hGlt fun hn => hA ⟨h32, hn⟩
      rwa [h32] at h3
    · exact hlt

end Canon.Sutured

end
