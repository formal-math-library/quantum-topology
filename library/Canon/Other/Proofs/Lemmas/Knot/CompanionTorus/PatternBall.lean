import Canon.Other.Proofs.Knot.Sphere.Satellite
import Canon.Other.Proofs.Lemmas.Knot.Linking.LocalMeridianTurns
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# A pattern in a ball

A ball in the solid torus lies in the open part, and the meridian of the boundary dies in the
complement of any compact set inside the ball.

## Main results

* `Canon.range_subset_openPart`
* `Canon.exists_meridian_nullhomotopic_of_subset_ball`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace Canon

open SolidTorus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An open set of space embedded openly in the solid torus misses the boundary. -/
theorem range_subset_openPart {b : E3 → SolidTorus} (hb : IsOpenEmbedding b) :
    range b ⊆ openPart := by
  rintro _ ⟨v, rfl⟩
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (b v).2.2) fun h => ?_
  exact (mem_manifoldBoundary_solidTorus_iff (b v)).2 h
    ⟨(hb.toOpenPartialHomeomorph b).symm, ⟨v, mem_univ v, rfl⟩⟩

/-- The meridian of the boundary is null-homotopic off a compact set that lies in a ball of the
solid torus. -/
theorem exists_meridian_nullhomotopic_of_subset_ball {P : Set SolidTorus} (hP : IsCompact P)
    {b : E3 → SolidTorus} (hb : IsOpenEmbedding b) (hPb : P ⊆ range b) :
    ∃ c : C(Circle, ↥Pᶜ), (∀ z, (c z : SolidTorus) = boundaryMap (1, z)) ∧ c.Nullhomotopic := by
  classical
  obtain ⟨R, hR, hRP⟩ : ∃ R : ℝ, 0 < R ∧ ∀ v, b v ∈ P → ‖v‖ < R := by
    obtain ⟨R, hR⟩ := (hb.isInducing.isCompact_preimage' hP hPb).isBounded.subset_ball (0 : E3)
    exact ⟨max R 1, by positivity, fun v hv =>
      (mem_ball_zero_iff.1 (hR hv)).trans_le (le_max_left _ _)⟩
  -- the ball, read in the open solid torus
  let incl : SolidTorus → Circle × ℂ := fun p => (p.1, (p.2 : ℂ))
  have hincl : IsEmbedding incl := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hop := range_subset_openPart hb
  have hb' : IsOpenEmbedding (incl ∘ b) := by
    refine ⟨hincl.comp hb.isEmbedding, ?_⟩
    obtain ⟨W, hW, hWb⟩ := hincl.isInducing.isOpen_iff.1 hb.isOpen_range
    have : range (incl ∘ b) = W ∩ univ ×ˢ ball 0 1 := by
      ext x
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨show b v ∈ incl ⁻¹' W from hWb ▸ mem_range_self v,
          mem_univ _, mem_ball_zero_iff.2 (hop (mem_range_self v))⟩
      · rintro ⟨hxW, -, hx⟩
        obtain ⟨v, hv⟩ : (x.1, ⟨x.2, ball_subset_closedBall hx⟩) ∈ range b :=
          hWb ▸ (show _ ∈ incl ⁻¹' W from hxW)
        exact ⟨v, by simp [incl, hv]⟩
    rw [this]
    exact hW.inter (isOpen_univ.prod isOpen_ball)
  set a := incl ∘ b with ha
  set B := range a
  set A : Set (Circle × ℂ) := {a 0}ᶜ
  have hAB : A ∩ B = a '' {v : E3 | v ≠ 0} := by
    ext x
    exact ⟨fun ⟨hx, v, hv⟩ => ⟨v, fun h => hx (by rw [← hv, h]; rfl), hv⟩,
      fun ⟨v, hv, e⟩ => ⟨fun h => hv (hb'.injective (e.trans h)), v, e⟩⟩
  have : SimplyConnectedSpace ↥(A ∩ B) := by
    have : SimplyConnectedSpace {v : E3 | v ≠ 0} := simplyConnectedSpace_punctured
    rw [hAB]
    exact (hb'.isEmbedding.homeomorphImage _).symm.toHomotopyEquiv.simplyConnectedSpace
  have hinj : ∀ {Y : Type} [TopologicalSpace Y] (F : C(↥(A ∩ B), Y)) (e : ↥(A ∩ B)),
      Function.Injective (FundamentalGroup.map F e) := fun F e p q _ =>
    Subsingleton.elim p q
  have hloop : ∀ z : Circle, incl (boundaryMap (1, z)) ∈ A := fun z h => by
    have := hop (mem_range_self (0 : E3))
    rw [hincl.injective (show incl (b 0) = incl (boundaryMap (1, z)) from h.symm)] at this
    exact boundaryMap_notMem_openPart _ this
  let γ : C(Circle, A) := ⟨fun z => ⟨incl (boundaryMap (1, z)), hloop z⟩,
    (hincl.continuous.comp (continuous_boundaryMap.comp (by fun_prop))).subtype_mk _⟩
  have hnice : ∀ x ∈ (univ : Set (Circle × ℂ)), ∀ O ∈ 𝓝 x,
      ∃ N : Set (Circle × ℂ), IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N :=
    fun x _ O hO => by
      obtain ⟨N, hNO, hN, hxN, hs⟩ :=
        exists_isOpen_isSimplyConnected_subset ((𝓡 1).prod 𝓘(ℝ, ℂ)) x O hO
      exact ⟨N, hN, hxN, hNO, hs.simplyConnectedSpace⟩
  have hγ : γ.Nullhomotopic := by
    refine nullhomotopic_of_injective
      (⟨Set.inclusion (subset_univ A), continuous_inclusion _⟩ : C(A, (univ : Set (Circle × ℂ))))
      γ (fundamentalGroup_map_injective_of_union_subset isOpen_compl_singleton hb'.isOpen_range
        (subset_univ _) (subset_univ _) (fun x _ => by
          by_cases h : x = a 0
          · exact Or.inr ⟨0, h.symm⟩
          · exact Or.inl h) hnice (hinj _) (hinj _) _) ?_
    refine ⟨⟨(1, 0), mem_univ _⟩, ⟨⟨⟨fun w => ⟨(1, (1 - (w.1 : ℝ)) • (w.2 : ℂ)), mem_univ _⟩,
      by fun_prop⟩, fun z => Subtype.ext (by simp [γ, incl, boundaryMap]),
      fun z => Subtype.ext (by simp)⟩⟩⟩
  -- push off the pattern and back into the solid torus
  let push : E3 → E3 := fun v => max (R / ‖v‖) 1 • v
  let C₀ : Set (Circle × ℂ) := a '' closedBall 0 R
  have hC₀ : IsClosed C₀ := ((isCompact_closedBall _ _).image hb'.continuous).isClosed
  let e := hb'.isEmbedding.toHomeomorph
  let Ψ : A → Circle × ℂ := fun x =>
    if h : (x : Circle × ℂ) ∈ range a then a (push (e.symm ⟨x, h⟩)) else x
  have hpush : ∀ v, R ≤ ‖v‖ → push v = v := fun v hv => by
    show max (R / ‖v‖) 1 • v = v
    rw [max_eq_right ((div_le_one (hR.trans_le hv)).2 hv), one_smul]
  have hΨout : ∀ x : A, (x : Circle × ℂ) ∈ closure C₀ᶜ → Ψ x = x := by
    intro x hx
    by_cases h : (x : Circle × ℂ) ∈ range a
    · simp only [Ψ, h, dif_pos]
      rw [hpush]
      · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, h⟩)
      · by_contra hlt
        have hmem : (x : Circle × ℂ) ∈ a '' ball 0 R :=
          ⟨_, mem_ball_zero_iff.2 (not_le.1 hlt), congrArg Subtype.val (e.apply_symm_apply ⟨x, h⟩)⟩
        obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ (hb'.isOpenMap _ isOpen_ball) hmem
        exact hy' (image_mono ball_subset_closedBall hy)
    · simp only [Ψ, h, dif_neg, not_false_eq_true]
  have hΨc : Continuous Ψ := by
    have hcov : (Subtype.val ⁻¹' C₀ ∪ Subtype.val ⁻¹' closure C₀ᶜ : Set A) = univ :=
      eq_univ_of_forall fun x : A =>
        (em ((x : Circle × ℂ) ∈ C₀)).imp_right fun h => subset_closure h
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hC₀.preimage continuous_subtype_val) (isClosed_closure.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      let s : ↥(Subtype.val ⁻¹' C₀ : Set A) → E3 := fun x =>
        e.symm ⟨(x.1 : Circle × ℂ), image_subset_range _ _ x.2⟩
      have hs : Continuous s := by fun_prop
      have hs0 : ∀ x, ‖s x‖ ≠ 0 := fun x h0 => x.1.2 (by
        show (x.1 : Circle × ℂ) = a 0
        rw [← norm_eq_zero.1 h0]
        exact (congrArg Subtype.val
          (e.apply_symm_apply ⟨(x.1 : Circle × ℂ), image_subset_range _ _ x.2⟩)).symm)
      have h1 : Continuous fun x => a (max (R / ‖s x‖) 1 • s x) :=
        hb'.continuous.comp (((continuous_const.div hs.norm hs0).max continuous_const).smul hs)
      exact h1.congr fun x => by
        simp only [domRestrict_apply, Ψ, image_subset_range _ _ x.2, dif_pos]
        rfl
    · exact continuous_subtype_val.continuousOn.congr fun x hx => hΨout x hx
  have hΨP : ∀ x p, p ∈ P → Ψ x ≠ incl p := by
    intro x p hp h
    obtain ⟨v, rfl⟩ := hPb hp
    by_cases hx : (x : Circle × ℂ) ∈ range a
    · simp only [Ψ, hx, dif_pos] at h
      have hv := hRP v hp
      rw [← hb'.injective (h : a _ = a v)] at hv
      set u := e.symm ⟨(x : Circle × ℂ), hx⟩
      have hu : ‖u‖ ≠ 0 := fun h0 => x.2 (by
        show (x : Circle × ℂ) = a 0
        rw [← norm_eq_zero.1 h0]
        exact (congrArg Subtype.val (e.apply_symm_apply ⟨(x : Circle × ℂ), hx⟩)).symm)
      change ‖max (R / ‖u‖) 1 • u‖ < R at hv
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_max_of_lt_right one_pos)] at hv
      have h2 : R / ‖u‖ * ‖u‖ ≤ max (R / ‖u‖) 1 * ‖u‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      rw [div_mul_cancel₀ _ hu] at h2
      linarith
    · simp only [Ψ, hx, dif_neg, not_false_eq_true] at h
      exact hx ⟨v, h.symm⟩
  let clamp : Circle × ℂ → SolidTorus := fun q =>
    (q.1, ⟨(max 1 ‖q.2‖)⁻¹ • q.2, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (lt_max_of_lt_left one_pos),
        inv_mul_le_iff₀ (lt_max_of_lt_left one_pos)]
      simp)⟩)
  have hclamp : Continuous clamp := continuous_fst.prodMk ((Continuous.smul
    ((continuous_const.max continuous_snd.norm).inv₀ fun q =>
      (lt_max_of_lt_left one_pos).ne') continuous_snd).subtype_mk _)
  have hout : ∀ x, clamp (Ψ x) ∈ Pᶜ := fun x hp => by
    have h1 : ‖((clamp (Ψ x)).2 : ℂ)‖ < 1 := hop (hPb hp)
    change ‖(max 1 ‖(Ψ x).2‖)⁻¹ • (Ψ x).2‖ < 1 at h1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (lt_max_of_lt_left one_pos)] at h1
    rcases le_or_gt ‖(Ψ x).2‖ 1 with h | h
    · refine hΨP x _ hp ?_
      show Ψ x = ((Ψ x).1, _ • (Ψ x).2)
      rw [max_eq_left h, inv_one, one_smul]
    · rw [max_eq_right h.le, inv_mul_cancel₀ (by linarith)] at h1
      exact lt_irrefl _ h1
  let F : C(A, ↥Pᶜ) := ⟨fun x => ⟨clamp (Ψ x), hout x⟩, (hclamp.comp hΨc).subtype_mk _⟩
  refine ⟨F.comp γ, fun z => ?_, hγ.comp_right F⟩
  have hz : incl (boundaryMap (1, z)) ∈ closure C₀ᶜ := subset_closure fun ⟨v, _, hv⟩ =>
    boundaryMap_notMem_openPart _ (hincl.injective hv ▸ hop (mem_range_self v))
  show clamp (Ψ (γ z)) = _
  rw [hΨout (γ z) hz]
  simp [γ, incl, clamp, boundaryMap, Circle.norm_coe]

end Canon

end
