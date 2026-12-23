/-
A ball whose sphere is cut into two discs and an annulus is a cylinder.
-/
import Canon.Lemmas.Jordan.SchoenfliesTheorem
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.TopologicalFour.Decomposition.Cone
import Canon.Lemmas.TopologicalFour.Decomposition.Schoenflies
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A ball with two circles on its sphere

* `TopologicalFour.Skyscraper.exists_homeomorph_disc_of_side`: a side of an embedded circle in
  the 2-sphere is, with the circle, a closed disc with the circle as parametrised boundary.
* `TopologicalFour.Skyscraper.exists_homeomorph_ballCylinder`: a closed 3-ball whose sphere is
  made of a closed annulus and two closed sets, one at each end, is a cylinder, and the annulus
  is the side of the cylinder with its coordinates.
-/

open Set Metric Topology Function

noncomputable section

namespace TopologicalFour.Skyscraper

/-- A side of an embedded circle in the 2-sphere, with the circle, is a closed disc. -/
theorem exists_homeomorph_disc_of_side
    {γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hγ : Continuous γ)
    (hinj : Injective γ) {U W : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hU : IsOpen U)
    (hW : IsOpen W) (hUW : Disjoint U W) (hcover : U ∪ W = (range γ)ᶜ) (hUne : U.Nonempty)
    (hWne : W.Nonempty) :
    ∃ H : ↥(U ∪ range γ) ≃ₜ closedBall (0 : ℂ) 1,
      ∀ z : Circle, (H ⟨γ z, Or.inr (mem_range_self z)⟩ : ℂ) = z := by
  obtain ⟨p, hp⟩ := hWne
  obtain ⟨σ₀, hσ₀, hσ₀r⟩ := exists_isOpenEmbedding_compl_singleton_sphere (n := 2) p
  let L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let σ := σ₀ ∘ L
  have hσ : IsOpenEmbedding σ := hσ₀.comp L.isOpenEmbedding
  have hσr : range σ = {p}ᶜ := by rw [range_comp, L.surjective.range_eq, image_univ, hσ₀r]
  have hpγ : p ∉ range γ := (hcover.subset (Or.inr hp))
  have hlift : ∀ y, y ≠ p → ∃ x, σ x = y := fun y hy => (hσr.symm.subset hy)
  choose γ' hγ' using fun z => hlift (γ z) fun h => hpγ ⟨z, h⟩
  have hγ'c : Continuous γ' := hσ.isInducing.continuous_iff.2 (by simpa [comp_def, hγ'] using hγ)
  have hγ'i : Injective γ' := fun a b h => hinj (by rw [← hγ', ← hγ', h])
  set J := range γ' with hJ
  have hJc : IsCompact J := isCompact_range hγ'c
  have hmem : ∀ x, σ x ∈ range γ ↔ x ∈ J := fun x => by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, hσ.injective ((hγ' z).trans hz)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, (hγ' z).symm⟩
  -- the side without the point at infinity is bounded
  have hUcl : closure U ⊆ {p}ᶜ := fun y hy h => by
    obtain rfl : y = p := h
    obtain ⟨v, hv, hvU⟩ := mem_closure_iff.1 hy W hW hp
    exact hUW.ne_of_mem hvU hv rfl
  have hK : IsCompact (σ ⁻¹' closure U) := by
    refine hσ.isInducing.isCompact_preimage' isClosed_closure.isCompact ?_
    rw [hσr]
    exact hUcl
  set U' := σ ⁻¹' U
  set W' := σ ⁻¹' W
  have hcov : Jᶜ ⊆ U' ∪ W' := fun x hx => hcover.symm.subset fun h => hx ((hmem x).1 h)
  have hU'o : IsOpen U' := hU.preimage hσ.continuous
  have hW'o : IsOpen W' := hW.preimage hσ.continuous
  have hdis : Disjoint U' W' := hUW.preimage σ
  have hU'J : U' ⊆ Jᶜ := fun x hx h => (hcover.subset (Or.inl hx)) ((hmem x).2 h)
  have hout : Jordan.outside J ⊆ W' := by
    refine (Jordan.isPreconnected_outside hJc).subset_right_of_subset_union hU'o hW'o hdis
      ((Jordan.outside_subset_compl).trans hcov) ?_
    by_contra he
    refine Jordan.not_isBounded_outside hJc (hK.isBounded.subset fun x hx => ?_)
    rcases hcov (Jordan.outside_subset_compl hx) with h | h
    · exact subset_closure h
    · exact absurd ⟨x, hx, h⟩ he
  have hin : Jordan.inside J = U' := by
    have hsub : U' ⊆ Jordan.inside J := fun x hx =>
      (Jordan.mem_inside_or_mem_outside (hU'J hx)).resolve_right fun h =>
        hdis.ne_of_mem hx (hout h) rfl
    refine Subset.antisymm ?_ hsub
    obtain ⟨y, hy⟩ := hUne
    obtain ⟨x, rfl⟩ := hlift y fun h => hUW.ne_of_mem hy hp h
    exact (Jordan.isConnected_inside_range hγ'c hγ'i).isPreconnected.subset_left_of_subset_union
      hU'o hW'o hdis (Jordan.inside_subset_compl.trans hcov) ⟨x, hsub hy, hy⟩
  obtain ⟨H₀, hH₀c, hH₀i, hH₀im, hH₀e⟩ := Jordan.schoenflies hγ'c hγ'i
    (γ' := fun z : Circle => (z : ℂ)) continuous_subtype_val Subtype.val_injective
  have hcell : Jordan.cell (range fun z : Circle => (z : ℂ)) = closedBall 0 1 := by
    rw [Jordan.cell, Jordan.range_coe_circle, Jordan.inside_sphere one_pos, ball_union_sphere]
  rw [hcell] at hH₀im
  have hcellJ : Jordan.cell J = U' ∪ J := by rw [Jordan.cell, hin]
  rw [hcellJ] at hH₀c hH₀i hH₀im
  -- onto the side
  have hσimg : σ '' (U' ∪ J) = U ∪ range γ := by
    rw [image_union, image_preimage_eq_of_subset (hσr ▸ subset_closure.trans hUcl), hJ,
      ← range_comp]
    simp [comp_def, hγ']
  have hcomp : IsCompact (U' ∪ J) := by
    rw [← hcellJ]
    exact Jordan.IsJordanCurve.isCompact_cell ⟨γ', hγ'c, hγ'i, rfl⟩
  let e₁ : ↥(U' ∪ J) ≃ₜ ↥(U ∪ range γ) :=
    (hσ.isEmbedding.homeomorphImage (U' ∪ J)).trans (Homeomorph.setCongr hσimg)
  have : CompactSpace ↥(U' ∪ J) := isCompact_iff_compactSpace.1 hcomp
  let e₂ : ↥(U' ∪ J) ≃ₜ closedBall (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2
      (f := (Equiv.Set.imageOfInjOn H₀ _ hH₀i).trans (Equiv.setCongr hH₀im))
      (Continuous.subtype_mk hH₀c.domRestrict _)
  refine ⟨e₁.symm.trans e₂, fun z => ?_⟩
  have hz : e₁.symm ⟨γ z, Or.inr (mem_range_self z)⟩ = ⟨γ' z, Or.inr ⟨z, rfl⟩⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hγ' z).symm
  rw [Homeomorph.trans_apply, hz]
  exact hH₀e z

/-- The ends of the unit interval. -/
def intervalEnd (b : Bool) : Icc (0 : ℝ) 1 := if b then 1 else 0

/-- The height in the cylinder `[-1, 1]` of a point of the unit interval. -/
def intervalLevel (t : Icc (0 : ℝ) 1) : ℝ := 2 * (t : ℝ) - 1

theorem injective_intervalLevel : Injective intervalLevel := fun t t' h =>
  Subtype.ext (by simp only [intervalLevel] at h; linarith)

theorem abs_intervalLevel_le (t : Icc (0 : ℝ) 1) : |intervalLevel t| ≤ 1 := by
  simp only [intervalLevel, abs_le]
  constructor <;> linarith [t.2.1, t.2.2]

theorem abs_intervalLevel_end (b : Bool) : |intervalLevel (intervalEnd b)| = 1 := by
  cases b <;> norm_num [intervalLevel, intervalEnd]

theorem eq_intervalEnd_of_abs {r : ℝ} (h : |r| = 1) : ∃ b, intervalLevel (intervalEnd b) = r := by
  rcases (abs_eq zero_le_one).1 h with rfl | rfl
  · exact ⟨true, by norm_num [intervalLevel, intervalEnd]⟩
  · exact ⟨false, by norm_num [intervalLevel, intervalEnd]⟩

section sphere

variable {e : C(Circle × Icc (0 : ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
  {D : Bool → Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}

/-- The closed set at an end of an annulus in the sphere is a disc bounded by the end circle. -/
theorem exists_homeomorph_endDisc (he : Injective e) (hD : ∀ b, IsClosed (D b))
    (hdis : Disjoint (D false) (D true)) (hcover : D false ∪ D true ∪ range e = univ)
    (hmeet : ∀ b, D b ∩ range e = e '' {p | p.2 = intervalEnd b})
    (hne : ∀ b, (D b \ range e).Nonempty) (b : Bool) :
    ∃ H : D b ≃ₜ closedBall (0 : ℂ) 1,
      ∀ (z : Circle) (hz : e (z, intervalEnd b) ∈ D b), (H ⟨_, hz⟩ : ℂ) = z := by
  set γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z => e (z, intervalEnd b)
  have hγD : range γ ⊆ D b := by
    rintro _ ⟨z, rfl⟩
    exact ((hmeet b).symm.subset (mem_image_of_mem e rfl)).1
  have hDb : (D b \ range e) ∪ range γ = D b := by
    refine Subset.antisymm (union_subset sdiff_subset hγD) fun s hs => ?_
    by_cases h : s ∈ range e
    · obtain ⟨p, hp, rfl⟩ := (hmeet b).subset ⟨hs, h⟩
      exact Or.inr ⟨p.1, congrArg e (Prod.ext rfl (Eq.symm hp))⟩
    · exact Or.inl ⟨hs, h⟩
  have hmem : ∀ s, s ∈ D false ∨ s ∈ D true ∨ s ∈ range e := fun s => by
    rcases hcover.symm.subset (mem_univ s) with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have hnot : ∀ s, s ∈ D b → s ∉ D (!b) := fun s h h' => by
    cases b
    exacts [hdis.ne_of_mem h h' rfl, hdis.ne_of_mem h' h rfl]
  have hopen : IsOpen (D b \ range e) := by
    have : D b \ range e = (D (!b) ∪ range e)ᶜ := by
      ext s
      have h1 := hmem s
      have h2 := hnot s
      cases b <;> simp only [mem_sdiff, mem_compl_iff, mem_union, Bool.not_false,
        Bool.not_true] at h1 h2 ⊢ <;> tauto
    rw [this]
    exact ((hD _).union (isCompact_range e.continuous).isClosed).isOpen_compl
  obtain ⟨H, hH⟩ := exists_homeomorph_disc_of_side (γ := γ) (W := (D b)ᶜ) (by fun_prop)
    (fun z w h => congrArg Prod.fst (he h)) hopen (hD b).isOpen_compl
    (disjoint_compl_right.mono_left sdiff_subset)
    (by
      ext s
      constructor
      · rintro (h | h) hs
        · obtain ⟨z, rfl⟩ := hs
          exact h.2 (mem_range_self _)
        · exact h (hγD hs)
      · intro hs
        by_cases h : s ∈ D b
        · exact Or.inl ((hDb.symm.subset h).resolve_right hs)
        · exact Or.inr h)
    (hne b) (by
      obtain ⟨s, hs⟩ := hne (!b)
      exact ⟨s, fun h => hnot s h hs.1⟩)
  exact ⟨(Homeomorph.setCongr hDb.symm).trans H, fun z _ => hH z⟩

/-- A sphere made of an annulus and a closed set at each end is the boundary of a cylinder. -/
theorem exists_homeomorph_cylinderSphere (he : Injective e) (hD : ∀ b, IsClosed (D b))
    (hdis : Disjoint (D false) (D true)) (hcover : D false ∪ D true ∪ range e = univ)
    (hmeet : ∀ b, D b ∩ range e = e '' {p | p.2 = intervalEnd b})
    (hne : ∀ b, (D b \ range e).Nonempty) :
    ∃ F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : ℂ × ℝ) 1,
      (∀ p, (F (e p) : ℂ × ℝ) = ((p.1 : ℂ), intervalLevel p.2)) ∧
      ∀ b s, s ∈ D b ↔ (F s : ℂ × ℝ).2 = intervalLevel (intervalEnd b) := by
  classical
  choose H hH using exists_homeomorph_endDisc he hD hdis hcover hmeet hne
  let G : Bool → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ × ℝ := fun b s =>
    if hs : s ∈ D b then ((H b ⟨s, hs⟩ : ℂ), intervalLevel (intervalEnd b)) else 0
  let F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ × ℝ := fun s =>
    if hs : s ∈ range e then ((hs.choose.1 : ℂ), intervalLevel hs.choose.2)
    else if s ∈ D false then G false s else G true s
  have hFe : ∀ p, F (e p) = ((p.1 : ℂ), intervalLevel p.2) := fun p => by
    have hs : e p ∈ range e := mem_range_self p
    simp only [F, dif_pos hs, he hs.choose_spec]
  have hFD : ∀ b s (hs : s ∈ D b),
      F s = ((H b ⟨s, hs⟩ : ℂ), intervalLevel (intervalEnd b)) := fun b s hs => by
    by_cases h : s ∈ range e
    · obtain ⟨⟨z, t⟩, rfl : t = intervalEnd b, rfl⟩ := (hmeet b).subset ⟨hs, h⟩
      rw [hFe, hH]
    · cases b
      · simp only [F, dif_neg h, if_pos hs, G, dif_pos hs]
      · simp only [F, dif_neg h, if_neg fun h0 => hdis.ne_of_mem h0 hs rfl, G, dif_pos hs]
  have hmem : ∀ s, (∃ b, s ∈ D b) ∨ s ∈ range e := fun s => by
    rcases hcover.symm.subset (mem_univ s) with (h | h) | h
    exacts [Or.inl ⟨_, h⟩, Or.inl ⟨_, h⟩, Or.inr h]
  have hiff : ∀ b s, s ∈ D b ↔ (F s).2 = intervalLevel (intervalEnd b) := fun b s => by
    constructor
    · intro hs
      rw [hFD b s hs]
    · intro h
      rcases hmem s with ⟨b', hs⟩ | ⟨p, rfl⟩
      · rw [hFD b' s hs] at h
        have := injective_intervalLevel h
        cases b <;> cases b' <;> first | exact hs | simp [intervalEnd] at this
      · rw [hFe] at h
        exact ((hmeet b).symm.subset (mem_image_of_mem e (injective_intervalLevel h))).1
  have hFc : Continuous F := by
    have hc : ∀ b, ContinuousOn F (D b) := fun b =>
      continuousOn_iff_continuous_domRestrict.2
        (((continuous_subtype_val.comp (H b).continuous).prodMk continuous_const).congr
          fun s => (hFD b s s.2).symm)
    let ee := (e.continuous.isClosedEmbedding he).isEmbedding.toHomeomorph
    have hce : ContinuousOn F (range e) := by
      refine continuousOn_iff_continuous_domRestrict.2 (ee.isQuotientMap.continuous_iff.2 ?_)
      refine (show Continuous fun p : Circle × Icc (0 : ℝ) 1 =>
        ((p.1 : ℂ), intervalLevel p.2) by unfold intervalLevel; fun_prop).congr fun p => ?_
      exact (hFe p).symm
    exact continuousOn_univ.1 (hcover ▸ ((hc false).union_of_isClosed (hc true) (hD _)
      (hD _)).union_of_isClosed hce ((hD _).union (hD _)) (isCompact_range e.continuous).isClosed)
  have hFs : ∀ s, F s ∈ sphere (0 : ℂ × ℝ) 1 := fun s => by
    rw [mem_sphere_zero_iff_norm, Prod.norm_def]
    rcases hmem s with ⟨b, hs⟩ | ⟨p, rfl⟩
    · rw [hFD b s hs, Real.norm_eq_abs, abs_intervalLevel_end]
      exact max_eq_right (mem_closedBall_zero_iff.1 (H b _).2)
    · rw [hFe, Real.norm_eq_abs, Circle.norm_coe]
      exact max_eq_left (abs_intervalLevel_le _)
  have hFi : Injective F := fun s t hst => by
    have key : ∀ b, s ∈ D b → s = t := fun b hs => by
      have ht : t ∈ D b := (hiff b t).2 (hst ▸ (hiff b s).1 hs)
      rw [hFD b s hs, hFD b t ht] at hst
      exact congrArg Subtype.val ((H b).injective (Subtype.ext (congrArg Prod.fst hst)))
    rcases hmem s with ⟨b, hs⟩ | ⟨p, rfl⟩
    · exact key b hs
    rcases hmem t with ⟨b, ht⟩ | ⟨q, rfl⟩
    · exact key b ((hiff b _).2 (hst ▸ (hiff b t).1 ht))
    rw [hFe, hFe, Prod.mk.injEq] at hst
    rw [show p = q from Prod.ext (Subtype.ext hst.1) (injective_intervalLevel hst.2)]
  have hFsurj : ∀ y : sphere (0 : ℂ × ℝ) 1, ∃ s, F s = y := by
    rintro ⟨⟨w, r⟩, hy⟩
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs] at hy
    by_cases hw : ‖w‖ = 1
    · have hr := abs_le.1 ((le_max_right _ _).trans hy.le)
      refine ⟨e (⟨w, mem_sphere_zero_iff_norm.2 hw⟩, ⟨(r + 1) / 2, by linarith, by linarith⟩), ?_⟩
      rw [hFe]
      exact Prod.ext rfl (by simp only [intervalLevel]; ring)
    · have hr : |r| = 1 := (max_choice ‖w‖ |r|).elim (fun h' => absurd (h'.symm.trans hy) hw)
        fun h' => h'.symm.trans hy
      obtain ⟨b, rfl⟩ := eq_intervalEnd_of_abs hr
      set w' : closedBall (0 : ℂ) 1 :=
        ⟨w, mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hy.le)⟩
      refine ⟨_, (hFD b _ ((H b).symm w').2).trans ?_⟩
      simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply, w']
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun s => (⟨F s, hFs s⟩ : sphere (0 : ℂ × ℝ) 1))
      ⟨fun s t hst => hFi (congrArg Subtype.val hst), fun y => (hFsurj y).imp
        fun s hs => Subtype.ext hs⟩) (hFc.subtype_mk _), hFe, hiff⟩

end sphere

/-- The closed unit ball of `ℂ × ℝ` is the cylinder. -/
theorem exists_homeomorph_cylinder :
    ∃ C : closedBall (0 : ℂ × ℝ) 1 ≃ₜ closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1,
      ∀ q, ((C q).1 : ℂ) = (q : ℂ × ℝ).1 ∧ intervalLevel (C q).2 = (q : ℂ × ℝ).2 := by
  let C : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1 := fun q =>
    (⟨q.1.1, mem_closedBall_zero_iff.2 ((le_max_left _ _).trans (mem_closedBall_zero_iff.1 q.2))⟩,
      ⟨(q.1.2 + 1) / 2, by
        have := abs_le.1 ((le_max_right ‖q.1.1‖ ‖q.1.2‖).trans (mem_closedBall_zero_iff.1 q.2))
        constructor <;> linarith⟩)
  have hC : Bijective C := by
    constructor
    · rintro ⟨⟨w, r⟩, hq⟩ ⟨⟨w', r'⟩, hq'⟩ hqq
      simp only [C, Prod.mk.injEq, Subtype.mk.injEq] at hqq
      exact Subtype.ext (Prod.ext hqq.1 (show r = r' by linarith [Subtype.ext_iff.1 hqq.2]))
    · rintro ⟨⟨w, hw⟩, t⟩
      refine ⟨⟨(w, intervalLevel t), mem_closedBall_zero_iff.2
        (max_le (mem_closedBall_zero_iff.1 hw) ?_)⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)⟩
      · exact abs_intervalLevel_le t
      · simp only [C, intervalLevel]
        ring
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective C hC)
    (show Continuous C by simp only [C]; fun_prop), fun q => ⟨rfl, ?_⟩⟩
  show 2 * ((q.1.2 + 1) / 2) - 1 = _
  ring

/-- A ball whose sphere is an annulus with a closed set at each end is a cylinder. -/
theorem exists_homeomorph_ballCylinder {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (e : C(Circle × Icc (0 : ℝ) 1, X))
    (he : Injective e) {D : Bool → Set X} (hD : ∀ b, IsClosed (D b))
    (hdis : Disjoint (D false) (D true))
    (hcover : D false ∪ D true ∪ range e = {x | ‖(h x : EuclideanSpace ℝ (Fin 3))‖ = 1})
    (hmeet : ∀ b, D b ∩ range e = e '' {p | p.2 = intervalEnd b})
    (hne : ∀ b, (D b \ range e).Nonempty) :
    ∃ ψ : X ≃ₜ closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1,
      (∀ p, ((ψ (e p)).1 : ℂ) = p.1 ∧ (ψ (e p)).2 = p.2) ∧
      ∀ b, ψ '' D b = {q | q.2 = intervalEnd b} := by
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X :=
    fun s => h.symm ⟨s, sphere_subset_closedBall s.2⟩
  have hιc : Continuous ι := h.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hh : ∀ s, ((h (ι s)) : EuclideanSpace ℝ (Fin 3)) = s := fun s => by simp [ι]
  have hιi : Injective ι := fun s t hst => Subtype.ext
    (congrArg Subtype.val (h.symm.injective hst) : _)
  have hιr : range ι = D false ∪ D true ∪ range e := by
    rw [hcover]
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      simp [hh]
    · intro hx
      exact ⟨⟨h x, mem_sphere_zero_iff_norm.2 hx⟩, by simp [ι]⟩
  let e' : C(Circle × Icc (0 : ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun p => ⟨h (e p), mem_sphere_zero_iff_norm.2 (hcover.subset (Or.inr (mem_range_self p)))⟩,
      (continuous_subtype_val.comp (h.continuous.comp e.continuous)).subtype_mk _⟩
  have he' : ∀ p, ι (e' p) = e p := fun p => h.symm_apply_apply (e p)
  have hre : ι ⁻¹' range e = range e' := by
    ext s
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, hιi ((he' p).trans hp)⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, (he' p).symm⟩
  have hDι : ∀ b, D b ⊆ range ι := fun b x hx => hιr.symm.subset (by cases b <;> simp [hx])
  obtain ⟨F, hFe, hFD⟩ := exists_homeomorph_cylinderSphere (e := e') (D := fun b => ι ⁻¹' D b)
    (fun p q hpq => he (by rw [← he', ← he', hpq])) (fun b => (hD b).preimage hιc)
    (hdis.preimage ι) (by rw [← hre, ← preimage_union, ← preimage_union, ← hιr, preimage_range])
    (fun b => by
      rw [← hre, ← preimage_inter, hmeet, show e '' _ = ι '' (e' '' _) by
        rw [← image_comp]; exact image_congr fun p _ => (he' p).symm, preimage_image_eq _ hιi])
    (fun b => by
      rw [← hre, ← preimage_sdiff]
      obtain ⟨x, hx⟩ := hne b
      obtain ⟨s, rfl⟩ := hDι b hx.1
      exact ⟨s, hx⟩)
  obtain ⟨G, hG⟩ := exists_homeomorph_closedBall_of_sphere F
  obtain ⟨C, hC⟩ := exists_homeomorph_cylinder
  refine ⟨(h.trans G).trans C, ?_⟩
  have hψ : ∀ s, ((((h.trans G).trans C) (ι s)).1 : ℂ) = (F s : ℂ × ℝ).1 ∧
      intervalLevel (((h.trans G).trans C) (ι s)).2 = (F s : ℂ × ℝ).2 := fun s => by
    have hs : h (ι s) = ⟨s, sphere_subset_closedBall s.2⟩ := h.apply_symm_apply _
    simp only [Homeomorph.trans_apply, hs]
    exact ⟨(hC _).1.trans (congrArg Prod.fst (hG s)), (hC _).2.trans (congrArg Prod.snd (hG s))⟩
  refine ⟨fun p => ?_, fun b => ?_⟩
  · rw [← he']
    exact ⟨(hψ _).1.trans (congrArg Prod.fst (hFe p)),
      injective_intervalLevel ((hψ _).2.trans (congrArg Prod.snd (hFe p)))⟩
  · refine Subset.antisymm ?_ fun q (hq : q.2 = intervalEnd b) => ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, rfl⟩ := hDι b hx
      exact injective_intervalLevel ((hψ s).2.trans ((hFD b s).1 hx))
    · obtain ⟨⟨w, hw⟩, r⟩ := q
      obtain rfl : r = intervalEnd b := hq
      obtain ⟨s, hs⟩ : ∃ s, (F s : ℂ × ℝ) = (w, intervalLevel (intervalEnd b)) :=
        ⟨F.symm ⟨(w, intervalLevel (intervalEnd b)), mem_sphere_zero_iff_norm.2 ((Prod.norm_def _).trans
          (by rw [Real.norm_eq_abs, abs_intervalLevel_end]
              exact max_eq_right (mem_closedBall_zero_iff.1 hw)))⟩, by simp⟩
      exact ⟨ι s, (hFD b s).2 (by rw [hs]), Prod.ext (Subtype.ext ((hψ s).1.trans (by rw [hs])))
        (injective_intervalLevel ((hψ s).2.trans (by rw [hs])))⟩

end TopologicalFour.Skyscraper
