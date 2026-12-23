import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.TopHomology
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Puncture
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietorisExact
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldTop
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Canon.Other.Proofs.Manifold.Surface

/-!
# Collapsing the boundary circle of a surface

A collar makes the neighbourhood of the collapsed circle a disc, so the quotient is a closed
surface. It has non-zero second homology while the punctured surface has none, so a multiple of
the small circle around the new point bounds in the punctured surface. As the first homology of
the latter has no torsion, the circle bounds, and first homology does not change.

## Main results

* `Canon.IsSurfaceOfType.collapse_boundary`
-/

noncomputable section

open Set Function Filter Topology Metric

namespace Canon

variable {A Q : Type} [TopologicalSpace A] [TopologicalSpace Q]

/-- The punctured disc is equivalent to the circle. -/
theorem nonempty_homotopyEquiv_punctured_ball :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(ball (0 : ℂ) 1 \ {0}) (sphere (0 : ℂ) 1)) := by
  have h0 : ∀ w : ↥(ball (0 : ℂ) 1 \ {0}), (0 : ℝ) < ‖(w : ℂ)‖ := fun w => norm_pos_iff.2 w.2.2
  have hunit : ∀ w : ↥(ball (0 : ℂ) 1 \ {0}), ‖(‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ)‖ = 1 := fun w => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 w).ne']
  let toS : C(↥(ball (0 : ℂ) 1 \ {0}), sphere (0 : ℂ) 1) :=
    ⟨fun w => ⟨(‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ), mem_sphere_zero_iff_norm.2 (hunit w)⟩,
      (((continuous_norm.comp continuous_subtype_val).inv₀ fun w => (h0 w).ne').smul
        continuous_subtype_val).subtype_mk _⟩
  let ofS : C(sphere (0 : ℂ) 1, ↥(ball (0 : ℂ) 1 \ {0})) :=
    ⟨fun u => ⟨(2⁻¹ : ℝ) • (u : ℂ), by
      constructor
      · simp; norm_num
      · simpa using ne_of_mem_sphere u.2 one_ne_zero⟩, by fun_prop⟩
  refine ⟨⟨toS, ofS, ⟨?_⟩, ?_⟩⟩
  · have key : ∀ (s : unitInterval) (w : ↥(ball (0 : ℂ) 1 \ {0})),
        ((1 - (s : ℝ)) * 2⁻¹ + s * ‖(w : ℂ)‖) • ((‖(w : ℂ)‖⁻¹ : ℝ) • (w : ℂ)) ∈
          ball (0 : ℂ) 1 \ {0} := fun s w => by
      have hw := mem_ball_zero_iff.1 w.2.1
      have hpos : 0 < (1 - (s : ℝ)) * 2⁻¹ + s * ‖(w : ℂ)‖ := by
        rcases s.2.2.lt_or_eq with h | h
        · have := mul_nonneg s.2.1 (h0 w).le
          nlinarith
        · simp [h, h0 w]
      refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
      · rw [norm_smul, hunit, Real.norm_of_nonneg hpos.le, mul_one]
        rcases s.2.1.lt_or_eq with h | h
        · nlinarith [mul_lt_mul_of_pos_left hw h, s.2.2]
        · rw [← h]; norm_num
      · have := congrArg norm (mem_singleton_iff.1 h)
        rw [norm_smul, hunit, Real.norm_of_nonneg hpos.le, mul_one, norm_zero] at this
        linarith
    exact
      { toFun := fun p => ⟨_, key p.1 p.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.smul
            (Continuous.add (by fun_prop)
              (Continuous.mul (by fun_prop)
                (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))) ?_) _
          exact (((continuous_norm.comp continuous_subtype_val).inv₀ fun w => (h0 w).ne').smul
            continuous_subtype_val).comp continuous_snd
        map_zero_left := fun w => Subtype.ext (by simp [toS, ofS])
        map_one_left := fun w => Subtype.ext (by simp [(h0 w).ne']) }
  · have e : toS.comp ofS = ContinuousMap.id _ := ContinuousMap.ext fun u => Subtype.ext (by
      simp [toS, ofS])
    rw [e]

section Collar

variable (ι : C(Circle × unitInterval, A))

/-- The push of time `s` along a collar, which moves the points below height `(1 - s) / 2` up to
that height. -/
theorem exists_push_collar [T2Space A] (hι : Injective ι)
    (hopen : IsOpen (ι '' {p | (p.2 : ℝ) < 1}))
    (hbd : manifoldBoundary 2 A = ι '' {p | (p.2 : ℝ) = 0}) :
    ∃ H : C(unitInterval × A, A), (∀ a, H (1, a) = a) ∧
      (∀ s a, a ∈ manifoldInterior 2 A → H (s, a) ∈ manifoldInterior 2 A) ∧
      ∀ a, H (0, a) ∈ manifoldInterior 2 A := by
  classical
  have hemb := (ι.continuous.isClosedEmbedding hι)
  let e := hemb.isEmbedding.toHomeomorph
  let lift : unitInterval × range ι → A := fun q =>
    ι ((e.symm q.2).1, ⟨max ((e.symm q.2).2 : ℝ) ((1 - (q.1 : ℝ)) * 2⁻¹),
      le_max_of_le_left (e.symm q.2).2.2.1,
      max_le (e.symm q.2).2.2.2 (by nlinarith [q.1.2.1, q.1.2.2])⟩)
  have hlift : Continuous lift := by
    refine ι.continuous.comp (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)) <;> fun_prop
  let F : unitInterval × A → A := fun q =>
    if h : q.2 ∈ range ι then lift (q.1, ⟨q.2, h⟩) else q.2
  have hF : ∀ s p, F (s, ι p) = ι (p.1, ⟨max (p.2 : ℝ) ((1 - (s : ℝ)) * 2⁻¹),
      le_max_of_le_left p.2.2.1, max_le p.2.2.2 (by nlinarith [s.2.1, s.2.2])⟩) := fun s p => by
    simp only [F, dif_pos (mem_range_self p), lift]
    rw [show (⟨ι p, mem_range_self p⟩ : range ι) = e p from rfl]
    simp [Homeomorph.symm_apply_apply]
  have hout : ∀ q : unitInterval × A, q.2 ∉ ι '' {p | (p.2 : ℝ) < 1} → F q = q.2 := by
    rintro ⟨s, a⟩ ha
    by_cases h : a ∈ range ι
    · obtain ⟨p, rfl⟩ := h
      have hp : (p.2 : ℝ) = 1 := le_antisymm p.2.2.2 (not_lt.1 fun hlt => ha ⟨p, hlt, rfl⟩)
      rw [hF]
      refine congrArg ι (Prod.ext rfl (Subtype.ext ?_))
      simp only [hp]
      exact max_eq_left (by nlinarith [s.2.1, s.2.2])
    · exact dif_neg h
  have hcont : Continuous F := by
    have hu : (Prod.snd ⁻¹' range ι : Set (unitInterval × A)) ∪
        Prod.snd ⁻¹' (ι '' {p | (p.2 : ℝ) < 1})ᶜ = univ :=
      eq_univ_of_forall fun q => (em (q.2 ∈ range ι)).imp id fun h h' =>
        h (image_subset_range _ _ h')
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_
      (continuous_snd.continuousOn.congr fun q hq => hout q hq)
      (hemb.isClosed_range.preimage continuous_snd) (hopen.isClosed_compl.preimage continuous_snd)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hlift.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q => q.2))).congr
        fun q => by
          show _ = F q.1
          simp only [F]
          rw [dif_pos (show q.1.2 ∈ range ι from q.2)]
          rfl
  have hmem : ∀ p, ι p ∈ manifoldInterior 2 A ↔ (p.2 : ℝ) ≠ 0 := fun p => by
    rw [← not_iff_not, not_not]
    show ι p ∈ manifoldBoundary 2 A ↔ _
    rw [hbd]
    exact hι.mem_set_image
  refine ⟨⟨F, hcont⟩, fun a => ?_, fun s a ha => ?_, fun a => ?_⟩
  · show F (1, a) = a
    by_cases h : a ∈ range ι
    · obtain ⟨p, rfl⟩ := h
      rw [hF]
      refine congrArg ι (Prod.ext rfl (Subtype.ext ?_))
      simp [p.2.2.1]
    · exact dif_neg h
  · show F (s, a) ∈ _
    by_cases h : a ∈ range ι
    · obtain ⟨p, rfl⟩ := h
      rw [hF, hmem]
      exact ((lt_of_le_of_ne p.2.2.1 ((hmem p).1 ha).symm).trans_le (le_max_left _ _)).ne'
    · rwa [show F (s, a) = a from dif_neg h]
  · show F (0, a) ∈ _
    by_cases h : a ∈ range ι
    · obtain ⟨p, rfl⟩ := h
      rw [hF, hmem]
      exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
    · rw [show F (0, a) = a from dif_neg h]
      by_contra hb
      exact h (image_subset_range _ _ (hbd.subset hb))

/-- A surface with a collar is equivalent to its interior, by the inclusion. -/
theorem exists_homotopyEquiv_interior [T2Space A] (hι : Injective ι)
    (hopen : IsOpen (ι '' {p | (p.2 : ℝ) < 1}))
    (hbd : manifoldBoundary 2 A = ι '' {p | (p.2 : ℝ) = 0}) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(manifoldInterior 2 A) A) := by
  obtain ⟨H, h1, hint, h0⟩ := exists_push_collar ι hι hopen hbd
  let r : C(A, ↥(manifoldInterior 2 A)) :=
    ⟨fun a => ⟨H (0, a), h0 a⟩, (H.continuous.comp (Continuous.prodMk_right 0)).subtype_mk _⟩
  exact ⟨⟨subtypeInclusion _, r, ⟨
    { toFun := fun p => ⟨H (p.1, p.2), hint p.1 p.2 p.2.2⟩
      continuous_toFun := (H.continuous.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun a => rfl
      map_one_left := fun a => Subtype.ext (h1 a) }⟩, ⟨
    { toFun := fun p => H p
      continuous_toFun := H.continuous
      map_zero_left := fun a => rfl
      map_one_left := h1 }⟩⟩⟩

variable [T2Space Q] (f : C(A, Q)) (c : Q)

/-- Collapsing the outer circle of a collar gives a disc around the new point. -/
theorem exists_disc [CompactSpace A] (hι : Injective ι)
    (hopen : IsOpen (ι '' {p | (p.2 : ℝ) < 1}))
    (hsurj : Surjective f) (hfc : ∀ a, f a = c ↔ a ∈ ι '' {p | (p.2 : ℝ) = 0})
    (hinj : ∀ a b, f a = f b → a = b ∨ f a = c) :
    ∃ q : ball (0 : ℂ) 1 → Q, IsEmbedding q ∧ IsOpen (range q) ∧ q ⟨0, by simp⟩ = c := by
  let D := closedBall (0 : ℂ) 1
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let q₀ : D → Q := fun w =>
    f (ι (circleDir w, ⟨‖(w : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩))
  have hzero : ∀ z (t : unitInterval), (t : ℝ) = 0 → f (ι (z, t)) = c := fun z t ht =>
    (hfc _).2 ⟨(z, t), ht, rfl⟩
  let P : C(Circle × unitInterval, D) :=
    ⟨fun p => ⟨((p.2 : ℝ) : ℂ) * p.1, mem_closedBall_zero_iff.2 (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg p.2.2.1]
        exact p.2.2.2)⟩,
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩
  have hP : Surjective P := fun w =>
    ⟨(circleDir w, ⟨‖(w : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩),
      Subtype.ext (norm_mul_circleDir _)⟩
  have hqP : q₀ ∘ P = f ∘ ι := funext fun p => by
    have hn : ‖((P p : D) : ℂ)‖ = (p.2 : ℝ) := by
      show ‖((p.2 : ℝ) : ℂ) * p.1‖ = _
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg p.2.2.1]
    rcases p.2.2.1.lt_or_eq with h | h
    · refine congrArg (fun p => f (ι p)) (Prod.ext ?_ (Subtype.ext hn))
      exact circleDir_mul h p.1
    · exact (hzero _ _ (hn.trans h.symm)).trans (hzero p.1 p.2 h.symm).symm
  have hq₀ : Continuous q₀ :=
    (P.continuous.isClosedMap.isQuotientMap P.continuous hP).continuous_iff.2
      (hqP ▸ f.continuous.comp ι.continuous)
  have hq₀i : Injective q₀ := fun w w' h => by
    refine Subtype.ext ?_
    rcases hinj _ _ h with e | e
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (hι e)
      rw [← norm_mul_circleDir (w : ℂ), ← norm_mul_circleDir (w' : ℂ), e1]
      exact congrArg (fun t : ℝ => (t : ℂ) * circleDir (w' : ℂ)) (congrArg Subtype.val e2)
    · have z : ∀ v : D, q₀ v = c → (v : ℂ) = 0 := fun v hv => by
        obtain ⟨p, hp, hpv⟩ := (hfc _).1 hv
        exact norm_eq_zero.1 (((congrArg (fun x : Circle × unitInterval => (x.2 : ℝ))
          (hι hpv)).symm).trans (hp : (p.2 : ℝ) = 0))
      rw [z w e, z w' (h.symm.trans e)]
  let q : ball (0 : ℂ) 1 → Q := fun w => q₀ ⟨w, ball_subset_closedBall w.2⟩
  refine ⟨q, (hq₀.isClosedEmbedding hq₀i).isEmbedding.comp
    (IsEmbedding.subtypeVal.codRestrict _ _), ?_, hzero _ _ (by simp)⟩
  have hrange : range q = (f '' (ι '' {p | (p.2 : ℝ) < 1})ᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩ ⟨a, ha, hay⟩
      rcases hinj _ _ hay with e | e
      · exact ha ⟨_, mem_ball_zero_iff.1 w.2, e.symm⟩
      · obtain ⟨p, hp, hpa⟩ := (hfc a).1 e
        exact ha ⟨p, (show (p.2 : ℝ) < 1 by rw [(hp : (p.2 : ℝ) = 0)]; norm_num), hpa⟩
    · intro hy
      obtain ⟨a, rfl⟩ := hsurj y
      obtain ⟨p, hp, rfl⟩ := not_notMem.1 fun ha => hy ⟨a, ha, rfl⟩
      refine ⟨⟨P p, mem_ball_zero_iff.2 ?_⟩, congrFun hqP p⟩
      show ‖((p.2 : ℝ) : ℂ) * p.1‖ < 1
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg p.2.2.1]
      exact hp
  rw [hrange]
  exact ((hopen.isClosed_compl.isCompact).image f.continuous).isClosed.isOpen_compl

end Collar

/-- Removing a point leaves first homology unchanged on a closed orientable surface, if the
homology of the rest has no torsion. -/
theorem nonempty_equiv_reducedHomology_compl_point [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    (hQ : IsOrientableManifold 2 Q) (hint : manifoldInterior 2 Q = univ) {c : Q}
    {q : ball (0 : ℂ) 1 → Q} (hq : IsEmbedding q) (hqo : IsOpen (range q))
    (hqc : q ⟨0, by simp⟩ = c) [PathConnectedSpace ↥({c}ᶜ : Set Q)]
    (htf : ∀ (k : ℤ) (a : ReducedHomology ↥({c}ᶜ : Set Q) 1), k • a = 0 → k = 0 ∨ a = 0) :
    Nonempty (ReducedHomology ↥({c}ᶜ : Set Q) 1 ≃+ ReducedHomology Q 1) := by
  choose e he using fun x => (hint.symm ▸ mem_univ x : x ∈ manifoldInterior 2 Q)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (1 + 1))) Q :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := fun x => mem_range_self x }
  set U : Set Q := {c}ᶜ
  set V : Set Q := range q
  have hU : IsOpen U := isOpen_compl_singleton
  have hcV : c ∈ V := ⟨_, hqc⟩
  have hcover : U ∪ V = univ := eq_univ_of_forall fun x =>
    (em (x = c)).elim (fun h => Or.inr (h ▸ hcV)) Or.inl
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace V := hq.toHomeomorph.symm.contractibleSpace
  -- the punctured disc
  let p : ↥(ball (0 : ℂ) 1 \ {0}) → Q := fun w => q ⟨w, w.2.1⟩
  have hp : IsEmbedding p := hq.comp (IsEmbedding.subtypeVal.codRestrict _ _)
  have hpr : range p = U ∩ V := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨fun h => w.2.2 (congrArg Subtype.val (hq.injective (h.trans hqc.symm))), _, rfl⟩
    · rintro ⟨hx, w, rfl⟩
      exact ⟨⟨w, w.2, fun h => hx (by
        rw [mem_singleton_iff, ← hqc]; exact congrArg q (Subtype.ext h))⟩, rfl⟩
  obtain ⟨hp'⟩ := nonempty_homotopyEquiv_punctured_ball
  let G := ((hp.toHomeomorph.trans (Homeomorph.setCongr hpr)).symm.toHomotopyEquiv.trans hp')
  obtain ⟨⟨E₀⟩, hS⟩ := reducedHomology_sphere 1 ℂ Complex.finrank_real_complex
  let E : ReducedHomology ↥(U ∩ V) 1 ≃+ ℤ := (reducedEquivOfHomotopyEquiv G 1).trans E₀
  have : Subsingleton (ReducedHomology ↥(U ∩ V) 0) :=
    have := hS 0 zero_ne_one
    (reducedEquivOfHomotopyEquiv G 0).injective.subsingleton
  have hV₁ : Subsingleton (ReducedHomology V 1) := subsingleton_reducedHomology_of_contractible
  have hV₂ : Subsingleton (ReducedHomology V 2) := subsingleton_reducedHomology_of_contractible
  -- no second homology off the point
  have hU₂ : Subsingleton (ReducedHomology U 2) := by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin (1 + 1))) U :=
      (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin (1 + 1)))
        (⟨U, hU⟩ : TopologicalSpace.Opens Q))
    have : NoncompactSpace U := by
      refine ⟨fun hc => ?_⟩
      have hclosed : IsClosed U := by
        simpa using (hc.image continuous_subtype_val).isClosed
      rcases isClopen_iff.1 (⟨hclosed, hU⟩ : IsClopen U) with h | h
      · exact (inferInstance : Nonempty U).elim fun u => (h ▸ u.2 : u.1 ∈ (∅ : Set Q))
      · exact (h.symm ▸ mem_univ c : c ∈ U) rfl
    have := subsingleton_singularHomology_of_noncompact (M := U) (m := 1) le_rfl
    exact (reducedHomologyEquiv U 1).injective.subsingleton
  -- a multiple of the small circle bounds off the point
  obtain ⟨x, hxf⟩ :=
    hQ.exists_isFundamentalClass (m := 1) (manifoldBoundary_eq_empty_iff.2 hint)
  have hgen := hxf.bijective
  have hx : x ≠ 0 := fun h => absurd (@hgen.1 1 0 (by simp [h])) one_ne_zero
  set y := connectingMap hU hqo hcover 1 ((reducedHomologyEquiv Q 1).symm x) with hy
  have hy0 : y ≠ 0 := fun h => by
    obtain ⟨u, v, huv⟩ := exists_eq_add_of_connectingMap_eq_zero hU hqo hcover h
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero] at huv
    exact hx ((AddEquiv.map_eq_zero_iff _).1 huv.symm)
  have hyU := (reducedMap_inclusion_connectingMap hU hqo hcover
    ((reducedHomologyEquiv Q 1).symm x)).1
  rw [← hy] at hyU
  have hkill : ∀ w : ReducedHomology ↥(U ∩ V) 1,
      reducedMap (ContinuousMap.inclusion inter_subset_left) 1 w = (0 : ReducedHomology U 1) :=
    fun w => by
      have e : E y • w = E w • y := E.injective (by
        rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm])
      have h := congrArg (reducedMap (ContinuousMap.inclusion
        (inter_subset_left : U ∩ V ⊆ U)) 1) e
      rw [map_zsmul, map_zsmul, hyU, smul_zero] at h
      exact (htf _ _ h).resolve_left fun h0 => hy0 ((AddEquiv.map_eq_zero_iff E).1 h0)
  refine ⟨AddEquiv.ofBijective (reducedMap (subtypeInclusion U) 1)
    ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun z => ?_⟩⟩
  · obtain ⟨w, hw, -⟩ := exists_inter_of_add_eq_zero hU hqo hcover (u := u) (v := 0)
      (by rw [hu, map_zero, add_zero])
    rw [← hw, hkill]
  · obtain ⟨u, v, huv⟩ := exists_eq_add_of_connectingMap_eq_zero hU hqo hcover (n := 0) (x := z)
      (Subsingleton.elim _ _)
    exact ⟨u, by rwa [Subsingleton.elim v 0, map_zero, add_zero] at huv⟩

/-- Collapsing the boundary circle of a surface of genus `g` with a collar gives the closed
surface of genus `g`. -/
theorem IsSurfaceOfType.collapse_boundary {g : ℕ} (hA : IsSurfaceOfType g 1 A)
    (ι : C(Circle × unitInterval, A)) (hι : Injective ι)
    (hopen : IsOpen (ι '' {p | (p.2 : ℝ) < 1}))
    (hbd : manifoldBoundary 2 A = ι '' {p | (p.2 : ℝ) = 0}) [T2Space Q] (f : C(A, Q))
    (hsurj : Surjective f) (c : Q) (hfc : ∀ a, f a = c ↔ a ∈ manifoldBoundary 2 A)
    (hinj : ∀ a b, f a = f b → a = b ∨ f a = c) : IsSurfaceOfType g 0 Q := by
  obtain ⟨hAM, 𝒜, hcov, h𝒜⟩ := hA.orientable
  have := hA.compactSpace
  have := hA.connectedSpace
  have := hAM.t2Space
  have := hAM.locallyPathConnectedSpace
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : CompactSpace Q := hsurj.compactSpace f.continuous
  have : PathConnectedSpace Q := hsurj.pathConnectedSpace f.continuous
  obtain ⟨q, hq, hqo, hqc⟩ := exists_disc ι f c hι hopen hsurj (by rwa [hbd] at hfc) hinj
  -- off the point, the interior
  have hpre : f ⁻¹' {c}ᶜ = manifoldInterior 2 A := by
    ext a
    simp [hfc, manifoldBoundary]
  have hbij : Bijective (({c}ᶜ : Set Q).restrictPreimage f) := ⟨fun a b h => by
    have h' : f a = f b := congrArg Subtype.val h
    exact Subtype.ext ((hinj _ _ h').resolve_right a.2),
    Surjective.restrictPreimage (t := {c}ᶜ) hsurj⟩
  let ψ : ↥(manifoldInterior 2 A) ≃ₜ ↥({c}ᶜ : Set Q) :=
    (Homeomorph.setCongr hpre.symm).trans (isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨f.continuous.restrictPreimage, f.continuous.isClosedMap.restrictPreimage _, hbij⟩).homeomorph
  obtain ⟨H⟩ := exists_homotopyEquiv_interior ι hι hopen hbd
  have : PathConnectedSpace ↥(manifoldInterior 2 A) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isOpen_manifoldInterior.isConnected_iff_isPathConnected.1
      ⟨⟨_, (H.invFun (Classical.arbitrary A)).2⟩, hAM.isPreconnected_manifoldInterior⟩)
  have : PathConnectedSpace ↥({c}ᶜ : Set Q) := ψ.surjective.pathConnectedSpace ψ.continuous
  have : Nonempty ↥(manifoldInterior 2 A) := PathConnectedSpace.nonempty
  have : Nonempty ↥({c}ᶜ : Set Q) := PathConnectedSpace.nonempty
  let Φ : OpenPartialHomeomorph Q A :=
    (((isOpen_compl_singleton (x := c)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      Subtype.val).symm.trans ψ.symm.toOpenPartialHomeomorph).trans
      (isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)
  have hΦ : ∀ x, x ∈ Φ.source ↔ x ≠ c := fun x => by simp [Φ]
  have hΦi : ∀ x, x ≠ c → Φ x ∈ manifoldInterior 2 A := fun x hx => by
    simp [Φ]
  -- the closed surface
  let R := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have hqin : c ∈ manifoldInterior 2 Q := by
    let gq : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → Q := fun w =>
      q ⟨R.symm w, by simpa using mem_ball_zero_iff.1 w.2⟩
    have hgq : IsEmbedding gq :=
      hq.comp ((R.symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _)
    have hgqr : range gq = range q := by
      refine Subset.antisymm (range_subset_iff.2 fun w => mem_range_self _) ?_
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨R w, by simpa using mem_ball_zero_iff.1 w.2⟩, congrArg q (Subtype.ext (by simp))⟩
    have := CircleBoundary.mem_interior_of_plane isOpen_ball hgq (hgqr ▸ hqo) ⟨0, by simp⟩
    simpa [gq, hqc] using this
  have hint : manifoldInterior 2 Q = univ := eq_univ_of_forall fun x => by
    rcases eq_or_ne x c with rfl | hx
    · exact hqin
    · exact (OpenPartialHomeomorph.mem_manifoldInterior_iff Φ ((hΦ x).2 hx)).2 (hΦi x hx)
  have : SecondCountableTopology Q := by
    choose e he using fun x => (hint.symm ▸ mem_univ x : x ∈ manifoldInterior 2 Q)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Q :=
      { atlas := range e
        chartAt := e
        mem_chart_source := he
        chart_mem_atlas := fun x => mem_range_self x }
    exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) Q
  have hQ : IsOrientableManifold 2 Q := by
    refine isOrientableManifold_of_puncture one_lt_two
      (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint) hqin
      ((Φ.trans ·) '' 𝒜) (fun x _ hx => ?_) ?_ ?_
    · obtain ⟨e, he, hxe⟩ := hcov _ (hΦi x hx)
      exact ⟨_, mem_image_of_mem _ he, (hΦ x).2 hx, hxe⟩
    · rintro _ ⟨e, -, rfl⟩ hc
      exact (hΦ c).1 hc.1 rfl
    · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x ⟨hx, hx'⟩
      refine HasLocalClass.congr (h𝒜 e he e' he' (Φ x) ⟨hx.2, hx'.2⟩) ?_
      have : ∀ᶠ z in 𝓝 (e (Φ x)), e.symm z ∈ Φ.target :=
        (e.symm.continuousAt (e.map_source hx.2)).preimage_mem_nhds
          (Φ.open_target.mem_nhds (by rw [e.left_inv hx.2]; exact Φ.map_source hx.1))
      filter_upwards [this] with z hz
      simp [Φ.right_inv hz]
  -- first homology
  have : ConnectedSpace Q := inferInstance
  have hfree : ∀ a : A, Nonempty (ReducedHomology ↥({c}ᶜ : Set Q) 1 ≃+ (Fin (2 * g) → ℤ)) :=
    fun a => (hA.firstHomology a).map fun E =>
      ((reducedEquivOfHomotopyEquiv (ψ.symm.toHomotopyEquiv.trans H) 1).trans
        (reducedHomologyEquiv A 0)).trans
          ((Hurewicz.hurewiczIso a).toLinearEquiv.toAddEquiv.symm.trans E)
  obtain ⟨F⟩ := hfree (Classical.arbitrary A)
  obtain ⟨G⟩ := nonempty_equiv_reducedHomology_compl_point hQ hint hq hqo hqc fun k a h => by
    have h' := congrArg F h
    rw [map_zsmul, map_zero, smul_eq_zero] at h'
    exact h'.imp id (AddEquiv.map_eq_zero_iff F).1
  refine ⟨hQ, inferInstance, inferInstance, ?_, fun x => ?_⟩
  · have : IsEmpty (manifoldBoundary 2 Q) := by
      rw [manifoldBoundary_eq_empty_iff.2 hint]
      infer_instance
    have : IsEmpty (ConnectedComponents (manifoldBoundary 2 Q)) :=
      ⟨fun y => (ConnectedComponents.surjective_coe y).elim fun z _ => isEmptyElim z⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩
  · exact ⟨((Hurewicz.hurewiczIso x).toLinearEquiv.toAddEquiv.trans
      (reducedHomologyEquiv Q 0).symm).trans (G.symm.trans F)⟩

end Canon

end
