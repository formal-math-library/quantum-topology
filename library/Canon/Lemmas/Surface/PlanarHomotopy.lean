/-
A surface of finite type is homotopy equivalent to the surface of its planar points.
-/
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PunctureGroup

/-!
# Boundary circles and punctures up to homotopy

Let `D` be an open embedding of the plane into a Hausdorff space and `C` a closed set off the
closed disc of `D`.  Off any part of `C`, removing the closed disc or the open disc gives homotopy equivalent
spaces: a slightly larger disc is pushed outwards.  Removing the boundary circles one after the
other, a surface of type `(g, n, p)` is homotopy equivalent to the surface of its planar points,
so its homotopy type depends only on `g` and `n + p`.

## Main results

* `Surface.IsOfType.nonempty_homotopyEquiv_planar`.
* `Surface.IsOfType.nonempty_homotopyEquiv`: surfaces of types `(g, n, p)` and `(g, n', p')` with
  `n + p = n' + p'` are homotopy equivalent.
-/

open Set Metric Topology unitInterval

noncomputable section

namespace Surface

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Off a part of a closed set that does not meet the closed disc, removing the closed disc or
the open disc gives homotopy equivalent spaces. -/
theorem nonempty_homotopyEquiv_compl_closedBall_of_subset {D : EuclideanSpace ℝ (Fin 2) → M}
    (hD : IsOpenEmbedding D) {C B : Set M} (hB : IsClosed B)
    (hDB : Disjoint (D '' closedBall 0 1) B) (hCB : C ⊆ B) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(D '' closedBall 0 1 ∪ C)ᶜ
      ↥(D '' ball 0 1 ∪ C)ᶜ) := by
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ).exists_cthickening_subset_open (hB.preimage hD.continuous).isOpen_compl
    (fun x hx hxC => Set.disjoint_left.1 hDB (mem_image_of_mem D hx) hxC)
  rw [cthickening_closedBall hε.le zero_le_one, add_comm] at hsub
  -- the disc scaled so that its disc of radius `2` is the disc of radius `1 + ε` of `D`
  have hc : (0 : ℝ) < (1 + ε) / 2 := by linarith
  set E : EuclideanSpace ℝ (Fin 2) → M := fun v => D (((1 + ε) / 2 : ℝ) • v) with hEdef
  have hE : IsOpenEmbedding E :=
    hD.comp (Homeomorph.smulOfNeZero ((1 + ε) / 2 : ℝ) hc.ne').isOpenEmbedding
  have hinj := hE.injective
  have hE0 : E 0 ∈ D '' ball 0 1 := ⟨0, mem_ball_self one_pos, by simp [hEdef]⟩
  -- the push keeps the complement of the open disc and of `C`, and moves it off the closed disc
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x ∉ D '' ball 0 1 ∪ C,
      discPush E s x ∉ D '' ball 0 1 ∪ C ∧
        (x ∉ D '' closedBall 0 1 → discPush E s x ∉ D '' closedBall 0 1) ∧
          (s = 1 → discPush E s x ∉ D '' closedBall 0 1) := by
    intro s hs0 hs1 x hx
    rw [mem_union, not_or] at hx
    by_cases h : x ∈ E '' ball 0 2
    · obtain ⟨v, hv, rfl⟩ := h
      have hv0 : v ≠ 0 := fun h => hx.1 (h ▸ hE0)
      rw [discPush_apply hinj]
      have hle := norm_le_norm_radialPush hs0 hv0
      have hv2 : ‖v‖ ≤ 2 := (mem_ball_zero_iff.1 hv).le
      have h1 : 1 ≤ ‖((1 + ε) / 2 : ℝ) • v‖ := not_lt.1 fun h =>
        hx.1 ⟨_, mem_ball_zero_iff.2 h, rfl⟩
      have hle2 : ‖radialPush s v‖ ≤ 2 := by
        have hp := norm_pos_iff.2 hv0
        rw [radialPush, max_eq_left hv2, norm_smul, Real.norm_eq_abs, abs_of_nonneg
          (add_nonneg (by linarith) (mul_nonneg hs0 (by positivity))), add_mul, mul_assoc,
          div_mul_cancel₀ _ hp.ne']
        nlinarith
      have hnorm : ‖((1 + ε) / 2 : ℝ) • v‖ ≤ ‖((1 + ε) / 2 : ℝ) • radialPush s v‖ := by
        rw [norm_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      have hball : E (radialPush s v) ∉ D '' ball 0 1 := by
        rintro ⟨w, hw, e⟩
        rw [hD.injective e, mem_ball_zero_iff] at hw
        linarith
      refine ⟨?_, fun hxc => ?_, fun hs => ?_⟩
      · rintro (h | h)
        · exact hball h
        · refine hsub (mem_closedBall_zero_iff.2 ?_) (hCB h)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
          nlinarith
      · rintro ⟨w, hw, e⟩
        rw [hD.injective e, mem_closedBall_zero_iff] at hw
        exact hxc ⟨_, mem_closedBall_zero_iff.2 (hnorm.trans hw), rfl⟩
      · subst hs
        rintro ⟨w, hw, e⟩
        rw [hD.injective e, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos hc] at hw
        nlinarith [two_le_norm_radialPush_one hv0]
    · rw [discPush_of_notMem_image_ball hinj h]
      refine ⟨fun hh => hh.elim hx.1 hx.2, fun hxc => hxc, fun _ => ?_⟩
      rintro ⟨w, hw, rfl⟩
      refine h ⟨((1 + ε) / 2 : ℝ)⁻¹ • w, ?_, by
        simp only [hEdef, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc),
        inv_mul_lt_iff₀ hc]
      have := mem_closedBall_zero_iff.1 hw
      linarith
  -- the two spaces, the inclusion and the push
  have hsubset : (D '' closedBall 0 1 ∪ C)ᶜ ⊆ (D '' ball 0 1 ∪ C)ᶜ :=
    compl_subset_compl.2 (union_subset_union_left _ (image_mono ball_subset_closedBall))
  have hne : ∀ x : ↥(D '' ball 0 1 ∪ C)ᶜ, (x : M) ≠ E 0 := fun x h =>
    x.2 (Or.inl (h ▸ hE0))
  have hpush : Continuous fun q : ℝ × ↥(D '' ball 0 1 ∪ C)ᶜ => discPush E q.1 (q.2 : M) :=
    (PunctureGroup.continuousOn_discPush_compl_centre hE).comp_continuous
      (f := fun q : ℝ × ↥(D '' ball 0 1 ∪ C)ᶜ => (q.1, (q.2 : M))) (by fun_prop) fun q => hne q.2
  let ι : C(↥(D '' closedBall 0 1 ∪ C)ᶜ, ↥(D '' ball 0 1 ∪ C)ᶜ) :=
    ⟨inclusion hsubset, continuous_inclusion hsubset⟩
  have hr : ∀ x : ↥(D '' ball 0 1 ∪ C)ᶜ, discPush E 1 (x : M) ∈ (D '' closedBall 0 1 ∪ C)ᶜ :=
    fun x h => h.elim ((key 1 zero_le_one le_rfl x x.2).2.2 rfl)
      fun h => (key 1 zero_le_one le_rfl x x.2).1 (Or.inr h)
  let r : C(↥(D '' ball 0 1 ∪ C)ᶜ, ↥(D '' closedBall 0 1 ∪ C)ᶜ) :=
    ⟨fun x => ⟨discPush E 1 x, hr x⟩, (hpush.comp (by fun_prop :
      Continuous fun x : ↥(D '' ball 0 1 ∪ C)ᶜ => ((1 : ℝ), x))).subtype_mk hr⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id ↥(D '' ball 0 1 ∪ C)ᶜ) (ι.comp r) :=
    { toFun := fun q => ⟨discPush E (q.1 : ℝ) (q.2 : M), (key _ q.1.2.1 q.1.2.2 q.2 q.2.2).1⟩
      continuous_toFun := (hpush.comp (by fun_prop :
        Continuous fun q : I × ↥(D '' ball 0 1 ∪ C)ᶜ => ((q.1 : ℝ), q.2))).subtype_mk _
      map_zero_left := fun y => Subtype.ext (discPush_zero hinj _)
      map_one_left := fun y => rfl }
  have hin : ∀ q : I × ↥(D '' closedBall 0 1 ∪ C)ᶜ,
      discPush E (q.1 : ℝ) (q.2 : M) ∈ (D '' closedBall 0 1 ∪ C)ᶜ := fun q h =>
    h.elim ((key _ q.1.2.1 q.1.2.2 q.2 (hsubset q.2.2)).2.1 fun h => q.2.2 (Or.inl h))
      fun h => (key _ q.1.2.1 q.1.2.2 q.2 (hsubset q.2.2)).1 (Or.inr h)
  let H₂ : ContinuousMap.Homotopy (ContinuousMap.id ↥(D '' closedBall 0 1 ∪ C)ᶜ) (r.comp ι) :=
    { toFun := fun q => ⟨discPush E (q.1 : ℝ) (q.2 : M), hin q⟩
      continuous_toFun := (hpush.comp (by fun_prop :
        Continuous fun q : I × ↥(D '' closedBall 0 1 ∪ C)ᶜ =>
          ((q.1 : ℝ), inclusion hsubset q.2))).subtype_mk _
      map_zero_left := fun y => Subtype.ext (discPush_zero hinj _)
      map_one_left := fun y => rfl }
  exact ⟨⟨ι, r, ⟨H₂.symm⟩, ⟨H₁.symm⟩⟩⟩

/-- A surface of finite type is homotopy equivalent to the surface of its planar points. -/
theorem IsOfType.nonempty_homotopyEquiv_planar {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (h : IsOfType S g n p) :
    Nonempty (ContinuousMap.HomotopyEquiv {x : S // IsPlanarAt x} S) := by
  classical
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  have e₁ : {x : S // IsPlanarAt x} ≃ₜ ↥((⋃ j, D j '' closedBall 0 1) ∪ (P : Set (standard g)))ᶜ :=
    (e.subtype fun _ => (isPlanarAt_homeomorph_iff e).symm).trans
      (planarHomeomorphComplClosedDiscs D _ (fun x => StandardModel.exists_chart g x)
        (fun j => (hD j).continuous) P.finite_toSet)
  suffices ∀ s : Finset (Fin n), Nonempty (ContinuousMap.HomotopyEquiv
      ↥((⋃ j, D j '' closedBall 0 1) ∪ (P : Set (standard g)))ᶜ
      ↥((⋃ j, if j ∈ s then D j '' ball 0 1 else D j '' closedBall 0 1) ∪
        (P : Set (standard g)))ᶜ) by
    obtain ⟨f⟩ := this Finset.univ
    exact ⟨(e₁.toHomotopyEquiv.trans f).trans
      ((Homeomorph.setCongr (by simp)).trans e.symm).toHomotopyEquiv⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨(Homeomorph.setCongr (by simp)).toHomotopyEquiv⟩
  | insert a s ha ih =>
    obtain ⟨f⟩ := ih
    set F : Fin n → Set (standard g) := fun j =>
      if j ∈ s then D j '' ball 0 1 else D j '' closedBall 0 1 with hF
    have hFsub : ∀ j, F j ⊆ D j '' closedBall 0 1 := fun j => by
      simp only [hF]
      split
      exacts [image_mono ball_subset_closedBall, subset_rfl]
    set B : Set (standard g) :=
      (⋃ j ∈ {j | j ≠ a}, D j '' closedBall 0 1) ∪ (P : Set (standard g))
    have hB : IsClosed B := ((Set.toFinite _).isClosed_biUnion fun j _ =>
      ((isCompact_closedBall _ _).image (hD j).continuous).isClosed).union
        P.finite_toSet.isClosed
    have hdB : Disjoint (D a '' closedBall 0 1) B := by
      refine disjoint_union_right.2 ⟨?_, hDP a⟩
      exact disjoint_iUnion₂_right.2 fun j hj => hdisj (Ne.symm hj)
    -- the sets removed besides the disc `a` are in the middle between two closed sets
    obtain ⟨ψ⟩ : Nonempty (ContinuousMap.HomotopyEquiv
        ↥(D a '' closedBall 0 1 ∪ ((⋃ j ∈ {j | j ≠ a}, F j) ∪ (P : Set (standard g))))ᶜ
        ↥(D a '' ball 0 1 ∪ ((⋃ j ∈ {j | j ≠ a}, F j) ∪ (P : Set (standard g))))ᶜ) :=
      nonempty_homotopyEquiv_compl_closedBall_of_subset (hD a) hB hdB
        (union_subset_union_left _ (iUnion₂_mono fun j _ => hFsub j))
    have hsplit : ∀ (A : Set (standard g)) (G : Fin n → Set (standard g)), G a = A →
        (∀ j, j ≠ a → G j = F j) →
        (⋃ j, G j) ∪ (P : Set (standard g)) =
          A ∪ ((⋃ j ∈ {j | j ≠ a}, F j) ∪ (P : Set (standard g))) := by
      intro A G hGa hG
      rw [← union_assoc]
      congr 1
      ext x
      simp only [mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨j, hj⟩
        rcases eq_or_ne j a with rfl | hja
        · exact Or.inl (hGa ▸ hj)
        · exact Or.inr ⟨j, hja, hG j hja ▸ hj⟩
      · rintro (hx | ⟨j, hja, hj⟩)
        · exact ⟨a, hGa.symm ▸ hx⟩
        · exact ⟨j, (hG j hja).symm ▸ hj⟩
    exact ⟨(f.trans (Homeomorph.setCongr (congrArg compl (hsplit (D a '' closedBall 0 1) F
      (by simp [hF, ha]) fun j _ => rfl))).toHomotopyEquiv).trans (ψ.trans (Homeomorph.setCongr
        (congrArg compl (hsplit (D a '' ball 0 1) _ (by simp) fun j hj => by
          simp [hF, hj]).symm)).toHomotopyEquiv)⟩

/-- Surfaces of types `(g, n, p)` and `(g, n', p')` with `n + p = n' + p'` are homotopy
equivalent. -/
theorem IsOfType.nonempty_homotopyEquiv {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {g n p n' p' : ℕ} (h : IsOfType S g n p) (h' : IsOfType T g n' p') (he : n + p = n' + p') :
    Nonempty (ContinuousMap.HomotopyEquiv S T) := by
  obtain ⟨f⟩ := h.nonempty_homotopyEquiv_planar
  obtain ⟨f'⟩ := h'.nonempty_homotopyEquiv_planar
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType h.setOf_isPlanarAt
    (he ▸ h'.setOf_isPlanarAt)
  exact ⟨(f.symm.trans e.toHomotopyEquiv).trans f'⟩

end Surface
