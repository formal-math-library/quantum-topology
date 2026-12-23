/-
The free fundamental group of a non-orientable surface less discs and its boundary circles.
-/
import Canon.Lemmas.FundamentalGroup.DiscBands
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapValues

/-!
# The circles of the band model

The fundamental group of the model is free on the bands.  The central circle runs through the
columns and then twice through each band of a letter, the circle of a hole runs backwards
through its column, and the middle circle of a strip runs once through its letter.

## Main definitions and statements

* `NormalSurfaces.SeifertClass.Crosscap.boundaryWord`: the words of the circles.
* `NormalSurfaces.SeifertClass.Crosscap.segmentPath`: the segment of a curve.
* `NormalSurfaces.SeifertClass.Crosscap.exists_model`: the basis of the model.

This file contains lemmas and auxiliary definitions only.
-/

open Real Set Metric Function Topology unitInterval MulOpposite

noncomputable section

namespace NormalSurfaces.SeifertClass.Crosscap

/-- The words of the boundary circles: the `pⱼ`, and their product times the product of the
squares. -/
def boundaryWord (g m : ℕ) : Fin (m + 1) → FreeGroup (Fin g ⊕ Fin m) :=
  Fin.lastCases
    (((List.finRange m).map fun j =>
      (FreeGroup.of (Sum.inr j) : FreeGroup (Fin g ⊕ Fin m))).prod *
      ((List.finRange g).map fun i =>
        (FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin m)) ^ 2).prod)
    fun j => FreeGroup.of (Sum.inr j)

/-- The word of a circle other than the last is a generator. -/
@[simp]
theorem boundaryWord_castSucc (g m : ℕ) (j : Fin m) :
    boundaryWord g m j.castSucc = FreeGroup.of (Sum.inr j) := by
  simp [boundaryWord]

/-- The word of the last circle. -/
theorem boundaryWord_last (g m : ℕ) :
    boundaryWord g m (Fin.last m) = ((List.finRange m).map fun j =>
        (FreeGroup.of (Sum.inr j) : FreeGroup (Fin g ⊕ Fin m))).prod *
      ((List.finRange g).map fun i =>
        (FreeGroup.of (Sum.inl i) : FreeGroup (Fin g ⊕ Fin m)) ^ 2).prod := by
  simp [boundaryWord]

/-! ### Values on segments -/

section Segments

variable {K : Type*} [TopologicalSpace K]

/-- The segment of a curve between two parameters. -/
def segmentPath (F : C(ℝ, K)) (a b : ℝ) : Path (F a) (F b) :=
  (Path.segment a b).map F.continuous

/-- The segment in coordinates. -/
theorem segmentPath_apply (F : C(ℝ, K)) (a b : ℝ) (t : I) :
    segmentPath F a b t = F (a + (t : ℝ) * (b - a)) := by
  show F (Path.segment a b t) = _
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
  congr 1
  ring

variable {H : Type*} (Φ : ∀ a b : K, Path a b → H)
  (hhom : ∀ {a b : K} (p r : Path a b), p.Homotopic r → Φ _ _ p = Φ _ _ r)

include hhom in
/-- A reparametrised segment has the value of the segment. -/
theorem value_segmentPath_comp (F F' : C(ℝ, K)) (φ : C(ℝ, ℝ)) {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, F t = F' (φ t)) :
    Φ _ _ (segmentPath F a b) = Φ _ _ (segmentPath F' (φ a) (φ b)) := by
  rw [VanKampen.congr_of_forall_eq Φ (segmentPath F a b)
    (((Path.segment a b).map φ.continuous).map F'.continuous) fun t => ?_]
  · exact hhom _ _ ((SimplyConnectedSpace.paths_homotopic _ _).map F')
  · rw [segmentPath_apply]
    show _ = F' (φ (Path.segment a b t))
    rw [Path.segment_apply, AffineMap.lineMap_apply_ring', mul_comm, add_comm]
    refine h _ ?_
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab]
      constructor <;> nlinarith [t.2.1, t.2.2]
    · rw [uIcc_of_ge hab]
      constructor <;> nlinarith [t.2.1, t.2.2]

include hhom in
/-- A homotopy with fixed ends does not change the value of a segment. -/
theorem value_segmentPath_homotopy (F G : C(ℝ, K)) (Q : C(I × ℝ, K)) {a b : ℝ}
    (h0 : ∀ t, Q (0, t) = F t) (h1 : ∀ t, Q (1, t) = G t) (ha : ∀ u, Q (u, a) = F a)
    (hb : ∀ u, Q (u, b) = F b) :
    Φ _ _ (segmentPath F a b) = Φ _ _ (segmentPath G a b) := by
  have e₀ : F a = G a := (ha 1).symm.trans (h1 a)
  have e₁ : F b = G b := (hb 1).symm.trans (h1 b)
  refine (hhom _ ((segmentPath G a b).cast e₀ e₁) ⟨{
    toFun := fun z => Q (z.1, a + (z.2 : ℝ) * (b - a))
    continuous_toFun := by fun_prop
    map_zero_left := fun t => by simp [h0, segmentPath_apply]
    map_one_left := fun t => by simp [h1, segmentPath_apply]
    prop' := fun u t ht => by
      rcases ht with rfl | rfl <;> simp [ha, hb] }⟩).trans ?_
  exact VanKampen.congr_of_forall_eq Φ _ _ fun t => rfl

include hhom in
/-- **The rule of Chasles.** -/
theorem value_segmentPath_mul [Mul H]
    (hmul : ∀ {a b d : K} (p : Path a b) (r : Path b d), Φ _ _ (p.trans r) = Φ _ _ p * Φ _ _ r)
    (F : C(ℝ, K)) (a b c : ℝ) :
    Φ _ _ (segmentPath F a b) * Φ _ _ (segmentPath F b c) = Φ _ _ (segmentPath F a c) := by
  rw [← hmul]
  refine hhom _ _ ?_
  unfold segmentPath
  rw [← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic _ _).map F

end Segments

/-! ### The model -/

variable {g m : ℕ} {B : Type*} [TopologicalSpace B] {f : closedBall (0 : ℂ) 1 → B}

omit [TopologicalSpace B] in
/-- The central circle in coordinates. -/
theorem apply_holeDisc_last_circle (t : ℝ) :
    f (holeDisc g m (Fin.last m) (Surface.circlePlane (Circle.exp (π * t / g)))) =
      f (point g (1 / 4) t) := by
  refine congrArg f (Subtype.ext ?_)
  rw [coe_point ⟨by norm_num, by norm_num⟩, holeDisc, Fin.lastCases_last]
  show ((1 / 4 : ℝ) : ℂ) * _ = _
  rw [Surface.radialShrinkTo_of_norm_eq_one (by norm_num) (Surface.norm_circlePlane _)]
  congr 1
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;>
    simp [Surface.circlePlane, Complex.orthonormalBasisOneI_repr_apply]

omit [TopologicalSpace B] in
/-- The circle of a hole in coordinates. -/
theorem apply_holeDisc_castSucc_circle (k : Fin m) (θ : ℝ) :
    f (holeDisc g m k.castSucc (Surface.circlePlane (Circle.exp θ))) =
      f (point g (1 / 2 + holeRadius m * cos θ) (holeCentre m k + holeRadius m * sin θ)) := by
  rw [apply_holeDisc_castSucc (f := f) (g := g) (m := m),
    Surface.radialShrinkTo_of_norm_eq_one (by norm_num) (Surface.norm_circlePlane _)]
  simp [Surface.circlePlane, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The core with the bands is path connected, and holds the base point. -/
theorem core_union_bands_isPathConnected [T2Space B] (hg : 0 < g)
    (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w)
    (hq : IsQuotientMap f) {q : Fin g ⊕ Fin m → C(I × I, B)}
    (hqf : ∀ i, ⇑(q i) = bandFun f g m i) :
    f (point g (1 / 4) 0) ∈ core f g m ∧ IsPathConnected (core f g m ∪ ⋃ i, range (q i)) := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  obtain ⟨hh, -, hh4⟩ := spacing_bounds m
  have hρh : holeRadius m = spacing m / 3 := rfl
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hCsc : IsSimplyConnected (core f g m) := isSimplyConnected_core hg hfib hq.continuous
  -- the base point
  have hz0 : ((1 / 4 : ℝ), (0 : ℝ)) ∈ coreParams g m := by
    refine ⟨⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by positivity⟩⟩, ⟨0, by simp⟩, fun k => Or.inl ?_⟩
    obtain ⟨h1, -⟩ := holeCentre_bounds k
    show holeRadius m ≤ |0 - holeCentre m k|
    rw [zero_sub, abs_neg]
    exact le_trans (by linarith) (le_abs_self _)
  have ha₀ : f (point g (1 / 4) 0) ∈ core f g m := ⟨_, hz0, rfl⟩
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hpcU : IsPathConnected (core f g m ∪ ⋃ i, range (q i)) := by
    refine ⟨_, Or.inl ha₀, ?_⟩
    rintro x (hx | hx)
    · exact (hCsc.isPathConnected.joinedIn _ ha₀ x hx).mono subset_union_left
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (((hCsc.isPathConnected.union (isPathConnected_range (q i).continuous)
        ⟨q i (0, 0), by rw [hqf]; exact (bandFun_mem_core_iff hg hfib i (0, 0)).2 (Or.inl rfl),
          mem_range_self _⟩).joinedIn _ (Or.inl ha₀) x (Or.inr hi))).mono
          (union_subset_union_right _ (subset_iUnion (fun i => range (q i)) i))
  exact ⟨ha₀, hpcU⟩

omit [TopologicalSpace B] in
/-- The band maps are injective, disjoint, and meet the core in their ends. -/
theorem bandFun_family (hg : 0 < g)
    (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w) :
    (∀ i, Injective (bandFun f g m i)) ∧
    (∀ i j, i ≠ j → Disjoint (range (bandFun f g m i)) (range (bandFun f g m j))) ∧
    ∀ i, range (bandFun f g m i) ∩ core f g m = bandFun f g m i '' {p | p.2 = 0 ∨ p.2 = 1} := by
  refine ⟨fun i p p' h => ((bandFun_eq_iff hg hfib).1 h).2, fun i j hij => disjoint_left.2
    fun _ ⟨p, hp⟩ ⟨p', hp'⟩ => hij ((bandFun_eq_iff hg hfib).1 (hp.trans hp'.symm)).1,
    fun i => ?_⟩
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact ⟨p, (bandFun_mem_core_iff hg hfib i p).1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, rfl⟩, (bandFun_mem_core_iff hg hfib i p).2 hp⟩

/-- A circle represents the value of its loop, when an isomorphism of the group is read by a
multiplicative value of paths. -/
theorem representsLoop_value {X G : Type*} [TopologicalSpace X] [PathConnectedSpace X] [Group G]
    {a₀ : X} (ψ : FundamentalGroup X a₀ ≃* G) {Ψ : ∀ a b : X, Path a b → Gᵐᵒᵖ}
    (hmul : ∀ {a b c : X} (p : Path a b) (r : Path b c),
      Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r)
    (hhom : ∀ {a b : X} (p r : Path a b), p.Homotopic r → Ψ _ _ p = Ψ _ _ r)
    (hψ : ∀ l : Path a₀ a₀,
      ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop)
    (c : C(Circle, X)) : FundamentalGroup.RepresentsLoop
      (ψ.symm (unop (Ψ _ _ (FundamentalGroup.circleLoop c)))) c := by
  obtain ⟨p⟩ := PathConnectedSpace.joined a₀ (c 1)
  let g₀ := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
    (FundamentalGroup.circleClass c)
  have hg₀ : FundamentalGroup.RepresentsLoop g₀ c := ⟨p, MulEquiv.apply_symm_apply _ _⟩
  have h3 : ψ g₀ = unop (Ψ _ _ (p.trans ((FundamentalGroup.circleLoop c).trans p.symm))) :=
    hψ _
  rw [hmul, hmul, VanKampen.map_symm_of_mul hmul hhom, unop_mul, unop_mul, unop_inv] at h3
  rw [← ψ.symm_apply_apply g₀, h3] at hg₀
  exact hg₀.iff_isConj.2 (ψ.symm.toMonoidHom.map_isConj
    (isConj_iff.2 ⟨unop (Ψ _ _ p), by group⟩))

/-- **The basis of the model.**  The surface less the open discs is path-connected, its group is
free on the bands, each boundary circle represents its word or the inverse, and the middle
circle of the strip across a letter represents the letter. -/
theorem exists_model [T2Space B] (hg : 0 < g)
    (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w)
    (hq : IsQuotientMap f) :
    IsPathConnected (⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ ∧
    ∃ (y : ↥(⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ)
      (ψ : FundamentalGroup ↥(⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ y ≃*
        FreeGroup (Fin g ⊕ Fin m)),
      (∀ k : Fin (m + 1), ∃ ε : ℤˣ,
        ∀ c : C(Circle, ↥(⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ),
          (∀ z, (c z : B) = f (holeDisc g m k (Surface.circlePlane z))) →
          FundamentalGroup.RepresentsLoop (ψ.symm (boundaryWord g m k ^ (ε : ℤ))) c) ∧
      ∀ (j : Fin g) (c : C(Circle, ↥(⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ)),
        (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : B) = stripFun f g j.rev (t, 0)) →
          FundamentalGroup.RepresentsLoop (ψ.symm (FreeGroup.of (Sum.inl j))) c := by
  classical
  let q : Fin g ⊕ Fin m → C(I × I, B) := fun i =>
    ⟨bandFun f g m i, continuous_bandFun hg hfib hq.continuous i⟩
  obtain ⟨hinj, hdisj, hqC⟩ := bandFun_family (f := f) (m := m) hg hfib
  have hCsc : IsSimplyConnected (core f g m) := isSimplyConnected_core hg hfib hq.continuous
  have hcover : core f g m ∪ ⋃ i, range (q i) =
      (⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ :=
    core_union_iUnion_range_band hg hfib hq.surjective
  obtain ⟨ha₀, hpcU⟩ := core_union_bands_isPathConnected hg hfib hq (q := q) fun i => rfl
  obtain ⟨ψ, Ψ, hmul, hhom, hΨC, hΨq, hψ⟩ :=
    FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands (isCompact_core hq.continuous)
      hCsc q hinj hdisj hqC ha₀
  rw [← hcover]
  refine ⟨hpcU, _, ψ, ?_⟩
  let O : Set B := core f g m ∪ ⋃ i, range (q i)
  have hlineO : ∀ i s, ∀ t : ℝ, q i (s, projIcc 0 1 zero_le_one t) ∈ O := fun i s t =>
    Or.inr (mem_iUnion.2 ⟨i, _, rfl⟩)
  let Z : BandValue f g m O :=
    { val := fun F a b => Ψ _ _ (segmentPath F a b)
      mul := fun F a b c => value_segmentPath_mul Ψ hhom hmul F a b c
      comp := fun F F' φ _ _ h => value_segmentPath_comp Ψ hhom F F' φ h
      core := fun F a b hab h => hΨC _ fun t => by
        rw [segmentPath_apply]
        exact h _ ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
      homotopy := fun F G Q a b h0 h1 ha hb => value_segmentPath_homotopy Ψ hhom F G Q h0 h1 ha hb
      line := fun i s => ⟨fun t => ⟨q i (s, projIcc 0 1 zero_le_one t), hlineO i s t⟩,
        ((q i).continuous.comp (continuous_const.prodMk continuous_projIcc)).subtype_mk _⟩
      coe_line := fun _ _ _ => rfl
      across := fun i s => hΨq i s _ fun t => by
        rw [segmentPath_apply]
        show q i (s, projIcc 0 1 zero_le_one _) = _
        rw [zero_add, sub_zero, mul_one, projIcc_val] }
  have : PathConnectedSpace ↥O := isPathConnected_iff_pathConnectedSpace.1 hpcU
  have hrep := representsLoop_value ψ hmul hhom hψ
  refine And.symm ⟨fun j c hc => ?_, fun k => ?_⟩
  · let F : C(ℝ, ↥O) := c.comp ⟨fun t => Circle.exp (2 * π * t), by fun_prop⟩
    have hloop : Ψ _ _ (FundamentalGroup.circleLoop c) = Z.val F 0 1 := by
      refine VanKampen.congr_of_forall_eq Ψ _ _ fun t => ?_
      rw [segmentPath_apply]
      simp [F, FundamentalGroup.circleLoop]
    have h := hrep c
    rw [hloop] at h
    exact h.iff_isConj.2 (ψ.symm.toMonoidHom.map_isConj
      (Z.isConj_val_middle hg hfib hq.continuous hcover.ge j F fun t _ => hc t))
  induction k using Fin.lastCases with
  | last =>
    refine ⟨1, fun c hc => ?_⟩
    let F : C(ℝ, ↥O) := c.comp ⟨fun t => Circle.exp (π * t / g), by fun_prop⟩
    have hF : ∀ t, (F t : B) = f (point g (1 / 4) t) := fun t => by
      show (c _ : B) = _
      rw [hc]
      exact apply_holeDisc_last_circle t
    have hloop : Ψ _ _ (FundamentalGroup.circleLoop c) = Z.val F 0 (2 * g) := by
      refine VanKampen.congr_of_forall_eq Ψ _ _ fun t => ?_
      rw [segmentPath_apply]
      show c (Circle.exp (2 * π * t)) = c (Circle.exp (π * (0 + t * (2 * g - 0)) / g))
      congr 2
      field_simp
      ring
    have h := hrep c
    rw [hloop, Z.val_central hg F hF] at h
    rw [Units.val_one, zpow_one, boundaryWord_last]
    exact h.iff_isConj.2 (ψ.symm.toMonoidHom.map_isConj (isConj_iff.2
      ⟨((List.finRange m).map fun j => FreeGroup.of (Sum.inr j)).prod, by group⟩))
  | cast k =>
    refine ⟨-1, fun c hc => ?_⟩
    let F : C(ℝ, ↥O) := c.comp ⟨fun θ => Circle.exp θ, by fun_prop⟩
    have hF : ∀ θ, (F θ : B) =
        f (point g (1 / 2 + holeRadius m * cos θ) (holeCentre m k + holeRadius m * sin θ)) :=
      fun θ => by
        show (c _ : B) = _
        rw [hc]
        exact apply_holeDisc_castSucc_circle k θ
    have hloop : Ψ _ _ (FundamentalGroup.circleLoop c) = Z.val F 0 (2 * π) := by
      refine VanKampen.congr_of_forall_eq Ψ _ _ fun t => ?_
      rw [segmentPath_apply]
      show c (Circle.exp (2 * π * t)) = c (Circle.exp (0 + t * (2 * π - 0)))
      congr 2
      ring
    have h := hrep c
    rw [hloop, Z.val_hole hg k F hF, unop_inv, MulOpposite.unop_op] at h
    simpa using h

end NormalSurfaces.SeifertClass.Crosscap
