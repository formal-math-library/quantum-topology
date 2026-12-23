import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Glue
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeTorus
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite

/-!
# The seam of the glued surface

The copies and the level set meet in `q c` circles with a strip about them in the glued surface.
So it is a surface, and its Euler characteristic is that of the copies plus that of the level
set.

## Main results

* `Canon.CableSurface.StraightSurface.isOpenEmbedding_seamMap`
* `Canon.CableSurface.StraightSurface.isTopologicalManifoldWithBoundary_glued`
* `Canon.CableSurface.StraightSurface.hasEulerChar_glued`
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface

namespace StraightSurface

variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} {hτ : IsTube τ} {a : ℤ}
  (S : StraightSurface hτ a) {p : ℤ} {q : ℕ} {f : Circle × ℂ → X} (hf : IsOpenEmbedding f)
  (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ))

variable (q) in
/-- The parameters of the seam: a circle of the surface, a copy and a point of the circle. -/
abbrev SeamIndex : Type := ({θ : Circle // θ ^ S.numCircles = S.value} × Fin q) × Circle

/-- The point of a boundary circle of the surface. -/
def linePoint (y : S.SeamIndex q) : Torus := (y.2, y.1.1.1 * y.2 ^ a)

theorem lineAngle_linePoint (y : S.SeamIndex q) : lineAngle a (S.linePoint y) = y.1.1.1 := by
  simp only [lineAngle, linePoint, ContinuousMap.coe_mk]
  rw [mul_left_comm, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- A surface has finitely many circles. -/
theorem finite_circles : Finite {θ : Circle // θ ^ S.numCircles = S.value} :=
  Finite.of_equiv _ (TorusLineFamily.exists_roots_equiv S.numCircles_pos S.value).some

/-- The point of a boundary circle of a copy. -/
def seamPoint (y : S.SeamIndex q) : Torus := S.push (copyHeight q y.1.2) (S.linePoint y)

theorem continuous_seamPoint : Continuous (S.seamPoint (q := q)) := by
  have := S.finite_circles
  refine continuous_prod_of_discrete_left (f := S.seamPoint (q := q)).2 fun i => ?_
  have h : (fun u => S.seamPoint (i, u)) = fun u : Circle =>
      (u * Circle.exp (S.drift * S.side i.1.1 * copyHeight q i.2),
        i.1.1 * u ^ a * Circle.exp ((a * S.drift + Real.pi / S.numCircles) * S.side i.1.1 *
          copyHeight q i.2)) := funext fun u => by
    rw [seamPoint, push, S.lineAngle_linePoint]
    rfl
  rw [h]
  fun_prop

theorem lineAngle_seamPoint (y : S.SeamIndex q) : lineAngle a (S.seamPoint y) =
    Circle.exp (Real.pi / S.numCircles * S.side y.1.1.1 * copyHeight q y.1.2) * y.1.1.1 := by
  rw [seamPoint, S.lineAngle_push, S.lineAngle_linePoint]

theorem seamPoint_mem (y : S.SeamIndex q) :
    lineAngle a (S.seamPoint y) ^ (q * S.numCircles) = newValue q S.value := by
  rw [S.lineAngle_seamPoint, pow_mul]
  exact pushedRoot_pow S.numCircles_pos y.1.2.pos S.side_eq y.1.1.2 _

theorem seamPoint_injective : Function.Injective (S.seamPoint (q := q)) := by
  intro y y' h
  have hmid : ∀ i : Fin q, |copyHeight q i| < 1 := fun i => by
    simpa using abs_copyHeight_add 1 i ⟨0, by simp⟩
  have e := congrArg (lineAngle a) h
  rw [S.lineAngle_seamPoint, S.lineAngle_seamPoint] at e
  obtain ⟨e₁, e₂⟩ := eq_of_push_eq S.numCircles_pos S.numCircles_le S.side_eq S.side_ne
    y.1.1.2 y'.1.1.2 (hmid _) (hmid _) e
  have hj : y.1.2 = y'.1.2 := by
    simp only [copyHeight, add_right_inj] at e₂
    rw [div_left_inj' (Nat.cast_ne_zero.2 y.1.2.pos.ne')] at e₂
    exact Fin.ext (by exact_mod_cast (by linarith : ((y.1.2 : ℕ) : ℝ) = (y'.1.2 : ℕ)))
  have e₃ := congrArg Prod.fst h
  simp only [seamPoint, push, S.lineAngle_linePoint, ← hj, ← e₁, mul_left_inj] at e₃
  exact Prod.ext (Prod.ext (Subtype.ext e₁) hj) e₃

/-- The points of the level set near the outer torus are radial. -/
theorem levelMap_radial {x : space p q} {z : Torus} (hx : 2 ≤ ‖orbitCoord p q x‖)
    (h1 : x.1.1 = z.1) (h2 : x.1.2 = (‖x.1.2‖ : ℂ) * z.2) :
    levelMap p q (p - q * a) 1 x = lineAngle a z ^ q := by
  rw [levelMap_of_large p q _ _ x hx z.2 h2, h1, lineAngle, ContinuousMap.coe_mk, mul_pow,
    ← zpow_natCast (z.1 ^ (-a)), ← zpow_mul, mul_one, mul_one, zpow_natCast z.2]
  congr 2
  ring

theorem two_le_of_radial (hq : 2 ≤ q) {x : Circle × ℂ} (h : 3 / 4 < ‖x.2‖) :
    2 ≤ ‖orbitCoord p q x‖ := by
  rw [norm_orbitCoord]
  calc (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
    _ ≤ (3 / 2) ^ q := pow_le_pow_right₀ (by norm_num) hq
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) q

/-- The part of the strip in the cable space. -/
def seamLower (y : S.SeamIndex q) (r : ℝ) : Circle × ℂ :=
  ((S.seamPoint y).1, ((1 + r / 4 : ℝ) : ℂ) * (S.seamPoint y).2)

theorem norm_seamLower (y : S.SeamIndex q) {r : ℝ} (hr : -1 < r) :
    ‖(S.seamLower y r).2‖ = 1 + r / 4 := by
  rw [seamLower, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

include hq in
theorem seamLower_mem (y : S.SeamIndex q) {r : ℝ} (hr : -1 < r) (hr' : r ≤ 0) :
    ∃ h : S.seamLower y r ∈ space p q,
      (⟨S.seamLower y r, h⟩ : space p q) ∈ S.levelPart p q := by
  have hn := S.norm_seamLower y hr
  have h2 := two_le_of_radial (p := p) hq (x := S.seamLower y r) (by linarith)
  have h3 := norm_sub_norm_le (orbitCoord p q (S.seamLower y r)) 1
  rw [norm_one] at h3
  have hmem : S.seamLower y r ∈ space p q := ⟨by linarith, by linarith⟩
  refine ⟨hmem, (mem_levelPart_iff S).2 ?_⟩
  have h4 : (S.seamLower y r).2 = (‖(S.seamLower y r).2‖ : ℂ) * (S.seamPoint y).2 := by
    rw [hn]
    simp only [seamLower]
  have h5 := levelMap_radial (a := a) (x := ⟨S.seamLower y r, hmem⟩) (z := S.seamPoint y) h2 rfl h4
  rw [h5, ← pow_mul]
  exact S.seamPoint_mem y

/-- The upper part of the strip, in a copy. -/
def seamUpper (w : S.SeamIndex q × Ico (0 : ℝ) 1) : S.carrier × Fin q :=
  (⟨S.collar (S.linePoint w.1, w.2),
    (S.collar_mem_iff _ _).2 (by rw [S.lineAngle_linePoint]; exact w.1.1.1.2)⟩, w.1.1.2)

open Classical in
/-- The strip about the seam in the glued surface. -/
def seamMap (w : S.SeamIndex q × Ioo (-1 : ℝ) 1) : S.glued hf hfτ hq hpq :=
  if h : 0 ≤ (w.2 : ℝ) then ⟨S.copyPoint hq (S.seamUpper (w.1, ⟨w.2, h, w.2.2.2⟩)),
    Or.inl (mem_range_self _)⟩
  else ⟨fromSpace hf hfτ _ hpq
    ⟨_, (S.seamLower_mem (p := p) hq w.1 w.2.2.1 (not_le.1 h).le).choose⟩,
    Or.inr ⟨_, (S.seamLower_mem (p := p) hq w.1 w.2.2.1 (not_le.1 h).le).choose_spec, rfl⟩⟩

theorem seamMap_of_nonneg (w : S.SeamIndex q × Ioo (-1 : ℝ) 1) (h : 0 ≤ (w.2 : ℝ)) :
    (S.seamMap hf hfτ hq hpq w).1 = S.copyPoint hq (S.seamUpper (w.1, ⟨w.2, h, w.2.2.2⟩)) := by
  rw [seamMap, dif_pos h]

theorem seamMap_of_neg (w : S.SeamIndex q × Ioo (-1 : ℝ) 1) (h : (w.2 : ℝ) < 0) :
    (S.seamMap hf hfτ hq hpq w).1 = fromSpace hf hfτ _ hpq
      ⟨_, (S.seamLower_mem (p := p) hq w.1 w.2.2.1 h.le).1⟩ := by
  rw [seamMap, dif_neg (not_le.2 h)]

variable [T2Space X]

omit [T2Space X] in
/-- At height zero the two parts of the strip agree. -/
theorem copyPoint_seamUpper_zero (y : S.SeamIndex q) :
    S.copyPoint hq (S.seamUpper (y, ⟨0, by simp⟩)) = fromSpace hf hfτ _ hpq
      ⟨S.seamLower y 0, (S.seamLower_mem (p := p) hq y (by norm_num) le_rfl).1⟩ := by
  refine Subtype.ext ?_
  show ((S.copiesWidth q (_, ⟨0, by simp⟩)) : X) = f (S.seamLower y 0)
  rw [seamUpper, copiesWidth,
    S.width_collar_push _ _ _ (by rw [S.lineAngle_linePoint]; exact y.1.1.2), S.collar_zero,
    copyStrip_zero, coe_boundaryTorus hτ hfτ]
  simp [seamLower, seamPoint]

variable [CompactSpace X]

instance : CompactSpace (S.levelPart p q) :=
  isCompact_iff_compactSpace.1
    (isClosed_singleton.preimage (levelMap p q _ _).continuous).isCompact

omit [CompactSpace X] [T2Space X] in
theorem isEmbedding_levelPoint :
    IsEmbedding fun y : S.levelPart p q =>
      (⟨fromSpace hf hfτ (one_le_two.trans hq) hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩ :
        S.glued hf hfτ hq hpq) :=
  ((isEmbedding_fromSpace hf hfτ _ hpq).comp IsEmbedding.subtypeVal).codRestrict
    (S.glued hf hfτ hq hpq) fun y => Or.inr ⟨_, y.2, rfl⟩

theorem isEmbedding_gluedCopyPoint :
    IsEmbedding fun y : S.carrier × Fin q =>
      (⟨S.copyPoint hq y, Or.inl (mem_range_self _)⟩ : S.glued hf hfτ hq hpq) :=
  (S.isEmbedding_copyPoint hq).codRestrict (S.glued hf hfτ hq hpq)
    fun _ => Or.inl (mem_range_self _)

omit [T2Space X] [CompactSpace X] in
/-- A point of the level part that is on a copy is on the seam. -/
theorem exists_seamIndex {x : S.carrier × Fin q} {y : S.levelPart p q}
    (h : S.copyPoint hq x = fromSpace hf hfτ _ hpq y.1) :
    ∃ i : S.SeamIndex q, y.1.1 = S.seamLower i 0 := by
  obtain ⟨z, hyz, -⟩ := exists_torus_of_eq hτ hf hfτ _ hpq h
  have hl := (mem_levelPart_iff S).1 y.2
  rw [levelMap_torus a (one_le_two.trans hq) hyz, ← pow_mul] at hl
  obtain ⟨z₀, j, hz₀, hz⟩ := S.exists_push_line hl
  refine ⟨((⟨_, hz₀⟩, j), z₀.1), ?_⟩
  have : S.linePoint ((⟨lineAngle a z₀, hz₀⟩, j), z₀.1) = z₀ := Prod.ext rfl (by
    simp only [linePoint, lineAngle, ContinuousMap.coe_mk]
    rw [mul_right_comm, ← zpow_add, neg_add_cancel, zpow_zero, one_mul])
  simp [seamLower, seamPoint, this, hz, hyz]

/-- The strip is open in the glued surface. -/
theorem isOpenEmbedding_seamMap : IsOpenEmbedding (S.seamMap hf hfτ hq hpq) := by
  set g := S.seamMap hf hfτ hq hpq
  let ιX := fun y : S.carrier × Fin q =>
    (⟨S.copyPoint hq y, Or.inl (mem_range_self _)⟩ : S.glued hf hfτ hq hpq)
  let ιC := fun y : S.levelPart p q =>
    (⟨fromSpace hf hfτ (one_le_two.trans hq) hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩ :
      S.glued hf hfτ hq hpq)
  have : CompactSpace (knotExterior τ) :=
    isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  have : CompactSpace S.carrier := isCompact_iff_compactSpace.1 S.isClosed_carrier.isCompact
  have hιX : IsEmbedding ιX := S.isEmbedding_gluedCopyPoint hf hfτ hq hpq
  have hιC : IsEmbedding ιC := S.isEmbedding_levelPoint hf hfτ hq hpq
  have hcX : IsClosed (range ιX) := (isCompact_range hιX.continuous).isClosed
  have hcC : IsClosed (range ιC) := (isCompact_range hιC.continuous).isClosed
  let lower : S.SeamIndex q × Ioc (-1 : ℝ) 0 → S.levelPart p q := fun w =>
    ⟨⟨_, (S.seamLower_mem (p := p) hq w.1 w.2.2.1 w.2.2.2).choose⟩,
      (S.seamLower_mem (p := p) hq w.1 w.2.2.1 w.2.2.2).choose_spec⟩
  let eX : S.SeamIndex q × Ico (0 : ℝ) 1 → S.SeamIndex q × Ioo (-1 : ℝ) 1 := fun w =>
    (w.1, ⟨w.2, by linarith [w.2.2.1], w.2.2.2⟩)
  let eC : S.SeamIndex q × Ioc (-1 : ℝ) 0 → S.SeamIndex q × Ioo (-1 : ℝ) 1 := fun w =>
    (w.1, ⟨w.2, w.2.2.1, by linarith [w.2.2.2]⟩)
  have heX : IsEmbedding eX := IsEmbedding.id.prodMap (IsEmbedding.inclusion
    (show Ico (0 : ℝ) 1 ⊆ Ioo (-1) 1 from fun r hr => ⟨by linarith [hr.1], hr.2⟩))
  have heC : IsEmbedding eC := IsEmbedding.id.prodMap (IsEmbedding.inclusion
    (show Ioc (-1 : ℝ) 0 ⊆ Ioo (-1) 1 from fun r hr => ⟨hr.1, by linarith [hr.2]⟩))
  have hgX : ∀ w, g (eX w) = ιX (S.seamUpper w) := fun w => dif_pos w.2.2.1
  have hgC : ∀ w, g (eC w) = ιC (lower w) := fun w => by
    rcases w.2.2.2.lt_or_eq with h | h
    · exact dif_neg (not_le.2 h)
    · obtain ⟨i, r, hr⟩ := w
      obtain rfl : r = 0 := h
      exact (hgX (i, ⟨0, by simp⟩)).trans
        (Subtype.ext (S.copyPoint_seamUpper_zero hf hfτ hq hpq i))
  -- the two pieces
  have hup : IsOpenEmbedding (S.seamUpper (q := q)) := by
    let e : S.SeamIndex q × Ico (0 : ℝ) 1 ≃ₜ (S.collar ⁻¹' S.carrier) × Fin q :=
      { toFun := fun w => (⟨(S.linePoint w.1, w.2), (S.collar_mem_iff _ _).2
          (by rw [S.lineAngle_linePoint]; exact w.1.1.1.2)⟩, w.1.1.2)
        invFun := fun w => (((⟨lineAngle a w.1.1.1, (S.collar_mem_iff _ _).1 w.1.2⟩, w.2),
          w.1.1.1.1), w.1.1.2)
        left_inv := fun w => by
          refine Prod.ext (Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl) rfl
          exact S.lineAngle_linePoint w.1
        right_inv := fun w => by
          refine Prod.ext (Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl)) rfl
          simp only [linePoint, lineAngle, ContinuousMap.coe_mk]
          rw [mul_right_comm, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
        continuous_toFun := by unfold linePoint; fun_prop
        continuous_invFun := by fun_prop }
    exact ((S.isOpenEmbedding_collar.restrictPreimage S.carrier).prodMap IsOpenEmbedding.id).comp
      e.isOpenEmbedding
  have hdown : IsOpenEmbedding lower := by
    let O : Set (S.levelPart p q) := {y | 3 / 4 < ‖y.1.1.2‖}
    have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
    let Lines := {z : Torus // lineAngle a z ^ (q * S.numCircles) = newValue q S.value}
    let P : S.SeamIndex q → Lines := fun y => ⟨S.seamPoint y, S.seamPoint_mem y⟩
    have := S.finite_circles
    have hP : Function.Bijective P := by
      refine ⟨fun y y' h => S.seamPoint_injective (congrArg Subtype.val h), fun z => ?_⟩
      obtain ⟨z₀, j, hz₀, hz⟩ := S.exists_push_line z.2
      refine ⟨((⟨_, hz₀⟩, j), z₀.1), Subtype.ext ?_⟩
      have : S.linePoint ((⟨lineAngle a z₀, hz₀⟩, j), z₀.1) = z₀ := Prod.ext rfl (by
        simp only [linePoint, lineAngle, ContinuousMap.coe_mk]
        rw [mul_right_comm, ← zpow_add, neg_add_cancel, zpow_zero, one_mul])
      simp [P, seamPoint, this, hz]
    let E : S.SeamIndex q ≃ₜ Lines := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective P hP) (S.continuous_seamPoint.subtype_mk _)
    have hne : ∀ y : O, y.1.1.1.2 ≠ 0 := fun y h => by
      have := y.2
      simp only [O, mem_ofPred, h, norm_zero] at this
      norm_num at this
    let dir : O → Torus := fun y => (y.1.1.1.1, unitDirection ⟨y.1.1.1.2, hne y⟩)
    have hdir : ∀ y : O, lineAngle a (dir y) ^ (q * S.numCircles) = newValue q S.value :=
        fun y => by
      rw [pow_mul, ← levelMap_radial (two_le_of_radial hq y.2) rfl, ← mem_levelPart_iff]
      · exact y.1.2
      · exact (mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hne y))).symm
    let e : S.SeamIndex q × Ioc (-1 : ℝ) 0 ≃ₜ O :=
      { toFun := fun w => ⟨lower w, by
          show 3 / 4 < ‖(S.seamLower w.1 w.2).2‖
          rw [S.norm_seamLower _ w.2.2.1]
          linarith [w.2.2.1]⟩
        invFun := fun y => (E.symm ⟨dir y, hdir y⟩, ⟨4 * (‖y.1.1.1.2‖ - 1),
          by linarith [show 3 / 4 < ‖y.1.1.1.2‖ from y.2], by linarith [y.1.1.2.1]⟩)
        left_inv := fun w => by
          have hn := S.norm_seamLower w.1 w.2.2.1
          refine Prod.ext (E.symm_apply_eq.2 (Subtype.ext (Prod.ext rfl (Circle.ext ?_))))
            (Subtype.ext ?_)
          · show (S.seamLower w.1 w.2).2 / (‖(S.seamLower w.1 w.2).2‖ : ℂ) = _
            rw [hn, seamLower, mul_div_cancel_left₀]
            · rfl
            · exact_mod_cast (by linarith [w.2.2.1] : (1 + (w.2 : ℝ) / 4) ≠ 0)
          · show 4 * (‖(S.seamLower w.1 w.2).2‖ - 1) = w.2
            rw [hn]
            ring
        right_inv := fun y => by
          refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
          show S.seamLower (E.symm ⟨dir y, hdir y⟩) _ = y.1.1.1
          have he : S.seamPoint (E.symm ⟨dir y, hdir y⟩) = dir y :=
            congrArg Subtype.val (E.apply_symm_apply ⟨dir y, hdir y⟩)
          rw [seamLower, he]
          refine Prod.ext rfl ?_
          show ((1 + 4 * (‖y.1.1.1.2‖ - 1) / 4 : ℝ) : ℂ) *
            (y.1.1.1.2 / (‖y.1.1.1.2‖ : ℂ)) = y.1.1.1.2
          rw [show 1 + 4 * (‖y.1.1.1.2‖ - 1) / 4 = ‖y.1.1.1.2‖ by ring]
          exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hne y))
        continuous_toFun := by
          have := S.continuous_seamPoint (q := q)
          refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
          show Continuous fun w : S.SeamIndex q × Ioc (-1 : ℝ) 0 => S.seamLower w.1 w.2
          have h := this.comp (continuous_fst (Y := Ioc (-1 : ℝ) 0))
          exact h.fst.prodMk ((Continuous.mul (by fun_prop) h.snd.subtype_val))
        continuous_invFun := by
          refine Continuous.prodMk (E.symm.continuous.comp (Continuous.subtype_mk ?_ _))
            (by fun_prop)
          fun_prop }
    exact hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  -- the preimages
  have hcases : ∀ w, (∃ v, eX v = w) ∨ ∃ v, eC v = w := fun w => (le_total 0 (w.2 : ℝ)).imp
    (fun h => ⟨(w.1, ⟨w.2, h, w.2.2.2⟩), rfl⟩) fun h => ⟨(w.1, ⟨w.2, w.2.2.1, h⟩), rfl⟩
  have hzero : ∀ w, g w ∈ range ιX → g w ∈ range ιC → (w.2 : ℝ) = 0 := by
    intro w ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, hi⟩ :=
      S.exists_seamIndex hf hfτ hq hpq (congrArg Subtype.val (hx.trans hy.symm))
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := hcases w
    · have hx' : (S.copyPoint (p := p) hq (S.seamUpper (i, ⟨0, by simp⟩))) =
          S.copyPoint hq (S.seamUpper v) := by
        rw [S.copyPoint_seamUpper_zero hf hfτ hq hpq]
        refine Eq.trans ?_ (congrArg Subtype.val (hy.trans (hgX v)))
        exact congrArg _ (Subtype.ext hi.symm)
      exact (congrArg (fun v => (v.2 : ℝ)) (hup.injective
        ((S.isEmbedding_copyPoint hq).injective hx'))).symm
    · have h1 := congrArg (fun y => ‖y.1.1.2‖) (hιC.injective (hy.trans (hgC v)))
      simp only [hi] at h1
      rw [S.norm_seamLower _ (by norm_num)] at h1
      have h2 := h1.trans (S.norm_seamLower v.1 v.2.2.1)
      show (v.2 : ℝ) = 0
      linarith
  have hpreX : range eX = g ⁻¹' range ιX := by
    refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, (hgX v).symm⟩
    · obtain h | ⟨v, rfl⟩ := hcases w
      · exact h
      · have h0 := hzero _ hw ⟨_, (hgC v).symm⟩
        exact ⟨(v.1, ⟨0, by simp⟩), Prod.ext rfl (Subtype.ext h0.symm)⟩
  have hpreC : range eC = g ⁻¹' range ιC := by
    refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, (hgC v).symm⟩
    · obtain ⟨v, rfl⟩ | h := hcases w
      · have h0 := hzero _ ⟨_, (hgX v).symm⟩ hw
        exact ⟨(v.1, ⟨0, by simp⟩), Prod.ext rfl (Subtype.ext h0.symm)⟩
      · exact h
  have hinj : Function.Injective g := by
    intro w w' h
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := hcases w
    · obtain ⟨v', rfl⟩ : w' ∈ range eX := by
        rw [hpreX, mem_preimage, ← h, hgX]
        exact mem_range_self _
      rw [hgX, hgX] at h
      exact congrArg eX (hup.injective (hιX.injective h))
    · obtain ⟨v', rfl⟩ : w' ∈ range eC := by
        rw [hpreC, mem_preimage, ← h, hgC]
        exact mem_range_self _
      rw [hgC, hgC] at h
      exact congrArg eC (hdown.injective (hιC.injective h))
  refine isOpenEmbedding_of_closed_pieces hinj hcX hcC (eq_univ_of_forall ?_) ?_ ?_
    (isOpenEmbedding_restrictPreimage_range heX hιX hup hpreX hgX)
    (isOpenEmbedding_restrictPreimage_range heC hιC hdown hpreC hgC)
  · rintro ⟨_, ⟨x, rfl⟩ | ⟨y, hy, rfl⟩⟩
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨⟨y, hy⟩, rfl⟩]
  · rw [← hpreX, show range eX = {w | 0 ≤ (w.2 : ℝ)} from Set.ext fun w =>
      ⟨fun ⟨v, hv⟩ => hv ▸ v.2.2.1, fun h => ⟨(w.1, ⟨w.2, h, w.2.2.2⟩), rfl⟩⟩]
    exact isClosed_le continuous_const (by fun_prop)
  · rw [← hpreC, show range eC = {w | (w.2 : ℝ) ≤ 0} from Set.ext fun w =>
      ⟨fun ⟨v, hv⟩ => hv ▸ v.2.2.2, fun h => ⟨(w.1, ⟨w.2, w.2.2.1, h⟩), rfl⟩⟩]
    exact isClosed_le (by fun_prop) continuous_const

omit [T2Space X] [CompactSpace X] in
/-- The copies and the level set meet in the seam only. -/
theorem mem_range_seamMap_of_mem {z : S.glued hf hfτ hq hpq}
    (hx : z.1 ∈ range (S.copyPoint (p := p) hq))
    (hy : z.1 ∈ fromSpace hf hfτ (one_le_two.trans hq) hpq '' S.levelPart p q) :
    z ∈ range (S.seamMap hf hfτ hq hpq) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy, hyz⟩ := hy
  obtain ⟨i, hi⟩ := S.exists_seamIndex hf hfτ hq hpq (y := ⟨y, hy⟩) (hx.trans hyz.symm)
  refine ⟨(i, ⟨0, by simp⟩), Subtype.ext ?_⟩
  rw [seamMap, dif_pos le_rfl]
  exact (S.copyPoint_seamUpper_zero hf hfτ hq hpq i).trans
    ((congrArg _ (Subtype.ext hi.symm)).trans hyz)

/-- The glued surface is a surface. -/
theorem isTopologicalManifoldWithBoundary_glued [SecondCountableTopology X]
    (hk : p - q * a ≠ 0) :
    IsTopologicalManifoldWithBoundary 2 (S.glued hf hfτ hq hpq) := by
  have : CompactSpace (knotExterior τ) :=
    isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  have : CompactSpace S.carrier := isCompact_iff_compactSpace.1 S.isClosed_carrier.isCompact
  have hιX := S.isEmbedding_gluedCopyPoint hf hfτ hq hpq
  have hιC := S.isEmbedding_levelPoint hf hfτ hq hpq
  refine ⟨inferInstance, inferInstance, fun z => ?_⟩
  by_cases hseam : z ∈ range (S.seamMap hf hfτ hq hpq)
  · obtain ⟨⟨⟨i, u⟩, r⟩, rfl⟩ := hseam
    let k : Circle × Ioo (-1 : ℝ) 1 → S.glued hf hfτ hq hpq := fun y =>
      S.seamMap hf hfτ hq hpq ((i, y.1), y.2)
    have := S.finite_circles
    have hk : IsOpenEmbedding k := (S.isOpenEmbedding_seamMap hf hfτ hq hpq).comp
      (((IsOpenEmbedding.prodMap
        (.of_continuous_injective_isOpenMap continuous_const (fun _ _ _ => Subsingleton.elim _ _)
          fun _ _ => isOpen_discrete _ : IsOpenEmbedding fun _ : Unit => i)
        IsOpenEmbedding.id).comp (Homeomorph.uniqueProd Unit Circle).symm.isOpenEmbedding).prodMap
        IsOpenEmbedding.id)
    let arc : Ioo (-1 : ℝ) 1 → Circle := fun r => Circle.exp r
    have harc : IsOpenEmbedding arc :=
      (Circle.isCoveringMap_exp.isLocalHomeomorph.comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
        fun r r' h => Subtype.ext (sub_eq_zero.1 (eq_zero_of_exp_eq_one
          (by rw [Circle.exp_sub, div_eq_one]; exact h) (by
            have := abs_lt.2 r.2
            have := abs_lt.2 r'.2
            linarith [abs_sub (r : ℝ) r', Real.two_le_pi])))
    obtain ⟨e, he⟩ :=
      isClosedTopologicalManifold_circle_prod.isTopologicalManifoldWithBoundary.exists_chart
        (u, arc r)
    have : Nonempty (Circle × Ioo (-1 : ℝ) 1) := ⟨(u, r)⟩
    refine ⟨((hk.toOpenPartialHomeomorph k).symm.trans
      ((IsOpenEmbedding.id.prodMap harc).toOpenPartialHomeomorph _)).trans e, ?_⟩
    have hl := hk.toOpenPartialHomeomorph_left_inv (x := (u, r))
    exact ⟨⟨⟨(u, r), mem_univ _, rfl⟩, mem_univ _⟩,
      show (Prod.map id arc) ((hk.toOpenPartialHomeomorph k).symm (k (u, r))) ∈ e.source by
        rw [hl]; exact he⟩
  · -- off the seam the glued surface is one of the two pieces
    have key : ∀ {A : Type} [TopologicalSpace A] (h : IsTopologicalManifoldWithBoundary 2 A)
        (ι : A → S.glued hf hfτ hq hpq) (_ : IsEmbedding ι) (x : A)
        (W : Set (S.glued hf hfτ hq hpq))
        (_ : IsOpen W) (_ : W ⊆ range ι) (_ : ι x ∈ W), ∃ e : OpenPartialHomeomorph
          (S.glued hf hfτ hq hpq) (EuclideanHalfSpace 2), ι x ∈ e.source := by
      intro A _ h ι hι x W hW hWr hxW
      let V : Set A := ι ⁻¹' W
      have : Nonempty V := ⟨⟨x, hxW⟩⟩
      have hV : IsOpen V := hW.preimage hι.continuous
      have hιV : IsOpenEmbedding (ι ∘ Subtype.val : V → S.glued hf hfτ hq hpq) :=
        ⟨hι.comp IsEmbedding.subtypeVal, by
          rwa [range_comp, Subtype.range_coe, image_preimage_eq_of_subset hWr]⟩
      obtain ⟨e, he⟩ := h.exists_chart x
      refine ⟨((hιV.toOpenPartialHomeomorph _).symm.trans
        (hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)).trans e, ?_⟩
      have hl := hιV.toOpenPartialHomeomorph_left_inv (x := (⟨x, hxW⟩ : V))
      exact ⟨⟨⟨⟨x, hxW⟩, mem_univ _, rfl⟩, mem_univ _⟩,
        show ((hιV.toOpenPartialHomeomorph _).symm (ι x)).1 ∈ e.source by
          rw [show ι x = (ι ∘ Subtype.val) (⟨x, hxW⟩ : V) from rfl, hl]; exact he⟩
    have hcX : IsClosed (Subtype.val ⁻¹' range (S.copyPoint (p := p) hq) :
        Set (S.glued hf hfτ hq hpq)) :=
      (isCompact_range (S.isEmbedding_copyPoint hq).continuous).isClosed.preimage
        continuous_subtype_val
    have hcC : IsClosed (Subtype.val ⁻¹' (fromSpace hf hfτ _ hpq '' S.levelPart p q) :
        Set (S.glued hf hfτ hq hpq)) :=
      ((isClosed_singleton.preimage (levelMap p q _ _).continuous).isCompact.image
        (isEmbedding_fromSpace hf hfτ _ hpq).continuous).isClosed.preimage continuous_subtype_val
    rcases z with ⟨z, ⟨⟨x, j⟩, rfl⟩ | ⟨y, hy, rfl⟩⟩
    · refine key S.isSurface (fun x =>
        (⟨S.copyPoint hq (x, j), Or.inl (mem_range_self _)⟩ : S.glued hf hfτ hq hpq))
        (hιX.comp (isEmbedding_prodMkLeft j)) x
        ((Subtype.val ⁻¹' (range fun y : S.carrier × {i : Fin q // i ≠ j} =>
          S.copyPoint hq (y.1, y.2.1)))ᶜ ∩
          (Subtype.val ⁻¹' (fromSpace hf hfτ _ hpq '' S.levelPart p q))ᶜ)
        (((isCompact_range ((S.isEmbedding_copyPoint hq).continuous.comp
          (by fun_prop))).isClosed.preimage continuous_subtype_val).isOpen_compl.inter
          hcC.isOpen_compl) ?_ ⟨?_, fun h => hseam
            (S.mem_range_seamMap_of_mem hf hfτ hq hpq (mem_range_self _) h)⟩
      · rintro ⟨z, ⟨⟨x', i⟩, rfl⟩ | h⟩ ⟨hw, hw'⟩
        · obtain rfl : i = j := by_contra fun h => hw ⟨(x', ⟨i, h⟩), rfl⟩
          exact ⟨x', rfl⟩
        · exact absurd h hw'
      · rintro ⟨⟨x', i⟩, h⟩
        exact i.2 (congrArg Prod.snd ((S.isEmbedding_copyPoint hq).injective h))
    · refine key (isTopologicalManifoldWithBoundary_level (one_le_two.trans hq) hpq
        (mul_ne_zero (by exact_mod_cast S.numCircles_pos.ne') hk) _ _)
        (fun y : S.levelPart p q => (⟨fromSpace hf hfτ _ hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩ :
          S.glued hf hfτ hq hpq)) hιC ⟨y, hy⟩ _ hcX.isOpen_compl ?_ fun h => hseam
            (S.mem_range_seamMap_of_mem hf hfτ hq hpq h ⟨y, hy, rfl⟩)
      rintro ⟨z, h | ⟨y', hy', rfl⟩⟩ hw
      · exact absurd h hw
      · exact ⟨⟨y', hy'⟩, rfl⟩

/-- The Euler characteristics of the pieces add up. -/
theorem hasEulerChar_glued {χ : ℤ} (hχ : HasEulerChar (S.levelPart p q) χ) :
    HasEulerChar (S.glued hf hfτ hq hpq) (q * S.euler + χ) := by
  have : CompactSpace (knotExterior τ) :=
    isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  have : CompactSpace S.carrier := isCompact_iff_compactSpace.1 S.isClosed_carrier.isCompact
  have := S.finite_circles
  have hιX := S.isEmbedding_gluedCopyPoint hf hfτ hq hpq
  have hιC := S.isEmbedding_levelPoint hf hfτ hq hpq
  have hY : HasEulerChar (S.SeamIndex q) 0 := by
    have := hasEulerChar_circle.prod_finite ({θ : Circle // θ ^ S.numCircles = S.value} × Fin q)
    rw [mul_zero] at this
    exact this.of_homeomorph (Homeomorph.prodComm _ _)
  let ψ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    (Homeomorph.addRight ((orderIsoIooNegOneOne ℝ).symm ⟨0, by simp⟩)).trans
      (orderIsoIooNegOneOne ℝ).toHomeomorph
  let e : S.SeamIndex q × ℝ → S.glued hf hfτ hq hpq := fun w =>
    S.seamMap hf hfτ hq hpq (w.1, ψ w.2)
  have he : IsOpenEmbedding e := (S.isOpenEmbedding_seamMap hf hfτ hq hpq).comp
    (IsOpenEmbedding.id.prodMap ψ.isOpenEmbedding)
  have hψ : ∀ t, (0 ≤ (ψ t : ℝ) ↔ 0 ≤ t) ∧ ((ψ t : ℝ) ≤ 0 ↔ t ≤ 0) := fun t => by
    have h0 : (ψ 0 : ℝ) = 0 := by
      show ((orderIsoIooNegOneOne ℝ) (0 + (orderIsoIooNegOneOne ℝ).symm ⟨0, _⟩) : ℝ) = 0
      rw [zero_add, OrderIso.apply_symm_apply]
    have hle : ∀ a b, (ψ a : ℝ) ≤ ψ b ↔ a ≤ b := fun a b =>
      ((orderIsoIooNegOneOne ℝ).le_iff_le).trans (add_le_add_iff_right _)
    exact ⟨by simpa [h0] using hle 0 t, by simpa [h0] using hle t 0⟩
  set A := range fun y : S.levelPart p q =>
    (⟨fromSpace hf hfτ (one_le_two.trans hq) hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩ :
      S.glued hf hfτ hq hpq)
  set B := range fun y : S.carrier × Fin q =>
    (⟨S.copyPoint hq y, Or.inl (mem_range_self _)⟩ : S.glued hf hfτ hq hpq)
  have hseam : ∀ z, z ∈ A → z ∈ B → ∃ i, e (i, 0) = z := by
    rintro _ ⟨y, rfl⟩ ⟨x, hx⟩
    obtain ⟨i, hi⟩ := S.exists_seamIndex hf hfτ hq hpq (congrArg Subtype.val hx)
    refine ⟨i, Subtype.ext ?_⟩
    have h0 : (0 : ℝ) ≤ ψ 0 := (hψ 0).1.2 le_rfl
    simp only [e]
    rw [seamMap, dif_pos h0]
    refine Eq.trans ?_ ((S.copyPoint_seamUpper_zero hf hfτ hq hpq i).trans
      (congrArg _ (Subtype.ext hi.symm)))
    exact congrArg (fun r => S.copyPoint hq (S.seamUpper (i, r)))
      (Subtype.ext (le_antisymm ((hψ 0).2.2 le_rfl) h0))
  have hA : ∀ w, e w ∈ A ↔ w.2 ≤ 0 := fun w => by
    refine ⟨fun h => not_lt.1 fun hpos => ?_, fun h => ?_⟩
    · obtain ⟨i, hi⟩ := hseam _ h ⟨S.seamUpper (w.1, ⟨_, (hψ w.2).1.2 hpos.le, (ψ w.2).2.2⟩),
        Subtype.ext (S.seamMap_of_nonneg hf hfτ hq hpq (w.1, ψ w.2) ((hψ w.2).1.2 hpos.le)).symm⟩
      exact hpos.ne' (congrArg Prod.snd (he.injective hi)).symm
    · rcases h.lt_or_eq with h | h
      · have : (ψ w.2 : ℝ) < 0 := not_le.1 fun h' => not_lt.2 ((hψ w.2).1.1 h') h
        exact ⟨⟨_, (S.seamLower_mem hq w.1 (ψ w.2).2.1 this.le).choose_spec⟩,
          Subtype.ext (S.seamMap_of_neg hf hfτ hq hpq (w.1, ψ w.2) this).symm⟩
      · refine ⟨⟨⟨_, (S.seamLower_mem (p := p) hq w.1 (by norm_num : (-1 : ℝ) < 0) le_rfl).1⟩,
          (S.seamLower_mem (p := p) hq w.1 (by norm_num : (-1 : ℝ) < 0) le_rfl).2⟩, Subtype.ext ?_⟩
        simp only [e]
        rw [seamMap, dif_pos ((hψ w.2).1.2 h.ge)]
        refine (S.copyPoint_seamUpper_zero hf hfτ hq hpq w.1).symm.trans ?_
        exact congrArg (fun r => S.copyPoint hq (S.seamUpper (w.1, r)))
          (Subtype.ext (le_antisymm ((hψ w.2).1.2 h.ge) ((hψ w.2).2.2 h.le)))
  have hB : ∀ w, e w ∈ B ↔ 0 ≤ w.2 := fun w => by
    refine ⟨fun h => not_lt.1 fun hneg => ?_, fun h => ⟨S.seamUpper (w.1, ⟨_, (hψ w.2).1.2 h,
      (ψ w.2).2.2⟩),
      Subtype.ext (S.seamMap_of_nonneg hf hfτ hq hpq (w.1, ψ w.2) ((hψ w.2).1.2 h)).symm⟩⟩
    obtain ⟨i, hi⟩ := hseam _ ((hA w).2 hneg.le) h
    exact hneg.ne (congrArg Prod.snd (he.injective hi)).symm
  have hcompl : A ∪ B = univ := eq_univ_of_forall fun z => by
    rcases z with ⟨z, ⟨x, rfl⟩ | ⟨y, hy, rfl⟩⟩
    exacts [Or.inr ⟨x, rfl⟩, Or.inl ⟨⟨y, hy⟩, rfl⟩]
  have hB' : HasEulerChar B (q * S.euler) := by
    have := S.hasEulerChar.prod_finite (Fin q)
    rw [Nat.card_fin] at this
    exact this.of_homeomorph hιX.toHomeomorph
  have h := HasEulerChar.of_seam (isCompact_range hιC.continuous).isClosed
    (isCompact_range hιX.continuous).isClosed hcompl he hA hB
    (fun z hz => by obtain ⟨i, hi⟩ := hseam z hz.1 hz.2; exact ⟨_, hi⟩)
    (hχ.of_homeomorph hιC.toHomeomorph) hB' hY
  rwa [sub_zero, add_comm χ] at h

end StraightSurface

end Canon.CableSurface

end
