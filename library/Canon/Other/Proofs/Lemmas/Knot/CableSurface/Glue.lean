import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Copies
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Tube
import Canon.Other.Proofs.Lemmas.Topology.ClosedPieces

/-!
# The surface of a cable glued from copies and a level set

For a straight surface of slope `a` and `k = p - q a ≠ 0` the `q` copies in the exterior of the
companion and the level set in the cable space meet in the same `q c` circles, and their product
neighbourhoods agree there.

## Main results

* `Canon.CableSurface.StraightSurface.copyPoint_eq_fromSpace`
* `Canon.CableSurface.StraightSurface.isOpenEmbedding_gluedWidth`
-/

noncomputable section

open Set Topology
open scoped Real

namespace Canon.CableSurface

section Pieces

variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} (hτ : IsTube τ) {p : ℤ} {q : ℕ}
  {f : Circle × ℂ → X} (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ))

/-- The exterior of the companion, in the exterior of the cable. -/
def fromCompanion (x : knotExterior τ) : knotExterior (cableTube τ p q hq) :=
  ⟨x, knotExterior_subset_cableTube hq x.2⟩

/-- The cable space, in the exterior of the cable. -/
def fromSpace (y : space p q) : knotExterior (cableTube τ p q hq) :=
  ⟨f y.1, (mem_knotExterior_cableTube_iff hq hf hfτ hpq).2 (Or.inr ⟨_, y.2, rfl⟩)⟩

theorem isEmbedding_fromCompanion : IsEmbedding (fromCompanion (τ := τ) (p := p) hq) :=
  IsEmbedding.inclusion (knotExterior_subset_cableTube hq)

theorem isEmbedding_fromSpace : IsEmbedding (fromSpace hf hfτ hq hpq) :=
  (hf.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _

instance : CompactSpace (space p q) := by
  refine isCompact_iff_compactSpace.1 ((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1))
    |>.of_isClosed_subset (isClosed_space p q) fun x hx => ⟨mem_univ _, ?_⟩)
  exact mem_closedBall_zero_iff.2 hx.1

/-- The two parts cover the exterior of the cable. -/
theorem range_union_range :
    range (fromCompanion (τ := τ) (p := p) hq) ∪ range (fromSpace hf hfτ hq hpq) = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases (mem_knotExterior_cableTube_iff hq hf hfτ hpq).1 x.2 with h | ⟨y, hy, e⟩
  · exact Or.inl ⟨⟨_, h⟩, rfl⟩
  · exact Or.inr ⟨⟨y, hy⟩, Subtype.ext e⟩

include hfτ in
theorem coe_boundaryTorus (z : Torus) :
    (hτ.isTubeFamily.boundaryTorus () z : X) = f (z.1, (z.2 : ℂ)) :=
  hfτ _

/-- The two parts meet in the boundary torus of the companion. -/
theorem exists_torus_of_eq {m : knotExterior τ} {y : space p q}
    (h : fromCompanion hq m = fromSpace hf hfτ hq hpq y) :
    ∃ z : Torus, y.1 = (z.1, (z.2 : ℂ)) ∧ m = hτ.isTubeFamily.boundaryTorus () z := by
  have e : (m : X) = f y.1 := congrArg Subtype.val h
  have h1 := (mem_knotExterior_inter_iff hf hfτ y.2).1 (e ▸ m.2)
  exact ⟨(y.1.1, ⟨y.1.2, mem_sphere_zero_iff_norm.2 h1⟩), rfl,
    Subtype.ext (by rw [coe_boundaryTorus hτ hfτ]; exact e)⟩

/-- On the boundary torus of the companion the level function is a power of the line angle. -/
theorem levelMap_torus (a : ℤ) (hq : 1 ≤ q) {y : space p q} {z : Torus}
    (hy : y.1 = (z.1, (z.2 : ℂ))) :
    levelMap p q (p - q * a) 1 y = lineAngle a z ^ q := by
  rw [levelMap_outer p q hq _ _ y (by simp [hy, Circle.norm_coe]) z.2 (by rw [hy]), hy, lineAngle,
    ContinuousMap.coe_mk, mul_pow, ← zpow_natCast (z.1 ^ (-a)), ← zpow_mul, mul_one, mul_one,
    zpow_natCast z.2]
  congr 2
  ring

/-- A point of the boundary torus of the companion is in the cable space. -/
theorem torus_mem_space (hq : 2 ≤ q) (z : Torus) : ((z.1, (z.2 : ℂ)) : Circle × ℂ) ∈ space p q := by
  refine ⟨(Circle.norm_coe _).le, ?_⟩
  have h := norm_sub_norm_le (orbitCoord p q (z.1, (z.2 : ℂ))) 1
  rw [norm_one, norm_orbitCoord, Circle.norm_coe, mul_one] at h
  have h2 : (2 : ℝ) ^ 2 ≤ 2 ^ q := pow_le_pow_right₀ one_le_two hq
  linarith

end Pieces

namespace StraightSurface

variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} {hτ : IsTube τ} {a : ℤ}
  (S : StraightSurface hτ a) {p : ℤ} {q : ℕ} {f : Circle × ℂ → X} (hf : IsOpenEmbedding f)
  (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ))

variable (p q) in
/-- The level set that continues the copies. -/
def levelPart : Set (space p q) :=
  levelMap p q (S.numCircles * (p - q * a)) S.numCircles ⁻¹' {newValue q S.value}

theorem mem_levelPart_iff {y : space p q} :
    y ∈ S.levelPart p q ↔ levelMap p q (p - q * a) 1 y ^ S.numCircles = newValue q S.value := by
  rw [levelPart, mem_preimage, mem_singleton_iff, levelMap_mul]

variable (p q) in
/-- The product neighbourhood of the level set that continues those of the copies. -/
def partWidth (y : S.levelPart p q × Ioo (-1 : ℝ) 1) : space p q :=
  levelWidth p q a (S.drift * S.numCircles * (p - q * a : ℤ) / π) S.numCircles
    (newValue q S.value) (newSide S.numCircles q S.value S.side) y

/-- The copies, in the exterior of the cable. -/
def copyPoint (y : S.carrier × Fin q) : knotExterior (cableTube τ p q (one_le_two.trans hq)) :=
  fromCompanion _ (S.copiesWidth q (y, ⟨0, by simp⟩))

/-- The glued surface. -/
def glued : Set (knotExterior (cableTube τ p q (one_le_two.trans hq))) :=
  range (S.copyPoint (p := p) hq) ∪ fromSpace hf hfτ _ hpq '' S.levelPart p q

theorem copyStrip_zero (c : ℕ) {q : ℕ} (j : Fin q) :
    (copyStrip c q (j, ⟨0, by simp⟩) : ℝ) = copyHeight q j := by
  simp [copyStrip]

variable [T2Space X] (hX : manifoldInterior 3 X = univ)

include hX in
/-- A copy meets the torus in circles of the level set, and there the two product neighbourhoods
agree. -/
theorem exists_partWidth_eq {x : S.carrier} {j : Fin q} {t : Ioo (-1 : ℝ) 1} {y : space p q}
    (hk : p - q * a ≠ 0)
    (h : fromCompanion _ (S.copiesWidth q ((x, j), t)) =
      fromSpace hf hfτ (one_le_two.trans hq) hpq y) :
    ∃ y₀ : S.levelPart p q, S.copyPoint hq (x, j) = fromSpace hf hfτ _ hpq y₀.1 ∧
      S.partWidth p q (y₀, t) = y := by
  obtain ⟨z, hyz, hmz⟩ := exists_torus_of_eq hτ hf hfτ _ hpq h
  obtain ⟨z₀, hz₀, hxz₀, rfl⟩ := S.exists_copiesWidth_eq_of_mem_torus hX hmz
  set z₁ := S.push (copyHeight q j) z₀
  have hl : lineAngle a z₁ ^ q = pushedRoot S.numCircles q S.side (lineAngle a z₀) j := by
    rw [S.lineAngle_push]
    rfl
  let y₀ : space p q := ⟨(z₁.1, (z₁.2 : ℂ)), torus_mem_space hq z₁⟩
  have hy₀l : levelMap p q (p - q * a) 1 y₀ =
      pushedRoot S.numCircles q S.side (lineAngle a z₀) j :=
    (levelMap_torus a (one_le_two.trans hq) rfl).trans hl
  have hy₀ : y₀ ∈ S.levelPart p q := by
    rw [mem_levelPart_iff, hy₀l]
    exact pushedRoot_pow S.numCircles_pos (by omega) S.side_eq hz₀ j
  refine ⟨⟨y₀, hy₀⟩, Subtype.ext ?_, ?_⟩
  · show ((S.copiesWidth q ((x, j), ⟨0, by simp⟩)) : X) = f (z₁.1, (z₁.2 : ℂ))
    rw [← coe_boundaryTorus hτ hfτ, copiesWidth]
    refine congrArg Subtype.val ?_
    rw [← S.collar_zero z₁]
    have hcol := S.width_collar_push z₀ ⟨0, by simp⟩
      (copyStrip S.numCircles q (j, ⟨0, by simp⟩)) hz₀
    rw [copyStrip_zero] at hcol
    rw [← hcol]
    refine congrArg _ (Prod.ext (Subtype.ext ?_) rfl)
    exact hxz₀.trans (S.collar_zero z₀).symm
  · refine Subtype.ext ?_
    rw [hyz]
    have hw : slideWeight q y₀.1 = 1 := slideWeight_of_norm_eq_one q hq (Circle.norm_coe _)
    show (slide p q a _ _ y₀.1 : Circle × ℂ) = _
    rw [slide_of_weight_eq_one _ _ _ _ _ hw, hy₀l,
      newSide_push S.numCircles_pos S.numCircles_le S.side_eq S.side_ne (by omega) hz₀]
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have hc' : (S.numCircles : ℝ) ≠ 0 := by exact_mod_cast S.numCircles_pos.ne'
    have hk' : ((p - q * a : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    have hstrip : (copyStrip S.numCircles q (j, t) : ℝ) =
        copyHeight q j + copyOrient S.numCircles j * t / q := rfl
    simp only [y₀, z₁, push, hstrip]
    push_cast at hk'
    have hk'' : (p : ℝ) - a * q ≠ 0 := by rwa [mul_comm]
    refine Prod.ext ?_ ?_
    · simp only
      rw [mul_comm (Circle.exp _), mul_assoc, ← Circle.exp_add]
      congr 2
      push_cast
      field_simp
    · simp only
      rw [← Circle.coe_mul, mul_comm (Circle.exp _), mul_assoc, ← Circle.exp_add]
      congr 3
      push_cast
      field_simp
      ring

include hX in
/-- Where a copy and the level set meet, so do their product neighbourhoods. -/
theorem copyPoint_eq_fromSpace (hk : p - q * a ≠ 0) {x : S.carrier × Fin q}
    {y : S.levelPart p q} (h : S.copyPoint hq x = fromSpace hf hfτ _ hpq y.1)
    (t : Ioo (-1 : ℝ) 1) :
    fromCompanion _ (S.copiesWidth q (x, t)) =
      fromSpace hf hfτ (one_le_two.trans hq) hpq (S.partWidth p q (y, t)) := by
  obtain ⟨z, -, hz⟩ := exists_torus_of_eq hτ hf hfτ _ hpq h
  obtain ⟨z₀, hz₀, hx, -⟩ := S.exists_copiesWidth_eq_of_mem_torus hX hz
  have hmem : S.copiesWidth q (x, t) =
      hτ.isTubeFamily.boundaryTorus () (S.push (copyStrip S.numCircles q (x.2, t)) z₀) := by
    rw [← S.collar_zero, ← S.width_collar_push z₀ ⟨0, by simp⟩ _ hz₀, copiesWidth]
    exact congrArg _ (Prod.ext (Subtype.ext (hx.trans (S.collar_zero z₀).symm)) rfl)
  set zt := S.push (copyStrip S.numCircles q (x.2, t)) z₀
  have hft : fromCompanion _ (S.copiesWidth q (x, t)) =
      fromSpace hf hfτ (one_le_two.trans hq) hpq
        ⟨(zt.1, (zt.2 : ℂ)), torus_mem_space hq zt⟩ := by
    refine Subtype.ext ?_
    show (S.copiesWidth q (x, t) : X) = _
    rw [hmem, coe_boundaryTorus hτ hfτ]
    rfl
  obtain ⟨y₀, hy₀, hpw⟩ := S.exists_partWidth_eq hf hfτ hq hpq hX hk (x := x.1) (j := x.2) hft
  obtain rfl : y₀ = y := Subtype.ext ((isEmbedding_fromSpace hf hfτ _ hpq).injective
    (hy₀.symm.trans h))
  rw [hft, hpw]

omit [T2Space X] in
/-- The lines of the level set on the torus are those of the copies. -/
theorem exists_push_line {z : Torus}
    (hz : lineAngle a z ^ (q * S.numCircles) = newValue q S.value) :
    ∃ (z₀ : Torus) (j : Fin q), lineAngle a z₀ ^ S.numCircles = S.value ∧
      S.push (copyHeight q j) z₀ = z := by
  obtain ⟨θ, j, hθ, hθz⟩ :=
    exists_push_eq S.numCircles_pos S.numCircles_le S.side_eq S.side_ne hz
  set s := S.side θ * copyHeight q j
  let z₀ : Torus := (z.1 * Circle.exp (-(S.drift * s)),
    z.2 * Circle.exp (-((a * S.drift + π / S.numCircles) * s)))
  have hθ₀ : lineAngle a z₀ = θ := by
    have : lineAngle a z₀ * Circle.exp (π / S.numCircles * S.side θ * copyHeight q j) =
        lineAngle a z := by
      simp only [lineAngle, ContinuousMap.coe_mk, z₀, mul_zpow, ← Circle.exp_intCast_mul]
      rw [mul_mul_mul_comm, ← Circle.exp_add, mul_assoc, ← Circle.exp_add, mul_eq_left,
        Circle.exp_eq_one]
      refine ⟨0, ?_⟩
      simp only [s]
      push_cast
      ring
    rw [← hθz, mul_comm (Circle.exp _)] at this
    exact mul_right_cancel this
  refine ⟨z₀, j, hθ₀ ▸ hθ, ?_⟩
  rw [push, hθ₀]
  simp only [z₀, mul_assoc, ← Circle.exp_add, s]
  simp

omit [T2Space X] in
/-- A point of the level set on the torus is on a copy. -/
theorem fromSpace_mem_range_copyPoint {y : S.levelPart p q} {m : knotExterior τ}
    (h : fromCompanion (one_le_two.trans hq) m = fromSpace hf hfτ _ hpq y.1) :
    fromSpace hf hfτ _ hpq y.1 ∈ range (S.copyPoint hq) := by
  obtain ⟨z, hyz, hmz⟩ := exists_torus_of_eq hτ hf hfτ _ hpq h
  have hl := (mem_levelPart_iff S).1 y.2
  rw [levelMap_torus a (one_le_two.trans hq) hyz, ← pow_mul] at hl
  obtain ⟨z₀, j, hz₀, hz⟩ := S.exists_push_line hl
  refine ⟨(⟨S.collar (z₀, ⟨0, by simp⟩), (S.collar_mem_iff _ _).2 hz₀⟩, j), Subtype.ext ?_⟩
  show ((S.copiesWidth q (_, ⟨0, by simp⟩)) : X) = f y.1.1
  rw [copiesWidth, S.width_collar_push _ _ _ hz₀, S.collar_zero, copyStrip_zero, hz,
    coe_boundaryTorus hτ hfτ, hyz]

open Classical in
/-- The product neighbourhood of the glued surface. -/
def gluedWidth (y : S.glued hf hfτ hq hpq × Ioo (-1 : ℝ) 1) :
    knotExterior (cableTube τ p q (one_le_two.trans hq)) :=
  if h : y.1.1 ∈ range (S.copyPoint (p := p) hq) then
    fromCompanion _ (S.copiesWidth q (h.choose, y.2))
  else fromSpace hf hfτ _ hpq (S.partWidth p q
    (⟨_, (Or.resolve_left y.1.2 h).choose_spec.1⟩, y.2))

variable [CompactSpace X]

include hτ in
omit [CompactSpace X] [T2Space X] in
theorem isClosed_range_fromCompanion :
    IsClosed (range (fromCompanion (τ := τ) (p := p) (q := q) (one_le_two.trans hq))) := by
  convert hτ.isClosed_knotExterior.preimage continuous_subtype_val using 1
  ext x
  exact ⟨fun ⟨m, hm⟩ => hm ▸ m.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩

theorem isEmbedding_copyPoint : IsEmbedding (S.copyPoint (p := p) hq) := by
  have : CompactSpace (knotExterior τ) :=
    isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  have : CompactSpace S.carrier := isCompact_iff_compactSpace.1 S.isClosed_carrier.isCompact
  refine (isEmbedding_fromCompanion _).comp
    ((Continuous.isClosedEmbedding ?_ fun y y' h => ?_).isEmbedding)
  · exact (S.isOpenEmbedding_copiesWidth q).continuous.comp (continuous_id.prodMk continuous_const)
  · exact congrArg Prod.fst ((S.isOpenEmbedding_copiesWidth q).injective h)

theorem gluedWidth_copyPoint (x : S.carrier × Fin q) (t : Ioo (-1 : ℝ) 1) :
    S.gluedWidth hf hfτ hq hpq (⟨S.copyPoint hq x, Or.inl (mem_range_self x)⟩, t) =
      fromCompanion _ (S.copiesWidth q (x, t)) := by
  rw [gluedWidth, dif_pos (mem_range_self x)]
  exact congrArg (fun x => fromCompanion _ (S.copiesWidth q (x, t)))
    ((S.isEmbedding_copyPoint hq).injective (mem_range_self (f := S.copyPoint hq) x).choose_spec)

omit [CompactSpace X] in
include hX in
theorem gluedWidth_fromSpace (hk : p - q * a ≠ 0) (y : S.levelPart p q) (t : Ioo (-1 : ℝ) 1) :
    S.gluedWidth hf hfτ hq hpq (⟨fromSpace hf hfτ _ hpq y.1, Or.inr ⟨_, y.2, rfl⟩⟩, t) =
      fromSpace hf hfτ _ hpq (S.partWidth p q (y, t)) := by
  rw [gluedWidth]
  split_ifs with h
  · exact S.copyPoint_eq_fromSpace hf hfτ hq hpq hX hk h.choose_spec t
  · have hex : ∃ y', y' ∈ S.levelPart p q ∧
        fromSpace hf hfτ (one_le_two.trans hq) hpq y' = fromSpace hf hfτ _ hpq y.1 :=
      ⟨y.1, y.2, rfl⟩
    exact congrArg (fun y => fromSpace hf hfτ _ hpq (S.partWidth p q (y, t)))
      (Subtype.ext ((isEmbedding_fromSpace hf hfτ _ hpq).injective hex.choose_spec.2))

include hX in
theorem gluedWidth_zero (hk : p - q * a ≠ 0)
    (x : S.glued hf hfτ hq hpq) :
    S.gluedWidth hf hfτ hq hpq (x, ⟨0, by simp⟩) = x := by
  obtain ⟨x, ⟨m, rfl⟩ | ⟨y, hy, rfl⟩⟩ := x
  · exact S.gluedWidth_copyPoint hf hfτ hq hpq m _
  · refine (S.gluedWidth_fromSpace hf hfτ hq hpq hX hk ⟨y, hy⟩ _).trans ?_
    exact congrArg _ (levelWidth_zero _ _ _ _ _ _ _ ⟨y, hy⟩)

include hX in
/-- The product neighbourhood is open. -/
theorem isOpenEmbedding_gluedWidth (hk : p - q * a ≠ 0) :
    IsOpenEmbedding (S.gluedWidth hf hfτ hq hpq) := by
  set ιX := fromCompanion (τ := τ) (p := p) (q := q) (one_le_two.trans hq)
  set ιC := fromSpace hf hfτ (one_le_two.trans hq) hpq
  have hιX : IsEmbedding ιX := isEmbedding_fromCompanion _
  have hιC : IsEmbedding ιC := isEmbedding_fromSpace hf hfτ _ hpq
  have hY₁ : IsClosed (range ιX) := isClosed_range_fromCompanion (hτ := hτ) hq
  have hY₂ : IsClosed (range ιC) := (isCompact_range hιC.continuous).isClosed
  let eX : (S.carrier × Fin q) × Ioo (-1 : ℝ) 1 → S.glued hf hfτ hq hpq × Ioo (-1 : ℝ) 1 :=
    fun y => (⟨S.copyPoint hq y.1, Or.inl (mem_range_self _)⟩, y.2)
  let eC : S.levelPart p q × Ioo (-1 : ℝ) 1 → S.glued hf hfτ hq hpq × Ioo (-1 : ℝ) 1 :=
    fun y => (⟨ιC y.1.1, Or.inr ⟨_, y.1.2, rfl⟩⟩, y.2)
  have heX : IsEmbedding eX :=
    ((S.isEmbedding_copyPoint hq).codRestrict (S.glued hf hfτ hq hpq)
      fun _ => Or.inl (mem_range_self _)).prodMap IsEmbedding.id
  have heC : IsEmbedding eC :=
    ((hιC.comp IsEmbedding.subtypeVal).codRestrict (S.glued hf hfτ hq hpq)
      fun y => Or.inr ⟨_, y.2, rfl⟩).prodMap IsEmbedding.id
  set g := S.gluedWidth hf hfτ hq hpq
  have hgX : ∀ y, g (eX y) = ιX (S.copiesWidth q y) := fun y =>
    S.gluedWidth_copyPoint hf hfτ hq hpq y.1 y.2
  have hgC : ∀ y, g (eC y) = ιC (S.partWidth p q y) := fun y =>
    S.gluedWidth_fromSpace hf hfτ hq hpq hX hk y.1 y.2
  have hnorm : ∀ y, ‖(S.partWidth p q y).1.2‖ = ‖y.1.1.1.2‖ := fun y => norm_slide _ _ _ _ _ _
  have hcross : ∀ y, g (eC y) ∈ range ιX → ∃ x, eX x = eC y := fun y ⟨m, hm⟩ => by
    rw [hgC] at hm
    obtain ⟨z, hz, -⟩ := exists_torus_of_eq hτ hf hfτ _ hpq hm
    have h1 : ‖y.1.1.1.2‖ = 1 := by rw [← hnorm, hz, Circle.norm_coe]
    obtain ⟨x, hx⟩ := S.fromSpace_mem_range_copyPoint hf hfτ hq hpq (y := y.1)
      (m := ⟨f y.1.1.1, (mem_knotExterior_inter_iff hf hfτ y.1.1.2).2 h1⟩) (Subtype.ext rfl)
    exact ⟨(x, y.2), Prod.ext (Subtype.ext hx) rfl⟩
  have hcross' : ∀ x, g (eX x) ∈ range ιC → ∃ y, eC y = eX x := fun x ⟨y, hy⟩ => by
    rw [hgX] at hy
    obtain ⟨y₀, hy₀, -⟩ := S.exists_partWidth_eq hf hfτ hq hpq hX hk (x := x.1.1) (j := x.1.2)
      hy.symm
    exact ⟨(y₀, x.2), Prod.ext (Subtype.ext hy₀.symm) rfl⟩
  have hcases : ∀ w, (∃ x, eX x = w) ∨ ∃ y, eC y = w := by
    rintro ⟨⟨w, ⟨x, rfl⟩ | ⟨y, hy, rfl⟩⟩, t⟩
    exacts [Or.inl ⟨(x, t), rfl⟩, Or.inr ⟨(⟨y, hy⟩, t), rfl⟩]
  have hpreX : range eX = g ⁻¹' range ιX := by
    refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, (hgX x).symm⟩
    · obtain h | ⟨y, rfl⟩ := hcases w
      exacts [h, hcross y hw]
  have hpreC : range eC = g ⁻¹' range ιC := by
    refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, (hgC y).symm⟩
    · obtain ⟨x, rfl⟩ | h := hcases w
      exacts [hcross' x hw, h]
  have hpart : IsOpenEmbedding (S.partWidth p q) :=
    isOpenEmbedding_levelWidth (one_le_two.trans hq) hk S.numCircles_pos S.numCircles_le
      (fun z _ => newSide_eq S.numCircles_pos S.side_eq z)
      (newSide_ne S.numCircles_pos S.numCircles_le S.side_eq (by omega))
  have hinj : Function.Injective g := by
    intro w w' h
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := hcases w
    · obtain ⟨x', rfl⟩ : w' ∈ range eX := by
        rw [hpreX, mem_preimage, ← h, hgX]
        exact mem_range_self _
      rw [hgX, hgX] at h
      exact congrArg eX ((S.isOpenEmbedding_copiesWidth q).injective (hιX.injective h))
    · obtain ⟨y', rfl⟩ : w' ∈ range eC := by
        rw [hpreC, mem_preimage, ← h, hgC]
        exact mem_range_self _
      rw [hgC, hgC] at h
      exact congrArg eC (hpart.injective (hιC.injective h))
  have hclosedX : IsClosed (range (S.copyPoint (p := p) hq)) := by
    have : CompactSpace (knotExterior τ) :=
      isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
    have : CompactSpace S.carrier := isCompact_iff_compactSpace.1 S.isClosed_carrier.isCompact
    exact (isCompact_range (S.isEmbedding_copyPoint hq).continuous).isClosed
  have hclosedC : IsClosed (ιC '' S.levelPart p q) :=
    ((isClosed_singleton.preimage (levelMap p q _ _).continuous).isCompact.image
      hιC.continuous).isClosed
  refine isOpenEmbedding_of_closed_pieces hinj hY₁ hY₂ (range_union_range hf hfτ _ hpq) ?_ ?_
    (isOpenEmbedding_restrictPreimage_range heX hιX (S.isOpenEmbedding_copiesWidth q) hpreX hgX)
    (isOpenEmbedding_restrictPreimage_range heC hιC hpart hpreC hgC)
  · rw [← hpreX]
    convert hclosedX.preimage (continuous_subtype_val.comp continuous_fst) using 1
    refine Set.ext fun w => ⟨?_, fun ⟨x, hx⟩ => ⟨(x, w.2), Prod.ext (Subtype.ext hx) rfl⟩⟩
    rintro ⟨x, rfl⟩
    exact mem_range_self x.1
  · rw [← hpreC]
    convert hclosedC.preimage (continuous_subtype_val.comp continuous_fst) using 1
    refine Set.ext fun w => ⟨?_, fun ⟨y, hy, hyw⟩ =>
      ⟨(⟨y, hy⟩, w.2), Prod.ext (Subtype.ext hyw) rfl⟩⟩
    rintro ⟨y, rfl⟩
    exact ⟨_, y.1.2, rfl⟩

end StraightSurface

end Canon.CableSurface

end
