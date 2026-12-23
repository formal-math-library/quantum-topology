import Canon.Other.Proofs.Lemmas.Knot.Virtual.FingerWindow
import Canon.Other.Proofs.Lemmas.Knot.Virtual.RegularProjection
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal

/-!
# A finger move along a strip

A strip between two stretches of a link in a thickened surface, with nothing of the projection
inside, carries a finger of the first stretch across the second one, above it or below it. The
heights are changed first, then the finger grows: the moving link stays embedded and immersed.

## Main definitions

* `Canon.SurfaceLink.FingerStrip`: a strip from one stretch of the projection to another.
* `Canon.SurfaceLink.FingerStrip.moveCurve`: the moving link.
-/

noncomputable section

open Set Filter Module Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- The open rectangle that holds a finger. -/
def fingerBox : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 3 ×ˢ Ioo (-1 : ℝ) 1

lemma isOpen_fingerBox : IsOpen fingerBox := isOpen_Ioo.prod isOpen_Ioo

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} (L : SurfaceLink S)

/-- A positively parametrised rectangle in the surface above whose lines `x = 0` and `x = 1` two
stretches of the link run and which meets no other part of the projection. -/
structure FingerStrip where
  /-- The component of the first stretch. -/
  compA : Fin L.numComponents
  /-- The component of the second stretch. -/
  compB : Fin L.numComponents
  /-- The parameter above the middle of the first line. -/
  paramA : ℝ
  /-- The parameter above the middle of the second line. -/
  paramB : ℝ
  /-- The speed of the parameter along the first line. -/
  rateA : ℝ
  /-- The speed of the parameter along the second line. -/
  rateB : ℝ
  /-- The parametrisation. -/
  toFun : ℝ × ℝ → S.carrier
  rateA_ne : rateA ≠ 0
  rateB_ne : rateB ≠ 0
  rateA_le : |rateA| ≤ 1 / 4
  rateB_le : |rateB| ≤ 1 / 4
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ toFun fingerBox
  injOn : InjOn toFun fingerBox
  positive : ∀ z ∈ fingerBox, IsPositiveFrame (S.orientation.orient (toFun z))
    (planeFrame (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) toFun z (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) toFun z (0, 1)))
  left : ∀ y : ℝ, |y| < 1 → L.shadow compA (paramA + rateA * y) = toFun (0, y)
  right : ∀ y : ℝ, |y| < 1 → L.shadow compB (paramB + rateB * y) = toFun (1, y)
  only : ∀ i t, ∀ z ∈ fingerBox, L.shadow i t = toFun z →
    (z.1 = 0 ∧ SameParam (i, t) (compA, paramA + rateA * z.2)) ∨
      (z.1 = 1 ∧ SameParam (i, t) (compB, paramB + rateB * z.2))

namespace FingerStrip

variable {L} (F : L.FingerStrip)

/-- The parameter on the first stretch. -/
def placeA (y : ℝ) : Fin L.numComponents × ℝ := (F.compA, F.paramA + F.rateA * y)

/-- The parameter on the second stretch. -/
def placeB (y : ℝ) : Fin L.numComponents × ℝ := (F.compB, F.paramB + F.rateB * y)

lemma mem_box {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) (hy : |y| < 1) : (x, y) ∈ fingerBox :=
  ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, abs_lt.1 hy⟩

/-- The two stretches share no parameter. -/
lemma not_sameParam {y y' : ℝ} (hy : |y| < 1) (hy' : |y'| < 1) :
    ¬ SameParam (F.placeA y) (F.placeB y') := by
  rintro ⟨h₁, k, hk⟩
  dsimp only [placeA, placeB] at h₁ hk
  have h := F.right y' hy'
  rw [hk, ← h₁, L.shadow_add_int, F.left y hy] at h
  have := F.injOn (mem_box ⟨le_rfl, by norm_num⟩ hy) (mem_box ⟨zero_le_one, by norm_num⟩ hy') h
  simpa using congrArg Prod.fst this

/-- Parameters of the first stretch that agree modulo one are equal. -/
lemma placeA_inj {y y' : ℝ} (hy : |y| < 1) (hy' : |y'| < 1)
    (h : SameParam (F.placeA y) (F.placeA y')) : y = y' := by
  obtain ⟨-, k, hk⟩ := h
  dsimp only [placeA] at hk
  have e := F.left y' hy'
  rw [hk, L.shadow_add_int, F.left y hy] at e
  simpa using F.injOn (mem_box ⟨le_rfl, by norm_num⟩ hy) (mem_box ⟨le_rfl, by norm_num⟩ hy') e

/-- Parameters of the second stretch that agree modulo one are equal. -/
lemma placeB_inj {y y' : ℝ} (hy : |y| < 1) (hy' : |y'| < 1)
    (h : SameParam (F.placeB y) (F.placeB y')) : y = y' := by
  obtain ⟨-, k, hk⟩ := h
  dsimp only [placeB] at hk
  have e := F.right y' hy'
  rw [hk, L.shadow_add_int, F.right y hy] at e
  simpa using
    F.injOn (mem_box ⟨zero_le_one, by norm_num⟩ hy) (mem_box ⟨zero_le_one, by norm_num⟩ hy') e

/-- The share of the wanted height at a time and a place of the window. -/
def levelWeight (s y : ℝ) : ℝ := smoothTransition (2 * s) * smoothTransition (9 / 4 - 4 * y ^ 2)

/-- How far the finger has grown. -/
def reach (s y : ℝ) : ℝ := 2 * smoothTransition (2 * s - 1) * fingerBump y

/-- The height above or below. -/
def target (above : Bool) : ℝ := if above then 3 / 4 else 1 / 4

lemma levelWeight_mem (s y : ℝ) : levelWeight s y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

lemma reach_mem (s y : ℝ) : reach s y ∈ Icc (0 : ℝ) 2 := by
  have h₁ := smoothTransition.nonneg (2 * s - 1)
  have h₂ := smoothTransition.le_one (2 * s - 1)
  have h₃ := fingerBump_nonneg y
  have h₄ := fingerBump_le_one y
  constructor <;> unfold reach <;> nlinarith

lemma levelWeight_eq_one {s y : ℝ} (h : reach s y ≠ 0) : levelWeight s y = 1 := by
  have hs : 0 < 2 * s - 1 := by
    by_contra hle
    exact h (by simp [reach, smoothTransition.zero_of_nonpos (not_lt.1 hle)])
  have hy : |y| < 1 / 2 := by
    by_contra hle
    exact h (by simp [reach, fingerBump_eq_zero (not_lt.1 hle)])
  rw [levelWeight, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by nlinarith [sq_abs y, abs_nonneg y]), one_mul]

lemma levelWeight_eq_zero (s : ℝ) {y : ℝ} (h : 3 / 4 ≤ |y|) : levelWeight s y = 0 := by
  rw [levelWeight, smoothTransition.zero_of_nonpos (x := 9 / 4 - 4 * y ^ 2)
    (by nlinarith [sq_abs y]), mul_zero]

lemma reach_eq_zero (s : ℝ) {y : ℝ} (h : 1 / 2 ≤ |y|) : reach s y = 0 := by
  simp [reach, fingerBump_eq_zero h]

/-- A height moved towards one of the two levels stays in the interval. -/
lemma blend_mem (above : Bool) (s y : ℝ) (h : openUnitInterval) :
    (1 - levelWeight s y) * h + levelWeight s y * target above ∈ openUnitInterval := by
  obtain ⟨h₀, h₁⟩ := (show (h : ℝ) ∈ Ioo (0 : ℝ) 1 from h.2)
  obtain ⟨w₀, w₁⟩ := levelWeight_mem s y
  have ht : (1 : ℝ) / 4 ≤ target above ∧ target above ≤ 3 / 4 := by
    cases above <;> norm_num [target]
  show _ ∈ Ioo (0 : ℝ) 1
  constructor <;> rcases eq_or_lt_of_le w₀ with hw | hw <;> nlinarith

/-- A height moved towards one of the two levels. -/
def blend (above : Bool) (s y : ℝ) (h : openUnitInterval) : openUnitInterval :=
  ⟨_, blend_mem above s y h⟩

/-- The moving first stretch. -/
def pieceA (above : Bool) (p : ℝ × ℝ) : ThickenedSurface S :=
  (F.toFun (reach p.1 p.2, p.2),
    blend above p.1 p.2 (L.curve F.compA (F.paramA + F.rateA * p.2)).2)

/-- The moving second stretch. -/
def pieceB (above : Bool) (p : ℝ × ℝ) : ThickenedSurface S :=
  ((L.curve F.compB (F.paramB + F.rateB * p.2)).1,
    blend (!above) p.1 p.2 (L.curve F.compB (F.paramB + F.rateB * p.2)).2)

/-- The link with only the second stretch moved. -/
def baseCurve (above : Bool) (i : Fin L.numComponents) : ℝ × ℝ → ThickenedSurface S :=
  if i = F.compB then
    replaceWindow (fun p => L.curve i p.2) (F.pieceB above) F.paramB F.rateB
  else fun p => L.curve i p.2

/-- The moving link. -/
def moveCurve (above : Bool) (i : Fin L.numComponents) : ℝ × ℝ → ThickenedSurface S :=
  if i = F.compA then replaceWindow (F.baseCurve above i) (F.pieceA above) F.paramA F.rateA
  else F.baseCurve above i

/-- Away from the second window the link with only the second stretch moved is the old one. -/
lemma baseCurve_eq {above : Bool} {i : Fin L.numComponents} {t : ℝ}
    (h : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeB y)) (s : ℝ) :
    F.baseCurve above i (s, t) = L.curve i t := by
  unfold baseCurve
  split_ifs with hi
  · obtain ⟨y, m, hy, rfl⟩ | hc := replaceWindow_cases (f := fun p : ℝ × ℝ => L.curve i p.2)
      (g := F.pieceB above) (c := F.paramB) F.rateB_ne t
    · exact absurd ⟨hi, -m, by show _ = _ + ((-m : ℤ) : ℝ); push_cast; simp [placeB]⟩ (h y hy)
    · exact hc s
  · rfl

/-- On the first window the moving link is the moving first stretch. -/
lemma moveCurve_A {above : Bool} {s y : ℝ} {m : ℤ} (hy : |y| < 1) :
    F.moveCurve above F.compA (s, F.paramA + F.rateA * y + m) = F.pieceA above (s, y) := by
  unfold moveCurve
  rw [if_pos rfl, replaceWindow_of_lt F.rateA_ne (F.rateA_le.trans (by norm_num)) hy]

/-- On the second window the moving link is the moving second stretch. -/
lemma moveCurve_B {above : Bool} {s y : ℝ} {m : ℤ} (hy : |y| < 1) :
    F.moveCurve above F.compB (s, F.paramB + F.rateB * y + m) = F.pieceB above (s, y) := by
  have hbase : F.baseCurve above F.compB (s, F.paramB + F.rateB * y + m) = F.pieceB above (s, y) := by
    unfold baseCurve
    rw [if_pos rfl, replaceWindow_of_lt F.rateB_ne (F.rateB_le.trans (by norm_num)) hy]
  unfold moveCurve
  split_ifs with hi
  · obtain ⟨y', m', hy', ht⟩ | hc := replaceWindow_cases (f := F.baseCurve above F.compB)
      (g := F.pieceA above) (c := F.paramA) F.rateA_ne (F.paramB + F.rateB * y + m)
    · refine absurd ⟨hi.symm, m' - m, ?_⟩ (F.not_sameParam hy' hy)
      dsimp only [placeA, placeB]
      push_cast
      linarith
    · rw [hc, hbase]
  · exact hbase

/-- Away from both windows nothing moves. -/
lemma moveCurve_else {above : Bool} {i : Fin L.numComponents} {t : ℝ}
    (hA : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeA y))
    (hB : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeB y)) (s : ℝ) :
    F.moveCurve above i (s, t) = L.curve i t := by
  unfold moveCurve
  split_ifs with hi
  · obtain ⟨y, m, hy, rfl⟩ | hc := replaceWindow_cases (f := F.baseCurve above i)
      (g := F.pieceA above) (c := F.paramA) F.rateA_ne t
    · exact absurd ⟨hi, -m, by show _ = _ + ((-m : ℤ) : ℝ); push_cast; simp [placeA]⟩ (hA y hy)
    · rw [hc, F.baseCurve_eq hB]
  · exact F.baseCurve_eq hB s

/-- A parameter lies on the first stretch, on the second or on neither. -/
lemma cases (i : Fin L.numComponents) (t : ℝ) :
    (i = F.compA ∧ ∃ (y : ℝ) (m : ℤ), |y| < 1 ∧ t = F.paramA + F.rateA * y + m) ∨
      (i = F.compB ∧ ∃ (y : ℝ) (m : ℤ), |y| < 1 ∧ t = F.paramB + F.rateB * y + m) ∨
      ((∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeA y)) ∧
        ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeB y)) := by
  by_cases hA : ∃ y : ℝ, |y| < 1 ∧ SameParam (i, t) (F.placeA y)
  · obtain ⟨y, hy, hi, k, hk⟩ := hA
    exact .inl ⟨hi, y, -k, hy, by dsimp only [placeA] at hk; push_cast; linarith⟩
  by_cases hB : ∃ y : ℝ, |y| < 1 ∧ SameParam (i, t) (F.placeB y)
  · obtain ⟨y, hy, hi, k, hk⟩ := hB
    exact .inr (.inl ⟨hi, y, -k, hy, by dsimp only [placeB] at hk; push_cast; linarith⟩)
  push Not at hA hB
  exact .inr (.inr ⟨hA, hB⟩)

/-- A point of the projection off both windows is not in the strip. -/
lemma ne_of_else {i : Fin L.numComponents} {t : ℝ}
    (hA : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeA y))
    (hB : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeB y)) {z : ℝ × ℝ} (hz : z ∈ fingerBox) :
    F.toFun z ≠ L.shadow i t := fun h =>
  (F.only i t z hz h.symm).elim (fun h' => hA z.2 (abs_lt.2 hz.2) h'.2)
    fun h' => hB z.2 (abs_lt.2 hz.2) h'.2

lemma periodic_moveCurve (above : Bool) (i : Fin L.numComponents) (s t : ℝ) :
    F.moveCurve above i (s, t + 1) = F.moveCurve above i (s, t) := by
  have hb : ∀ s t, F.baseCurve above i (s, t + 1) = F.baseCurve above i (s, t) := fun s t => by
    unfold baseCurve
    split_ifs
    · exact replaceWindow_periodic (fun _ t => L.isFamily.periodic i t) s t
    · exact L.isFamily.periodic i t
  unfold moveCurve
  split_ifs
  · exact replaceWindow_periodic hb s t
  · exact hb s t

/-- A moved height is smooth where the surface point is. -/
lemma contMDiffAt_piece {γ : ℝ × ℝ → S.carrier} (i : Fin L.numComponents) (c r : ℝ) (above : Bool)
    {p : ℝ × ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ γ p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) thickenedModel ∞
      (fun q => ((γ q, blend above q.1 q.2 (L.curve i (c + r * q.2)).2) : ThickenedSurface S)) p := by
  refine hγ.prodMk ?_
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((L.curve i (c + r * q.2)).2 : ℝ) := by
    rw [← contMDiff_iff_contDiff]
    exact (contMDiff_subtype_val.comp contMDiff_snd).comp
      ((L.isFamily.smooth i).comp
        ((contDiff_const.add (contDiff_const.mul contDiff_snd)).contMDiff))
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ => levelWeight q.1 q.2 :=
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      (smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul (contDiff_snd.pow 2))))
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - levelWeight q.1 q.2) *
      ((L.curve i (c + r * q.2)).2 : ℝ) + levelWeight q.1 q.2 * target above :=
    ((contDiff_const.sub hw).mul hh).add (hw.mul contDiff_const)
  exact (openUnitInterval.isLocalDiffeomorph_val _).contMDiffAt_of_comp_o
    (g := fun q : ℝ × ℝ => blend above q.1 q.2 (L.curve i (c + r * q.2)).2)
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 hb.continuous.continuousAt)
    hb.contMDiff.contMDiffAt

lemma blend_eq_self (above : Bool) (s : ℝ) {y : ℝ} (hy : 3 / 4 ≤ |y|) (h : openUnitInterval) :
    blend above s y h = h :=
  Subtype.ext (by simp [blend, levelWeight_eq_zero s hy])

/-- The moving link is smooth. -/
lemma contMDiff_moveCurve (above : Bool) (i : Fin L.numComponents) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) thickenedModel ∞ (F.moveCurve above i) := by
  have h₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickenedModel ∞ fun p : ℝ × ℝ => L.curve i p.2 :=
    (L.isFamily.smooth i).comp contDiff_snd.contMDiff
  have h₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickenedModel ∞ (F.baseCurve above i) := by
    unfold baseCurve
    split_ifs with hi
    · subst hi
      refine contMDiff_replaceWindow F.rateB_ne F.rateB_le h₀ (fun s y _ => ?_)
        fun s y m hy _ => ?_
      · exact contMDiffAt_piece F.compB F.paramB F.rateB (!above)
          ((contMDiff_fst.comp ((L.isFamily.smooth F.compB).comp
            ((contDiff_const.add (contDiff_const.mul contDiff_snd)).contMDiff))).contMDiffAt)
      · simp only [pieceB, blend_eq_self _ _ hy]
        exact (L.isFamily.periodic F.compB).int_mul m _ |>.symm.trans (by simp)
    · exact h₀
  unfold moveCurve
  split_ifs with hi
  · subst hi
    refine contMDiff_replaceWindow F.rateA_ne F.rateA_le h₁ (fun s y hy => ?_)
      fun s y m hy hy' => ?_
    · refine contMDiffAt_piece F.compA F.paramA F.rateA above ?_
      have hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (reach q.1 q.2, q.2) :=
        (((contDiff_const.mul (smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const))).mul
          (contDiff_fingerBump.comp contDiff_snd)).prodMk contDiff_snd).contMDiff
      exact (F.contMDiffOn.contMDiffAt (isOpen_fingerBox.mem_nhds
        (mem_box (reach_mem s y) hy))).comp (s, y) hψ.contMDiffAt
    · rw [F.baseCurve_eq (t := F.paramA + F.rateA * y + m) fun y'' hy'' hs =>
        F.not_sameParam hy' hy''
          (SameParam.trans (show SameParam (F.placeA y) (F.compA, F.paramA + F.rateA * y + m) from
            ⟨rfl, m, rfl⟩) hs)]
      have hper := (L.isFamily.periodic F.compA).int_mul m (F.paramA + F.rateA * y)
      rw [mul_one] at hper
      rw [hper]
      refine Prod.ext ?_ (blend_eq_self _ _ hy _)
      show F.toFun (reach s y, y) = _
      rw [reach_eq_zero s (by linarith), ← F.left y hy']
      rfl
  · exact h₁

/-- The differential of the strip. -/
def deriv₂ (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) F.toFun z

/-- The differential of the strip at its points is injective. -/
lemma deriv₂_injective {z : ℝ × ℝ} (hz : z ∈ fingerBox) : Function.Injective (F.deriv₂ z) := by
  have hp := F.positive z hz
  set v := F.deriv₂ z (1, 0) with hv
  set w := F.deriv₂ z (0, 1) with hw
  have hli : LinearIndependent ℝ ![v, w] := by
    obtain ⟨f, -, -, hf⟩ := hp
    have hl : LinearIndependent ℝ (planeFrame v w) := by
      by_contra hdep
      exact hf.ne' (f.map_linearDependent _ hdep)
    have := hl.comp _ (Fin.cast_injective finrank_euclideanSpace_fin.symm)
    convert this using 1
    funext k
    fin_cases k <;> rfl
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have hu' : u = u.1 • ((1, 0) : ℝ × ℝ) + u.2 • (0, 1) := by ext <;> simp
  rw [hu', map_add, map_smul, map_smul, ← hv, ← hw] at hu
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.1 hli u.1 u.2 hu
  exact Prod.ext h₁ h₂

/-- The velocity of a curve in the strip. -/
lemma curveVelocity_toFun_comp {ψ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hψ : HasDerivAt ψ v t)
    (hz : ψ t ∈ fingerBox) :
    (curveVelocity (𝓡 2) (F.toFun ∘ ψ) t : EuclideanSpace ℝ (Fin 2)) = F.deriv₂ (ψ t) v := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) F.toFun (ψ t) :=
    (F.contMDiffOn.contMDiffAt (isOpen_fingerBox.mem_nhds hz)).mdifferentiableAt (by simp)
  rw [curveVelocity, mfderiv_comp t hd hψ.differentiableAt.mdifferentiableAt]
  show F.deriv₂ (ψ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ψ t (1 : ℝ)) = _
  congr 1
  rw [mfderiv_eq_fderiv]
  exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ)).trans hψ.deriv

/-- The slope of the edge of the finger. -/
def reachSlope (s y : ℝ) : ℝ := 2 * smoothTransition (2 * s - 1) * deriv fingerBump y

/-- The reach changes with its slope. -/
lemma hasDerivAt_reach (s y : ℝ) : HasDerivAt (reach s) (reachSlope s y) y :=
  (((contDiff_fingerBump.differentiable (by simp)) y).hasDerivAt).const_mul _

/-- Near a parameter of the first window the projection runs along the moving first stretch. -/
lemma shadowVelocity_A (above : Bool) (s : ℝ) {y : ℝ} {m : ℤ} (hy : |y| < 1) :
    (curveVelocity (𝓡 2) (fun u => (F.moveCurve above F.compA (s, u)).1)
      (F.paramA + F.rateA * y + m) : EuclideanSpace ℝ (Fin 2)) =
      F.deriv₂ (reach s y, y) (F.rateA⁻¹ • (reachSlope s y, 1)) := by
  set t := F.paramA + F.rateA * y + (m : ℝ) with ht
  set ψ : ℝ → ℝ × ℝ := fun u =>
    (reach s ((u - F.paramA - m) / F.rateA), (u - F.paramA - m) / F.rateA) with hψ
  have hyt : (t - F.paramA - m) / F.rateA = y := by
    rw [ht, show F.paramA + F.rateA * y + (m : ℝ) - F.paramA - m = F.rateA * y by ring,
      mul_div_cancel_left₀ _ F.rateA_ne]
  have hev : (fun u => (F.moveCurve above F.compA (s, u)).1) =ᶠ[𝓝 t] F.toFun ∘ ψ := by
    have h₁ : ∀ᶠ u in 𝓝 t, |(u - F.paramA - m) / F.rateA| < 1 :=
      (((continuous_id.sub continuous_const).sub continuous_const).div_const
        _).abs.continuousAt.eventually_lt_const (by simpa [hyt] using hy)
    filter_upwards [h₁] with u hu
    have := F.moveCurve_A (above := above) (s := s) (m := m) hu
    rw [mul_div_cancel₀ _ F.rateA_ne,
      show F.paramA + (u - F.paramA - m) + (m : ℝ) = u by ring] at this
    rw [this]
    rfl
  have hd : HasDerivAt ψ (F.rateA⁻¹ • (reachSlope s y, 1)) t := by
    have h₁ : HasDerivAt (fun u => (u - F.paramA - m) / F.rateA) F.rateA⁻¹ t := by
      simpa using (((hasDerivAt_id t).sub_const F.paramA).sub_const (m : ℝ)).div_const F.rateA
    have h₂ := hasDerivAt_reach s y
    rw [← hyt] at h₂
    have h₃ := (h₂.comp t h₁).prodMk h₁
    rw [hyt] at h₃
    simpa [hψ, Function.comp_def, Prod.smul_mk, mul_comm] using h₃
  refine (DFunLike.congr_fun hev.mfderiv_eq (1 : ℝ)).trans ?_
  show curveVelocity (𝓡 2) (F.toFun ∘ ψ) t = _
  rw [F.curveVelocity_toFun_comp hd (by simp only [hψ, hyt]; exact mem_box (reach_mem s y) hy)]
  simp only [hψ, hyt]
  rfl

/-- Near a parameter of the second window the projection runs along the second line. -/
lemma shadowVelocity_B (above : Bool) (s : ℝ) {y : ℝ} {m : ℤ} (hy : |y| < 1) :
    (curveVelocity (𝓡 2) (fun u => (F.moveCurve above F.compB (s, u)).1)
      (F.paramB + F.rateB * y + m) : EuclideanSpace ℝ (Fin 2)) =
      F.deriv₂ (1, y) (F.rateB⁻¹ • (0, 1)) := by
  set t := F.paramB + F.rateB * y + (m : ℝ) with ht
  set ψ : ℝ → ℝ × ℝ := fun u => (1, (u - F.paramB - m) / F.rateB) with hψ
  have hyt : (t - F.paramB - m) / F.rateB = y := by
    rw [ht, show F.paramB + F.rateB * y + (m : ℝ) - F.paramB - m = F.rateB * y by ring,
      mul_div_cancel_left₀ _ F.rateB_ne]
  have hev : (fun u => (F.moveCurve above F.compB (s, u)).1) =ᶠ[𝓝 t] F.toFun ∘ ψ := by
    have h₁ : ∀ᶠ u in 𝓝 t, |(u - F.paramB - m) / F.rateB| < 1 :=
      (((continuous_id.sub continuous_const).sub continuous_const).div_const
        _).abs.continuousAt.eventually_lt_const (by simpa [hyt] using hy)
    filter_upwards [h₁] with u hu
    have := F.moveCurve_B (above := above) (s := s) (m := m) hu
    rw [mul_div_cancel₀ _ F.rateB_ne,
      show F.paramB + (u - F.paramB - m) + (m : ℝ) = u by ring] at this
    rw [this]
    exact F.right _ hu
  have hd : HasDerivAt ψ (F.rateB⁻¹ • ((0 : ℝ), (1 : ℝ))) t := by
    have h₁ : HasDerivAt (fun u => (u - F.paramB - m) / F.rateB) F.rateB⁻¹ t := by
      simpa using (((hasDerivAt_id t).sub_const F.paramB).sub_const (m : ℝ)).div_const F.rateB
    simpa [hψ, Prod.smul_mk] using (hasDerivAt_const t (1 : ℝ)).prodMk h₁
  refine (DFunLike.congr_fun hev.mfderiv_eq (1 : ℝ)).trans ?_
  show curveVelocity (𝓡 2) (F.toFun ∘ ψ) t = _
  rw [F.curveVelocity_toFun_comp hd
    (by simp only [hψ, hyt]; exact mem_box ⟨zero_le_one, by norm_num⟩ hy)]
  simp only [hψ, hyt]
  rfl

/-- Near a parameter off both windows nothing moves. -/
lemma moveCurve_eventuallyEq {above : Bool} {i : Fin L.numComponents} {t : ℝ}
    (hA : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeA y))
    (hB : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeB y)) (s : ℝ) :
    (fun u => F.moveCurve above i (s, u)) =ᶠ[𝓝 t] L.curve i := by
  have key : ∀ {j : Fin L.numComponents} {c r : ℝ}, r ≠ 0 → |r| ≤ 1 / 4 → i = j →
      (∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (j, c + r * y)) →
      ∀ᶠ u in 𝓝 t, ∀ (y : ℝ) (m : ℤ), |y| < 1 → u = c + r * y + m → 3 / 4 ≤ |y| := by
    intro j c r hr hr' hij h
    have hle : |r| ≤ |windowOffset c t| := by
      by_contra hlt
      refine h (windowOffset c t / r) ?_ ⟨hij, -round (t - c), ?_⟩
      · rw [abs_div]
        exact (div_lt_one (abs_pos.2 hr)).2 (not_le.1 hlt)
      · show c + r * (windowOffset c t / r) = t + ((-round (t - c) : ℤ) : ℝ)
        rw [mul_div_cancel₀ _ hr, windowOffset]
        push_cast
        ring
    have hev : ∀ᶠ u in 𝓝 t, 3 / 4 * |r| < |windowOffset c u| :=
      (continuous_abs_windowOffset c).continuousAt.eventually_const_lt (by
        have := abs_pos.2 hr
        linarith)
    filter_upwards [hev] with u hu y m hy hum
    have hm : |r * y| < 1 / 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg r, abs_nonneg y]
    rw [hum, windowOffset_eq (m := m) (by
      rwa [show c + r * y + (m : ℝ) - c - m = r * y by ring]),
      show c + r * y + (m : ℝ) - c - m = r * y by ring, abs_mul] at hu
    nlinarith [abs_pos.2 hr]
  have eA : ∀ᶠ u in 𝓝 t, i = F.compA → ∀ (y : ℝ) (m : ℤ), |y| < 1 →
      u = F.paramA + F.rateA * y + m → 3 / 4 ≤ |y| := by
    by_cases hi : i = F.compA
    · filter_upwards [key F.rateA_ne F.rateA_le hi hA] with u hu _ using hu
    · exact Eventually.of_forall fun _ h => absurd h hi
  have eB : ∀ᶠ u in 𝓝 t, i = F.compB → ∀ (y : ℝ) (m : ℤ), |y| < 1 →
      u = F.paramB + F.rateB * y + m → 3 / 4 ≤ |y| := by
    by_cases hi : i = F.compB
    · filter_upwards [key F.rateB_ne F.rateB_le hi hB] with u hu _ using hu
    · exact Eventually.of_forall fun _ h => absurd h hi
  filter_upwards [eA, eB] with u huA huB
  rcases F.cases i u with ⟨hi, y, m, hy, rfl⟩ | ⟨hi, y, m, hy, rfl⟩ | ⟨hA', hB'⟩
  · have hfar := huA hi y m hy rfl
    subst hi
    rw [F.moveCurve_A hy]
    have hper := (L.isFamily.periodic F.compA).int_mul m (F.paramA + F.rateA * y)
    rw [mul_one] at hper
    rw [hper]
    refine Prod.ext ?_ (blend_eq_self _ _ hfar _)
    show F.toFun (reach s y, y) = _
    rw [reach_eq_zero s (by linarith), ← F.left y hy]
    rfl
  · have hfar := huB hi y m hy rfl
    subst hi
    rw [F.moveCurve_B hy]
    have hper := (L.isFamily.periodic F.compB).int_mul m (F.paramB + F.rateB * y)
    rw [mul_one] at hper
    rw [hper]
    exact Prod.ext rfl (blend_eq_self _ _ hfar _)
  · exact F.moveCurve_else hA' hB' s

/-- The three places of a parameter, with the point over which it runs. -/
lemma shadow_moveCurve (above : Bool) (i : Fin L.numComponents) (s t : ℝ) :
    (∃ y, |y| < 1 ∧ SameParam (i, t) (F.placeA y) ∧
      F.moveCurve above i (s, t) = F.pieceA above (s, y) ∧
      (F.moveCurve above i (s, t)).1 = F.toFun (reach s y, y)) ∨
    (∃ y, |y| < 1 ∧ SameParam (i, t) (F.placeB y) ∧
      F.moveCurve above i (s, t) = F.pieceB above (s, y) ∧
      (F.moveCurve above i (s, t)).1 = F.toFun (1, y)) ∨
    ((∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeA y)) ∧
      (∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeB y)) ∧
      F.moveCurve above i (s, t) = L.curve i t) := by
  rcases F.cases i t with ⟨rfl, y, m, hy, rfl⟩ | ⟨rfl, y, m, hy, rfl⟩ | ⟨hA, hB⟩
  · refine .inl ⟨y, hy, ⟨rfl, -m, by simp [placeA]⟩, F.moveCurve_A hy, ?_⟩
    rw [F.moveCurve_A hy]
    rfl
  · refine .inr (.inl ⟨y, hy, ⟨rfl, -m, by simp [placeB]⟩, F.moveCurve_B hy, ?_⟩)
    rw [F.moveCurve_B hy]
    exact F.right y hy
  · exact .inr (.inr ⟨hA, hB, F.moveCurve_else hA hB s⟩)

/-- Two parameters over one point: the same one, the two edges of the finger, or an old crossing
off the windows. -/
lemma meeting_cases (above : Bool) {i j : Fin L.numComponents} {s t u : ℝ}
    (h : (F.moveCurve above i (s, t)).1 = (F.moveCurve above j (s, u)).1) :
    SameParam (i, t) (j, u) ∨
      (∃ y, |y| < 1 ∧ reach s y = 1 ∧
        (SameParam (i, t) (F.placeA y) ∧ SameParam (j, u) (F.placeB y) ∨
          SameParam (i, t) (F.placeB y) ∧ SameParam (j, u) (F.placeA y))) ∨
      (∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeA y)) ∧
        (∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeB y)) ∧
        (∀ y : ℝ, |y| < 1 → ¬ SameParam (j, u) (F.placeA y)) ∧
        (∀ y : ℝ, |y| < 1 → ¬ SameParam (j, u) (F.placeB y)) ∧
        L.shadow i t = L.shadow j u := by
  have hmB : ∀ {y : ℝ}, |y| < 1 → ((1 : ℝ), y) ∈ fingerBox := fun hy =>
    mem_box ⟨zero_le_one, by norm_num⟩ hy
  rcases F.shadow_moveCurve above i s t with ⟨y, hy, hi, -, ei⟩ | ⟨y, hy, hi, -, ei⟩ | ⟨a₁, a₂, ei⟩
  · rcases F.shadow_moveCurve above j s u with
      ⟨z, hz, hj, -, ej⟩ | ⟨z, hz, hj, -, ej⟩ | ⟨b₁, b₂, ej⟩
    · rw [ei, ej] at h
      have h' := congrArg Prod.snd (F.injOn (mem_box (reach_mem s y) hy)
        (mem_box (reach_mem s z) hz) h)
      dsimp only at h'
      subst h'
      exact .inl (hi.trans hj.symm)
    · rw [ei, ej] at h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (F.injOn (mem_box (reach_mem s y) hy) (hmB hz) h)
      dsimp only at h₁ h₂
      subst h₂
      exact .inr (.inl ⟨y, hy, h₁, .inl ⟨hi, hj⟩⟩)
    · rw [ei, ej] at h
      exact absurd h (F.ne_of_else b₁ b₂ (mem_box (reach_mem s y) hy))
  · rcases F.shadow_moveCurve above j s u with
      ⟨z, hz, hj, -, ej⟩ | ⟨z, hz, hj, -, ej⟩ | ⟨b₁, b₂, ej⟩
    · rw [ei, ej] at h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (F.injOn (hmB hy) (mem_box (reach_mem s z) hz) h)
      dsimp only at h₁ h₂
      subst h₂
      exact .inr (.inl ⟨y, hy, h₁.symm, .inr ⟨hi, hj⟩⟩)
    · rw [ei, ej] at h
      have h' := congrArg Prod.snd (F.injOn (hmB hy) (hmB hz) h)
      dsimp only at h'
      subst h'
      exact .inl (hi.trans hj.symm)
    · rw [ei, ej] at h
      exact absurd h (F.ne_of_else b₁ b₂ (hmB hy))
  · rcases F.shadow_moveCurve above j s u with
      ⟨z, hz, -, -, ej⟩ | ⟨z, hz, -, -, ej⟩ | ⟨b₁, b₂, ej⟩
    · rw [ei, ej] at h
      exact absurd h.symm (F.ne_of_else a₁ a₂ (mem_box (reach_mem s z) hz))
    · rw [ei, ej] at h
      exact absurd h.symm (F.ne_of_else a₁ a₂ (hmB hz))
    · rw [ei, ej] at h
      exact .inr (.inr ⟨a₁, a₂, b₁, b₂, h⟩)

/-- The moving link stays embedded. -/
lemma moveCurve_injective (above : Bool) {i j : Fin L.numComponents} {s t u : ℝ}
    (h : F.moveCurve above i (s, t) = F.moveCurve above j (s, u)) :
    i = j ∧ ∃ k : ℤ, u = t + k := by
  rcases F.meeting_cases above (congrArg Prod.fst h) with hs | ⟨y, hy, hr, hc⟩ |
    ⟨a₁, a₂, b₁, b₂, -⟩
  · exact hs
  · have hw : levelWeight s y = 1 := levelWeight_eq_one (by rw [hr]; exact one_ne_zero)
    have hAB : ∀ {i j : Fin L.numComponents} {t u : ℝ}, SameParam (i, t) (F.placeA y) →
        SameParam (j, u) (F.placeB y) →
        F.moveCurve above i (s, t) ≠ F.moveCurve above j (s, u) := by
      rintro i j t u ⟨hi, k, hk⟩ ⟨hj, l, hl⟩ he
      dsimp only [placeA] at hi hk
      dsimp only [placeB] at hj hl
      obtain rfl : t = F.paramA + F.rateA * y + ((-k : ℤ) : ℝ) := by push_cast; linarith
      obtain rfl : u = F.paramB + F.rateB * y + ((-l : ℤ) : ℝ) := by push_cast; linarith
      subst hi hj
      rw [F.moveCurve_A hy, F.moveCurve_B hy] at he
      have := congrArg (fun p : ThickenedSurface S => (p.2 : ℝ)) he
      simp [pieceA, pieceB, blend, hw] at this
      cases above <;> norm_num [target] at this
    rcases hc with ⟨hi, hj⟩ | ⟨hi, hj⟩
    exacts [absurd h (hAB hi hj), absurd h.symm (hAB hj hi)]
  · rw [F.moveCurve_else a₁ a₂, F.moveCurve_else b₁ b₂] at h
    exact L.isFamily.eq_imp i j t u h

/-- The moving link stays immersed. -/
lemma moveCurve_immersed (above : Bool) (i : Fin L.numComponents) (s t : ℝ) :
    curveVelocity thickenedModel (fun u => F.moveCurve above i (s, u)) t ≠ 0 := by
  have hfst : ∀ {j : Fin L.numComponents} {u : ℝ},
      (curveVelocity (𝓡 2) (fun v => (F.moveCurve above j (s, v)).1) u :
        EuclideanSpace ℝ (Fin 2)) ≠ 0 →
      curveVelocity thickenedModel (fun v => F.moveCurve above j (s, v)) u ≠ 0 := by
    intro j u h h0
    have hd : MDifferentiableAt 𝓘(ℝ) thickenedModel (fun v => F.moveCurve above j (s, v)) u :=
      (((F.contMDiff_moveCurve above j).comp
        (f := fun v : ℝ => ((s, v) : ℝ × ℝ)) (contDiff_const.prodMk contDiff_id).contMDiff) u
        ).mdifferentiableAt (n := ∞) (by simp)
    refine h ?_
    rw [curveVelocity] at h0 ⊢
    rw [show (fun v => (F.moveCurve above j (s, v)).1) =
      Prod.fst ∘ fun v => F.moveCurve above j (s, v) from rfl,
      mfderiv_comp u mdifferentiableAt_fst hd]
    exact (congrArg (mfderiv thickenedModel (𝓡 2) Prod.fst _) h0).trans (map_zero _)
  rcases F.cases i t with ⟨rfl, y, m, hy, rfl⟩ | ⟨rfl, y, m, hy, rfl⟩ | ⟨hA, hB⟩
  · refine hfst ?_
    rw [F.shadowVelocity_A above s hy]
    exact (map_ne_zero_iff _ (F.deriv₂_injective (mem_box (reach_mem s y) hy))).2
      (smul_ne_zero (inv_ne_zero F.rateA_ne) fun h => one_ne_zero (congrArg Prod.snd h))
  · refine hfst ?_
    rw [F.shadowVelocity_B above s hy]
    exact (map_ne_zero_iff _ (F.deriv₂_injective (mem_box ⟨zero_le_one, by norm_num⟩ hy))).2
      (smul_ne_zero (inv_ne_zero F.rateB_ne) fun h => one_ne_zero (congrArg Prod.snd h))
  · intro h0
    refine L.isFamily.velocity_ne_zero i t ?_
    rw [curveVelocity] at h0 ⊢
    rwa [(F.moveCurve_eventuallyEq hA hB s).mfderiv_eq] at h0

end FingerStrip

end SurfaceLink

end Canon
