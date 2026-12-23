import Canon.Skein.Surface.SimpleDiagram


noncomputable section

open Set unitInterval Topology

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)
local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "D²" => Metric.closedBall (0 : ℂ) 1

namespace PuncturedSphereLoop

theorem mk_eq_mk_iff_of_norm_lt {g : ℕ} {w u : D²} (hu : ‖(u : ℂ)‖ < 1) :
    (Quotient.mk _ w : ClosedSurface g) = Quotient.mk _ u ↔ w = u := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := Quotient.exact h
  change Canon.Skein.polygonCode g w = Canon.Skein.polygonCode g u at h'
  unfold Canon.Skein.polygonCode Canon.Skein.polygonEdgeCode at h'
  simp only [hu, ↓reduceIte] at h'
  split_ifs at h' with hw
  · exact Subtype.ext (Sum.inl_injective h')

theorem isOpenEmbedding_mk_ball (g : ℕ) :
    IsOpenEmbedding fun z : {z : D² // ‖(z : ℂ)‖ < 1} => (Quotient.mk _ z.1 : ClosedSurface g) := by
  have hB : IsOpen {z : D² | ‖(z : ℂ)‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  refine .of_continuous_injective_isOpenMap (continuous_quotient_mk'.comp continuous_subtype_val)
    (fun a b h => Subtype.ext ((mk_eq_mk_iff_of_norm_lt b.2).1 h)) fun U hU => ?_
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  convert hB.isOpenMap_subtype_val U hU using 1
  ext w
  constructor
  · rintro ⟨u, hu, hwu⟩
    exact ⟨u, hu, ((mk_eq_mk_iff_of_norm_lt u.2).1 hwu.symm).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩

def cellCentre (g : ℕ) : ClosedSurface g :=
  Quotient.mk _ ⟨0, Metric.mem_closedBall_self zero_le_one⟩

def cellVertex (g : ℕ) : ClosedSurface g :=
  Quotient.mk _ ⟨1, by rw [mem_closedBall_zero_iff, norm_one]⟩

open Classical in
def twoPunctures : Finset (ClosedSurface 0) := {cellCentre 0, cellVertex 0}

theorem mem_twoPunctures {x : ClosedSurface 0} :
    x ∈ twoPunctures ↔ x = cellCentre 0 ∨ x = cellVertex 0 := by
  classical
  rw [twoPunctures, Finset.mem_insert, Finset.mem_singleton]

theorem mk_eq_cellVertex {z : D²} (hz : ‖(z : ℂ)‖ = 1) :
    (Quotient.mk _ z : ClosedSurface 0) = cellVertex 0 := by
  apply Quotient.sound
  change Canon.Skein.polygonCode 0 _ = Canon.Skein.polygonCode 0 _
  unfold Canon.Skein.polygonCode Canon.Skein.polygonEdgeCode
  simp only [hz, norm_one, lt_self_iff_false, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul,
    Int.fract_zero]

theorem mk_notMem_twoPunctures {z : D²} (h0 : (z : ℂ) ≠ 0) (h1 : ‖(z : ℂ)‖ < 1) :
    (Quotient.mk _ z : ClosedSurface 0) ∉ twoPunctures := by
  rw [mem_twoPunctures]
  rintro (h | h)
  · exact h0 (congrArg Subtype.val
      ((mk_eq_mk_iff_of_norm_lt (u := ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
        (by rw [norm_zero]; exact zero_lt_one)).1 h))
  · have := congrArg (fun w : D² => ‖(w : ℂ)‖) ((mk_eq_mk_iff_of_norm_lt h1).1 h.symm)
    simp only [norm_one] at this
    linarith

theorem radial_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {θ θ' : Circle}
    (h : (a : ℂ) * θ = (b : ℂ) * θ') : a = b ∧ θ = θ' := by
  have hn := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
    abs_of_pos ha, abs_of_pos hb] at hn
  subst hn
  exact ⟨rfl, Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') h)⟩

theorem norm_collar (θ : Circle) (u : I) :
    ‖((1 / 4 + (u : ℝ) / 2 : ℝ) : ℂ) * (θ : ℂ)‖ = 1 / 4 + (u : ℝ) / 2 := by
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith [u.2.1])]

def punctureCollar : C(Circle × I, FiniteTypeSurface 0 twoPunctures) :=
  ⟨fun p => ⟨Quotient.mk _ ⟨((1 / 4 + (p.2 : ℝ) / 2 : ℝ) : ℂ) * (p.1 : ℂ),
      mem_closedBall_zero_iff.2 (by rw [norm_collar]; linarith [p.2.2.2])⟩,
    mk_notMem_twoPunctures (norm_pos_iff.1 (by rw [norm_collar]; linarith [p.2.2.1]))
      (by rw [norm_collar]; linarith [p.2.2.2])⟩,
    (continuous_quotient_mk'.comp (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _⟩

theorem punctureCollar_injective : Function.Injective punctureCollar := by
  rintro ⟨θ, u⟩ ⟨θ', u'⟩ h
  have h1 := (mk_eq_mk_iff_of_norm_lt (g := 0)
    (by rw [norm_collar]; linarith [u'.2.2])).1 (congrArg Subtype.val h)
  obtain ⟨h2, rfl⟩ := radial_inj (by linarith [u.2.1]) (by linarith [u'.2.1])
    (congrArg Subtype.val h1)
  obtain rfl : u = u' := Subtype.ext (by linarith)
  rfl

def punctureLoop : C(Circle, FiniteTypeSurface 0 twoPunctures) :=
  ⟨fun θ => punctureCollar (θ, ½), by fun_prop⟩

def cellCoord : ClosedSurface 0 → ℂ :=
  Quotient.lift (fun z : D² => ((1 - ‖(z : ℂ)‖ : ℝ) : ℂ) * (z : ℂ)) (by
    intro a b h
    change Canon.Skein.polygonCode 0 a = Canon.Skein.polygonCode 0 b at h
    unfold Canon.Skein.polygonCode Canon.Skein.polygonEdgeCode at h
    have ha1 := mem_closedBall_zero_iff.1 a.2
    have hb1 := mem_closedBall_zero_iff.1 b.2
    by_cases ha : ‖(a : ℂ)‖ < 1 <;> by_cases hb : ‖(b : ℂ)‖ < 1 <;>
      simp only [ha, hb, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, Int.fract_zero,
        reduceCtorEq, Sum.inl.injEq] at h
    · show ((1 - ‖(a : ℂ)‖ : ℝ) : ℂ) * (a : ℂ) = ((1 - ‖(b : ℂ)‖ : ℝ) : ℂ) * (b : ℂ)
      rw [h]
    · show ((1 - ‖(a : ℂ)‖ : ℝ) : ℂ) * (a : ℂ) = ((1 - ‖(b : ℂ)‖ : ℝ) : ℂ) * (b : ℂ)
      rw [show ‖(a : ℂ)‖ = 1 by linarith, show ‖(b : ℂ)‖ = 1 by linarith, sub_self,
        Complex.ofReal_zero, zero_mul, zero_mul])

theorem continuous_cellCoord : Continuous cellCoord :=
  Continuous.quotient_lift (by fun_prop) _

theorem cellCoord_ne_zero {x : ClosedSurface 0} (hx : x ∉ twoPunctures) : cellCoord x ≠ 0 := by
  induction x using Quotient.inductionOn with
  | _ z =>
    intro h
    rcases mul_eq_zero.1 (show ((1 - ‖(z : ℂ)‖ : ℝ) : ℂ) * (z : ℂ) = 0 from h) with h1 | h1
    · exact hx (mem_twoPunctures.2 (Or.inr (mk_eq_cellVertex
        (by linarith [Complex.ofReal_eq_zero.1 h1]))))
    · exact hx (mem_twoPunctures.2 (Or.inl (congrArg _ (Subtype.ext h1))))

def cellAngle : C(FiniteTypeSurface 0 twoPunctures, Circle) :=
  ⟨fun x => ⟨cellCoord x.1 / (‖cellCoord x.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (cellCoord_ne_zero x.2))])⟩,
    Continuous.subtype_mk ((continuous_cellCoord.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (continuous_cellCoord.comp continuous_subtype_val).norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (cellCoord_ne_zero x.2))) _⟩

theorem cellAngle_punctureCollar (θ : Circle) (u : I) :
    cellAngle (punctureCollar (θ, u)) = θ := by
  apply Circle.ext
  have hu0 := u.2.1
  have hu1 := u.2.2
  show ((1 - ‖((1 / 4 + (u : ℝ) / 2 : ℝ) : ℂ) * (θ : ℂ)‖ : ℝ) : ℂ) *
      (((1 / 4 + (u : ℝ) / 2 : ℝ) : ℂ) * (θ : ℂ)) /
      (‖((1 - ‖((1 / 4 + (u : ℝ) / 2 : ℝ) : ℂ) * (θ : ℂ)‖ : ℝ) : ℂ) *
        (((1 / 4 + (u : ℝ) / 2 : ℝ) : ℂ) * (θ : ℂ))‖ : ℂ) = θ
  rw [norm_collar, norm_mul, Complex.norm_real, norm_collar, Real.norm_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < 1 - (1 / 4 + (u : ℝ) / 2))]
  have h1 : ((1 - (1 / 4 + (u : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have h2 : ((1 / 4 + (u : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  rw [Complex.ofReal_mul, ← mul_assoc, mul_div_right_comm, div_self (mul_ne_zero h1 h2), one_mul]

theorem isEmbedding_punctureLoop : IsEmbedding punctureLoop :=
  Function.LeftInverse.isEmbedding (f := cellAngle) (fun θ => cellAngle_punctureCollar θ ½)
    cellAngle.continuous punctureLoop.continuous

theorem norm_half_lt (z : D²) : ‖(z : ℂ) / 2‖ < 1 := by
  rw [norm_div, Complex.norm_two]
  linarith [mem_closedBall_zero_iff.1 z.2]

def punctureDisc (z : D²) : ClosedSurface 0 :=
  Quotient.mk _ ⟨(z : ℂ) / 2, mem_closedBall_zero_iff.2 (norm_half_lt z).le⟩

theorem isEmbedding_punctureDisc : IsEmbedding punctureDisc := by
  let h : D² → {z : D² // ‖(z : ℂ)‖ < 1} :=
    fun z => ⟨⟨(z : ℂ) / 2, mem_closedBall_zero_iff.2 (norm_half_lt z).le⟩, norm_half_lt z⟩
  have hh : IsEmbedding h := by
    refine IsEmbedding.of_comp (by fun_prop) (continuous_subtype_val.comp continuous_subtype_val)
      ?_
    convert (Homeomorph.mulLeft₀ (1 / 2 : ℂ) (by norm_num)).isEmbedding.comp
      IsEmbedding.subtypeVal using 1
    funext z
    simp only [Function.comp_apply, h, Homeomorph.coe_mulLeft₀]
    ring
  exact (isOpenEmbedding_mk_ball 0).isEmbedding.comp hh

theorem punctureDisc_image_boundary :
    punctureDisc '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' range punctureLoop := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨(⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩ : Circle), rfl⟩, ?_⟩
    exact congrArg (Quotient.mk _) (Subtype.ext (by
      show ((1 / 4 + (1 / 2 : ℝ) / 2 : ℝ) : ℂ) * (z : ℂ) = (z : ℂ) / 2
      push_cast; ring))
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    refine ⟨⟨(θ : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe θ).le⟩,
      show ‖(θ : ℂ)‖ = 1 from Circle.norm_coe θ, ?_⟩
    exact congrArg (Quotient.mk _) (Subtype.ext (by
      show (θ : ℂ) / 2 = ((1 / 4 + (1 / 2 : ℝ) / 2 : ℝ) : ℂ) * (θ : ℂ)
      push_cast; ring))

theorem mem_range_punctureDisc_iff :
    ∀ w ∈ twoPunctures, w ∈ range punctureDisc ↔ w = cellCentre 0 := by
  intro w hw
  constructor
  · rintro ⟨z, rfl⟩
    rcases mem_twoPunctures.1 hw with hv | hv
    · exact hv
    · have := congrArg (fun w : D² => ‖(w : ℂ)‖)
        ((mk_eq_mk_iff_of_norm_lt (norm_half_lt z)).1 hv.symm)
      simp only [norm_one] at this
      linarith [norm_half_lt z]
  · rintro rfl
    exact ⟨0, congrArg (Quotient.mk _) (Subtype.ext (zero_div (2 : ℂ)))⟩

def punctureKnot : FramedLink (FiniteTypeSurface 0 twoPunctures × 𝕀) where
  ι := Unit
  toFun _ := ⟨fun x => (punctureCollar (x.1, x.2.2), ⟨(x.2.1 : ℝ) - 1 / 2, by
    constructor <;> linarith [x.2.1.2.1, x.2.1.2.2]⟩), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (@punctureCollar_injective (θ, u) (θ', u') h₁)
    obtain rfl : s = s' :=
      Subtype.ext (by have := congrArg Subtype.val h₂; dsimp only at this; linarith)
    rfl

theorem card_punctureKnot : Fintype.card punctureKnot.ι = 1 :=
  Fintype.card_eq_one_iff.2 ⟨(), fun _ => rfl⟩

theorem isVertical_punctureKnot : SurfaceFramedLink.IsVertical punctureKnot :=
  fun _ _ _ => rfl

theorem level_punctureKnot (k : punctureKnot.ι) (θ : Circle) :
    ((punctureKnot.toFun k (θ, ½, ½)).2 : ℝ) = 0 := by
  show (1 / 2 : ℝ) - 1 / 2 = 0
  norm_num

theorem range_core_punctureKnot (k : punctureKnot.ι) :
    range (SurfaceFramedLink.core punctureKnot k) = range punctureLoop :=
  rfl

end PuncturedSphereLoop
