import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Canon.Other.Proofs.Manifold.Isotopy
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Extending homeomorphisms of the torus over the solid torus

A homeomorphism of the boundary torus which preserves the meridian circle extends over the solid
torus: it is lifted to the cylinder cut open along that circle, completed by two discs and
extended along rays to the cylinder. A homeomorphism isotopic to the identity extends as well,
through a collar of the boundary.
-/

noncomputable section

open Set Metric Topology Real
open scoped unitInterval

namespace Canon

namespace SolidTorus

open Manifold.CollaredDisc (direction coe_direction)

variable {β : Torus ≃ₜ Torus}

/-- The restriction to the meridian circle of a homeomorphism of the torus preserving it. -/
def meridianRestriction (β : Torus ≃ₜ Torus) (hβ : ∀ p, (β p).1 = 1 ↔ p.1 = 1) :
    Circle ≃ₜ Circle where
  toFun θ := (β (1, θ)).2
  invFun θ := (β.symm (1, θ)).2
  left_inv θ := by
    have h : ((1 : Circle), (β (1, θ)).2) = β (1, θ) := Prod.ext ((hβ (1, θ)).2 rfl).symm rfl
    simp only [h, β.symm_apply_apply]
  right_inv θ := by
    have h₁ : (β.symm (1, θ)).1 = 1 := (hβ _).1 (by rw [β.apply_symm_apply])
    have h : ((1 : Circle), (β.symm (1, θ)).2) = β.symm (1, θ) := Prod.ext h₁.symm rfl
    simp only [h, β.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma circle_exp_eq_one_imp {s : ℝ} (h : Circle.exp (2 * π * s) = 1) : ∃ m : ℤ, s = m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  exact ⟨m, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)⟩

lemma circle_exp_two_pi_mul_inj {ε x y : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : Circle.exp (ε * (2 * π) * x) = Circle.exp (ε * (2 * π) * y)) (hxy : |x - y| < 1) :
    x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hm' : ε * (x - y) = m := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)
  have : |(m : ℝ)| < 1 := by
    rw [← hm', abs_mul]
    rcases hε with rfl | rfl <;> simpa using hxy
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hm0] at hm'
  rcases hε with rfl | rfl <;> simp at hm' <;> linarith

lemma exists_circle_exp_eq (z : Circle) : ∃ s ∈ Ico (0 : ℝ) 1, Circle.exp (2 * π * s) = z := by
  refine ⟨Int.fract (Complex.arg z / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  rw [Int.fract, mul_sub, Circle.exp_sub, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0),
    Circle.exp_arg, show 2 * π * (⌊Complex.arg z / (2 * π)⌋ : ℤ) =
      (⌊Complex.arg z / (2 * π)⌋ : ℤ) * (2 * π) by ring, Circle.exp_int_mul_two_pi, div_one]

/-- A homeomorphism of the torus preserving the meridian circle moves the longitude angle
monotonically from one side of the cut to the other: it has a lift with values in `[0, 1]`,
counted in the positive or negative direction. -/
theorem exists_angle_lift (hβ : ∀ p, (β p).1 = 1 ↔ p.1 = 1) :
    ∃ (ε : ℝ) (a : C(ℝ × Circle, ℝ)), (ε = 1 ∨ ε = -1) ∧ (∀ θ, a (0, θ) = 0) ∧
      (∀ θ, a (1, θ) = 1) ∧ (∀ s θ, s ∈ Ioo (0 : ℝ) 1 → a (s, θ) ∈ Ioo (0 : ℝ) 1) ∧
      ∀ s θ, s ∈ Icc (0 : ℝ) 1 →
        Circle.exp (ε * (2 * π) * a (s, θ)) = (β (Circle.exp (2 * π * s), θ)).1 := by
  let H : C(I × Circle, Circle) :=
    ⟨fun p => (β (Circle.exp (2 * π * p.1), p.2)).1, by fun_prop⟩
  have H0 : ∀ θ, H (0, θ) = Circle.exp (ContinuousMap.const Circle (0 : ℝ) θ) := fun θ => by
    simp [H, (hβ (1, θ)).2 rfl]
  let G := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const Circle (0 : ℝ)) H0
  let L : C(ℝ × Circle, ℝ) :=
    ⟨fun p => G (projIcc 0 1 zero_le_one p.1, p.2),
      G.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)⟩
  have key : ∀ s θ, s ∈ Icc (0 : ℝ) 1 →
      Circle.exp (L (s, θ)) = (β (Circle.exp (2 * π * s), θ)).1 := by
    intro s θ hs
    simp only [L, ContinuousMap.coe_mk, projIcc_of_mem _ hs]
    exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ H0) (⟨s, hs⟩, θ)
  have hL0 : ∀ θ, L (0, θ) = 0 := fun θ => by
    simp only [L, ContinuousMap.coe_mk, projIcc_left]
    exact Circle.isCoveringMap_exp.liftHomotopy_zero H _ H0 θ
  have hne : ∀ s θ, s ∈ Ioo (0 : ℝ) 1 → ∀ n : ℤ, L (s, θ) ≠ n * (2 * π) := by
    intro s θ hs n hn
    have := key s θ (Ioo_subset_Icc_self hs)
    rw [hn, Circle.exp_int_mul_two_pi] at this
    obtain ⟨m, rfl⟩ := circle_exp_eq_one_imp ((hβ _).1 this.symm)
    have h0 : (0 : ℤ) < m := by exact_mod_cast hs.1
    have h1 : m < 1 := by exact_mod_cast hs.2
    omega
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨ε, hε, hsign⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ θ, 0 < ε * L (1 / 2, θ) := by
    have h0 : ∀ θ, L (1 / 2, θ) ≠ 0 := fun θ => by simpa using hne _ θ half 0
    by_cases hp : ∀ θ, 0 < L (1 / 2, θ)
    · exact ⟨1, Or.inl rfl, fun θ => by simpa using hp θ⟩
    refine ⟨-1, Or.inr rfl, fun θ => ?_⟩
    obtain ⟨θ₀, hθ₀⟩ := not_forall.1 hp
    by_contra hθ
    have hpos : 0 < L (1 / 2, θ) := by
      rcases lt_or_gt_of_ne (h0 θ) with h | h
      · exact absurd (by linarith) hθ
      · exact h
    obtain ⟨θ₁, hθ₁⟩ := intermediate_value_univ θ₀ θ (f := fun θ => L (1 / 2, θ)) (by fun_prop)
      ⟨not_lt.1 hθ₀, hpos.le⟩
    exact h0 θ₁ hθ₁
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let a : C(ℝ × Circle, ℝ) := ⟨fun p => ε * L p / (2 * π), by fun_prop⟩
  have hLa : ∀ p, L p = ε * (2 * π) * a p := fun p => by
    show L p = ε * (2 * π) * (ε * L p / (2 * π))
    rw [show ε * (2 * π) * (ε * L p / (2 * π)) = ε * ε * (2 * π / (2 * π)) * L p by ring,
      hεε, div_self (by positivity)]
    ring
  have ha0 : ∀ θ, a (0, θ) = 0 := fun θ => by simp [a, hL0]
  have hnot : ∀ s θ, s ∈ Ioo (0 : ℝ) 1 → ∀ n : ℤ, a (s, θ) ≠ n := by
    intro s θ hs n hn
    rcases hε with rfl | rfl
    · exact hne s θ hs n (by rw [hLa, hn]; ring)
    · exact hne s θ hs (-n) (by rw [hLa, hn]; push_cast; ring)
  have hpos : ∀ s θ, s ∈ Ioo (0 : ℝ) 1 → 0 < a (s, θ) := by
    intro s θ hs
    by_contra h
    have hh : 0 < a (1 / 2, θ) := div_pos (hsign θ) (by positivity)
    obtain ⟨t, ht, h0⟩ := intermediate_value_uIcc (a := s) (b := 1 / 2)
      (f := fun s => a (s, θ)) (by fun_prop)
      (show (0 : ℝ) ∈ uIcc (a (s, θ)) (a (1 / 2, θ)) from mem_uIcc.2 (Or.inl ⟨not_lt.1 h, hh.le⟩))
    exact hnot t θ (ordConnected_Ioo.uIcc_subset hs half ht) 0 (by simpa using h0)
  have hlt : ∀ s θ, s ∈ Ioo (0 : ℝ) 1 → a (s, θ) < 1 := by
    intro s θ hs
    by_contra h
    obtain ⟨t, ht, h1⟩ := intermediate_value_Icc hs.1.le (f := fun s => a (s, θ)) (by fun_prop)
      (show (1 : ℝ) ∈ Icc (a (0, θ)) (a (s, θ)) from ⟨by rw [ha0]; norm_num, not_lt.1 h⟩)
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [ha0] at h1
    · exact hnot t θ ⟨ht0, ht.2.trans_lt hs.2⟩ 1 (by simpa using h1)
  have hmem : ∀ s θ, s ∈ Icc (0 : ℝ) 1 → a (s, θ) ∈ Icc (0 : ℝ) 1 := by
    intro s θ hs
    have hc : IsClosed {s : ℝ | a (s, θ) ∈ Icc (0 : ℝ) 1} := isClosed_Icc.preimage (by fun_prop)
    refine hc.closure_subset_iff.2 (fun t ht => ?_)
      (by rwa [closure_Ioo zero_ne_one] : s ∈ closure (Ioo (0 : ℝ) 1))
    exact ⟨(hpos t θ ht).le, (hlt t θ ht).le⟩
  have htop : ∀ θ, a (1, θ) = 0 ∨ a (1, θ) = 1 := by
    intro θ
    have h := key 1 θ (right_mem_Icc.2 zero_le_one)
    rw [mul_one, Circle.exp_two_pi, (hβ (1, θ)).2 rfl, hLa] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have hm' : ε * a (1, θ) = m := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)
    obtain ⟨n, hn⟩ : ∃ n : ℤ, a (1, θ) = n := by
      rcases hε with rfl | rfl
      · exact ⟨m, by linarith⟩
      · exact ⟨-m, by push_cast; linarith⟩
    have hI := hmem 1 θ (right_mem_Icc.2 zero_le_one)
    rw [hn] at hI ⊢
    have h0 : 0 ≤ n := by exact_mod_cast hI.1
    have h1 : n ≤ 1 := by exact_mod_cast hI.2
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
  have hone : ∀ θ, a (1, θ) = 1 := by
    by_contra hne1
    obtain ⟨θ₀, hθ₀⟩ := not_forall.1 hne1
    have hall : ∀ θ, a (1, θ) = 0 := by
      intro θ
      refine (htop θ).resolve_right fun h1 => ?_
      obtain ⟨θ₁, hθ₁⟩ := intermediate_value_univ θ₀ θ (f := fun θ => a (1, θ)) (by fun_prop)
        (show (1 / 2 : ℝ) ∈ Icc (a (1, θ₀)) (a (1, θ)) by
          rw [(htop θ₀).resolve_right hθ₀, h1]; constructor <;> norm_num)
      rcases htop θ₁ with h | h <;> simp only [h] at hθ₁ <;> norm_num at hθ₁
    obtain ⟨p₀, hp₀, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set Circle))
      ⟨(0, 1), left_mem_Icc.2 zero_le_one, trivial⟩ a.continuous.continuousOn
    have hM : a p₀ < 1 := by
      obtain ⟨s₀, θ₁⟩ := p₀
      obtain ⟨⟨h0, h1⟩, -⟩ := hp₀
      rcases h0.eq_or_lt with rfl | h0
      · simp [ha0]
      rcases h1.eq_or_lt with rfl | h1
      · simp [hall]
      exact hlt s₀ θ₁ ⟨h0, h1⟩
    set v : ℝ := (a p₀ + 1) / 2 with hv
    set p := β.symm (Circle.exp (ε * (2 * π) * v), 1) with hp
    obtain ⟨s, hs, hsp⟩ := exists_circle_exp_eq p.1
    have hsI : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have h := key s p.2 hsI
    rw [hsp, Prod.mk.eta, hp, β.apply_symm_apply, hLa] at h
    have h0 := hmem s p.2 hsI
    have hle : a (s, p.2) ≤ a p₀ := hmax ⟨hsI, trivial⟩
    have := circle_exp_two_pi_mul_inj hε h (abs_lt.2 ⟨by linarith [h0.1], by
      linarith [hmem p₀.1 p₀.2 hp₀.1 |>.1, h0.2]⟩)
    linarith
  exact ⟨ε, a, hε, ha0, hone, fun s θ hs => ⟨hpos s θ hs, hlt s θ hs⟩,
    fun s θ hs => by rw [← hLa]; exact key s θ hs⟩

section Meridian

variable (hβ : ∀ p, (β p).1 = 1 ↔ p.1 = 1)

/-- The unit circle as the unit sphere of `ℂ`. -/
def circleSphere : Circle ≃ₜ sphere (0 : ℂ) 1 where
  toFun z := ⟨z, mem_sphere_zero_iff_norm.2 z.norm_coe⟩
  invFun z := ⟨z, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The radial extension to the plane of the restriction to the meridian circle. -/
def discExtension : ℂ ≃ₜ ℂ :=
  radialHomeomorph (circleSphere.symm.trans ((meridianRestriction β hβ).trans circleSphere))

lemma discExtension_coe (θ : Circle) : discExtension hβ θ = (β (1, θ)).2 :=
  radialHomeomorph_coe _ (circleSphere θ)

lemma direction_coe (θ : Circle) : direction θ = θ :=
  Circle.ext (by simp [coe_direction θ.coe_ne_zero, Circle.norm_coe])

lemma norm_smul_direction (w : ℂ) : ‖w‖ • (direction w : ℂ) = w := by
  rcases eq_or_ne w 0 with rfl | h
  · simp
  · rw [coe_direction h, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]

lemma continuousOn_direction : ContinuousOn direction {w | w ≠ 0} :=
  Manifold.CollaredDisc.contMDiffOn_direction.continuousOn

variable (ε : ℝ) (a : C(ℝ × Circle, ℝ))

/-- The map of the boundary of the cylinder `[-1, 1] × D²` that covers `β`: the two caps go
radially, the side by the angle lift `a`. -/
def cutMap (x : ℝ × ℂ) : ℝ × ℂ :=
  if |x.1| = 1 then (ε * x.1, discExtension hβ x.2) else
    (ε * (2 * a ((x.1 + 1) / 2, direction x.2) - 1),
      (β (Circle.exp (π * (x.1 + 1)), direction x.2)).2)

/-- The covering map `(t, z) ↦ (exp (iπ (t + 1)), z)` of the cut solid torus onto the solid
torus. -/
def uncut (x : closedBall (0 : ℝ × ℂ) 1) : SolidTorus :=
  (Circle.exp (π * (x.1.1 + 1)), ⟨x.1.2, mem_closedBall_zero_iff.2
    ((norm_snd_le x.1).trans (mem_closedBall_zero_iff.1 x.2))⟩)

lemma continuous_uncut : Continuous uncut := by
  unfold uncut; fun_prop

lemma abs_fst_le (x : closedBall (0 : ℝ × ℂ) 1) : |x.1.1| ≤ 1 :=
  (norm_fst_le x.1).trans (mem_closedBall_zero_iff.1 x.2)

lemma mem_cylinder {t : ℝ} {z : ℂ} (ht : |t| ≤ 1) (hz : ‖z‖ ≤ 1) :
    (t, z) ∈ closedBall (0 : ℝ × ℂ) 1 :=
  mem_closedBall_zero_iff.2 (max_le ht hz)

lemma surjective_uncut : Function.Surjective uncut := fun p => by
  obtain ⟨s, hs, hp⟩ := exists_circle_exp_eq p.1
  refine ⟨⟨(2 * s - 1, p.2), mem_cylinder (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (mem_closedBall_zero_iff.1 p.2.2)⟩, Prod.ext ?_ rfl⟩
  show Circle.exp (π * (2 * s - 1 + 1)) = p.1
  rw [show π * (2 * s - 1 + 1) = 2 * π * s by ring, hp]

lemma uncut_eq_iff {x y : closedBall (0 : ℝ × ℂ) 1} : uncut x = uncut y ↔
    x.1.2 = y.1.2 ∧ (x.1.1 = y.1.1 ∨ |x.1.1| = 1 ∧ |y.1.1| = 1) := by
  have hx := abs_le.1 (abs_fst_le x)
  have hy := abs_le.1 (abs_fst_le y)
  simp only [uncut, Prod.mk.injEq, Subtype.mk.injEq]
  rw [and_comm]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hm' : x.1.1 - y.1.1 = 2 * m := mul_left_cancel₀ pi_ne_zero (by linarith)
    rcases eq_or_ne m 0 with rfl | hm0
    · exact Or.inl (by simp at hm'; linarith)
    refine Or.inr ?_
    rcases Int.lt_or_lt_of_ne hm0 with h | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      constructor <;> rw [abs_eq zero_le_one]
      · right; linarith
      · left; linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      constructor <;> rw [abs_eq zero_le_one]
      · left; linarith
      · right; linarith
  · rcases h with h | ⟨h1, h2⟩
    · rw [h]
    · have he : ∀ t : ℝ, |t| = 1 → Circle.exp (π * (t + 1)) = 1 := fun t ht => by
        rcases (abs_eq zero_le_one).1 ht with rfl | rfl
        · rw [show π * (1 + 1) = 2 * π by ring, Circle.exp_two_pi]
        · simp
      rw [he _ h1, he _ h2]

/-- A homeomorphism of the boundary torus which preserves the meridian circle extends over the
solid torus by a homeomorphism which preserves the core. -/
theorem exists_extension_of_meridian_core (hβ : ∀ p, (β p).1 = 1 ↔ p.1 = 1) :
    ∃ B : SolidTorus ≃ₜ SolidTorus, (∀ p, B (boundaryMap p) = boundaryMap (β p)) ∧
      B '' range core = range core := by
  obtain ⟨ε, a, hε, ha0, ha1, hin, hkey⟩ := exists_angle_lift hβ
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : ∀ t, |ε * t| = |t| := fun t => by rcases hε with rfl | rfl <;> simp
  set Φ := cutMap hβ ε a
  have hcap : ∀ x : ℝ × ℂ, |x.1| = 1 → Φ x = (ε * x.1, discExtension hβ x.2) := fun x hx =>
    if_pos hx
  have hside : ∀ (t : ℝ) (θ : Circle), |t| ≤ 1 → Φ (t, θ) =
      (ε * (2 * a ((t + 1) / 2, θ) - 1), ((β (Circle.exp (π * (t + 1)), θ)).2 : ℂ)) := by
    intro t θ ht
    rcases ht.eq_or_lt with h | h
    · rw [hcap _ h, discExtension_coe]
      rcases (abs_eq zero_le_one).1 h with rfl | rfl
      · norm_num [ha1]
        rw [show π * 2 = 2 * π by ring, Circle.exp_two_pi]
      · norm_num [ha0]
    · simp [Φ, cutMap, if_neg h.ne, direction_coe]
  have hlt : ∀ t θ, |t| < 1 → |ε * (2 * a ((t + 1) / 2, θ) - 1)| < 1 := fun t θ ht => by
    have h := hin ((t + 1) / 2) θ ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
    rw [hεabs, abs_lt]
    constructor <;> linarith [h.1, h.2]
  have hsph : ∀ x : sphere (0 : ℝ × ℂ) 1, |x.1.1| = 1 ∨ |x.1.1| < 1 ∧ ∃ θ : Circle, x.1.2 = θ := by
    intro x
    have hx : max |x.1.1| ‖x.1.2‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rcases (le_max_left _ _).trans hx.le |>.eq_or_lt with h | h
    · exact Or.inl h
    · have h2 : ‖x.1.2‖ = 1 := by
        rcases max_choice |x.1.1| ‖x.1.2‖ with e | e <;> rw [e] at hx
        · exact absurd hx h.ne
        · exact hx
      exact Or.inr ⟨h, ⟨x.1.2, mem_sphere_zero_iff_norm.2 h2⟩, rfl⟩
  have hmem : ∀ x : sphere (0 : ℝ × ℂ) 1, Φ x ∈ sphere (0 : ℝ × ℂ) 1 := by
    intro x
    refine mem_sphere_zero_iff_norm.2 ?_
    show max |(Φ x).1| ‖(Φ x).2‖ = 1
    rcases hsph x with h | ⟨h, θ, hθ⟩
    · rw [hcap _ h, hεabs, h]
      refine max_eq_left ?_
      rw [discExtension, norm_radialHomeomorph]
      exact (norm_snd_le _).trans (mem_sphere_zero_iff_norm.1 x.2).le
    · rw [show (x : ℝ × ℂ) = (x.1.1, (θ : ℂ)) from Prod.ext rfl hθ, hside _ _ h.le,
        Circle.norm_coe]
      exact max_eq_right (hlt _ _ h).le
  let φ : sphere (0 : ℝ × ℂ) 1 → sphere (0 : ℝ × ℂ) 1 := fun x => ⟨Φ x, hmem x⟩
  have hcont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    let A : Set (sphere (0 : ℝ × ℂ) 1) := {x | |x.1.1| = 1}
    let C : Set (sphere (0 : ℝ × ℂ) 1) := {x | ‖x.1.2‖ = 1}
    have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
    have hC : IsClosed C := isClosed_eq (by fun_prop) continuous_const
    have hAC : A ∪ C = univ := eq_univ_of_forall fun x => by
      rcases hsph x with h | ⟨-, θ, hθ⟩
      · exact Or.inl h
      · exact Or.inr (show ‖x.1.2‖ = 1 by rw [hθ, Circle.norm_coe])
    rw [← continuousOn_univ, ← hAC]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hC
    · refine (Continuous.continuousOn ?_).congr fun x hx => hcap _ hx
      fun_prop
    · have hd : ContinuousOn (fun x : sphere (0 : ℝ × ℂ) 1 => direction x.1.2) C :=
        continuousOn_direction.comp (by fun_prop) fun x hx h => by
          simp [C, h] at hx
      refine ContinuousOn.congr (f := fun x => (ε * (2 * a ((x.1.1 + 1) / 2, direction x.1.2) - 1),
        ((β (Circle.exp (π * (x.1.1 + 1)), direction x.1.2)).2 : ℂ))) ?_ fun x hx => ?_
      · fun_prop
      · obtain ⟨θ, hθ⟩ : ∃ θ : Circle, x.1.2 = θ := ⟨⟨x.1.2, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
        have hx1 : |x.1.1| ≤ 1 := (norm_fst_le x.1).trans (mem_sphere_zero_iff_norm.1 x.2).le
        show Φ x = _
        rw [show (x : ℝ × ℂ) = (x.1.1, (θ : ℂ)) from Prod.ext rfl hθ, hside _ _ hx1]
        simp [hθ, direction_coe]
  have hinj : Function.Injective φ := by
    intro x y h
    have h' : Φ x = Φ y := congrArg Subtype.val h
    refine Subtype.ext ?_
    rcases hsph x with hx | ⟨hx, θ, hθ⟩ <;> rcases hsph y with hy | ⟨hy, η, hη⟩
    · rw [hcap _ hx, hcap _ hy] at h'
      refine Prod.ext ?_ ((discExtension hβ).injective (congrArg Prod.snd h'))
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hεε) (congrArg Prod.fst h')
    · rw [hcap _ hx, show (y : ℝ × ℂ) = (y.1.1, (η : ℂ)) from Prod.ext rfl hη,
        hside _ _ hy.le] at h'
      have := hlt _ η hy
      have e : ε * x.1.1 = ε * (2 * a ((y.1.1 + 1) / 2, η) - 1) := congrArg Prod.fst h'
      rw [← e, hεabs, hx] at this
      exact absurd this (lt_irrefl _)
    · rw [hcap _ hy, show (x : ℝ × ℂ) = (x.1.1, (θ : ℂ)) from Prod.ext rfl hθ,
        hside _ _ hx.le] at h'
      have := hlt _ θ hx
      have e : ε * (2 * a ((x.1.1 + 1) / 2, θ) - 1) = ε * y.1.1 := congrArg Prod.fst h'
      rw [e, hεabs, hy] at this
      exact absurd this (lt_irrefl _)
    · rw [show (y : ℝ × ℂ) = (y.1.1, (η : ℂ)) from Prod.ext rfl hη,
        show (x : ℝ × ℂ) = (x.1.1, (θ : ℂ)) from Prod.ext rfl hθ, hside _ _ hy.le,
        hside _ _ hx.le, Prod.mk.injEq] at h'
      have hxI := abs_lt.1 hx
      have hyI := abs_lt.1 hy
      have hs : (x.1.1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have ht : (y.1.1 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hv : a ((x.1.1 + 1) / 2, θ) = a ((y.1.1 + 1) / 2, η) := by
        have := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hεε) h'.1
        linarith
      have h1 := hkey _ θ hs
      rw [hv, hkey _ η ht] at h1
      have hq : β (Circle.exp (π * (x.1.1 + 1)), θ) = β (Circle.exp (π * (y.1.1 + 1)), η) := by
        refine Prod.ext ?_ (Subtype.ext h'.2)
        convert h1.symm using 5 <;> ring
      obtain ⟨hq1, hq2⟩ := Prod.mk.inj (β.injective hq)
      have := circle_exp_two_pi_mul_inj (x := (x.1.1 + 1) / 2) (y := (y.1.1 + 1) / 2) (Or.inl rfl)
        (by convert hq1 using 2 <;> ring) (abs_lt.2 ⟨by linarith, by linarith⟩)
      exact Prod.ext (by linarith) (by rw [hθ, hη, hq2])
  have hsurj : Function.Surjective φ := by
    intro y
    rcases hsph y with hy | ⟨hy, w, hw⟩
    · refine ⟨⟨(ε * y.1.1, (discExtension hβ).symm y.1.2), mem_sphere_zero_iff_norm.2 ?_⟩,
        Subtype.ext ?_⟩
      · show max |ε * y.1.1| ‖(discExtension hβ).symm y.1.2‖ = 1
        rw [hεabs, hy]
        refine max_eq_left ?_
        rw [← norm_radialHomeomorph _ ((discExtension hβ).symm y.1.2)]
        exact le_of_eq_of_le (congrArg norm ((discExtension hβ).apply_symm_apply _))
          ((norm_snd_le _).trans (mem_sphere_zero_iff_norm.1 y.2).le)
      · show Φ _ = _
        rw [hcap _ (by rw [hεabs]; exact hy), ← mul_assoc, hεε, one_mul,
          Homeomorph.apply_symm_apply]
    · set v : ℝ := (ε * y.1.1 + 1) / 2 with hv
      have hv' : v ∈ Ioo (0 : ℝ) 1 := by
        have := abs_lt.1 ((hεabs y.1.1).trans_lt hy)
        constructor <;> linarith
      obtain ⟨p, hp⟩ := β.surjective (Circle.exp (ε * (2 * π) * v), w)
      obtain ⟨s, hs, hsp⟩ := exists_circle_exp_eq p.1
      have h := hkey s p.2 (Ico_subset_Icc_self hs)
      rw [hsp, Prod.mk.eta, hp] at h
      have hs0 : s ≠ 0 := fun h0 => by
        rw [h0, ha0, mul_zero, Circle.exp_zero] at h
        have := circle_exp_two_pi_mul_inj (x := (0 : ℝ)) (y := v) hε (by simpa using h)
          (abs_lt.2 ⟨by linarith [hv'.2], by linarith [hv'.1]⟩)
        linarith [hv'.1]
      have hI := hin s p.2 ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
      have hav : a (s, p.2) = v := circle_exp_two_pi_mul_inj hε h
        (abs_lt.2 ⟨by linarith [hI.1, hv'.2], by linarith [hI.2, hv'.1]⟩)
      have ht : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨⟨(2 * s - 1, p.2), mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext ?_⟩
      · show max |2 * s - 1| ‖(p.2 : ℂ)‖ = 1
        rw [Circle.norm_coe]
        exact max_eq_right ht
      · show Φ _ = _
        rw [hside _ _ ht, show (2 * s - 1 + 1) / 2 = s by ring, hav,
          show π * (2 * s - 1 + 1) = 2 * π * s by ring, hsp, Prod.mk.eta, hp, hv]
        refine Prod.ext ?_ hw.symm
        rw [show ε * (2 * ((ε * y.1.1 + 1) / 2) - 1) = ε * ε * y.1.1 by ring, hεε, one_mul]
  let φ' := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩) hcont
  let G := radialHomeomorph φ'
  have hG : ∀ x : ℝ × ℂ, ‖x‖ = 1 → G x = Φ x := fun x hx =>
    radialHomeomorph_coe φ' ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
  have hGcap : ∀ x : closedBall (0 : ℝ × ℂ) 1, |x.1.1| = 1 →
      G x = (ε * x.1.1, discExtension hβ x.1.2) := fun x hx => by
    rw [hG, hcap _ hx]
    exact le_antisymm (mem_closedBall_zero_iff.1 x.2) (hx.ge.trans (norm_fst_le x.1))
  have hGlt : ∀ x : closedBall (0 : ℝ × ℂ) 1, |x.1.1| < 1 → |(G x).1| < 1 := fun x hx => by
    rcases (mem_closedBall_zero_iff.1 x.2).eq_or_lt with h | h
    · rcases hsph ⟨x, mem_sphere_zero_iff_norm.2 h⟩ with h1 | ⟨-, θ, hθ⟩
      · exact absurd h1 hx.ne
      · rw [hG _ h, show (x : ℝ × ℂ) = (x.1.1, (θ : ℂ)) from Prod.ext rfl hθ, hside _ _ hx.le]
        exact hlt _ _ hx
    · exact (norm_fst_le _).trans_lt ((norm_radialHomeomorph φ' _).trans_lt h)
  let g : closedBall (0 : ℝ × ℂ) 1 → closedBall (0 : ℝ × ℂ) 1 := fun x =>
    ⟨G x, mem_closedBall_zero_iff.2
      ((norm_radialHomeomorph φ' _).trans_le (mem_closedBall_zero_iff.1 x.2))⟩
  have hg : ∀ x y, uncut (g x) = uncut (g y) ↔ uncut x = uncut y := by
    have habs : ∀ x : closedBall (0 : ℝ × ℂ) 1, |(G x).1| = 1 ↔ |x.1.1| = 1 := fun x => by
      refine ⟨fun h => ?_, fun h => by rw [hGcap x h, hεabs, h]⟩
      rcases (abs_fst_le x).eq_or_lt with h' | h'
      · exact h'
      · exact absurd h (hGlt x h').ne
    intro x y
    rw [uncut_eq_iff, uncut_eq_iff]
    show (G x).2 = (G y).2 ∧ ((G x).1 = (G y).1 ∨ |(G x).1| = 1 ∧ |(G y).1| = 1) ↔ _
    rw [habs, habs]
    constructor
    · rintro ⟨h2, h1 | ⟨hx, hy⟩⟩
      · have := G.injective (Prod.ext h1 h2)
        exact ⟨congrArg Prod.snd this, Or.inl (congrArg Prod.fst this)⟩
      · rw [hGcap x hx, hGcap y hy] at h2
        exact ⟨(discExtension hβ).injective h2, Or.inr ⟨hx, hy⟩⟩
    · rintro ⟨h2, h1 | ⟨hx, hy⟩⟩
      · rw [show (x : ℝ × ℂ) = y from Prod.ext h1 h2]
        exact ⟨rfl, Or.inl rfl⟩
      · rw [hGcap x hx, hGcap y hy]
        exact ⟨congrArg (discExtension hβ) h2, Or.inr ⟨hx, hy⟩⟩
  have hgc : Continuous (uncut ∘ g) := continuous_uncut.comp
    ((G.continuous.comp continuous_subtype_val).subtype_mk _)
  have hq : IsQuotientMap uncut :=
    continuous_uncut.isClosedMap.isQuotientMap continuous_uncut surjective_uncut
  let B : SolidTorus → SolidTorus := fun p => uncut (g (Function.surjInv surjective_uncut p))
  have hB : ∀ x, B (uncut x) = uncut (g x) := fun x =>
    (hg _ _).2 (Function.surjInv_eq surjective_uncut _)
  have hBc : Continuous B := hq.continuous_iff.2 (by
    rw [show B ∘ uncut = uncut ∘ g from funext hB]
    exact hgc)
  have hBb : Function.Bijective B := by
    constructor
    · intro p p' h
      have := (hg _ _).1 h
      rwa [Function.surjInv_eq surjective_uncut, Function.surjInv_eq surjective_uncut] at this
    · intro p
      obtain ⟨y, rfl⟩ := surjective_uncut p
      refine ⟨uncut ⟨G.symm y, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
      · rw [← norm_radialHomeomorph φ' (G.symm y)]
        exact le_of_eq_of_le (congrArg norm (G.apply_symm_apply _))
          (mem_closedBall_zero_iff.1 y.2)
      · rw [hB]
        exact congrArg uncut (Subtype.ext (G.apply_symm_apply _))
  -- the axis of the cylinder goes to itself
  have haxis : ∀ t : ℝ, |t| ≤ 1 → G (t, (0 : ℂ)) = (ε * t, 0) := by
    intro t _
    have hd : discExtension hβ 0 = 0 :=
      norm_eq_zero.1 (by rw [discExtension, norm_radialHomeomorph, norm_zero])
    have hend : ∀ e : ℝ, |e| = 1 → G (e, (0 : ℂ)) = (ε * e, 0) := fun e he => by
      rw [hG _ (by simp [Prod.norm_def, Real.norm_eq_abs, he]), hcap _ he, hd]
    obtain ⟨c, hc, e, he, rfl⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∃ e : ℝ, |e| = 1 ∧ c * e = t := by
      rcases le_total 0 t with h | h
      · exact ⟨t, h, 1, abs_one, mul_one t⟩
      · exact ⟨-t, neg_nonneg.2 h, -1, by simp, by ring⟩
    have := radialMap_smul φ' hc ((e, 0) : ℝ × ℂ)
    rw [Prod.smul_mk, smul_zero, smul_eq_mul] at this
    show radialMap φ' (c * e, (0 : ℂ)) = _
    rw [this, show radialMap φ' ((e, 0) : ℝ × ℂ) = _ from hend e he, Prod.smul_mk, smul_zero,
      smul_eq_mul]
    exact Prod.ext (by ring) rfl
  have hcoreB : ∀ t : ℝ, |t| ≤ 1 → B (core (Circle.exp (π * (t + 1)))) =
      core (Circle.exp (π * (ε * t + 1))) := by
    intro t ht
    rw [show core (Circle.exp (π * (t + 1))) = uncut ⟨(t, 0), mem_cylinder ht (by simp)⟩ from rfl,
      hB]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show Circle.exp (π * ((G (t, (0 : ℂ))).1 + 1)) = _
      rw [haxis t ht]
      rfl
    · show (G (t, (0 : ℂ))).2 = 0
      rw [haxis t ht]
  have hang : ∀ z : Circle, ∃ t : ℝ, |t| ≤ 1 ∧ Circle.exp (π * (t + 1)) = z := fun z => by
    obtain ⟨s, hs, hz⟩ := exists_circle_exp_eq z
    exact ⟨2 * s - 1, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, by rw [← hz]; ring_nf⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective B hBb) hBc, fun p => ?_,
    Subset.antisymm ?_ ?_⟩
  rotate_left
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hang z
    exact ⟨_, (hcoreB t ht).symm⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hang z
    refine ⟨_, ⟨Circle.exp (π * (ε * t + 1)), rfl⟩, ?_⟩
    show B _ = _
    rw [hcoreB _ (by rwa [hεabs]), ← mul_assoc, hεε, one_mul]
  obtain ⟨s, hs, hp⟩ := exists_circle_exp_eq p.1
  have ht : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hx : boundaryMap p = uncut ⟨(2 * s - 1, p.2), mem_cylinder ht (p.2.norm_coe.le)⟩ := by
    refine Prod.ext ?_ rfl
    show p.1 = Circle.exp (π * (2 * s - 1 + 1))
    rw [show π * (2 * s - 1 + 1) = 2 * π * s by ring, hp]
  show B (boundaryMap p) = _
  rw [hx, hB]
  have hn : ‖((2 * s - 1, (p.2 : ℂ)) : ℝ × ℂ)‖ = 1 :=
    le_antisymm (max_le ht p.2.norm_coe.le) (le_max_of_le_right p.2.norm_coe.ge)
  have hGx := (hG _ hn).trans (hside _ _ ht)
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show Circle.exp (π * ((G (2 * s - 1, (p.2 : ℂ))).1 + 1)) = (β p).1
    rw [hGx, show (2 * s - 1 + 1) / 2 = s by ring]
    have h := hkey s p.2 (Ico_subset_Icc_self hs)
    rw [hp, Prod.mk.eta] at h
    rcases hε with rfl | rfl
    · rw [← h]
      congr 1
      ring
    · rw [← h, show π * (-1 * (2 * a (s, p.2) - 1) + 1) =
        -1 * (2 * π) * a (s, p.2) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · show (G (2 * s - 1, (p.2 : ℂ))).2 = ((β p).2 : ℂ)
    rw [hGx, show π * (2 * s - 1 + 1) = 2 * π * s by ring, hp, Prod.mk.eta]

/-- A homeomorphism of the boundary torus which preserves the meridian circle extends over the
solid torus. -/
theorem exists_extension_of_meridian (hβ : ∀ p, (β p).1 = 1 ↔ p.1 = 1) :
    ∃ B : SolidTorus ≃ₜ SolidTorus, ∀ p, B (boundaryMap p) = boundaryMap (β p) :=
  let ⟨B, hB, _⟩ := exists_extension_of_meridian_core hβ
  ⟨B, hB⟩

end Meridian

section Collar

/-- Below radius `1/2` the identity, above it the slice at time `2r - 1` of a family of maps of
the torus. -/
def collarMap (F : I × Torus → I × Torus) (p : SolidTorus) : SolidTorus :=
  if ‖(p.2 : ℂ)‖ ≤ 1 / 2 then p else
    ((F (projIcc 0 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 1), (p.1, direction p.2))).2.1,
      ⟨‖(p.2 : ℂ)‖ •
        ((F (projIcc 0 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 1), (p.1, direction p.2))).2.2 : ℂ),
      mem_closedBall_zero_iff.2 (by
        rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
        exact mem_closedBall_zero_iff.1 p.2.2)⟩)

lemma continuous_collarMap {F : I × Torus → I × Torus} (hF : Continuous F)
    (h0 : ∀ x, F (0, x) = (0, x)) : Continuous (collarMap F) := by
  let outer : SolidTorus → SolidTorus := fun p =>
    ((F (projIcc 0 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 1), (p.1, direction p.2))).2.1,
      ⟨‖(p.2 : ℂ)‖ •
        ((F (projIcc 0 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 1), (p.1, direction p.2))).2.2 : ℂ),
      mem_closedBall_zero_iff.2 (by
        rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
        exact mem_closedBall_zero_iff.1 p.2.2)⟩)
  let A : Set SolidTorus := {p | ‖(p.2 : ℂ)‖ ≤ 1 / 2}
  let C : Set SolidTorus := {p | 1 / 2 ≤ ‖(p.2 : ℂ)‖}
  have hA : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hC : IsClosed C := isClosed_le continuous_const (by fun_prop)
  have hAC : A ∪ C = univ := eq_univ_of_forall fun p => le_total ‖(p.2 : ℂ)‖ (1 / 2)
  rw [← continuousOn_univ, ← hAC]
  refine ContinuousOn.union_of_isClosed (continuousOn_id.congr fun p hp => if_pos hp) ?_ hA hC
  have hd : ContinuousOn (fun p : SolidTorus => direction p.2) C :=
    continuousOn_direction.comp (by fun_prop) fun p hp h => by
      simp only [C, mem_ofPred_eq, h, norm_zero] at hp
      norm_num at hp
  have hout : ContinuousOn outer C := by
    have hF' : ContinuousOn (fun p : SolidTorus =>
        F (projIcc 0 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 1), (p.1, direction p.2))) C :=
      hF.comp_continuousOn (ContinuousOn.prodMk (Continuous.continuousOn
        (continuous_projIcc.comp (by fun_prop))) (continuousOn_fst.prodMk hd))
    refine (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hF')).prodMk ?_
    rw [continuousOn_iff_continuous_domRestrict] at hF' ⊢
    exact ((continuous_subtype_val.comp (by fun_prop : Continuous fun p : C =>
      (p : SolidTorus).2)).norm.smul (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_snd.comp hF')))).subtype_mk _
  refine hout.congr fun p hp => ?_
  rcases (show 1 / 2 ≤ ‖(p.2 : ℂ)‖ from hp).eq_or_lt with h | h
  · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 1) = 0 := by
      rw [← h]; norm_num
    rw [collarMap, if_pos h.symm.le]
    simp only [outer, e, h0]
    exact Prod.ext rfl (Subtype.ext (norm_smul_direction _).symm)
  · exact if_neg (not_le.2 h)

lemma collarMap_collarMap {F G : I × Torus → I × Torus} (hGF : ∀ x, G (F x) = x)
    (hF : ∀ x, (F x).1 = x.1) (p : SolidTorus) : collarMap G (collarMap F p) = p := by
  by_cases hp : ‖(p.2 : ℂ)‖ ≤ 1 / 2
  · rw [collarMap.eq_1 F, if_pos hp, collarMap, if_pos hp]
  · set y := F (projIcc 0 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 1), (p.1, direction p.2)) with hy
    have hy1 : y.1 = projIcc 0 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 1) := hF _
    rw [collarMap.eq_1 F, if_neg hp]
    have hr : 0 < ‖(p.2 : ℂ)‖ := by linarith [not_le.1 hp]
    have hn : ‖‖(p.2 : ℂ)‖ • (y.2.2 : ℂ)‖ = ‖(p.2 : ℂ)‖ := by
      rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
    have hd : direction (‖(p.2 : ℂ)‖ • (y.2.2 : ℂ)) = y.2.2 := by
      refine Circle.ext ?_
      rw [coe_direction (smul_ne_zero hr.ne' y.2.2.coe_ne_zero), hn, inv_smul_smul₀ hr.ne']
    simp only [collarMap, ← hy]
    rw [if_neg (by rw [hn]; exact hp)]
    simp only [hn, hd, ← hy1]
    have key : G (y.1, y.2.1, y.2.2) =
        (projIcc 0 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 1), (p.1, direction p.2)) := hGF _
    simp only [key]
    exact Prod.ext rfl (Subtype.ext (norm_smul_direction _))

/-- A homeomorphism of the boundary torus isotopic to the identity extends over the solid
torus, fixing the core. -/
theorem exists_extension_of_areIsotopic_core {γ : Torus ≃ₜ Torus}
    (h : AreIsotopic (Homeomorph.refl Torus) γ) :
    ∃ Γ : SolidTorus ≃ₜ SolidTorus, (∀ p, Γ (boundaryMap p) = boundaryMap (γ p)) ∧
      ∀ z, Γ (core z) = core z := by
  obtain ⟨F, hF, h0, h1⟩ := h
  have hF' : ∀ x, (F.symm x).1 = x.1 := fun x => by
    conv_rhs => rw [← F.apply_symm_apply x, hF]
  have h0' : ∀ x, F.symm (0, x) = (0, x) := fun x => F.symm_apply_eq.2 (h0 x).symm
  refine ⟨{
    toFun := collarMap F
    invFun := collarMap F.symm
    left_inv := collarMap_collarMap F.symm_apply_apply hF
    right_inv := collarMap_collarMap F.apply_symm_apply hF'
    continuous_toFun := continuous_collarMap F.continuous h0
    continuous_invFun := continuous_collarMap F.symm.continuous h0' }, fun p => ?_,
      fun z => if_pos (by simp [core])⟩
  have e : projIcc (0 : ℝ) 1 zero_le_one (2 * ‖(p.2 : ℂ)‖ - 1) = 1 := by
    rw [Circle.norm_coe]; norm_num
  show collarMap F (boundaryMap p) = _
  rw [collarMap, if_neg (by simp [boundaryMap, Circle.norm_coe]; norm_num)]
  simp only [boundaryMap, e, direction_coe, h1]
  exact Prod.ext rfl (Subtype.ext (by simp [Circle.norm_coe]))

/-- A homeomorphism of the boundary torus isotopic to the identity extends over the solid
torus. -/
theorem exists_extension_of_areIsotopic {γ : Torus ≃ₜ Torus}
    (h : AreIsotopic (Homeomorph.refl Torus) γ) :
    ∃ Γ : SolidTorus ≃ₜ SolidTorus, ∀ p, Γ (boundaryMap p) = boundaryMap (γ p) :=
  let ⟨Γ, hΓ, _⟩ := exists_extension_of_areIsotopic_core h
  ⟨Γ, hΓ⟩

end Collar

end SolidTorus

end Canon

end
