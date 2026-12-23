/-
The arcs of the plane model of a slide.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.SlideModel

/-!
# The arcs of a slide

Off its two rays the arc of a slide lies on the rim of a square, and near such a point it is that
rim.

## Main results

* `Manifold3.Hyperbolisation.mem_slideArc_of_sphere`, `Manifold3.Hyperbolisation.slideArc_zero_cases`.
* `Manifold3.Hyperbolisation.slideArc_cases`.
-/

open Set Function Topology Filter Metric

namespace Manifold3.Hyperbolisation

variable {sa sb s r T t w τ σ : ℝ} {x : Fin 2 → ℝ}

/-- The points of an arc are those of its two halves. -/
theorem mem_slideArc : x ∈ slideArc sa sb r T t w ↔ ∃ σ s : ℝ,
    (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) ∧ x ∈ slideHalf s r T t w σ := by
  refine ⟨fun h => h.elim (fun h => ⟨_, _, .inl ⟨rfl, rfl⟩, h⟩)
    fun h => ⟨_, _, .inr ⟨rfl, rfl⟩, h⟩, ?_⟩
  rintro ⟨σ, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩
  exacts [.inl h, .inr h]

/-- The two signs. -/
theorem sign_eq (hp : σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) : σ = 1 ∨ σ = -1 :=
  hp.elim (fun h => .inr h.1) fun h => .inl h.1

/-- A sign turning a coordinate into its absolute value, with its slope. -/
theorem exists_sign (sa sb u : ℝ) :
    ∃ σ s : ℝ, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) ∧ σ * u = |u| := by
  rcases le_total 0 u with h | h
  · exact ⟨1, sb, .inr ⟨rfl, rfl⟩, by rw [one_mul, abs_of_nonneg h]⟩
  · exact ⟨-1, sa, .inl ⟨rfl, rfl⟩, by rw [neg_one_mul, abs_of_nonpos h]⟩

/-- The norm of a point of the plane from its coordinates. -/
theorem norm_eq_of_abs {ρ : ℝ} (h0 : |x 0| ≤ ρ) (h1 : |x 1| ≤ ρ) (h : |x 0| = ρ ∨ |x 1| = ρ) :
    ‖x‖ = ρ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans h0)).2
    (Fin.forall_fin_two.2 ⟨h0, h1⟩)) ?_
  rcases h with h | h <;> rw [← h]
  exacts [norm_le_pi_norm x 0, norm_le_pi_norm x 1]

/-- The norm of a point of a ray. -/
theorem norm_of_ray (hσ : σ = 1 ∨ σ = -1) (hτ : 0 ≤ τ) (hr : 0 ≤ r) (hs : |s * τ| ≤ r)
    (h0 : x 0 = s * τ) (h1 : σ * x 1 = r + τ) : ‖x‖ = r + τ := by
  have hx1 : |x 1| = r + τ := by
    rw [show |x 1| = |σ * x 1| by rcases hσ with rfl | rfl <;> simp, h1,
      abs_of_nonneg (by linarith)]
  exact norm_eq_of_abs (by rw [h0]; linarith) hx1.le (.inr hx1)

/-- Before the slide the arc contains the right half of the rim of the square. -/
theorem mem_slideArc_of_sphere (hT : 0 ≤ T) (hr : 0 < r) (hx : ‖x‖ = r) (h0 : 0 ≤ x 0) :
    x ∈ slideArc sa sb r T 0 1 := by
  have hle : ∀ i, |x i| ≤ r := fun i => hx ▸ norm_le_pi_norm x i
  obtain ⟨σ, s, hp, hσx⟩ := exists_sign sa sb (x 1)
  refine mem_slideArc.2 ⟨σ, s, hp, (mem_slideHalf (sign_eq hp) hT (by linarith)).2 ?_⟩
  rw [add_zero, mul_zero, one_mul]
  rcases (hle 1).eq_or_lt with e | e
  · refine .inr (.inl ⟨by rw [hσx, e], ?_⟩)
    rw [uIcc_of_le hr.le]
    exact ⟨h0, (le_abs_self _).trans (hle 0)⟩
  · refine .inr (.inr ⟨?_, by rw [hσx]; exact ⟨abs_nonneg _, e.le⟩⟩)
    rw [← abs_of_nonneg h0]
    refine le_antisymm (hle 0) (le_of_not_gt fun h' => lt_irrefl r ?_)
    exact hx.symm.trans_lt ((pi_norm_lt_iff hr).2 (Fin.forall_fin_two.2 ⟨h', e⟩))

/-- Before the slide the arc is two rays and the right half of the rim of the square. -/
theorem slideArc_zero_cases (hT : 0 ≤ T) (hr : 0 < r) (hx : x ∈ slideArc sa sb r T 0 1) :
    (∃ σ s, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) ∧ ∃ τ ∈ Icc 0 T, x 0 = s * τ ∧ σ * x 1 = r + τ) ∨
      ‖x‖ = r ∧ 0 ≤ x 0 := by
  obtain ⟨σ, s, hp, hx'⟩ := mem_slideArc.1 hx
  have hσ := sign_eq hp
  have hσx : |x 1| = |σ * x 1| := by rcases hσ with rfl | rfl <;> simp
  rcases (mem_slideHalf hσ hT (by linarith)).1 hx' with ⟨τ, hτ, h⟩ | ⟨h1, h0⟩ | ⟨h0, h1⟩
  · exact .inl ⟨σ, s, hp, τ, hτ, h⟩
  · rw [mul_zero, one_mul, add_zero, uIcc_of_le hr.le] at h0
    rw [add_zero] at h1
    rw [h1, abs_of_pos hr] at hσx
    exact .inr ⟨norm_eq_of_abs (by rw [abs_of_nonneg h0.1]; exact h0.2) hσx.le (.inr hσx), h0.1⟩
  · rw [one_mul, add_zero] at h0
    rw [add_zero] at h1
    exact .inr ⟨norm_eq_of_abs (by rw [h0, abs_of_pos hr])
      (by rw [hσx, abs_of_nonneg h1.1]; exact h1.2) (.inl (by rw [h0, abs_of_pos hr])),
      h0.symm ▸ hr.le⟩

/-- After the slide, off the rays the arc is locally the rim of the larger square. -/
theorem slideArc_cases (hr : 0 < r) (ht : 0 ≤ t) (htT : t ≤ T) (hsa : |sa| * T < r)
    (hsb : |sb| * T < r) (hx : x ∈ slideArc sa sb r T t (-1)) :
    (∃ σ s, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) ∧ ∃ τ ∈ Icc t T, x 0 = s * τ ∧ σ * x 1 = r + τ) ∨
      ‖x‖ = r + t ∧ (∀ᶠ y in 𝓝 x, y ∈ slideArc sa sb r T t (-1) ↔ ‖y‖ = r + t) ∧
        (x 0 = -(r + t) ∨
          ∃ σ s, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) ∧ σ * x 1 = r + t ∧ x 0 < s * t) := by
  set ρ := r + t with hρ_def
  have hρ : 0 < ρ := by linarith
  have hst : ∀ {σ s : ℝ}, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) → -ρ < s * t ∧ s * t < ρ := by
    intro σ s hp
    have : |s * t| < r := by
      rw [abs_mul, abs_of_nonneg ht]
      refine (mul_le_mul_of_nonneg_left htT (abs_nonneg s)).trans_lt ?_
      rcases hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    constructor <;> linarith [abs_lt.1 this]
  set O : Set (Fin 2 → ℝ) := {y | y 0 < ρ ∧
    (-y 1 < ρ ∨ y 0 < sa * (-y 1 - r)) ∧ (y 1 < ρ ∨ y 0 < sb * (y 1 - r))}
  have hO : IsOpen O := by
    simp only [O, ofPred_and, ofPred_or]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (((isOpen_lt (by fun_prop) (by fun_prop)).union (isOpen_lt (by fun_prop) (by fun_prop))).inter
        ((isOpen_lt (by fun_prop) (by fun_prop)).union (isOpen_lt (by fun_prop) (by fun_prop))))
  have hOray : ∀ {y : Fin 2 → ℝ} {σ s τ : ℝ}, y ∈ O → (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) →
      t ≤ τ → y 0 = s * τ → σ * y 1 = r + τ → False := by
    rintro y σ s τ ⟨-, hya, hyb⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hτ h0 h1
    · rw [neg_one_mul] at h1
      rcases hya with e | e
      · linarith
      · rw [h1, add_sub_cancel_left, h0] at e; exact lt_irrefl _ e
    · rw [one_mul] at h1
      rcases hyb with e | e
      · linarith
      · rw [h1, add_sub_cancel_left, h0] at e; exact lt_irrefl _ e
  -- off the rays
  have hoff : ∀ y ∈ slideArc sa sb r T t (-1),
      (∃ σ s, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) ∧
        ∃ τ ∈ Icc t T, y 0 = s * τ ∧ σ * y 1 = r + τ) ∨
      ‖y‖ = ρ ∧ y ∈ O ∧ (y 0 = -ρ ∨
        ∃ σ s, (σ = -1 ∧ s = sa ∨ σ = 1 ∧ s = sb) ∧ σ * y 1 = ρ ∧ y 0 < s * t) := by
    intro y hy
    obtain ⟨σ, s, hp, hy'⟩ := mem_slideArc.1 hy
    have hσ := sign_eq hp
    have hσy : |y 1| = |σ * y 1| := by rcases hσ with rfl | rfl <;> simp
    obtain ⟨hs, hs'⟩ := hst hp
    rcases (mem_slideHalf hσ htT hρ.le).1 hy' with ⟨τ, hτ, h0, h1⟩ | ⟨h1, h0⟩ | ⟨h0, h1⟩
    · exact .inl ⟨σ, s, hp, τ, hτ, h0, h1⟩
    · rw [neg_one_mul, ← hρ_def, uIcc_of_ge hs.le] at h0
      rw [← hρ_def] at h1
      rcases h0.2.eq_or_lt with e | e
      · exact .inl ⟨σ, s, hp, t, ⟨le_rfl, htT⟩, e, h1⟩
      rw [h1, abs_of_pos hρ] at hσy
      refine .inr ⟨norm_eq_of_abs (abs_le.2 ⟨h0.1, by linarith⟩) hσy.le (.inr hσy),
        ⟨by linarith, ?_⟩, .inr ⟨σ, s, hp, h1, e⟩⟩
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [neg_one_mul] at h1
        exact ⟨.inr (by rw [h1, hρ_def, add_sub_cancel_left]; exact e), .inl (by linarith)⟩
      · rw [one_mul] at h1
        exact ⟨.inl (by linarith), .inr (by rw [h1, hρ_def, add_sub_cancel_left]; exact e)⟩
    · rw [neg_one_mul, ← hρ_def] at h0
      rw [← hρ_def] at h1
      have hy1 : |y 1| ≤ ρ := by rw [hσy, abs_of_nonneg h1.1]; exact h1.2
      refine .inr ⟨norm_eq_of_abs (by rw [h0, abs_neg, abs_of_pos hρ]) hy1
        (.inl (by rw [h0, abs_neg, abs_of_pos hρ])), ⟨by linarith, ?_, ?_⟩, .inl h0⟩
      · rcases lt_or_ge (-y 1) ρ with e | e
        · exact .inl e
        · refine .inr ?_
          rw [show -y 1 - r = t by linarith [abs_le.1 hy1]]
          linarith [(hst (.inl ⟨rfl, rfl⟩ : (-1 : ℝ) = -1 ∧ sa = sa ∨ _)).1]
      · rcases lt_or_ge (y 1) ρ with e | e
        · exact .inl e
        · refine .inr ?_
          rw [show y 1 - r = t by linarith [abs_le.1 hy1]]
          linarith [(hst (.inr ⟨rfl, rfl⟩ : _ ∨ (1 : ℝ) = 1 ∧ sb = sb)).1]
  rcases hoff x hx with h | ⟨hn, hxO, hcase⟩
  · exact .inl h
  refine .inr ⟨hn, Filter.mem_of_superset (hO.mem_nhds hxO) fun y hyO => ⟨fun hy => ?_, fun hn => ?_⟩,
    hcase⟩
  · rcases hoff y hy with ⟨σ, s, hp, τ, hτ, h0, h1⟩ | ⟨hn, -⟩
    · exact (hOray hyO hp hτ.1 h0 h1).elim
    · exact hn
  · obtain ⟨hy0, hya, hyb⟩ := hyO
    have hle : ∀ i, |y i| ≤ ρ := fun i => hn ▸ norm_le_pi_norm y i
    obtain ⟨σ, s, hp, hσy⟩ := exists_sign sa sb (y 1)
    refine mem_slideArc.2 ⟨σ, s, hp, (mem_slideHalf (sign_eq hp) htT hρ.le).2 ?_⟩
    rw [← hρ_def, neg_one_mul]
    rcases (hle 1).eq_or_lt with e | e
    · refine .inr (.inl ⟨hσy.trans e, ?_⟩)
      rw [uIcc_of_ge (hst hp).1.le]
      refine ⟨(abs_le.1 (hle 0)).1, ?_⟩
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [neg_one_mul] at hσy
        rcases hya with h' | h'
        · linarith
        · rw [show -y 1 - r = t by linarith] at h'; exact h'.le
      · rw [one_mul] at hσy
        rcases hyb with h' | h'
        · linarith
        · rw [show y 1 - r = t by linarith] at h'; exact h'.le
    · refine .inr (.inr ⟨?_, by rw [hσy]; exact ⟨abs_nonneg _, e.le⟩⟩)
      have : |y 0| = ρ := by
        refine le_antisymm (hle 0) (le_of_not_gt fun h' => lt_irrefl ρ ?_)
        exact hn.symm.trans_lt ((pi_norm_lt_iff hρ).2 (Fin.forall_fin_two.2 ⟨h', e⟩))
      rcases eq_or_eq_neg_of_abs_eq this with h' | h'
      · linarith
      · exact h'

end Manifold3.Hyperbolisation
