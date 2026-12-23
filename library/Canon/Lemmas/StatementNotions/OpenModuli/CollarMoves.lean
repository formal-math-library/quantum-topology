/-
Moves of a collar of a circle that preserve the levels, or the circle coordinate.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.StableMappingClass.Bridge.CollarGermIsotopy
import Canon.Lemmas.StatementNotions.OpenModuli.BijectiveFamily

/-!
# Turning and stretching a collar of a circle

On the half-open cylinder `[0, ∞) × S¹` an angle `w` with `1 + ∂w/∂θ > 0` gives a move that turns
each level, and a height with positive derivative along the half lines gives a move along them.

## Main results

* `StatementNotions.OpenModuli.exists_levelMove`, `StatementNotions.OpenModuli.exists_heightMove`.
-/

open Set Filter Topology Function Manifold
open StableMappingClass StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- A map of the circle with an angle `w` for which `θ + w` is increasing is a diffeomorphism. -/
theorem bijective_exp_mul {w : Circle → ℝ} (hw : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ w)
    (hd : ∀ θ, 0 < deriv (fun θ => θ + w (Circle.exp θ)) θ) :
    Bijective (fun z => Circle.exp (w z) * z) ∧
      ∀ z, Injective (mfderiv (𝓡 1) (𝓡 1) (fun z => Circle.exp (w z) * z) z) := by
  set L : ℝ → ℝ := fun θ => θ + w (Circle.exp θ) with hL
  set F : Circle → Circle := fun z => Circle.exp (w z) * z with hF
  have hFL : ∀ θ, F (Circle.exp θ) = Circle.exp (L θ) := fun θ => by
    simp only [hF, hL, Circle.exp_add]
    rw [mul_comm]
  have hmono : StrictMono L := strictMono_of_deriv_pos hd
  have hLs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ L :=
    contMDiff_id.add (hw.comp isLocalDiffeomorph_circleExp.contMDiff)
  have hper : ∀ θ (n : ℤ), L (θ + n * (2 * Real.pi)) = L θ + n * (2 * Real.pi) := fun θ n => by
    have h : Circle.exp (θ + n * (2 * Real.pi)) = Circle.exp θ := by
      rw [Circle.exp_eq_exp]
      exact ⟨n, by ring⟩
    simp only [hL, h]
    ring
  have hsurj : Surjective L := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_ge (|y - L 0| / (2 * Real.pi))
    have hn' : |y - L 0| ≤ n * (2 * Real.pi) := (div_le_iff₀ Real.two_pi_pos).1 hn
    have h1 := hper 0 n
    have h2 := hper 0 (-n)
    rw [zero_add] at h1 h2
    push_cast at h1 h2
    exact mem_range_of_exists_le_of_exists_ge hLs.continuous
      ⟨_, by rw [h2]; linarith [neg_abs_le (y - L 0)]⟩
      ⟨_, by rw [h1]; linarith [le_abs_self (y - L 0)]⟩
  refine ⟨⟨fun z z' h => ?_, fun z => ?_⟩, fun z => ?_⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective z'
    change F _ = F _ at h
    rw [hFL, hFL, Circle.exp_eq_exp] at h
    obtain ⟨n, hn⟩ := h
    rw [← hper] at hn
    rw [hmono.injective hn, Circle.exp_eq_exp]
    exact ⟨n, rfl⟩
  · obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨θ, rfl⟩ := hsurj φ
    exact ⟨Circle.exp θ, hFL θ⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    have hFs : ContMDiff (𝓡 1) (𝓡 1) ∞ F :=
      (isLocalDiffeomorph_circleExp.contMDiff.comp hw).mul contMDiff_id
    have he : ∀ θ, MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp θ := fun θ =>
      (isLocalDiffeomorph_circleExp (n := ∞) θ).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp θ (hFs.mdifferentiableAt (by simp)) (he θ)
    have h2 := mfderiv_comp θ (he (L θ)) (hLs.mdifferentiableAt (by simp))
    rw [show F ∘ Circle.exp = Circle.exp ∘ L from funext hFL, h2] at h1
    have hb := ((isLocalDiffeomorph_circleExp (n := ∞) θ).mfderivToContinuousLinearEquiv
      (by simp)).bijective
    have hb' := ((isLocalDiffeomorph_circleExp (n := ∞) (L θ)).mfderivToContinuousLinearEquiv
      (by simp)).bijective
    have hLd : Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ) L θ) := by
      rw [mfderiv_eq_fderiv]
      change Injective (fderiv ℝ L θ : ℝ →L[ℝ] ℝ)
      intro a b h
      rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at h
      exact mul_right_cancel₀ (hd θ).ne' h
    intro v v' hv
    obtain ⟨a, rfl⟩ := hb.2 v
    obtain ⟨a', rfl⟩ := hb.2 v'
    have h3 : ∀ a, mfderiv (𝓡 1) (𝓡 1) F (Circle.exp θ) (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp θ a) =
        mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp (L θ) (mfderiv 𝓘(ℝ) 𝓘(ℝ) L θ a) := fun a =>
      (DFunLike.congr_fun h1 a).symm
    exact congrArg _ (hLd (hb'.1 ((h3 a).symm.trans (hv.trans (h3 a')))))

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- An angle for which `θ + w` increases on every level turns the levels of the cylinder. -/
theorem exists_levelMove {w : Q × (EuclideanHalfSpace 1 × Circle) → ℝ}
    (hw : ContMDiff (𝓘(ℝ, Q).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ) ∞ w) {R : ℝ}
    (hR : ∀ q (z : EuclideanHalfSpace 1 × Circle), R ≤ halfLineCoord z.1 → w (q, z) = 0)
    (hd : ∀ q t θ, 0 < deriv (fun θ => θ + w (q, (t, Circle.exp θ))) θ) :
    ∃ f : Move ((𝓡∂ 1).prod (𝓡 1)) Q (EuclideanHalfSpace 1 × Circle),
      ∀ q z, f.toFun (q, z) = (z.1, Circle.exp (w (q, z)) * z.2) := by
  set k : Q × (EuclideanHalfSpace 1 × Circle) → EuclideanHalfSpace 1 × Circle :=
    fun p => (p.2.1, Circle.exp (w p) * p.2.2) with hk
  have hks : ContMDiff (𝓘(ℝ, Q).prod ((𝓡∂ 1).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡 1)) ∞ k :=
    (contMDiff_fst.comp contMDiff_snd).prodMk
      ((isLocalDiffeomorph_circleExp.contMDiff.comp hw).mul (contMDiff_snd.comp contMDiff_snd))
  have hlev : ∀ q t, Bijective (fun z => Circle.exp (w (q, (t, z))) * z) ∧
      ∀ z, Injective (mfderiv (𝓡 1) (𝓡 1) (fun z => Circle.exp (w (q, (t, z))) * z) z) :=
    fun q t => bijective_exp_mul (w := fun z => w (q, (t, z)))
      (hw.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))) (hd q t)
  obtain ⟨f, hf⟩ := exists_move_of_bijective hks
    (K := {p | halfLineCoord p ≤ R} ×ˢ univ) ((isCompact_halfLineCoord_le R).prod isCompact_univ)
    (fun q z hz => by
      have h : R ≤ halfLineCoord z.1 := (not_le.1 fun h => hz ⟨h, mem_univ _⟩).le
      simp [hk, hR q z h])
    (fun q => ⟨fun z z' h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have h1' : z.1 = z'.1 := h1
        refine Prod.ext h1' ((hlev q z.1).1.1 ?_)
        change Circle.exp (w (q, (z.1, z.2))) * z.2 = Circle.exp (w (q, (z.1, z'.2))) * z'.2
        rw [show (z.1, z'.2) = z' from Prod.ext h1' rfl]
        exact h2,
      fun z => ⟨(z.1, ((hlev q z.1).1.2 z.2).choose),
        Prod.ext rfl ((hlev q z.1).1.2 z.2).choose_spec⟩⟩)
    (fun q z => (injective_mfderiv_iff_of_fst_eq
      ((hks.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
        fun _ => rfl).2 ((hlev q z.1).2 z.2))
  exact ⟨f, fun q z => congrFun hf (q, z)⟩

/-- A height which increases along the half lines moves the cylinder along them. -/
theorem exists_heightMove {B : Q × (EuclideanHalfSpace 1 × Circle) → ℝ}
    (hB : ContMDiff (𝓘(ℝ, Q).prod ((𝓡∂ 1).prod (𝓡 1))) 𝓘(ℝ) ∞ B) (hnn : ∀ p, 0 ≤ B p)
    (h0 : ∀ q y, B (q, (halfLineMk 0, y)) = 0) {R : ℝ}
    (hR : ∀ q (z : EuclideanHalfSpace 1 × Circle), R ≤ halfLineCoord z.1 →
      B (q, z) = halfLineCoord z.1)
    (hd : ∀ q y s, 0 < s → 0 < deriv (fun s' => B (q, (halfLineMk s', y))) s)
    (hd0 : ∀ q y, mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 => B (q, (p, y)))
      (halfLineMk 0) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ (0 : ℝ)) :
    ∃ f : Move ((𝓡∂ 1).prod (𝓡 1)) Q (EuclideanHalfSpace 1 × Circle),
      ∀ q z, f.toFun (q, z) = (halfLineMk (B (q, z)), z.2) := by
  set k : Q × (EuclideanHalfSpace 1 × Circle) → EuclideanHalfSpace 1 × Circle :=
    fun p => (halfLineMk (B p), p.2.2) with hk
  have hks : ContMDiff (𝓘(ℝ, Q).prod ((𝓡∂ 1).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡 1)) ∞ k :=
    (contMDiff_halfLineMk_comp hB hnn).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hBq : ∀ q, ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ) ∞
      fun z : EuclideanHalfSpace 1 × Circle => B (q, z) := fun q =>
    hB.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨f, hf⟩ := exists_move_of_bijective hks
    (K := {p | halfLineCoord p ≤ R} ×ˢ univ) ((isCompact_halfLineCoord_le R).prod isCompact_univ)
    (fun q z hz => by
      have h : R ≤ halfLineCoord z.1 := (not_le.1 fun h => hz ⟨h, mem_univ _⟩).le
      simp [hk, hR q z h])
    (fun q => bijective_prodMk_halfLineMk (hBq q).continuous (fun z => hnn _) (h0 q) (hR q) (hd q))
    (fun q z => by
      have hqeq : ((halfLineMk (halfLineCoord z.1), z.2) : EuclideanHalfSpace 1 × Circle) = z :=
        Prod.ext (halfLineMk_coord z.1) rfl
      rw [← hqeq]
      rcases (halfLineCoord_nonneg z.1).eq_or_lt with hz | hpos
      · rw [← hz]
        exact (injective_mfderiv_prodMk_halfLineMk_iff (hBq q) (fun _ => hnn _) z.2).2 (hd0 q z.2)
      · refine (injective_mfderiv_iff_deriv_ne_zero (J := 𝓡 1) (Ψ := fun z => k (q, z)) hpos z.2
          ((hks.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
          (fun _ => rfl)).2 ?_
        have hfun : (fun s' => halfLineCoord (k (q, (halfLineMk s', z.2))).1) =
            fun s' => B (q, (halfLineMk s', z.2)) :=
          funext fun s' => halfLineCoord_mk_of_nonneg (hnn _)
        rw [hfun]
        exact (hd q z.2 _ hpos).ne')
  exact ⟨f, fun q z => congrFun hf (q, z)⟩

end StatementNotions.OpenModuli
