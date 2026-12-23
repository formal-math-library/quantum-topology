/-
Every map of a torus in space to the circle splits into maps of its two sides.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Splitting over two sides

Let two closed sets cover space, the first of them compact.  A map to the circle on their common
part is the product of a map of the first and a map of the second: this is clear on small boxes,
and two boxes that share a face are joined since maps to the circle lift over the face.  Conversely
the periods common to both sides vanish, as the glued map lifts over a ball.

## Main results

* `LowDimensionalTopology.Tower.exists_mul_extensions`.
* `LowDimensionalTopology.Tower.IsLatticeCover.sidePeriods_add`: the periods over the two sides span.
* `LowDimensionalTopology.Tower.IsLatticeCover.sidePeriods_inter`: they have only zero in common.
-/

open Set Metric

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Splittings on two sets that meet in a convex body give one on their union. -/
theorem exists_split_union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B S₁ S₂ : Set E} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (h₁c : IsClosed S₁) (h₂c : IsClosed S₂) (hK : IsCompact (S₁ ∩ S₂))
    (hKc : Convex ℝ (S₁ ∩ S₂)) {f g₁ h₁ g₂ h₂ : E → Circle}
    (hg₁ : ContinuousOn g₁ (A ∩ S₁)) (hh₁ : ContinuousOn h₁ (B ∩ S₁))
    (e₁ : ∀ x ∈ A ∩ B ∩ S₁, f x = g₁ x * h₁ x)
    (hg₂ : ContinuousOn g₂ (A ∩ S₂)) (hh₂ : ContinuousOn h₂ (B ∩ S₂))
    (e₂ : ∀ x ∈ A ∩ B ∩ S₂, f x = g₂ x * h₂ x) :
    ∃ g h : E → Circle, ContinuousOn g (A ∩ (S₁ ∪ S₂)) ∧ ContinuousOn h (B ∩ (S₁ ∪ S₂)) ∧
      ∀ x ∈ A ∩ B ∩ (S₁ ∪ S₂), f x = g x * h x := by
  classical
  set u : E → Circle := fun x => if x ∈ A then g₁ x / g₂ x else h₂ x / h₁ x
  have huB : ∀ x ∈ B, x ∈ S₁ ∩ S₂ → u x = h₂ x / h₁ x := fun x hx hK => by
    by_cases hxA : x ∈ A
    · simp only [u, if_pos hxA]
      rw [div_eq_div_iff_mul_eq_mul, ← e₁ x ⟨⟨hxA, hx⟩, hK.1⟩, mul_comm, ← e₂ x ⟨⟨hxA, hx⟩, hK.2⟩]
    · simp only [u, if_neg hxA]
  have hu : ContinuousOn u (S₁ ∩ S₂) := by
    rw [show S₁ ∩ S₂ = A ∩ (S₁ ∩ S₂) ∪ B ∩ (S₁ ∩ S₂) by
      rw [← union_inter_distrib_right, hAB, univ_inter]]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.inter (h₁c.inter h₂c))
      (hB.inter (h₁c.inter h₂c))
    · exact ((hg₁.mono fun x hx => ⟨hx.1, hx.2.1⟩).div' (hg₂.mono fun x hx => ⟨hx.1, hx.2.2⟩)).congr
        fun x hx => if_pos hx.1
    · exact ((hh₂.mono fun x hx => ⟨hx.1, hx.2.2⟩).div' (hh₁.mono fun x hx => ⟨hx.1, hx.2.1⟩)).congr
        fun x hx => huB x hx.1 hx.2
  obtain ⟨φ, hφ, hφu⟩ := exists_circleLift_of_isCompact_convex hK hKc hu
  obtain ⟨Φ, hΦ⟩ := exists_extension_real (h₁c.inter h₂c) hφ
  set r : E → Circle := fun x => Circle.exp (2 * Real.pi * Φ x)
  have hr : Continuous r := by fun_prop
  have hru : ∀ x ∈ S₁ ∩ S₂, r x = u x := fun x hx => by simp only [r]; rw [hΦ hx, hφu x hx]
  refine ⟨fun x => if x ∈ S₁ then g₁ x else g₂ x * r x,
    fun x => if x ∈ S₁ then h₁ x else h₂ x / r x, ?_, ?_, ?_⟩
  · rw [inter_union_distrib_left]
    refine ContinuousOn.union_of_isClosed (hg₁.congr fun x hx => if_pos hx.2) ?_ (hA.inter h₁c)
      (hA.inter h₂c)
    refine (hg₂.mul hr.continuousOn).congr fun x hx => ?_
    by_cases h : x ∈ S₁
    · simp [h, hru x ⟨h, hx.2⟩, u, hx.1]
    · simp [h]
  · rw [inter_union_distrib_left]
    refine ContinuousOn.union_of_isClosed (hh₁.congr fun x hx => if_pos hx.2) ?_ (hB.inter h₁c)
      (hB.inter h₂c)
    refine (hh₂.div' hr.continuousOn).congr fun x hx => ?_
    by_cases h : x ∈ S₁
    · simp [h, hru x ⟨h, hx.2⟩, huB x hx.1 ⟨h, hx.2⟩]
    · simp [h]
  · intro x hx
    by_cases h : x ∈ S₁
    · simpa [h] using e₁ x ⟨hx.1, h⟩
    · simp only [if_neg h]
      rw [e₂ x ⟨hx.1, hx.2.resolve_left h⟩, mul_mul_div_cancel]

variable {A B : Set (EuclideanSpace ℝ (Fin 3))}

/-- Splittings exist over every convex body. -/
theorem exists_split_on {P : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) (hP : IsCompact P) (hPc : Convex ℝ P)
    {f : EuclideanSpace ℝ (Fin 3) → Circle} (hf : ContinuousOn f (A ∩ B)) :
    ∃ g h : EuclideanSpace ℝ (Fin 3) → Circle, ContinuousOn g (A ∩ P) ∧ ContinuousOn h (B ∩ P) ∧
      ∀ x ∈ A ∩ B ∩ P, f x = g x * h x := by
  classical
  let good : Set (EuclideanSpace ℝ (Fin 3)) → Prop := fun S => ∃ g h, ContinuousOn g (A ∩ S) ∧
    ContinuousOn h (B ∩ S) ∧ ∀ x ∈ A ∩ B ∩ S, f x = g x * h x
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ) (hA.inter hB)
    ⟨(A ∩ B).domRestrict fun x => (f x : ℂ),
      (continuous_subtype_val.comp_continuousOn hf).domRestrict⟩
  have hFf : ∀ x ∈ A ∩ B, F x = f x := fun x hx =>
    congrArg (fun G : C(↥(A ∩ B), ℂ) => G ⟨x, hx⟩) hF
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hP
    (c := fun b : Bool => if b then {x | F x ≠ 0} else (A ∩ B)ᶜ)
    (fun b => by
      cases b
      · simpa using (hA.inter hB).isOpen_compl
      · simpa using isOpen_ne_fun F.continuous continuous_const)
    (fun x _ => by
      by_cases hx : x ∈ A ∩ B
      · exact mem_iUnion.2 ⟨true, by simp [hFf x hx]⟩
      · exact mem_iUnion.2 ⟨false, by simpa using hx⟩)
  -- small boxes
  have base : ∀ S ⊆ P, (∀ x ∈ S, ∀ y ∈ S, dist y x < δ) → good S := by
    intro S hSP hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨1, 1, by simp [continuousOn_empty], by simp [continuousOn_empty], by simp⟩
    obtain ⟨b, hb⟩ := hball x (hSP hx)
    have hsub : ∀ y ∈ S, y ∈ if b then {x | F x ≠ 0} else (A ∩ B)ᶜ := fun y hy =>
      hb (mem_ball.2 (hS x hx y hy))
    cases b
    · exact ⟨1, 1, continuousOn_const, continuousOn_const,
        fun y hy => absurd hy.1 (by simpa using hsub y hy.2)⟩
    · let g : EuclideanSpace ℝ (Fin 3) → Circle := fun y => if h : F y ≠ 0 then
        ⟨F y / ‖F y‖, mem_sphere_zero_iff_norm.2 (by simp [h])⟩ else 1
      refine ⟨g, 1, ?_, continuousOn_const, fun y hy => ?_⟩
      · refine ContinuousOn.mono (s := {x | F x ≠ 0}) ?_
          fun y hy => by simpa using hsub y hy.2
        refine (Topology.IsInducing.continuousOn_iff (g := ((↑) : Circle → ℂ))
          Topology.IsInducing.subtypeVal).2 ?_
        refine (F.continuous.continuousOn.div (Complex.continuous_ofReal.comp
          F.continuous.norm).continuousOn fun y hy => ?_).congr fun y hy => ?_
        · simpa using hy
        · show ((g y : Circle) : ℂ) = F y / ‖F y‖
          exact congrArg Subtype.val (dif_pos (show F y ≠ 0 from hy))
      · have h0 : F y ≠ 0 := by simpa using hsub y hy.2
        rw [Pi.one_apply, mul_one]
        refine Circle.ext ?_
        refine Eq.trans ?_ (congrArg Subtype.val (dif_pos h0)).symm
        show (f y : ℂ) = F y / ‖F y‖
        simp [hFf y hy.1, Circle.norm_coe]
  -- joining boxes
  have main : ∀ n, ∀ (a : Fin 3 → ℝ) (N : Fin 3 → ℕ), ∑ i, N i ≤ n → ∀ S ⊆ P, IsCompact S →
      Convex ℝ S → (∀ x ∈ S, ∀ i, x i ∈ Icc (a i) (a i + N i * (δ / 3))) → good S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a N hN S hSP hS hSc hbox
      by_cases hsmall : ∀ i, N i ≤ 1
      · refine base S hSP fun x hx y hy => ?_
        rw [dist_eq_norm]
        refine lt_of_le_of_lt ((EuclideanSpace.norm_eq _).trans_le
          (Real.sqrt_le_sqrt (Finset.sum_le_sum (g := fun _ => (δ / 3) ^ 2) fun i _ => ?_))) ?_
        · have h1 : (N i : ℝ) * (δ / 3) ≤ δ / 3 :=
            mul_le_of_le_one_left (by positivity) (by exact_mod_cast hsmall i)
          obtain ⟨l₁, u₁⟩ := hbox x hx i
          obtain ⟨l₂, u₂⟩ := hbox y hy i
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.sqrt_lt' hδ]
          push_cast
          nlinarith
      push Not at hsmall
      obtain ⟨i, hi⟩ := hsmall
      set b := a i + δ / 3 with hb
      set p := EuclideanSpace.proj (𝕜 := ℝ) i
      have hlo : IsClosed {x : EuclideanSpace ℝ (Fin 3) | x i ≤ b} :=
        isClosed_le p.continuous continuous_const
      have hhi : IsClosed {x : EuclideanSpace ℝ (Fin 3) | b ≤ x i} :=
        isClosed_le continuous_const p.continuous
      have hsum : ∀ m : ℕ, m < N i → ∑ j, Function.update N i m j < n := fun m hm =>
        lt_of_lt_of_le (Finset.sum_lt_sum
          (fun j _ => by by_cases h : j = i
                         · subst h; simp [hm.le]
                         · simp [h])
          ⟨i, Finset.mem_univ i, by simpa using hm⟩) hN
      have hcl := (convex_halfSpace_le (𝕜 := ℝ) p.toLinearMap.isLinear b)
      have hch := (convex_halfSpace_ge (𝕜 := ℝ) p.toLinearMap.isLinear b)
      obtain ⟨g₁, h₁, hg₁, hh₁, e₁⟩ := ih _ (hsum 1 hi) a (Function.update N i 1) le_rfl
        (S ∩ {x | x i ≤ b}) (inter_subset_left.trans hSP) (hS.inter_right hlo) (hSc.inter hcl)
        fun x hx j => by
          obtain ⟨h1, h2⟩ := hbox x hx.1 j
          by_cases h : j = i
          · subst h; exact ⟨h1, by simpa [hb] using hx.2⟩
          · simpa [h] using And.intro h1 h2
      obtain ⟨g₂, h₂, hg₂, hh₂, e₂⟩ := ih _ (hsum (N i - 1) (by omega)) (Function.update a i b)
        (Function.update N i (N i - 1)) le_rfl (S ∩ {x | b ≤ x i})
        (inter_subset_left.trans hSP) (hS.inter_right hhi) (hSc.inter hch) fun x hx j => by
          obtain ⟨h1, h2⟩ := hbox x hx.1 j
          by_cases h : j = i
          · subst h
            have hx2 : b ≤ x j := hx.2
            simp only [Function.update_self, Nat.cast_sub hi.le, mem_Icc]
            push_cast
            constructor <;> linarith
          · simpa [h] using And.intro h1 h2
      obtain ⟨g, h, hg, hh, e⟩ := exists_split_union hA hB hAB (hS.isClosed.inter hlo)
        (hS.isClosed.inter hhi) ((hS.inter_right hlo).inter (hS.inter_right hhi))
        ((hSc.inter hcl).inter (hSc.inter hch)) hg₁ hh₁ e₁ hg₂ hh₂ e₂
      have hS' : S ∩ {x | x i ≤ b} ∪ S ∩ {x | b ≤ x i} = S := by
        rw [← inter_union_distrib_left]
        exact inter_eq_left.2 fun x _ => le_total (x i) b
      rw [hS'] at hg hh e
      exact ⟨g, h, hg, hh, e⟩
  obtain ⟨R, hR⟩ := hP.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * R / (δ / 3))
  refine main _ (fun _ => -R) (fun _ => M) le_rfl P Subset.rfl hP hPc fun x hx i => ?_
  have h1 : |x i| ≤ R := by
    have := (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.1 (hR hx))
    rwa [Real.norm_eq_abs] at this
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  rw [div_le_iff₀ (by positivity)] at hM
  exact ⟨by linarith, by linarith⟩

/-- **Splitting.**  A map to the circle on the common part of two closed sets that cover space,
the first compact, is a product of maps of the two. -/
theorem exists_mul_extensions (hA : IsCompact A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    {f : EuclideanSpace ℝ (Fin 3) → Circle} (hf : ContinuousOn f (A ∩ B)) :
    ∃ g h : EuclideanSpace ℝ (Fin 3) → Circle,
      ContinuousOn g A ∧ ContinuousOn h B ∧ ∀ x ∈ A ∩ B, f x = g x * h x := by
  obtain ⟨R₀, hR₀⟩ := hA.isBounded.subset_ball 0
  set R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hAR : A ⊆ ball 0 R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨g, h, hg, hh, e⟩ :=
    exists_split_on hA.isClosed hB hAB (isCompact_closedBall 0 R) (convex_closedBall _ _) hf
  let p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => (R / max R ‖x‖) • x
  have hp : Continuous p := (continuous_const.div (continuous_const.max continuous_norm)
    fun x => (lt_of_lt_of_le hR (le_max_left _ _)).ne').smul continuous_id
  have hpid : ∀ x, ‖x‖ ≤ R → p x = x := fun x hx => by simp [p, max_eq_left hx, hR.ne']
  have hpB : MapsTo p B (B ∩ closedBall 0 R) := fun x hx => by
    rcases le_or_gt ‖x‖ R with h' | h'
    · rw [hpid x h']
      exact ⟨hx, mem_closedBall_zero_iff.2 h'⟩
    have hn : ‖p x‖ = R := by
      have hx0 : (0 : ℝ) < ‖x‖ := hR.trans h'
      simp [p, norm_smul, max_eq_right h'.le, abs_of_pos hR, div_mul_cancel₀ _ hx0.ne']
    refine ⟨((eq_univ_iff_forall.1 hAB) (p x)).resolve_left fun hA' => ?_,
      mem_closedBall_zero_iff.2 hn.le⟩
    exact (mem_ball_zero_iff.1 (hAR hA')).ne hn
  have hsub : A ⊆ A ∩ closedBall 0 R := fun x hx => ⟨hx, ball_subset_closedBall (hAR hx)⟩
  refine ⟨g, h ∘ p, hg.mono hsub, hh.comp hp.continuousOn hpB, fun x hx => ?_⟩
  rw [Function.comp_apply, hpid x (mem_closedBall_zero_iff.1 (hsub hx.1).2)]
  exact e x ⟨hx, (hsub hx.1).2⟩

variable {T : Set (EuclideanSpace ℝ (Fin 3))} {c : C(ℂ, T)}

namespace IsLatticeCover

variable (hc : IsLatticeCover c)
include hc

/-- **The periods over the two sides span.** -/
theorem sidePeriods_add (hA : IsCompact A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (hT : A ∩ B = T) (k : ℤ × ℤ) :
    ∃ i ∈ sidePeriods c A, ∃ j ∈ sidePeriods c B, i + j = k := by
  classical
  obtain ⟨f, hf⟩ := hc.exists_periods_eq k
  let F : EuclideanSpace ℝ (Fin 3) → Circle := fun x => if h : x ∈ T then f ⟨x, h⟩ else 1
  have hFc : ContinuousOn F (A ∩ B) := by
    rw [hT, continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun x => by simp [F, x.2]
  obtain ⟨g, h, hg, hh, e⟩ := exists_mul_extensions hA hB hAB hFc
  have hTA : T ⊆ A := hT ▸ inter_subset_left
  have hTB : T ⊆ B := hT ▸ inter_subset_right
  refine ⟨_, mem_sidePeriods hTA hg, _, mem_sidePeriods hTB hh, ?_⟩
  rw [← hc.periods_mul, ← hf]
  congr 1
  ext x
  have := e x (by rw [hT]; exact x.2)
  simp [F, x.2] at this
  simp [this]

/-- **The periods over the two sides have only zero in common.** -/
theorem sidePeriods_inter (hA : IsCompact A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (hT : A ∩ B = T) {k : ℤ × ℤ} (hkA : k ∈ sidePeriods c A) (hkB : k ∈ sidePeriods c B) :
    k = 0 := by
  classical
  obtain ⟨fA, gA, hfA, eA, rfl⟩ := hkA
  obtain ⟨fB, gB, hfB, eB, hk⟩ := hkB
  obtain ⟨ψ, hψ⟩ := hc.periods_eq_zero_iff.1
    (show periods c (gA / gB) = 0 by rw [hc.periods_div, hk, sub_self])
  obtain ⟨Ψ, hΨ⟩ := exists_extension_real (hT ▸ hA.isClosed.inter hB)
    (φ := fun x => if h : x ∈ T then ψ ⟨x, h⟩ else 0) (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ψ.continuous.congr fun x => by simp [x.2])
  have hfix : ∀ x (hx : x ∈ T), fA x = fB x * Circle.exp (2 * Real.pi * Ψ x) := fun x hx => by
    rw [hΨ hx]
    simp only [dif_pos hx, hψ, ContinuousMap.div_apply, eA, eB, mul_div_cancel]
  let F : EuclideanSpace ℝ (Fin 3) → Circle := fun x =>
    if x ∈ A then fA x else fB x * Circle.exp (2 * Real.pi * Ψ x)
  have hF : ContinuousOn F (A ∪ B) :=
    ContinuousOn.union_of_isClosed (hfA.congr fun x hx => if_pos hx)
      ((hfB.mul (g := fun x => Circle.exp (2 * Real.pi * Ψ x)) (by fun_prop)).congr fun x hx => by
        by_cases h : x ∈ A
        · simp only [F, if_pos h]
          exact hfix x (hT ▸ ⟨h, hx⟩)
        · simp only [F, if_neg h, Pi.mul_apply]) hA.isClosed hB
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall 0
  obtain ⟨φ, hφ, hφF⟩ := exists_circleLift_of_isCompact_convex (isCompact_closedBall 0 R)
    (convex_closedBall _ _) (hF.mono (hAB ▸ subset_univ _))
  have hTA : T ⊆ A := hT ▸ inter_subset_left
  exact hc.periods_eq_zero_of_lift (hφ.mono (hTA.trans hR)) fun x => by
    rw [hφF x (hR (hTA x.2))]
    simp [F, hTA x.2, eA x]

end IsLatticeCover

end LowDimensionalTopology.Tower
