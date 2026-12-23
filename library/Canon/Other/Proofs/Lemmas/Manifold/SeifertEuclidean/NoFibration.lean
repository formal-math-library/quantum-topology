import Canon.Other.Proofs.Lemmas.Manifold.SeifertEuclidean.Tube
import Canon.Other.Proofs.Lemmas.Topology.FreeInvolution
import Canon.Other.Proofs.Lemmas.Topology.IntervalBundle

/-!
# No fibration of space by circles without exceptional fibres

Let an open set of `ℝ³` be fibred by circles without exceptional fibres. The ordered pairs of
distinct points on one fibre whose first point lies in a convex compact set form a contractible
space, being a bundle of intervals over that set. If four such sets swallow each other's fibres,
the difference of the two points would be an odd map to `ℝ³` without a zero, which the free
involution exchanging the points forbids.

## Main results

* `Canon.SeifertEuclidean.false_of_saturated_convex`
-/

noncomputable section

open Set Topology Filter Metric

namespace Canon.SeifertEuclidean

variable {U : Set Space} {F : Set (Set U)}

/-- The turn, in `(0, 2π)`, of a circle element other than `1`. -/
theorem exp_arg_neg_add_pi (u : Circle) :
    Circle.exp (Complex.arg (-(u : ℂ)) + Real.pi) = u := by
  refine Circle.ext ?_
  have h := Complex.norm_mul_exp_arg_mul_I (-(u : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h]
  ring

theorem neg_coe_mem_slitPlane {u : Circle} (hu : u ≠ 1) : -(u : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h => hu ?_, neg_ne_zero.2 (Circle.coe_ne_zero u)⟩
  rw [← exp_arg_neg_add_pi u, h, ← two_mul, Circle.exp_two_pi]

/-- The ordered pairs of distinct points on one fibre. -/
abbrev Pairs (F : Set (Set U)) : Type :=
  {q : U × U // q.2 ≠ q.1 ∧ ∃ C ∈ F, q.1 ∈ C ∧ q.2 ∈ C}

/-- An open set of space with a Seifert fibration without exceptional fibres contains no four
convex compact sets each containing the fibres through the one before. -/
theorem false_of_saturated_convex (hU : IsOpen U) (hF : IsSeifertFibration F)
    (hone : ∀ (p : ℤ) (k : ℕ) (φ : SolidTorus → U), 0 < k → IsCoprime p (k : ℤ) → IsEmbedding φ →
      (∀ t, φ '' fibredSolidTorusFiber p k t ∈ F) → k = 1)
    (D : Fin 4 → Set Space) (hDc : ∀ i, IsCompact (D i)) (hDv : ∀ i, Convex ℝ (D i))
    (hDne : ∀ i, (D i).Nonempty) (hDU : ∀ i, D i ⊆ U)
    (hsat : ∀ i : Fin 3, ∀ C ∈ F, ∀ x ∈ C, (x : Space) ∈ D i.castSucc →
      ∀ y ∈ C, (y : Space) ∈ D i.succ) : False := by
  classical
  let T : C(Pairs F, Pairs F) := ⟨fun q => ⟨q.1.swap, q.2.1.symm,
    q.2.2.imp fun C h => ⟨h.1, h.2.2, h.2.1⟩⟩, by fun_prop⟩
  let S : Fin 4 → Set (Pairs F) := fun i => {q | (q.1.1 : Space) ∈ D i}
  have hD : ∀ i : Fin 3, D i.castSucc ⊆ D i.succ := fun i x hx => by
    obtain ⟨C, ⟨hC, hxC⟩, -⟩ := hF.1.2 ⟨x, hDU _ hx⟩
    exact hsat i C hC _ hxC hx _ hxC
  have hcontr : ∀ i, ContractibleSpace (S i) := fun i => by
    have : CompactSpace (D i) := isCompact_iff_compactSpace.1 (hDc i)
    have : ContractibleSpace (D i) := (hDv i).contractibleSpace (hDne i)
    refine contractibleSpace_of_interval_charts (D := D i)
      ⟨fun q => ⟨(q.1.1.1 : Space), q.2⟩, by fun_prop⟩ fun d => ?_
    obtain ⟨C, ⟨hC, hdC⟩, -⟩ := hF.1.2 ⟨d, hDU i d.2⟩
    obtain ⟨p, k, φ, hk, hpk, hφ, -, hcore, hfib⟩ :=
      exists_tube hU hF hC isOpen_univ (subset_univ C)
    obtain rfl := hone p k φ hk hpk hφ hfib
    let ψ : SolidTorus → Space := Subtype.val ∘ φ
    have hψ : IsEmbedding ψ := IsEmbedding.subtypeVal.comp hφ
    set inv := Function.invFun ψ with hinv
    have hinvψ : ∀ t, inv (ψ t) = t := Function.leftInverse_invFun hψ.injective
    -- the fibre point a turn `u` away
    let move : Circle → SolidTorus → SolidTorus := fun u t =>
      (u * t.1, rotateDisc (u ^ (-p)) t.2)
    have hmove : ∀ u t, move u t ∈ fibredSolidTorusFiber p 1 t := fun u t =>
      mem_fibredSolidTorusFiber.2 ⟨u, by simp [move], rfl⟩
    let W : Set (D i) := Subtype.val ⁻¹' (ψ '' SolidTorus.openPart)
    have hWr : ∀ e ∈ W, ψ (inv (e : Space)) = e := fun e he => by
      obtain ⟨t, -, ht⟩ := he
      rw [← ht, hinvψ]
    have hsame : ∀ (q : S i), ((q.1.1.1 : U) : Space) ∈ ψ '' SolidTorus.openPart →
        ∃ t u, u ≠ 1 ∧ φ t = q.1.1.1 ∧ φ (move u t) = q.1.1.2 := by
      rintro ⟨⟨⟨x, y⟩, hne, C', hC', hx, hy⟩, hqD⟩ hqO
      obtain ⟨t, -, ht⟩ := hqO
      have htx : φ t = x := Subtype.ext ht
      rw [(hF.1.2 x).unique ⟨hC', hx⟩
        ⟨hfib t, t, self_mem_fibredSolidTorusFiber t, htx⟩] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      obtain ⟨u, h1, h2⟩ := mem_fibredSolidTorusFiber.1 hs
      rw [pow_one] at h1
      have hsu : s = move u t := Prod.ext h1.symm h2.symm
      refine ⟨t, u, fun hu => hne ?_, htx, (congrArg φ hsu).symm⟩
      rw [← htx, hsu]
      simp [move, hu, rotateDisc_one]
    let turn : S i → Circle := fun q =>
      (inv ((q.1.1.2 : U) : Space)).1 * ((inv ((q.1.1.1 : U) : Space)).1)⁻¹
    have hturn : ∀ q : S i, ((q.1.1.1 : U) : Space) ∈ ψ '' SolidTorus.openPart → turn q ≠ 1 ∧
        (q.1.1.1 : Space) ∈ range ψ ∧ (q.1.1.2 : Space) ∈ range ψ ∧
        φ (move (turn q) (inv ((q.1.1.1 : U) : Space))) = q.1.1.2 := fun q hq => by
      obtain ⟨t, u, hu, h1, h2⟩ := hsame q hq
      have e1 : inv ((q.1.1.1 : U) : Space) = t := by rw [← h1]; exact hinvψ t
      have e2 : inv ((q.1.1.2 : U) : Space) = move u t := by rw [← h2]; exact hinvψ _
      have e3 : turn q = u := by simp [turn, e1, e2, move]
      exact ⟨e3 ▸ hu, ⟨t, congrArg Subtype.val h1⟩, ⟨move u t, congrArg Subtype.val h2⟩,
        by rw [e1, e3, h2]⟩
    let τ : S i → ℝ := fun q => (Complex.arg (-(turn q : ℂ)) + Real.pi) / (2 * Real.pi)
    have hpoint : ∀ v : D i × ℝ, v ∈ W ×ˢ Ioo (0 : ℝ) 1 →
        ∃ q : S i, q.1.1.1 = φ (inv (v.1 : Space)) ∧
          q.1.1.2 = φ (move (Circle.exp (2 * Real.pi * v.2)) (inv (v.1 : Space))) := by
      rintro ⟨e, t⟩ ⟨he, ht⟩
      refine ⟨⟨⟨(φ (inv (e : Space)), φ (move (Circle.exp (2 * Real.pi * t)) (inv (e : Space)))),
        fun h => ?_, _, hfib (inv (e : Space)),
        mem_image_of_mem φ (self_mem_fibredSolidTorusFiber _),
        mem_image_of_mem φ (hmove _ _)⟩, ?_⟩, rfl, rfl⟩
      · obtain ⟨j, hj⟩ := Circle.exp_eq_one.1
          (mul_eq_right.1 (congrArg Prod.fst (hφ.injective h) :))
        have hj' : t = j := by field_simp at hj; linarith
        rw [hj'] at ht
        obtain ⟨ht1, ht2⟩ : 0 < (j : ℝ) ∧ (j : ℝ) < 1 := ht
        have h1 : (0 : ℤ) < j := by exact_mod_cast ht1
        have h2 : j < 1 := by exact_mod_cast ht2
        omega
      · show (φ (inv (e : Space)) : Space) ∈ D i
        rw [show (φ (inv (e : Space)) : Space) = e from hWr e he]
        exact e.2
    have hdW : d ∈ W := by
      obtain ⟨z, hz⟩ : (⟨d, hDU i d.2⟩ : U) ∈ range (φ ∘ SolidTorus.core) := hcore ▸ hdC
      exact ⟨SolidTorus.core z, by simp [SolidTorus.core, SolidTorus.openPart],
        congrArg Subtype.val hz⟩
    obtain ⟨q₀, -⟩ := hpoint (d, 1 / 2) ⟨hdW, by norm_num, by norm_num⟩
    let Y : D i × ℝ → S i := fun v => if hv : v ∈ W ×ˢ Ioo (0 : ℝ) 1 then (hpoint v hv).choose
      else q₀
    have hY : ∀ v ∈ W ×ˢ Ioo (0 : ℝ) 1, (Y v).1.1.1 = φ (inv (v.1 : Space)) ∧
        (Y v).1.1.2 = φ (move (Circle.exp (2 * Real.pi * v.2)) (inv (v.1 : Space))) :=
      fun v hv => by
      simp only [Y, dif_pos hv]
      exact (hpoint v hv).choose_spec
    have hinvc : ContinuousOn inv (range ψ) := continuousOn_invFun hψ
    refine ⟨W, τ, Y, (isOpen_image_openPart hψ.continuous hψ.injective.injOn).preimage
      continuous_subtype_val, hdW, ?_, ?_, fun q hq => ?_, fun e he t ht => ?_⟩
    · intro q hq
      have h1 : ContinuousOn (fun q : S i => inv ((q.1.1.1 : U) : Space))
          {q | (q.1.1.1 : Space) ∈ ψ '' SolidTorus.openPart} :=
        hinvc.comp (Continuous.continuousOn (by fun_prop)) fun q hq => (hturn q hq).2.1
      have h2 : ContinuousOn (fun q : S i => inv ((q.1.1.2 : U) : Space))
          {q | (q.1.1.1 : Space) ∈ ψ '' SolidTorus.openPart} :=
        hinvc.comp (Continuous.continuousOn (by fun_prop)) fun q hq => (hturn q hq).2.2.1
      have ht : ContinuousWithinAt turn {q | (q.1.1.1 : Space) ∈ ψ '' SolidTorus.openPart} q :=
        ((continuous_fst.comp_continuousOn h2).mul (continuous_fst.comp_continuousOn h1).inv) q hq
      have hn : ContinuousWithinAt (fun q => -(turn q : ℂ))
          {q | (q.1.1.1 : Space) ∈ ψ '' SolidTorus.openPart} q :=
        (continuous_subtype_val.continuousAt.comp_continuousWithinAt ht).neg
      exact (((ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (f := fun q : S i => -(turn q : ℂ))
        (Complex.continuousAt_arg (neg_coe_mem_slitPlane (hturn q hq).1)) hn)).add
          continuousWithinAt_const).div_const _
    · refine (IsInducing.subtypeVal.comp IsInducing.subtypeVal).continuousOn_iff.2 ?_
      have h1 : ContinuousOn (fun v : D i × ℝ => inv (v.1 : Space)) (W ×ˢ Ioo (0 : ℝ) 1) :=
        hinvc.comp (Continuous.continuousOn (by fun_prop)) fun v hv =>
          image_subset_range _ _ hv.1
      have h2 : ContinuousOn (fun v : D i × ℝ => φ (move (Circle.exp (2 * Real.pi * v.2))
          (inv (v.1 : Space)))) (W ×ˢ Ioo (0 : ℝ) 1) := by
        have hm : Continuous fun w : Circle × SolidTorus => φ (move w.1 w.2) :=
          hφ.continuous.comp ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
            (continuous_rotateDisc.comp (((continuous_zpow (-p)).comp continuous_fst).prodMk
              (continuous_snd.comp continuous_snd))))
        exact hm.comp_continuousOn ((Circle.exp.continuous.comp
          (continuous_const.mul continuous_snd)).continuousOn.prodMk h1)
      exact ((hφ.continuous.comp_continuousOn h1).prodMk h2).congr fun v hv =>
        Prod.ext (hY v hv).1 (hY v hv).2
    · obtain ⟨hu, hx, -, hy⟩ := hturn q hq
      have hlt : Complex.arg (-(turn q : ℂ)) < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _)
        (Complex.mem_slitPlane_iff_arg.1 (neg_coe_mem_slitPlane hu)).1
      have hτ : τ q ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos ?_ Real.two_pi_pos, (div_lt_one Real.two_pi_pos).2 ?_⟩
        · linarith [Complex.neg_pi_lt_arg (-(turn q : ℂ))]
        · linarith
      refine ⟨hτ, Subtype.ext (Subtype.ext ?_)⟩
      have hv : ((⟨(q.1.1.1 : Space), q.2⟩ : D i), τ q) ∈ W ×ˢ Ioo (0 : ℝ) 1 := ⟨hq, hτ⟩
      obtain ⟨t, ht⟩ := hx
      refine Prod.ext ((hY _ hv).1.trans ?_) ((hY _ hv).2.trans ?_)
      · simp only
        rw [← ht, hinvψ]
        exact Subtype.ext ht
      · simp only [τ, mul_div_cancel₀ _ Real.two_pi_pos.ne', exp_arg_neg_add_pi]
        exact hy
    · refine Subtype.ext ?_
      show ((Y (e, t)).1.1.1 : Space) = e
      rw [(hY (e, t) ⟨he, ht⟩).1]
      exact hWr e he
  obtain ⟨q, hq⟩ := exists_eq_zero_of_odd T (fun q => Subtype.ext (Prod.swap_swap _)) S hcontr
    (fun i q hq => hD i hq)
    (fun i q hq => by
      obtain ⟨-, C, hC, h1, h2⟩ := q.2
      exact hsat i C hC _ h1 hq _ h2)
    ⟨fun q j => (q.1.1 : Space) j - (q.1.2 : Space) j, by fun_prop⟩
    fun q => funext fun j => by simp [T]
  exact q.2.1 (Subtype.ext (PiLp.ext fun j => (sub_eq_zero.1 (congrFun hq j)).symm))

end Canon.SeifertEuclidean

end
