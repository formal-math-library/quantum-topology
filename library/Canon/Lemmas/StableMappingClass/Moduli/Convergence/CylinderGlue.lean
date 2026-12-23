/-
Cylinders and discs glued along circles.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Cylinders glued along circles

Embedded cylinders `Circle × [0, 1]` meeting in a common end circle form a cylinder with the two
free ends as its ends, and a disc with such a cylinder round it is a disc with the same centre.
The parametrisations of the common circle are not required to agree.

## Main results

* `StableMappingClass.Moduli.exists_cylinder_append`
* `StableMappingClass.Moduli.exists_disc_append`
* `StableMappingClass.Moduli.exists_cylinder_reverse`
-/

open Set Function Metric
open scoped unitInterval

noncomputable section

namespace StableMappingClass.Moduli

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- Two embeddings of the circle with one range differ by a homeomorphism of the circle. -/
theorem exists_circle_reparametrisation {f g : C(Circle, Y)} (hf : Injective f) (hg : Injective g)
    (h : range f = range g) : ∃ τ : Circle ≃ₜ Circle, ∀ u, g (τ u) = f u := by
  let ef := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
  let eg := (g.continuous.isClosedEmbedding hg).isEmbedding.toHomeomorph
  refine ⟨ef.trans ((Homeomorph.setCongr h).trans eg.symm), fun u => ?_⟩
  exact congrArg Subtype.val (eg.apply_symm_apply ((Homeomorph.setCongr h) (ef u)))

/-- The level circle of a cylinder. -/
def level (a : C(Circle × I, Y)) (t : I) : C(Circle, Y) :=
  a.comp ⟨fun u => (u, t), continuous_id.prodMk continuous_const⟩

omit [T2Space Y] in
/-- A level circle is injective. -/
theorem injective_level {a : C(Circle × I, Y)} (ha : Injective a) (t : I) :
    Injective (level a t) :=
  fun _ _ h => congrArg Prod.fst (ha h)

omit [T2Space Y] in
/-- The range of a level circle is the image of the level. -/
theorem range_level (a : C(Circle × I, Y)) (t : I) : range (level a t) = a '' {w | w.2 = t} := by
  ext y
  exact ⟨fun ⟨u, hu⟩ => ⟨(u, t), rfl, hu⟩, fun ⟨⟨u, s⟩, hs, hy⟩ => ⟨u, by subst hs; exact hy⟩⟩

omit [T2Space Y] in
/-- A cylinder may be run backwards. -/
theorem exists_cylinder_reverse {a : C(Circle × I, Y)} (ha : Injective a) :
    ∃ b : C(Circle × I, Y), Injective b ∧ range b = range a ∧
      b '' {w | w.2 = 0} = a '' {w | w.2 = 1} ∧ b '' {w | w.2 = 1} = a '' {w | w.2 = 0} := by
  let e : Circle × I ≃ₜ Circle × I :=
    (Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph
  have hset : ∀ s : I, e '' {w | w.2 = s} = {w | w.2 = unitInterval.symm s} := fun s => by
    ext ⟨u, t⟩
    refine ⟨?_, fun h => ⟨(u, s), rfl, Prod.ext rfl (Eq.symm h)⟩⟩
    rintro ⟨⟨u', t'⟩, h, he⟩
    rw [← show e (u', t') = (u, t) from he]
    exact congrArg unitInterval.symm h
  refine ⟨a.comp (e : C(Circle × I, Circle × I)), ha.comp e.injective,
    e.surjective.range_comp a, ?_, ?_⟩ <;>
    rw [ContinuousMap.coe_comp, image_comp, ContinuousMap.coe_coe, hset] <;> simp

/-- Two cylinders meeting exactly in an end circle of each form one cylinder. -/
theorem exists_cylinder_append {a b : C(Circle × I, Y)} (ha : Injective a) (hb : Injective b)
    (hend : a '' {w | w.2 = 1} = b '' {w | w.2 = 0})
    (hab : range a ∩ range b ⊆ a '' {w | w.2 = 1}) :
    ∃ e : C(Circle × I, Y), Injective e ∧ range e = range a ∪ range b ∧
      e '' {w | w.2 = 0} = a '' {w | w.2 = 0} ∧ e '' {w | w.2 = 1} = b '' {w | w.2 = 1} := by
  classical
  obtain ⟨τ, hτ⟩ := exists_circle_reparametrisation (injective_level ha 1) (injective_level hb 0)
    (by rw [range_level, range_level, hend])
  let p : ℝ → I := projIcc 0 1 zero_le_one
  let F : Circle × I → Y := fun w =>
    if (w.2 : ℝ) ≤ 1 / 2 then a (w.1, p (2 * w.2)) else b (τ w.1, p (2 * w.2 - 1))
  have hA : ∀ u (t : I), (t : ℝ) ≤ 1 / 2 → F (u, t) = a (u, p (2 * t)) := fun u t ht => if_pos ht
  have hp : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (p x : ℝ) = x := fun hx => by
    simp only [p, projIcc_of_mem zero_le_one hx]
  have hB : ∀ u (t : I), 1 / 2 ≤ (t : ℝ) → F (u, t) = b (τ u, p (2 * t - 1)) := fun u t ht => by
    by_cases h : (t : ℝ) ≤ 1 / 2
    · have e : (t : ℝ) = 1 / 2 := le_antisymm h ht
      rw [hA u t h, e, show p (2 * (1 / 2)) = 1 by simp [p],
        show p (2 * (1 / 2) - 1) = 0 by simp [p]]
      exact (hτ u).symm
    · exact if_neg h
  have hmemA : ∀ t : I, (t : ℝ) ≤ 1 / 2 → 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [t.2.1], by linarith⟩
  have hmemB : ∀ t : I, 1 / 2 ≤ (t : ℝ) → 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith, by linarith [t.2.2]⟩
  have hsplit : ∀ t : I, (t : ℝ) ≤ 1 / 2 ∨ 1 / 2 ≤ (t : ℝ) := fun t => le_total _ _
  have hpc : Continuous p := continuous_projIcc
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← (eq_univ_of_forall fun w => hsplit (Prod.snd w) :
      {w : Circle × I | (w.2 : ℝ) ≤ 1 / 2} ∪ {w | 1 / 2 ≤ (w.2 : ℝ)} = univ)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le continuous_const (by fun_prop))
    · refine Continuous.continuousOn (f := fun w : Circle × I => a (w.1, p (2 * w.2)))
        (by fun_prop) |>.congr fun w hw => hA w.1 w.2 hw
    · refine Continuous.continuousOn (f := fun w : Circle × I => b (τ w.1, p (2 * w.2 - 1)))
        (by fun_prop) |>.congr fun w hw => hB w.1 w.2 hw
  have hcross : ∀ u v (s t : I), (s : ℝ) ≤ 1 / 2 → 1 / 2 ≤ (t : ℝ) → F (u, s) = F (v, t) →
      u = v ∧ s = t := fun u v s t hs ht h => by
    rw [hA u s hs, hB v t ht] at h
    obtain ⟨⟨u', t'⟩, (ht' : t' = 1), he⟩ := hab ⟨mem_range_self _, _, h.symm⟩
    obtain ⟨(hu' : u' = u), hs'⟩ := Prod.ext_iff.1 (ha he)
    subst hu'
    subst ht'
    have h2 : b (τ u', 0) = b (τ v, p (2 * t - 1)) := by
      rw [← h, ← he]
      exact hτ u'
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hb h2)
    have h5 := congrArg Subtype.val hs'
    have h6 := congrArg Subtype.val h4
    simp only at h5 h6
    rw [hp (hmemA s hs)] at h5
    rw [hp (hmemB t ht)] at h6
    simp only [Icc.coe_one, Icc.coe_zero] at h5 h6
    exact ⟨τ.injective h3, Subtype.ext (by linarith)⟩
  refine ⟨⟨F, hF⟩, fun w w' h => ?_, Subset.antisymm ?_ ?_, ?_, ?_⟩
  · obtain ⟨u, s⟩ := w
    obtain ⟨v, t⟩ := w'
    change F (u, s) = F (v, t) at h
    rcases hsplit s with hs | hs <;> rcases hsplit t with ht | ht
    · rw [hA u s hs, hA v t ht] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (ha h)
      have h3 := congrArg Subtype.val h2
      simp only [hp (hmemA s hs), hp (hmemA t ht)] at h3
      exact Prod.ext h1 (Subtype.ext (by linarith))
    · obtain ⟨h1, h2⟩ := hcross u v s t hs ht h
      exact Prod.ext h1 h2
    · obtain ⟨h1, h2⟩ := hcross v u t s ht hs h.symm
      exact Prod.ext h1.symm h2.symm
    · rw [hB u s hs, hB v t ht] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hb h)
      have h3 := congrArg Subtype.val h2
      simp only [hp (hmemB s hs), hp (hmemB t ht)] at h3
      exact Prod.ext (τ.injective h1) (Subtype.ext (by linarith))
  · rintro _ ⟨⟨u, t⟩, rfl⟩
    change F (u, t) ∈ _
    rcases hsplit t with ht | ht
    · exact .inl (hA u t ht ▸ mem_range_self _)
    · exact .inr (hB u t ht ▸ mem_range_self _)
  · rintro y (⟨⟨u, t⟩, rfl⟩ | ⟨⟨u, t⟩, rfl⟩)
    · have ht : ((p ((t : ℝ) / 2) : I) : ℝ) = t / 2 :=
        hp ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      refine ⟨(u, p ((t : ℝ) / 2)), ?_⟩
      change F _ = _
      rw [hA _ _ (ht.le.trans (by linarith [t.2.2])), ht, mul_div_cancel₀ _ two_ne_zero]
      simp [p, projIcc_val]
    · have ht : ((p (((t : ℝ) + 1) / 2) : I) : ℝ) = (t + 1) / 2 :=
        hp ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      refine ⟨(τ.symm u, p (((t : ℝ) + 1) / 2)), ?_⟩
      change F _ = _
      rw [hB _ _ (le_trans (by linarith [t.2.1]) ht.ge), ht, τ.apply_symm_apply,
        mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]
      simp [p, projIcc_val]
  · refine image_congr fun w hw => ?_
    obtain ⟨u, t⟩ := w
    obtain rfl : t = 0 := hw
    change F (u, 0) = _
    rw [hA u 0 (by norm_num)]
    simp [p]
  · ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, t⟩, (rfl : t = 1), rfl⟩
      refine ⟨(τ u, 1), rfl, ?_⟩
      change _ = F (u, 1)
      rw [hB u 1 (by norm_num)]
      norm_num [p]
    · rintro ⟨⟨v, t⟩, (rfl : t = 1), rfl⟩
      refine ⟨(τ.symm v, 1), rfl, ?_⟩
      change F _ = _
      rw [hB _ 1 (by norm_num)]
      norm_num [p]

/-- Every number, zero included, is its size times its direction. -/
theorem norm_mul_dir (w : ℂ) : (‖w‖ : ℂ) * Jordan.dir w = w := by
  obtain rfl | hw := eq_or_ne w 0
  · simp
  · exact Jordan.norm_mul_dir hw

/-- A disc and a cylinder meeting exactly in the circle of the disc and an end of the cylinder
form a disc with the same centre. -/
theorem exists_disc_append {a : C(closedBall (0 : ℂ) 1, Y)} {b : C(Circle × I, Y)}
    (ha : Injective a) (hb : Injective b)
    (hend : a '' {w | ‖(w : ℂ)‖ = 1} = b '' {w | w.2 = 0})
    (hab : range a ∩ range b ⊆ a '' {w | ‖(w : ℂ)‖ = 1}) :
    ∃ e : C(closedBall (0 : ℂ) 1, Y), Injective e ∧ range e = range a ∪ range b ∧
      e '' {w | ‖(w : ℂ)‖ = 1} = b '' {w | w.2 = 1} ∧
      e ⟨0, mem_closedBall_self zero_le_one⟩ = a ⟨0, mem_closedBall_self zero_le_one⟩ := by
  classical
  let pt : ℝ → Circle → closedBall (0 : ℂ) 1 := fun t u =>
    ⟨(projIcc 0 1 zero_le_one t : ℝ) * u, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (projIcc 0 1 zero_le_one t).2.1]
      exact (projIcc 0 1 zero_le_one t).2.2)⟩
  let ac : C(Circle, Y) := a.comp ⟨pt 1, by fun_prop⟩
  have hac : Injective ac := fun u v h =>
    Circle.ext (by simpa [pt] using congrArg Subtype.val (ha h))
  obtain ⟨τ, hτ⟩ := exists_circle_reparametrisation hac (injective_level hb 0) (by
    rw [range_level, ← hend]
    ext y
    refine ⟨fun ⟨u, hu⟩ => ⟨pt 1 u, by simp [pt, Circle.norm_coe], hu⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    refine ⟨Jordan.dir w, congrArg a (Subtype.ext ?_)⟩
    simpa [pt, show ‖(w : ℂ)‖ = 1 from hw] using norm_mul_dir (w : ℂ))
  let p : ℝ → I := projIcc 0 1 zero_le_one
  let F : closedBall (0 : ℂ) 1 → Y := fun w =>
    if ‖(w : ℂ)‖ ≤ 1 / 2 then a (pt (2 * ‖(w : ℂ)‖) (Jordan.dir w))
    else b (τ (Jordan.dir w), p (2 * ‖(w : ℂ)‖ - 1))
  have hp : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (p x : ℝ) = x := fun hx => by
    simp only [p, projIcc_of_mem zero_le_one hx]
  have hpt : ∀ (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ ≤ 1 / 2 →
      (pt (2 * ‖(w : ℂ)‖) (Jordan.dir w) : ℂ) = 2 * w := fun w hw => by
    show ((p (2 * ‖(w : ℂ)‖) : ℝ) : ℂ) * Jordan.dir w = _
    rw [hp ⟨by positivity, by linarith⟩, Complex.ofReal_mul, mul_assoc, norm_mul_dir]
    simp
  have hA : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 1 / 2 →
      F w = a (pt (2 * ‖(w : ℂ)‖) (Jordan.dir w)) := fun w hw => if_pos hw
  have hB : ∀ w : closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(w : ℂ)‖ →
      F w = b (τ (Jordan.dir w), p (2 * ‖(w : ℂ)‖ - 1)) := fun w hw => by
    by_cases h : ‖(w : ℂ)‖ ≤ 1 / 2
    · rw [hA w h, show ‖(w : ℂ)‖ = 1 / 2 from le_antisymm h hw,
        show p (2 * (1 / 2) - 1) = 0 by simp [p], show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      exact (hτ _).symm
    · exact if_neg h
  have hmemB : ∀ w : closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(w : ℂ)‖ →
      2 * ‖(w : ℂ)‖ - 1 ∈ Icc (0 : ℝ) 1 := fun w hw =>
    ⟨by linarith, by linarith [mem_closedBall_zero_iff.1 w.2]⟩
  have hsplit : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 1 / 2 ∨ 1 / 2 ≤ ‖(w : ℂ)‖ :=
    fun w => le_total _ _
  have hpc : Continuous p := continuous_projIcc
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← (eq_univ_of_forall hsplit :
      {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ ≤ 1 / 2} ∪ {w | 1 / 2 ≤ ‖(w : ℂ)‖} = univ)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le continuous_const (by fun_prop))
    · let dbl : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun w =>
        if hw : ‖2 * (w : ℂ)‖ ≤ 1 then ⟨2 * w, mem_closedBall_zero_iff.2 hw⟩ else w
      have hle : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 1 / 2 → ‖2 * (w : ℂ)‖ ≤ 1 :=
          fun w hw => by
        rw [norm_mul, Complex.norm_two]
        linarith
      have hd : ContinuousOn dbl {w | ‖(w : ℂ)‖ ≤ 1 / 2} :=
        Topology.IsInducing.subtypeVal.continuousOn_iff.2
          ((by fun_prop : Continuous fun w : closedBall (0 : ℂ) 1 => 2 * (w : ℂ)).continuousOn.congr
            fun w hw => show (dbl w : ℂ) = _ by simp only [dbl, dif_pos (hle w hw)])
      refine (a.continuous.comp_continuousOn hd).congr fun w hw => ?_
      rw [hA w hw, comp_apply]
      refine congrArg a (Subtype.ext ((hpt w hw).trans ?_))
      show _ = (dbl w : ℂ)
      simp only [dbl, dif_pos (hle w hw)]
    · have hd : ContinuousOn (fun w : closedBall (0 : ℂ) 1 => Jordan.dir w)
          {w | 1 / 2 ≤ ‖(w : ℂ)‖} :=
        Jordan.continuousOn_dir.comp continuous_subtype_val.continuousOn fun w hw hz => by
          simp only [mem_ofPred_eq, mem_singleton_iff.1 hz, norm_zero] at hw
          norm_num at hw
      exact (b.continuous.comp_continuousOn ((τ.continuous.comp_continuousOn hd).prodMk
        (by fun_prop))).congr fun w hw => hB w hw
  have hcross : ∀ v w : closedBall (0 : ℂ) 1, ‖(v : ℂ)‖ ≤ 1 / 2 → 1 / 2 ≤ ‖(w : ℂ)‖ →
      F v = F w → v = w := fun v w hv hw h => by
    rw [hA v hv, hB w hw] at h
    obtain ⟨x, hx, he⟩ := hab ⟨mem_range_self _, _, h.symm⟩
    have hx1 : ‖(x : ℂ)‖ = 1 := hx
    have hxv : (x : ℂ) = 2 * v := (congrArg Subtype.val (ha he)).trans (hpt v hv)
    have hv2 : ‖(v : ℂ)‖ = 1 / 2 := by
      have e := congrArg norm hxv
      rw [hx1, norm_mul, Complex.norm_two] at e
      linarith
    have h2 : b (τ (Jordan.dir v), 0) = b (τ (Jordan.dir w), p (2 * ‖(w : ℂ)‖ - 1)) := by
      rw [← h]
      exact (hτ _).trans (congrArg a (by simp [hv2]))
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hb h2)
    have h5 := congrArg Subtype.val h4
    simp only [hp (hmemB w hw), Icc.coe_zero] at h5
    refine Subtype.ext ?_
    rw [← norm_mul_dir (v : ℂ), ← norm_mul_dir (w : ℂ), τ.injective h3, hv2,
      show ‖(w : ℂ)‖ = 1 / 2 by linarith]
  refine ⟨⟨F, hF⟩, fun v w h => ?_, Subset.antisymm ?_ ?_, ?_, ?_⟩
  · change F v = F w at h
    rcases hsplit v with hv | hv <;> rcases hsplit w with hw | hw
    · rw [hA v hv, hA w hw] at h
      refine Subtype.ext (mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_)
      rw [← hpt v hv, ← hpt w hw, ha h]
    · exact hcross v w hv hw h
    · exact (hcross w v hw hv h.symm).symm
    · rw [hB v hv, hB w hw] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hb h)
      have h3 := congrArg Subtype.val h2
      simp only [hp (hmemB v hv), hp (hmemB w hw)] at h3
      refine Subtype.ext ?_
      rw [← norm_mul_dir (v : ℂ), ← norm_mul_dir (w : ℂ), τ.injective h1,
        show ‖(v : ℂ)‖ = ‖(w : ℂ)‖ by linarith]
  · rintro _ ⟨w, rfl⟩
    change F w ∈ _
    rcases hsplit w with hw | hw
    · exact .inl (hA w hw ▸ mem_range_self _)
    · exact .inr (hB w hw ▸ mem_range_self _)
  · rintro y (⟨w, rfl⟩ | ⟨⟨u, t⟩, rfl⟩)
    · have hw : ‖(w : ℂ) / 2‖ ≤ 1 / 2 := by
        rw [norm_div, Complex.norm_two]
        linarith [mem_closedBall_zero_iff.1 w.2]
      refine ⟨⟨w / 2, mem_closedBall_zero_iff.2 (hw.trans (by norm_num))⟩, ?_⟩
      change F _ = _
      rw [hA _ hw]
      exact congrArg a (Subtype.ext ((hpt ⟨_, _⟩ hw).trans (mul_div_cancel₀ _ two_ne_zero)))
    · set r : ℝ := ((t : ℝ) + 1) / 2 with hr
      have hr0 : 0 < r := by
        rw [hr]
        linarith [t.2.1]
      have hn : ‖(r : ℂ) * τ.symm u‖ = r := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      refine ⟨⟨r * τ.symm u, mem_closedBall_zero_iff.2 (hn.trans_le (by linarith [t.2.2]))⟩, ?_⟩
      change F _ = _
      rw [hB _ (le_trans (by linarith [t.2.1]) hn.ge)]
      simp only [hn, Jordan.dir_ofReal_mul hr0, τ.apply_symm_apply]
      refine congrArg b (Prod.ext rfl (Subtype.ext ?_))
      rw [hp ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]
      linarith
  · ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨w, (hw : ‖(w : ℂ)‖ = 1), rfl⟩
      refine ⟨(τ (Jordan.dir w), 1), rfl, ?_⟩
      change _ = F w
      rw [hB w (by linarith), hw]
      norm_num [p]
    · rintro ⟨⟨u, t⟩, (rfl : t = 1), rfl⟩
      refine ⟨⟨(τ.symm u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
        Circle.norm_coe _, ?_⟩
      change F _ = _
      have hd : Jordan.dir (τ.symm u : ℂ) = τ.symm u := by
        simpa using Jordan.dir_ofReal_mul one_pos (τ.symm u)
      rw [hB _ (by norm_num [Circle.norm_coe])]
      norm_num [p, hd, Circle.norm_coe]
  · change F _ = _
    rw [hA _ (by simp)]
    exact congrArg a (Subtype.ext (by simp [pt]))

end StableMappingClass.Moduli
