/-
The two coordinate curves of the torus, one above the other in the thickened torus.
-/
import Canon.Geometry.Manifold.Instances.OpenInterval
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.ManifoldGraph.LieGroup
import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Two curves on the torus do not change places

In the thickened torus `(S¹ × S¹) × (-1, 1)` the framed link made of the curve `{(z, 1)}` above the
curve `{(1, z)}` is not isotopic to the one with the second curve above the first.  The reason is
that the loops in the complement of the lower curve can be told apart by how often they wind around
it, seen from the top, and that an isotopy cannot exchange the top and the bottom.

## Main definitions

* `TorusCurves.curve`, `TorusCurves.curves`: the coordinate curves as framed links.
* `TorusCurves.orientation`: an orientation of the thickened torus.

## Main results

* `TorusCurves.isotopic_equivalence`: isotopy of framed links is an equivalence relation.
* `TorusCurves.exists_top`: an isotopy of `F × (-1, 1)` keeps the top.
* `TorusCurves.not_isotopic_curves`: two curves on the torus do not change places.
* `TorusCurves.exists_isotopic_side`: both curves can be moved to one side of the height zero.
-/

open Set unitInterval Topology
open scoped Manifold ContDiff

noncomputable section

namespace TorusCurves

section Isotopy

variable {M : Type*} [TopologicalSpace M]

/-- Isotopy of framed links is an equivalence relation. -/
theorem isotopic_equivalence : Equivalence (FramedLink.Isotopic (M := M)) where
  refl L := ⟨.id M, .refl _ ⟨.refl M, rfl⟩, image_id _⟩
  symm {L L'} := by
    rintro ⟨φ, ⟨H⟩, h⟩
    obtain ⟨e, he⟩ := H.prop' 1
    have he' : ∀ x, e x = H (1, x) := fun x => congrFun he x
    refine ⟨e.symm, ⟨{ toFun := fun p => H (σ p.1, e.symm p.2)
                       continuous_toFun := by fun_prop
                       map_zero_left := fun x => by simp [← he']
                       map_one_left := fun x => by simp
                       prop' := fun t => ?_ }⟩, ?_⟩
    · obtain ⟨e', he''⟩ := H.prop' (σ t)
      exact ⟨e.symm.trans e', funext fun x => congrFun he'' (e.symm x)⟩
    · have hφ : ⇑φ = ⇑e := funext fun x => by rw [he', H.apply_one]
      rw [← h, hφ]
      exact e.symm_image_image _
  trans {L L' L''} := by
    rintro ⟨φ, ⟨H⟩, h⟩ ⟨ψ, ⟨K⟩, h'⟩
    refine ⟨ψ.comp φ, ⟨{ toFun := fun p => K (p.1, H p)
                         continuous_toFun := by fun_prop
                         map_zero_left := fun x => by simp
                         map_one_left := fun x => by simp
                         prop' := fun t => ?_ }⟩, ?_⟩
    · obtain ⟨e, he⟩ := H.prop' t
      obtain ⟨e', he'⟩ := K.prop' t
      exact ⟨e.trans e', funext fun x => by
        rw [Homeomorph.trans_apply, congrFun he x, congrFun he' _]
        rfl⟩
    · rw [← h', ← h, image_image]
      rfl

/-- Framed links of one class are isotopic. -/
theorem mk_eq_mk_iff {L L' : FramedLink M} :
    (Quot.mk _ L : FramedLinkClass M) = Quot.mk _ L' ↔ L.Isotopic L' :=
  Quot.eq.trans isotopic_equivalence.eqvGen_iff

end Isotopy

section Ends

variable {F : Type*} [TopologicalSpace F]

/-- A homeomorphism of `F × (-1, 1)`, `F` compact and connected, that is isotopic to the identity
takes no point from far below to near the top. -/
theorem exists_top [CompactSpace F] [ConnectedSpace F]
    {φ : C(F × Ioo (-1 : ℝ) 1, F × Ioo (-1 : ℝ) 1)}
    (hφ : (ContinuousMap.id (F × Ioo (-1 : ℝ) 1)).HomotopicWith φ
      (fun f => ∃ e : F × Ioo (-1 : ℝ) 1 ≃ₜ F × Ioo (-1 : ℝ) 1, ⇑e = ⇑f))
    {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    ∃ d < 1, ∀ p, d < ((φ p).2 : ℝ) → c < (p.2 : ℝ) := by
  obtain ⟨H⟩ := hφ
  -- the middle part is compact, and stays below some height `d` during the isotopy
  let K : Set (I × (F × Ioo (-1 : ℝ) 1)) := univ ×ˢ (univ ×ˢ {s : Ioo (-1 : ℝ) 1 | |(s : ℝ)| ≤ c})
  have hs : IsCompact {s : Ioo (-1 : ℝ) 1 | |(s : ℝ)| ≤ c} := by
    rw [Subtype.isCompact_iff]
    have : ((↑) '' {s : Ioo (-1 : ℝ) 1 | |(s : ℝ)| ≤ c} : Set ℝ) = Icc (-c) c := by
      ext x
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop,
        exists_eq_right_right, mem_Icc, abs_le, mem_Ioo]
      exact ⟨fun h => h.1, fun h => ⟨h, by linarith [h.1, hc.2], by linarith [h.2, hc.2]⟩⟩
    rw [this]
    exact isCompact_Icc
  have hK : IsCompact K := isCompact_univ.prod (isCompact_univ.prod hs)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty F)
  have hKn : K.Nonempty := ⟨(0, x₀, ⟨0, by norm_num, by norm_num⟩), trivial, trivial, by
    simpa using hc.1⟩
  obtain ⟨z, -, hz⟩ := hK.exists_isMaxOn hKn
    (f := fun q => ((H q).2 : ℝ)) (by fun_prop)
  obtain ⟨d, hd, hd1⟩ := exists_between (H z).2.2.2
  have hKd : ∀ t p, |(p.2 : ℝ)| ≤ c → ((H (t, p)).2 : ℝ) < d := fun t p hp =>
    (hz (show (t, p) ∈ K from ⟨trivial, trivial, hp⟩)).trans_lt hd
  -- the top is connected
  let U : Set (F × Ioo (-1 : ℝ) 1) := {p | d < (p.2 : ℝ)}
  have hd0 : -1 < d := (H z).2.2.1.trans hd
  have hU : IsPreconnected U := by
    have hI : IsPreconnected {s : Ioo (-1 : ℝ) 1 | d < (s : ℝ)} := by
      refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      have : ((↑) '' {s : Ioo (-1 : ℝ) 1 | d < (s : ℝ)} : Set ℝ) = Ioo d 1 := by
        ext x
        simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop,
          exists_eq_right_right, mem_Ioo]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩
      rw [this]
      exact isPreconnected_Ioo
    have : U = univ ×ˢ {s : Ioo (-1 : ℝ) 1 | d < (s : ℝ)} := by
      ext p
      simp [U]
    rw [this]
    exact isPreconnected_univ.prod hI
  -- at each time the points that go to the top all lie above, or all below
  let S₁ : Set I := {t | ∃ p, c < (p.2 : ℝ) ∧ d < ((H (t, p)).2 : ℝ)}
  let S₂ : Set I := {t | ∃ p, (p.2 : ℝ) < -c ∧ d < ((H (t, p)).2 : ℝ)}
  have h₁ : IsOpen S₁ := by
    have : S₁ =
        ⋃ p : {p : F × Ioo (-1 : ℝ) 1 // c < (p.2 : ℝ)}, {t | d < ((H (t, p.1)).2 : ℝ)} := by
      ext t
      simp [S₁]
    rw [this]
    exact isOpen_iUnion fun p => isOpen_lt continuous_const (by fun_prop)
  have h₂ : IsOpen S₂ := by
    have : S₂ =
        ⋃ p : {p : F × Ioo (-1 : ℝ) 1 // (p.2 : ℝ) < -c}, {t | d < ((H (t, p.1)).2 : ℝ)} := by
      ext t
      simp [S₂]
    rw [this]
    exact isOpen_iUnion fun p => isOpen_lt continuous_const (by fun_prop)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro t ⟨p, hp, hpd⟩ ⟨q, hq, hqd⟩
    obtain ⟨e, he⟩ := H.prop' t
    have he' : ∀ x, e x = H (t, x) := fun x => congrFun he x
    have hV : IsPreconnected (e.symm '' U) := hU.image _ e.symm.continuous.continuousOn
    have hsub : e.symm '' U ⊆ {p | c < (p.2 : ℝ)} ∪ {p | (p.2 : ℝ) < -c} := by
      rintro _ ⟨x, hx, rfl⟩
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
      have := hKd t (e.symm x) (abs_le.2 ⟨h.2, h.1⟩)
      rw [← he', Homeomorph.apply_symm_apply] at this
      exact lt_asymm this hx
    have hpV : p ∈ e.symm '' U := ⟨e p, by
      show d < ((e p).2 : ℝ)
      rwa [he'], e.symm_apply_apply p⟩
    have hqV : q ∈ e.symm '' U := ⟨e q, by
      show d < ((e q).2 : ℝ)
      rwa [he'], e.symm_apply_apply q⟩
    obtain ⟨x, -, hx₁, hx₂⟩ := hV _ _ (isOpen_lt continuous_const (by fun_prop))
      (isOpen_lt (by fun_prop) continuous_const) hsub ⟨p, hpV, hp⟩ ⟨q, hqV, hq⟩
    have hx₁' : c < (x.2 : ℝ) := hx₁
    have hx₂' : (x.2 : ℝ) < -c := hx₂
    linarith [hc.1]
  have hcov : univ ⊆ S₁ ∪ S₂ := by
    intro t _
    obtain ⟨e, he⟩ := H.prop' t
    have he' : ∀ x, e x = H (t, x) := fun x => congrFun he x
    obtain ⟨m, hm, hm1⟩ := exists_between hd1
    let y : F × Ioo (-1 : ℝ) 1 := (x₀, ⟨m, by linarith, hm1⟩)
    have hy : ((H (t, e.symm y)).2 : ℝ) = m := by rw [← he', e.apply_symm_apply]
    by_cases h : |((e.symm y).2 : ℝ)| ≤ c
    · exact absurd (hKd t _ h) (by rw [hy]; exact lt_asymm hm)
    · rcases lt_abs.1 (not_le.1 h) with h' | h'
      · exact Or.inl ⟨_, h', by rwa [hy]⟩
      · exact Or.inr ⟨_, by linarith, by rwa [hy]⟩
  have h0 : (0 : I) ∈ S₁ := by
    obtain ⟨m, hm, hm1⟩ := exists_between (max_lt hc.2 hd1)
    refine ⟨(x₀, ⟨m, by linarith [le_max_right c d], hm1⟩), (le_max_left c d).trans_lt hm, ?_⟩
    rw [H.apply_zero]
    exact (le_max_right c d).trans_lt hm
  have hall : univ ⊆ S₁ := isPreconnected_univ.subset_left_of_subset_union h₁ h₂ hdisj hcov
    ⟨0, trivial, h0⟩
  refine ⟨d, hd1, fun p hp => ?_⟩
  by_contra h
  rw [← H.apply_one] at hp
  have hpc : (p.2 : ℝ) < -c := by
    by_contra h'
    exact lt_asymm hp (hKd 1 p (abs_le.2 ⟨not_lt.1 h', not_lt.1 h⟩))
  exact Set.disjoint_left.1 hdisj (hall (mem_univ 1)) ⟨p, hpc, hp⟩

end Ends

/-- The thickened torus `(S¹ × S¹) × (-1, 1)`. -/
abbrev Thick : Type := (Circle × Circle) × Ioo (-1 : ℝ) 1

/-- The direction of a non-zero complex number. -/
theorem coe_exp_arg {w : ℂ} (hw : w ≠ 0) : (Circle.exp (Complex.arg w) : ℂ) = w / ‖w‖ := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [Circle.coe_exp, eq_div_iff (by simpa using hw), mul_comm]
  exact h

/-- The direction of a loop of non-zero complex numbers is a loop. -/
theorem exists_direction {v : Circle → ℂ} (hv : Continuous v) (h0 : ∀ z, v z ≠ 0) :
    ∃ f : C(Circle, Circle), ∀ z, (f z : ℂ) = v z / ‖v z‖ :=
  ⟨⟨fun z => Circle.exp (Complex.arg (v z)), continuous_induced_rng.2
    ((hv.div (by fun_prop) fun z => by simpa using h0 z).congr
      fun z => (coe_exp_arg (h0 z)).symm)⟩, fun z => coe_exp_arg (h0 z)⟩

/-- The directions of a family of loops of non-zero complex numbers have one degree. -/
theorem degree_direction_eq {u : I × Circle → ℂ} (hu : Continuous u) (h0 : ∀ p, u p ≠ 0)
    {f g : C(Circle, Circle)} (hf : ∀ z, (f z : ℂ) = u (0, z) / ‖u (0, z)‖)
    (hg : ∀ z, (g z : ℂ) = u (1, z) / ‖u (1, z)‖) : Circle.degree f = Circle.degree g := by
  refine Circle.degree_eq_of_homotopic
    ⟨{ toFun := fun p => Circle.exp (Complex.arg (u p))
       continuous_toFun := ?_
       map_zero_left := fun z => Circle.ext ?_
       map_one_left := fun z => Circle.ext ?_ }⟩
  · exact continuous_induced_rng.2 ((hu.div (by fun_prop) fun p => by simpa using h0 p).congr
      fun p => (coe_exp_arg (h0 p)).symm)
  · rw [hf]
    exact coe_exp_arg (h0 _)
  · rw [hg]
    exact coe_exp_arg (h0 _)

/-- The two coordinate curves of the torus at two heights cannot change places: no homeomorphism
isotopic to the identity takes the first curve at the height `-1/2` and the second at the height
`1/2` into a union of two sets, the first above height zero and without loops around the second
factor, the second below height zero and without loops around the first. -/
theorem not_exchange {φ : C(Thick, Thick)}
    (hφ : (ContinuousMap.id Thick).HomotopicWith φ (fun f => ∃ e : Thick ≃ₜ Thick, ⇑e = ⇑f))
    {a b : C(Circle, Thick)} (ha : ∀ z, (a z).1 = (z, 1) ∧ ((a z).2 : ℝ) = -(1 / 2))
    (hb : ∀ z, (b z).1 = (1, z) ∧ ((b z).2 : ℝ) = 1 / 2)
    {S T : Set Thick} (hS : ∀ p ∈ S, 0 < (p.2 : ℝ)) (hT : ∀ p ∈ T, (p.2 : ℝ) < 0)
    (hS' : ∀ γ : C(Circle, Thick), (∀ z, γ z ∈ S) →
      Circle.degree ⟨fun z => (γ z).1.2, by fun_prop⟩ = 0)
    (hT' : ∀ γ : C(Circle, Thick), (∀ z, γ z ∈ T) →
      Circle.degree ⟨fun z => (γ z).1.1, by fun_prop⟩ = 0) :
    ¬ ((∀ z, φ (a z) ∈ S ∪ T) ∧ ∀ z, φ (b z) ∈ S ∪ T) := by
  rintro ⟨hφa, hφb⟩
  -- loops and their images have the same degrees
  have hdeg : ∀ (q : C(Thick, Circle)) (γ : C(Circle, Thick)),
      Circle.degree (q.comp (φ.comp γ)) = Circle.degree (q.comp γ) := by
    intro q γ
    obtain ⟨H⟩ := hφ
    exact (Circle.degree_eq_of_homotopic (ContinuousMap.Homotopic.comp (.refl q)
      (ContinuousMap.Homotopic.comp ⟨H.toHomotopy⟩ (.refl γ)))).symm
  let x : C(Thick, Circle) := ⟨fun p => p.1.1, by fun_prop⟩
  let y : C(Thick, Circle) := ⟨fun p => p.1.2, by fun_prop⟩
  -- the image of a loop lies in one of the two sets
  have side : ∀ γ : C(Circle, Thick), (∀ z, γ z ∈ S ∪ T) →
      (∀ z, γ z ∈ S) ∨ ∀ z, γ z ∈ T := by
    intro γ hγ
    have h := isPreconnected_univ (α := Circle) _ _
      (isOpen_lt continuous_const (by fun_prop : Continuous fun z => ((γ z).2 : ℝ)))
      (isOpen_lt (by fun_prop : Continuous fun z => ((γ z).2 : ℝ)) continuous_const)
      (fun z _ => (hγ z).imp (hS _) (hT _))
    by_contra hne
    rw [not_or, not_forall, not_forall] at hne
    obtain ⟨⟨z, hz⟩, w, hw⟩ := hne
    obtain ⟨v, -, hv, hv'⟩ := h ⟨w, trivial, hS _ ((hγ w).resolve_right hw)⟩
      ⟨z, trivial, hT _ ((hγ z).resolve_left hz)⟩
    exact lt_asymm (show 0 < ((γ v).2 : ℝ) from hv) (show ((γ v).2 : ℝ) < 0 from hv')
  have ha1 : Circle.degree (x.comp a) = 1 := by
    rw [← Circle.degree_id]
    exact congrArg _ (ContinuousMap.ext fun z => congrArg Prod.fst (ha z).1)
  have hb1 : Circle.degree (y.comp b) = 1 := by
    rw [← Circle.degree_id]
    exact congrArg _ (ContinuousMap.ext fun z => congrArg Prod.snd (hb z).1)
  have hφa' : ∀ z, 0 < ((φ (a z)).2 : ℝ) := by
    rcases side (φ.comp a) hφa with h | h
    · exact fun z => hS _ (h z)
    · have := (hdeg x a).symm.trans (hT' _ h)
      rw [ha1] at this
      exact absurd this one_ne_zero
  have hφb' : ∀ z, ((φ (b z)).2 : ℝ) < 0 := by
    rcases side (φ.comp b) hφb with h | h
    · have := (hdeg y b).symm.trans (hS' _ h)
      rw [hb1] at this
      exact absurd this one_ne_zero
    · exact fun z => hT _ (h z)
  -- push the image of the first curve to the top, and pull the motion back
  obtain ⟨d, hd, hd'⟩ := exists_top hφ (c := 1 / 2) (by norm_num)
  obtain ⟨m, hm, hm1⟩ := exists_between (max_lt hd one_pos)
  have hdm : d < m := (le_max_left _ _).trans_lt hm
  have hm0 : 0 < m := (le_max_right _ _).trans_lt hm
  have ⟨H⟩ := hφ
  obtain ⟨e, he⟩ := H.prop' 1
  have he' : ∀ p, e p = φ p := fun p => (congrFun he p).trans (H.apply_one p)
  have hh : ∀ p : I × Circle, (1 - (p.1 : ℝ)) * ((φ (a p.2)).2 : ℝ) + p.1 * m ∈ Ioo (-1 : ℝ) 1 ∧
      0 < (1 - (p.1 : ℝ)) * ((φ (a p.2)).2 : ℝ) + p.1 * m := by
    intro p
    have h1 := hφa' p.2
    have h2 := (φ (a p.2)).2.2.2
    have h3 := p.1.2.1
    have h4 := p.1.2.2
    have h5 : 0 < (1 - (p.1 : ℝ)) * ((φ (a p.2)).2 : ℝ) + p.1 * m := by
      rcases h3.eq_or_lt with h | h
      · rw [← h]
        simpa using h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1.le) (mul_pos h hm0)
    have h6 : m ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hm1⟩
    have h7 := convex_Ioo (-1 : ℝ) 1 (φ (a p.2)).2.2 h6 (sub_nonneg.2 h4) h3 (by ring)
    exact ⟨by simpa using h7, h5⟩
  let κ : C(I × Circle, Thick) :=
    ⟨fun p => e.symm ((φ (a p.2)).1, ⟨_, (hh p).1⟩), by fun_prop⟩
  have hκ : ∀ p, φ (κ p) = ((φ (a p.2)).1, ⟨_, (hh p).1⟩) := fun p => by
    rw [← he']
    exact e.apply_symm_apply _
  have hκ0 : ∀ z, κ (0, z) = a z := fun z => by
    refine e.injective ?_
    rw [he', he', hκ]
    exact Prod.ext rfl (Subtype.ext (by simp))
  have hκ1 : ∀ z, 1 / 2 < ((κ (1, z)).2 : ℝ) := fun z => by
    refine hd' _ ?_
    rw [hκ]
    simpa using hdm
  -- the winding around the second curve
  let u : I × Circle → ℂ := fun p =>
    (Real.exp ((κ p).2 - 1 / 2) : ℂ) * ((κ p).1.1 : ℂ) - 1
  have hu : Continuous u := by fun_prop
  have hu0 : ∀ p, u p ≠ 0 := by
    intro p hp
    have h1 : (Real.exp ((κ p).2 - 1 / 2) : ℂ) * ((κ p).1.1 : ℂ) = 1 := sub_eq_zero.1 hp
    have h2 := congrArg (‖·‖) h1
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_one,
      Real.norm_eq_abs, Real.abs_exp, Real.exp_eq_one_iff] at h2
    rw [h2, Real.exp_zero, Complex.ofReal_one, one_mul] at h1
    have h3 : κ p = b (κ p).1.2 := by
      refine Prod.ext ?_ (Subtype.ext (by rw [(hb _).2]; linarith))
      rw [(hb _).1]
      exact Prod.ext (Circle.ext (by simpa using h1)) rfl
    have h4 := hφb' (κ p).1.2
    rw [← h3, hκ] at h4
    exact lt_asymm h4 (hh p).2
  obtain ⟨f₀, hf₀⟩ := exists_direction (v := fun z => u (0, z)) (by fun_prop) fun z => hu0 _
  obtain ⟨f₁, hf₁⟩ := exists_direction (v := fun z => u (1, z)) (by fun_prop) fun z => hu0 _
  have h01 := degree_direction_eq hu hu0 hf₀ hf₁
  have h0 : Circle.degree f₀ = 0 := by
    rw [← Circle.degree_const (-1)]
    refine degree_direction_eq (u := fun p => (1 - (p.1 : ℂ)) * u (0, p.2) - p.1) (by fun_prop)
      (fun p hp => ?_) (fun z => ?_) fun z => ?_
    · have h1 : u (0, p.2) = (Real.exp (-1) : ℂ) * p.2 - 1 := by
        simp only [u, hκ0, (ha p.2).1, (ha p.2).2]
        norm_num
      have h2 := congrArg Complex.re hp
      rw [h1] at h2
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.one_re, Complex.one_im, Complex.sub_im, Complex.zero_re, sub_self] at h2
      have h3 : (p.2 : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans (Circle.norm_coe _).le
      have h4 : Real.exp (-1) * (p.2 : ℂ).re < 1 :=
        (mul_le_of_le_one_right (Real.exp_pos _).le h3).trans_lt
          ((Real.exp_lt_exp.2 (by norm_num : (-1 : ℝ) < 0)).trans_eq Real.exp_zero)
      have h5 := p.1.2.1
      have h6 := p.1.2.2
      nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h4.le)]
    · simpa using hf₀ z
    · simp
  have h1 : Circle.degree f₁ = Circle.degree (x.comp (κ.comp ⟨fun z => (1, z), by fun_prop⟩)) := by
    refine degree_direction_eq (u := fun p => (Real.exp ((κ (1, p.2)).2 - 1 / 2) : ℂ) *
      ((κ (1, p.2)).1.1 : ℂ) - (1 - (p.1 : ℂ))) (by fun_prop) (fun p hp => ?_) (fun z => ?_)
        fun z => ?_
    · have h1 := congrArg (‖·‖) (sub_eq_zero.1 hp)
      have h2 : ‖(1 : ℂ) - ((p.1 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 p.1.2.2)]
        linarith [p.1.2.1]
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Real.abs_exp] at h1
      have h3 := Real.one_lt_exp_iff.2 (sub_pos.2 (hκ1 p.2))
      linarith
    · exact (hf₁ z).trans (by simp [u])
    · have h : (Real.exp ((κ (1, z)).2 - 1 / 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
      simp only [Icc.coe_one, Complex.ofReal_one, sub_self, sub_zero, norm_mul, Circle.norm_coe,
        mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_div_cancel_left₀ _ h).symm
  have h2 : Circle.degree (x.comp (κ.comp ⟨fun z => (1, z), by fun_prop⟩)) = 1 := by
    rw [← hdeg, ← ha1, ← hdeg x a]
    exact congrArg _ (ContinuousMap.ext fun z => congrArg (fun p => p.1.1) (hκ (1, z)))
  rw [h0, h1, h2] at h01
  exact zero_ne_one h01

/-- The height `1/2` or `-1/2`. -/
def height (up : Bool) : ℝ := if up then 1 / 2 else -(1 / 2)

/-- The two heights have one absolute value. -/
theorem abs_height (up : Bool) : |height up| = 1 / 2 := by
  cases up <;> norm_num [height, abs_of_pos]

/-- The tube around one of the coordinate curves `{(z, 1)}` and `{(1, z)}` of the torus, placed at
the height `1/2` or `-1/2` of the thickened torus. -/
def tube (second up : Bool) : C(Circle × I × I, Thick) where
  toFun p := (if second then (Circle.exp ((p.2.1 - 1 / 2) / 2), p.1)
      else (p.1, Circle.exp ((p.2.1 - 1 / 2) / 2)),
    ⟨height up + (p.2.2 - 1 / 2) / 2, by
      have h := abs_le.1 (abs_height up).le
      constructor <;> linarith [p.2.2.2.1, p.2.2.2.2, h.1, h.2]⟩)
  continuous_toFun := by
    cases second <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

/-- Short arcs of the circle are parametrised injectively. -/
theorem exp_injective {s t : I}
    (h : Circle.exp (((s : ℝ) - 1 / 2) / 2) = Circle.exp (((t : ℝ) - 1 / 2) / 2)) : s = t := by
  have h1 := congrArg (fun z : Circle => Complex.arg z) h
  have hp := Real.two_le_pi
  have key : ∀ r : I, Complex.arg (Circle.exp (((r : ℝ) - 1 / 2) / 2)) = ((r : ℝ) - 1 / 2) / 2 :=
    fun r => Circle.arg_exp (by linarith [r.2.1]) (by linarith [r.2.2])
  simp only [key] at h1
  exact Subtype.ext (by linarith)

/-- The tubes are embedded. -/
theorem tube_injective (second up : Bool) : Function.Injective (tube second up) := by
  rintro ⟨θ, s, u⟩ ⟨θ', s', u'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hu : u = u' := Subtype.ext (by
    have := congrArg Subtype.val h2
    simp only at this
    linarith)
  cases second
  · obtain ⟨h3, h4⟩ := Prod.mk.inj h1
    exact Prod.ext h3 (Prod.ext (exp_injective h4) hu)
  · obtain ⟨h3, h4⟩ := Prod.mk.inj h1
    exact Prod.ext h4 (Prod.ext (exp_injective h3) hu)

/-- One coordinate curve of the torus at one of the two heights, framed by a band parallel to the
torus. -/
def curve (second up : Bool) : FramedLink Thick where
  ι := Unit
  toFun _ := tube second up
  injective _ _ h := Prod.ext rfl (tube_injective second up h)

/-- Both coordinate curves of the torus, the first at the height `1/2` or `-1/2` and the second at
the other. -/
def curves (up : Bool) : FramedLink Thick where
  ι := Bool
  toFun b := tube b (b ^^ up)
  injective := by
    rintro ⟨b, x⟩ ⟨b', x'⟩ h
    have h' : b = b' := by
      have := congrArg (fun p : Thick => (p.2 : ℝ)) h
      by_contra hne
      obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      simp only [tube, ContinuousMap.coe_mk] at this
      have h1 := x.2.2.2.1
      have h2 := x.2.2.2.2
      have h3 := x'.2.2.2.1
      have h4 := x'.2.2.2.2
      cases b <;> cases up <;> simp [height] at this <;> linarith
    subst h'
    exact Prod.ext rfl (tube_injective _ _ h)

/-- The band around a curve lies at the height of the curve. -/
theorem height_of_mem_ribbon {second up : Bool} {p : Thick} (hp : p ∈ (curve second up).ribbon) :
    (p.2 : ℝ) = height up := by
  obtain ⟨k, θ, s, rfl⟩ := hp
  simp [curve, tube]

/-- The bands around the two curves are the bands around each. -/
theorem ribbon_curves (up : Bool) :
    (curves up).ribbon = (curve false up).ribbon ∪ (curve true !up).ribbon := by
  ext p
  constructor
  · rintro ⟨b, θ, s, rfl⟩
    cases b
    · exact Or.inl ⟨(), θ, s, by simp [curve, curves]⟩
    · exact Or.inr ⟨(), θ, s, by simp [curve, curves]⟩
  · rintro (⟨-, θ, s, rfl⟩ | ⟨-, θ, s, rfl⟩)
    · exact ⟨false, θ, s, by simp [curve, curves]⟩
    · exact ⟨true, θ, s, by simp [curve, curves]⟩

/-- Loops in the band around the first curve do not wind around the second factor, and loops in the
band around the second do not wind around the first. -/
theorem degree_curve {second up : Bool} {γ : C(Circle, Thick)}
    (hγ : ∀ z, γ z ∈ (curve second up).ribbon) {f : C(Circle, Circle)}
    (hf : ∀ z, f z = if second then (γ z).1.1 else (γ z).1.2) : Circle.degree f = 0 := by
  have hre : ∀ z, 0 < (f z : ℂ).re := by
    intro z
    obtain ⟨k, θ, s, h⟩ := hγ z
    have h1 : f z = Circle.exp (((FramedLink.band s : ℝ) - 1 / 2) / 2) := by
      rw [hf, ← h]
      cases second <;> rfl
    rw [h1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have h2 := (FramedLink.band s).2.1
    have h3 := (FramedLink.band s).2.2
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  rw [← Circle.degree_const 1]
  refine degree_direction_eq (u := fun p => (1 - (p.1 : ℂ)) * f p.2 + p.1) (by fun_prop)
    (fun p hp => ?_) (fun z => ?_) fun z => ?_
  · have h1 := congrArg Complex.re hp
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero,
      Complex.zero_re] at h1
    have h2 := p.1.2.1
    have h3 := p.1.2.2
    rcases h2.eq_or_lt with h | h
    · rw [← h] at h1
      linarith [hre p.2]
    · linarith [mul_nonneg (sub_nonneg.2 h3) (hre p.2).le]
  · simp [Circle.norm_coe]
  · simp

/-- **Two curves on the torus do not change places.** If a framed link lies above the height zero
and is isotopic to the first coordinate curve, and another lies below and is isotopic to the second,
then their union is not isotopic to the two curves with the second above the first. -/
theorem not_isotopic_curves {L₁ L₂ L : FramedLink Thick}
    (h₁ : ∀ p ∈ L₁.ribbon, 0 < (p.2 : ℝ)) (h₂ : ∀ p ∈ L₂.ribbon, (p.2 : ℝ) < 0)
    (h : L.ribbon = L₁.ribbon ∪ L₂.ribbon) {up down : Bool} (i₁ : (curve false up).Isotopic L₁)
    (i₂ : (curve true down).Isotopic L₂) : ¬ (curves false).Isotopic L := by
  rintro ⟨φ, hφ, hL⟩
  have core : ∀ b : Bool, ∃ c : C(Circle, Thick),
      (∀ z, (c z).1 = (if b then (1, z) else (z, 1)) ∧ ((c z).2 : ℝ) = height b) ∧
        ∀ z, c z ∈ (curves false).ribbon := by
    intro b
    refine ⟨(curves false).core b, fun z => ⟨?_, ?_⟩, fun z => ⟨b, z, ⟨1 / 2, by norm_num,
      by norm_num⟩, ?_⟩⟩
    · cases b <;> simp [FramedLink.core, curves, tube]
    · simp [FramedLink.core, curves, tube]
    · rw [show FramedLink.band ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨1 / 2, by norm_num, by norm_num⟩
        from Subtype.ext (by norm_num [FramedLink.band])]
      rfl
  obtain ⟨a, ha, ha'⟩ := core false
  obtain ⟨b, hb, hb'⟩ := core true
  -- loops in the image of a band wind as loops in the band
  have hdeg : ∀ {second up : Bool} {K : FramedLink Thick},
      (curve second up).Isotopic K →
      ∀ γ : C(Circle, Thick), (∀ z, γ z ∈ K.ribbon) →
        Circle.degree ⟨fun z => if second then (γ z).1.1 else (γ z).1.2, by
          cases second <;> simp <;> fun_prop⟩ = 0 := by
    rintro second up K ⟨ψ, ⟨H⟩, hK⟩ γ hγ
    obtain ⟨e, he⟩ := H.prop' 1
    have he' : ∀ p, e p = ψ p := fun p => (congrFun he p).trans (H.apply_one p)
    let q : C(Thick, Circle) :=
      ⟨fun p => if second then p.1.1 else p.1.2, by cases second <;> simp <;> fun_prop⟩
    let δ : C(Circle, Thick) := (e.symm : C(_, _)).comp γ
    have hδ : ∀ z, δ z ∈ (curve second up).ribbon := by
      intro z
      have h1 := hγ z
      rw [← hK] at h1
      obtain ⟨p, hp, h2⟩ := h1
      rwa [show δ z = p from e.symm_apply_eq.2 (by rw [he', h2])]
    rw [← degree_curve hδ (f := q.comp δ) fun z => rfl]
    refine (Circle.degree_eq_of_homotopic ?_).symm
    have h3 : (q.comp ψ).comp δ = ⟨fun z => if second then (γ z).1.1 else (γ z).1.2, by
        cases second <;> simp <;> fun_prop⟩ := ContinuousMap.ext fun z => by
      have h4 : ψ (δ z) = γ z := by rw [← he']; exact e.apply_symm_apply _
      simp only [ContinuousMap.comp_apply, h4]
      rfl
    rw [← h3]
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.comp (.refl q) ⟨H.toHomotopy⟩)
      (.refl δ)
  refine not_exchange hφ (a := a) (b := b) (fun z => by simpa [height] using ha z)
    (fun z => by simpa [height] using hb z) h₁ h₂ (fun γ hγ => hdeg i₁ γ hγ)
    (fun γ hγ => hdeg i₂ γ hγ) ⟨fun z => ?_, fun z => ?_⟩
  · rw [← h, ← hL]
    exact mem_image_of_mem _ (ha' z)
  · rw [← h, ← hL]
    exact mem_image_of_mem _ (hb' z)

/-! ### The addition of velocities moves and orients the thickened torus -/

/-- The sum of two velocities is a velocity. -/
theorem velocity_mem (s t : Ioo (-1 : ℝ) 1) :
    ((s : ℝ) + t) / (1 + s * t) ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨s, hs, hs'⟩ := s
  obtain ⟨t, ht, ht'⟩ := t
  have h : 0 < 1 + s * t := by nlinarith
  constructor
  · rw [lt_div_iff₀ h]
    nlinarith
  · rw [div_lt_one h]
    nlinarith

/-- The denominator in the addition of velocities is positive. -/
theorem velocity_pos (s t : Ioo (-1 : ℝ) 1) : 0 < 1 + (s : ℝ) * t := by
  obtain ⟨s, hs, hs'⟩ := s
  obtain ⟨t, ht, ht'⟩ := t
  show 0 < 1 + s * t
  nlinarith

/-- The group of velocities: the interval `(-1, 1)` with the addition of collinear velocities of
special relativity. -/
@[reducible] def velocityGroup : Group (Ioo (-1 : ℝ) 1) where
  mul s t := ⟨((s : ℝ) + t) / (1 + s * t), velocity_mem s t⟩
  one := ⟨0, by norm_num⟩
  inv s := ⟨-s, by linarith [s.2.2], by linarith [s.2.1]⟩
  mul_assoc r s t := by
    refine Subtype.ext ?_
    have h1 := velocity_pos r s
    have h2 := velocity_pos s t
    have h3 := velocity_pos ⟨_, velocity_mem r s⟩ t
    have h4 := velocity_pos r ⟨_, velocity_mem s t⟩
    show (((r : ℝ) + s) / (1 + r * s) + t) / (1 + ((r : ℝ) + s) / (1 + r * s) * t) =
      ((r : ℝ) + (s + t) / (1 + s * t)) / (1 + r * ((s + t) / (1 + s * t)))
    rw [div_eq_div_iff h3.ne' h4.ne']
    field_simp
    ring
  one_mul s := Subtype.ext (by show (0 + (s : ℝ)) / (1 + 0 * s) = s; simp)
  mul_one s := Subtype.ext (by show ((s : ℝ) + 0) / (1 + s * 0) = s; simp)
  inv_mul_cancel s := Subtype.ext (by show (-(s : ℝ) + s) / _ = 0; simp)

/-- The addition of velocities is continuous. -/
theorem continuous_velocity {X : Type*} [TopologicalSpace X] {f g : X → Ioo (-1 : ℝ) 1}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x =>
      (⟨((f x : ℝ) + g x) / (1 + f x * g x), velocity_mem _ _⟩ : Ioo (-1 : ℝ) 1) :=
  Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop)
    fun _ => (velocity_pos _ _).ne') _

/-- The homeomorphism of the thickened torus that adds a fixed velocity to every height. -/
def boost (v : Ioo (-1 : ℝ) 1) : Thick ≃ₜ Thick where
  toFun p := (p.1, ⟨((v : ℝ) + p.2) / (1 + v * p.2), velocity_mem _ _⟩)
  invFun p := (p.1, ⟨((velocityGroup.inv v : ℝ) + p.2) / (1 + velocityGroup.inv v * p.2),
    velocity_mem _ _⟩)
  left_inv p := Prod.ext rfl (@inv_mul_cancel_left _ velocityGroup v p.2)
  right_inv p := Prod.ext rfl (@mul_inv_cancel_left _ velocityGroup v p.2)
  continuous_toFun := continuous_fst.prodMk (continuous_velocity continuous_const continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_velocity continuous_const continuous_snd)

/-- A framed link is isotopic to its image under the addition of a velocity. -/
theorem exists_isotopic_boost (v : Ioo (-1 : ℝ) 1) (L : FramedLink Thick) :
    ∃ L', L.Isotopic L' ∧ L'.ribbon = boost v '' L.ribbon := by
  have hv : ∀ t : I, (t : ℝ) * v ∈ Ioo (-1 : ℝ) 1 := fun t => abs_lt.1 (by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans_lt (abs_lt.2 v.2))
  let L' : FramedLink Thick :=
    { ι := L.ι
      toFun := fun k => (boost v : C(Thick, Thick)).comp (L.toFun k)
      injective := fun _ _ h => L.injective ((boost v).injective h) }
  have hL' : L'.ribbon = boost v '' L.ribbon := by
    ext p
    constructor
    · rintro ⟨k, θ, s, rfl⟩
      exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
      exact ⟨k, θ, s, rfl⟩
  refine ⟨L', ⟨(boost v : C(Thick, Thick)),
    ⟨{ toFun := fun p => boost ⟨p.1 * v, hv p.1⟩ p.2
       continuous_toFun := (continuous_fst.comp continuous_snd).prodMk (continuous_velocity
         (f := fun p : I × Thick => ⟨(p.1 : ℝ) * v, hv p.1⟩) (by fun_prop) (by fun_prop))
       map_zero_left := fun p => Prod.ext rfl (Subtype.ext (by simp [boost]))
       map_one_left := fun p => Prod.ext rfl (Subtype.ext (by simp [boost]))
       prop' := fun t => ⟨boost ⟨t * v, hv t⟩, rfl⟩ }⟩, hL'.symm⟩, hL'⟩

/-- The two curves can be moved together to one side of the height zero. -/
theorem exists_isotopic_side (up : Bool) : ∃ L₁ L₂ L : FramedLink Thick,
    (curve false false).Isotopic L₁ ∧ (curve true true).Isotopic L₂ ∧
      (curves false).Isotopic L ∧ L.ribbon = L₁.ribbon ∪ L₂.ribbon ∧
        ∀ p ∈ L.ribbon, 0 < height up * p.2 := by
  let v : Ioo (-1 : ℝ) 1 := ⟨9 / 5 * height up, by cases up <;> norm_num [height],
    by cases up <;> norm_num [height]⟩
  obtain ⟨L₁, h₁, h₁'⟩ := exists_isotopic_boost v (curve false false)
  obtain ⟨L₂, h₂, h₂'⟩ := exists_isotopic_boost v (curve true true)
  obtain ⟨L, h, h'⟩ := exists_isotopic_boost v (curves false)
  refine ⟨L₁, L₂, L, h₁, h₂, h, by rw [h', ribbon_curves, image_union, h₁', h₂']; rfl, ?_⟩
  rw [h', ribbon_curves]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (p.2 : ℝ) = height b :=
    hp.elim (fun h => ⟨_, height_of_mem_ribbon h⟩) fun h => ⟨_, height_of_mem_ribbon h⟩
  show 0 < height up * (((v : ℝ) + p.2) / (1 + v * p.2))
  rw [hb]
  cases up <;> cases b <;> norm_num [height, v]

/-- The inclusion of the interval in the line is smooth. -/
theorem contMDiff_coe_Ioo : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ((↑) : Ioo (-1 : ℝ) 1 → ℝ) :=
  contMDiff_subtype_val (U := OpenInterval.opens (-1) 1)

/-- The addition of velocities is smooth. -/
theorem lieGroup_velocity (n : WithTop ℕ∞) (hn : n ≤ ∞) :
    @LieGroup ℝ _ ℝ _ ℝ _ _ 𝓘(ℝ, ℝ) n (Ioo (-1 : ℝ) 1) velocityGroup _ _ := by
  let _ := velocityGroup
  have h : LieGroup 𝓘(ℝ, ℝ) ∞ (Ioo (-1 : ℝ) 1) :=
    { contMDiff_mul := by
        refine (ContMDiff.subtypeVal_comp_iff (OpenInterval.opens (-1) 1) _).1 ?_
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun p : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 => (p.1 : ℝ)) :=
          contMDiff_coe_Ioo.comp contMDiff_fst
        have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun p : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 => (p.2 : ℝ)) :=
          contMDiff_coe_Ioo.comp contMDiff_snd
        exact (h1.add h2).div₀ (contMDiff_const.add (h1.mul h2)) fun p => (velocity_pos _ _).ne'
      contMDiff_inv := (ContMDiff.subtypeVal_comp_iff (OpenInterval.opens (-1) 1) _).1
        contMDiff_coe_Ioo.neg }
  exact LieGroup.of_le hn

/-- The orientation of the thickened torus by the left-invariant frame of a Lie group. -/
def orientation :
    ManifoldOrientation (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × Ioo (-1 : ℝ) 1) :=
  let _ := velocityGroup
  have := lieGroup_velocity (minSmoothness ℝ 3) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  ManifoldOrientation.ofLieGroup _ _

end TorusCurves
