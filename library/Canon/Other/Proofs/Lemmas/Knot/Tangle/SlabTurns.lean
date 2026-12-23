import Canon.Other.Proofs.Lemmas.Knot.Tangle.PictureUniqueness
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.WallTube
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabRelabelTangle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Turns along pieces of slab bands

The turns of a field are counted by continuous logarithms of its normal coordinates. The change of
such a logarithm along a piece of a band does not depend on the parameter or the direction, nor on
a change of the coordinates that stays off the negative multiples, and the changes along pieces
that tile a period add up.

## Main results

* `Canon.IsSlabBand.exists_paramLift`
* `Canon.sub_eq_sum_of_tiling`
* `Canon.sub_eq_sub_of_lift`
-/

noncomputable section

open scoped ContDiff Real ComplexConjugate Topology
open Set Filter Complex Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Logarithms of functions whose ratio stays off the negative numbers and is the same at both
ends change alike. -/
lemma sub_eq_sub_of_ratio {p q : ℝ} (hpq : p ≤ q) {A B : ℝ → ℂ} (hA : ContinuousOn A (Icc p q))
    (hB : ContinuousOn B (Icc p q)) (hr : ∀ t ∈ Icc p q, exp (A t - B t) ∈ slitPlane)
    (he : exp (A p - B p) = exp (A q - B q)) : A q - A p = B q - B p := by
  have : PreconnectedSpace (Icc p q) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hF : Continuous fun t : Icc p q => A t - B t := (hA.domRestrict).sub hB.domRestrict
  have h := WallTube.sub_eq_of_exp_eq hF (hF.cexp.clog fun t => hr t t.2)
    (fun t => (exp_log (exp_ne_zero _)).symm) ⟨q, hpq, le_rfl⟩ ⟨p, le_rfl, hpq⟩
  simp only [he] at h
  linear_combination h

/-- A logarithm of a function that has one value at the ends of intervals tiling an interval, and
where they overlap, changes by the sum of its changes along them. -/
lemma sub_eq_sum_of_tiling {ι : Type*} [Fintype ι] {θ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hθ : ContinuousOn θ (Icc a b)) {p q : ι → ℝ}
    (hpq : ∀ i, a ≤ p i ∧ p i ≤ q i ∧ q i ≤ b)
    (hcover : ∀ t ∈ Icc a b, ∃ i, t ∈ Icc (p i) (q i))
    (hend : ∀ i, exp (θ (p i)) = exp (θ a) ∧ exp (θ (q i)) = exp (θ a))
    (hmeet : ∀ i j, i ≠ j → ∀ t ∈ Icc (p i) (q i), t ∈ Icc (p j) (q j) → exp (θ t) = exp (θ a)) :
    θ b - θ a = ∑ i, (θ (q i) - θ (p i)) := by
  classical
  set clamp : ι → ℝ → ℝ := fun i t => max (p i) (min (q i) t)
  have hclamp : ∀ i t, clamp i t ∈ Icc a b := fun i t =>
    ⟨(hpq i).1.trans (le_max_left _ _), max_le ((hpq i).2.1.trans (hpq i).2.2)
      ((min_le_left _ _).trans (hpq i).2.2)⟩
  have : PreconnectedSpace (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have h := WallTube.sub_eq_of_exp_eq (F := fun t : Icc a b => θ t - θ a)
    (G := fun t : Icc a b => ∑ i, (θ (clamp i t) - θ (p i)))
    (hθ.domRestrict.sub continuous_const)
    (continuous_finsetSum _ fun i _ => (hθ.comp_continuous
      (continuous_const.max (continuous_const.min continuous_subtype_val))
      fun t => hclamp i t).sub continuous_const)
    (fun t => ?_) ⟨b, hab, le_rfl⟩ ⟨a, le_rfl, hab⟩
  · have hb : ∀ i, clamp i b = q i := fun i => by
      simp [clamp, min_eq_left (hpq i).2.2, (hpq i).2.1]
    have ha : ∀ i, clamp i a = p i := fun i => by
      simp [clamp, min_eq_right ((hpq i).1.trans (hpq i).2.1), (hpq i).1]
    simp only [hb, ha, sub_self, Finset.sum_const_zero] at h
    linear_combination h
  obtain ⟨i, hi⟩ := hcover t t.2
  rw [exp_sum, Finset.prod_eq_single i (fun j _ hji => ?_) (by simp)]
  · simp only [clamp, min_eq_right hi.2, max_eq_right hi.1, exp_sub, (hend i).1]
  · have h1 : exp (θ (clamp j t)) = exp (θ a) := by
      rcases lt_or_ge (t : ℝ) (p j) with hlt | hge
      · simp only [clamp, min_eq_right (hlt.le.trans (hpq j).2.1), max_eq_left hlt.le, (hend j).1]
      rcases lt_or_ge (q j) (t : ℝ) with hlt | hle
      · simp only [clamp, min_eq_left hlt.le, max_eq_right (hpq j).2.1, (hend j).2]
      · simp only [clamp, min_eq_right hle, max_eq_right hge]
        exact hmeet i j hji.symm t hi ⟨hge, hle⟩
    rw [exp_sub, h1, (hend j).1, div_self (exp_ne_zero _)]

/-- A path followed by another with one injective change of parameter has a proportional velocity,
with the sign of the direction. -/
lemma exists_smul_deriv {β γ : ℝ → E} {h : ℝ → ℝ} {s σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hβ : DifferentiableAt ℝ β s) (hγ : DifferentiableAt ℝ γ (h s))
    (hh : ∀ᶠ t in 𝓝[≥] (0 : ℝ), γ (h (s + σ * t)) = β (s + σ * t))
    (hc : Tendsto (fun t => h (s + σ * t)) (𝓝[>] 0) (𝓝 (h s))) {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1)
    (hdir : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ρ * (h (s + σ * t) - h s))
    (hb : deriv β s ≠ 0) (hg : deriv γ (h s) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ deriv γ (h s) = (σ * ρ * r) • deriv β s := by
  have hρρ : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have h1 : HasDerivWithinAt (fun t => β (s + σ * t)) (σ • deriv β s) (Ici 0) 0 :=
    (hβ.hasDerivAt.scomp_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add s) (by simp)).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun u => γ (h s + ρ * u)) (ρ • deriv γ (h s)) (Ici 0) 0 :=
    (hγ.hasDerivAt.scomp_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ρ).const_add (h s))
      (by simp)).hasDerivWithinAt
  obtain ⟨t, ht, hev⟩ := exists_seq_forall_of_frequently
    (((hh.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).and
      (hdir.and self_mem_nhdsWithin)).frequently)
  have hne : σ ≠ 0 ∧ ρ ≠ 0 := ⟨by rcases hσ with rfl | rfl <;> norm_num,
    by rcases hρ with rfl | rfl <;> norm_num⟩
  obtain ⟨a, ha, e⟩ := exists_pos_smul_of_meet h1 h2 (smul_ne_zero hne.1 hb)
    (smul_ne_zero hne.2 hg) (by
      have := hh.self_of_nhdsWithin (mem_Ici.2 le_rfl)
      simpa using this.symm)
    (fun n => (hev n).2.2) (ht.mono_right nhdsWithin_le_nhds) (fun n => (hev n).2.1)
    (by simpa using ((hc.comp ht).sub_const (h s)).const_mul ρ)
    (fun n => by rw [← mul_assoc, hρρ, one_mul, add_sub_cancel]; exact (hev n).1)
  refine ⟨a⁻¹, inv_pos.2 ha, ?_⟩
  have e' := congrArg (fun v => (ρ * a⁻¹) • v) e
  simp only [smul_smul] at e'
  rw [show ρ * a⁻¹ * (a * ρ) = 1 by field_simp; rw [pow_two, hρρ], one_smul] at e'
  rw [← e']
  congr 1
  ring

/-- Along a change of parameter the change of a logarithm of the normal coordinate is kept, if the
two coordinates, read in one direction, stay off each other's negative multiples. -/
lemma sub_eq_sub_of_lift {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) {θ η : ℝ → ℂ}
    (hθ : Continuous θ) (hη : ContinuousOn η (Icc 0 1)) (hmono : StrictMonoOn h (Icc 0 1) ∨
      StrictAntiOn h (Icc 0 1))
    (hratio : ∀ s ∈ Icc (0 : ℝ) 1, (if h 0 < h 1 then exp (θ (h s))
      else -conj (exp (θ (h s)))) / exp (η s) ∈ slitPlane)
    (hη01 : exp (η 0) = exp (η 1)) (hθ01 : exp (θ (h 0)) = exp (θ (h 1))) :
    θ (max (h 0) (h 1)) - θ (min (h 0) (h 1)) = η 1 - η 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases hmono with hm | hm
  · have hlt := hm h0 h1 zero_lt_one
    rw [max_eq_right hlt.le, min_eq_left hlt.le]
    refine sub_eq_sub_of_ratio zero_le_one (hθ.comp_continuousOn hh) hη (fun s hs => ?_) ?_
    · have := hratio s hs
      rw [if_pos hlt] at this
      rwa [exp_sub]
    · simp only [exp_sub, Function.comp_apply, hθ01, hη01]
  · have hlt := hm h0 h1 zero_lt_one
    rw [max_eq_left hlt.le, min_eq_right hlt.le]
    have key := sub_eq_sub_of_ratio zero_le_one (A := fun s => conj (θ (h s)) + π * I)
      ((continuous_conj.comp_continuousOn (hθ.comp_continuousOn hh)).add continuousOn_const) hη
      (fun s hs => ?_) (by simp only [exp_sub, exp_add, exp_conj, hθ01, hη01])
    · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hθ01
      have e : conj (θ (h 0)) = conj (θ (h 1)) - n * (2 * π * I) := by
        rw [hn]; simp [map_ofNat]; ring
      linear_combination key + hn + e
    · have := hratio s hs
      rw [if_neg hlt.not_gt] at this
      rw [exp_sub, exp_add, exp_conj, exp_pi_mul_I]
      simpa [mul_comm] using this

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- A path of framed points of a slab band runs in one component, along a continuous path of
parameters. -/
lemma IsSlabBand.exists_paramLift (h : IsSlabBand e γ W) {f : ℝ → E} {V : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1))
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, (f s, V s) ∈ slabFramedPoints γ W) :
    ∃ c g, ContinuousOn g (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ slabTimes c ∧ γ c (g s) = f s ∧ W c (g s) = V s := by
  classical
  -- one component
  set S : Fin a ⊕ Fin l → Set E := fun c => γ c '' Icc 0 1
  have hS : ∀ c, IsClosed (S c) := fun c =>
    (isCompact_Icc.image_of_continuousOn
      ((h.smooth c).continuousOn.mono (Icc_subset_slabTimes c))).isClosed
  have hin : ∀ c, ∀ t ∈ slabTimes c, ∃ t' ∈ Icc (0 : ℝ) 1, γ c t' = γ c t := by
    rintro (i | i) t ht
    · exact ⟨t, ht, rfl⟩
    · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      have := (h.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
      rwa [mul_one, Int.self_sub_floor] at this
  have hfS : ∀ s ∈ Icc (0 : ℝ) 1, ∃ c, f s ∈ S c := fun s hs => by
    obtain ⟨c, t, ht, e⟩ := mem_iUnion.1 (hmem s hs)
    obtain ⟨t', ht', e'⟩ := hin c t ht
    exact ⟨c, t', ht', e'.trans (Prod.ext_iff.1 e).1⟩
  have hdisj : ∀ c d, (S c ∩ S d).Nonempty → c = d := by
    rintro c d ⟨_, ⟨s, hs, rfl⟩, t, ht, e⟩
    exact (h.eq_imp c d s (Icc_subset_slabTimes c hs) t (Icc_subset_slabTimes d ht) e.symm).1
  obtain ⟨c, hc⟩ := hfS 0 (left_mem_Icc.2 zero_le_one)
  have hall : f '' Icc 0 1 ⊆ S c := by
    refine IsPreconnected.subset_of_closed_union (isPreconnected_Icc.image f hf) (hS c)
      (isClosed_iUnion_of_finite fun d : {d // d ≠ c} => hS d.1) ?_ ?_
      ⟨f 0, mem_image_of_mem f (left_mem_Icc.2 zero_le_one), hc⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨d, hd⟩ := hfS s hs
      by_cases hdc : d = c
      exacts [.inl (hdc ▸ hd), .inr (mem_iUnion.2 ⟨⟨d, hdc⟩, hd⟩)]
    · refine eq_empty_iff_forall_notMem.2 fun x ⟨_, hx, hx'⟩ => ?_
      obtain ⟨⟨d, hd⟩, hxd⟩ := mem_iUnion.1 hx'
      exact hd (hdisj c d ⟨x, hx, hxd⟩).symm
  -- the field goes along
  have hfield : ∀ g : ℝ, g ∈ slabTimes c → ∀ s ∈ Icc (0 : ℝ) 1, γ c g = f s → W c g = V s := by
    intro g hg s hs e
    obtain ⟨d, t, ht, e'⟩ := mem_iUnion.1 (hmem s hs)
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
    obtain ⟨rfl, rfl | ⟨⟨i, rfl⟩, j, rfl⟩⟩ := h.eq_imp c d g hg t ht (e.trans e₁.symm)
    · exact e₂
    · simp only at e₂
      rw [← e₂]
      exact ((h.periodic_field i).int_mul j g).symm.trans (by rw [mul_one])
  refine ⟨c, ?_⟩
  rcases c with i | i
  · -- along an arc
    have hcl : Topology.IsClosedEmbedding fun t : Icc (0 : ℝ) 1 => γ (.inl i) t :=
      Continuous.isClosedEmbedding ((h.smooth (.inl i)).continuousOn.domRestrict) fun s t e =>
        Subtype.ext (((h.eq_imp (.inl i) (.inl i) s.1 s.2 t.1 t.2 e).2.resolve_right
          fun ⟨⟨_, hh⟩, _⟩ => Sum.inl_ne_inr hh))
    choose g hg hge using fun s : Icc (0 : ℝ) 1 => hall (mem_image_of_mem f s.2)
    have hgc : Continuous g := continuous_subtype_val.comp
      ((hcl.isInducing.continuous_iff (f := fun s => (⟨g s, hg s⟩ : Icc (0 : ℝ) 1))).2
        (hf.domRestrict.congr fun s => (hge s).symm))
    refine ⟨IccExtend zero_le_one g, hgc.Icc_extend'.continuousOn, fun s hs => ?_⟩
    rw [IccExtend_of_mem zero_le_one g hs]
    exact ⟨hg _, hge _, hfield _ (hg _) s hs (hge _)⟩
  · -- round a circle
    set φ : AddCircle (1 : ℝ) → E := (h.periodic i).lift
    have hφc : Continuous φ :=
      continuous_quot_lift _ (continuousOn_univ.1 (h.smooth (.inr i)).continuousOn)
    have hcl : Topology.IsClosedEmbedding φ := Continuous.isClosedEmbedding hφc fun x y e => by
      induction x using QuotientAddGroup.induction_on with | _ s => ?_
      induction y using QuotientAddGroup.induction_on with | _ t => ?_
      obtain ⟨-, rfl | ⟨-, j, rfl⟩⟩ := h.eq_imp (.inr i) (.inr i) s (mem_univ _) t (mem_univ _) e
      · rfl
      · simp
    choose g hg hge using fun s : unitInterval => hall (mem_image_of_mem f s.2)
    have hgc : Continuous fun s => (g s : AddCircle (1 : ℝ)) :=
      hcl.isInducing.continuous_iff.2 (hf.domRestrict.congr fun s => (hge s).symm)
    obtain ⟨Γ, hΓ, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).exists_path_lifts
      ⟨_, hgc⟩ (g 0) rfl
    refine ⟨IccExtend zero_le_one Γ, Γ.continuous.Icc_extend'.continuousOn, fun s hs => ?_⟩
    rw [IccExtend_of_mem zero_le_one Γ hs]
    have e := congrArg φ (congrFun hΓ ⟨s, hs⟩)
    have e' : γ (.inr i) (Γ ⟨s, hs⟩) = f s := e.trans (hge ⟨s, hs⟩)
    exact ⟨mem_univ _, e', hfield _ (mem_univ _) s hs e'⟩

end Canon
