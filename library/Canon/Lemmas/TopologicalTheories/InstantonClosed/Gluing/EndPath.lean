/-
Smooth paths of connections which approach two connections exponentially.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedTrajectory

/-!
# Paths with ends

A smooth path of connections with the ends of a trajectory, of which no equation is asked.  Such
paths join any two connections, are closed under splicing and convex combination, and go to such
paths under gauge transformations and rotations of the frame.

## Main definitions

* `FarTopology.InstantonClosed.IsEndPath`: the paths.

## Main results

* `FarTopology.InstantonClosed.isEndPath_preglue`: spliced paths.
* `FarTopology.InstantonClosed.exists_isEndPath`: existence.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The path `A` of connections is smooth and approaches `α` at `-∞` and `β` at `+∞`
exponentially with all derivatives. -/
def IsEndPath (e : OrientedFrame o) (α β : Form M) (A : ℝ → Form M) : Prop :=
  (∀ t, IsConnection (A t)) ∧ IsSmoothPath A ∧
    IsExpSmall e (Iic 0) (fun t => (0, A t - α)) ∧ IsExpSmall e (Ici 0) (fun t => (0, A t - β))

variable {e e' : OrientedFrame o} {α β γ : Form M} {A B : ℝ → Form M}

/-- A trajectory has ends. -/
theorem isEndPath_of_isFlowLine [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e}
    {π : P.Element} (h : IsFlowLine P π α β A) : IsEndPath e α β A :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A convex combination of two paths with the same ends has these ends. -/
theorem IsEndPath.segment (hA : IsEndPath e α β A) (hB : IsEndPath e α β B)
    (hα : IsConnection α) (hβ : IsConnection β) (σ : ℝ) :
    IsEndPath e α β fun t => (1 - σ) • A t + σ • B t := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨b1, b2, b3, b4⟩ := hB
  have key : ∀ {η : Form M} {S : Set ℝ}, IsConnection η →
      IsExpSmall e S (fun t => (0, A t - η)) → IsExpSmall e S (fun t => (0, B t - η)) →
      IsExpSmall e S fun t => (0, (1 - σ) • A t + σ • B t - η) := fun {η S} hη ha hb => by
    have hu := isSmoothPairPath_sub a2 hη
    have hv := isSmoothPairPath_sub b2 hη
    have hsm : ∀ (c : ℝ) {w : PairPath M}, IsSmoothPairPath w → IsSmoothPairPath (c • w) :=
      fun c w hw => ⟨(contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hw.1,
        fun i => (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul (hw.2 i)⟩
    obtain ⟨δ, hδ, ha⟩ := ha
    obtain ⟨δ', hδ', hb⟩ := hb
    have h := Cylinder.isExpSmall_add (hsm (1 - σ) hu) (hsm σ hv)
      ⟨δ, hδ, Cylinder.IsBoundedBy.smul (φ := fun t => Real.exp (-δ * |t|)) hu ha (1 - σ)⟩
      ⟨δ', hδ', Cylinder.IsBoundedBy.smul (φ := fun t => Real.exp (-δ' * |t|)) hv hb σ⟩
    convert h using 1
    funext t
    refine Prod.ext (by simp) ?_
    simp only [Pi.add_apply, Pi.smul_apply, Prod.smul_mk, Prod.mk_add_mk]
    module
  refine ⟨fun t => ((a1 t).smul _).add ((b1 t).smul _), fun i => ?_, key hα a3 b3, key hβ a4 b4⟩
  exact ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (1 - σ))).smul (a2 i)).add
    ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := σ)).smul (b2 i))

variable [CompactSpace M]

/-- A smooth path of pairs which agrees far along `S` with an exponentially small one is
exponentially small on `S`. -/
theorem isExpSmall_of_eqOn {u v : PairPath M} (hu : IsSmoothPairPath u) {S O K : Set ℝ}
    (hO : IsOpen O) (hK : IsCompact K) (hSK : S ⊆ O ∪ K) (h : EqOn u v O)
    (hv : IsExpSmall e (S ∩ O) v) : IsExpSmall e S u := by
  obtain ⟨δ, hδ, hC⟩ := hv
  refine ⟨δ, hδ, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := hC j w
  obtain ⟨D, hD⟩ := exists_bound_timeDeriv e hu j w hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨|C| + |D| * Real.exp (δ * R), fun t ht x => ?_⟩
  have key : ∀ n : ℝ, (t ∈ O → n ≤ C * Real.exp (-δ * |t|)) → (t ∈ K → n ≤ D) →
      n ≤ (|C| + |D| * Real.exp (δ * R)) * Real.exp (-δ * |t|) := by
    intro n hn hn'
    rw [add_mul]
    rcases hSK ht with h' | h'
    · exact le_add_of_le_of_nonneg ((hn h').trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [mul_assoc, ← Real.exp_add]
      refine (hn' h').trans ((le_abs_self D).trans
        (le_mul_of_one_le_right (abs_nonneg D) (Real.one_le_exp ?_)))
      nlinarith [hR _ h', Real.norm_eq_abs t]
  refine ⟨key _ (fun h' => ?_) (fun h' => (hD _ h' x).1),
    fun a => key _ (fun h' => ?_) fun h' => (hD _ h' x).2 a⟩
  · rw [iterate_timeDeriv_eqOn hO h j h']
    exact (hC t ⟨ht, h'⟩ x).1
  · rw [iterate_timeDeriv_eqOn hO h j h']
    exact (hC t ⟨ht, h'⟩ x).2 a

/-- **Spliced paths have the outer ends.** -/
theorem isEndPath_preglue {η : Form M} (hα : IsConnection α) (hγ : IsConnection γ)
    (hη : IsConnection η) (hA : ∀ t, IsConnection (A t)) (hA' : IsSmoothPath A)
    (hB : ∀ t, IsConnection (B t)) (hB' : IsSmoothPath B)
    (hAα : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hBγ : IsExpSmall e (Ici 0) fun t => (0, B t - γ)) (T : ℝ) :
    IsEndPath e α γ fun t => preglue η A B T t := by
  have hs : IsSmoothPath fun t => preglue η A B T t := fun i => by
    have hb := (hη i).1.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ) (n := ∞))
    have hχ := contDiff_spliceCutOff.contMDiff.comp
      (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (M := ℝ) (N := M) (n := ∞))
    exact hb.add ((hχ.smul (((hA' i).comp ((contMDiff_fst.add contMDiff_const).prodMk
      contMDiff_snd)).sub hb)).add ((contMDiff_const.sub hχ).smul
      (((hB' i).comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)).sub hb)))
  refine ⟨fun t => isConnection_preglue hη hA hB T t, hs, ?_, ?_⟩
  · have h1 := isExpSmall_translate (isSmoothPairPath_sub hA' hα)
      (isCompact_Icc (a := (0 : ℝ)) (b := |T|)) (S' := Iic 0) (c := T) (fun t ht => ?_) hAα
    · refine isExpSmall_of_eqOn (v := fun t => ((0 : M → ℍ[ℝ]), A (t + T) - α))
        (isSmoothPairPath_sub hs hα) (O := Iio (-1)) isOpen_Iio
        (isCompact_Icc (a := (-1 : ℝ)) (b := 0)) (fun t ht => ?_) (fun t ht => ?_)
        ⟨h1.choose, h1.choose_spec.1, fun j w => ?_⟩
      · rcases lt_or_ge t (-1) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, ht⟩
      · show _ = ((0 : M → ℍ[ℝ]), A (t + T) - α)
        simp [preglue_of_le η A B T (le_of_lt (mem_Iio.1 ht))]
      · obtain ⟨C, hC⟩ := h1.choose_spec.2 j w
        exact ⟨C, fun t ht => hC t ht.1⟩
    · rcases le_or_gt (t + T) 0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.le, by linarith [mem_Iic.1 ht, le_abs_self T]⟩
  · have h1 := isExpSmall_translate (isSmoothPairPath_sub hB' hγ)
      (isCompact_Icc (a := -|T|) (b := (0 : ℝ))) (S' := Ici 0) (c := -T) (fun t ht => ?_) hBγ
    · refine isExpSmall_of_eqOn (v := fun t => ((0 : M → ℍ[ℝ]), B (t + -T) - γ))
        (isSmoothPairPath_sub hs hγ) (O := Ioi 1) isOpen_Ioi
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (fun t ht => ?_) (fun t ht => ?_)
        ⟨h1.choose, h1.choose_spec.1, fun j w => ?_⟩
      · rcases lt_or_ge 1 t with h | h
        · exact Or.inl h
        · exact Or.inr ⟨ht, h⟩
      · show _ = ((0 : M → ℍ[ℝ]), B (t + -T) - γ)
        simp [preglue_of_ge η A B T (le_of_lt (mem_Ioi.1 ht)), sub_eq_add_neg]
      · obtain ⟨C, hC⟩ := h1.choose_spec.2 j w
        exact ⟨C, fun t ht => hC t ht.1⟩
    · rcases le_or_gt 0 (t + -T) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by linarith [mem_Ici.1 ht, le_abs_self T], h.le⟩

/-- **Any two connections are joined by a path with these ends.** -/
theorem exists_isEndPath (hα : IsConnection α) (hβ : IsConnection β) :
    ∃ A, IsEndPath e α β A := by
  have hz : ∀ (c : Form M) (S : Set ℝ), IsExpSmall e S fun _ : ℝ => ((0 : M → ℍ[ℝ]), c - c) :=
    fun c S => by
      rw [sub_self]
      exact ⟨1, one_pos, Cylinder.isBoundedBy_zero⟩
  exact ⟨_, isEndPath_preglue (η := α) hα hβ hα (fun _ => hα)
    (fun a => (hα a).1.comp contMDiff_snd) (fun _ => hβ) (fun a => (hβ a).1.comp contMDiff_snd)
    (hz α _) (hz β _) 0⟩

/-- A gauge transformation constant in time carries paths with ends to such paths. -/
theorem IsEndPath.gaugeTransform (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    IsEndPath e (gaugeTransform e g α) (gaugeTransform e g β)
      fun t => InstantonFloer.Closed.gaugeTransform e g (A t) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hsg := (star_mem_gaugeGroup hg).1
  have hb := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff (n := ∞)
  refine ⟨fun t => isConnection_gaugeTransform e hg (h1 t), fun a => ?_, ?_, ?_⟩
  · show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => InstantonFloer.Closed.gaugeTransform e g (A p.1) a p.2
    simp only [InstantonFloer.Closed.gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg]
    exact (hb.comp_contMDiff ((hb.comp_contMDiff ((hsg.comp contMDiff_snd).prodMk_space
      (h2 a))).prodMk_space (hg.1.comp contMDiff_snd))).add
      (hb.comp_contMDiff ((hsg.comp contMDiff_snd).prodMk_space
        ((e.contMDiff_deriv a hg.1).comp contMDiff_snd)))
  all_goals
    first
    | have key := isExpSmall_mul e (isSmoothPairPath_sub h2 hα) hsg hg.1 h3
      convert key using 1
      funext t
      refine Prod.ext (funext fun x => by simp) (funext fun a => funext fun x => ?_)
      simp [InstantonFloer.Closed.gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, mul_sub,
        sub_mul]
    | have key := isExpSmall_mul e (isSmoothPairPath_sub h2 hβ) hsg hg.1 h4
      convert key using 1
      funext t
      refine Prod.ext (funext fun x => by simp) (funext fun a => funext fun x => ?_)
      simp [InstantonFloer.Closed.gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, mul_sub,
        sub_mul]

/-- A rotation of the components carries paths with ends to such paths. -/
theorem IsEndPath.rotate (h : IsEndPath e α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (e' : OrientedFrame o) :
    IsEndPath e' (matForm (e.transition e') α) (matForm (e.transition e') β)
      fun t => matForm (e.transition e') (A t) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun t => isConnection_matForm e e' (h1 t), fun a => contMDiff_finsetSum fun k _ =>
    ((contMDiff_transition e e' a k).comp contMDiff_snd).smul (h2 k), ?_, ?_⟩
  · simpa [turnPair, matForm_sub] using
      isExpSmall_turnPair (e' := e') (contMDiff_transition e e') (isSmoothPairPath_sub h2 hα) h3
  · simpa [turnPair, matForm_sub] using
      isExpSmall_turnPair (e' := e') (contMDiff_transition e e') (isSmoothPairPath_sub h2 hβ) h4

end FarTopology.InstantonClosed

end
