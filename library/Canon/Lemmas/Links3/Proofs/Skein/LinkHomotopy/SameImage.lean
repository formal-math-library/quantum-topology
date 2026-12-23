/-
Links on a marked surface with the same points and the same crossing data are homotopic.
-/
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.Family
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.Reparametrisation

/-!
# Links with the same points and the same crossing data

Such links differ by the numbering and the parameters of their curves. The parameters are deformed
into each other, which is a homotopy in the official sense.

## Main results

* `Published3.Links.MarkedLink.homotopic_of_eq`: the homotopy.
* `Published3.Links.MarkedLink.eqvGen_homotopic`: homotopic links are officially homotopic.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface
open _root_.Skein.MulticurveLink (revParam)

/-- The plane has dimension two. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {S : Canon.MarkedSurface}

/-- A strand passes over another one exactly when it is higher. -/
theorem isOver_iff {L : Link S} {i j : Fin L.numCurves} {t u : ℝ} {v w : EuclideanSpace ℝ (Fin 2)}
    (ht : t ∈ paramDomain (L.isArc i)) (hu : u ∈ paramDomain (L.isArc j))
    (h : L.curve i t = L.curve j u) (hv : L.IsStrandDirection i t v)
    (hw : L.IsStrandDirection j u w) :
    L.IsOver (L.curve i t) w v ↔ L.height i t < L.height j u := by
  refine ⟨?_, fun hlt => ⟨j, u, hu, i, t, ht, h.symm, rfl, hlt, hw, hv⟩⟩
  rintro ⟨k, a, ha, l, b, hb, hka, hlb, hlt, hwk, hvl⟩
  rwa [Link.height_eq hvl hv hb ht hlb, Link.height_eq hwk hw ha hu (hka.trans h)] at hlt

/-- A strand has a direction which it keeps under a change of parameter. -/
theorem exists_common_direction {D D' : CurveDiagram S} {i : Fin D.numCurves}
    {j : Fin D'.numCurves} (hA : D'.isArc j = D.isArc i) {r : Bool} {u : ℝ → ℝ}
    (hu : IsParamChange (D.isArc i) u)
    (h : ∀ t ∈ paramDomain (D.isArc i), D'.curve j (revParam r (u t)) = D.curve i t) {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) :
    ∃ v, D.IsStrandDirection i t v ∧ D'.IsStrandDirection j (revParam r (u t)) v := by
  have hvel : curveVelocityWithin S (D.isArc i) (D.curve i) t =
      (sign r * derivWithin u (paramDomain (D.isArc i)) t) •
        curveVelocityWithin S (D'.isArc j) (D'.curve j) (revParam r (u t)) := by
    rw [hA, ← velocity_reparam (hA ▸ D'.isTransverse.contMDiffOn j) r hu ht]
    exact DFunLike.congr_fun (mfderivWithin_congr_of_mem
      (f := fun t => D'.curve j (revParam r (u t))) (f₁ := D.curve i)
      (fun x hx => (h x hx).symm) ht) (1 : ℝ)
  have hpos := hu.deriv_pos t ht
  set d := derivWithin u (paramDomain (D.isArc i)) t
  have hs : sign r ≠ 0 := by cases r <;> simp [sign]
  rcases mem_innerDomain_or_eq_endParam ht with hti | ⟨hi, b, rfl⟩
  · have h1 : ∀ {a : Bool} {t : ℝ}, t ∈ innerDomain a → a = true → t ≠ 0 ∧ t ≠ 1 := by
      rintro _ t ht rfl
      exact ⟨ht.1.ne', ht.2.ne⟩
    have h2 := revParam_mem_inner r (hu.mapsTo_inner hti)
    rw [← hA] at h2
    exact ⟨_, ⟨1, one_ne_zero, fun hi => ⟨fun h => absurd h (h1 hti hi).1,
      fun h => absurd h (h1 hti hi).2⟩, (one_smul ℝ _).symm⟩, ⟨sign r * d, mul_ne_zero hs hpos.ne',
        fun hi => ⟨fun h => absurd h (h1 h2 hi).1, fun h => absurd h (h1 h2 hi).2⟩, hvel⟩⟩
  · refine ⟨_, ⟨sign b, by cases b <;> simp [sign], fun _ => ?_, rfl⟩, ⟨sign b * (sign r * d),
      mul_ne_zero (by cases b <;> simp [sign]) (mul_ne_zero hs hpos.ne'), fun _ => ?_, ?_⟩⟩
    · cases b <;> simp [sign, endParam]
    · rw [hu.endParam hi, revParam_endParam]
      cases b <;> cases r <;> simp [sign, endParam, hpos]
    · rw [hvel, smul_smul]

/-- The nearest parameter of a curve. -/
def clamp (a : Bool) (t : ℝ) : ℝ := if a then projIcc (0 : ℝ) 1 zero_le_one t else t

/-- The nearest parameter is a parameter. -/
theorem clamp_mem (a : Bool) (t : ℝ) : clamp a t ∈ paramDomain a := by
  cases a
  · trivial
  · exact (projIcc (0 : ℝ) 1 zero_le_one t).2

/-- A parameter is its own nearest parameter. -/
theorem clamp_of_mem {a : Bool} {t : ℝ} (ht : t ∈ paramDomain a) : clamp a t = t := by
  cases a
  · rfl
  · simp [clamp, projIcc_of_mem _ ht]

/-- The nearest parameter depends continuously on the number. -/
theorem continuous_clamp (a : Bool) : Continuous (clamp a) := by
  cases a
  · exact continuous_id
  · exact continuous_subtype_val.comp continuous_projIcc

section Family

variable (L : Link S) {n : ℕ} {isArc : Fin n → Bool} (e : Fin n ≃ Fin L.numCurves)
  (hA : ∀ i, L.isArc (e i) = isArc i) (r : Fin n → Bool) {u : Fin n → ℝ → ℝ}
  (hu : ∀ i, IsParamChange (isArc i) (u i))

/-- The parameters at one time of the deformation of a change of parameter to the identity. -/
def mixParam (u : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (1 - Real.smoothTransition s) * u t + Real.smoothTransition s * t

/-- The deformed changes of parameter. -/
theorem isParamChange_mixParam {a : Bool} {u : ℝ → ℝ} (hu : IsParamChange a u) (s : ℝ) :
    IsParamChange a (mixParam u s) :=
  hu.mix ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

/-- The deformed changes of parameter depend continuously on the time. -/
theorem continuous_mixParam {a : Bool} {u : ℝ → ℝ} (hu : IsParamChange a u) (r : Bool) :
    Continuous fun q : ℝ × ℝ => revParam r (mixParam u q.1 (clamp a q.2)) := by
  have h1 : Continuous fun t => u (clamp a t) :=
    hu.contDiffOn.continuousOn.comp_continuous (continuous_clamp a) (clamp_mem a)
  have h2 : Continuous fun q : ℝ × ℝ => mixParam u q.1 (clamp a q.2) :=
    ((continuous_const.sub (Real.smoothTransition.continuous.comp continuous_fst)).mul
      (h1.comp continuous_snd)).add ((Real.smoothTransition.continuous.comp continuous_fst).mul
        ((continuous_clamp a).comp continuous_snd))
  cases r
  · exact h2
  · exact continuous_const.sub h2

/-- The deformed changes of parameter depend smoothly on the time. -/
theorem contDiffOn_mixParam {a : Bool} {u : ℝ → ℝ} (hu : IsParamChange a u) (r : Bool) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => revParam r (mixParam u q.1 q.2))
      (univ ×ˢ paramDomain a) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => mixParam u q.1 q.2) (univ ×ˢ paramDomain a) :=
    ((contDiff_const.sub hσ).contDiffOn.mul (hu.contDiffOn.comp contDiff_snd.contDiffOn
      fun q hq => hq.2)).add (hσ.mul contDiff_snd).contDiffOn
  cases r
  · exact h2
  · exact contDiffOn_const.sub h2

/-- A link with parameters that are deformed to the original ones, run backwards on some curves. -/
def reparamFamily : LinkFamily S where
  numCurves := n
  isArc := isArc
  curve i s t := L.curve (e i) (revParam (r i) (mixParam (u i) s t))
  height i s t := L.height (e i) (revParam (r i) (mixParam (u i) s (clamp (isArc i) t)))
  isTransverse s := isTransverseMulticurve_reparam (L.isTransverse.comp_equiv e hA) r fun i =>
    isParamChange_mixParam (hu i) s
  continuous_height i s := (L.continuous_height _).comp
    ((continuous_mixParam (hu i) (r i)).comp (Continuous.prodMk_right s))
  periodic_height i s hi t := by
    have h1 := (isParamChange_mixParam (hu i) s).shift hi t
    have h2 := L.periodic_height (e i) ((hA i).trans hi)
    simp only [hi, clamp, Bool.false_eq_true, if_false, h1]
    cases r i
    · exact h2 _
    · simp only [revParam, if_true]
      rw [← sub_sub]
      exact h2.sub_eq _
  height_ne s i j t ht x hx h hne := by
    rw [clamp_of_mem (innerDomain_subset _ ht), clamp_of_mem (innerDomain_subset _ hx)]
    refine L.height_ne _ _ _ ?_ _ ?_ h fun ⟨hij, hp⟩ => hne ?_
    · rw [hA]
      exact revParam_mem_inner _ ((isParamChange_mixParam (hu i) s).mapsTo_inner ht)
    · rw [hA]
      exact revParam_mem_inner _ ((isParamChange_mixParam (hu j) s).mapsTo_inner hx)
    · obtain rfl := e.injective hij
      exact ⟨rfl, (isParamChange_mixParam (hu i) s).exists_eq_add_int _ ht hx hp⟩
  contMDiffOn i := by
    have h1 := L.isTransverse.contMDiffOn (e i)
    rw [hA] at h1
    exact h1.comp (contMDiffOn_iff_contDiffOn.2 (contDiffOn_mixParam (hu i) (r i))) fun q hq =>
      revParam_mem _ ((isParamChange_mixParam (hu i) q.1).mapsTo hq.2)
  continuousOn_height i := ((L.continuous_height _).comp
    (continuous_mixParam (hu i) (r i))).continuousOn
  height_end_lt_iff s s' i j a b hi hj h := by
    have h1 : ∀ k, isArc k = true → ∀ s c, mixParam (u k) s (clamp (isArc k) (endParam c)) =
        endParam c := fun k hk s c => by
      rw [clamp_of_mem (hk ▸ endParam_mem_paramDomain c), (isParamChange_mixParam (hu k) s).endParam
        hk]
    rw [h1 i hi, h1 i hi, h1 j hj, h1 j hj]

end Family

/-- **Links with the same points and the same crossing data** are officially homotopic. -/
theorem homotopic_of_eq {L L' : Link S} (h : L.image = L'.image) (h' : L.IsOver = L'.IsOver) :
    (toLink L).Homotopic (toLink L') := by
  obtain ⟨e, r, u, hu⟩ := exists_reparam h
  have h0 : ∀ (u : ℝ → ℝ) t, mixParam u 0 t = u t := fun u t => by
    simp [mixParam, Real.smoothTransition.zero]
  have h1 : ∀ (u : ℝ → ℝ) t, mixParam u 1 t = t := fun u t => by
    simp [mixParam, Real.smoothTransition.one]
  refine homotopic_of_family (reparamFamily L' e (fun i => (hu i).1) r fun i => (hu i).2.1)
    (Equiv.refl _) e r (fun _ => rfl) (fun i => (hu i).1) (fun i t ht => ?_) (fun i t _ => ?_)
    (fun i j t ht x hx htx => ?_) fun i j t ht x hx _ => ?_
  · show L'.curve (e i) (revParam (r i) (mixParam (u i) 0 t)) = _
    rw [h0, (hu i).2.2 t ht]
  · exact congrArg (fun t => L'.curve (e i) (revParam (r i) t)) (h1 (u i) t)
  · show _ ↔ L'.height (e j) (revParam (r j) (mixParam (u j) 0 (clamp (L.isArc j) x))) ≤
      L'.height (e i) (revParam (r i) (mixParam (u i) 0 (clamp (L.isArc i) t)))
    rw [h0, h0, clamp_of_mem ht, clamp_of_mem hx]
    obtain ⟨v, hv, hv'⟩ := exists_common_direction (hu i).1 (hu i).2.1 (hu i).2.2 ht
    obtain ⟨w, hw, hw'⟩ := exists_common_direction (hu j).1 (hu j).2.1 (hu j).2.2 hx
    have ht' := revParam_mem (r i) ((hu i).2.1.mapsTo ht)
    have hx' := revParam_mem (r j) ((hu j).2.1.mapsTo hx)
    rw [← (hu i).1] at ht'
    rw [← (hu j).1] at hx'
    rw [← not_lt, ← not_lt, ← isOver_iff ht hx htx hv hw, ← isOver_iff ht' hx'
      (by rw [(hu i).2.2 t ht, (hu j).2.2 x hx, htx]) hv' hw', h', (hu i).2.2 t ht]
  · show L'.height (e j) (revParam (r j) (mixParam (u j) 1 (clamp (L.isArc j) x))) ≤
      L'.height (e i) (revParam (r i) (mixParam (u i) 1 (clamp (L.isArc i) t))) ↔ _
    rw [h1, h1, clamp_of_mem (a := L.isArc i) ht, clamp_of_mem (a := L.isArc j) hx]
    exact Iff.rfl

/-- The links of a family are officially homotopic. -/
theorem homotopic_family (F : LinkFamily S) : (toLink (F.link 0)).Homotopic (toLink (F.link 1)) :=
  homotopic_of_family F (Equiv.refl _) (Equiv.refl _) (fun _ => false) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ => Iff.rfl)
    fun _ _ _ _ _ _ _ => Iff.rfl

/-- **Homotopic links are officially homotopic.** -/
theorem eqvGen_homotopic {L L' : Link S} (h : L.IsHomotopic L') :
    Relation.EqvGen _root_.Skein.MulticurveLink.Homotopic (toLink L) (toLink L') := by
  induction h with
  | rel L L' h =>
    obtain ⟨F, h0, h1⟩ := h.exists_linkFamily
    exact ((Relation.EqvGen.rel _ _ (homotopic_of_eq h0.1 h0.2)).symm.trans _ _ _
      (.rel _ _ (homotopic_family F))).trans _ _ _ (.rel _ _ (homotopic_of_eq h1.1 h1.2))
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

end Published3.Links.MarkedLink
