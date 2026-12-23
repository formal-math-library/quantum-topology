/-
Official transverse multicurves on a marked surface are regular multicurves.
-/
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.FamilyHeights
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.RegularFamily
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PushFamily
import Canon.Skein.MulticurveLink

/-!
# Official transverse multicurves

A multicurve which is transverse in the sense of `Skein.HomotopicMulticurves` may touch the boundary
of the surface; with its members numbered it is a regular multicurve. Finitely many strands pass
through each point.

## Main results

* `Published3.Links.MarkedLink.isRegular_of_members`: the curves form a regular multicurve.
* `Published3.Links.MarkedLink.finite_multicurveStrands`: the strands at a point are finitely many.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface _root_.Skein.HomotopicMulticurves
open _root_.Skein (multicurveStrands)
open _root_.Skein.MulticurveLink (normParam strandAt)

/-- The plane has dimension two. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {S : Canon.MarkedSurface} {n : ℕ}

/-- Vectors which span different lines are linearly independent. -/
theorem linearIndependent_of_span_ne {E : Type*} [AddCommGroup E] [Module ℝ E] {v w : E}
    (hv : v ≠ 0) (hw : w ≠ 0) (h : Submodule.span ℝ {v} ≠ Submodule.span ℝ {w}) :
    LinearIndependent ℝ ![v, w] := by
  refine (LinearIndependent.pair_iff' hv).2 fun a ha => h ?_
  have ha0 : a ≠ 0 := fun h0 => hw (by rw [← ha, h0, zero_smul])
  rw [← ha, Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha0)]

section Curve

variable (x : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))

/-- The parameters of an official curve. -/
theorem domain_loop : MarkedCurve.domain x.loop = paramDomain (!x.loop) := by
  cases x.loop <;> simp [MarkedCurve.domain, paramDomain]

/-- The velocity of an official curve. -/
theorem mfderivWithin_eq (t : ℝ) : (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x.toFun
    (MarkedCurve.domain x.loop) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      curveVelocityWithin S (!x.loop) x.toFun t := by
  rw [domain_loop]
  rfl

/-- The vector along which an official curve leaves a point. -/
theorem outward_eq (t : ℝ) : x.outward t =
    (if t = 1 then (-1 : ℝ) else 1) • curveVelocityWithin S (!x.loop) x.toFun t := by
  by_cases h : t = 1
  · exact (if_pos h).trans ((congrArg Neg.neg (mfderivWithin_eq x t)).trans
      (by rw [if_pos h, neg_one_smul]; rfl))
  · exact (if_neg h).trans ((mfderivWithin_eq x t).trans (by rw [if_neg h, one_smul]))

/-- An official curve is smooth. -/
theorem contMDiffOn_toFun :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ x.toFun (paramDomain (!x.loop)) :=
  domain_loop x ▸ x.2.2.2.1

/-- An official curve is immersed. -/
theorem velocity_toFun_ne_zero {t : ℝ} (ht : t ∈ paramDomain (!x.loop)) :
    curveVelocityWithin S (!x.loop) x.toFun t ≠ 0 := by
  rw [← mfderivWithin_eq]
  intro h
  exact x.2.2.2.2.1 t ((domain_loop x).ge ht) (ContinuousLinearMap.ext_ring h)

/-- The representative of a parameter gives the same point and the same velocity. -/
theorem normParam_toFun {t : ℝ} (ht : t ∈ paramDomain (!x.loop)) :
    normParam x.loop t ∈ MarkedCurve.params x.loop ∧ x.toFun (normParam x.loop t) = x.toFun t ∧
      curveVelocityWithin S (!x.loop) x.toFun (normParam x.loop t) =
        curveVelocityWithin S (!x.loop) x.toFun t := by
  have hsm := contMDiffOn_toFun x
  have hp := x.2.1
  change x.loop = true → Function.Periodic x.toFun 1 at hp
  cases hl : x.loop
  · rw [hl] at ht
    exact ⟨by simpa [normParam, MarkedCurve.params, paramDomain] using ht, rfl, rfl⟩
  · rw [hl] at hsm
    refine ⟨by simpa [normParam, MarkedCurve.params] using Int.fract_lt_one t, ?_, ?_⟩
    · simpa [normParam] using (hp hl).sub_int_mul_eq ⌊t⌋ (x := t)
    · have := curveVelocityWithin_add_intCast hsm (hp hl) t (-⌊t⌋)
      simpa [normParam, Int.fract, sub_eq_add_neg] using this

end Curve

open Classical in
/-- A point of a member of a multicurve is passed by a strand. -/
theorem strandAt_mem {Y : Multiset (MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))}
    (x : Y) {t : ℝ} (ht : t ∈ paramDomain (!x.1.loop)) :
    strandAt x t ∈ multicurveStrands Y (x.1.toFun t) :=
  ⟨(normParam_toFun x.1 ht).1, (normParam_toFun x.1 ht).2.1⟩

open Classical in
/-- Equal strands are one place of one curve. -/
theorem eq_of_strandAt_eq {Y : Multiset (MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))}
    {x y : Y} {t u : ℝ} (h : strandAt x t = strandAt y u) :
    x = y ∧ ∃ k : ℤ, u = t + k ∧ (x.1.loop = false → k = 0) := by
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h
  refine ⟨rfl, ?_⟩
  change normParam x.1.loop t = normParam x.1.loop u at h2
  cases hl : x.1.loop
  · rw [hl] at h2
    exact ⟨0, by simpa [normParam] using h2.symm, fun _ => rfl⟩
  · rw [hl] at h2
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 (by simpa [normParam] using h2.symm)
    exact ⟨k, by linarith, by simp⟩

/-- The line along which an official curve leaves a point. -/
theorem span_outward (x : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) {t : ℝ}
    (ht : t ∈ paramDomain (!x.loop)) : Submodule.span ℝ {x.outward (normParam x.loop t)} =
      Submodule.span ℝ {curveVelocityWithin S (!x.loop) x.toFun t} := by
  rw [outward_eq, (normParam_toFun x ht).2.2]
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by split_ifs <;> norm_num)) _

/-- The vector along which an official arc leaves one of its ends. -/
theorem outward_endParam {x : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    (hx : x.loop = false) (b : Bool) : x.outward (endParam b) = endVelocity S x.toFun b := by
  rw [outward_eq, hx]
  cases b <;> simp [endVelocity, endParam]

open Classical in
/-- **The curves of an official transverse multicurve form a regular one**, when they are
numbered. -/
theorem isRegular_of_members
    {Y : Multiset (MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))}
    (hY : _root_.Skein.IsTransverseMulticurve Y) (m : Fin n ≃ Y) :
    IsRegular S (fun i => !(m i).1.loop) fun i => (m i).1.toFun := by
  have hin : ∀ i, ∀ t ∈ innerDomain (!(m i).1.loop), (m i).1.toFun t ∉ S.marked := fun i t ht => by
    refine (m i).1.2.2.2.2.2.2 t ?_
    change (m i).1.loop = true ∨ t ∈ Ioo 0 1
    cases hl : (m i).1.loop
    · rw [hl] at ht
      exact .inr ht
    · exact .inl rfl
  have hplace : ∀ {i j t u}, strandAt (m i) t = strandAt (m j) u → i = j ∧ ∃ k : ℤ, u = t + k :=
    fun h => ⟨m.injective (eq_of_strandAt_eq h).1, (eq_of_strandAt_eq h).2.imp fun _ h => h.1⟩
  have hend : ∀ i, (m i).1.loop = false → ∀ b, (m i).1.toFun (endParam b) ∈ S.marked := by
    rintro i hi (_ | _)
    · exact ((m i).1.2.2.2.2.2.1 hi).1
    · exact ((m i).1.2.2.2.2.2.1 hi).2
  refine ⟨fun i hi => (m i).1.2.1 (show (m i).1.loop = true by simpa using hi),
    fun i => contMDiffOn_toFun _, fun i t ht => velocity_toFun_ne_zero _ ht,
    fun i hi => hend i (by simpa using hi), hin, fun i j s hs t ht e hne => ?_,
    fun i j k r hr s hs t ht e e' => ?_, fun i j hi hj a b e hne r hr h => ?_⟩
  · have hs' := innerDomain_subset _ hs
    have ht' := innerDomain_subset _ ht
    refine linearIndependent_of_span_ne (velocity_toFun_ne_zero _ hs')
      (velocity_toFun_ne_zero _ ht') fun h => ?_
    exact ((hY _).1 _ (strandAt_mem (m i) hs') _ (e ▸ strandAt_mem (m j) ht')
      fun h => hne (hplace h)).2 (hin i s hs) ((span_outward _ hs').trans (h.trans
        (span_outward _ ht').symm))
  · by_contra hne
    simp only [not_or] at hne
    have h1 := strandAt_mem (m i) (innerDomain_subset _ hr)
    have h2 := strandAt_mem (m j) (innerDomain_subset _ hs)
    have h3 := strandAt_mem (m k) (innerDomain_subset _ ht)
    rw [← e', ← e] at h3
    rw [← e] at h2
    have h := (hY _).2 (hin i r hr)
    have h' := encard_le_encard (insert_subset h1 (insert_subset h2 (singleton_subset_iff.2 h3)))
    rw [encard_eq_three.2 ⟨_, _, _, fun h => hne.1 (hplace h), fun h => hne.2.2 (hplace h),
      fun h => hne.2.1 (hplace h), rfl⟩] at h'
    exact absurd (h'.trans h) (by norm_num)
  · have hi' : (m i).1.loop = false := by simpa using hi
    have hj' : (m j).1.loop = false := by simpa using hj
    have hmem : ∀ a, endParam a ∈ MarkedCurve.params false := fun a => by
      cases a <;> simp [endParam, MarkedCurve.params]
    refine ((hY _).1 (m i, endParam a) ⟨hi' ▸ hmem a, rfl⟩ (m j, endParam b)
      ⟨hj' ▸ hmem b, e.symm⟩ fun h => hne ?_).1 (hend i hi' a) ?_
    · exact ⟨m.injective (congrArg Prod.fst h), endParam_injective (congrArg Prod.snd h)⟩
    · rw [outward_endParam hi', outward_endParam hj', h]
      exact SameRay.sameRay_pos_smul_left _ hr

open Classical in
/-- **Finitely many strands** of a transverse multicurve pass through a point. -/
theorem finite_multicurveStrands
    {Y : Multiset (MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))}
    (hY : _root_.Skein.IsTransverseMulticurve Y) (p : S.carrier) :
    (multicurveStrands Y p).Finite := by
  by_cases hp : p ∈ (S.marked : Set S.carrier)
  · refine ((finite_univ (α := Y)).prod (toFinite ({0, 1} : Set ℝ))).subset
      fun a ha => ⟨trivial, ?_⟩
    by_contra h
    refine a.1.1.2.2.2.2.2.2 a.2 ?_ (show a.1.1.toFun a.2 ∈ _ from ha.2.symm ▸ hp)
    have h1 := ha.1
    change a.1.1.loop = true ∨ a.2 ∈ Ioo 0 1
    cases hl : a.1.1.loop
    · rw [hl] at h1
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
      exact .inr ⟨lt_of_le_of_ne h1.1 (Ne.symm h.1), lt_of_le_of_ne h1.2 h.2⟩
    · exact .inl rfl
  · exact finite_of_encard_le_coe ((hY p).2 hp)

open Classical in
/-- The members of a family, as a multiset, are numbered by the indices. -/
theorem exists_equiv_map {ι α : Type*} [Fintype ι] (x : ι → α) :
    ∃ m : ι ≃ (Finset.univ.val.map x : Multiset α), ∀ i, (m i).1 = x i := by
  have hc : ∀ i : ι, Finset.univ.val.count i = 1 := fun i =>
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)
  refine ⟨(Equiv.ofBijective (fun v : (Finset.univ.val : Multiset ι) => v.1)
    ⟨?_, fun i => ⟨⟨i, ⟨0, by simp [hc]⟩⟩, rfl⟩⟩).symm.trans (Multiset.mapEquiv _ x), fun i => ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ (rfl : i = j)
    have ha := a.2.trans_eq (hc i)
    have hb := b.2.trans_eq (hc i)
    exact congrArg (Sigma.mk i) (Fin.ext (by omega))
  · rw [Equiv.trans_apply, Multiset.mapEquiv_apply]
    exact congrArg x (Equiv.ofBijective_apply_symm_apply _ _ i)

end Published3.Links.MarkedLink
