import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Diagram
import Canon.Skein.MulticurveLinkRelations

/-!
# Links on a marked surface as transverse multicurves with crossing data

A `Canon.MarkedSurface.Link` is a family of curves with heights. Its curves form an official
transverse multicurve, and the comparison of the heights of the strands through a point is the
official crossing data. A strand in one direction passes over the strand in another exactly when it
is officially at or above it and the other is not at or above it.

## Main definitions and results

* `Published3.Links.MarkedLink.toCurve`: a curve of a diagram as an official curve.
* `Published3.Links.MarkedLink.toLink`: a link as an official link.
* `Published3.Links.MarkedLink.above_iff`: the official layering at a point.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface _root_.Skein _root_.Skein.HomotopicMulticurves

/-- The plane has dimension two. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {S : Canon.MarkedSurface}

/-- The parameters of a curve are those of the official curves. -/
theorem domain_eq (b : Bool) : MarkedCurve.domain (!b) = paramDomain b := by
  cases b <;> simp [MarkedCurve.domain, paramDomain]

section Curves

variable (D : CurveDiagram S)

/-- The parametrisation of a curve of a diagram, constant beyond the two ends of an arc. -/
def param (i : Fin D.numCurves) (t : ℝ) : S.carrier :=
  D.curve i (if D.isArc i then projIcc (0 : ℝ) 1 zero_le_one t else t)

variable {D} in
/-- On the parameters of the curve nothing is changed. -/
theorem param_of_mem {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ paramDomain (D.isArc i)) :
    param D i t = D.curve i t := by
  rw [param]
  split_ifs with h
  · rw [h] at ht
    rw [projIcc_of_mem _ ht]
  · rfl

variable {D} in
/-- The velocity of the parametrisation. -/
theorem velocity_param {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ paramDomain (D.isArc i)) :
    curveVelocityWithin S (D.isArc i) (param D i) t =
      curveVelocityWithin S (D.isArc i) (D.curve i) t := by
  have h : EqOn (param D i) (D.curve i) (paramDomain (D.isArc i)) := fun _ hs => param_of_mem hs
  rw [curveVelocityWithin, mfderivWithin_congr_of_mem h ht]
  rfl

/-- The curve `i` of a diagram as an official curve. -/
def toCurve (i : Fin D.numCurves) :
    MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier) :=
  ⟨(!D.isArc i, param D i), by
    have hd := domain_eq (D.isArc i)
    refine ⟨fun h t => ?_, fun h t => ?_, ?_, fun t ht h => ?_, fun h => ?_, fun t h => ?_⟩
    · have hi : D.isArc i = false := by simpa using h
      simpa [param, hi] using D.isTransverse.periodic hi t
    · have hi : D.isArc i = true := by simpa using h
      simp [param, hi]
    · exact hd ▸ (D.isTransverse.contMDiffOn i).congr fun _ hs => param_of_mem hs
    · simp only [hd] at ht h
      refine D.isTransverse.2.2.1 i t ht ?_
      rw [← velocity_param ht, curveVelocityWithin, h]
      rfl
    · have hi : D.isArc i = true := by simpa using h
      have h0 := D.isTransverse.end_mem_marked hi false
      have h1 := D.isTransverse.end_mem_marked hi true
      simpa [param, hi, endParam] using And.intro h0 h1
    · have ht : t ∈ innerDomain (D.isArc i) := by
        cases hi : D.isArc i
        · trivial
        · simpa [hi, innerDomain] using h
      show param D i t ∉ _
      rw [param_of_mem (innerDomain_subset _ ht)]
      exact D.isTransverse.notMem_marked ht⟩

/-- Different curves of a diagram have different parametrisations. -/
theorem toCurve_injective : Function.Injective (toCurve D) := by
  intro i j h
  by_contra hij
  have hl : D.isArc i = D.isArc j := by simpa [toCurve] using congrArg (fun c => c.1.1) h
  have hf : param D i = param D j := congrArg (fun c => c.1.2) h
  have hi : (1 / 2 : ℝ) ∈ innerDomain (D.isArc i) := by
    cases D.isArc i
    · trivial
    · constructor <;> norm_num
  have hj := hi
  rw [hl] at hj
  refine D.isTransverse.not_eqOn hij hi hj ?_ ?_
  · rw [← velocity_param (innerDomain_subset _ hi), ← velocity_param (innerDomain_subset _ hj), hf,
      hl]
  · rw [← param_of_mem (innerDomain_subset _ hi), ← param_of_mem (innerDomain_subset _ hj), hf]

/-- The curves of a diagram as an official multicurve. -/
def curves : Multiset (MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) :=
  (List.ofFn (toCurve D) : List _)

open Classical in
/-- The members of the multicurve are the curves of the diagram. -/
def member : Fin D.numCurves ≃ curves D :=
  Equiv.ofBijective
    (fun i => ⟨toCurve D i, 0, Multiset.count_pos.2 (List.mem_ofFn.2 ⟨i, rfl⟩)⟩) <| by
    refine ⟨fun i j h => toCurve_injective D (congrArg Sigma.fst h), ?_⟩
    rintro ⟨x, k, hk⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.count_pos.1 (k.zero_le.trans_lt hk))
    have h1 : (curves D).count (toCurve D i) ≤ 1 := Multiset.nodup_iff_count_le_one.1
      (Multiset.coe_nodup.2 (List.nodup_ofFn.2 (toCurve_injective D))) _
    refine ⟨i, ?_⟩
    obtain rfl : k = 0 := by omega
    rfl

variable {D}

/-- A parameter of an official curve is one of the curve. -/
theorem mem_paramDomain {b : Bool} {t : ℝ} (ht : t ∈ MarkedCurve.params (!b)) :
    t ∈ paramDomain b := by
  cases b
  · trivial
  · simpa [MarkedCurve.params, paramDomain] using ht

/-- The vector along which an official curve leaves a point. -/
theorem outward_toCurve {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ paramDomain (D.isArc i)) :
    (toCurve D i).outward t = (if t = 1 then (-1 : ℝ) else 1) •
      curveVelocityWithin S (D.isArc i) (D.curve i) t := by
  have h : (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (toCurve D i).toFun
      (MarkedCurve.domain (toCurve D i).loop) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      curveVelocityWithin S (D.isArc i) (D.curve i) t := by
    rw [← velocity_param ht, curveVelocityWithin, ← domain_eq]
    rfl
  by_cases h1 : t = 1
  · exact (if_pos h1).trans ((congrArg Neg.neg h).trans (by rw [if_pos h1, neg_one_smul]; rfl))
  · exact (if_neg h1).trans (h.trans (by rw [if_neg h1, one_smul]))

/-- The directions of a strand are the official ones. -/
theorem isStrandDirection_iff {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ paramDomain (D.isArc i))
    {v : EuclideanSpace ℝ (Fin 2)} :
    D.IsStrandDirection i t v ↔ v ≠ 0 ∧ (SameRay ℝ v ((toCurve D i).outward t) ∨
      D.curve i t ∉ (S.marked : Set S.carrier) ∧ SameRay ℝ v (-(toCurve D i).outward t)) := by
  have hV := D.isTransverse.2.2.1 i t ht
  have hm := D.isTransverse.mem_marked_iff ht
  rw [outward_toCurve ht]
  set V := curveVelocityWithin S (D.isArc i) (D.curve i) t with hVdef
  set e : ℝ := if t = 1 then (-1 : ℝ) else 1 with he
  have he0 : e ≠ 0 := by rw [he]; split_ifs <;> norm_num
  have key : ∀ a b : ℝ, 0 < a * b → SameRay ℝ (a • V) (b • V) := fun a b h => by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ((SameRay.refl (R := ℝ) V).pos_smul_left ha).pos_smul_right hb
    · have := ((SameRay.refl (R := ℝ) (-V)).pos_smul_left (neg_pos.2 ha)).pos_smul_right
        (neg_pos.2 hb)
      simpa using this
  constructor
  · rintro ⟨r, hr, hri, rfl⟩
    refine ⟨smul_ne_zero hr hV, ?_⟩
    by_cases hp : D.curve i t ∈ S.marked
    · obtain ⟨hi, b, rfl⟩ := hm.1 hp
      refine Or.inl (key _ _ ?_)
      cases b
      · have := (hri hi).1 rfl
        simpa [he, endParam] using this
      · have := (hri hi).2 rfl
        simpa [he, endParam] using this
    · rcases lt_or_gt_of_ne (mul_ne_zero hr he0) with h | h
      · exact Or.inr ⟨hp, by rw [← neg_smul]; exact key _ _ (by linarith)⟩
      · exact Or.inl (key _ _ h)
  · rintro ⟨hv, h | ⟨hp, h⟩⟩
    · obtain ⟨r, hr, rfl⟩ := h.exists_pos_right hv (smul_ne_zero he0 hV)
      refine ⟨r * e, mul_ne_zero hr.ne' he0, fun _ => ⟨?_, ?_⟩, by rw [mul_smul]⟩
      · rintro rfl
        simpa [he] using hr
      · rintro rfl
        simpa [he] using hr
    · obtain ⟨r, hr, rfl⟩ := h.exists_pos_right hv (neg_ne_zero.2 (smul_ne_zero he0 hV))
      refine ⟨-(r * e), neg_ne_zero.2 (mul_ne_zero hr.ne' he0), fun hi => ?_,
        by rw [smul_neg, neg_smul, mul_smul]⟩
      have h2 : ∀ b, t ≠ endParam b := fun b hb => hp (hm.2 ⟨hi, b, hb⟩)
      exact ⟨fun h => absurd h (h2 false), fun h => absurd h (h2 true)⟩

end Curves

section Strands

variable {D : CurveDiagram S} {i j : Fin D.numCurves} {t u : ℝ}

open Classical in
/-- The strands of the multicurve are those of the diagram. -/
theorem mem_strands_iff {p : S.carrier} :
    (member D i, t) ∈ multicurveStrands (curves D) p ↔
      t ∈ MarkedCurve.params (!D.isArc i) ∧ D.curve i t = p := by
  refine and_congr_right fun ht => ?_
  rw [← param_of_mem (mem_paramDomain ht)]
  rfl

/-- Two parameters in one period which differ by an integer are equal. -/
theorem eq_of_add_int (ht : t ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1) {k : ℤ} (hk : u = t + k) :
    t = u := by
  have h1 : (-1 : ℝ) < k := by linarith [ht.2, hu.1]
  have h2 : (k : ℝ) < 1 := by linarith [ht.1, hu.2]
  have h3 : -1 < k := by exact_mod_cast h1
  have h4 : k < 1 := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  simp [hk]

/-- The official parameters off the marked points. -/
theorem mem_of_notMem_marked (ht : t ∈ MarkedCurve.params (!D.isArc i))
    (h : D.curve i t ∉ S.marked) : t ∈ innerDomain (D.isArc i) ∧ t ∈ Ico (0 : ℝ) 1 := by
  have h1 : t ∈ innerDomain (D.isArc i) :=
    (mem_innerDomain_or_eq_endParam (mem_paramDomain ht)).resolve_right fun h' =>
      h ((D.isTransverse.mem_marked_iff (mem_paramDomain ht)).2 h')
  refine ⟨h1, ?_⟩
  cases hi : D.isArc i
  · simpa [hi, MarkedCurve.params] using ht
  · rw [hi] at h1
    exact Ioo_subset_Ico_self h1

/-- A direction at a point belongs to one strand. -/
theorem strand_eq (ht : t ∈ MarkedCurve.params (!D.isArc i))
    (hu : u ∈ MarkedCurve.params (!D.isArc j)) (h : D.curve i t = D.curve j u)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : D.IsStrandDirection i t v)
    (hv' : D.IsStrandDirection j u v) : i = j ∧ t = u := by
  obtain ⟨rfl, ⟨k, hk⟩, h2⟩ := hv.unique hv' (mem_paramDomain ht) (mem_paramDomain hu) h
  refine ⟨rfl, ?_⟩
  cases hi : D.isArc i
  · simp only [hi, MarkedCurve.params, Bool.not_false, if_true] at ht hu
    exact eq_of_add_int ht hu hk
  · exact (h2 hi).symm

/-- The vector along which a strand leaves a point is a direction of it. -/
theorem isStrandDirection_outward (ht : t ∈ paramDomain (D.isArc i)) :
    D.IsStrandDirection i t ((toCurve D i).outward t) :=
  (isStrandDirection_iff ht).2 ⟨by
    rw [outward_toCurve ht]
    exact smul_ne_zero (by split_ifs <;> norm_num) (D.isTransverse.2.2.1 i t ht),
    Or.inl (SameRay.refl _)⟩

open Classical in
/-- The multicurve of a diagram is transverse in the official sense. -/
theorem isTransverseMulticurve_curves (D : CurveDiagram S) :
    IsTransverseMulticurve (curves D) := by
  intro p
  refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨x, t⟩ ha ⟨y, u⟩ hb hne
    obtain ⟨i, rfl⟩ := (member D).surjective x
    obtain ⟨j, rfl⟩ := (member D).surjective y
    obtain ⟨ht, rfl⟩ := mem_strands_iff.1 ha
    obtain ⟨hu, he⟩ := mem_strands_iff.1 hb
    have key : ¬D.IsStrandDirection j u ((toCurve D i).outward t) := fun h => by
      obtain ⟨rfl, rfl⟩ := strand_eq ht hu he.symm
        (isStrandDirection_outward (mem_paramDomain ht)) h
      exact hne rfl
    have h0 : (toCurve D i).outward t ≠ 0 :=
      ((isStrandDirection_iff (mem_paramDomain ht)).1
        (isStrandDirection_outward (mem_paramDomain ht))).1
    rw [isStrandDirection_iff (mem_paramDomain hu), he] at key
    refine ⟨fun _ h => key ⟨h0, Or.inl h⟩, fun hp h => key ⟨h0, ?_⟩⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_span_singleton_self ((toCurve D i).outward t) :
        (toCurve D i).outward t ∈ Submodule.span ℝ {(toCurve D j).outward u})
    rw [← hr]
    rcases le_total 0 r with h' | h'
    · exact Or.inl (SameRay.nonneg_smul_left (SameRay.refl _) h')
    · refine Or.inr ⟨hp, ?_⟩
      rw [← neg_smul_neg]
      exact SameRay.nonneg_smul_left (SameRay.refl _) (neg_nonneg.2 h')
  · by_contra hlt
    have h3 : (3 : ℕ∞) ≤ (multicurveStrands (curves D) p).encard := by
      have := Order.add_one_le_of_lt (not_le.1 hlt)
      exact le_of_eq_of_le (by norm_num) this
    obtain ⟨X, hX, hX3⟩ := Set.exists_subset_encard_eq h3
    obtain ⟨⟨x, r⟩, ⟨y, t⟩, ⟨z, u⟩, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 hX3
    obtain ⟨i, rfl⟩ := (member D).surjective x
    obtain ⟨j, rfl⟩ := (member D).surjective y
    obtain ⟨k, rfl⟩ := (member D).surjective z
    obtain ⟨hr, hi⟩ := mem_strands_iff.1 (hX (Or.inl rfl))
    obtain ⟨ht, hj⟩ := mem_strands_iff.1 (hX (Or.inr (Or.inl rfl)))
    obtain ⟨hu, hk⟩ := mem_strands_iff.1 (hX (Or.inr (Or.inr rfl)))
    obtain ⟨hr, hr'⟩ := mem_of_notMem_marked hr (hi ▸ hp)
    obtain ⟨ht, ht'⟩ := mem_of_notMem_marked ht (hj ▸ hp)
    obtain ⟨hu, hu'⟩ := mem_of_notMem_marked hu (hk ▸ hp)
    rcases D.isTransverse.2.2.2.2.2.2.1 i j k r hr t ht u hu (hi.trans hj.symm) (hj.trans hk.symm)
      with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
    · exact hxy (by rw [eq_of_add_int hr' ht' hm])
    · exact hyz (by rw [eq_of_add_int ht' hu' hm])
    · exact hxz (by rw [eq_of_add_int hr' hu' hm])

end Strands

section Links

variable (L : Link S)

open Classical in
/-- **A link as an official link**: the strand `a` is at or above the strand `b` through the same
point when its height is at least that of `b`. -/
def toLink : MulticurveLink (𝓡∂ 2) (S.marked : Set S.carrier) where
  curves := curves L.toCurveDiagram
  transverse := isTransverseMulticurve_curves L.toCurveDiagram
  Over a b := (∃ p, a ∈ multicurveStrands (curves L.toCurveDiagram) p ∧
      b ∈ multicurveStrands (curves L.toCurveDiagram) p) ∧
    L.height ((member L.toCurveDiagram).symm b.1) b.2 ≤
      L.height ((member L.toCurveDiagram).symm a.1) a.2
  mem_of_over a b h := h.1
  over_total p a ha b hb := (le_total _ _).imp (fun h => ⟨⟨p, ha, hb⟩, h⟩) fun h => ⟨⟨p, hb, ha⟩, h⟩
  over_trans a b c := by
    rintro ⟨⟨p, ha, hb⟩, h⟩ ⟨⟨q, hb', hc⟩, h'⟩
    exact ⟨⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩, h'.trans h⟩
  over_antisymm p hp := by
    rintro ⟨x, t⟩ ha ⟨y, u⟩ hb ⟨-, h⟩ ⟨-, h'⟩
    obtain ⟨i, rfl⟩ := (member L.toCurveDiagram).surjective x
    obtain ⟨j, rfl⟩ := (member L.toCurveDiagram).surjective y
    simp only [Equiv.symm_apply_apply] at h h'
    obtain ⟨ht, hi⟩ := mem_strands_iff.1 ha
    obtain ⟨hu, hj⟩ := mem_strands_iff.1 hb
    obtain ⟨ht, ht'⟩ := mem_of_notMem_marked ht (hi ▸ hp)
    obtain ⟨hu, hu'⟩ := mem_of_notMem_marked hu (hj ▸ hp)
    by_contra hne
    refine L.height_ne i j t ht u hu (hi.trans hj.symm) ?_ (le_antisymm h' h)
    rintro ⟨rfl, m, hm⟩
    exact hne (by rw [eq_of_add_int ht' hu' hm])

variable {L} {p : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)}

open Classical in
/-- The directions of the strands of a link are the official ones. -/
theorem hasDirection_iff {i : Fin L.numCurves} {t : ℝ} :
    (toLink L).HasDirection p (member L.toCurveDiagram i, t) v ↔
      t ∈ MarkedCurve.params (!L.isArc i) ∧ L.curve i t = p ∧ L.IsStrandDirection i t v := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨ht, rfl⟩ := mem_strands_iff.1 h1
    exact ⟨ht, rfl, (isStrandDirection_iff (mem_paramDomain ht)).2 h2⟩
  · rintro ⟨ht, rfl, h⟩
    exact ⟨mem_strands_iff.2 ⟨ht, rfl⟩, (isStrandDirection_iff (mem_paramDomain ht)).1 h⟩

/-- Each strand of a diagram has an official parameter. -/
theorem exists_params {D : CurveDiagram S} {i : Fin D.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) (h : D.IsStrandDirection i t v) :
    ∃ u ∈ MarkedCurve.params (!D.isArc i), D.curve i u = D.curve i t ∧
      D.IsStrandDirection i u v := by
  cases hi : D.isArc i
  · refine ⟨Int.fract t, by simpa [MarkedCurve.params] using Int.fract_lt_one t, ?_, ?_⟩
    · simpa using (D.isTransverse.periodic hi).sub_int_mul_eq ⌊t⌋ (x := t)
    · obtain ⟨r, hr, -, rfl⟩ := h
      refine ⟨r, hr, fun h => by simp [hi] at h, ?_⟩
      have := D.curveVelocityWithin_add_int hi t (-⌊t⌋)
      rw [hi, ← this, Int.fract]
      push_cast
      rw [sub_eq_add_neg]
  · exact ⟨t, by simpa [hi, MarkedCurve.params, paramDomain] using ht, rfl, h⟩

open Classical in
/-- The directions at a point of the strands of a link are the official ones. -/
theorem mem_directions_iff : v ∈ L.directions p ↔ ∃ a, (toLink L).HasDirection p a v := by
  constructor
  · rintro ⟨i, t, ht, rfl, h⟩
    obtain ⟨u, hu, h1, h2⟩ := exists_params ht h
    exact ⟨(member L.toCurveDiagram i, u), hasDirection_iff.2 ⟨hu, h1, h2⟩⟩
  · rintro ⟨⟨x, t⟩, h⟩
    obtain ⟨i, rfl⟩ := (member L.toCurveDiagram).surjective x
    obtain ⟨ht, h1, h2⟩ := hasDirection_iff.1 h
    exact ⟨i, t, mem_paramDomain ht, h1, h2⟩

/-- **The layering at a point.** The strand in the direction `v` is officially at or above the one
in the direction `w` exactly when the second does not pass over the first. -/
theorem above_iff : (toLink L).Above p v w ↔
    v ∈ L.directions p ∧ w ∈ L.directions p ∧ ¬L.IsOver p w v := by
  classical
  constructor
  · rintro ⟨a, b, ha, hb, -, hab⟩
    refine ⟨mem_directions_iff.2 ⟨a, ha⟩, mem_directions_iff.2 ⟨b, hb⟩, ?_⟩
    rintro ⟨j, u, hu, i, t, ht, hj, hi, hlt, hw, hv⟩
    obtain ⟨x, s⟩ := a
    obtain ⟨y, r⟩ := b
    obtain ⟨k, rfl⟩ := (member L.toCurveDiagram).surjective x
    obtain ⟨l, rfl⟩ := (member L.toCurveDiagram).surjective y
    obtain ⟨hs, h1, h2⟩ := hasDirection_iff.1 ha
    obtain ⟨hr, h3, h4⟩ := hasDirection_iff.1 hb
    simp only [Equiv.symm_apply_apply] at hab
    rw [Link.height_eq h4 hw (mem_paramDomain hr) hu (h3.trans hj.symm),
      Link.height_eq h2 hv (mem_paramDomain hs) ht (h1.trans hi.symm)] at hab
    exact hab.not_gt hlt
  · rintro ⟨hv, hw, hno⟩
    obtain ⟨⟨x, s⟩, ha⟩ := mem_directions_iff.1 hv
    obtain ⟨⟨y, r⟩, hb⟩ := mem_directions_iff.1 hw
    refine ⟨_, _, ha, hb, ⟨p, ha.1, hb.1⟩, not_lt.1 fun hlt => hno ?_⟩
    obtain ⟨k, rfl⟩ := (member L.toCurveDiagram).surjective x
    obtain ⟨l, rfl⟩ := (member L.toCurveDiagram).surjective y
    obtain ⟨hs, h1, h2⟩ := hasDirection_iff.1 ha
    obtain ⟨hr, h3, h4⟩ := hasDirection_iff.1 hb
    simp only [Equiv.symm_apply_apply] at hlt
    exact ⟨l, r, mem_paramDomain hr, k, s, mem_paramDomain hs, h3, h1, hlt, h4, h2⟩

end Links

end Published3.Links.MarkedLink
