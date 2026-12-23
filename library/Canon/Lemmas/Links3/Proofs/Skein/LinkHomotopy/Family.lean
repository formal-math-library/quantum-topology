/-
A family of links on a marked surface is an official homotopy of links.
-/
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.ChangeOfParameter
import Canon.Lemmas.Links3.Proofs.Skein.LinkHomotopy.Comparison
import Canon.Lemmas.Links3.Proofs.Skein.MarkedLinks

/-!
# Families of links as official homotopies

A family of links of one shape is a homotopy in the sense of `Skein.MulticurveLink.Homotopic` from
its first link to its last one, which may be parametrised backwards.

## Main results

* `Published3.Links.MarkedLink.homotopic_of_family`: the homotopy given by a family.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface _root_.Skein _root_.Skein.HomotopicMulticurves
open _root_.Skein.MulticurveLink (normParam revParam strandAt)

/-- The plane has dimension two. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {S : Canon.MarkedSurface}

open Classical in
/-- The members of an official link are the curves of the link. -/
def linkMember (L : Link S) : Fin L.numCurves ≃ (toLink L).curves :=
  member L.toCurveDiagram

open Classical in
/-- The member of an official link as a curve. -/
theorem linkMember_fst (L : Link S) (i : Fin L.numCurves) :
    (linkMember L i).1 = toCurve L.toCurveDiagram i := rfl

/-- The representative of a parameter gives the same point and the same height. -/
theorem normParam_spec (L : Link S) {i : Fin L.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (L.isArc i)) :
    normParam (!L.isArc i) t ∈ MarkedCurve.params (!L.isArc i) ∧
      L.curve i (normParam (!L.isArc i) t) = L.curve i t ∧
      L.height i (normParam (!L.isArc i) t) = L.height i t := by
  cases hi : L.isArc i
  · refine ⟨by simpa [normParam, MarkedCurve.params] using Int.fract_lt_one t, ?_, ?_⟩
    · simpa [normParam] using (L.isTransverse.periodic hi).sub_int_mul_eq ⌊t⌋ (x := t)
    · simpa [normParam] using (L.periodic_height i hi).sub_int_mul_eq ⌊t⌋ (x := t)
  · exact ⟨by simpa [hi, normParam, MarkedCurve.params, paramDomain] using ht, rfl, rfl⟩

open Classical in
/-- The official comparison of two strands through one point is that of the heights. -/
theorem over_strandAt_iff (L : Link S) {i j : Fin L.numCurves} {t u : ℝ}
    (ht : t ∈ paramDomain (L.isArc i)) (hu : u ∈ paramDomain (L.isArc j))
    (h : L.curve i t = L.curve j u) :
    (toLink L).Over (strandAt (linkMember L i) t) (strandAt (linkMember L j) u) ↔
      L.height j u ≤ L.height i t := by
  obtain ⟨h1, h2, h3⟩ := normParam_spec L ht
  obtain ⟨h4, h5, h6⟩ := normParam_spec L hu
  have key : (toLink L).Over (strandAt (linkMember L i) t) (strandAt (linkMember L j) u) ↔
      L.height j (normParam (!L.isArc j) u) ≤ L.height i (normParam (!L.isArc i) t) := by
    refine (and_iff_right ⟨L.curve i t, mem_strands_iff.2 ⟨h1, h2⟩,
      mem_strands_iff.2 ⟨h4, h5.trans h.symm⟩⟩).trans ?_
    have e1 : ∀ k, (member L.toCurveDiagram).symm (linkMember L k) = k :=
      fun k => Equiv.symm_apply_apply _ k
    show L.height ((member L.toCurveDiagram).symm (linkMember L j)) _ ≤
      L.height ((member L.toCurveDiagram).symm (linkMember L i)) _ ↔ _
    rw [e1, e1]
    rfl
  rw [key, h3, h6]

/-- Running a curve backwards and stopping at its ends can be interchanged. -/
theorem projIcc_revParam (r : Bool) (t : ℝ) :
    (projIcc (0 : ℝ) 1 zero_le_one (revParam r t) : ℝ) =
      revParam r (projIcc (0 : ℝ) 1 zero_le_one t) := by
  cases r
  · rfl
  · simp only [revParam, if_true, coe_projIcc]
    rcases le_total t 0 with h | h
    · rw [min_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left h, sub_zero]
    rcases le_total t 1 with h' | h'
    · rw [min_eq_right (by linarith), min_eq_right h', max_eq_right (by linarith),
        max_eq_right h]
    · rw [min_eq_right (by linarith), min_eq_left h', max_eq_left (by linarith),
        max_eq_right zero_le_one, sub_self]

open Classical in
/-- **Families of links are official homotopies.** A family of links whose first link has the
curves and the crossing data of `L` and whose last link has those of `L'`, some curves being run
backwards, makes `L` and `L'` officially homotopic. -/
theorem homotopic_of_family (F : LinkFamily S) {L L' : Link S}
    (e : Fin L.numCurves ≃ Fin F.numCurves) (e' : Fin F.numCurves ≃ Fin L'.numCurves)
    (rev : Fin F.numCurves → Bool)
    (hA : ∀ i, F.isArc (e i) = L.isArc i) (hA' : ∀ i, L'.isArc (e' i) = F.isArc i)
    (hc : ∀ i, ∀ t ∈ paramDomain (L.isArc i), F.curve (e i) 0 t = L.curve i t)
    (hc' : ∀ i, ∀ t ∈ paramDomain (F.isArc i),
      F.curve i 1 t = L'.curve (e' i) (revParam (rev i) t))
    (hh : ∀ i j, ∀ t ∈ paramDomain (L.isArc i), ∀ u ∈ paramDomain (L.isArc j),
      L.curve i t = L.curve j u →
      (L.height j u ≤ L.height i t ↔ F.height (e j) 0 u ≤ F.height (e i) 0 t))
    (hh' : ∀ i j, ∀ t ∈ paramDomain (F.isArc i), ∀ u ∈ paramDomain (F.isArc j),
      F.curve i 1 t = F.curve j 1 u → (F.height j 1 u ≤ F.height i 1 t ↔
        L'.height (e' j) (revParam (rev j) u) ≤ L'.height (e' i) (revParam (rev i) t))) :
    (toLink L).Homotopic (toLink L') := by
  -- the curves of the family, constant beyond the ends of arcs
  have hdom : ∀ (a : Bool) t, (if a then (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) else t) ∈
      paramDomain a := fun a t => by
    cases a
    · trivial
    · exact (projIcc (0 : ℝ) 1 zero_le_one t).2
  refine ⟨(linkMember L).symm.trans (e.trans (e'.trans (linkMember L'))),
    fun x s => toCurve (F.link s).toCurveDiagram (e ((linkMember L).symm x)),
    fun x => rev (e ((linkMember L).symm x)), fun x => ?_, fun s => ?_, fun x y t u htu => ?_⟩
  · obtain ⟨i, rfl⟩ := (linkMember L).surjective x
    simp only [Equiv.symm_apply_apply, Equiv.trans_apply]
    refine ⟨⟨fun s => rfl, ?_, fun h s => ?_⟩, ?_, ?_⟩
    · refine ((F.contMDiffOn (e i)).mono (prod_mono (subset_univ _)
        (domain_eq (F.isArc (e i))).le)).congr fun p hp => ?_
      have h1 : (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) = p.1 := by rw [projIcc_of_mem _ hp.1]
      refine (param_of_mem (D := (F.link _).toCurveDiagram)
        ((domain_eq (F.isArc (e i))).le hp.2)).trans ?_
      rw [h1]
      rfl
    · have hi : F.isArc (e i) = true := by simpa using (show (!F.isArc (e i)) = false from h)
      have h0 : ∀ b s, param (F.link s).toCurveDiagram (e i) (endParam b) =
          F.curve (e i) s (endParam b) := fun b s =>
        param_of_mem (show _ ∈ paramDomain (F.isArc _) from hi ▸ endParam_mem_paramDomain b)
      exact ⟨(h0 false s).trans ((F.curve_endParam hi false s 0).trans (h0 false _).symm),
        (h0 true s).trans ((F.curve_endParam hi true s 0).trans (h0 true _).symm)⟩
    · refine Subtype.ext (Prod.ext (congrArg Bool.not (hA i)) (funext fun t => ?_))
      show F.curve (e i) 0 (if F.isArc (e i) then (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) else t) =
        L.curve i (if L.isArc i then (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) else t)
      rw [hA, hc i _ (hdom _ _)]
    · funext t
      show F.curve (e i) 1 (if F.isArc (e i) then (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) else t) =
        L'.curve (e' (e i)) (if L'.isArc (e' (e i)) then
          (projIcc (0 : ℝ) 1 zero_le_one (revParam (rev (e i)) t) : ℝ) else revParam (rev (e i)) t)
      rw [hA', hc' _ _ (hdom _ _)]
      split_ifs
      · rw [projIcc_revParam]
      · rfl
  · have h1 : (Finset.univ.val.map fun x =>
        toCurve (F.link s).toCurveDiagram (e ((linkMember L).symm x))) =
        curves (F.link s).toCurveDiagram :=
      ((Multiset.map_map (toCurve (F.link s).toCurveDiagram) ((linkMember L).symm.trans e)
        Finset.univ.val).symm.trans (congrArg _ (Multiset.map_univ_val_equiv _))).trans
        (Fin.univ_val_map _)
    rw [h1]
    exact isTransverseMulticurve_curves _
  · obtain ⟨i, rfl⟩ := (linkMember L).surjective x
    obtain ⟨j, rfl⟩ := (linkMember L).surjective y
    simp only [Equiv.symm_apply_apply, Equiv.trans_apply] at htu ⊢
    have ht : ∀ s, t s ∈ paramDomain (F.isArc (e i)) := fun s =>
      (hA i).symm ▸ (domain_eq (L.isArc i)).le (htu s).1
    have hu : ∀ s, u s ∈ paramDomain (F.isArc (e j)) := fun s =>
      (hA j).symm ▸ (domain_eq (L.isArc j)).le (htu s).2.1
    have h : ∀ s : unitInterval, F.curve (e i) s (t s) = F.curve (e j) s (u s) := fun s =>
      (param_of_mem (D := (F.link s).toCurveDiagram) (ht s)).symm.trans
        ((htu s).2.2.trans (param_of_mem (D := (F.link s).toCurveDiagram) (hu s)))
    have h0 := h 0
    have h1 := h 1
    simp only [Icc.coe_zero, Icc.coe_one] at h0 h1
    have h1' := h1
    rw [hc' _ _ (ht 1), hc' _ _ (hu 1)] at h1'
    rw [over_strandAt_iff L (hA i ▸ ht 0) (hA j ▸ hu 0)
      (by rw [← hc i _ (hA i ▸ ht 0), ← hc j _ (hA j ▸ hu 0), h0]),
      over_strandAt_iff L' (hA' _ ▸ revParam_mem _ (ht 1)) (hA' _ ▸ revParam_mem _ (hu 1)) h1',
      hh i j _ (hA i ▸ ht 0) _ (hA j ▸ hu 0)
      (by rw [← hc i _ (hA i ▸ ht 0), ← hc j _ (hA j ▸ hu 0), h0]),
      ← hh' _ _ _ (ht 1) _ (hu 1) h1]
    exact height_le_iff F ht hu h

end Published3.Links.MarkedLink
