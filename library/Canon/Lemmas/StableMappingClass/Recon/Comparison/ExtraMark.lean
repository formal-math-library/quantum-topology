/-
The classes over the class of a smooth curve under forgetting the last mark.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPreimage
import Canon.Lemmas.StableMappingClass.Recon.Pinching.MovingPoint

/-!
# A smooth curve with one more mark

A point of a smooth curve gives a class of curves with one more mark: the curve with that mark,
or, at a mark, the curve with a sphere glued there.  These are all the classes which forgetting
the last mark sends to that of the curve, and they differ for different points when the curve
has no automorphism but the identity.

## Main definitions

* `StableMappingClass.Recon.extraMarkClass C x`: the class given by the point `x`.

## Main results

* `forgetClass_extraMarkClass`: it lies over the class of the curve.
* `exists_extraMarkClass_eq`: every class over it is one of them.
* `injective_extraMarkClass`: distinct points give distinct classes.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g m : ℕ}

/-- The class of `C` with `x` as a further mark, or with a sphere glued at `x` when it is a
mark. -/
def extraMarkClass (C : StableNodalCurve g (m + 1)) (x : C.carrier) :
    StableNodalCurve.Moduli g (m + 2) :=
  open Classical in
  if h : ∃ D : StableNodalCurve g (m + 2), IsPresented D ∅ (Fin.snoc C.mark x) then .mk h.choose
  else moduliSection g (Classical.epsilon fun i => C.mark i = x)
    (.mk exists_threePointedSphere.choose) (.mk C)

variable {C : StableNodalCurve g (m + 1)}

/-- The marks with a further point are distinct exactly when the point is no mark. -/
theorem not_isPresented_snoc_mark {D : StableNodalCurve g (m + 2)} (i : Fin (m + 1)) :
    ¬IsPresented D ∅ (Fin.snoc C.mark (C.mark i)) := fun ⟨e, _, he⟩ =>
  (Fin.castSucc_lt_last i).ne (D.injective_mark ((he i.castSucc).trans (by
    rw [he (Fin.last (m + 1)), Fin.snoc_castSucc, Fin.snoc_last])))

/-- At a mark the class is that of the section there. -/
theorem extraMarkClass_mark (C : StableNodalCurve g (m + 1)) (i : Fin (m + 1))
    (q : StableNodalCurve.Moduli 0 3) :
    extraMarkClass C (C.mark i) = moduliSection g i q (.mk C) := by
  have := subsingleton_moduli_zero_three
  have hi : (Classical.epsilon fun j => C.mark j = C.mark i) = i :=
    C.injective_mark (Classical.epsilon_spec (p := fun j => C.mark j = C.mark i) ⟨i, rfl⟩)
  rw [extraMarkClass, dif_neg fun ⟨_, h⟩ => not_isPresented_snoc_mark i h, hi,
    Subsingleton.elim q]

/-- A curve with the further mark has that class. -/
theorem extraMarkClass_eq_mk {x : C.carrier} {D : StableNodalCurve g (m + 2)}
    (hD : IsPresented D ∅ (Fin.snoc C.mark x)) : extraMarkClass C x = .mk D := by
  have h : ∃ D : StableNodalCurve g (m + 2), IsPresented D ∅ (Fin.snoc C.mark x) := ⟨D, hD⟩
  rw [extraMarkClass, dif_pos h]
  exact h.choose_spec.mk_eq hD rfl fun _ => rfl

/-- Off the marks there is a curve with the further mark. -/
theorem exists_presented_extraMark (hC : C.nodes = 0) {x : C.carrier} (hx : x ∉ range C.mark)
    (h : 2 < 2 * g + (m + 1)) : ∃ D : StableNodalCurve g (m + 2), D.nodes = 0 ∧
      IsPresented D ∅ (Fin.snoc C.mark x) ∧ extraMarkClass C x = .mk D := by
  obtain ⟨D, e, hD, he⟩ := exists_smooth_curve C hC (Fin.snoc C.mark x)
    (Fin.snoc_injective_iff.2 ⟨C.injective_mark, hx⟩) (k := m + 2) (by omega)
  have hP : IsPresented D ∅ (Fin.snoc C.mark x) :=
    ⟨e, by rw [image_empty, nodePairs_eq_empty hD], he⟩
  exact ⟨D, hD, hP, extraMarkClass_eq_mk hP⟩

/-- A presentation of a curve with the further mark stabilises to the curve. -/
theorem isStabilisation_of_presented_extraMark (hC : C.nodes = 0) {x : C.carrier}
    {D : StableNodalCurve g (m + 2)} (hD : IsPresented D ∅ (Fin.snoc C.mark x)) :
    D.IsStabilisation C := by
  obtain ⟨e, he, hm⟩ := hD
  refine ⟨e.toEquiv, e.mdifferentiable_toFun, (biholHomeomorph e).isOpenEmbedding,
    Or.inl ⟨e.toEquiv.surjective, ?_, fun j => ?_⟩⟩
  · rw [← he, nodePairs_eq_empty hC]
  · rw [hm, Fin.snoc_castSucc]

/-- **The class of a point lies over the curve.** -/
theorem forgetClass_extraMarkClass (hC : C.nodes = 0) (h : 2 < 2 * g + (m + 1)) (x : C.carrier) :
    forgetClass h (extraMarkClass C x) = .mk C := by
  by_cases hx : x ∈ range C.mark
  · obtain ⟨i, rfl⟩ := hx
    rw [extraMarkClass_mark C i (.mk exists_threePointedSphere.choose), forgetClass_moduliSection]
  · obtain ⟨D, -, hD, hxD⟩ := exists_presented_extraMark hC hx h
    rw [hxD, forgetClass_eq h (isStabilisation_of_presented_extraMark hC hD)]

/-- A curve over a smooth curve is smooth, or lies on a section. -/
theorem exists_isPresented_or_mem_range_section (h : 2 < 2 * g + (m + 1))
    {C' : StableNodalCurve g (m + 2)} {A : StableNodalCurve g (m + 1)}
    (hA : C'.IsStabilisation A) (hA0 : A.nodes = 0) (q : StableNodalCurve.Moduli 0 3) :
    (∃ y, IsPresented C' ∅ (Fin.snoc A.mark y)) ∨
      ∃ j, StableNodalCurve.Moduli.mk C' ∈ range (moduliSection g j q) := by
  obtain ⟨i, hi, hio, ⟨hs, hn, hm⟩ | ⟨P, rfl, hg, hc, -, hn, -⟩⟩ := hA
  · obtain ⟨f, hf⟩ := exists_biholomorph_of_bijective hi hio ⟨hio.injective, hs⟩
    refine Or.inl ⟨f.toEquiv.symm (C'.mark (Fin.last (m + 1))), f, ?_, fun j => ?_⟩
    · rw [hn, nodePairs_eq_empty hA0, image_empty, image_empty]
    · induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last, f.toEquiv.apply_symm_apply]
      | cast j => rw [Fin.snoc_castSucc, hf, hm]
  rw [nodePairs_eq_empty hA0, image_empty] at hn
  rw [ncard_special_eq] at hc
  obtain ⟨a, r, hrS, -, har, haP, p, hpr, hS, ⟨j, rfl⟩ | ⟨-, b, hbp, -, hbP⟩⟩ :=
    exists_pair_data h hg (show (otherSpecial C').ncard = 2 by omega)
  swap
  · have hpS : p ∈ otherSpecial C' := by simp [hS]
    exact (notMem_empty _ (hn.ge
      (Or.inr ⟨a, b, r, p, hrS.2, hpS.2, hpr.symm, haP, hbP, har, hbp, rfl⟩))).elim
  refine Or.inr ⟨j, (mk_mem_range_moduliSection_iff h j q C').2 ⟨?_, hg, ?_⟩⟩
  · exact (show C'.mark j.castSucc ∈ otherSpecial C' by simp [hS]).2
  · rw [specialPoints, show {x | ∃ z ∈ C'.nodePairs, x ∈ z} = C'.branchSet from
      Set.ext fun y => mem_branchSet_iff.symm, ncard_special_eq]
    omega

/-- **Every class over the curve is that of a point.** -/
theorem exists_extraMarkClass_eq (hC : C.nodes = 0) (h : 2 < 2 * g + (m + 1))
    {z : StableNodalCurve.Moduli g (m + 2)} (hz : forgetClass h z = .mk C) :
    ∃ x, extraMarkClass C x = z := by
  obtain ⟨q⟩ : Nonempty (StableNodalCurve.Moduli 0 3) := ⟨.mk exists_threePointedSphere.choose⟩
  obtain ⟨C', rfl⟩ := exists_mk_eq z
  obtain ⟨A, hA⟩ := exists_isStabilisation h C'
  obtain ⟨φ, hφ⟩ := mk_eq_mk_iff.1 ((forgetClass_eq h hA).symm.trans hz)
  have hA0 : A.nodes = 0 := by
    obtain ⟨τ, -⟩ := hφ.exists_equiv
    rw [Fin.equiv_iff_eq.1 ⟨τ⟩, hC]
  rcases exists_isPresented_or_mem_range_section h hA hA0 q with ⟨y, hy⟩ | ⟨j, w, hw⟩
  · have hy' := hy.map φ
    rw [image_empty] at hy'
    refine ⟨φ.toEquiv y, extraMarkClass_eq_mk ?_⟩
    convert hy' using 1
    rw [Fin.comp_snoc, funext hφ.2]
    rfl
  · refine ⟨C.mark j, ?_⟩
    rw [extraMarkClass_mark C j q, ← hw]
    congr 1
    rw [← hz, ← hw, forgetClass_moduliSection]

/-- The sections at two marks have distinct values. -/
theorem eq_of_moduliSection_eq (h : 2 < 2 * g + (m + 1)) {i j : Fin (m + 1)}
    {q : StableNodalCurve.Moduli 0 3} {x y : StableNodalCurve.Moduli g (m + 1)}
    (hxy : moduliSection g i q x = moduliSection g j q y) : i = j := by
  by_contra hij
  obtain ⟨D, hD⟩ := exists_mk_eq (moduliSection g i q x)
  obtain ⟨hmi, hgen, hcard⟩ := (mk_mem_range_moduliSection_iff h i q D).1 ⟨x, hD.symm⟩
  obtain ⟨hmj, -, -⟩ :=
    (mk_mem_range_moduliSection_iff h j q D).1 ⟨y, hxy.symm.trans hD.symm⟩
  set L := Fin.last (m + 1)
  have hfin : ((specialPoints D.nodePairs D.mark) ∩ connectedComponent (D.mark L)).Finite :=
    finite_of_ncard_ne_zero (by omega)
  have hsub : D.mark '' {i.castSucc, j.castSucc, L} ⊆
      specialPoints D.nodePairs D.mark ∩ connectedComponent (D.mark L) := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨Or.inl (mem_range_self k), ?_⟩
    rcases hk with rfl | rfl | rfl
    exacts [hmi, hmj, mem_connectedComponent]
  have heq := eq_of_subset_of_ncard_le hsub (by
    rw [hcard, ncard_image_of_injective _ D.injective_mark, ncard_insert_of_notMem, ncard_pair]
    · exact (Fin.castSucc_lt_last j).ne
    · rintro (hk | hk)
      exacts [hij (Fin.castSucc_injective _ hk), (Fin.castSucc_lt_last i).ne hk]) hfin
  have hnb : ∀ z ∈ D.nodePairs, ∀ a ∈ z, a ∉ connectedComponent (D.mark L) :=
    fun z hz a ha haP => by
      obtain ⟨k, -, rfl⟩ := heq.ge ⟨Or.inr ⟨z, hz, ha⟩, haP⟩
      exact mark_notMem_branchSet D k (mem_branchSet_iff.2 ⟨z, hz, ha⟩)
  obtain ⟨hg, hu⟩ := genus_eq_of_component_closed D (x := D.mark L)
    fun z hz a ha haP => absurd haP (hnb z hz a ha)
  have hn : D.nodes = 0 := by
    rw [← ncard_nodePairs, ncard_eq_zero (show D.nodePairs.Finite from finite_range _)]
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    induction z using Sym2.ind with
    | h a b => exact hnb _ hz a (Sym2.mem_mk_left _ _) (hu.ge (mem_univ a))
  have hm := ncard_le_ncard (show range D.mark ⊆
    specialPoints D.nodePairs D.mark ∩ connectedComponent (D.mark L) from
      fun a ha => ⟨Or.inl ha, hu.ge (mem_univ a)⟩) hfin
  rw [hcard, ← Nat.card_coe_set_eq, Nat.card_range_of_injective D.injective_mark,
    Nat.card_fin] at hm
  omega

/-- **Distinct points give distinct classes**, on a curve without automorphisms. -/
theorem injective_extraMarkClass (hC : C.nodes = 0) (hAut : automorphisms C = ⊥)
    (h : 2 < 2 * g + (m + 1)) : Injective (extraMarkClass C) := by
  obtain ⟨q⟩ : Nonempty (StableNodalCurve.Moduli 0 3) := ⟨.mk exists_threePointedSphere.choose⟩
  have hnodal : ∀ {i : Fin (m + 1)} {D : StableNodalCurve g (m + 2)},
      moduliSection g i q (.mk C) = .mk D → D.nodes ≠ 0 := fun {i D} hD h0 => by
    obtain ⟨S, rfl⟩ := exists_mk_eq q
    obtain ⟨D', hD', hP⟩ :=
      exists_presented_moduliSection (isPresented_self C) (isPresented_self S) i
    obtain ⟨e, he, -⟩ := hP.of_mk_eq (hD'.symm.trans hD)
    rw [nodePairs_eq_empty h0] at he
    exact (he.le (mem_image_of_mem _ (Or.inr rfl))).elim
  intro x y hxy
  by_cases hx : x ∈ range C.mark <;> by_cases hy : y ∈ range C.mark
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    rw [extraMarkClass_mark C i q, extraMarkClass_mark C j q] at hxy
    rw [eq_of_moduliSection_eq h hxy]
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨D, hD, -, hyD⟩ := exists_presented_extraMark hC hy h
    rw [extraMarkClass_mark C i q, hyD] at hxy
    exact absurd hD (hnodal hxy)
  · obtain ⟨i, rfl⟩ := hy
    obtain ⟨D, hD, -, hxD⟩ := exists_presented_extraMark hC hx h
    rw [extraMarkClass_mark C i q, hxD] at hxy
    exact absurd hD (hnodal hxy.symm)
  obtain ⟨D, -, ⟨e, -, hmD⟩, hxD⟩ := exists_presented_extraMark hC hx h
  obtain ⟨E, -, ⟨f, -, hmE⟩, hyE⟩ := exists_presented_extraMark hC hy h
  obtain ⟨φ, hφ⟩ := mk_eq_mk_iff.1 ((hxD.symm.trans hxy).trans hyE)
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = biholTrans (biholTrans e φ) (biholSymm f) := ⟨_, rfl⟩
  have hσ : ∀ j, σ.toEquiv (Fin.snoc (α := fun _ => C.carrier) C.mark x j) =
      Fin.snoc (α := fun _ => C.carrier) C.mark y j := fun j => by
    rw [hσdef]
    change f.toEquiv.symm (φ.toEquiv (e.toEquiv _)) = _
    rw [← hmD, ← hφ.2, hmE, f.toEquiv.symm_apply_apply]
  have hmem : σ.toEquiv ∈ automorphisms C := mem_automorphisms.2 ⟨σ, ⟨by
    rw [nodePairs_eq_empty hC, image_empty], fun j => by
      have hj := hσ j.castSucc
      simp only [Fin.snoc_castSucc] at hj
      exact hj.symm⟩, rfl⟩
  rw [hAut, Subgroup.mem_bot] at hmem
  have hlast := hσ (Fin.last (m + 1))
  simpa only [Fin.snoc_last, hmem, Equiv.Perm.one_apply] using hlast

end StableMappingClass.Recon
