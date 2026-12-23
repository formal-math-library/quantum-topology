/-
The classes of a stable curve with one further point.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Images
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Moving

/-!
# A further point on a stable curve

A point of a stable curve that is neither a branch nor marked gives a stable curve with one
further point.  Its class is a continuous function of the point, two classes are equal exactly
when an automorphism carries one point to the other, and forgetting gives the curve back.

## Main definitions

* `StableMappingClass.Recon.FreePoint C`: the points that are neither branches nor marked.
* `StableMappingClass.Recon.freeClass C x`: the class with `x` as the further point.

## Main results

* `continuous_freeClass`, `freeClass_eq_iff`, `forgetClass_freeClass`.
* `eq_freeClass_or_contracted`: over the class of `C` the other classes are contracted.
-/

open Set Function Filter Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- A point that is neither a branch nor marked. -/
abbrev FreePoint (C : StableNodalCurve g n) : Type :=
  {x : C.carrier // x ∉ range C.mark ∪ C.branchSet}

/-- The curve with a further point exists. -/
theorem exists_isPresented_snoc (x : FreePoint C) :
    ∃ D : StableNodalCurve g (n + 1), IsPresented D C.nodePairs (Fin.snoc C.mark x.1) := by
  have := C.compactSpace
  have : Nonempty C.carrier := ⟨x.1⟩
  have hbr : {y | ∃ z ∈ C.nodePairs, y ∈ z} = C.branchSet :=
    ext fun y => mem_branchSet_iff.symm
  obtain ⟨D, e, hP, hm⟩ := exists_stableNodalCurve g C.nodePairs (finite_range _)
    (fun z => not_isDiag_of_mem_nodePairs) (fun z hz z' hz' y => eq_of_mem_nodePairs hz hz')
    (Fin.snoc C.mark x.1) (Fin.snoc_injective_iff.2 ⟨C.injective_mark, fun h => x.2 (.inl h)⟩)
    (fun i z hz hi => by
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hi
        exact x.2 (.inr (mem_branchSet_iff.2 ⟨z, hz, hi⟩))
      | cast i =>
        rw [Fin.snoc_castSucc] at hi
        exact mark_notMem_branchSet C i (mem_branchSet_iff.2 ⟨z, hz, hi⟩))
    (fun F hF hFP => constant_of_eq_on_nodePairs C hF hFP)
    (by rw [ncard_nodePairs]; exact C.genus_eq) fun y => by
      rw [hbr]
      refine (three_le_genus_add_ncard C y).trans (Nat.add_le_add_left (ncard_le_ncard ?_
        (((finite_range _).union (finite_branchSet _)).inter_of_left _)) _)
      refine inter_subset_inter_left _ (union_subset_union_left _ ?_)
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, by rw [Fin.snoc_castSucc]⟩
  exact ⟨D, e, hP, hm⟩

/-- The class of the curve with a further point. -/
def freeClass (C : StableNodalCurve g n) (x : FreePoint C) : StableNodalCurve.Moduli g (n + 1) :=
  .mk (exists_isPresented_snoc x).choose

/-- It is the class of every such curve. -/
theorem freeClass_eq {x : FreePoint C} {D : StableNodalCurve g (n + 1)}
    (hD : IsPresented D C.nodePairs (Fin.snoc C.mark x.1)) : freeClass C x = .mk D :=
  (exists_isPresented_snoc x).choose_spec.mk_eq hD rfl fun _ => rfl

/-- An automorphism carries free points to free points. -/
theorem free_of_mem_automorphisms {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C)
    {x : C.carrier} : σ x ∈ range C.mark ∪ C.branchSet ↔ x ∈ range C.mark ∪ C.branchSet := by
  obtain ⟨e, ⟨hn, hm⟩, rfl⟩ := hσ
  have hb : ∀ y, e.toEquiv y ∈ C.branchSet ↔ y ∈ C.branchSet := fun y => by
    conv_lhs => rw [branchSet_eq_image hn.symm]
    exact e.toEquiv.injective.mem_set_image
  show e.toEquiv x ∈ range C.mark ∪ C.branchSet ↔ _
  refine or_congr ⟨fun ⟨i, hi⟩ => ⟨i, e.toEquiv.injective ?_⟩, fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩ (hb x)
  · rw [← hm, hi]
  · rw [hm, hi]

/-- **Two classes agree** exactly when an automorphism carries one point to the other. -/
theorem freeClass_eq_iff {x y : FreePoint C} :
    freeClass C x = freeClass C y ↔ ∃ σ ∈ automorphisms C, σ x.1 = y.1 := by
  obtain ⟨D, hD⟩ := exists_isPresented_snoc x
  obtain ⟨E, hE⟩ := exists_isPresented_snoc y
  rw [freeClass_eq hD, freeClass_eq hE]
  constructor
  · intro h
    obtain ⟨a, ha, hma⟩ := hD.of_mk_eq h
    obtain ⟨b, hb, hmb⟩ := hE
    refine ⟨(biholTrans a (biholSymm b)).toEquiv,
      ⟨biholTrans a (biholSymm b), ⟨?_, fun i => ?_⟩, rfl⟩, ?_⟩
    · refine (Sym2.map.injective b.toEquiv.injective).image_injective ?_
      rw [hb, ← ha, ← image_comp]
      simp [biholTrans, biholSymm, Sym2.map_map, comp_def]
    · refine b.toEquiv.injective ?_
      have h1 := hma i.castSucc
      have h2 := hmb i.castSucc
      rw [Fin.snoc_castSucc] at h1 h2
      simp [biholTrans, biholSymm, ← h1, ← h2]
    · refine b.toEquiv.injective ?_
      have h1 := hma (Fin.last n)
      have h2 := hmb (Fin.last n)
      rw [Fin.snoc_last] at h1 h2
      simp [biholTrans, biholSymm, ← h1, ← h2]
  · rintro ⟨_, ⟨e, ⟨hen, hem⟩, rfl⟩, hxy⟩
    obtain ⟨b, hb, hmb⟩ := hE
    have hEx : IsPresented E C.nodePairs (Fin.snoc C.mark x.1) := by
      refine ⟨biholTrans e b, ?_, fun i => ?_⟩
      · rw [← hb]
        conv_rhs => rw [← hen, ← image_comp]
        simp [biholTrans, Sym2.map_map, comp_def]
      · induction i using Fin.lastCases with
        | last =>
          rw [hmb, Fin.snoc_last, Fin.snoc_last]
          exact congrArg b.toEquiv hxy.symm
        | cast i =>
          rw [hmb, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact congrArg b.toEquiv (hem i)
    exact hD.mk_eq hEx rfl fun _ => rfl

/-- **Forgetting the further point gives the curve.** -/
theorem forgetClass_freeClass (h : 2 < 2 * g + n) (x : FreePoint C) :
    forgetClass h (freeClass C x) = .mk C := by
  obtain ⟨D, e, hP, hm⟩ := exists_isPresented_snoc x
  rw [freeClass_eq ⟨e, hP, hm⟩]
  exact forgetClass_eq h ⟨e.toEquiv, e.mdifferentiable_toFun, (biholHomeomorph e).isOpenEmbedding,
    .inl ⟨e.toEquiv.surjective, hP.symm, fun j => by rw [hm, Fin.snoc_castSucc]⟩⟩

/-- **The classes over a curve**: a point class, or a curve in which the component of the last
point is a sphere with three special points. -/
theorem eq_freeClass_or_contracted (h : 2 < 2 * g + n) {D : StableNodalCurve g (n + 1)}
    (hD : forgetClass h (.mk D) = .mk C) :
    (∃ x, freeClass C x = .mk D) ∨
      (Surface.genus (connectedComponent (D.mark (Fin.last n))) = 0 ∧
        (otherSpecial D).ncard = 2) := by
  obtain ⟨A, i, hid, hio, ⟨hs, hn, hm⟩ | ⟨P, rfl, hg, hc, -⟩⟩ := exists_isStabilisation h D
  swap
  · exact Or.inr ⟨hg, by rw [ncard_special_eq] at hc; omega⟩
  left
  rw [forgetClass_eq h ⟨i, hid, hio, .inl ⟨hs, hn, hm⟩⟩] at hD
  obtain ⟨a, han, ham⟩ := mk_eq_mk_iff.1 hD.symm
  obtain ⟨b, hb⟩ := exists_biholomorph_of_bijective hid hio ⟨hio.injective, hs⟩
  set c := biholTrans a b
  have hcn : Sym2.map c.toEquiv '' C.nodePairs = D.nodePairs := by
    rw [hn, ← han, ← image_comp]
    simp [c, biholTrans, Sym2.map_map, hb]
  have hcm : ∀ j : Fin n, D.mark j.castSucc = c.toEquiv (C.mark j) := fun j => by
    rw [hm, ham, ← hb]; rfl
  have hfree : c.toEquiv.symm (D.mark (Fin.last n)) ∉ range C.mark ∪ C.branchSet := by
    rintro (⟨j, hj⟩ | hj)
    · rw [Equiv.eq_symm_apply, ← hcm] at hj
      exact (Fin.castSucc_lt_last j).ne (D.injective_mark hj)
    · refine mark_notMem_branchSet D (Fin.last n) ?_
      rw [branchSet_eq_image hcn.symm]
      exact ⟨_, hj, c.toEquiv.apply_symm_apply _⟩
  refine ⟨⟨_, hfree⟩, freeClass_eq ⟨c, hcn, fun j => ?_⟩⟩
  induction j using Fin.lastCases with
  | last => rw [Fin.snoc_last, Equiv.apply_symm_apply]
  | cast j => rw [Fin.snoc_castSucc, hcm]

/-- **The class depends continuously on the point.** -/
theorem continuous_freeClass (C : StableNodalCurve g n) : Continuous (freeClass C) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨D, e, hP, hm⟩ := exists_isPresented_snoc x
  choose E hE using fun u : FreePoint C => exists_isPresented_snoc u
  rw [ContinuousAt, freeClass_eq ⟨e, hP, hm⟩]
  refine (tendsto_mk_iff.2 fun K ε _ _ hε => ?_).congr fun u => (freeClass_eq (hE u)).symm
  have hfin : (e.toEquiv '' (range C.mark ∪ C.branchSet)).Finite :=
    ((finite_range _).union (finite_branchSet C)).image _
  have hxS : e.toEquiv x.1 ∉ e.toEquiv '' (range C.mark ∪ C.branchSet) := fun hh =>
    x.2 (e.toEquiv.injective.mem_set_image.1 hh)
  have hev := exists_movingPoint hfin hxS hε
  have ht : Tendsto (fun u : FreePoint C => e.toEquiv u.1) (𝓝 x) (𝓝 (e.toEquiv x.1)) :=
    (e.mdifferentiable_toFun.continuous.comp continuous_subtype_val).tendsto x
  filter_upwards [ht.eventually hev] with u ⟨H, hHu, hHS, hHc, hHd⟩
  obtain ⟨f, hf, hfm⟩ := hE u
  have hfe : ∀ p ∈ range C.mark ∪ C.branchSet,
      H (e.toEquiv p) = e.toEquiv p := fun p hp => hHS _ (mem_image_of_mem _ hp)
  refine isDeformationWithin_of_diffeomorphism
    ((H.trans (biholHomeomorph e).symm).trans (biholHomeomorph f)) ?_ (fun j => ?_) ?_ ?_
  · rw [← hP, ← hf, ← image_comp]
    refine image_congr fun z hz => ?_
    rw [comp_apply, Sym2.map_map]
    refine Sym2.map_congr fun p hp => ?_
    show f.toEquiv (e.toEquiv.symm (H (e.toEquiv p))) = f.toEquiv p
    rw [hfe p (.inr (mem_branchSet_iff.2 ⟨z, hz, hp⟩)), Equiv.symm_apply_apply]
  · show _ = f.toEquiv (e.toEquiv.symm (H (D.mark j)))
    induction j using Fin.lastCases with
    | last => rw [hfm, hm, Fin.snoc_last, Fin.snoc_last, hHu, Equiv.symm_apply_apply]
    | cast j =>
      rw [hfm, hm, Fin.snoc_castSucc, Fin.snoc_castSucc, hfe _ (.inl (mem_range_self j)),
        Equiv.symm_apply_apply]
  · exact ((contMDiff_real_of_mdifferentiable f.mdifferentiable_toFun).comp
      (contMDiff_real_of_mdifferentiable e.mdifferentiable_invFun)).comp hHc
  · have d0 : HasDilatationLE (f.toEquiv ∘ e.toEquiv.symm) (H '' K) 0 :=
      hasDilatationLE_of_isOpenEmbedding
        (f.mdifferentiable_toFun.comp e.mdifferentiable_invFun)
        (((biholHomeomorph e).symm.trans (biholHomeomorph f)).isOpenEmbedding) _ le_rfl
    have hd := d0.comp (hHd.mono (subset_univ _) le_rfl)
      (fun p _ => (hHc p).mdifferentiableAt one_ne_zero)
      (fun p _ => (((contMDiff_real_of_mdifferentiable f.mdifferentiable_toFun).comp
        (contMDiff_real_of_mdifferentiable e.mdifferentiable_invFun)) _).mdifferentiableAt
          one_ne_zero) (by simp)
    simp only [mul_zero, sub_zero, add_zero, div_one] at hd
    exact hd

end StableMappingClass.Recon
