import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.ExteriorLift
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The exterior of a tube as a retract

The complement of the core of a tube retracts to the exterior along the rays of the discs, and in
a manifold without boundary the boundary of the exterior is the boundary torus.
-/

noncomputable section

open Topology Set

namespace Canon

open SolidTorus

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

/-- The inversion `(z, w) ↦ (z, w / |w|²)` between the punctured solid torus and the outside of
the open solid torus. -/
def inversionHomeomorph :
    {p : SolidTorus // (p.2 : ℂ) ≠ 0} ≃ₜ {q : Circle × ℂ // 1 ≤ ‖q.2‖} where
  toFun p := ⟨(p.1.1, (starRingEnd ℂ (p.1.2 : ℂ))⁻¹), by
    rw [norm_inv, Complex.norm_conj]
    exact one_le_inv₀ (norm_pos_iff.2 p.2) |>.2 (mem_closedBall_zero_iff.1 p.1.2.2)⟩
  invFun q := ⟨(q.1.1, ⟨(starRingEnd ℂ q.1.2)⁻¹, mem_closedBall_zero_iff.2 (by
      rw [norm_inv, Complex.norm_conj]
      exact inv_le_one_of_one_le₀ q.2)⟩),
    inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 fun h => by
      have := q.2
      rw [h, norm_zero] at this
      exact absurd this (by norm_num))⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [map_inv₀])))
  right_inv q := Subtype.ext (Prod.ext rfl (by simp [map_inv₀]))
  continuous_toFun := by
    refine ((continuous_fst.comp continuous_subtype_val).prodMk ?_).subtype_mk _
    exact ((Complex.continuous_conj.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))).inv₀ fun p => (map_ne_zero _).2 p.2)
  continuous_invFun := by
    refine ((continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk ?_ _)).subtype_mk _
    exact (Complex.continuous_conj.comp (continuous_snd.comp continuous_subtype_val)).inv₀
      fun q => (map_ne_zero _).2 fun h => by
        have := q.2
        simp only [Function.comp_apply] at h
        rw [h, norm_zero] at this
        exact absurd this (by norm_num)

/-- The boundary torus of a tube is part of the boundary of the exterior. -/
theorem IsTube.boundaryTorus_mem_manifoldBoundary (hτ : IsTube τ) (t : Torus) :
    hτ.isTubeFamily.boundaryTorus () t ∈ manifoldBoundary 3 (knotExterior τ) := by
  obtain ⟨f, hf, hfτ⟩ := id hτ
  have hpre : ∀ q : Circle × ℂ, f q ∈ knotExterior τ ↔ 1 ≤ ‖q.2‖ := fun q => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff]
    constructor
    · intro h
      by_contra hq
      push Not at hq
      exact h ⟨(q.1, ⟨q.2, mem_closedBall_zero_iff.2 hq.le⟩), hq, (hfτ _).trans rfl⟩
    · rintro hq ⟨p, hp, e⟩
      rw [hfτ] at e
      rw [← hf.injective e] at hq
      exact (not_lt.2 hq) hp
  let g : {p : SolidTorus // (p.2 : ℂ) ≠ 0} → knotExterior τ := fun p =>
    ⟨f (inversionHomeomorph p).1, (hpre _).2 (inversionHomeomorph p).2⟩
  have hg : IsOpenEmbedding g :=
    (hf.restrictPreimage (knotExterior τ)).comp
      ((Homeomorph.setCongr (Set.ext fun q => (hpre q).symm)).isOpenEmbedding.comp
        inversionHomeomorph.isOpenEmbedding)
  let p : {p : SolidTorus // (p.2 : ℂ) ≠ 0} :=
    ⟨boundaryMap t, fun h => Circle.coe_ne_zero t.2 h⟩
  have : Nonempty {p : SolidTorus // (p.2 : ℂ) ≠ 0} := ⟨p⟩
  have hopen : IsOpenEmbedding (Subtype.val : {p : SolidTorus // (p.2 : ℂ) ≠ 0} → SolidTorus) :=
    (isOpen_ne_fun (by fun_prop) continuous_const).isOpenEmbedding_subtypeVal
  have he : hτ.isTubeFamily.boundaryTorus () t = g p := Subtype.ext <| by
    show τ (boundaryMap t) = f ((inversionHomeomorph p).1)
    rw [hfτ]
    refine congrArg f (Prod.ext rfl ?_)
    show (t.2 : ℂ) = (starRingEnd ℂ (t.2 : ℂ))⁻¹
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]
  rw [he]
  have := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
    ((hopen.toOpenPartialHomeomorph _).symm.trans (hg.toOpenPartialHomeomorph g)) (x := p.1)
    (by exact ⟨⟨p, mem_univ _, rfl⟩, mem_univ _⟩)
  simp [hopen.toOpenPartialHomeomorph_left_inv] at this
  exact this.1 ((mem_manifoldBoundary_solidTorus_iff p.1).2 (Circle.norm_coe t.2))

/-- In a manifold without boundary the boundary of the exterior is the boundary torus. -/
theorem IsTube.manifoldBoundary_knotExterior [T2Space X] (hX : manifoldInterior 3 X = univ)
    (hτ : IsTube τ) :
    manifoldBoundary 3 (knotExterior τ) = range (hτ.isTubeFamily.boundaryTorus ()) := by
  refine subset_antisymm (fun x hx => ?_)
    (range_subset_iff.2 hτ.boundaryTorus_mem_manifoldBoundary)
  by_contra hxt
  have hxr : (x : X) ∉ range τ := fun h => hxt (by
    have hm : (x : X) ∈ τ '' SolidTorus.boundary := hτ.knotExterior_inter_range ▸ ⟨x.2, h⟩
    obtain ⟨-, ⟨t, rfl⟩, e⟩ := hm
    exact ⟨t, Subtype.ext e⟩)
  obtain ⟨e, he⟩ : (x : X) ∈ manifoldInterior 3 X := hX ▸ mem_univ _
  have hcl : IsClosed (range τ) := (isCompact_range hτ.isEmbedding.continuous).isClosed
  have hsub : (range τ)ᶜ ⊆ knotExterior τ := fun y hy =>
    ((hτ.knotExterior_union_range.symm ▸ mem_univ y :
      y ∈ knotExterior τ ∪ range τ)).resolve_right hy
  let V : Set (knotExterior τ) := {y | (y : X) ∉ range τ}
  have hV : IsOpen V := hcl.isOpen_compl.preimage continuous_subtype_val
  let ι : V → X := fun y => y.1.1
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    rw [show range ι = (range τ)ᶜ from Set.ext fun y =>
      ⟨fun ⟨y', h'⟩ => h' ▸ y'.2, fun hy => ⟨⟨⟨y, hsub hy⟩, hy⟩, rfl⟩⟩]
    exact hcl.isOpen_compl
  have : Nonempty V := ⟨⟨x, hxr⟩⟩
  refine hx ⟨((hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
    (hι.toOpenPartialHomeomorph ι)).trans e, ?_⟩
  have hl := hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (x := (⟨x, hxr⟩ : V))
  refine ⟨⟨⟨⟨x, hxr⟩, mem_univ _, rfl⟩, mem_univ _⟩, ?_⟩
  show ι ((hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm
    ((⟨x, hxr⟩ : V) : knotExterior τ)) ∈ e.source
  rw [hl]
  exact he

/-- The radial retraction of the complement of the core to the exterior. -/
theorem IsTube.exists_retraction [T2Space X] (hτ : IsTube τ) :
    ∃ r : C(↥(tubeCore τ)ᶜ, knotExterior τ), ∀ x, r (knotExteriorToCompl τ x) = x := by
  have : Nonempty SolidTorus := ⟨(1, ⟨0, by simp⟩)⟩
  let inv : X → SolidTorus := Function.invFun τ
  have hinv : ∀ p, inv (τ p) = p := Function.leftInverse_invFun hτ.isEmbedding.injective
  have hw : ∀ x : ↥(tubeCore τ)ᶜ, (x : X) ∈ range τ → ((inv x).2 : ℂ) ≠ 0 := fun x ⟨p, hp⟩ h => by
    rw [← hp, hinv] at h
    exact x.2 ⟨p.1, ((congrArg τ (Prod.ext rfl (Subtype.ext h.symm) : core p.1 = p)).trans hp)⟩
  classical
  let rad : SolidTorus → X := fun p =>
    τ (boundaryMap (p.1, Circle.exp (p.2 : ℂ).arg))
  let F : ↥(tubeCore τ)ᶜ → X := fun x => if (x : X) ∈ range τ then rad (inv x) else x
  have hmem : ∀ x, F x ∈ knotExterior τ := fun x => by
    by_cases h : (x : X) ∈ range τ
    · simp only [F, if_pos h, rad]
      exact hτ.isTubeFamily.boundary_mem () _
    · simp only [F, if_neg h]
      exact ((hτ.knotExterior_union_range.symm ▸ mem_univ _ :
        (x : X) ∈ knotExterior τ ∪ range τ)).resolve_right h
  have hfix : ∀ x : ↥(tubeCore τ)ᶜ, (x : X) ∈ knotExterior τ → F x = x := fun x hx => by
    by_cases h : (x : X) ∈ range τ
    · have hm : (x : X) ∈ τ '' SolidTorus.boundary := hτ.knotExterior_inter_range ▸ ⟨hx, h⟩
      obtain ⟨-, ⟨t, rfl⟩, e⟩ := hm
      simp only [F, if_pos h, rad]
      rw [← e, hinv]
      exact congrArg τ (congrArg boundaryMap (Prod.ext rfl (Circle.exp_arg t.2)))
    · simp only [F, if_neg h]
  have hA : IsClosed {x : ↥(tubeCore τ)ᶜ | (x : X) ∈ range τ} :=
    (isCompact_range hτ.isEmbedding.continuous).isClosed.preimage continuous_subtype_val
  have hcont : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set ↥(tubeCore τ)ᶜ) =
      {x : ↥(tubeCore τ)ᶜ | (x : X) ∈ range τ} ∪
        {x : ↥(tubeCore τ)ᶜ | (x : X) ∈ knotExterior τ} from
      (eq_univ_of_forall fun x : ↥(tubeCore τ)ᶜ => (show (x : X) ∈ range τ ∪ knotExterior τ by
        rw [union_comm, hτ.knotExterior_union_range]; trivial)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA
      (hτ.isClosed_knotExterior.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      let e := hτ.isEmbedding.toHomeomorph
      have hq : Continuous fun x : {x : ↥(tubeCore τ)ᶜ | (x : X) ∈ range τ} => inv x.1.1 := by
        have : (fun x : {x : ↥(tubeCore τ)ᶜ | (x : X) ∈ range τ} => inv x.1.1) =
            fun x => e.symm ⟨x.1.1, x.2⟩ := funext fun x => by
          obtain ⟨p, hp⟩ := x.2
          have h1 : (⟨x.1.1, x.2⟩ : range τ) = e p := Subtype.ext hp.symm
          rw [h1, e.symm_apply_apply, ← hp, hinv]
        rw [this]
        exact e.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      have : Continuous fun x : {x : ↥(tubeCore τ)ᶜ | (x : X) ∈ range τ} => rad (inv x.1.1) := by
        refine hτ.isEmbedding.continuous.comp (continuous_boundaryMap.comp ?_)
        refine (continuous_fst.comp hq).prodMk (continuous_induced_rng.2 ?_)
        have hc : Continuous fun x : {x : ↥(tubeCore τ)ᶜ | (x : X) ∈ range τ} =>
            ((inv x.1.1).2 : ℂ) := continuous_subtype_val.comp (continuous_snd.comp hq)
        refine (hc.div (Complex.continuous_ofReal.comp hc.norm) fun x =>
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw x.1 x.2))).congr fun x => ?_
        show ((inv x.1.1).2 : ℂ) / (‖((inv x.1.1).2 : ℂ)‖ : ℂ) =
          (Circle.exp (((inv x.1.1).2 : ℂ)).arg : ℂ)
        rw [div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw x.1 x.2))),
          Circle.coe_exp, mul_comm, Complex.norm_mul_exp_arg_mul_I]
      exact this.congr fun x => (if_pos (show (x.1 : X) ∈ range τ from x.2)).symm
    · exact (continuous_subtype_val.continuousOn).congr fun x hx => hfix x hx
  exact ⟨⟨fun x => ⟨F x, hmem x⟩, hcont.subtype_mk _⟩, fun x =>
    Subtype.ext (hfix (knotExteriorToCompl τ x) x.2)⟩

end Canon

end
