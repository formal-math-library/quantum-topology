/-
Forgetting the point before the last on smooth curves with two further marks.
-/
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ForgetFibration
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.SectionValue

/-!
# Forgetting the point before the last

A smooth curve with one more mark is a smooth curve and a point of it.  Forgetting the point
before the last carries the classes with a further point `y` of such a curve to the classes with
`y` of the curve without it.  So it carries the section at an old point to the section at that
point.  Curves with a further general point over centres of local universal families are dense.

## Main results

* `exists_isNodalIso_extraMark`: a smooth curve is a curve with one more mark.
* `forgetClass_relabelMap_extraMarkClass`: forgetting the point before the last.
* `forgetClass_relabelMap_moduliSection`: it commutes with the sections.
* `exists_extraMark_mem`: the dense set of curves.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n m d : ℕ}

/-- A stabilisation of a smooth curve is smooth. -/
theorem nodes_eq_zero_of_isStabilisation {C' : StableNodalCurve g (n + 1)}
    {A : StableNodalCurve g n} (hA : C'.IsStabilisation A) (hC : C'.nodes = 0) : A.nodes = 0 := by
  obtain ⟨i, -, -, ⟨-, hn, -⟩ | ⟨P, -, -, -, -, hn, -⟩⟩ := hA <;>
  · rw [nodePairs_eq_empty hC] at hn
    rw [← ncard_nodePairs, show A.nodePairs = ∅ by
      simpa [eq_comm (a := (∅ : Set (Sym2 C'.carrier)))] using hn, ncard_empty]

/-- The class of a curve with one more mark. -/
theorem extraMarkClass_eq_mk_extraMark {C : StableNodalCurve g (m + 1)} (hC : C.nodes = 0)
    {x : C.carrier} (hx : x ∉ range C.mark) :
    extraMarkClass C x = .mk (extraMark C hC x hx) := by
  refine extraMarkClass_eq_mk ?_
  have := isPresented_self (extraMark C hC x hx)
  rwa [nodePairs_eq_empty (show (extraMark C hC x hx).nodes = 0 from hC)] at this

/-- **A smooth curve is a curve with one more mark.** -/
theorem exists_isNodalIso_extraMark (h : 2 < 2 * g + (m + 1)) {C' : StableNodalCurve g (m + 2)}
    (hC' : C'.nodes = 0) :
    ∃ (C : StableNodalCurve g (m + 1)) (hC : C.nodes = 0) (x : C.carrier)
      (hx : x ∉ range C.mark) (f : RiemannSurface.Biholomorph C'.carrier C.carrier),
      IsNodalIso C' (extraMark C hC x hx) f := by
  obtain ⟨C, hA⟩ := exists_isStabilisation h C'
  have hC := nodes_eq_zero_of_isStabilisation hA hC'
  obtain ⟨x, hx⟩ := exists_extraMarkClass_eq hC h (forgetClass_eq h hA)
  obtain ⟨q⟩ : Nonempty (StableNodalCurve.Moduli 0 3) := ⟨.mk exists_threePointedSphere.choose⟩
  have hxm : x ∉ range C.mark := by
    rintro ⟨i, rfl⟩
    rw [extraMarkClass_mark C i q] at hx
    exact nodes_ne_zero_of_mk_eq_moduliSection hx.symm hC'
  rw [extraMarkClass_eq_mk_extraMark hC hxm] at hx
  exact ⟨C, hC, x, hxm, mk_eq_mk_iff.1 hx.symm⟩

/-- **Forgetting the point before the last** of a curve with a further point. -/
theorem forgetClass_relabelMap_extraMarkClass (h : 2 < 2 * g + (m + 1))
    {C : StableNodalCurve g (m + 1)} (hC : C.nodes = 0) {x : C.carrier} (hx : x ∉ range C.mark)
    {C' : StableNodalCurve g (m + 2)} {f : RiemannSurface.Biholomorph C'.carrier C.carrier}
    (hf : IsNodalIso C' (extraMark C hC x hx) f) (y : C'.carrier) :
    forgetClass (show 2 < 2 * g + (m + 2) by omega)
      (relabelMap g (Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2)))
        (extraMarkClass C' y)) = extraMarkClass C (f.toEquiv y) := by
  have hC' : C'.nodes = 0 := (nodes_eq_of_mk_eq_mk
    (mk_eq_mk_iff.2 (⟨f, hf⟩ : Isomorphic C' (extraMark C hC x hx)))).trans hC
  have := t2Space g (m + 2)
  revert y
  refine congrFun (Continuous.ext_on (X := StableNodalCurve.Moduli g (m + 2))
    (dense_compl_of_finite ((finite_range C'.mark).union
    ((finite_range C.mark).preimage f.toEquiv.injective.injOn))) ?_ ?_ fun y hy => ?_)
  · exact (continuous_forgetClass_moduli _).comp
      ((map_continuous _).comp (continuous_extraMarkClass hC' (by omega)))
  · exact (continuous_extraMarkClass hC h).comp f.mdifferentiable_toFun.continuous
  simp only [mem_compl_iff, mem_union, mem_preimage, not_or] at hy
  obtain ⟨D, -, hD, hyD⟩ := exists_presented_extraMark hC' hy.1 (show 2 < 2 * g + (m + 2) by omega)
  rw [hyD]
  refine forgetClass_relabelMap_snoc_snoc h hC (x := x) ?_ hy.2
  have hP := hD.map f
  rw [image_empty] at hP
  convert hP using 1
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast j =>
    rw [Fin.snoc_castSucc, comp_apply, Fin.snoc_castSucc]
    exact hf.2 j

/-- **Forgetting the point before the last carries a section to a section.** -/
theorem forgetClass_relabelMap_moduliSection (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1))
    (q : StableNodalCurve.Moduli 0 3) (z : StableNodalCurve.Moduli g (m + 2)) :
    forgetClass (show 2 < 2 * g + (m + 2) by omega)
      (relabelMap g (Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2)))
        (moduliSection g i.castSucc q z)) = moduliSection g i q (forgetClass h z) := by
  have := t2Space g (m + 2)
  revert z
  refine congrFun (Continuous.ext_on (X := StableNodalCurve.Moduli g (m + 2))
    (dense_smooth exists_modelFamily) ?_ ?_ ?_)
  · exact (continuous_forgetClass_moduli _).comp ((map_continuous _).comp (map_continuous _))
  · exact (map_continuous _).comp (continuous_forgetClass_moduli h)
  rintro _ ⟨C', hC', rfl⟩
  obtain ⟨C, hC, x, hx, f, hf⟩ := exists_isNodalIso_extraMark h hC'
  have hmark : f.toEquiv (C'.mark i.castSucc) = C.mark i :=
    (hf.2 i.castSucc).symm.trans (Fin.snoc_castSucc (α := fun _ => C.carrier) _ _ _)
  have hfor : forgetClass h (.mk C') = .mk C := by
    rw [mk_eq_mk_iff.2 (⟨f, hf⟩ : Isomorphic C' (extraMark C hC x hx)),
      ← extraMarkClass_eq_mk_extraMark hC hx,
      forgetClass_extraMarkClass hC h]
  simp only
  rw [← extraMarkClass_mark C' i.castSucc q, forgetClass_relabelMap_extraMarkClass h hC hx hf,
    hmark, extraMarkClass_mark C i q, hfor]

/-- **Curves with a further general point over centres of local universal families are dense.** -/
theorem exists_extraMark_mem (h : 2 < 2 * g + (m + 1)) (hd : 3 * g + (m + 1) - 3 = d)
    {O : Set (StableNodalCurve.Moduli g (m + 2))} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ B : BallFamilyData g (m + 1) d,
      IsOpenEmbedding (fun b => StableNodalCurve.Moduli.mk (B.curve b)) ∧
        ∃ y : (B.curve (ballCentre d)).carrier, y ∉ range (B.curve (ballCentre d)).mark ∧
          (∀ e : RiemannSurface.Biholomorph (B.curve (ballCentre d)).carrier
            (B.curve (ballCentre d)).carrier, IsNodalIso (B.curve (ballCentre d))
              (B.curve (ballCentre d)) e → e.toEquiv y = y → ∀ z, e.toEquiv z = z) ∧
          extraMarkClass (B.curve (ballCentre d)) y ∈ O := by
  subst hd
  obtain ⟨_, hwO, C', hC', rfl⟩ :=
    (dense_smooth (g := g) (n := m + 2) exists_modelFamily).inter_open_nonempty O hO hne
  obtain ⟨C, hC, x, hx, f, hf⟩ := exists_isNodalIso_extraMark h hC'
  obtain ⟨S, hS⟩ := hasRigidSlices h C hC
  obtain ⟨x₀, hx₀⟩ := exists_extraMarkClass_eq (S.nodes_eq (ballCentre _)) h
    (z := StableNodalCurve.Moduli.mk C') (by
      rw [mk_eq_mk_iff.2 (⟨f, hf⟩ : Isomorphic C' (extraMark C hC x hx)),
      ← extraMarkClass_eq_mk_extraMark hC hx,
        forgetClass_extraMarkClass hC h]
      exact (mk_eq_mk_iff.2 hS.centre).symm)
  obtain ⟨T⟩ := S.exists_fibreTrivialisation (ballCentre _)
  set V : Set (BallBase (3 * g + (m + 1) - 3)) :=
    {b | (b : Fin _ → ℂ) ∈ T.base ∧ S.extraMarkMap (T.map (x₀, b)) ∈ O}
  have hV : V ∈ 𝓝 (ballCentre _) := by
    have hb : Subtype.val ⁻¹' T.base ∈ 𝓝 (ballCentre (3 * g + (m + 1) - 3)) :=
      (T.isOpen_base.preimage continuous_subtype_val).mem_nhds T.mem_base
    have hc : ContinuousAt (fun b : BallBase (3 * g + (m + 1) - 3) =>
        S.extraMarkMap (T.map (x₀, b))) (ballCentre _) :=
      ((S.continuous_extraMarkMap h).comp_continuousOn' ((T.contMDiffOn_map.continuousOn).comp
        (continuous_const.prodMk continuous_subtype_val).continuousOn
        fun b hb => ⟨trivial, hb⟩)).continuousAt hb
    refine inter_mem hb (hc.preimage_mem_nhds (hO.mem_nhds ?_))
    rwa [T.map_centre, S.extraMarkMap_incl, hx₀]
  obtain ⟨B, hB, hBmem⟩ := exists_localFamily_mem h rfl isOpen_interior
    ⟨_, mem_interior_iff_mem_nhds.2 (hS.nhds V hV)⟩
  refine ⟨B, hB, ?_⟩
  obtain ⟨b, ⟨hbT, hbO⟩, hb⟩ := interior_subset hBmem
  obtain ⟨y', hy'⟩ := (S.isFibre_incl b).2.2.2.1.superset (T.proj_map x₀ b hbT)
  rw [← hy', S.extraMarkMap_incl] at hbO
  obtain ⟨y₁, hy₁⟩ := exists_extraMarkClass_eq (B.nodes_eq (ballCentre _)) h
    (z := extraMarkClass (S.curve b) y')
    ((forgetClass_extraMarkClass (S.nodes_eq b) h y').trans hb)
  obtain ⟨F, hF, hmarks, hfix⟩ := exists_finite_forall_fixed h (B.nodes_eq (ballCentre _))
  obtain ⟨y, hyO, hyF⟩ := ((infinite_of_isOpen_mem
    (hO.preimage (continuous_extraMarkClass (B.nodes_eq (ballCentre _)) h))
    (show y₁ ∈ _ by rwa [mem_preimage, hy₁])).sdiff hF).nonempty
  exact ⟨y, fun hy => hyF (hmarks hy), fun e he => hfix e he y hyF, hyO⟩

end StableMappingClass.Recon
