/-
Framed corner arcs in the ideal triangle with its charts.
-/
import Canon.Lemmas.QuantumTrace.TriangleCurve
import Canon.Lemmas.Skein.SLnCut.GeneralPosition
import Canon.Skein.SLn.Web

/-!
# Framed corner arcs in the ideal triangle

The segment of the ideal triangle that cuts off a corner, lifted with strictly increasing height
and with upward vertical framing, is an edge of a web, in either direction.

## Main results

* `Skein.exists_isWebParam_corner`: the lifted segment parametrises a web.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open Surface

variable {F E : Type*} {side : F → Fin 3 → E}

/-- **Corner arcs as webs.**  Around the corner `k + 1` of a triangle in a disjoint union of
triangles there is a vertically framed arc, over the segment that joins the middles of the sides `k + 1` and
`k`, run forwards or backwards, which is the only edge of an `n`-web. -/
theorem exists_isWebParam_corner [Fact (SideLeTwo side)]
    (hside : Function.Injective fun p : F × Fin 3 => side p.1 p.2) (f : F) (k : Fin 3) (n : ℕ) (back : Bool) :
    ∃ γ : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (IdealRealization side × ℝ),
      IsWebParam n (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
      (γ 0).proj.1 = IdealRealization.mk side f
        ⟨sideAt (bif back then k else k + 1) (1 / 2),
          sideAt_mem _ (by norm_num) (by norm_num)⟩ ∧
      (γ 1).proj.1 = IdealRealization.mk side f
        ⟨sideAt (bif back then k + 1 else k) (1 / 2),
          sideAt_mem _ (by norm_num) (by norm_num)⟩ ∧
      InjOn (fun r => (γ r).proj.1) (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
        (γ r).2 = ((0, c) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  set rev : ℝ → ℝ := fun τ => bif back then 1 - τ else τ with hrev
  have hrev' : ContDiff ℝ ∞ rev := by cases back <;> simp only [hrev, cond_true, cond_false] <;> fun_prop
  have hrev01 : ∀ τ ∈ Icc (0 : ℝ) 1, rev τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    cases back <;> simp only [hrev, cond_true, cond_false, mem_Icc] <;>
      constructor <;> linarith [hτ.1, hτ.2]
  have hrevd : ∀ τ, ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt rev d τ := fun τ => by
    cases back
    · exact ⟨1, one_ne_zero, hasDerivAt_id τ⟩
    · exact ⟨-1, by norm_num, (hasDerivAt_id τ).const_sub 1⟩
  have hrevi : Function.Injective rev := fun a b h => by
    cases back <;> simpa [hrev] using h
  set x : ℝ → Fin 3 → ℝ := fun τ => cornerPath k (rev τ) with hxdef
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => !₂[x τ 1, x τ 2]
  have hpc : ∀ τ, planeToTriangle (c τ) = x τ := by
    intro τ
    funext i
    have := cornerPath_sum k (rev τ)
    fin_cases i
    · change 1 - x τ 1 - x τ 2 = x τ 0
      simp only [hxdef]
      linarith
    · rfl
    · rfl
  have hc : ContDiff ℝ ∞ c := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact (contDiff_cornerPath k 1).comp hrev'
    · exact (contDiff_cornerPath k 2).comp hrev'
  have hcmem : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ planeToTriangle ⁻¹' idealTriangle := fun τ hτ => by
    change planeToTriangle (c τ) ∈ idealTriangle
    rw [hpc]
    exact cornerPath_mem k (hrev01 τ hτ)
  have hc' : ∀ τ ∈ Icc (0 : ℝ) 1, deriv c τ ≠ 0 := by
    intro τ _ h0
    obtain ⟨d, hd0, hd⟩ := hrevd τ
    have hcd := (hc.differentiable (by simp) τ).hasDerivAt
    rw [h0] at hcd
    have hx : ∀ i, deriv (fun s => x s i) τ = 0 := by
      have h1 : ∀ j : Fin 2, HasDerivAt (fun s => c s j) 0 τ := fun j => by
        have := ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          τ hcd)
        rw [map_zero] at this
        exact this
      have h12 : HasDerivAt (fun s => x s 1) 0 τ ∧ HasDerivAt (fun s => x s 2) 0 τ := ⟨h1 0, h1 1⟩
      intro i
      fin_cases i
      · have he : (fun s => x s 0) = fun s => 1 - x s 1 - x s 2 := funext fun s => by
          have := cornerPath_sum k (rev s)
          simp only [hxdef]
          linarith
        show deriv (fun s => x s 0) τ = 0
        rw [he, (((hasDerivAt_const τ (1 : ℝ)).fun_sub h12.1).fun_sub h12.2).deriv]
        simp
      · exact h12.1.deriv
      · exact h12.2.deriv
    have hk : HasDerivAt (fun s => x s k) (d / 2) τ := by
      simp only [hxdef, cornerPath_self]
      exact hd.div_const 2
    exact hd0 (by linarith [hk.deriv ▸ hx k])
  set g : ℝ → IdealRealization side := IdealRealization.planeFace side f ∘ c with hg
  have hgmk : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1),
      g τ = IdealRealization.mk side f ⟨x τ, cornerPath_mem k (hrev01 τ hτ)⟩ := fun τ hτ => by
    change IdealRealization.planeFace side f (c τ) = _
    rw [IdealRealization.planeFace_of_mem f (hcmem τ hτ)]
    exact congrArg _ (Subtype.ext (hpc τ))
  obtain ⟨hsm, hder⟩ := mfderivWithin_comp_curve_ne_zero
    (IdealRealization.contMDiffOn_planeFace (side := side) f)
    (fun p hp => by
      obtain ⟨b, hb, -⟩ := IdealRealization.exists_basis_mfderivWithin_planeFace
        (side := side) f hp
      exact injective_of_single_eq_basis
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
          (IdealRealization.planeFace side f) (planeToTriangle ⁻¹' idealTriangle) p :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap b hb)
    hc hcmem hc'
  have hinj : InjOn g (Icc 0 1) := fun a ha b hb h => by
    rw [hgmk a ha, hgmk b hb] at h
    exact hrevi (injective_cornerPath k
      (congrArg Subtype.val (((IdealRealization.mk_eq_mk_iff Fact.out).1 h).resolve_right
        (not_sideGlued_of_injective (fun p q e => hside e) _ _)).2))
  have hbd : ∀ τ ∈ Icc (0 : ℝ) 1,
      (g τ ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ τ = 0 ∨ τ = 1) := fun τ hτ => by
    have hb : IdealRealization.mk side f ⟨x τ, cornerPath_mem k (hrev01 τ hτ)⟩ ∈
        (𝓡∂ 2).boundary (IdealRealization side) ↔ ∃ j, x τ j = 0 := by
      rw [IdealRealization.mk_mem_boundary_iff]
      refine ⟨fun ⟨j, hj, _⟩ => ⟨j + 2, hj⟩, fun ⟨j, hj⟩ => ⟨j + 1, ?_, fun p hp => hside hp⟩⟩
      rw [show j + 1 + 2 = j by clear hj; revert j; decide]
      exact hj
    rw [hgmk τ hτ, hb, cornerPath_eq_zero_iff k (rev τ)]
    cases back <;> simp only [hrev, cond_true, cond_false] <;>
      constructor <;> rintro (h | h) <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  have hint : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ 0 → τ ≠ 1 → g τ ∈ (𝓡∂ 2).interior _ := fun τ hτ h0 h1 => by
    rw [← (𝓡∂ 2).compl_boundary]
    exact fun h => ((hbd τ hτ).1 h).elim h0 h1
  refine ⟨fun τ => ⟨(g τ, τ), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩, ?_, ?_, ?_, hinj,
    fun r _ => ⟨1, one_pos, rfl⟩⟩
  · refine ⟨fun i => i.elim0, fun j => ⟨⟨?_, ?_, fun t ht => ?_⟩, fun t ht => ?_⟩,
      fun i => i.elim0, fun i => i.elim0, fun j j' t ht t' ht' h => Or.inl ?_,
      fun _ _ => ⟨1, one_pos, rfl⟩, fun u v _ _ _ h => ?_, fun u hu => ?_⟩
    · exact hsm.prodMk (contMDiff_id.contMDiffOn)
    · exact (SLnCut.continuous_verticalField (I := 𝓡∂ 2)
        (S := IdealRealization side)).comp_continuousOn (hsm.continuousOn.prodMk continuousOn_id)
    · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
        uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc_zero_one t ht)
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have hv : mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun s => (g s, s)) (Icc 0 1) t =
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) t).prod
            (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) (Icc 0 1) t) :=
        mfderivWithin_prodMk ((hsm t ht).mdifferentiableWithinAt (by simp))
          mdifferentiableWithinAt_id hu
      have h1 := congrArg Prod.fst hab
      simp only [curveVelocity] at h1
      erw [hv] at h1
      have h1' : @HAdd.hAdd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) _
          (a • (show EuclideanSpace ℝ (Fin 2) from
            mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) t (1 : ℝ)))
          (b • (0 : EuclideanSpace ℝ (Fin 2))) = 0 := h1
      rw [smul_zero, add_zero] at h1'
      have ha : a = 0 := by
        refine (smul_eq_zero.1 h1').resolve_right fun h0 => hder t ht ?_
        exact ContinuousLinearMap.ext_ring h0
      subst ha
      refine ⟨rfl, ?_⟩
      rw [zero_smul, zero_add] at hab
      have h2 : b • (1 : ℝ) = 0 := congrArg Prod.snd hab
      simpa using h2
    · exact hint t (Ioo_subset_Icc_self ht) ht.1.ne' ht.2.ne
    · exact ⟨Subsingleton.elim _ _, congrArg Prod.snd h⟩
    · obtain ⟨i, b⟩ := u
      obtain ⟨i', b'⟩ := v
      cases b <;> cases b' <;>
        simp_all [endFrame, endTime, Subsingleton.elim i i']
    · obtain ⟨i, b⟩ := u
      have hb : g (endTime b) ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
        refine (hbd _ (by cases b <;> simp [endTime])).2 ?_
        cases b <;> simp [endTime]
      rw [← (𝓡∂ 2).compl_boundary] at hu
      exact absurd hb hu
  all_goals
    refine (hgmk _ (by simp)).trans (congrArg _ (Subtype.ext ?_))
    cases back <;>
      simp only [hxdef, hrev, cond_true, cond_false, sub_zero, sub_self] <;>
      first | exact (sideAt_eq_cornerPath_zero k).symm | exact (sideAt_eq_cornerPath_one k).symm

end Skein
