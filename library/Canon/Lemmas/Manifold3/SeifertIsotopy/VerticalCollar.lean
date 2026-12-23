/-
The part of a Seifert fibred manifold over an annulus of the space of fibres is a product.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.DirectionSigns
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedSetup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Collars of vertical tori

An annulus in the space of fibres of an oriented Seifert fibred manifold has a narrower one off
the singular points of a section, hence regular.  The annulus is oriented, so one of the two
directions of the round fibres is chosen continuously over it, and the part over it is the torus
times the line with the fibres as circles.

## Main results

* `Manifold3.SeifertIsotopy.exists_verticalCollar`

This file contains auxiliary lemmas only.
-/

open Set Function Topology NormalSurfaces.SeifertClass
open scoped Manifold

noncomputable section

universe u

namespace Manifold3.SeifertIsotopy

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- A subinterval that avoids a finite set, as an increasing image of the line. -/
theorem exists_openEmbedding_disjoint {s : Set ℝ} (hs : s.Finite) :
    ∃ φ : ℝ → ℝ, IsOpenEmbedding φ ∧ ∀ v, φ v ∉ s := by
  obtain ⟨v₀, hv₀⟩ := hs.infinite_compl.nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hs.isClosed.isOpen_compl v₀ hv₀
  let k : ℝ ≃ₜ ℝ :=
    (Homeomorph.mulLeft₀ (δ / Real.pi) (by positivity)).trans (Homeomorph.addLeft v₀)
  have ha : IsOpenEmbedding Real.arctan :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal).comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  refine ⟨k ∘ Real.arctan, k.isOpenEmbedding.comp ha, fun v => hball ?_⟩
  show dist (v₀ + δ / Real.pi * Real.arctan v) v₀ < δ
  rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < δ / Real.pi)]
  calc δ / Real.pi * |Real.arctan v| < δ / Real.pi * Real.pi :=
        mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan v, Real.pi_pos],
          by linarith [Real.arctan_lt_pi_div_two v, Real.pi_pos]⟩) (by positivity)
    _ = δ := div_mul_cancel₀ δ Real.pi_ne_zero

variable {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}

include o in
/-- Over an open annulus of regular fibres with a section the directions have a section. -/
theorem exists_directionSection_annulus {T : Set (ℂ × Circle → M)} {R : Set (Quotient S.fibres)}
    {s : Quotient S.fibres → M} (hs : IsRoundSection S T R s)
    {e : Circle × ℝ → Quotient S.fibres} (he : IsOpenEmbedding e) (heR : range e ⊆ R) :
    ∃ σd : C(range e, directions S T R s), ∀ b, (directionMap (σd b) : Quotient S.fibres) = b := by
  let E := he.toOpenPartialHomeomorph e
  let κ : Circle × ℝ → ℂ := fun p => (Real.exp p.2 : ℂ) * (p.1 : ℂ)
  have hκ : Injective κ := fun p q h => by
    have hn := congrArg norm h
    simp only [κ, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Circle.norm_coe,
      mul_one, Real.exp_eq_exp] at hn
    refine Prod.ext (Circle.ext ?_) hn
    simpa [κ, hn] using h
  have hκc : Continuous κ := by fun_prop
  have hE : ∀ {j : ℂ → Quotient S.fibres}, IsOpenEmbedding j → range j ⊆ range e →
      Continuous (fun v => κ (E.symm (j v))) ∧ Injective fun v => κ (E.symm (j v)) := by
    intro j hj hjU
    have ht : ∀ v, j v ∈ E.symm.source := fun v => by simpa [E] using hjU (mem_range_self v)
    exact ⟨hκc.comp (continuous_iff_continuousAt.2 fun v =>
      (E.symm.continuousAt (ht v)).comp hj.continuous.continuousAt),
      fun v w h => hj.injective (E.symm.injOn (ht v) (ht w) (hκ h))⟩
  refine hs.exists_directionSection o he.isOpen_range heR
    (fun j v => Complex.localSign (fun w => κ (E.symm (j w))) v)
    (fun j v => Complex.localSign_eq_one_or _ v)
    (fun j hj hjU v => Complex.eventually_localSign_eq isOpen_univ (hE hj hjU).1.continuousOn
      (hE hj hjU).2.injOn (mem_univ v))
    (fun i j G W v hi hiU hj hjU hW hv hGc hGi hG => ?_)
  rw [← Complex.localSign_comp hW hGc hGi isOpen_univ (hE hi hiU).1.continuousOn
    (hE hi hiU).2.injOn hv (mem_univ _)]
  exact Complex.localSign_congr (Filter.eventually_of_mem (hW.mem_nhds hv) fun w hw => by
    simp [Function.comp_apply, hG w hw])

include o in
/-- **The product over an annulus of regular fibres.** -/
theorem exists_annulusProduct {T : Set (ℂ × Circle → M)} {R : Set (Quotient S.fibres)}
    {s : Quotient S.fibres → M} (hs : IsRoundSection S T R s)
    {e : Circle × ℝ → Quotient S.fibres} (he : IsOpenEmbedding e) (heR : range e ⊆ R) :
    ∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧
      range c = S.fibreMk ⁻¹' range e ∧ ∀ q, S.fibreMk (c q) = e (q.1.1, q.2) := by
  obtain ⟨σd, hσd⟩ := exists_directionSection_annulus (o := o) hs he heR
  let E : Circle × ℝ ≃ₜ range e := he.isEmbedding.toHomeomorph
  let P : range e × Circle → directions S T R s × Circle := fun a => (σd a.1, a.2)
  let f : range e × Circle → M := fun a => (directionProd hs (P a) : M)
  have hpr : ∀ a, S.fibreMk (f a) = (a.1 : Quotient S.fibres) := fun a =>
    (hs.fibreMk_dirCoord (σd a.1) a.2).trans (hσd a.1)
  have hfi : Injective f := fun a a' h => by
    have h1 : a.1 = a'.1 := Subtype.ext ((hpr a).symm.trans ((congrArg S.fibreMk h).trans (hpr a')))
    refine Prod.ext h1 ?_
    have h' : dirCoord (σd a.1) a.2 = dirCoord (σd a.1) a'.2 := by
      rw [show dirCoord (σd a.1) a'.2 = dirCoord (σd a'.1) a'.2 from by rw [h1]]
      exact h
    exact hs.dirCoord_injective _ h'
  -- a section of a covering map is a local homeomorphism
  have hloc : IsLocalHomeomorph σd := by
    refine IsLocalHomeomorph.of_comp (g := fun x => (directionMap x : Quotient S.fibres)) ?_ ?_
      σd.continuous
    · rw [show (fun x => (directionMap x : Quotient S.fibres)) ∘ σd = Subtype.val from funext hσd]
      exact he.isOpen_range.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    · exact hs.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
        hs.isCoveringMap_directionMap.isLocalHomeomorph
  have hfo : IsOpenEmbedding f := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ hfi
    refine ((hs.isOpen.preimage S.continuous_fibreMk).isOpenEmbedding_subtypeVal.isLocalHomeomorph
      ).comp (hs.isCoveringMap_directionProd.isLocalHomeomorph.comp ?_)
    exact isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a => by
      obtain ⟨U, hU, hUo⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hloc a.1
      refine ⟨U ×ˢ univ, prod_mem_nhds hU Filter.univ_mem, ?_⟩
      exact (hUo.prodMap IsOpenEmbedding.id).comp
        ((Homeomorph.Set.prod U univ).trans
          ((Homeomorph.refl U).prodCongr (Homeomorph.Set.univ Circle))).isOpenEmbedding
  have hfr : range f = S.fibreMk ⁻¹' range e := by
    refine Subset.antisymm (range_subset_iff.2 fun a => ?_) fun y hy => ?_
    · rw [mem_preimage, hpr]
      exact a.1.2
    let b : range e := ⟨S.fibreMk y, hy⟩
    obtain ⟨x, u, hxu⟩ : ∃ (x : directions S T R s) (u : Circle), dirCoord x u = y := by
      obtain ⟨ψ, j, hψ, hj0⟩ := hs.exists_disc (heR hy)
      obtain ⟨σ, -, hσ, -⟩ := exists_normalDisc_inverse hψ
      exact ⟨⟨_, turnBy_mem_directions hψ (σ ⟨y, 0, hj0⟩).1 true⟩, (σ ⟨y, 0, hj0⟩).2,
        (hs.dirCoord_disc hψ (k := true) rfl _).trans (by simpa [turnBy] using hσ ⟨y, 0, hj0⟩)⟩
    have hxb : directionMap x = directionMap (σd b) := Subtype.ext (by
      rw [hσd b, ← hs.fibreMk_dirCoord x u, hxu])
    by_cases hne : σd b = x
    · exact ⟨(b, u), by rw [← hxu, ← hne]; rfl⟩
    · exact ⟨(b, u⁻¹), by rw [← hxu, hs.dirCoord_of_ne hxb.symm hne]; rfl⟩
  let A : (Circle × Circle) × ℝ ≃ₜ range e × Circle :=
    (((Homeomorph.prodAssoc Circle Circle ℝ).trans
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.prodComm Circle ℝ))).trans
      (Homeomorph.prodAssoc Circle ℝ Circle).symm).trans (E.prodCongr (Homeomorph.refl Circle))
  refine ⟨f ∘ A, hfo.comp A.isOpenEmbedding, ?_, fun q => hpr (A q)⟩
  rw [A.surjective.range_comp, hfr]

/-- **Collars of vertical tori.** -/
theorem exists_verticalCollar [CompactSpace M] [ConnectedSpace M] {I : SeifertSymbol}
    (h : S.HasInvariants o I) {e : Circle × ℝ → Quotient S.fibres} (he : IsOpenEmbedding e) :
    ∃ (φ : ℝ → ℝ) (c : (Circle × Circle) × ℝ → M), IsOpenEmbedding φ ∧ IsOpenEmbedding c ∧
      (range fun p : Circle × ℝ => e (p.1, φ p.2)) ⊆ S.regularPart ∧
      (range c = S.fibreMk ⁻¹' range fun p : Circle × ℝ => e (p.1, φ p.2)) ∧
      ∀ q, S.fibreMk (c q) = e (q.1.1, φ q.2) := by
  obtain ⟨r, W, β, J, F, s, -, -, -, -, -, hreg, hs, -⟩ := exists_markedSetup h
  have := S.t2Space_fibreSpace
  obtain ⟨φ, hφ, hφF⟩ :=
    exists_openEmbedding_disjoint ((hs.finite.preimage he.injective.injOn).image Prod.snd)
  let e' : Circle × ℝ → Quotient S.fibres := fun p => e (p.1, φ p.2)
  have he' : IsOpenEmbedding e' := he.comp (IsOpenEmbedding.id.prodMap hφ)
  have hF : range e' ⊆ Fᶜ := range_subset_iff.2 fun p hp =>
    hφF p.2 ⟨(p.1, φ p.2), hp, rfl⟩
  obtain ⟨T, hT⟩ := exists_isRoundSection (R := Fᶜ) (S := S) (s := s)
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3)) hs.finite.isClosed.isOpen_compl hreg
    (hs.continuousOn.mono fun b hb => ⟨mem_univ _, hb⟩)
    fun b hb => hs.fibreMk_eq b ⟨mem_univ _, hb⟩
  obtain ⟨c, hc, hcr, hcm⟩ := exists_annulusProduct (o := o) hT he' hF
  exact ⟨φ, c, hφ, hc, hF.trans hreg, hcr, hcm⟩

end Manifold3.SeifertIsotopy

end
