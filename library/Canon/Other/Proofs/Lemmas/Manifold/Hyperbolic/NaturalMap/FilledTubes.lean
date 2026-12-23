import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.CuspEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.ModelExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.FilledEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Manifold.Tube

/-!
# The tubes of a closed filling

In a filling of all cusps of a truncated manifold the solid tori are tubes, and off their cores
lies a copy of the whole cusped manifold.

## Main results

* `Canon.IsHoroballTruncationBy.exists_tubeFamily_filling`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

/-- The plane embeds openly in the disc of radius two, keeping the closed unit disc fixed. -/
theorem exists_isOpenEmbedding_ball_two : ∃ φ : ℂ → ℂ, IsOpenEmbedding φ ∧
    (∀ u, φ u ∈ ball (0 : ℂ) 2) ∧ ∀ u, ‖u‖ ≤ 1 → φ u = u := by
  let c : ℝ → ℝ := fun t => (2 * max 1 t - 1) / max 1 t ^ 2
  have hm : ∀ t : ℝ, (0 : ℝ) < max 1 t := fun t => lt_max_of_lt_left one_pos
  have hc : ∀ t, 0 < c t := fun t =>
    div_pos (by linarith [le_max_left (1 : ℝ) t]) (pow_pos (hm t) 2)
  have hle : ∀ t : ℝ, t ≤ 1 → c t * t = t := fun t ht => by
    simp only [c, max_eq_left ht]
    ring
  have hge : ∀ t : ℝ, 1 ≤ t → c t * t = 2 - t⁻¹ := fun t ht => by
    simp only [c, max_eq_right ht]
    field_simp
  have hnorm : ∀ u : ℂ, ‖c ‖u‖ • u‖ = c ‖u‖ * ‖u‖ := fun u => by
    rw [norm_smul, Real.norm_of_nonneg (hc _).le]
  have hmono : StrictMonoOn (fun t => c t * t) (Ici 0) := by
    intro s _ t _ hst
    rcases le_total t 1 with ht | ht
    · simpa [hle t ht, hle s (hst.le.trans ht)] using hst
    rcases le_total s 1 with hs | hs
    · simp only [hle s hs, hge t ht]
      rcases hs.lt_or_eq with hs | rfl
      · linarith [inv_le_one_of_one_le₀ ht]
      · linarith [inv_lt_one_of_one_lt₀ hst]
    · simp only [hge s hs, hge t ht]
      linarith [inv_strictAnti₀ (by linarith) hst]
  have hinj : Function.Injective fun u : ℂ => c ‖u‖ • u := fun u v huv => by
    have h1 : ‖u‖ = ‖v‖ := hmono.injOn (norm_nonneg u) (norm_nonneg v)
      ((hnorm u).symm.trans ((congrArg (‖·‖) huv).trans (hnorm v)))
    refine smul_right_injective ℂ (hc ‖u‖).ne' ?_
    simpa [h1] using huv
  have hcont : Continuous fun u : ℂ => c ‖u‖ • u := by
    have hm' : Continuous fun u : ℂ => max 1 ‖u‖ := by fun_prop
    exact (((continuous_const.mul hm').sub continuous_const).div (hm'.pow 2)
      fun u => pow_ne_zero 2 (hm ‖u‖).ne').smul continuous_id
  refine ⟨_, .of_continuous_injective_isOpenMap hcont hinj fun O hO =>
    isOpen_image_of_continuousOn_injOn hO hcont.continuousOn hinj.injOn, fun u => ?_,
    fun u hu => ?_⟩
  · rw [mem_ball_zero_iff, hnorm]
    rcases le_total ‖u‖ 1 with hu | hu
    · rw [hle _ hu]
      linarith
    · rw [hge _ hu]
      linarith [inv_pos.2 (zero_lt_one.trans_le hu)]
  · show c ‖u‖ • u = u
    rw [show c ‖u‖ = 1 by simp only [c, max_eq_left hu]; norm_num, one_smul]

variable {ι M N : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}

/-- A filling of all cusps without boundary is the cusped manifold with the cores of a tube family
put back. -/
theorem IsHoroballTruncationBy.exists_tubeFamily_filling [Nonempty M]
    (H : IsHoroballTruncationBy Γ g h a b j e) {d : ι → PrimitiveSurgeryCoefficient}
    (hd : ∀ i, (d i).isSome) (hN : IsDehnFillingWithPrimitiveCoefficients e d N)
    (hNI : manifoldInterior 3 N = univ) :
    ∃ τ : ι → SolidTorus → N, IsTubeFamily τ ∧
      Nonempty (MulAction.orbitRel.Quotient Γ UpperHalfSpace3 ≃ₜ
        ((⋃ i, tubeCore (τ i))ᶜ : Set N)) := by
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space M := H.isEmbedding.t2Space
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨jN, tori, A, k, v, W, hm, -, -⟩ := hE.exists_isFilledModel H.isEmbedding
    H.linearIndependent (fun i => H.isEmbedding_torus.continuous.comp continuous_sigmaMk) hN
  refine ⟨fun i => tori ⟨i, hd i⟩, ⟨fun i => ?_,
    fun i l hil => hm.filling.disjoint fun he => hil (congrArg Subtype.val he)⟩, ?_⟩
  · -- a solid torus continued a little into its cusp
    have hq : 1 < h i / η i := (one_lt_div (hm.ends.eta_pos i)).2 (hm.ends.eta_lt i)
    have hh : 0 < h i := hm.height_pos i
    have hr : η i < h i * Real.exp (Real.log (h i / η i) / 2 * (1 - 2)) := by
      calc η i = h i * Real.exp (-Real.log (h i / η i)) := by
            rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans hq)]
            field_simp [hh.ne', (hm.ends.eta_pos i).ne']
        _ < _ := mul_lt_mul_of_pos_left
            (Real.exp_lt_exp.2 (by linarith [Real.log_pos hq])) hh
    obtain ⟨φ, hφ, hφ2, hφ1⟩ := exists_isOpenEmbedding_ball_two
    have hext := hm.isOpenEmbedding_extendedTube (⟨i, hd i⟩ : {i | (d i).isSome})
      (half_pos (Real.log_pos hq)) one_lt_two hr
    let emb : Circle × ℂ → (univ ×ˢ ball (0 : ℂ) 2 : Set (Circle × ℂ)) :=
      fun x => ⟨(x.1, φ x.2), trivial, hφ2 x.2⟩
    refine ⟨_, hext.comp (IsOpenEmbedding.of_comp emb
      (isOpen_univ.prod isOpen_ball).isOpenEmbedding_subtypeVal
      (IsOpenEmbedding.id.prodMap hφ)), fun p => ?_⟩
    have hp : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    simp [emb, Set.domRestrict, extendedTube, hφ1 _ hp, hp]
  have hK : ∀ y, y ∈ range (fullMap h η E tori A k) ↔ y ∈ (⋃ i, tubeCore (tori ⟨i, hd i⟩))ᶜ := by
    intro y
    rw [hm.mem_range_fullMap_iff H]
    simp only [mem_compl_iff, mem_iUnion, tubeCore, mem_range, Function.comp_apply, not_exists]
    exact ⟨fun hy i => hy.2 ⟨i, hd i⟩, fun hy => ⟨fun ⟨_, hx, _⟩ => by
      obtain ⟨l, hl, -⟩ := mem_iUnion₂.1 hx
      exact hl (hd l), fun i => hy i.1⟩⟩
  have hopen : IsOpenEmbedding (fullMap h η E tori A k) :=
    .of_continuous_injective_isOpenMap hm.continuous_fullMap hm.fullMap_injective
      (isOpenMap_of_injective_interior
        (fun x => H.isUniformizingGroup.manifoldInterior_eq_univ.symm.subset (mem_univ x))
        (fun y => hNI.symm.subset (mem_univ y)) hm.continuous_fullMap hm.fullMap_injective)
  exact ⟨hopen.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (Set.ext hK))⟩

end Canon

end
