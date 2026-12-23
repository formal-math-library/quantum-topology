import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Basic

/-!
# A plane pushed by a map of complements

A plane with a product neighbourhood that misses a closed circle is thinned to miss it and pushed
by an open embedding of the complement into another space.

## Main results

* `Port.PropertyR.exists_pushed_face`
-/

noncomputable section

open Set Metric Topology

namespace Port.PropertyR

/-- An open set about the level zero contains a product neighbourhood of it. -/
private lemma exists_thin {W : Set (ℂ × ℝ)} (hW : IsOpen W) (h0 : ∀ x : ℂ, (x, (0 : ℝ)) ∈ W) :
    ∃ Φ : ℂ × ℝ → ℂ × ℝ, IsOpenEmbedding Φ ∧ range Φ ⊆ W ∧ (∀ x, Φ (x, 0) = (x, 0)) ∧
      ∀ q, ((Φ q).2 = 0 ↔ q.2 = 0) ∧ (0 ≤ (Φ q).2 ↔ 0 ≤ q.2) := by
  set W' : Set (ℂ × ℝ) := W ∩ univ ×ˢ Ioo (-1) 1
  have hne : W'ᶜ.Nonempty := ⟨((0 : ℂ), (2 : ℝ)), fun h => by simp [W'] at h⟩
  let δ : ℂ → ℝ := fun x => infDist (x, (0 : ℝ)) W'ᶜ
  have hδc : Continuous δ :=
    (Metric.continuous_infDist_pt _).comp (continuous_id.prodMk continuous_const)
  have hδ : ∀ x, 0 < δ x := fun x =>
    ((hW.inter (isOpen_univ.prod isOpen_Ioo)).isClosed_compl.notMem_iff_infDist_pos hne).1
      (fun h => h ⟨h0 x, mem_univ _, by norm_num, by norm_num⟩)
  let scale : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun q => (q.1, δ q.1 * q.2)
      invFun := fun q => (q.1, (δ q.1)⁻¹ * q.2)
      left_inv := fun q => Prod.ext rfl (inv_mul_cancel_left₀ (hδ _).ne' _)
      right_inv := fun q => Prod.ext rfl (mul_inv_cancel_left₀ (hδ _).ne' _)
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_fst.prodMk
        (((hδc.comp continuous_fst).inv₀ fun q => (hδ _).ne').mul continuous_snd) }
  let b : ℝ → ℝ := OpenPartialHomeomorph.univUnitBall
  have hb : ∀ t, b t = (Real.sqrt (1 + ‖t‖ ^ 2))⁻¹ * t := fun t => by
    simp [b, OpenPartialHomeomorph.univUnitBall_apply]
  refine ⟨scale ∘ Prod.map id b, scale.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap
    (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl)), ?_, fun x => ?_, fun q => ?_⟩
  · rintro _ ⟨q, rfl⟩
    by_contra h
    have hlt : ‖b q.2‖ < 1 := mem_ball_zero_iff.1
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ q.2))
    have hd : δ q.1 ≤ dist (q.1, (0 : ℝ)) (q.1, δ q.1 * b q.2) :=
      infDist_le_dist_of_mem (fun h' => h h'.1)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, zero_sub, abs_neg,
      abs_mul, abs_of_pos (hδ _)] at hd
    exact absurd hd (not_le.2 (mul_lt_of_lt_one_right (hδ _) hlt))
  · show (x, δ x * b 0) = (x, 0)
    rw [hb, mul_zero, mul_zero]
  · have hpos : 0 < δ q.1 * (Real.sqrt (1 + ‖q.2‖ ^ 2))⁻¹ := mul_pos (hδ _) (by positivity)
    show (δ q.1 * b q.2 = 0 ↔ _) ∧ (0 ≤ δ q.1 * b q.2 ↔ _)
    rw [hb, ← mul_assoc]
    exact ⟨mul_eq_zero_iff_left hpos.ne', mul_nonneg_iff_of_pos_left hpos⟩

/-- A plane off the core of a tube goes to a face off the core of another one, with the same level
zero and the same signs of the levels, whose closure adds only points of that core and images of
the points that the closure of the plane adds. -/
theorem exists_pushed_face {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {f : Circle × ℂ → M} {σ : Circle × ℂ → X} {ψ : M → X} (hU : IsOpen (coreCircle f)ᶜ)
    (hψ : IsOpenEmbedding ((coreCircle f)ᶜ.domRestrict ψ))
    (himg : ψ '' (coreCircle f)ᶜ = (coreCircle σ)ᶜ) {p : ℂ × ℝ → M} (hp : IsOpenEmbedding p)
    (hoff : ∀ x, p (x, 0) ∉ coreCircle f) {A : Set M}
    (hcl : closure (p '' (univ ×ˢ {0})) ⊆ p '' (univ ×ˢ {0}) ∪ coreCircle f ∪ A) :
    ∃ face : ℂ × ℝ → X, IsOpenEmbedding face ∧ Disjoint (range face) (coreCircle σ) ∧
      (∀ x, face (x, 0) = ψ (p (x, 0))) ∧
      (∀ q, ∃ q', p q' ∉ coreCircle f ∧ face q = ψ (p q') ∧ (0 ≤ q.2 ↔ 0 ≤ q'.2) ∧
        (q.2 = 0 ↔ q'.2 = 0)) ∧
      closure (face '' (univ ×ˢ {0})) ⊆
        face '' (univ ×ˢ {0}) ∪ coreCircle σ ∪ ψ '' (A \ coreCircle f) := by
  obtain ⟨Φ, hΦ, hΦW, hΦ0, hΦlev⟩ := exists_thin (hU.preimage hp.continuous) hoff
  have hΦU : ∀ q, p (Φ q) ∈ (coreCircle f)ᶜ := fun q => hΦW (mem_range_self q)
  have hinj : InjOn ψ (coreCircle f)ᶜ := injOn_iff_injective.2 hψ.injective
  have hlev : ∀ x, ψ (p (Φ (x, 0))) = ψ (p (x, 0)) := fun x => by rw [hΦ0]
  refine ⟨fun q => ψ (p (Φ q)), ?_, disjoint_left.2 ?_, hlev,
    fun q => ⟨Φ q, hΦU q, rfl, (hΦlev q).2.symm, (hΦlev q).1.symm⟩, fun x hx => ?_⟩
  · exact hψ.comp (IsOpenEmbedding.of_comp (fun q => (⟨p (Φ q), hΦU q⟩ : ↥(coreCircle f)ᶜ))
      hU.isOpenEmbedding_subtypeVal (hp.comp hΦ))
  · rintro _ ⟨q, rfl⟩ h
    exact (himg.subset (mem_image_of_mem ψ (hΦU q))) h
  · by_cases hcore : x ∈ coreCircle σ
    · exact Or.inl (Or.inr hcore)
    obtain ⟨y, hy, rfl⟩ : x ∈ ψ '' (coreCircle f)ᶜ := by rw [himg]; exact hcore
    have hyc : y ∈ closure (p '' (univ ×ˢ {0})) := by
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨V', hV'V, hV', hyV⟩ := _root_.mem_nhds_iff.1 hV
      obtain ⟨_, ⟨y', ⟨hy'V, hy'U⟩, rfl⟩, ⟨a, t⟩, ⟨-, rfl : t = 0⟩, ha⟩ :=
        mem_closure_iff_nhds.1 hx (ψ '' (V' ∩ (coreCircle f)ᶜ)) (by
          refine IsOpen.mem_nhds ?_ (mem_image_of_mem _ ⟨hyV, hy⟩)
          have := hψ.isOpenMap _ (hV'.preimage continuous_subtype_val)
          rwa [image_domRestrict] at this)
      exact ⟨y', hV'V hy'V, (a, 0), ⟨mem_univ _, rfl⟩, hinj (hoff a) hy'U
        ((hlev a).symm.trans ha)⟩
    rcases hcl hyc with (⟨⟨a, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ | h) | h
    · exact Or.inl (Or.inl ⟨(a, 0), ⟨mem_univ _, rfl⟩, hlev a⟩)
    · exact absurd h hy
    · exact Or.inr ⟨y, ⟨h, hy⟩, rfl⟩

end Port.PropertyR
