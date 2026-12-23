/-
Charts of discs from their rims and of blocks from their walls.
-/
import Canon.Lemmas.SkeinStructure.Guts.BallCharts
import Canon.Lemmas.Topology.CircleMaps

/-!
# Charts of blocks

An injective map of the rim of a convex plane region into the rim of a disc extends to a chart of
the disc.  A ball whose sphere is made of two discs and of walls joining their rims is a product
of a disc with the interval, compatibly with the discs and the walls.

## Main results

* `SkeinStructure.Guts.exists_extension_of_convex`
* `SkeinStructure.Guts.exists_blockChart`
-/

open Set Metric Topology BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X]

/-- An injective map of the frontier of a convex plane region into the rim of a disc extends to a
homeomorphism onto the disc carrying exactly the frontier to the rim. -/
theorem exists_extension_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 2) {S : Set E} (hS : Convex ℝ S) (hc : IsCompact S)
    (hi : (interior S).Nonempty) {e : closedBall (0 : ℂ) 1 → X} (he : IsEmbedding e) {f : E → X}
    (hf : ContinuousOn f (frontier S)) (hfi : InjOn f (frontier S))
    (hfm : MapsTo f (frontier S) (e '' {z | ‖(z : ℂ)‖ = 1})) :
    ∃ q : S → X, IsEmbedding q ∧ range q = range e ∧ (∀ p : S, (p : E) ∈ frontier S → q p = f p) ∧
      ∀ p : S, q p ∈ e '' {z | ‖(z : ℂ)‖ = 1} ↔ (p : E) ∈ frontier S := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨h, hh⟩ := Convex.exists_homeomorph_of_finrank_eq
    (F := ℂ) (by rw [hE, Complex.finrank_real_complex]) hS hc hi
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ) one_ne_zero])
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hh
  -- the map between the rims
  let a : sphere (0 : ℂ) 1 → E := fun u ↦ (h.symm ⟨u, sphere_subset_closedBall u.2⟩ : S)
  have ha : ∀ u, a u ∈ frontier S := fun u ↦ by
    rw [hh, h.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 u.2
  have hac : Continuous a := continuous_subtype_val.comp
    (h.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  let φ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun u ↦
    ⟨(he.toHomeomorph.symm ⟨f (a u), image_subset_range _ _ (hfm (ha u))⟩ : ℂ), by
      obtain ⟨z, hz, hze⟩ := hfm (ha u)
      have : he.toHomeomorph.symm ⟨f (a u), image_subset_range _ _ (hfm (ha u))⟩ = z :=
        he.toHomeomorph.symm_apply_eq.2 (Subtype.ext hze.symm)
      rw [mem_sphere_zero_iff_norm, this]
      exact hz⟩
  have hφe : ∀ u, e ⟨φ u, sphere_subset_closedBall (φ u).2⟩ = f (a u) := fun u ↦
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply _)
  have hφc : Continuous φ := (continuous_subtype_val.comp (he.toHomeomorph.symm.continuous.comp
    ((hf.comp_continuous hac ha).subtype_mk _))).subtype_mk _
  have hφi : Function.Injective φ := fun u v huv ↦ by
    have h1 : f (a u) = f (a v) := by rw [← hφe, ← hφe]; congr
    have h2 := h.symm.injective (Subtype.ext (hfi (ha u) (ha v) h1))
    exact Subtype.ext (congrArg Subtype.val h2 :)
  have hφs : Function.Surjective φ := fun v ↦ by
    let ψ : Circle → Circle := fun u ↦ φ u
    obtain ⟨u, hu⟩ := Circle.surjective_of_continuous_of_injective (g := ψ) hφc hφi v
    exact ⟨u, hu⟩
  let φh : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hφs⟩)
  let k : S ≃ₜ closedBall (0 : ℂ) 1 := h.trans (Homeomorph.radialExtensionClosedBall φh)
  have hk : ∀ p : S, ‖(k p : ℂ)‖ = 1 ↔ (p : E) ∈ frontier S := fun p ↦ by
    rw [hh]
    show ‖(Homeomorph.radialExtensionClosedBall φh (h p) : ℂ)‖ = 1 ↔ _
    rw [Homeomorph.coe_radialExtensionClosedBall, Homeomorph.norm_radialExtension]
  refine ⟨e ∘ k, he.comp k.isEmbedding, by rw [range_comp, k.range_coe, image_univ],
    fun p hp ↦ ?_, fun p ↦ ?_⟩
  · have hp' := (hh p).1 hp
    let u : sphere (0 : ℂ) 1 := ⟨h p, mem_sphere_zero_iff_norm.2 hp'⟩
    have hku : k p = ⟨φ u, sphere_subset_closedBall (φ u).2⟩ := Subtype.ext <| by
      show (Homeomorph.radialExtensionClosedBall φh (h p) : ℂ) = φ u
      rw [Homeomorph.coe_radialExtensionClosedBall]
      exact Homeomorph.radialExtension_of_mem_sphere φh u
    have hau : a u = p := congrArg Subtype.val (h.symm_apply_apply p)
    simp only [Function.comp_apply, hku, hφe, hau]
  · rw [← hk p]
    exact ⟨fun ⟨z, hz, hzp⟩ ↦ he.injective hzp ▸ hz, fun hp ↦ ⟨k p, hp, rfl⟩⟩

/-- **A block from its walls.**  A ball whose sphere contains two disjoint discs and walls that
join their rims and meet only as the rims do is a product of the disc with the interval. -/
theorem exists_blockChart {B T : Set X} (hB : IsBallPair (ℂ × ℝ) B T)
    {e₀ e₁ : closedBall (0 : ℂ) 1 → X} (he₀ : IsEmbedding e₀) (he₁ : IsEmbedding e₁)
    (h₀B : range e₀ ⊆ B ∩ T) (h₁B : range e₁ ⊆ B ∩ T) (h₀₁ : Disjoint (range e₀) (range e₁))
    {ι : Type*} [Finite ι] (J : ι → Set X) (hJ : ∀ k, IsClosed (J k))
    (hcover : e₀ '' {z | ‖(z : ℂ)‖ = 1} = ⋃ k, J k) (χ : ι → X × I → X)
    (hχ : ∀ k, ContinuousOn (χ k) (J k ×ˢ univ))
    (hm : ∀ k, MapsTo (χ k) (J k ×ˢ univ) (B ∩ T))
    (hbot : ∀ k, ∀ p ∈ J k, χ k (p, 0) = p)
    (htop : ∀ k (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → e₀ z ∈ J k →
      χ k (e₀ z, 1) = e₁ z)
    (hagree : ∀ k l, ∀ p ∈ J k ∩ J l, ∀ u, χ k (p, u) = χ l (p, u))
    (hsep : ∀ k l, ∀ p ∈ J k, ∀ q ∈ J l, ∀ u v, χ k (p, u) = χ l (q, v) → p = q ∧ u = v)
    (hcap₀ : ∀ k, ∀ p ∈ J k, ∀ u, χ k (p, u) ∈ range e₀ → u = 0)
    (hcap₁ : ∀ k, ∀ p ∈ J k, ∀ u, χ k (p, u) ∈ range e₁ → u = 1) :
    ∃ H : closedBall (0 : ℂ) 1 × I → X, IsEmbedding H ∧ range H = B ∧
      (∀ z, H (z, 0) = e₀ z) ∧ (∀ z, H (z, 1) = e₁ z) ∧
      (∀ k (z : closedBall (0 : ℂ) 1) u, ‖(z : ℂ)‖ = 1 → e₀ z ∈ J k →
        H (z, u) = χ k (e₀ z, u)) ∧
      (∀ p, H p ∈ T ↔ p.2 = 0 ∨ p.2 = 1 ∨ ‖(p.1 : ℂ)‖ = 1) ∧
      B ∩ T = range e₀ ∪ range e₁ ∪ ⋃ k, χ k '' (J k ×ˢ univ) := by
  classical
  let pr : ℂ × ℝ → closedBall (0 : ℂ) 1 := fun p ↦
    if h : ‖p.1‖ ≤ 1 then ⟨p.1, mem_closedBall_zero_iff.2 h⟩ else ⟨0, by simp⟩
  let ht : ℂ × ℝ → I := fun p ↦ projIcc 0 1 zero_le_one ((p.2 + 1) / 2)
  have hex : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ k, e₀ z ∈ J k := fun z hz ↦
    mem_iUnion.1 (hcover.subset (mem_image_of_mem e₀ hz))
  -- the wall map
  let w : closedBall (0 : ℂ) 1 → I → X := fun z u ↦
    if h : ‖(z : ℂ)‖ = 1 then χ (hex z h).choose (e₀ z, u) else e₀ z
  have hw : ∀ k (z : closedBall (0 : ℂ) 1) u, ‖(z : ℂ)‖ = 1 → e₀ z ∈ J k →
      w z u = χ k (e₀ z, u) := fun k z u hz hk ↦ by
    simp only [w, dif_pos hz]
    exact hagree _ k _ ⟨(hex z hz).choose_spec, hk⟩ u
  have hw0 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z 0 = e₀ z := fun z hz ↦ by
    obtain ⟨k, hk⟩ := hex z hz
    rw [hw k z 0 hz hk, hbot k _ hk]
  have hw1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w z 1 = e₁ z := fun z hz ↦ by
    obtain ⟨k, hk⟩ := hex z hz
    rw [hw k z 1 hz hk, htop k z hz hk]
  let g : ℂ × ℝ → X := fun p ↦ if p.2 ≤ -1 then e₀ (pr p) else
    if 1 ≤ p.2 then e₁ (pr p) else w (pr p) (ht p)
  set Zb : Set (ℂ × ℝ) := sphere 0 1 ∩ {p | p.2 = -1}
  set Zt : Set (ℂ × ℝ) := sphere 0 1 ∩ {p | p.2 = 1}
  set Zs : ι → Set (ℂ × ℝ) := fun k ↦ sphere 0 1 ∩ {p | ‖p.1‖ = 1} ∩ (e₀ ∘ pr) ⁻¹' J k
  have hpr : ∀ p ∈ sphere (0 : ℂ × ℝ) 1, (pr p : ℂ) = p.1 := fun p hp ↦ by
    simp [pr, (mem_sphere_cylinder.1 hp).1]
  have hprc : ContinuousOn pr (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_induced_rng.2 (Continuous.congr
      (continuous_fst.comp continuous_subtype_val) fun p ↦ (hpr p p.2).symm)
  have hht : ∀ p ∈ sphere (0 : ℂ × ℝ) 1, (ht p : ℝ) = (p.2 + 1) / 2 := fun p hp ↦ by
    have := abs_le.1 (mem_sphere_cylinder.1 hp).2.1
    simp only [ht]
    rw [projIcc_of_mem _ ⟨by linarith [this.1], by linarith [this.2]⟩]
  have hgb : EqOn g (e₀ ∘ pr) Zb := fun p hp ↦ by
    simp only [g, if_pos (mem_ofPred.1 hp.2).le, Function.comp_apply]
  have hgt : EqOn g (e₁ ∘ pr) Zt := fun p hp ↦ by
    have h : p.2 = 1 := hp.2
    simp only [g, if_neg (show ¬ p.2 ≤ -1 by rw [h]; norm_num), if_pos h.ge, Function.comp_apply]
  have hgs : ∀ k, EqOn g (fun p ↦ χ k (e₀ (pr p), ht p)) (Zs k) := fun k p hp ↦ by
    obtain ⟨⟨hps, hn⟩, hk⟩ := hp
    have hz : ‖(pr p : ℂ)‖ = 1 := (hpr p hps).symm ▸ hn
    have h2 := abs_le.1 (mem_sphere_cylinder.1 hps).2.1
    show g p = χ k (e₀ (pr p), ht p)
    rw [← hw k _ _ hz hk]
    by_cases hb : p.2 ≤ -1
    · rw [show ht p = 0 from Subtype.ext ((hht p hps).trans (by simp; linarith)), hw0 _ hz]
      simp only [g, if_pos hb]
    · by_cases ht' : 1 ≤ p.2
      · rw [show ht p = 1 from Subtype.ext ((hht p hps).trans (by simp; linarith)), hw1 _ hz]
        simp only [g, if_neg hb, if_pos ht']
      · simp only [g, if_neg hb, if_neg ht']
  have hcov : ∀ p ∈ sphere (0 : ℂ × ℝ) 1, p ∈ Zb ∨ p ∈ Zt ∨ ∃ k, p ∈ Zs k := fun p hp ↦ by
    rcases (mem_sphere_cylinder.1 hp).2.2 with h | h
    · obtain ⟨k, hk⟩ := hex (pr p) ((hpr p hp).symm ▸ h)
      exact .inr (.inr ⟨k, ⟨hp, h⟩, hk⟩)
    · rcases eq_or_eq_neg_of_abs_eq h with h | h
      exacts [.inr (.inl ⟨hp, h⟩), .inl ⟨hp, h⟩]
  have hZs : ∀ k, IsClosed (Zs k) := fun k ↦
    ((he₀.continuous.comp_continuousOn hprc).mono inter_subset_left).preimage_isClosed_of_isClosed
      (isClosed_sphere.inter (isClosed_eq (by fun_prop) continuous_const)) (hJ k)
  have hgc : ContinuousOn g (sphere 0 1) := by
    have hb : ContinuousOn g Zb :=
      (he₀.continuous.comp_continuousOn (hprc.mono inter_subset_left)).congr hgb
    have ht' : ContinuousOn g Zt :=
      (he₁.continuous.comp_continuousOn (hprc.mono inter_subset_left)).congr hgt
    have hs : ContinuousOn g (⋃ k, Zs k) := by
      refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite Zs) hZs fun k ↦ ?_
      refine ((hχ k).comp ((he₀.continuous.comp_continuousOn
        (hprc.mono fun p hp ↦ hp.1.1)).prodMk ?_) fun p hp ↦ ⟨hp.2, mem_univ _⟩).congr (hgs k)
      exact (continuous_projIcc.comp (by fun_prop)).continuousOn
    refine ((hb.union_of_isClosed ht' ?_ ?_).union_of_isClosed hs ?_
      (isClosed_iUnion_of_finite hZs)).mono fun p hp ↦ ?_
    · exact isClosed_sphere.inter (isClosed_eq continuous_snd continuous_const)
    · exact isClosed_sphere.inter (isClosed_eq continuous_snd continuous_const)
    · exact (isClosed_sphere.inter (isClosed_eq continuous_snd continuous_const)).union
        (isClosed_sphere.inter (isClosed_eq continuous_snd continuous_const))
    · rcases hcov p hp with h | h | ⟨k, h⟩
      exacts [.inl (.inl h), .inl (.inr h), .inr (mem_iUnion.2 ⟨k, h⟩)]
  have hgm : MapsTo g (sphere 0 1) (B ∩ T) := fun p hp ↦ by
    rcases hcov p hp with h | h | ⟨k, h⟩
    · rw [hgb h]; exact h₀B (mem_range_self _)
    · rw [hgt h]; exact h₁B (mem_range_self _)
    · rw [hgs k h]; exact hm k ⟨h.2, mem_univ _⟩
  have hsnd : ∀ {p q : ℂ × ℝ}, p ∈ sphere (0 : ℂ × ℝ) 1 → q ∈ sphere (0 : ℂ × ℝ) 1 →
      pr p = pr q → p.2 = q.2 → p = q := fun hp hq h1 h2 ↦
    Prod.ext (by rw [← hpr _ hp, h1, hpr _ hq]) h2
  have hgi : InjOn g (sphere 0 1) := by
    have bt : ∀ p ∈ Zb, ∀ q ∈ Zt, g p ≠ g q := fun p hp q hq h ↦ by
      rw [hgb hp, hgt hq] at h
      exact disjoint_left.1 h₀₁ ⟨pr p, h⟩ (mem_range_self _)
    -- a wall meets a disc only on its rim
    have bs : ∀ p ∈ Zb, ∀ k, ∀ q ∈ Zs k, g p = g q → p = q := fun p hp k q hq h ↦ by
      rw [hgb hp, hgs k hq] at h
      have h0 := hcap₀ k _ hq.2 _ ⟨pr p, h⟩
      have h' : e₀ (pr p) = χ k (e₀ (pr q), ht q) := h
      rw [h0, hbot k (e₀ (pr q)) hq.2] at h'
      refine hsnd hp.1 hq.1.1 (he₀.injective h') ?_
      have := hht q hq.1.1
      rw [h0, Icc.coe_zero] at this
      rw [show p.2 = -1 from hp.2]
      linarith
    have ts : ∀ p ∈ Zt, ∀ k, ∀ q ∈ Zs k, g p = g q → p = q := fun p hp k q hq h ↦ by
      rw [hgt hp, hgs k hq] at h
      have h1 := hcap₁ k _ hq.2 _ ⟨pr p, h⟩
      have h' : e₁ (pr p) = χ k (e₀ (pr q), ht q) := h
      rw [h1, htop k _ ((hpr q hq.1.1).symm ▸ hq.1.2) hq.2] at h'
      refine hsnd hp.1 hq.1.1 (he₁.injective h') ?_
      have := hht q hq.1.1
      rw [h1, Icc.coe_one] at this
      rw [show p.2 = 1 from hp.2]
      linarith
    intro p hp q hq h
    rcases hcov p hp with hp' | hp' | ⟨k, hk⟩ <;> rcases hcov q hq with hq' | hq' | ⟨l, hl⟩
    · rw [hgb hp', hgb hq'] at h
      exact hsnd hp hq (he₀.injective h) ((hp'.2 : p.2 = -1).trans (hq'.2 : q.2 = -1).symm)
    · exact absurd h (bt p hp' q hq')
    · exact bs p hp' l q hl h
    · exact absurd h.symm (bt q hq' p hp')
    · rw [hgt hp', hgt hq'] at h
      exact hsnd hp hq (he₁.injective h) ((hp'.2 : p.2 = 1).trans (hq'.2 : q.2 = 1).symm)
    · exact ts p hp' l q hl h
    · exact (bs q hq' k p hk h.symm).symm
    · exact (ts q hq' k p hk h.symm).symm
    · rw [hgs k hk, hgs l hl] at h
      obtain ⟨h1, h2⟩ := hsep k l _ hk.2 _ hl.2 _ _ h
      have := congrArg Subtype.val h2
      rw [hht p hp, hht q hq] at this
      exact hsnd hp hq (he₀.injective h1) (by linarith)
  obtain ⟨c, hcT, hcg⟩ := exists_ballChart hB hgc hgi hgm
  -- the cylinder in the coordinates of the product
  have hmem : ∀ p : closedBall (0 : ℂ) 1 × I,
      ((p.1 : ℂ), 2 * (p.2 : ℝ) - 1) ∈ closedBall (0 : ℂ × ℝ) 1 := fun p ↦ by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
    exact ⟨mem_closedBall_zero_iff.1 p.1.2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  let κ : closedBall (0 : ℂ) 1 × I → closedBall (0 : ℂ × ℝ) 1 := fun p ↦ ⟨_, hmem p⟩
  have hκc : Continuous κ := (by fun_prop : Continuous fun p : closedBall (0 : ℂ) 1 × I ↦
    ((p.1 : ℂ), 2 * (p.2 : ℝ) - 1)).subtype_mk _
  have hκb : Function.Bijective κ := by
    refine ⟨fun p q h ↦ ?_, fun p ↦ ?_⟩
    · have h' := congrArg Subtype.val h
      have h1 : (p.1 : ℂ) = q.1 := congrArg Prod.fst h'
      have h2 : 2 * (p.2 : ℝ) - 1 = 2 * (q.2 : ℝ) - 1 := congrArg Prod.snd h'
      exact Prod.ext (Subtype.ext h1) (Subtype.ext (by linarith))
    · have := mem_closedBall_zero_iff.1 p.2
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at this
      exact ⟨(⟨_, mem_closedBall_zero_iff.2 this.1⟩,
        ⟨((p : ℂ × ℝ).2 + 1) / 2, by linarith [this.2.1], by linarith [this.2.2]⟩),
        Subtype.ext (Prod.ext rfl (by simp [κ]; ring))⟩
  let κh : closedBall (0 : ℂ) 1 × I ≃ₜ closedBall (0 : ℂ × ℝ) 1 :=
    hκc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ hκb)
  have hnorm : ∀ p, ‖(κ p : ℂ × ℝ)‖ = 1 ↔ p.2 = 0 ∨ p.2 = 1 ∨ ‖(p.1 : ℂ)‖ = 1 := fun p ↦ by
    rw [← mem_sphere_zero_iff_norm, mem_sphere_cylinder]
    constructor
    · rintro ⟨-, -, h | h⟩
      · exact .inr (.inr h)
      · rcases eq_or_eq_neg_of_abs_eq h with h | h <;> simp only [κ] at h
        exacts [.inr (.inl (Subtype.ext (by rw [Icc.coe_one]; linarith))),
          .inl (Subtype.ext (by rw [Icc.coe_zero]; linarith))]
    · refine fun h ↦ ⟨mem_closedBall_zero_iff.1 p.1.2, abs_le.2
        ⟨by simp only [κ]; linarith [p.2.2.1], by simp only [κ]; linarith [p.2.2.2]⟩, ?_⟩
      rcases h with h | h | h
      · exact .inr (by simp [κ, h])
      · exact .inr (by norm_num [κ, h])
      · exact .inl h
  have hH : ∀ p : closedBall (0 : ℂ) 1 × I, ‖(κ p : ℂ × ℝ)‖ = 1 → (c (κ p) : X) = g (κ p) :=
    fun p hp ↦ hcg _ hp
  have hprκ : ∀ p, pr (κ p) = p.1 := fun p ↦ by
    simp [pr, κ, mem_closedBall_zero_iff.1 p.1.2]
  refine ⟨fun p ↦ c (κh p), IsEmbedding.subtypeVal.comp (c.isEmbedding.comp κh.isEmbedding), ?_,
    fun z ↦ ?_, fun z ↦ ?_, fun k z u hz hk ↦ ?_, fun p ↦ (hcT _).trans (hnorm p), ?_⟩
  · rw [show (fun p ↦ (c (κh p) : X)) = Subtype.val ∘ (κh.trans c) from rfl, range_comp,
      Homeomorph.range_coe, image_univ, Subtype.range_coe]
  · have hs : ‖(κ (z, 0) : ℂ × ℝ)‖ = 1 := (hnorm _).2 (.inl rfl)
    show (c (κ (z, 0)) : X) = _
    rw [hH _ hs, hgb ⟨mem_sphere_zero_iff_norm.2 hs, by simp [κ]⟩, Function.comp_apply, hprκ]
  · have hs : ‖(κ (z, 1) : ℂ × ℝ)‖ = 1 := (hnorm _).2 (.inr (.inl rfl))
    show (c (κ (z, 1)) : X) = _
    rw [hH _ hs, hgt ⟨mem_sphere_zero_iff_norm.2 hs, by norm_num [κ]⟩, Function.comp_apply, hprκ]
  · have hs : ‖(κ (z, u) : ℂ × ℝ)‖ = 1 := (hnorm _).2 (.inr (.inr hz))
    show (c (κ (z, u)) : X) = _
    have hps := mem_sphere_zero_iff_norm.2 hs
    rw [hH _ hs, hgs k ⟨⟨hps, hz⟩, by rw [mem_preimage, Function.comp_apply, hprκ]; exact hk⟩]
    simp only [hprκ]
    rw [show ht (κ (z, u)) = u from Subtype.ext ((hht _ hps).trans (by simp [κ]))]
  · refine Subset.antisymm (fun x hx ↦ ?_)
      (union_subset (union_subset h₀B h₁B) (iUnion_subset fun k ↦ (hm k).image_subset))
    have hn := (hcT (c.symm ⟨x, hx.1⟩)).1 (by rw [c.apply_symm_apply]; exact hx.2)
    have hcx := hcg _ hn
    rw [c.apply_symm_apply] at hcx
    rcases hcov _ (mem_sphere_zero_iff_norm.2 hn) with h | h | ⟨k, h⟩
    · exact .inl (.inl ⟨_, (hcx.trans (hgb h)).symm⟩)
    · exact .inl (.inr ⟨_, (hcx.trans (hgt h)).symm⟩)
    · exact .inr (mem_iUnion.2 ⟨k, (e₀ (pr _), ht _), ⟨h.2, mem_univ _⟩,
        (hcx.trans (hgs k h)).symm⟩)

end SkeinStructure.Guts

end
