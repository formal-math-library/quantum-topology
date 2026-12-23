/-
The sides of a half band in the boundary.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerLevel

/-!
# The sides of a half band in the boundary

Near the rim of a polyhedral band the boundary is cut by the rim into the inside and the outside
of the half band, so a graph is transverse at a crossing when it reaches into the two local sides
of the rim, whichever of them is inside.  The rim itself is locally a line.

## Main results

* `Manifold3.Hyperbolisation.IsPolyhedralBand.exists_sides`: the two sides.
* `Manifold3.Hyperbolisation.IsPolyhedralBand.transverse_of_sides`: the criterion.
* `Manifold3.Hyperbolisation.IsPolyhedralBand.rim_isLine`: the rim is locally a line.
-/

open Set Function Topology Filter TopManifold

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A S H : Set E}

/-- **The two sides.** Near the rim the inside of the half band in the boundary is open, and both
sides reach every point of the rim. -/
theorem IsPolyhedralBand.exists_sides (hb : IsPolyhedralBand A S H) :
    ∃ W : Set E, IsOpen W ∧ S ∩ setBoundary A ⊆ W ∧
      IsOpen (Subtype.val ⁻¹' (W ∩ (H \ S)) : Set (setBoundary A)) ∧
      ∀ z ∈ S ∩ setBoundary A, z ∈ closure (setBoundary A ∩ (H \ S)) ∧
        z ∈ closure (setBoundary A \ H) := by
  obtain ⟨c, hc, hc0, hcH⟩ := hb.exists_collar
  have hS : ∀ p, (c p : E) ∈ S → p.2 = 0 := fun p hp => by
    have h : c p = c (⟨c p, hp⟩, 0) := (hc0 ⟨c p, hp⟩).symm
    rw [hc.injective h]
  have hH : ∀ p, (c p : E) ∈ H ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun p => by
    rw [← hcH]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, he⟩ => by rwa [← hc.injective (Subtype.ext he)],
      fun h => ⟨c p, ⟨p, h, rfl⟩, rfl⟩⟩
  obtain ⟨W, hW, hWc⟩ := isOpen_induced_iff.1
    (hc.isOpenMap _ (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))))
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1
    (hc.isOpenMap _ (isOpen_univ.prod (isOpen_Ioo (a := (0 : ℝ)) (b := 1))))
  have hmem : ∀ (x : A) (V : Set E) (s : Set ℝ), Subtype.val ⁻¹' V = c '' (univ ×ˢ s) →
      ((x : E) ∈ V ↔ ∃ p, p.2 ∈ s ∧ c p = x) := fun x V s h => by
    rw [show (x : E) ∈ V ↔ x ∈ c '' (univ ×ˢ s) from Set.ext_iff.1 h x]
    simp [mem_prod]
  refine ⟨W, hW, fun z hz => ?_, ⟨O, hO, ?_⟩, fun z hz => ?_⟩
  · have hzA := setBoundary_subset A hz.2
    exact (hmem ⟨z, hzA⟩ W _ hWc).2 ⟨(⟨⟨z, hzA⟩, hz.1⟩, 0), by norm_num, hc0 _⟩
  · ext q
    have hqA := setBoundary_subset A q.2
    simp only [mem_preimage, mem_inter_iff, Set.mem_sdiff]
    rw [hmem ⟨q, hqA⟩ O _ hOc, hmem ⟨q, hqA⟩ W _ hWc]
    constructor
    · rintro ⟨p, hp, he⟩
      have he' : (c p : E) = q := congrArg Subtype.val he
      refine ⟨⟨p, ⟨by linarith [hp.1], hp.2⟩, he⟩, he' ▸ (hH p).2 ⟨hp.1.le, hp.2.le⟩,
        fun h => hp.1.ne' (hS p (he'.symm ▸ h))⟩
    · rintro ⟨⟨p, hp, he⟩, hqH, hqS⟩
      have he' : (c p : E) = q := congrArg Subtype.val he
      refine ⟨p, ⟨lt_of_le_of_ne ((hH p).1 (he'.symm ▸ hqH)).1 fun h => hqS ?_, hp.2⟩, he⟩
      rw [← he', show p = (p.1, 0) from Prod.ext rfl h.symm, hc0]
      exact p.1.2
  · obtain ⟨hzS, x, hxb, rfl⟩ := hz
    let y : (Subtype.val ⁻¹' S : Set A) := ⟨x, hzS⟩
    have hshift : ∀ t : ℝ, c (y, t) ∈ boundary 3 A := fun t => by
      let T : ((Subtype.val ⁻¹' S : Set A) × ℝ) ≃ₜ ((Subtype.val ⁻¹' S : Set A) × ℝ) :=
        (Homeomorph.refl _).prodCongr (Homeomorph.addRight t)
      have h := mem_boundary_iff_of_isOpenEmbedding (n := 3) (hc.comp T.isOpenEmbedding) (y, 0)
      rw [show (c ∘ T) (y, 0) = c (y, t) by simp [T]] at h
      rw [h, ← mem_boundary_iff_of_isOpenEmbedding hc, hc0]
      exact hxb
    have hlim : ∀ (f : ℕ → ℝ), Tendsto f atTop (𝓝 0) →
        Tendsto (fun n => (c (y, f n) : E)) atTop (𝓝 x) := fun f hf => by
      have := ((continuous_subtype_val.comp hc.continuous).tendsto (y, 0)).comp
        ((tendsto_const_nhds (x := y)).prodMk_nhds hf)
      rwa [show (Subtype.val ∘ c) (y, (0 : ℝ)) = (x : E) by rw [comp_apply, hc0]] at this
    have hhalf : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨mem_closure_of_tendsto (hlim _ hhalf) (.of_forall fun n => ?_),
      mem_closure_of_tendsto (hlim _ (by simpa using hhalf.neg)) (.of_forall fun n => ?_)⟩
    · have hn : (1 : ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
      exact ⟨⟨_, hshift _, rfl⟩, (hH _).2 ⟨by positivity, hn⟩,
        fun h => absurd (hS _ h) (by positivity)⟩
    · exact ⟨⟨_, hshift _, rfl⟩, fun h => absurd ((hH _).1 h).1
        (not_le.2 (neg_lt_zero.2 (by positivity)))⟩

/-- **Transversality from the local sides.** At a point of the rim, a set reaching into two
connected local sides that together fill a neighbourhood in the boundary reaches into the inside
and the outside of the half band. -/
theorem IsPolyhedralBand.transverse_of_sides (hb : IsPolyhedralBand A S H) {W : Set E}
    (hW : IsOpen (Subtype.val ⁻¹' (W ∩ (H \ S)) : Set (setBoundary A)))
    {z : E} {V₁ V₂ : Set E} (hV₁ : IsPreconnected V₁) (hV₂ : IsPreconnected V₂)
    (hV₁W : V₁ ⊆ (W \ S) ∩ setBoundary A) (hV₂W : V₂ ⊆ (W \ S) ∩ setBoundary A)
    (hside : z ∈ closure (setBoundary A ∩ (H \ S)) ∧ z ∈ closure (setBoundary A \ H))
    {O : Set E} (hO : IsOpen O) (hzO : z ∈ O) (hOV : (O ∩ setBoundary A) \ S ⊆ V₁ ∪ V₂) :
    (∀ T : Set E, z ∈ closure (T ∩ V₁) → z ∈ closure (T ∩ V₂) →
        z ∈ closure (T ∩ (H \ S)) ∧ z ∈ closure (T \ H)) ∧
      (V₁ ⊆ H ∧ Disjoint V₂ H ∨ Disjoint V₁ H ∧ V₂ ⊆ H) := by
  have hHc : IsClosed H :=
    (Canon.GluingSpines.isCompact_of_isCompactPolyhedron hb.isCompactPolyhedron).isClosed
  obtain ⟨O', hO', hO'eq⟩ := isOpen_induced_iff.1 hW
  have hO'iff : ∀ x ∈ setBoundary A, x ∈ O' ↔ x ∈ W ∩ (H \ S) := fun x hx =>
    Set.ext_iff.1 hO'eq ⟨x, hx⟩
  have hdich : ∀ V, IsPreconnected V → V ⊆ (W \ S) ∩ setBoundary A → V ⊆ H ∨ Disjoint V H := by
    intro V hV hVW
    by_cases h : (V ∩ O').Nonempty
    · refine .inl fun x hx => ((hO'iff x (hVW hx).2).1 ?_).2.1
      by_contra hxO
      obtain ⟨w, hw, hw1, hw2⟩ := hV O' Hᶜ hO' hHc.isOpen_compl (fun u hu => by
        by_cases huH : u ∈ H
        · exact .inl ((hO'iff u (hVW hu).2).2 ⟨(hVW hu).1.1, huH, (hVW hu).1.2⟩)
        · exact .inr huH) h ⟨x, hx, fun hxH =>
          hxO ((hO'iff x (hVW hx).2).2 ⟨(hVW hx).1.1, hxH, (hVW hx).1.2⟩)⟩
      exact hw2 ((hO'iff w (hVW hw).2).1 hw1).2.1
    · exact .inr (disjoint_left.2 fun x hx hxH =>
        h ⟨x, hx, (hO'iff x (hVW hx).2).2 ⟨(hVW hx).1.1, hxH, (hVW hx).1.2⟩⟩)
  obtain ⟨y, hyO, hyb, hyH, hyS⟩ := mem_closure_iff.1 hside.1 O hO hzO
  obtain ⟨y', hy'O, hy'b, hy'H⟩ := mem_closure_iff.1 hside.2 O hO hzO
  have hy := hOV ⟨⟨hyO, hyb⟩, hyS⟩
  have hy' := hOV ⟨⟨hy'O, hy'b⟩, fun h => hy'H (hb.surface_subset h)⟩
  have hcases : V₁ ⊆ H ∧ Disjoint V₂ H ∨ Disjoint V₁ H ∧ V₂ ⊆ H := by
    rcases hdich V₁ hV₁ hV₁W with h₁ | h₁ <;> rcases hdich V₂ hV₂ hV₂W with h₂ | h₂
    · exact absurd (hy'.elim (@h₁ _) (@h₂ _)) hy'H
    · exact .inl ⟨h₁, h₂⟩
    · exact .inr ⟨h₁, h₂⟩
    · exact absurd hyH (hy.elim (disjoint_left.1 h₁ ·) (disjoint_left.1 h₂ ·))
  refine ⟨fun T h₁ h₂ => ?_, hcases⟩
  rcases hcases with ⟨i, o⟩ | ⟨o, i⟩
  · exact ⟨closure_mono (inter_subset_inter_right T (show V₁ ⊆ H \ S from fun u hu => ⟨i hu, (hV₁W hu).1.2⟩)) h₁,
      closure_mono (show T ∩ V₂ ⊆ T \ H from
        fun u hu => ⟨hu.1, fun h => disjoint_left.1 o hu.2 h⟩) h₂⟩
  · exact ⟨closure_mono (inter_subset_inter_right T (show V₂ ⊆ H \ S from fun u hu => ⟨i hu, (hV₂W hu).1.2⟩)) h₂,
      closure_mono (show T ∩ V₁ ⊆ T \ H from
        fun u hu => ⟨hu.1, fun h => disjoint_left.1 o hu.2 h⟩) h₁⟩

/-- **The rim is locally a line.** -/
theorem IsPolyhedralBand.rim_isLine (hb : IsPolyhedralBand A S H) {x : E}
    (hx : x ∈ S ∩ setBoundary A) :
    ∃ γ : ℝ → E, ContinuousOn γ (Icc (-1) 1) ∧ InjOn γ (Icc (-1) 1) ∧ γ 0 = x ∧
      γ '' Icc (-1) 1 ⊆ S ∩ setBoundary A ∧
      ∀ᶠ y in 𝓝[S ∩ setBoundary A] x, y ∈ γ '' Ioo (-1) 1 := by
  obtain ⟨hxS, x, hxb, rfl⟩ := hx
  rcases hb.witness.1.2.2 x hxS with ⟨Φ, hΦx, -⟩ | ⟨-, Φ, hΦx, -, hΦ⟩
  · exact absurd hxb (notMem_boundary_of_mem_source Φ hΦx)
  set p := (Φ x).1
  have hp0 : p 0 = 0 := (mem_boundary_iff_of_mem_source Φ hΦx).1 hxb
  have hp2 : p 2 = 0 := by
    have hmem : Φ x ∈ Φ '' (Φ.source ∩ Subtype.val ⁻¹' S) := mem_image_of_mem _ ⟨hΦx, hxS⟩
    rw [hΦ] at hmem
    exact hmem.2 2 le_rfl
  let v : ℝ → EuclideanHalfSpace 3 := fun s =>
    ⟨p + s • EuclideanSpace.single 1 1, by simp [hp0]⟩
  have hv : Continuous v := by fun_prop
  have hv0 : v 0 = Φ x := Subtype.ext (by simp [v, p])
  obtain ⟨η, hη, hηt⟩ := Metric.eventually_nhds_iff.1
    ((hv.tendsto 0).eventually (Φ.open_target.eventually_mem (hv0 ▸ Φ.map_source hΦx)))
  have hηt' : ∀ t ∈ Icc (-1 : ℝ) 1, v (η / 2 * t) ∈ Φ.target := fun t ht => hηt (by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (half_pos hη)]
    nlinarith [abs_le.2 ⟨ht.1, ht.2⟩])
  have hS' : ∀ t ∈ Icc (-1 : ℝ) 1,
      Φ.symm (v (η / 2 * t)) ∈ Φ.source ∩ Subtype.val ⁻¹' S := fun t ht => by
    have h : v (η / 2 * t) ∈ Φ '' (Φ.source ∩ Subtype.val ⁻¹' S) := by
      rw [hΦ]
      refine ⟨hηt' t ht, fun i hi => ?_⟩
      obtain rfl : i = 2 := Fin.ext (by have := i.2; have : 2 ≤ (i : ℕ) := hi; simp; omega)
      simp [v, hp2]
    obtain ⟨w, hw, he⟩ := h
    rw [← he, Φ.left_inv hw.1]
    exact hw
  refine ⟨fun t => (Φ.symm (v (η / 2 * t)) : E), ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp_continuousOn
      (Φ.continuousOn_symm.comp (hv.comp (by fun_prop)).continuousOn hηt')
  · intro s hs t ht h
    have h' := Φ.symm.injOn (hηt' s hs) (hηt' t ht) (Subtype.ext h)
    have := congrArg (fun w : EuclideanHalfSpace 3 => w.1 1) h'
    simp [v] at this
    exact this.resolve_right (by linarith)
  · simp [hv0, Φ.left_inv hΦx]
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hS' t ht).2, _,
      (mem_boundary_iff_of_mem_source Φ (hS' t ht).1).2 (by rw [Φ.right_inv (hηt' t ht)]; simp [v, hp0]),
      rfl⟩
  · obtain ⟨Oe, hOe, hOeq⟩ := isOpen_induced_iff.1 (Φ.continuousOn.isOpen_inter_preimage
      Φ.open_source ((isOpen_Ioo (a := p 1 - η / 2) (b := p 1 + η / 2)).preimage
        (show Continuous fun w : EuclideanHalfSpace 3 => w.1 1 by fun_prop)))
    have hxO : (x : E) ∈ Oe :=
      (Set.ext_iff.1 hOeq x).2 ⟨hΦx, show p 1 - η / 2 < p 1 by linarith, by linarith⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hOe.mem_nhds hxO), self_mem_nhdsWithin]
      with z hzO hz
    obtain ⟨hzS, z, hzb, rfl⟩ := hz
    obtain ⟨hzs, hz1, hz2⟩ := (Set.ext_iff.1 hOeq z).1 hzO
    have h2 : (Φ z).1 2 = 0 := by
      have hmem : Φ z ∈ Φ '' (Φ.source ∩ Subtype.val ⁻¹' S) := mem_image_of_mem _ ⟨hzs, hzS⟩
      rw [hΦ] at hmem
      exact hmem.2 2 le_rfl
    have h0 : (Φ z).1 0 = 0 := (mem_boundary_iff_of_mem_source Φ hzs).1 hzb
    refine ⟨((Φ z).1 1 - p 1) / (η / 2), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ (half_pos hη)]; linarith
    · rw [div_lt_iff₀ (half_pos hη)]; linarith
    · show (Φ.symm (v (η / 2 * (((Φ z).1 1 - p 1) / (η / 2)))) : E) = z
      rw [mul_div_cancel₀ _ (half_pos hη).ne', show v ((Φ z).1 1 - p 1) = Φ z from
        Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [v, hp0, hp2, h0, h2]),
        Φ.left_inv hzs]

end Manifold3.Hyperbolisation
