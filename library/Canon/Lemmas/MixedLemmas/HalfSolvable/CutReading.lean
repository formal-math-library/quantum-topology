/-
The coboundary of a cocycle of the infinite cyclic covering which is cut off at a height.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.Slab

/-!
# The coboundary of a cut off cocycle

Let `V` be a closed oriented 3-manifold with a map `p` to the circle, with cycles `γ s i` on its
levels near `1` and cocycles of the bands dual to them, as in
`AlgebraicTopology.End.exists_isotropic_of_pages`.  A 1-cocycle of the covering space
`LineCover p`, cut off below a height, has a coboundary supported at this height.  It is dual to a
combination `w` of the cycles of the level, and the values of the cocycle on these cycles are
`(S - Sᵀ) w`.

## Main results

* `MixedLemmas.HalfSolvable.LineCover.exists_mulVec_eq_of_cut`.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Matrix Opposite Set Simplicial Topology

noncomputable section

namespace MixedLemmas.HalfSolvable.LineCover

attribute [local instance] addAction

variable {V : Type} [TopologicalSpace V] {p : C(V, Circle)} {n : ℕ} {a b δ : ℝ} {r : ℕ}
  {γ : ℝ → Fin r → singularChain V 1}

/-- Cutting off a cocycle at the height `c` changes its coboundary only at this height. -/
theorem isVanishingOn_coboundary_cut (c : ℝ) {ζ : singularCochain (LineCover p) ℚ n}
    (hζ : singularCoboundary ℚ (LineCover p) ℚ n ζ = 0) :
    IsVanishingOn (singularCoboundary ℚ (LineCover p) ℚ n
      (scaleCochain ((height p ⁻¹' Ioi c).indicator 1) ζ)) (height p ⁻¹' {c})ᶜ := by
  intro σ hσ
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1 + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1 + 1))).isPreconnected
  have h0 : (∀ t, SingularSimplex.toMap σ t ∈ height p ⁻¹' Ioi c) ∨
      ∀ t, SingularSimplex.toMap σ t ∉ height p ⁻¹' Ioi c := by
    by_contra! h
    obtain ⟨⟨s, hs⟩, t, ht⟩ := h
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge
      ((height p).continuous.comp (SingularSimplex.toMap σ).continuous)
      ⟨s, not_lt.1 hs⟩ ⟨t, (mem_Ioi.1 ht).le⟩
    exact hσ r hr
  have h1 := congrFun hζ σ
  rw [singularCoboundary_apply] at h1 ⊢
  rcases h0 with h | h
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    rw [scaleCochain, SingularSimplex.toMap_δ_apply, indicator_of_mem (h _), Pi.one_apply, one_mul]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [scaleCochain, SingularSimplex.toMap_δ_apply, indicator_of_notMem (h _), zero_mul, smul_zero]

/-- The value of a cut off cochain on a chain of one height. -/
theorem linearCombination_cut (c : ℝ) (ζ : singularCochain (LineCover p) ℚ n) {s : ℝ}
    {A : singularChain (LineCover p) n}
    (hA : A ∈ singularChainsIn (LineCover p) (height p ⁻¹' {s}) n) :
    Finsupp.linearCombination ℤ (scaleCochain ((height p ⁻¹' Ioi c).indicator 1) ζ) A =
      if c < s then Finsupp.linearCombination ℤ ζ A else 0 := by
  have h : ∀ σ ∈ A.support, scaleCochain ((height p ⁻¹' Ioi c).indicator 1) ζ σ =
      if c < s then ζ σ else 0 := fun σ hσ => by
    have h1 : height p (SingularSimplex.toMap σ (stdSimplex.vertex 0)) = s :=
      (mem_singularChainsIn_iff A).1 hA σ hσ _
    rw [scaleCochain]
    split_ifs with h2
    · rw [indicator_of_mem (mem_preimage.2 (h1 ▸ mem_Ioi.2 h2)), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (fun h => h2 (h1 ▸ mem_Ioi.1 (mem_preimage.1 h))), zero_mul]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_congr rfl fun σ hσ => congrArg (A σ • ·) (h σ hσ)]
  split_ifs <;> simp

/-- The lifts of the cycles of two levels are homologous between them. -/
theorem exists_boundary_eq_sub (hπ : δ < Real.pi) (hcyl : End.IsLevelCylinder p δ γ) {s t : ℝ}
    (ha : -δ ≤ a) (hb : b ≤ δ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) {i : Fin r}
    {A A' : singularChain (LineCover p) 1}
    (hA : A ∈ singularChainsIn (LineCover p) (height p ⁻¹' {s}) 1)
    (hAγ : singularChainPush 1 (proj (isAddQuotientCoveringMap p)) A = γ s i)
    (hA' : A' ∈ singularChainsIn (LineCover p) (height p ⁻¹' {t}) 1)
    (hA'γ : singularChainPush 1 (proj (isAddQuotientCoveringMap p)) A' = γ t i) :
    ∃ W ∈ singularChainsIn (LineCover p) (slab p a b) 2,
      singularChainBoundary (LineCover p) 2 W = A' - A := by
  obtain ⟨w, hw, hwd⟩ := hcyl a b ha hb s hs t ht i
  have hab : b - a ≤ 2 * Real.pi := by linarith
  obtain ⟨W, hW, rfl⟩ := exists_lift hab hw
  refine ⟨W, hW, eq_of_singularChainPush_eq hab (singularChainBoundary_mem_singularChainsIn hW)
    (Submodule.sub_mem _ (singularChainsIn_mono ?_ 1 hA') (singularChainsIn_mono ?_ 1 hA)) ?_⟩
  · rintro v (hv : height p v = t)
    exact mem_preimage.2 (hv ▸ ht)
  · rintro v (hv : height p v = s)
    exact mem_preimage.2 (hv ▸ hs)
  · rw [map_sub, hAγ, hA'γ, ← hwd, singularChainBoundary_singularChainPush]

/-- A cocycle of the covering space has equal values on the lifts of the cycles of the levels. -/
theorem linearCombination_eq_of_level (hπ : δ < Real.pi) (hcyl : End.IsLevelCylinder p δ γ)
    {s t : ℝ} (hs : s ∈ Ioo (-δ) δ) (ht : t ∈ Ioo (-δ) δ) {i : Fin r}
    {A A' : singularChain (LineCover p) 1}
    (hA : A ∈ singularChainsIn (LineCover p) (height p ⁻¹' {s}) 1)
    (hAγ : singularChainPush 1 (proj (isAddQuotientCoveringMap p)) A = γ s i)
    (hA' : A' ∈ singularChainsIn (LineCover p) (height p ⁻¹' {t}) 1)
    (hA'γ : singularChainPush 1 (proj (isAddQuotientCoveringMap p)) A' = γ t i)
    {ξ : singularCochain (LineCover p) ℚ 1}
    (hξ : singularCoboundary ℚ (LineCover p) ℚ 1 ξ = 0) :
    Finsupp.linearCombination ℤ ξ A = Finsupp.linearCombination ℤ ξ A' := by
  obtain ⟨W, -, hW⟩ := exists_boundary_eq_sub hπ hcyl le_rfl le_rfl hs ht hA hAγ hA' hA'γ
  have h := linearCombination_singularCoboundary_eq (R := ℚ) 1 ξ W
  rw [hξ, linearCombination_zero_cochain, hW, map_sub] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- **The reading of a cut.**  The coboundary of a cocycle of the covering space, cut off at a
height near zero, is dual to a combination `w` of the cycles of the level, and `(S - Sᵀ) w` are
the values of the cocycle on these cycles. -/
theorem exists_mulVec_eq_of_cut [T2Space V] [CompactSpace V] {O : singularChain V 3 → V → Prop}
    {S : Matrix (Fin r) (Fin r) ℚ} {k : ℚ} (hπ : δ < Real.pi) (hO : IsOrientation O)
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hcyl : End.IsLevelCylinder p δ γ)
    (hspan : ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) → x ∈ coboundariesOn (levelBand p a b) 1)
    (hu : End.IsLevelDual γ O p δ S k) (hk : k ≠ 0) {g : Fin r → singularChain (LineCover p) 1}
    (hg : ∀ i, g i ∈ singularChainsIn (LineCover p) (height p ⁻¹' {0}) 1)
    (hgγ : ∀ i, singularChainPush 1 (proj (isAddQuotientCoveringMap p)) (g i) = γ 0 i)
    {c : ℝ} (hc : c ∈ Ioo (-δ) δ) {ζ : singularCochain (LineCover p) ℚ 1}
    (hζ : singularCoboundary ℚ (LineCover p) ℚ 1 ζ = 0) {z : singularChain V 3}
    (hz : IsOrientedFundamentalChain O univ z) :
    ∃ w : Fin r → ℚ, ((S - Sᵀ) *ᵥ w = fun i => Finsupp.linearCombination ℤ ζ (g i)) ∧
      ∀ ξ : singularCochain (LineCover p) ℚ 1, singularCoboundary ℚ (LineCover p) ℚ 1 ξ = 0 →
        Finsupp.linearCombination ℤ (transfer (isAddQuotientCoveringMap p)
          (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 ξ
            (singularCoboundary ℚ (LineCover p) ℚ 1
              (scaleCochain ((height p ⁻¹' Ioi c).indicator 1) ζ)))) z =
          k * ∑ j, w j * Finsupp.linearCombination ℤ ξ (g j) := by
  set φ := singularCoboundary ℚ (LineCover p) ℚ 1
    (scaleCochain ((height p ⁻¹' Ioi c).indicator 1) ζ) with hφdef
  have hφ : singularCoboundary ℚ (LineCover p) ℚ 2 φ = 0 := singularCoboundary_sq_apply _ _ _ 1 _
  have hφK : IsVanishingOn φ (height p ⁻¹' {c})ᶜ := isVanishingOn_coboundary_cut c hζ
  have hBK := isVanishingOn_transfer (isAddQuotientCoveringMap p) hφK subset_rfl
  have hK : IsCompact (height p ⁻¹' {c}) := by
    have h := isCompact_inter (f := p) isCompact_univ c c
    rwa [preimage_univ, univ_inter, Icc_self] at h
  have hδ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [hc.1, hc.2], by linarith [hc.1, hc.2]⟩
  -- a band about the level
  set a := (c - δ) / 2 with ha
  set b := (c + δ) / 2 with hb
  have hca : a < c := by linarith [hc.1]
  have hcb : c < b := by linarith [hc.2]
  have ha' : -δ < a := by linarith [hc.1]
  have hb' : b < δ := by linarith [hc.2]
  have hab : b - a ≤ 2 * Real.pi := by linarith
  have hKS : height p ⁻¹' {c} ⊆ slab p a b := by
    rintro v (hv : height p v = c)
    exact mem_preimage.2 (hv ▸ ⟨hca, hcb⟩)
  set B := transfer (isAddQuotientCoveringMap p) φ with hBdef
  have hB : B ∈ compactSupportCocycles (levelBand p a b) 2 := by
    refine ⟨⟨_, hK.image (proj (isAddQuotientCoveringMap p)).continuous,
      (image_mono hKS).trans image_slab.subset, hBK⟩, ?_⟩
    show singularCoboundary ℚ V ℚ 2 B = 0
    rw [hBdef, (isTurnHeight_height p).singularCoboundary_transfer _
      (hK.image (height p).continuous).isBounded hφK, hφ]
    exact funext fun σ => (finsum_congr fun k => rfl).trans finsum_zero
  obtain ⟨w, hread⟩ := End.exists_reading_combination hO hspan hk ha'.le ⟨hca, hcb⟩ hb'.le hB
  refine ⟨w, funext fun i => ?_, fun ξ hξ => ?_⟩
  · have hsm : (-δ + a) / 2 ∈ Ioo (-δ) a := ⟨by linarith, by linarith⟩
    have hsp : (b + δ) / 2 ∈ Ioo b δ := ⟨by linarith, by linarith⟩
    have hsm' : (-δ + a) / 2 ∈ Ioo (-δ) δ := ⟨hsm.1, by linarith [hsm.2]⟩
    have hsp' : (b + δ) / 2 ∈ Ioo (-δ) δ := ⟨by linarith [hsp.1], hsp.2⟩
    obtain ⟨A, hA, hAγ⟩ := exists_level_lift (hγ _ hsm' i).1
    obtain ⟨A', hA', hA'γ⟩ := exists_level_lift (hγ _ hsp' i).1
    obtain ⟨W, hW, hWd⟩ := exists_boundary_eq_sub hπ hcyl le_rfl le_rfl hsm' hsp' hA hAγ hA' hA'γ
    rw [← End.linearCombination_eq_mulVec_of_reading hπ hO hγ hu ha'.le ⟨hca, hcb⟩ hb'.le hB hread
      hsm hsp i (W := singularChainPush 2 (proj (isAddQuotientCoveringMap p)) W)
      (by rw [singularChainBoundary_singularChainPush, hWd, map_sub, hA'γ, hAγ]),
      linearCombination_transfer_proj (a := -δ) (b := δ) (by linarith)
        (hKS.trans (slab_mono ha'.le hb'.le)) hφK hW, hφdef,
      linearCombination_singularCoboundary_eq, hWd, map_sub, linearCombination_cut c ζ hA',
      linearCombination_cut c ζ hA, if_pos (by linarith [hsp.1]),
      if_neg (by linarith [hsm.2]), sub_zero]
    exact linearCombination_eq_of_level hπ hcyl hsp' hδ hA' hA'γ (hg i) (hgγ i) hζ
  · obtain ⟨A, hA, hAγ⟩ : ∃ A : Fin r → singularChain (LineCover p) 1,
        (∀ j, A j ∈ singularChainsIn (LineCover p) (height p ⁻¹' {c}) 1) ∧
        ∀ j, singularChainPush 1 (proj (isAddQuotientCoveringMap p)) (A j) = γ c j := by
      choose A hA hAγ using fun j => exists_level_lift (hγ c hc j).1
      exact ⟨A, hA, hAγ⟩
    rw [← cupPairing_bandCochain hO hab hξ hφ hK hKS hφK hB.2 hBK
      (fun τ hτ => transfer_proj_eq hab hKS hφK hτ) hz,
      hread _ (bandCochain_mem_cocyclesOn hab hξ)]
    refine congrArg (k * ·) (Finset.sum_congr rfl fun j _ => congrArg (w j * ·) ?_)
    rw [← hAγ j, linearCombination_bandCochain hab ξ (singularChainsIn_mono hKS 1 (hA j))]
    exact linearCombination_eq_of_level hπ hcyl hc hδ (hA j) (hAγ j) (hg j) (hgγ j) hξ

end MixedLemmas.HalfSolvable.LineCover
