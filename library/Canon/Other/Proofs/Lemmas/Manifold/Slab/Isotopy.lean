import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Ambient isotopies supported in an embedded slab

An isotopy of an open subspace with compact support is an isotopy of the whole space. So where
`ℂ × ℝ` is an open subspace, sets of the middle plane which differ by a homeomorphism of the plane
supported in a disc are ambient isotopic, by the Alexander trick damped along the line.

## Main results

* `Canon.exists_isotopic_of_supported`, `Canon.areAmbientIsotopic_of_supported`
* `Canon.areAmbientIsotopic_image_slab`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

/-- A family of homeomorphisms of an open subspace, beginning with the identity and fixing the
points outside a compact set, extends by the identity to an isotopy of the space. -/
theorem exists_isotopic_of_supported {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {j : X → Y} (hj : IsOpenEmbedding j) (F : I × X ≃ₜ I × X)
    (hfst : ∀ p, (F p).1 = p.1) (h0 : ∀ x, F (0, x) = (0, x)) {K : Set X} (hK : IsCompact K)
    (hfix : ∀ t, ∀ x ∉ K, F (t, x) = (t, x)) :
    ∃ h : Y ≃ₜ Y, AreIsotopic (Homeomorph.refl Y) h ∧ (∀ x, h (j x) = j (F (1, x)).2) ∧
      ∀ y ∉ j '' K, h y = y := by
  obtain ⟨ψ, hψ, hψK⟩ := exists_homeomorph_extend (IsOpenEmbedding.id.prodMap hj) F
    (isCompact_univ.prod hK) (fun p hp => hfix p.1 p.2 fun h => hp ⟨mem_univ _, h⟩)
  have hψfst : ∀ p, (ψ p).1 = p.1 := fun p => by
    by_cases hp : p.2 ∈ j '' K
    · obtain ⟨x, -, hx⟩ := hp
      have := hψ (p.1, x)
      simp only [Prod.map_apply, id_eq, hx] at this
      rw [this]
      exact hfst _
    · rw [hψK]
      rintro ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
      exact hp ⟨x, hx, rfl⟩
  have hψfst' : ∀ p, (ψ.symm p).1 = p.1 := fun p => by
    rw [← hψfst (ψ.symm p), ψ.apply_symm_apply]
  let h : Y ≃ₜ Y :=
    { toFun := fun y => (ψ (1, y)).2
      invFun := fun y => (ψ.symm (1, y)).2
      left_inv := fun y => by
        show (ψ.symm (1, (ψ (1, y)).2)).2 = y
        rw [show ((1 : I), (ψ (1, y)).2) = ψ (1, y) from Prod.ext (hψfst (1, y)).symm rfl,
          ψ.symm_apply_apply]
      right_inv := fun y => by
        show (ψ (1, (ψ.symm (1, y)).2)).2 = y
        rw [show ((1 : I), (ψ.symm (1, y)).2) = ψ.symm (1, y) from Prod.ext
          (hψfst' (1, y)).symm rfl,
          ψ.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨h, ⟨ψ, hψfst, fun y => ?_, fun y => Prod.ext (hψfst _) rfl⟩, fun x => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ range j
    · obtain ⟨x, rfl⟩ := hy
      have := hψ (0, x)
      simp only [Prod.map_apply, id_eq, h0] at this
      exact this
    · refine hψK _ ?_
      rintro ⟨⟨t, x⟩, -, hx⟩
      exact hy ⟨x, congrArg Prod.snd hx⟩
  · have := hψ (1, x)
    simp only [Prod.map_apply, id_eq] at this
    exact congrArg Prod.snd this
  · refine congrArg Prod.snd (hψK (1, y) ?_)
    rintro ⟨⟨t, x⟩, ⟨-, hx⟩, hxy⟩
    exact hy ⟨x, hx, congrArg Prod.snd hxy⟩

/-- A family of homeomorphisms of an open subspace, beginning with the identity and fixing the
points outside a compact set, carries its sets to sets ambient isotopic to them. -/
theorem areAmbientIsotopic_of_supported {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {j : X → Y} (hj : IsOpenEmbedding j) (F : I × X ≃ₜ I × X)
    (hfst : ∀ p, (F p).1 = p.1) (h0 : ∀ x, F (0, x) = (0, x)) {K : Set X} (hK : IsCompact K)
    (hfix : ∀ t, ∀ x ∉ K, F (t, x) = (t, x)) (A : Set X) :
    AreAmbientIsotopic (j '' A) (j '' ((fun x => (F (1, x)).2) '' A)) := by
  obtain ⟨h, hiso, hj', -⟩ := exists_isotopic_of_supported hj F hfst h0 hK hfix
  refine ⟨h, hiso, ?_⟩
  rw [image_image, image_image]
  exact image_congr fun x _ => hj' x

/-- In an open copy of `ℂ × ℝ` the sets of the middle plane which differ by a homeomorphism of the
plane supported in a disc are ambient isotopic. -/
theorem areAmbientIsotopic_image_slab {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {d : ℂ × ℝ → Y} (hd : IsOpenEmbedding d) (h : ℂ ≃ₜ ℂ) {R : ℝ} (hR : 0 < R)
    (hout : ∀ x, R ≤ ‖x‖ → h x = x) (A : Set ℂ) :
    AreAmbientIsotopic ((fun z => d (z, 0)) '' A) ((fun z => d (z, 0)) '' (h '' A)) := by
  let S : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero R hR.ne'
  let g : ℂ ≃ₜ ℂ := S.trans (h.trans S.symm)
  have hg : ∀ x, g x = R⁻¹ • h (R • x) := fun x => rfl
  have hgout : ∀ x, 1 ≤ ‖x‖ → g x = x := fun x hx => by
    rw [hg, hout _ (by rw [norm_smul, Real.norm_of_nonneg hR.le]; nlinarith),
      inv_smul_smul₀ hR.ne']
  obtain ⟨H, hHc, hHb, hH0, hH1, hHout⟩ := exists_alexander g hgout
  let s : I × ℂ × ℝ → I := fun p => projIcc 0 1 zero_le_one ((p.1 : ℝ) * (1 - |p.2.2|))
  have hsc : Continuous s := continuous_projIcc.comp (by fun_prop)
  let f : I × ℂ × ℝ → I × ℂ × ℝ := fun p => (p.1, R • H (s p) (R⁻¹ • p.2.1), p.2.2)
  have hs : ∀ p q : I × ℂ × ℝ, p.1 = q.1 → p.2.2 = q.2.2 → s p = s q := fun p q h₁ h₂ => by
    simp only [s, h₁, h₂]
  have hfb : Bijective f := by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · simp only [f, Prod.ext_iff] at e
      obtain ⟨h₁, h₂, h₃⟩ := e
      rw [hs p q h₁ h₃] at h₂
      exact Prod.ext h₁ (Prod.ext (smul_right_injective _ (inv_ne_zero hR.ne')
        ((hHb _).1 (smul_right_injective _ hR.ne' h₂))) h₃)
    · obtain ⟨x, hx⟩ := (hHb (s q)).2 (R⁻¹ • q.2.1)
      refine ⟨(q.1, R • x, q.2.2), ?_⟩
      simp only [f, inv_smul_smul₀ hR.ne', hs (q.1, R • x, q.2.2) q rfl rfl, hx,
        smul_inv_smul₀ hR.ne']
  let K : Set (ℂ × ℝ) := closedBall 0 R ×ˢ Icc (-1) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hfix : ∀ p : I × ℂ × ℝ, p.2 ∉ K → f p = p := fun p hp => by
    obtain ⟨t, z, u⟩ := p
    by_cases hz : R ≤ ‖z‖
    · simp only [f]
      rw [hHout _ _ (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul,
          le_div_iff₀ hR, one_mul]
        exact hz), smul_inv_smul₀ hR.ne']
    · have hu : 1 < |u| := by
        by_contra! hu
        exact hp ⟨mem_closedBall_zero_iff.2 (le_of_not_ge hz), abs_le.1 hu⟩
      have : s (t, z, u) = 0 := projIcc_of_le_left _ (by
        nlinarith [t.2.1])
      simp only [f, this, hH0, smul_inv_smul₀ hR.ne']
  have hK' : IsCompact ((univ : Set I) ×ˢ K) := isCompact_univ.prod hK
  have hfc : Continuous f := continuous_fst.prodMk
    (((hHc.comp (hsc.prodMk (by fun_prop))).const_smul R).prodMk (by fun_prop))
  have hfi : Continuous (Equiv.ofBijective f hfb).symm := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    rw [← Equiv.image_eq_preimage_symm]
    have hsplit : f '' C = f '' (C ∩ (univ ×ˢ K)) ∪ (C \ (univ : Set I) ×ˢ interior K) := by
      refine Subset.antisymm ?_ (union_subset (image_mono inter_subset_left) ?_)
      · rintro _ ⟨p, hp, rfl⟩
        by_cases hpK : p.2 ∈ K
        · exact Or.inl ⟨p, ⟨hp, mem_univ _, hpK⟩, rfl⟩
        · exact Or.inr ⟨(hfix p hpK).symm ▸ hp, fun h => hpK (interior_subset ((hfix p hpK) ▸ h.2))⟩
      · rintro p ⟨hp, hpK⟩
        refine ⟨p, hp, ?_⟩
        by_cases h : p.2 ∈ K
        · have hcl : IsClosed {q : I × ℂ × ℝ | f q = q} := isClosed_eq hfc continuous_id
          have hsub : closure ((univ : Set I) ×ˢ Kᶜ) ⊆ {q | f q = q} :=
            closure_minimal (fun q hq => hfix q hq.2) hcl
          refine hsub ?_
          rw [closure_prod_eq, closure_univ, closure_compl]
          exact ⟨mem_univ _, fun h' => hpK ⟨mem_univ _, h'⟩⟩
        · exact hfix p h
    change IsClosed (f '' C)
    rw [hsplit]
    exact ((hK'.inter_left hC).image hfc).isClosed.union
      (hC.sdiff (isOpen_univ.prod isOpen_interior))
  let F : I × ℂ × ℝ ≃ₜ I × ℂ × ℝ := ⟨Equiv.ofBijective f hfb, hfc, hfi⟩
  have hF1 : ∀ z : ℂ, F (1, z, 0) = (1, h z, 0) := fun z => by
    show f (1, z, 0) = _
    have : s (1, z, 0) = 1 := by simp [s]
    simp only [f, this, hH1, hg, smul_inv_smul₀ hR.ne']
  have := areAmbientIsotopic_of_supported hd F (fun p => rfl) (fun x => by
    show f (0, x) = _
    have : s (0, x) = 0 := by simp [s]
    simp only [f, this, hH0, smul_inv_smul₀ hR.ne']) hK (fun t x hx => hfix (t, x) hx)
    ((fun z => (z, 0)) '' A)
  simpa [image_image, hF1] using this

end Canon
