import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions with prescribed values along arcs

Values given along finitely many disjoint embedded arcs, smooth in the parameter and zero outside
compact parts inside an open set, are those of a smooth function with compact support in the set.

## Main results

* `Canon.exists_contDiff_extension_arcs`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Values along disjoint embedded arcs, zero outside compact parts `K i` inside the open set `O`,
extend to a smooth function with compact support in `O`. -/
theorem exists_contDiff_extension_arcs {ι : Type*} [Finite ι] {γ : ι → ℝ → F}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ i) t ≠ 0)
    (hinj : InjOn (fun p : ι × ℝ ↦ γ p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ) 1}) {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {K : ι → Set ℝ} (hK : ∀ i, IsCompact (K i))
    (hKI : ∀ i, K i ⊆ Ioo 0 1) (hf0 : ∀ i, ∀ t ∉ K i, f i t = 0) {O : Set F} (hO : IsOpen O)
    (hKO : ∀ i, γ i '' K i ⊆ O) :
    ∃ h : F → ℝ, ContDiff ℝ ∞ h ∧ (∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ x ∉ C, h x = 0) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, h (γ i t) = f i t := by
  set S : Set F := ⋃ i, γ i '' K i
  have hS : IsCompact S := isCompact_iUnion fun i ↦ (hK i).image (hγ i).continuous
  obtain ⟨C, hC, hSC, hCO⟩ := exists_compact_between hS hO (iUnion_subset hKO)
  obtain ⟨h, hh⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, F)
    (t := fun x : F ↦ {v : ℝ | (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, γ i s = x → v = f i s) ∧
      (x ∉ C → v = 0)})
    (fun x v hv w hw a b _ _ hab ↦ ⟨fun i s hs e ↦ by
        rw [hv.1 i s hs e, hw.1 i s hs e, ← add_smul, hab, one_smul], fun hx ↦ by
        rw [hv.2 hx, hw.2 hx, smul_zero, smul_zero, add_zero]⟩)
    (fun x ↦ by
      by_cases hx : x ∈ S
      swap
      · refine ⟨Sᶜ, hS.isClosed.isOpen_compl.mem_nhds hx, fun _ ↦ 0, contMDiffOn_const,
          fun y hy ↦ ⟨fun i s _ e ↦ (hf0 i s fun hs ↦ hy ?_).symm, fun _ ↦ rfl⟩⟩
        exact mem_iUnion.2 ⟨i, s, hs, e⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hKI i ht)
      -- a smooth left inverse of the arc near the point
      obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) (hd i t htI)
      set g : ℝ → ℝ := fun s ↦ ℓ (γ i s) with hg
      have hgs : ContDiff ℝ ∞ g := ℓ.contDiff.comp (hγ i)
      have hd1 : HasFDerivAt g
          ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t := by
        have := (ℓ.hasFDerivAt.comp_hasDerivAt t
          ((hγ i).differentiable (by simp) t).hasDerivAt).hasFDerivAt
        rw [hℓ] at this
        exact this.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
      set e := hgs.contDiffAt.toOpenPartialHomeomorph g hd1 (by simp) with he
      have hte : t ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ hd1 (by simp)
      set W : Set ℝ := e.target ∩ e.symm ⁻¹' {s | deriv g s ≠ 0}
      have hWo : IsOpen W := e.isOpen_inter_preimage_symm
        (isOpen_ne.preimage (hgs.continuous_deriv (by simp)))
      have hgt : deriv g t ≠ 0 := by
        rw [hd1.hasDerivAt.deriv]; simp
      have hWt : g t ∈ W := ⟨e.map_source hte, by
        show deriv g (e.symm (e t)) ≠ 0
        rw [e.left_inv hte]
        exact hgt⟩
      have hWs : ContDiffOn ℝ ∞ e.symm W := fun y hy ↦
        (e.contDiffAt_symm_deriv hy.2 hy.1 (hgs.differentiable (by simp) _).hasDerivAt
          hgs.contDiffAt).contDiffWithinAt
      -- the other parts of the arcs are away from the point
      set R : Set F := (⋃ j ∈ ({i}ᶜ : Set ι), γ j '' Icc 0 1) ∪ γ i '' (Icc 0 1 \ e.source)
      have hR : IsClosed R := ((toFinite _).isClosed_biUnion fun j _ ↦
        (isCompact_Icc.image (hγ j).continuous).isClosed).union
          ((isCompact_Icc.diff e.open_source).image (hγ i).continuous).isClosed
      have htR : γ i t ∉ R := by
        rintro (h | ⟨s, ⟨hs, hse⟩, hst⟩)
        · obtain ⟨j, hj, s, hs, hst⟩ := mem_iUnion₂.1 h
          exact hj (congrArg Prod.fst (hinj (x₁ := (j, s)) hs (x₂ := (i, t)) htI hst))
        · have : s = t := congrArg Prod.snd (hinj (x₁ := (i, s)) hs (x₂ := (i, t)) htI hst)
          exact hse (this.symm ▸ hte)
      refine ⟨Rᶜ ∩ interior C ∩ ℓ ⁻¹' W, ((hR.isOpen_compl.inter isOpen_interior).inter
        (hWo.preimage ℓ.continuous)).mem_nhds
        ⟨⟨htR, hSC (mem_iUnion.2 ⟨i, t, ht, rfl⟩)⟩, ?_⟩,
        fun y ↦ f i (e.symm (ℓ y)), ?_, fun y hy ↦ ⟨fun j s hs hjs ↦ ?_,
          fun hyC ↦ absurd (interior_subset hy.1.2) hyC⟩⟩
      · exact hWt
      · exact contMDiffOn_iff_contDiffOn.2 (((hf i).comp_contDiffOn hWs).comp
          ℓ.contDiff.contDiffOn fun y hy ↦ hy.2)
      · have hji : j = i := by
          by_contra hji
          exact hy.1.1 (Or.inl (mem_iUnion₂.2 ⟨j, hji, s, hs, hjs⟩))
        subst hji
        have hse : s ∈ e.source := by
          by_contra hse
          exact hy.1.1 (Or.inr ⟨s, ⟨hs, hse⟩, hjs⟩)
        have : ℓ y = e s := by rw [← hjs]; rfl
        show f j (e.symm (ℓ y)) = f j s
        rw [this, e.left_inv hse])
  exact ⟨h, h.contMDiff.contDiff, ⟨C, hC, hCO, fun x ↦ (hh x).2⟩,
    fun i t ht ↦ (hh (γ i t)).1 i t ht rfl⟩

end Canon

end
