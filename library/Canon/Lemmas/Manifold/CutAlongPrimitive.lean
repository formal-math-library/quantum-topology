/-
Primitives on the cut manifold and exactness on the manifold.
-/
import Canon.Lemmas.Manifold.CutAlongExact
import Canon.Lemmas.Manifold.CutAlongIntegral
import Canon.Lemmas.Manifold.CutAlongBoundary
import Canon.Lemmas.Manifold.LocalCohomology.PoincareLefschetz

/-!
# Primitives on the cut manifold

Let `η` be a closed form on a compact oriented manifold `M`, tangentially zero on a part `R₁` of
the boundary, and let its pull-back to the manifold cut along a closed hypersurface `Y` be the
differential of a form which is tangentially zero over `R₁` and has the same restriction to the
two copies of `Y`.  Then `η` is exact relative to `R₁`: after subtraction of the differential of
an extension of the common restriction its periods vanish by Stokes' theorem on the cut manifold,
so Poincaré-Lefschetz duality applies.  This is exactness at the end of the sequence of a gluing.

## Main results

* `Manifold.IsCutAlong.exists_interior_extension`: extension of a form from the hypersurface.
* `Manifold.IsCutAlong.mem_coboundariesOn_of_pullback_eq_extDeriv`: exactness.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.IsCutAlong

open LocalCohomology

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
  [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y] [T2Space Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] [CompactSpace M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (k + 1)) M']
  [IsManifold (𝓡∂ (k + 1)) ∞ M'] [CompactSpace M'] [T2Space M']
  {e : Y → M} {π : M' → M} {jp jm : Y → M'} {q : ℕ}

open Classical in
omit [IsManifold (𝓡∂ (k + 1)) ∞ M'] [CompactSpace M'] [T2Space M'] in
/-- A smooth form on the hypersurface is the restriction of a smooth form on the manifold which
vanishes near the boundary. -/
theorem exists_interior_extension [Nonempty Y]
    (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    {s : (y : Y) → TangentSpace (𝓡 k) y [⋀^Fin q]→L[ℝ] ℝ} (hs : IsSmoothForm (𝓡 k) s) :
    ∃ ν : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (k + 1)) ν ∧
      (∀ x ∈ (𝓡∂ (k + 1)).boundary M, ∀ᶠ y in 𝓝 x, ν y = 0) ∧
      pullback (𝓡 k) (𝓡∂ (k + 1)) e ν = s := by
  obtain ⟨-, ⟨he, hemb, hde, heint⟩, -, -, -, -, -, -⟩ := h
  obtain ⟨U, p, hU, heU, hp, hpe⟩ :=
    exists_retraction_of_injective_immersion he hemb.injective hde
  set W : Set M := U ∩ (𝓡∂ (k + 1)).interior M
  have hW : IsOpen W := hU.inter (ModelWithCorners.isOpen_interior (n := ∞) (by simp))
  have heW : range e ⊆ W := fun x hx => ⟨heU hx, heint hx⟩
  have : LocallyCompactSpace (EuclideanHalfSpace (k + 1)) := (𝓡∂ (k + 1)).locallyCompactSpace
  have := Manifold.metrizableSpace (𝓡∂ (k + 1)) M
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    (𝓡∂ (k + 1)) hW.isClosed_compl (isCompact_range he.continuous).isClosed
    (disjoint_left.2 fun x hx hx' => hx (heW hx'))
  set ν : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ :=
    fun x => if x ∈ W then f x • pullback (𝓡∂ (k + 1)) (𝓡 k) p s x else 0
  have hpd : ∀ x ∈ W, ContMDiffAt (𝓡∂ (k + 1)) (𝓡 k) ∞ p x := fun x hx =>
    hp.contMDiffAt (hU.mem_nhds hx.1)
  have hνmem : ν ∈ smoothFormsOn (fun _ _ => ⊤) (univ : Set M) q := by
    convert indicator_fun_smul_mem (V := univ) hW f.contMDiff
      (P := fun _ _ => ⊤) (fun x hx => ⟨contDiffWithinAt_formInChart_pullback
        (eventually_of_mem (hW.mem_nhds hx) hpd) (hs.contDiffWithinAt _), trivial⟩)
      (fun x _ => by
        by_cases hx : x ∈ W
        · exact Or.inr hx
        · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf0 hx)) using 4
  refine ⟨ν, isSmoothForm_of_forall_contDiffWithinAt fun x => (hνmem x trivial).1,
    fun x hx => ?_, ?_⟩
  · have hxW : x ∈ Wᶜ := fun hc =>
      ((𝓡∂ (k + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hc.2 hx
    filter_upwards [isOpen_interior.mem_nhds (subset_interior_iff_mem_nhdsSet.2 hf0 hxW)] with y hy
    show (if y ∈ W then f y • _ else 0) = 0
    have hy0 : f y = 0 := interior_subset (s := {z | f z = 0}) hy
    split_ifs
    · rw [hy0, zero_smul]
    · rfl
  · funext y
    ext v
    have hy : e y ∈ W := heW ⟨y, rfl⟩
    have h1 : f (e y) = 1 :=
      interior_subset (s := {z | f z = 1}) (subset_interior_iff_mem_nhdsSet.2 hf1 ⟨y, rfl⟩)
    have hνy : ν (e y) = pullback (𝓡∂ (k + 1)) (𝓡 k) p s (e y) := by
      show (if e y ∈ W then f (e y) • _ else 0) = _
      rw [if_pos hy, h1, one_smul]
    rw [pullback_apply, hνy, ← pullback_apply (I := 𝓡 k) (I' := 𝓡∂ (k + 1)),
      ← pullback_comp_apply ((hpd _ hy).mdifferentiableAt (by simp))
        ((he y).mdifferentiableAt (by simp))]
    rw [show p ∘ e = id from funext hpe, pullback_id]

variable {o' : Orientation (𝓡∂ (k + 1)) M'} {o : Orientation (𝓡∂ (k + 1)) M} {R₁ R₂ : Set M}

/-- **Exactness at the end of the sequence of a gluing.**  A closed form relative to `R₁` whose
pull-back to the cut manifold has a primitive tangentially zero over `R₁`, with the same
restriction to the two copies, is exact relative to `R₁`. -/
theorem mem_coboundariesOn_of_pullback_eq_extDeriv [Nonempty Y]
    (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    (hpres : ∀ x ∈ (𝓡∂ (k + 1)).interior M', o'.PreservesAt o π x)
    (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hd : Disjoint R₁ R₂)
    (hb : (𝓡∂ (k + 1)).boundary M = R₁ ∪ R₂) (hq : q ≤ k)
    {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ (q + 1))
    {ν' : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hν' : ν' ∈ smoothFormsOn (I := 𝓡∂ (k + 1)) (tangentialZero (π ⁻¹' R₁)) univ q)
    (hdν' : Manifold.extDeriv (𝓡∂ (k + 1)) ν' = pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π η)
    (heq : pullback (𝓡 k) (𝓡∂ (k + 1)) jp ν' = pullback (𝓡 k) (𝓡∂ (k + 1)) jm ν') :
    η ∈ coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ (q + 1) := by
  obtain ⟨-, -, ⟨hjp, -, hjpd⟩, ⟨hjm, -, hjmd⟩, -, ⟨hπ, -, -, -⟩,
    ⟨hpp, hpm, -, -⟩, hbd⟩ := id h
  have hν's : IsSmoothForm (𝓡∂ (k + 1)) ν' :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hν' x trivial).1
  obtain ⟨ν₀, hν₀, hν₀b, hν₀e⟩ := h.exists_interior_extension (hν's.pullback hjp)
  have hRb : R₁ ⊆ (𝓡∂ (k + 1)).boundary M := hb ▸ subset_union_left
  -- the extension and its differential are tangentially zero on the boundary
  have hν₀mem : ν₀ ∈ smoothFormsOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ q := fun x _ =>
    ⟨hν₀.contDiffWithinAt x, fun hx v _ => by rw [(hν₀b x (hRb hx)).self_of_nhds]; rfl⟩
  have hdν₀ : Manifold.extDeriv (𝓡∂ (k + 1)) ν₀ ∈
      cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ (q + 1) :=
    ⟨fun x _ => ⟨hν₀.extDeriv.contDiffWithinAt x, fun hx v _ => by
      rw [extDeriv_congr_of_eventuallyEq (hν₀b x (hRb hx))]
      exact DFunLike.congr_fun (extDeriv_zero_apply x) v⟩,
      fun x _ => congrFun (extDeriv_extDeriv hν₀) x⟩
  have hcob : Manifold.extDeriv (𝓡∂ (k + 1)) ν₀ ∈
      coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ (q + 1) :=
    ⟨ν₀, hν₀mem, fun x _ => rfl⟩
  set η₁ := η - Manifold.extDeriv (𝓡∂ (k + 1)) ν₀
  have hη₁ : η₁ ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ (q + 1) :=
    Submodule.sub_mem _ hη hdν₀
  suffices hmem : η₁ ∈ coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ (q + 1) by
    simpa [η₁] using Submodule.add_mem _ hmem hcob
  -- the primitive vanishing on both copies
  set ν₁ := ν' - pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π ν₀
  have hneg : ∀ (j : Y → M'),
      pullback (𝓡 k) (𝓡∂ (k + 1)) j ν₁ = pullback (𝓡 k) (𝓡∂ (k + 1)) j ν' -
        pullback (𝓡 k) (𝓡∂ (k + 1)) j (pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π ν₀) := fun j => by
    funext y
    ext v
    rfl
  have hcopy : ∀ j : Y → M', ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j → π ∘ j = e →
      pullback (𝓡 k) (𝓡∂ (k + 1)) j ν' = pullback (𝓡 k) (𝓡∂ (k + 1)) jp ν' →
      pullback (𝓡 k) (𝓡∂ (k + 1)) j ν₁ = 0 := fun j hj hπj hs => by
    rw [hneg, ← pullback_comp (hπ.mdifferentiable (by simp)) (hj.mdifferentiable (by simp)), hπj,
      hν₀e, hs, sub_self]
  have hν₁0 : ν₁ ∈ smoothFormsOn (I := 𝓡∂ (k + 1))
      (tangentialZero (π ⁻¹' R₁ ∪ (range jp ∪ range jm))) univ q := by
    intro x _
    refine ⟨(hν's.contDiffWithinAt x).sub ((hν₀.pullback hπ).contDiffWithinAt x), ?_⟩
    rintro (hx | ⟨y, rfl⟩ | ⟨y, rfl⟩) v hv
    · show ν' x v - pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π ν₀ x v = 0
      have h0 : pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π ν₀ x v = 0 := by
        refine (pullback_apply (I := 𝓡∂ (k + 1)) (I' := 𝓡∂ (k + 1)) π ν₀ x v).trans ?_
        rw [(hν₀b (π x) (hRb hx)).self_of_nhds]
        rfl
      rw [h0, (hν' x trivial).2 hx v hv]
      exact sub_zero _
    · exact (pullback_eq_zero_iff ((hjp y).mdifferentiableAt (by simp))
        (show jp y ∈ (𝓡∂ (k + 1)).boundary M' from hbd ▸ Or.inr (Or.inl ⟨y, rfl⟩)) (hjpd y) ν₁).1
        (congrFun (hcopy jp hjp hpp rfl) y) v hv
    · exact (pullback_eq_zero_iff ((hjm y).mdifferentiableAt (by simp))
        (show jm y ∈ (𝓡∂ (k + 1)).boundary M' from hbd ▸ Or.inr (Or.inr ⟨y, rfl⟩)) (hjmd y) ν₁).1
        (congrFun (hcopy jm hjm hpm heq.symm) y) v hv
  have hdν₁ : Manifold.extDeriv (𝓡∂ (k + 1)) ν₁ =
      pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π η₁ := by
    funext x
    rw [extDeriv_sub_apply (P := fun _ _ => ⊤) (U := univ)
      (fun y _ => ⟨hν's.contDiffWithinAt y, trivial⟩)
      (fun y _ => ⟨(hν₀.pullback hπ).contDiffWithinAt y, trivial⟩) (mem_univ x), hdν',
      extDeriv_pullback hν₀ hπ]
    ext v
    rfl
  obtain ⟨r, rfl⟩ : ∃ r, k = q + r := ⟨k - q, by omega⟩
  refine mem_coboundariesOn_of_pairing_eq_zero_relative (o := o) (q := r) (R₂ := R₂) hR₁ hR₂ hd hb
    (by omega) hη₁ fun θ hθ => ?_
  have hθs : IsSmoothForm (𝓡∂ (q + r + 1)) θ :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ.1 x trivial).1
  have hπθ : pullback (𝓡∂ (q + r + 1)) (𝓡∂ (q + r + 1)) π θ ∈
      compactFormsIn (I := 𝓡∂ (q + r + 1)) (fun _ _ => ⊤) (univ : Set M') r :=
    ⟨fun x _ => ⟨(hθs.pullback hπ).contDiffWithinAt x, trivial⟩, univ, isCompact_univ,
      subset_rfl, fun x hx => absurd (mem_univ x) hx⟩
  have hη₁s : IsSmoothForm (𝓡∂ (q + r + 1)) η₁ :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hη₁.1 x trivial).1
  -- Stokes on the cut manifold
  have hst : IsStokesPair (I := 𝓡∂ (q + r + 1))
      (tangentialZero (π ⁻¹' R₁ ∪ (range jp ∪ range jm))) (tangentialZero (π ⁻¹' R₂)) o' := by
    refine isStokesPair_tangentialZero o' (fun x hx => ?_)
    rw [hbd] at hx
    rcases hx with hx | hx
    · rcases hb.subset hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
    · exact Or.inl (Or.inr hx)
  have hθ' : pullback (𝓡∂ (q + r + 1)) (𝓡∂ (q + r + 1)) π θ ∈
      compactFormsIn (I := 𝓡∂ (q + r + 1)) (tangentialZero (π ⁻¹' R₂)) (univ : Set M') r := by
    refine ⟨fun x _ => ⟨(hπθ.1 x trivial).1, fun hx v hv => ?_⟩, hπθ.2⟩
    refine (pullback_apply (I := 𝓡∂ (q + r + 1)) (I' := 𝓡∂ (q + r + 1)) π θ x v).trans ?_
    refine (hθ.1 (π x) trivial).2 hx _ fun i => ?_
    exact h.mfderiv_apply_zero (hb ▸ Or.inr hx) (hv i)
  have hkey := pairing_extDeriv_left hst (p := q) (q := r)
    (by rw [finrank_euclideanSpace_fin]) isOpen_univ hν₁0 hθ'
  rw [hdν₁, extDeriv_pullback hθs hπ, show Manifold.extDeriv (𝓡∂ (q + r + 1)) θ = 0 from
    funext fun x => hθ.2 x trivial, pullback_zero] at hkey
  rw [pairing, ← h.integral_pullback hpres (WedgeAlgebra.isSmoothForm_wedgeForms hη₁s hθs),
    WedgeAlgebra.pullback_wedgeForms, ← pairing, hkey,
    ← zero_smul ℝ (0 : (x : M') → TangentSpace (𝓡∂ (q + r + 1)) x [⋀^Fin (r + 1)]→L[ℝ] ℝ),
    pairing_smul_right o' (by rw [finrank_euclideanSpace_fin]; omega), zero_smul, mul_zero,
    neg_zero]

end Manifold.IsCutAlong
