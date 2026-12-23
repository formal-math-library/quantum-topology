/-
Exactness of the sequence of a gluing at the level of forms.
-/
import Canon.Lemmas.Manifold.CutAlongGluing
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.LocalCohomology.GluedPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.LocallyEqual
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The middle of the sequence of a gluing

Let `M'` be a compact manifold `M` cut along a closed hypersurface `Y`, and `P` a clopen part of
`M'` which contains the copy `jp` and misses the copy `jm`: the first piece of a gluing.  If a form
on `M` pulls back to an exact form on `P`, subtracting the differential of a form on `M'` with the
same restriction to the two copies leaves a form which vanishes on `P` and restricts to zero on
both copies.  With gluing of closed forms this is exactness at
the middle of `H(M₂, Σ) → H(M) → H(M₁)`.

## Main results

* `Manifold.IsCutAlong.exists_extension`: a form on the hypersurface extends to the cut manifold.
* `Manifold.IsCutAlong.exists_sub_extDeriv_eq_zero`: exactness at the middle.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

namespace IsCutAlong

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
  [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y] [T2Space Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] [CompactSpace M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (k + 1)) M']
  [IsManifold (𝓡∂ (k + 1)) ∞ M'] [CompactSpace M'] [T2Space M']
  {e : Y → M} {π : M' → M} {jp jm : Y → M'} {q : ℕ}

open Classical in
/-- **Extension from the hypersurface.**  A smooth form on the hypersurface is the restriction
to both copies of a smooth form on the cut manifold which vanishes outside a prescribed open set
around them. -/
theorem exists_extension [Nonempty Y]
    (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    {s : (y : Y) → TangentSpace (𝓡 k) y [⋀^Fin q]→L[ℝ] ℝ} (hs : IsSmoothForm (𝓡 k) s)
    {W : Set M'} (hW : IsOpen W) (hRW : range jp ∪ range jm ⊆ W) :
    ∃ ν : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (k + 1)) ν ∧ (∀ x ∉ W, ν x = 0) ∧
      pullback (𝓡 k) (𝓡∂ (k + 1)) jp ν = s ∧ pullback (𝓡 k) (𝓡∂ (k + 1)) jm ν = s := by
  obtain ⟨U, p, A, r, hU, -, hp, hpe, hA, hRA, hAW, hAU, -, -, -⟩ := h.exists_retraction hW hRW
  obtain ⟨hRc, -, -⟩ := h.copies_clopen
  obtain ⟨-, -, ⟨hjp, -, -⟩, ⟨hjm, -, -⟩, -, ⟨hπ, -, -, -⟩, ⟨hpp, hpm, -, -⟩, -⟩ := h
  have : LocallyCompactSpace (EuclideanHalfSpace (k + 1)) := (𝓡∂ (k + 1)).locallyCompactSpace
  have := Manifold.metrizableSpace (𝓡∂ (k + 1)) M'
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    (𝓡∂ (k + 1)) hA.isClosed_compl hRc (disjoint_left.2 fun x hx hx' => hx (hRA hx'))
  set g : M' → Y := p ∘ π
  have hg : ∀ x ∈ A, ContMDiffAt (𝓡∂ (k + 1)) (𝓡 k) ∞ g x := fun x hx =>
    (hp.contMDiffAt (hU.mem_nhds (hAU hx))).comp x (hπ x)
  set ν : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ :=
    fun x => if x ∈ A then f x • pullback (𝓡∂ (k + 1)) (𝓡 k) g s x else 0
  have hνmem : ν ∈ LocalCohomology.smoothFormsOn (fun _ _ => ⊤) (univ : Set M') q :=
    LocalCohomology.indicator_fun_smul_mem hA f.contMDiff
      (fun x hx => ⟨contDiffWithinAt_formInChart_pullback
        (eventually_of_mem (hA.mem_nhds hx) hg) (hs.contDiffWithinAt _), trivial⟩)
      fun x _ => by
        by_cases hx : x ∈ A
        · exact Or.inr hx
        · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf0 hx)
  have hres : ∀ j : Y → M', ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j → π ∘ j = e →
      range j ⊆ range jp ∪ range jm → pullback (𝓡 k) (𝓡∂ (k + 1)) j ν = s := by
    intro j hj hπj hjR
    funext y
    ext v
    have hyA : j y ∈ A := hRA (hjR ⟨y, rfl⟩)
    have h1 : f (j y) = 1 :=
      interior_subset (s := {z | f z = 1}) (subset_interior_iff_mem_nhdsSet.2 hf1 (hjR ⟨y, rfl⟩))
    have hνy : ν (j y) = pullback (𝓡∂ (k + 1)) (𝓡 k) g s (j y) := by
      show (if j y ∈ A then f (j y) • _ else 0) = _
      rw [if_pos hyA, h1, one_smul]
    rw [pullback_apply, hνy, ← pullback_apply (I := 𝓡 k) (I' := 𝓡∂ (k + 1)),
      ← pullback_comp_apply ((hg _ hyA).mdifferentiableAt (by simp))
        ((hj y).mdifferentiableAt (by simp))]
    have hid : g ∘ j = id := funext fun y' => by
      show p (π (j y')) = y'
      rw [show π (j y') = e y' from congrFun hπj y', hpe]
    rw [hid, pullback_id]
  exact ⟨ν, isSmoothForm_of_forall_contDiffWithinAt fun x => (hνmem x trivial).1,
    fun x hx => if_neg fun hxA => hx (hAW hxA), hres jp hjp hpp subset_union_left,
    hres jm hjm hpm subset_union_right⟩

open Classical in
/-- **Exactness at the middle.**  If the pull-back of `θ` is `dν` on the clopen piece `P`, there
is a form `ν'` on the cut manifold, equal to `ν` on `P`, zero outside `P` and a prescribed open
set around the copies, with the same restriction to the two copies, such that `π^*θ - dν'`
vanishes on `P` and restricts to zero on both copies. -/
theorem exists_sub_extDeriv_eq_zero [Nonempty Y]
    (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm) {P : Set M'} (hP : IsClopen P)
    (hjP : range jp ⊆ P) (hjmP : Disjoint (range jm) P)
    {θ : (y : M) → TangentSpace (𝓡∂ (k + 1)) y [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {ν : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hν : IsSmoothForm (𝓡∂ (k + 1)) ν)
    (hνθ : ∀ x ∈ P, Manifold.extDeriv (𝓡∂ (k + 1)) ν x =
      pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ x)
    {W : Set M'} (hW : IsOpen W) (hRW : range jp ∪ range jm ⊆ W) :
    ∃ ν' : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (k + 1)) ν' ∧ (∀ x ∈ P, ν' x = ν x) ∧ (∀ x ∉ P, x ∉ W → ν' x = 0) ∧
      pullback (𝓡 k) (𝓡∂ (k + 1)) jp ν' = pullback (𝓡 k) (𝓡∂ (k + 1)) jm ν' ∧
      (∀ x ∈ P, (pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ -
        Manifold.extDeriv (𝓡∂ (k + 1)) ν') x = 0) ∧
      pullback (𝓡 k) (𝓡∂ (k + 1)) jp
          (pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ - Manifold.extDeriv (𝓡∂ (k + 1)) ν') = 0 ∧
      pullback (𝓡 k) (𝓡∂ (k + 1)) jm
          (pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ - Manifold.extDeriv (𝓡∂ (k + 1)) ν') = 0 := by
  obtain ⟨-, -, ⟨hjp, -, -⟩, ⟨hjm, -, -⟩, -, ⟨hπ, -, -, -⟩, ⟨hpp, hpm, -, -⟩, -⟩ := id h
  obtain ⟨μ, hμ, hμ0, hμp, hμm⟩ := h.exists_extension (hν.pullback hjp) hW hRW
  set ν' : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ :=
    fun x => if x ∈ P then ν x else μ x
  have hin : ∀ x ∈ P, ∀ᶠ y in 𝓝 x, ν' y = ν y := fun x hx =>
    eventually_of_mem (hP.isOpen.mem_nhds hx) fun y hy => if_pos hy
  have hout : ∀ x ∉ P, ∀ᶠ y in 𝓝 x, ν' y = μ y := fun x hx =>
    eventually_of_mem (hP.isClosed.isOpen_compl.mem_nhds hx) fun y hy => if_neg hy
  have hν' : IsSmoothForm (𝓡∂ (k + 1)) ν' := isSmoothForm_of_eventually_eq fun x => by
    by_cases hx : x ∈ P
    · exact ⟨ν, hν.contDiffWithinAt x, hin x hx⟩
    · exact ⟨μ, hμ.contDiffWithinAt x, hout x hx⟩
  have hres : pullback (𝓡 k) (𝓡∂ (k + 1)) jm ν' = pullback (𝓡 k) (𝓡∂ (k + 1)) jp ν := by
    rw [← hμm]
    funext y
    ext v
    rw [pullback_apply, pullback_apply]
    show (if jm y ∈ P then ν (jm y) else μ (jm y)) _ = _
    rw [if_neg (disjoint_left.1 hjmP ⟨y, rfl⟩)]
  have hresp : pullback (𝓡 k) (𝓡∂ (k + 1)) jp ν' = pullback (𝓡 k) (𝓡∂ (k + 1)) jp ν := by
    funext y
    ext v
    rw [pullback_apply, pullback_apply]
    show (if jp y ∈ P then ν (jp y) else μ (jp y)) _ = _
    rw [if_pos (hjP ⟨y, rfl⟩)]
  have hzero : ∀ x ∈ P, (pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ -
      Manifold.extDeriv (𝓡∂ (k + 1)) ν') x = 0 := fun x hx => by
    rw [Pi.sub_apply, extDeriv_congr_of_eventuallyEq (hin x hx), hνθ x hx, sub_self]
  have hp0 : pullback (𝓡 k) (𝓡∂ (k + 1)) jp
      (pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ - Manifold.extDeriv (𝓡∂ (k + 1)) ν') = 0 := by
    funext y
    ext v
    rw [pullback_apply, hzero _ (hjP ⟨y, rfl⟩)]
    rfl
  refine ⟨ν', hν', fun x hx => if_pos hx, fun x hx hxW => (if_neg hx).trans (hμ0 x hxW),
    hresp.trans hres.symm, hzero, hp0, ?_⟩
  -- both restrictions are `e^*θ` minus the differential of the common restriction
  have hj : ∀ j : Y → M', ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j → π ∘ j = e →
      pullback (𝓡 k) (𝓡∂ (k + 1)) j
          (pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ - Manifold.extDeriv (𝓡∂ (k + 1)) ν') =
        pullback (𝓡 k) (𝓡∂ (k + 1)) e θ -
          Manifold.extDeriv (𝓡 k) (pullback (𝓡 k) (𝓡∂ (k + 1)) j ν') := by
    intro j hjs hπj
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (Manifold.extDeriv (𝓡∂ (k + 1)) ν'), pullback_add,
      pullback_smul, neg_one_smul, ← sub_eq_add_neg, ← extDeriv_pullback hν' hjs,
      ← pullback_comp (hπ.mdifferentiable (by simp)) (hjs.mdifferentiable (by simp)), hπj]
  rw [hj jm hjm hpm, hres]
  rw [hj jp hjp hpp, hresp] at hp0
  exact hp0

end IsCutAlong

end Manifold
