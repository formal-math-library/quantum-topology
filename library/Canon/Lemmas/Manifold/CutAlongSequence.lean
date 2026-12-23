/-
The long exact sequence of a gluing, relative to a part of the boundary.
-/
import Canon.Lemmas.Manifold.CutAlongPrimitive

/-!
# The sequence of a gluing

Let `M'` be a compact oriented manifold `M` cut along a closed hypersurface `Y` into the piece
`P`, containing the copy `jp`, and its complement, containing the copy `jm`, and let `R₁` be a
part of the boundary of `M`.  Forms on the complement which vanish tangentially on `jm` glue with
zero on `P` to forms on `M`; together with restriction to `P` and the extension of restrictions
to `Y` this gives the long exact sequence
`H(M' ∖ P, R₁ ∪ Y) → H(M, R₁) → H(P, R₁) → H(M' ∖ P, R₁ ∪ Y)`.

## Main results

* `Manifold.IsCutAlong.exists_glue`: closed forms with equal restrictions glue.
* `Manifold.IsCutAlong.exists_glue_of_zero`: the same in degree zero.
* `Manifold.IsCutAlong.exists_connecting`: the connecting map.
* `Manifold.IsCutAlong.exists_closed_eq_zero_on_piece`: exactness at `H(M, R₁)`.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.IsCutAlong

open LocalCohomology

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
  [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] [CompactSpace M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (k + 1)) M']
  [IsManifold (𝓡∂ (k + 1)) ∞ M'] [CompactSpace M'] [T2Space M']
  {e : Y → M} {π : M' → M} {jp jm : Y → M'} {q : ℕ} {R₁ R₂ : Set M} {P : Set M'}

omit [IsManifold (𝓡 k) ∞ Y] [T2Space Y] [Nonempty Y] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M'] [CompactSpace M'] in
/-- The preimage of a clopen part of the boundary is a clopen part of the boundary. -/
theorem preimage_clopen (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    (hR₂ : IsClosed R₂) (hd : Disjoint R₁ R₂) (hb : (𝓡∂ (k + 1)).boundary M = R₁ ∪ R₂) :
    π ⁻¹' R₁ ⊆ (𝓡∂ (k + 1)).boundary M' ∧
      ∀ x ∈ π ⁻¹' R₁, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (k + 1)).boundary M' → y ∈ π ⁻¹' R₁ := by
  obtain ⟨-, -, ⟨hjp, -, -⟩, ⟨hjm, -, -⟩, -, ⟨hπ, -, -, -⟩, -, hbd⟩ := id h
  have hmem : ∀ x ∈ π ⁻¹' R₁, π x ∈ (𝓡∂ (k + 1)).boundary M := fun x hx => hb ▸ Or.inl hx
  refine ⟨fun x hx => hbd ▸ Or.inl (hmem x hx), fun x hx => ?_⟩
  have hcl : IsClosed (π ⁻¹' R₂ ∪ (range jp ∪ range jm)) :=
    (hR₂.preimage hπ.continuous).union ((isCompact_range hjp.continuous).isClosed.union
      (isCompact_range hjm.continuous).isClosed)
  filter_upwards [hcl.isOpen_compl.mem_nhds fun hc => hc.elim (disjoint_left.1 hd hx)
    (h.notMem_copies (hmem x hx))] with y hy hyb
  rcases (Set.ext_iff.1 hbd y).1 hyb with hy' | hy'
  · exact (hb.subset hy').resolve_right fun hc => hy (Or.inl hc)
  · exact absurd (Or.inr hy') hy

/-- **Gluing.**  A closed form of positive degree on the cut manifold, tangentially zero over
`R₁`, with the same restriction to the two copies, is the pull-back of a closed form relative to
`R₁` plus the differential of a form tangentially zero over `R₁` and on both copies. -/
theorem exists_glue (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hd : Disjoint R₁ R₂)
    (hb : (𝓡∂ (k + 1)).boundary M = R₁ ∪ R₂)
    {θ' : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hθ' : θ' ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero (π ⁻¹' R₁)) univ (q + 1))
    (heq : pullback (𝓡 k) (𝓡∂ (k + 1)) jp θ' = pullback (𝓡 k) (𝓡∂ (k + 1)) jm θ') :
    ∃ θ ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ (q + 1),
      ∃ ν ∈ smoothFormsOn (I := 𝓡∂ (k + 1))
          (tangentialZero (π ⁻¹' R₁ ∪ (range jp ∪ range jm))) univ q,
        θ' = pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ + Manifold.extDeriv (𝓡∂ (k + 1)) ν := by
  obtain ⟨hpb, hpo⟩ := h.preimage_clopen hR₂ hd hb
  have hW : IsOpen (π ⁻¹' R₁)ᶜ := (hR₁.preimage h.2.2.2.2.2.1.1.continuous).isOpen_compl
  have hRW : range jp ∪ range jm ⊆ (π ⁻¹' R₁)ᶜ := fun x hx hx' =>
    h.notMem_copies (hb ▸ Or.inl hx') hx
  obtain ⟨θ, hθ, hdθ, ν, hν, hν0, hνR, hrel⟩ := h.exists_closed_pullback_add_extDeriv
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ'.1 x trivial).1)
    (funext fun x => hθ'.2 x trivial) heq hW hRW
  have hνmem : ν ∈ smoothFormsOn (I := 𝓡∂ (k + 1))
      (tangentialZero (π ⁻¹' R₁ ∪ (range jp ∪ range jm))) univ q := fun x _ =>
    ⟨hν.contDiffWithinAt x, fun hx v hv => hx.elim
      (fun hx' => by rw [hν0 x (fun hc => hc hx')]; rfl) fun hx' => hνR x hx' v hv⟩
  refine ⟨θ, ⟨fun y _ => ⟨hθ.contDiffWithinAt y, ?_⟩, fun y _ => congrFun hdθ y⟩, ν, hνmem, hrel⟩
  obtain ⟨x, rfl⟩ := h.2.2.2.2.2.1.2.2.1 y
  refine h.mem_tangentialZero_of_pullback (hb ▸ subset_union_left) ?_
  have h1 : pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ x = θ' x - Manifold.extDeriv (𝓡∂ (k + 1)) ν x :=
    eq_sub_of_add_eq (congrFun hrel x).symm
  rw [h1]
  exact Submodule.sub_mem _ (hθ'.1 x trivial).2
    (isStableUnderExtDeriv_tangentialZero hpb hpo q univ isOpen_univ ν
      (fun z _ => ⟨(hνmem z trivial).1, fun hz => (hνmem z trivial).2 (Or.inl hz)⟩) x trivial)

/-- Gluing in degree zero: a locally constant function with the same values on the copies. -/
theorem exists_glue_of_zero (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    (hb : R₁ ⊆ (𝓡∂ (k + 1)).boundary M)
    {θ' : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin 0]→L[ℝ] ℝ}
    (hθ' : θ' ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero (π ⁻¹' R₁)) univ 0)
    (heq : pullback (𝓡 k) (𝓡∂ (k + 1)) jp θ' = pullback (𝓡 k) (𝓡∂ (k + 1)) jm θ') :
    ∃ θ ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ 0,
      θ' = pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ := by
  obtain ⟨θ, hθ, hdθ, rfl⟩ := h.exists_closed_pullback_eq_of_zero
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ'.1 x trivial).1)
    (funext fun x => hθ'.2 x trivial) heq
  refine ⟨θ, ⟨fun y _ => ⟨hθ.contDiffWithinAt y, ?_⟩, fun y _ => congrFun hdθ y⟩, rfl⟩
  obtain ⟨x, rfl⟩ := h.2.2.2.2.2.1.2.2.1 y
  exact h.mem_tangentialZero_of_pullback hb (hθ'.1 x trivial).2

open Classical in
/-- **The connecting map.**  A closed form on the piece `P`, relative to `R₁`, is continued by a
form which vanishes over `R₁` and has the same restriction to the two copies; the differential of
this form vanishes on `P` and tangentially on both copies. -/
theorem exists_connecting (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hd : Disjoint R₁ R₂)
    (hb : (𝓡∂ (k + 1)).boundary M = R₁ ∪ R₂)
    (hP : IsClopen P) (hjP : range jp ⊆ P) (hjmP : Disjoint (range jm) P)
    {η : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡∂ (k + 1)) η) (hdη : ∀ x ∈ P, Manifold.extDeriv (𝓡∂ (k + 1)) η x = 0)
    (hη0 : ∀ x ∈ P, η x ∈ tangentialZero (π ⁻¹' R₁) q x) :
    ∃ μ ∈ smoothFormsOn (I := 𝓡∂ (k + 1)) (tangentialZero (π ⁻¹' R₁)) univ q,
      (∀ x ∈ P, μ x = η x) ∧
      pullback (𝓡 k) (𝓡∂ (k + 1)) jp μ = pullback (𝓡 k) (𝓡∂ (k + 1)) jm μ ∧
      (∀ x ∈ P, Manifold.extDeriv (𝓡∂ (k + 1)) μ x = 0) ∧
      Manifold.extDeriv (𝓡∂ (k + 1)) μ ∈ cocyclesOn (I := 𝓡∂ (k + 1))
        (tangentialZero (π ⁻¹' R₁ ∪ (range jp ∪ range jm))) univ (q + 1) := by
  obtain ⟨hpb, hpo⟩ := h.preimage_clopen hR₂ hd hb
  obtain ⟨hRc, hRb', hRo⟩ := h.copies_clopen
  have hW : IsOpen (π ⁻¹' R₁)ᶜ := (hR₁.preimage h.2.2.2.2.2.1.1.continuous).isOpen_compl
  have hRW : range jp ∪ range jm ⊆ (π ⁻¹' R₁)ᶜ := fun x hx hx' =>
    h.notMem_copies (hb ▸ Or.inl hx') hx
  obtain ⟨-, -, ⟨hjp, hjpe, hjpd⟩, ⟨hjm, hjme, hjmd⟩, -, -, -, hbd⟩ := id h
  obtain ⟨ν, hν, hν0, -, hνm⟩ := h.exists_extension (hη.pullback hjp) hW hRW
  set μ : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ :=
    fun x => if x ∈ P then η x else ν x
  have hin : ∀ x ∈ P, ∀ᶠ y in 𝓝 x, μ y = η y := fun x hx =>
    eventually_of_mem (hP.isOpen.mem_nhds hx) fun y hy => if_pos hy
  have hout : ∀ x ∉ P, ∀ᶠ y in 𝓝 x, μ y = ν y := fun x hx =>
    eventually_of_mem (hP.isClosed.isOpen_compl.mem_nhds hx) fun y hy => if_neg hy
  have hμ : IsSmoothForm (𝓡∂ (k + 1)) μ := isSmoothForm_of_eventually_eq fun x => by
    by_cases hx : x ∈ P
    · exact ⟨η, hη.contDiffWithinAt x, hin x hx⟩
    · exact ⟨ν, hν.contDiffWithinAt x, hout x hx⟩
  have hμmem : μ ∈ smoothFormsOn (I := 𝓡∂ (k + 1)) (tangentialZero (π ⁻¹' R₁)) univ q :=
    fun x _ => ⟨hμ.contDiffWithinAt x, fun hxR v hv => by
      show (if x ∈ P then η x else ν x) v = 0
      split_ifs with hx
      · exact hη0 x hx hxR v hv
      · rw [hν0 x fun hc => hc hxR]; rfl⟩
  have hres : ∀ y, pullback (𝓡 k) (𝓡∂ (k + 1)) jp μ y = pullback (𝓡 k) (𝓡∂ (k + 1)) jp η y := by
    intro y
    ext v
    rw [pullback_apply, pullback_apply]
    show (if jp y ∈ P then η (jp y) else ν (jp y)) _ = _
    rw [if_pos (hjP ⟨y, rfl⟩)]
  have hresm : pullback (𝓡 k) (𝓡∂ (k + 1)) jm μ = pullback (𝓡 k) (𝓡∂ (k + 1)) jp μ := by
    funext y
    rw [hres, ← hνm]
    ext v
    rw [pullback_apply, pullback_apply]
    show (if jm y ∈ P then η (jm y) else ν (jm y)) _ = _
    rw [if_neg (disjoint_left.1 hjmP ⟨y, rfl⟩)]
  have hzero : ∀ x ∈ P, Manifold.extDeriv (𝓡∂ (k + 1)) μ x = 0 := fun x hx => by
    rw [extDeriv_congr_of_eventuallyEq (hin x hx), hdη x hx]
  refine ⟨μ, hμmem, fun x hx => if_pos hx, hresm.symm, hzero,
    fun x _ => ⟨hμ.extDeriv.contDiffWithinAt x, ?_⟩, fun x _ => congrFun (extDeriv_extDeriv hμ) x⟩
  rintro (hxR | hxC) v hv
  · exact isStableUnderExtDeriv_tangentialZero hpb hpo q univ isOpen_univ μ hμmem x trivial hxR v hv
  · rcases hxC with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hzero _ (hjP ⟨y, rfl⟩)]; rfl
    · have h1 : pullback (𝓡 k) (𝓡∂ (k + 1)) jm (Manifold.extDeriv (𝓡∂ (k + 1)) μ) y = 0 := by
        rw [← extDeriv_pullback hμ hjm, hresm, extDeriv_pullback hμ hjp]
        ext v
        rw [pullback_apply, hzero _ (hjP ⟨y, rfl⟩)]
        rfl
      exact (pullback_eq_zero_iff ((hjm y).mdifferentiableAt (by simp))
        (show jm y ∈ (𝓡∂ (k + 1)).boundary M' from hbd ▸ Or.inr (Or.inr ⟨y, rfl⟩)) (hjmd y) _).1
        h1 v hv

/-- **Exactness at `H(M, R₁)`.**  If a closed form relative to `R₁` is exact on the piece `P`,
then up to the differential of a form with equal restrictions to the copies its pull-back is a
closed form which vanishes on `P` and tangentially on both copies. -/
theorem exists_closed_eq_zero_on_piece (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hd : Disjoint R₁ R₂)
    (hb : (𝓡∂ (k + 1)).boundary M = R₁ ∪ R₂)
    (hP : IsClopen P) (hjP : range jp ⊆ P) (hjmP : Disjoint (range jm) P)
    {θ : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hθ : θ ∈ cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ (q + 1))
    {ν : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hν : IsSmoothForm (𝓡∂ (k + 1)) ν) (hν0 : ∀ x ∈ P, ν x ∈ tangentialZero (π ⁻¹' R₁) q x)
    (hdν : ∀ x ∈ P, Manifold.extDeriv (𝓡∂ (k + 1)) ν x =
      pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ x) :
    ∃ η ∈ cocyclesOn (I := 𝓡∂ (k + 1))
        (tangentialZero (π ⁻¹' R₁ ∪ (range jp ∪ range jm))) univ (q + 1),
      (∀ x ∈ P, η x = 0) ∧
      ∃ ν' ∈ smoothFormsOn (I := 𝓡∂ (k + 1)) (tangentialZero (π ⁻¹' R₁)) univ q,
        pullback (𝓡 k) (𝓡∂ (k + 1)) jp ν' = pullback (𝓡 k) (𝓡∂ (k + 1)) jm ν' ∧
        pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ =
          η + Manifold.extDeriv (𝓡∂ (k + 1)) ν' := by
  obtain ⟨hpb, hpo⟩ := h.preimage_clopen hR₂ hd hb
  have hW : IsOpen (π ⁻¹' R₁)ᶜ := (hR₁.preimage h.2.2.2.2.2.1.1.continuous).isOpen_compl
  have hRW : range jp ∪ range jm ⊆ (π ⁻¹' R₁)ᶜ := fun x hx hx' =>
    h.notMem_copies (hb ▸ Or.inl hx') hx
  obtain ⟨-, -, ⟨hjp, -, hjpd⟩, ⟨hjm, -, hjmd⟩, -, ⟨hπ, -, -, -⟩, -, hbd⟩ := id h
  have hθs : IsSmoothForm (𝓡∂ (k + 1)) θ :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ.1 x trivial).1
  obtain ⟨ν', hν', hP', hout, heq, hzero, hp0, hm0⟩ :=
    h.exists_sub_extDeriv_eq_zero hP hjP hjmP hν hdν hW hRW
  have hν'm : ν' ∈ smoothFormsOn (I := 𝓡∂ (k + 1)) (tangentialZero (π ⁻¹' R₁)) univ q :=
    fun x _ => ⟨hν'.contDiffWithinAt x, fun hxR v hv => by
      by_cases hx : x ∈ P
      · rw [hP' x hx]; exact hν0 x hx hxR v hv
      · rw [hout x hx fun hc => hc hxR]; rfl⟩
  refine ⟨pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ - Manifold.extDeriv (𝓡∂ (k + 1)) ν',
    ⟨fun x _ => ⟨((hθs.pullback hπ).contDiffWithinAt x).sub
      (hν'.extDeriv.contDiffWithinAt x), ?_⟩, fun x _ => ?_⟩, hzero, ν', hν'm, heq,
    (sub_add_cancel _ _).symm⟩
  · rintro (hxR | ⟨y, rfl⟩ | ⟨y, rfl⟩)
    · exact Submodule.sub_mem _
        (h.pullback_mem_tangentialZero (hb ▸ subset_union_left) (hθ.1 (π x) trivial).2)
        (isStableUnderExtDeriv_tangentialZero hpb hpo q univ isOpen_univ ν' hν'm x trivial) hxR
    · exact (pullback_eq_zero_iff ((hjp y).mdifferentiableAt (by simp))
        (show jp y ∈ (𝓡∂ (k + 1)).boundary M' from hbd ▸ Or.inr (Or.inl ⟨y, rfl⟩)) (hjpd y) _).1
        (congrFun hp0 y)
    · exact (pullback_eq_zero_iff ((hjm y).mdifferentiableAt (by simp))
        (show jm y ∈ (𝓡∂ (k + 1)).boundary M' from hbd ▸ Or.inr (Or.inr ⟨y, rfl⟩)) (hjmd y) _).1
        (congrFun hm0 y)
  · rw [extDeriv_sub_apply (P := fun _ _ => ⊤) (U := univ)
      (fun z _ => ⟨(hθs.pullback hπ).contDiffWithinAt z, trivial⟩)
      (fun z _ => ⟨hν'.extDeriv.contDiffWithinAt z, trivial⟩) trivial,
      extDeriv_pullback hθs hπ, show Manifold.extDeriv (𝓡∂ (k + 1)) θ = 0 from
        funext fun z => hθ.2 z trivial, extDeriv_extDeriv hν', pullback_zero]
    exact sub_zero _

end Manifold.IsCutAlong
