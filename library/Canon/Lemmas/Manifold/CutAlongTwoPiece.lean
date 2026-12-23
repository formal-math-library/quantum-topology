/-
A manifold cut along a hypersurface as a gluing of two pieces.
-/
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.RelativeCohomology.TwoPieceSequence
import Canon.Manifold.CutAlong

/-!
# The two pieces of a cut manifold

When a compact manifold is cut along a closed hypersurface into a clopen piece `P`, with the copy
`jp`, and its complement, with the copy `jm`, a collar of `jm` presents it as a gluing of the two
pieces, away from every closed part `R₁` of the boundary
(`Manifold.IsCutAlong.exists_isTwoPieceGluing`).  This gives the long exact sequence of integral
cohomology of the gluing, `AlgebraicTopology.IsTwoPieceGluing.exists_exact_sequence`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold.IsCutAlong

variable {k : ℕ} {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
  [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (k + 1)) M']
  [IsManifold (𝓡∂ (k + 1)) ∞ M'] [CompactSpace M'] [T2Space M']
  {e : Y → M} {jp jm : Y → M'} {R₁ : Set M} {P : Set M'} {π : C(M', M)}

open AlgebraicTopology in
/-- **The gluing of the two pieces.** -/
theorem exists_isTwoPieceGluing (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    (hR₁ : IsClosed R₁) (hb : R₁ ⊆ (𝓡∂ (k + 1)).boundary M)
    (hP : IsClopen P) (hjP : range jp ⊆ P) (hjmP : Disjoint (range jm) P) :
    ∃ (C : Set M') (d : C(unitInterval × ↥C, ↥C)),
      IsTwoPieceGluing π P (range jm) R₁ C d := by
  obtain ⟨-, ⟨-, hemb, -, heint⟩, -, ⟨hjm, hjme, hjmd⟩, -, ⟨-, -, hsurj, -⟩,
    ⟨hpp, hpm, hpre, hinj⟩, hbd⟩ := h
  have hp' : ∀ y, π (jp y) = e y := congrFun hpp
  have hm' : ∀ y, π (jm y) = e y := congrFun hpm
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding (W := M') hjm hjme.injective
    (fun y => hbd.symm.subset (.inr (.inr ⟨y, rfl⟩))) hjmd
  have hcc : Continuous c := (IsLocalDiffeomorph.contMDiff hc).continuous
  have hemb' : IsOpenEmbedding c :=
    .of_continuous_injective_isOpenMap hcc hci (IsLocalDiffeomorph.isOpenMap hc)
  have havoid : ∀ y, π (jm y) ∉ R₁ := fun y hy => by
    rw [hm'] at hy
    exact ((𝓡∂ (k + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (heint ⟨y, rfl⟩) (hb hy)
  set W : Set M' := (π ⁻¹' R₁ ∪ P)ᶜ with hW
  have hWo : IsOpen W := ((hR₁.preimage π.continuous).union hP.isClosed).isOpen_compl
  have hS : ({halfLineMk 0} : Set (EuclideanHalfSpace 1)) ×ˢ (univ : Set Y) ⊆ c ⁻¹' W := by
    rintro ⟨t, y⟩ ⟨rfl, -⟩
    rw [mem_preimage, hc0]
    exact fun hx => hx.elim (havoid y) (disjoint_left.1 hjmP ⟨y, rfl⟩)
  obtain ⟨u, v, hu, -, hSu, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hWo.preimage hcc) hS
  obtain ⟨ε₀, hε₀, hεu⟩ := exists_halfLineCoord_lt_subset hu (hSu rfl)
  set ε := ε₀ / 2 with hε
  have hεpos : 0 < ε := half_pos hε₀
  let O : Set (EuclideanHalfSpace 1 × Y) := {p | halfLineCoord p.1 < ε}
  have hO : IsOpen O := isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  set f : ↥O → M' := fun p => c p.1
  have hf : IsEmbedding f := hemb'.isEmbedding.comp IsEmbedding.subtypeVal
  let φ : ↥O ≃ₜ ↥(range f) := hf.toHomeomorph
  have hCo : IsOpen (range f) := (hemb'.isOpenMap.comp hO.isOpenMap_subtype_val).isOpen_range
  have hclos : closure (range f) ⊆ c '' {p | halfLineCoord p.1 ≤ ε} := by
    refine closure_minimal (fun _ ⟨p, hp⟩ =>
      ⟨p.1, (show halfLineCoord p.1.1 < ε from p.2).le, hp⟩) ?_
    have : IsCompact {p : EuclideanHalfSpace 1 × Y | halfLineCoord p.1 ≤ ε} := by
      refine ((isCompact_halfLineCoord_le ε).prod (isCompact_univ (X := Y))).of_isClosed_subset
        (isClosed_le (continuous_halfLineCoord.comp continuous_fst) continuous_const)
        fun p hp => ⟨hp, trivial⟩
    exact (this.image hcc).isClosed
  have hsub : closure (range f) ⊆ W := hclos.trans (by
    rintro _ ⟨p, hp, rfl⟩
    exact huv ⟨hεu _ (lt_of_le_of_lt hp (half_lt_self hε₀)), hSv trivial⟩)
  let shrink : unitInterval × ↥O → ↥O := fun q =>
    ⟨(halfLineMk ((1 - (q.1 : ℝ)) * halfLineCoord q.2.1.1), q.2.1.2), by
      change halfLineCoord (halfLineMk _) < ε
      rw [halfLineCoord_mk_of_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2) (halfLineCoord_nonneg _))]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (halfLineCoord_nonneg _)
        (by linarith [q.1.2.1])) q.2.2⟩
  have hshrink : Continuous shrink := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_halfLineMk.comp ?_)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
      (continuous_halfLineCoord.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  let d : C(unitInterval × ↥(range f), ↥(range f)) :=
    ⟨fun q => φ (shrink (q.1, φ.symm q.2)), φ.continuous.comp (hshrink.comp
      (continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd)))⟩
  have hZ : ∀ y, jm y ∈ range f := fun y =>
    ⟨⟨(halfLineMk 0, y), show halfLineCoord (halfLineMk 0) < ε by simpa using hεpos⟩, hc0 y⟩
  have hsingle : ∀ x x', π x = π x' → x ≠ x' →
      (∃ y, x = jp y ∧ x' = jm y) ∨ ∃ y, x = jm y ∧ x' = jp y := by
    intro x x' heq hne
    have hmem : π x ∈ range e := by
      by_contra hx
      exact hne (hinj hx (fun hx' => hx (heq ▸ hx')) heq)
    have hmem' : π x' ∈ range e := heq ▸ hmem
    rcases (Set.ext_iff.1 hpre x).1 hmem with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      rcases (Set.ext_iff.1 hpre x').1 hmem' with ⟨y', rfl⟩ | ⟨y', rfl⟩
    all_goals simp only [hp', hm'] at heq
    all_goals obtain rfl := hemb.injective heq
    · exact absurd rfl hne
    · exact .inl ⟨y, rfl, rfl⟩
    · exact .inr ⟨y, rfl, rfl⟩
    · exact absurd rfl hne
  refine ⟨range f, d,
    { isClopen := hP
      surjective := hsurj
      injOn := fun x hx x' hx' heq => by_contra fun hne => by
        rcases hsingle x x' heq hne with ⟨y, -, rfl⟩ | ⟨y, rfl, -⟩
        exacts [disjoint_left.1 hjmP ⟨y, rfl⟩ hx', disjoint_left.1 hjmP ⟨y, rfl⟩ hx]
      injOn_compl := fun x hx x' hx' heq => by_contra fun hne => by
        rcases hsingle x x' heq hne with ⟨y, rfl, -⟩ | ⟨y, -, rfl⟩
        exacts [hx (hjP ⟨y, rfl⟩), hx' (hjP ⟨y, rfl⟩)]
      image_inter := ?_
      isClosed := hR₁
      isOpen_collar := hCo
      subset_collar := fun _ ⟨y, hy⟩ => hy ▸ hZ y
      disjoint_piece := disjoint_left.2 fun x hx hxP => hsub (subset_closure hx) (.inr hxP)
      disjoint_rel := disjoint_left.2 fun x hx hxR => hsub hx (.inl hxR)
      deform_zero := ?_
      deform_one := ?_
      deform_fix := ?_ }⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, ⟨x', hx', heq⟩⟩
      rcases hsingle x x' heq.symm (fun hc => hx' (hc ▸ hx)) with ⟨y, -, rfl⟩ | ⟨y, rfl, -⟩
      exacts [⟨jm y, ⟨y, rfl⟩, heq⟩, absurd hx (disjoint_left.1 hjmP ⟨y, rfl⟩)]
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨⟨jp y, hjP ⟨y, rfl⟩, by rw [hp', hm']⟩,
        ⟨jm y, disjoint_left.1 hjmP ⟨y, rfl⟩, rfl⟩⟩
  · intro x
    have : shrink (0, φ.symm x) = φ.symm x := Subtype.ext (Prod.ext (by simp [shrink]) rfl)
    change φ (shrink (0, φ.symm x)) = x
    rw [this, φ.apply_symm_apply]
  · intro x
    refine ⟨(φ.symm x).1.2, ?_⟩
    change jm _ = c (halfLineMk ((1 - ((1 : unitInterval) : ℝ)) * _), _)
    simp [hc0]
  · rintro t x ⟨y, hy⟩
    have hx : φ.symm x = ⟨(halfLineMk 0, y),
        show halfLineCoord (halfLineMk 0) < ε by simpa using hεpos⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (hy.symm.trans (hc0 y).symm)
    have : shrink (t, φ.symm x) = φ.symm x := by
      rw [hx]
      exact Subtype.ext (Prod.ext (by simp [shrink]) rfl)
    change φ (shrink (t, φ.symm x)) = x
    rw [this, φ.apply_symm_apply]

end Manifold.IsCutAlong
