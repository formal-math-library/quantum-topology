/-
Gluings of smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.NonsepNonsep
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.NonsepSep
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.SepSep

/-!
# Gluing is injective on smooth curves, with finite fibres

Values of the gluing maps are boundary points.  So the other ways of making the value of a gluing
of smooth curves are those with the same node, and in general there are only as many as nodes.

## Main results

* `labelGlue_mem_boundary`, `glueNonsep_mem_boundary`, `glueNonsepNew_mem_boundary`,
  `relabel_mem_boundary`: boundary points.
* `IsGluingHomeomorph.glueNonsep_eq_of_notMem_boundary`,
  `IsGluingHomeomorph.labelGlue_eq_of_notMem_boundary`: injectivity on smooth curves.
* `IsGluingHomeomorph.finite_fibre_glueNonsep`, `finite_fibre_labelGlue`, `finite_fibre_glueSep`.
-/

open Function Set Topology AlgebraicTopology CategoryTheory StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g g' n g₁ n₁ g₂ n₂ : ℕ}

/-- Separating gluing has boundary values. -/
theorem labelGlue_mem_boundary (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (x : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :
    labelGlue M hg l x ∈ M.toModularGluingData.boundary g n :=
  .inl (mem_iUnion.2 ⟨g₁, mem_iUnion.2 ⟨n₁, mem_iUnion.2 ⟨g₂, mem_iUnion.2 ⟨n₂,
    mem_iUnion.2 ⟨hg, mem_iUnion.2 ⟨card_labels l, mem_iUnion.2 ⟨labelPerm l, x, rfl⟩⟩⟩⟩⟩⟩⟩)

/-- Non-separating gluing has boundary values. -/
theorem glueNonsep_mem_boundary (h : g' + 1 = g) (x : M.space g' (n + 2)) :
    M.glueNonsep (n := n) h x ∈ M.toModularGluingData.boundary g n := by
  refine .inr (mem_iUnion.2 ⟨g', mem_iUnion.2 ⟨h, mem_iUnion.2 ⟨1, x, ?_⟩⟩⟩)
  rw [M.relabel_one]
  rfl

/-- So has non-separating gluing with a new point. -/
theorem glueNonsepNew_mem_boundary (h : g' + 1 = g) (x : M.space g' (n + 3)) :
    glueNonsepNew M (n := n) h x ∈ M.toModularGluingData.boundary g (n + 1) :=
  glueNonsep_mem_boundary h _

/-- Relabelling keeps the boundary. -/
theorem relabel_mem_boundary {x : M.space g n} (hx : x ∈ M.toModularGluingData.boundary g n)
    (σ : Equiv.Perm (Fin n)) : M.relabel σ x ∈ M.toModularGluingData.boundary g n := by
  rcases hx with hx | hx <;> simp only [mem_iUnion] at hx
  · obtain ⟨g₁, n₁, g₂, n₂, hg, hn, τ, w, rfl⟩ := hx
    refine .inl ?_
    simp only [mem_iUnion]
    refine ⟨g₁, n₁, g₂, n₂, hg, hn, σ * τ, w, ?_⟩
    rw [M.relabel_mul]
    rfl
  · obtain ⟨g', h, τ, w, rfl⟩ := hx
    refine .inr ?_
    simp only [mem_iUnion]
    refine ⟨g', h, σ * τ, w, ?_⟩
    rw [M.relabel_mul]
    rfl

namespace IsGluingHomeomorph

variable {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n} (he : IsGluingHomeomorph M e)
include he

/-- **Non-separating gluing identifies smooth curves only with their exchanges.** -/
theorem glueNonsep_eq_of_notMem_boundary (h : g' + 1 = g) {x y : M.space g' (n + 2)}
    (hx : x ∉ M.toModularGluingData.boundary g' (n + 2))
    (hxy : M.glueNonsep (n := n) h x = M.glueNonsep (n := n) h y) :
    y = x ∨ y = M.relabel (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) x := by
  rcases he.exists_of_glueNonsep_eq_glueNonsep h hxy with
    h' | h' | ⟨z, w, rfl, -⟩ | ⟨t, w, rfl, -⟩
  exacts [.inl h', .inr h', (hx (glueNonsep_mem_boundary _ _)).elim,
    (hx (labelGlue_mem_boundary _ _ _)).elim]

/-- **Gluing with labels is injective on smooth curves**, when the sides can be told apart. -/
theorem labelGlue_eq_of_notMem_boundary {hg : g₁ + g₂ = g} {l : Fin n₁ ⊕ Fin n₂ ≃ Fin n}
    (hne : n ≠ 0 ∨ g₁ ≠ g₂) {x y : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)}
    (hx₁ : x.1 ∉ M.toModularGluingData.boundary g₁ (n₁ + 1))
    (hx₂ : x.2 ∉ M.toModularGluingData.boundary g₂ (n₂ + 1))
    (hxy : labelGlue M hg l x = labelGlue M hg l y) : y = x := by
  rcases he.exists_of_point_eq (s := ⟨g₁, n₁, g₂, n₂, hg, l, x.1, x.2⟩)
      (s' := ⟨g₁, n₁, g₂, n₂, hg, l, y.1, y.2⟩) hxy with
    ⟨σ₁, σ₂, hσ | hσ⟩ | ⟨t, w₁, w₂, hw, -⟩ | ⟨t, w₁, w₂, hw, -⟩
  · simp only [NodeSplit.relabel, NodeSplit.mk.injEq, heq_eq_eq, true_and] at hσ
    obtain ⟨hl, hy₁, hy₂⟩ := hσ
    have h₁ : σ₁ = 1 := Equiv.ext fun i => by
      simpa using (Equiv.congr_fun hl (Sum.inl (σ₁ i)))
    have h₂ : σ₂ = 1 := Equiv.ext fun i => by
      simpa using (Equiv.congr_fun hl (Sum.inr (σ₂ i)))
    subst h₁ h₂
    have hfix : ∀ k, extendPerm (1 : Equiv.Perm (Fin k)) = 1 := fun k => Equiv.ext fun i => by
      simp [extendPerm, Equiv.permCongr_apply]
    rw [hfix, M.relabel_one] at hy₁ hy₂
    exact Prod.ext hy₁ hy₂
  · simp only [NodeSplit.swap, NodeSplit.relabel, NodeSplit.mk.injEq] at hσ
    obtain ⟨rfl, rfl, -, -, hl, -⟩ := hσ
    rcases hne with hn | hgne
    · have := card_labels l
      have : Nonempty (Fin n₂) := ⟨⟨0, by omega⟩⟩
      obtain ⟨i⟩ := this
      simpa using Equiv.congr_fun (eq_of_heq hl) (Sum.inl i)
    · exact (hgne rfl).elim
  · exact (hx₁ (mem_of_eq_of_mem hw.symm (labelGlue_mem_boundary _ _ _))).elim
  · exact (hx₂ (mem_of_eq_of_mem hw.symm (labelGlue_mem_boundary _ _ _))).elim

/-- **Non-separating gluing has finite fibres.** -/
theorem finite_fibre_glueNonsep (h : g' + 1 = g) (x : M.space g n) :
    {w : M.space g' (n + 2) | M.glueNonsep (n := n) h w = x}.Finite := by
  obtain ⟨C, hC⟩ := exists_isPresentedIn (M := M) (e := e) x
  have hw : ∀ w : {w : M.space g' (n + 2) | M.glueNonsep (n := n) h w = x},
      ∃ p : C.carrier × C.carrier, p ∈ C.branchSet ×ˢ C.branchSet ∧
        IsPresentedIn M e w.1 (C.nodePairs \ {s(p.1, p.2)})
          (Fin.snoc (Fin.snoc C.mark p.1 : Fin (n + 1) → C.carrier) p.2) univ := fun w => by
    obtain ⟨a, b, hab, hp⟩ := he.exists_presentedIn_of_glueNonsep (x := w.1) (h := h)
      (P := C.nodePairs) (m := C.mark) (U := univ) (w.2.symm ▸ hC)
    exact ⟨(a, b), ⟨mem_branchSet_iff.2 ⟨_, hab, Sym2.mem_mk_left a b⟩,
      mem_branchSet_iff.2 ⟨_, hab, Sym2.mem_mk_right a b⟩⟩, hp⟩
  choose f hf hfp using hw
  have hfin : C.branchSet.Finite := (finite_range _).union (finite_range _)
  have : Finite (C.branchSet ×ˢ C.branchSet : Set (C.carrier × C.carrier)) :=
    (hfin.prod hfin).to_subtype
  refine finite_coe_iff.1 (Finite.of_injective
    (fun w => (⟨f w, hf w⟩ : (C.branchSet ×ˢ C.branchSet : Set (C.carrier × C.carrier))))
    fun v w hvw => Subtype.ext ?_)
  have hv := hfp v
  rw [show f v = f w from congrArg Subtype.val hvw] at hv
  exact hv.eq (hfp w)

/-- **Gluing with labels has finite fibres.** -/
theorem finite_fibre_labelGlue (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (x : M.space g n) :
    {w | labelGlue M hg l w = x}.Finite := by
  obtain ⟨C, hC⟩ := exists_isPresentedIn (M := M) (e := e) x
  have hw : ∀ w : {w | labelGlue M hg l w = x}, ∃ (p : C.carrier × C.carrier) (V : Set C.carrier),
      p ∈ C.branchSet ×ˢ C.branchSet ∧
        IsSplitAt M e w.1.1 w.1.2 l C.nodePairs C.mark univ p.1 p.2 V := fun w => by
    obtain ⟨a, b, V, hs⟩ := he.exists_isSplitAt_of_labelGlue (x₁ := w.1.1) (x₂ := w.1.2) (hg := hg)
      (l := l) (w.2.symm ▸ hC)
    exact ⟨(a, b), V, ⟨mem_branchSet_iff.2 ⟨_, hs.pair_mem, Sym2.mem_mk_left a b⟩,
      mem_branchSet_iff.2 ⟨_, hs.pair_mem, Sym2.mem_mk_right a b⟩⟩, hs⟩
  choose f V hf hfp using hw
  have hfin : C.branchSet.Finite := (finite_range _).union (finite_range _)
  have : Finite (C.branchSet ×ˢ C.branchSet : Set (C.carrier × C.carrier)) :=
    (hfin.prod hfin).to_subtype
  refine finite_coe_iff.1 (Finite.of_injective
    (fun w => (⟨f w, hf w⟩ : (C.branchSet ×ˢ C.branchSet : Set (C.carrier × C.carrier))))
    fun v w hvw => Subtype.ext ?_)
  have hv := hfp v
  rw [show f v = f w from congrArg Subtype.val hvw] at hv
  have hV := hv.side_eq he (hfp w)
  rw [hV] at hv
  exact Prod.ext (hv.fst.eq (hfp w).fst) (hv.snd.eq (hfp w).snd)

/-- **Separating gluing has finite fibres.** -/
theorem finite_fibre_glueSep (hg : g₁ + g₂ = g) (hn : n₁ + n₂ = n) (x : M.space g n) :
    {w | M.glueSep hg hn w = x}.Finite := by
  simpa only [labelGlue_blockLabel] using he.finite_fibre_labelGlue hg (blockLabel hn) x

end IsGluingHomeomorph

end StableMappingClass.Recon
