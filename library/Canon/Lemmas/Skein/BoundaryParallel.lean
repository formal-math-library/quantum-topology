/-
Links of a marked surface with an arc parallel to the boundary span a two-sided ideal of the
skein algebra.
-/
import Canon.Skein.MarkedSkein

/-!
# The links with an arc parallel to the boundary span a two-sided ideal

In the skein algebra of a marked surface the product of the classes of two links is the class
of their stack.  An arc of a link that is parallel to the boundary stays parallel to the
boundary when the link is moved to other heights and another link is put above or below it: the
disc between the arc and the boundary moves with the link and lies at heights where the other
link is not.  Hence the submodule spanned by the classes of the links with an arc parallel to
the boundary is stable under multiplication on both sides.

## Main statements

* `Skein.MarkedSkeinModule.mk_mul_mk`, `Skein.MarkedSkeinModule.one_eq_mk`: the product and
  the unit of the skein algebra on classes of links.
* `Skein.MarkedSkeinModule.span_range_mk`: the classes of links span the skein algebra.
* `Skein.MarkedLink.HasBoundaryParallelArc.stack_left`,
  `Skein.MarkedLink.HasBoundaryParallelArc.stack_right`: stacking keeps an arc parallel to the
  boundary.
* `Skein.mul_mem_boundaryParallelSubmodule_left`,
  `Skein.mul_mem_boundaryParallelSubmodule_right`: the submodule is a two-sided ideal.
* `Skein.MarkedSkeinModule.mk_ne_zero`: when `A + A⁻¹ = 1` no class of a link is zero.
* `Skein.one_notMem_boundaryParallelSubmodule`: when `A ^ 4 = -1` the unit is not in the
  submodule, so the quotient by it is not the zero ring.
* `Skein.boundaryParallelSubmodule_empty`: without marked points the submodule is zero.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

open TangleStack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

namespace MarkedLink

/-- An arc parallel to the boundary stays parallel to the boundary when the link is moved by a
height change and put together with a link `K` moved to other heights. -/
theorem HasBoundaryParallelArc.layer {L : MarkedLink I B} (h : L.HasBoundaryParallelArc)
    (K : MarkedLink I B) {f f' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t)
    (hf' : ContDiff ℝ ∞ f') (hd' : ∀ t, 0 < deriv f' t) (hne : ∀ s t, f s ≠ f' t)
    {M : MarkedLink I B} (e : M.1 = Prod.map id f '' L.1 ∪ Prod.map id f' '' K.1) :
    M.HasBoundaryParallelArc := by
  obtain ⟨n, m, c, a, hP, hc, j, ε, g, hε, hg1, hg2, hg3, hg4, hg5⟩ := h
  obtain ⟨nK, mK, cK, aK, hPK, hK⟩ := K.2
  have hinj : Function.Injective f := Height.injective_of_deriv_pos hd
  have hcont : Continuous (Prod.map (id : F → F) f) := continuous_id.prodMap hf.continuous
  refine ⟨n + nK, m + mK, Fin.append (fun i => Prod.map id f ∘ c i)
      (fun i => Prod.map id f' ∘ cK i),
    Fin.append (fun j => Prod.map id f ∘ a j) (fun j => Prod.map id f' ∘ aK j),
    (hP.prodMap_id hf hd).append (hPK.prodMap_id hf' hd') ?_, ?_, Fin.castAdd mK j, ε,
    Prod.map id f ∘ g, hε, hcont.comp_continuousOn hg1,
    (Function.injective_id.prodMap hinj).comp_injOn hg2, fun t ht => ?_, fun p hp hp' => ?_, ?_⟩
  · rw [bandSystemSet_comp, bandSystemSet_comp]
    exact Height.disjoint_image_of_forall_ne hne _ _
  · rw [e, bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, ← hc, ← hK]
  · rw [Fin.append_left, Function.comp_apply, Function.comp_apply, hg3 t ht]
  · exact prodMap_id_mem_boundary_iff.2 (hg4 p hp hp')
  · rw [e, image_comp, inter_comm, Height.union_inter_image hinj hne, inter_comm, hg5, Fin.append_left,
      image_comp]

/-- A link with an arc parallel to the boundary, stacked below another link, has an arc parallel
to the boundary. -/
theorem HasBoundaryParallelArc.stack_left {L : MarkedLink I B} (h : L.HasBoundaryParallelArc)
    (K : MarkedLink I B) : (L.stack K).HasBoundaryParallelArc :=
  h.layer K Height.contDiff_down Height.deriv_down_pos Height.contDiff_up Height.deriv_up_pos
    (fun s t => (Height.up_ne_down t s).symm) (union_comm _ _)

/-- A link with an arc parallel to the boundary, stacked on top of another link, has an arc
parallel to the boundary. -/
theorem HasBoundaryParallelArc.stack_right {L : MarkedLink I B} (h : L.HasBoundaryParallelArc)
    (K : MarkedLink I B) : (K.stack L).HasBoundaryParallelArc :=
  h.layer K Height.contDiff_up Height.deriv_up_pos Height.contDiff_down Height.deriv_down_pos
    Height.up_ne_down rfl

end MarkedLink

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

namespace MarkedSkeinModule

/-- In the skein algebra of a marked surface, the product of the classes of two links is the
class of the second stacked on top of the first. -/
theorem mk_mul_mk (L₁ L₂ : MarkedLink I B) :
    mk o R A L₁ * mk o R A L₂ = mk o R A (L₁.stack L₂) := by
  refine (RelatorAlgebra.mk_single_mul_mk_single _
    (mapDomain_mul_left_mem_span_markedSkeinRelators o B R A)
    (mapDomain_mul_right_mem_span_markedSkeinRelators o B R A) _ _ 1 1).trans ?_
  rw [mul_one, MarkedLinkClass.mk_mul_mk]
  rfl

/-- The unit of the skein algebra of a marked surface is the class of the empty link. -/
theorem one_eq_mk : (1 : MarkedSkeinModule o B R A) = mk o R A (MarkedLink.empty I B) :=
  rfl

/-- The classes of the links of a marked surface span its skein algebra. -/
theorem span_range_mk :
    Submodule.span R (Set.range (mk o R A : MarkedLink I B → MarkedSkeinModule o B R A)) = ⊤ := by
  have h : Set.range (mk o R A : MarkedLink I B → MarkedSkeinModule o B R A) =
      Set.range fun q : MarkedLinkClass I B => (Submodule.Quotient.mk (Finsupp.single q (1 : R)) :
        (MarkedLinkClass I B →₀ R) ⧸ Submodule.span R (markedSkeinRelators o B R A)) := by
    ext x
    constructor
    · rintro ⟨L, rfl⟩
      exact ⟨MarkedLinkClass.mk L, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨L, rfl⟩ := MarkedLinkClass.mk_surjective q
      exact ⟨L, rfl⟩
  exact (congrArg (Submodule.span R) h).trans (RelatorAlgebra.span_range_mk_single _)

end MarkedSkeinModule

/-- The span of the classes of the links with an arc parallel to the boundary is stable under
multiplication on the left by every element of the skein algebra. -/
theorem mul_mem_boundaryParallelSubmodule_left (x : MarkedSkeinModule o B R A)
    {y : MarkedSkeinModule o B R A} (hy : y ∈ boundaryParallelSubmodule o B R A) :
    x * y ∈ boundaryParallelSubmodule o B R A := by
  have hx : x ∈ Submodule.span R (Set.range (MarkedSkeinModule.mk o R A :
      MarkedLink I B → MarkedSkeinModule o B R A)) := by
    rw [MarkedSkeinModule.span_range_mk]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, hL, rfl⟩ := hy
      rw [MarkedSkeinModule.mk_mul_mk]
      exact Submodule.subset_span ⟨_, hL.stack_right K, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- The span of the classes of the links with an arc parallel to the boundary is stable under
multiplication on the right by every element of the skein algebra. -/
theorem mul_mem_boundaryParallelSubmodule_right {x : MarkedSkeinModule o B R A}
    (hx : x ∈ boundaryParallelSubmodule o B R A) (y : MarkedSkeinModule o B R A) :
    x * y ∈ boundaryParallelSubmodule o B R A := by
  have hy : y ∈ Submodule.span R (Set.range (MarkedSkeinModule.mk o R A :
      MarkedLink I B → MarkedSkeinModule o B R A)) := by
    rw [MarkedSkeinModule.span_range_mk]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨K, rfl⟩ := hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨L, hL, rfl⟩ := hx
      rw [MarkedSkeinModule.mk_mul_mk]
      exact Submodule.subset_span ⟨_, hL.stack_left K, rfl⟩
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-! ### Values of classes -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A link with an arc parallel to the boundary meets the boundary of the thickened surface,
where the arc ends. -/
theorem MarkedLink.HasBoundaryParallelArc.inter_boundary_nonempty {L : MarkedLink I B}
    (h : L.HasBoundaryParallelArc) :
    (L.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)).Nonempty := by
  obtain ⟨n, m, c, a, hP, hL, j, e, -, he, -⟩ := h
  have hp : ((0 : ℝ), e) ∈ bandRect := ⟨⟨le_refl 0, zero_le_one⟩, abs_le.1 he.le⟩
  refine ⟨a j (0, e), ?_, (hP.1.2.2.2.2.1 j _ hp).2 (Or.inl rfl)⟩
  rw [hL]
  exact HalfPlaneBand.arc_mem_bandSystemSet c a j hp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Without marked points no link has an arc parallel to the boundary. -/
theorem MarkedLink.not_hasBoundaryParallelArc_of_empty (L : MarkedLink I (∅ : Set F)) :
    ¬ L.HasBoundaryParallelArc := by
  rintro ⟨n, m, c, a, hP, -, j, -⟩
  obtain ⟨p, hp, -⟩ := hP.2.2.1 j 0 (by simp)
  exact hp.2.2

/-- When `A + A⁻¹ = 1` and the ground ring is not trivial, the class of a link in the skein
module of a marked surface is not zero: the constant weight `1` induces a linear functional with
value `1` on it. -/
theorem MarkedSkeinModule.mk_ne_zero [Nontrivial R] {A : Rˣ}
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (L : MarkedLink I B) :
    MarkedSkeinModule.mk o R A L ≠ 0 :=
  RelatorFunctional.mk_single_ne_zero
    (linearCombination_one_of_mem_markedSkeinRelators o B hA) one_ne_zero

/-- When `A ^ 4 = -1` and the ground ring is not trivial, the unit of the skein algebra of a
marked surface is not a combination of classes of links with an arc parallel to the boundary:
the coefficient of the empty link vanishes on them. -/
theorem one_notMem_boundaryParallelSubmodule [Nontrivial R] {A : Rˣ} (hA : (A : R) ^ 4 = -1) :
    (1 : MarkedSkeinModule o B R A) ∉ boundaryParallelSubmodule o B R A := by
  let ε : MarkedSkeinModule o B R A →ₗ[R] R :=
    (Submodule.span R (markedSkeinRelators o B R A)).liftQ (Finsupp.lapply 1)
      (Submodule.span_le.2 fun x hx => apply_one_of_mem_markedSkeinRelators o B hA x hx)
  have h1 : ε 1 = 1 := Finsupp.single_eq_same
  have hle : boundaryParallelSubmodule o B R A ≤ LinearMap.ker ε := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨L, hL, rfl⟩
    have hne : (1 : MarkedLinkClass I B) ≠ MarkedLinkClass.mk L := fun h =>
      (hL.inter_boundary_nonempty.mono inter_subset_left).ne_empty
        ((MarkedLinkClass.mk_eq_one_iff L).1 h.symm)
    exact Finsupp.single_eq_of_ne hne
  intro h
  have h0 : ε 1 = 0 := hle h
  rw [h1] at h0
  exact one_ne_zero h0

/-- Without marked points the submodule spanned by the classes of the links with an arc parallel
to the boundary is zero. -/
theorem boundaryParallelSubmodule_empty :
    boundaryParallelSubmodule o (∅ : Set F) R A = ⊥ := by
  rw [boundaryParallelSubmodule, Submodule.span_eq_bot]
  rintro x ⟨L, hL, -⟩
  exact (L.not_hasBoundaryParallelArc_of_empty hL).elim

end Skein
