/-
The discs of a cover restricted to a part of the curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.TestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Filled
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Orders
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# The cover restricted to a part of a curve

A part of a stable curve is a stable curve put into it as components of the normalisation, nodes
onto nodes and marks onto marks or branches.  The discs of a cover in a part are discs of the
restricted cover: those at the branches which became marks are discs at marks.

## Main definitions

* `PartMap C' C`: `C'` as a part of `C`.
* `PartMap.restrict`: the discs restricted; `PartMap.paramMap`: the parameters restricted.

## Main results

* `PartMap.normalises_restrict`: the restricted discs normalise the restricted cover.
* `PartMap.mem_testSet_restrict_iff`: their test points.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n g' n' : ℕ}

/-- The curve `C'` **as a part of** `C`: a holomorphic open embedding of normalisations taking
nodes onto nodes, the branches in the same order, and marks onto marks or branches, such that all
special points of `C` in the image come so. -/
structure PartMap (C' : StableNodalCurve g' n') (C : StableNodalCurve g n) where
  /-- The embedding. -/
  toFun : C'.carrier → C.carrier
  isOpenEmbedding : IsOpenEmbedding toFun
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  /-- The node of `C` onto which a node goes. -/
  node : Fin C'.nodes → Fin C.nodes
  node_eq : ∀ k, C.node (node k) = (toFun (C'.node k).1, toFun (C'.node k).2)
  /-- The branch or mark onto which a mark goes. -/
  mark : Fin n' → (Fin C.nodes × Bool) ⊕ Fin n
  mark_eq : ∀ a, toFun (C'.mark a) = Sum.elim (toNodalCurve C).branch C.mark (mark a)
  branch_cases : ∀ p, (toNodalCurve C).branch p ∈ range toFun →
    (∃ k, node k = p.1) ∨ ∃ a, mark a = .inl p
  mark_cases : ∀ j, C.mark j ∈ range toFun → ∃ a, mark a = .inr j

namespace PartMap

variable {C' : StableNodalCurve g' n'} {C : StableNodalCurve g n} (I : PartMap C' C)
  (F : CoverDiscs C)

/-- A branch goes onto the branch of the same end. -/
theorem branch_node (k : Fin C'.nodes) (b : Bool) :
    (toNodalCurve C).branch (I.node k, b) = I.toFun ((toNodalCurve C').branch (k, b)) := by
  cases b <;> simp [NodalCurve.branch, I.node_eq]

/-- Different nodes go onto different nodes. -/
theorem node_injective : Injective I.node := fun k k' h => by
  have h' := I.branch_node k false
  rw [h, I.branch_node k' false] at h'
  exact (Prod.ext_iff.1
    ((toNodalCurve C').injective_branch (I.isOpenEmbedding.injective h'))).1.symm

/-- Different marks go onto different places. -/
theorem mark_injective : Injective I.mark := fun a a' h =>
  C'.injective_mark (I.isOpenEmbedding.injective (by rw [I.mark_eq, I.mark_eq, h]))

/-- A branch onto which a mark goes is at no node of the part. -/
theorem mark_ne_node {a : Fin n'} {p : Fin C.nodes × Bool} (h : I.mark a = .inl p)
    (k : Fin C'.nodes) : I.node k ≠ p.1 := fun hk => by
  have he : I.toFun (C'.mark a) = I.toFun ((toNodalCurve C').branch (k, p.2)) := by
    rw [I.mark_eq, h, ← I.branch_node, hk]
    rfl
  exact C'.mark_ne_branch a (k, p.2) (I.isOpenEmbedding.injective he)

/-- The image of a part is closed and open. -/
theorem isClopen_range : IsClopen (range I.toFun) :=
  have := C'.compactSpace
  ⟨(isCompact_range I.isOpenEmbedding.continuous).isClosed, I.isOpenEmbedding.isOpen_range⟩

/-- A disc with centre in a part lies in it. -/
theorem symm_mem_range {s : Cut F.crit C.nodes ⊕ Fin n} (hs : F.center s ∈ range I.toFun) {z : ℂ}
    (hz : ‖z‖ ≤ 2) : (F.coord s).symm z ∈ range I.toFun :=
  (((convex_closedBall (0 : ℂ) 2).isPreconnected.image _
    ((F.coord s).continuousOn_symm.mono (F.closedBall_subset s))).subset_isClopen I.isClopen_range
      ⟨_, ⟨0, mem_closedBall_self zero_le_two, rfl⟩, hs⟩)
    ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩

/-- The critical points in the part. -/
abbrev Critical : Type :=
  {j : Fin F.crit // F.center (.inl (.inl j)) ∈ range I.toFun}

open scoped Classical in
/-- The critical points in the part, listed. -/
def critEquiv : Fin (Fintype.card (I.Critical F)) ≃ I.Critical F :=
  (Fintype.equivFin _).symm

open scoped Classical in
/-- The disc of `C` which is a disc of the part. -/
def site : Cut (Fintype.card (I.Critical F)) C'.nodes ⊕ Fin n' → Cut F.crit C.nodes ⊕ Fin n
  | .inl (.inl j) => .inl (.inl (I.critEquiv F j).1)
  | .inl (.inr (k, b)) => .inl (.inr (I.node k, b))
  | .inr a => Sum.elim (fun p => .inl (.inr p)) .inr (I.mark a)

open scoped Classical in
/-- Its centre. -/
theorem center_site_mem (s : Cut (Fintype.card (I.Critical F)) C'.nodes ⊕ Fin n') :
    F.center (I.site F s) ∈ range I.toFun := by
  rcases s with (j | ⟨k, b⟩) | a
  · exact (I.critEquiv F j).2
  · exact ⟨_, (I.branch_node k b).symm.trans (F.coord_branch (I.node k) b).symm⟩
  · refine ⟨C'.mark a, ?_⟩
    rw [I.mark_eq]
    simp only [site]
    rcases I.mark a with p | j
    exacts [(F.coord_branch p.1 p.2).symm, (F.coord_mark j).symm]

open scoped Classical in
/-- Different discs of the part are different discs. -/
theorem site_injective : Injective (I.site F) := by
  rintro ((j | ⟨k, b⟩) | a) ((j' | ⟨k', b'⟩) | a') h <;> simp only [site] at h
  · simpa [← Subtype.ext_iff] using h
  · simp at h
  · rcases ha : I.mark a' <;> rw [ha] at h <;> simp at h
  · simp at h
  · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
    rw [I.node_injective h.1, h.2]
  · rcases ha : I.mark a' with p | l <;> rw [ha] at h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    exact absurd (congrArg Prod.fst h) (I.mark_ne_node ha k)
  · rcases ha : I.mark a <;> rw [ha] at h <;> simp at h
  · rcases ha : I.mark a with p | l <;> rw [ha] at h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    exact absurd (congrArg Prod.fst h).symm (I.mark_ne_node ha k')
  · congr 1
    refine I.mark_injective ?_
    rcases ha : I.mark a with p | l <;> rcases ha' : I.mark a' with p' | l' <;>
      rw [ha, ha'] at h <;> simp at h <;> simp [h]

open scoped Classical in
/-- Every disc with centre in the part is one of its discs. -/
theorem exists_site_eq {s : Cut F.crit C.nodes ⊕ Fin n} (hs : F.center s ∈ range I.toFun) :
    ∃ s', I.site F s' = s := by
  rcases s with (j | ⟨k, b⟩) | j
  · obtain ⟨l, hl⟩ := (I.critEquiv F).surjective ⟨j, hs⟩
    exact ⟨.inl (.inl l), by simp [site, hl]⟩
  · rcases I.branch_cases (k, b) (by rwa [NodalCurve.branch, ← F.coord_branch k b]) with
      ⟨l, hl⟩ | ⟨a, ha⟩
    exacts [⟨.inl (.inr (l, b)), by simp [site, hl]⟩, ⟨.inr a, by simp [site, ha]⟩]
  · obtain ⟨a, ha⟩ := I.mark_cases j (by rwa [← F.coord_mark j])
    exact ⟨.inr a, by simp [site, ha]⟩

open scoped Classical in
/-- A coordinate of `C` read in the part. -/
def coord (s : Cut (Fintype.card (I.Critical F)) C'.nodes ⊕ Fin n') :
    OpenPartialHomeomorph C'.carrier ℂ :=
  haveI := nonempty_carrier C'
  (I.isOpenEmbedding.toOpenPartialHomeomorph I.toFun).trans (F.coord (I.site F s))

open scoped Classical in
/-- Its values. -/
theorem coord_apply (s : Cut (Fintype.card (I.Critical F)) C'.nodes ⊕ Fin n') (x : C'.carrier) :
    I.coord F s x = F.coord (I.site F s) (I.toFun x) := by
  simp [coord]

open scoped Classical in
/-- It is a coordinate of radius two. -/
theorem closedBall_subset_coord (s : Cut (Fintype.card (I.Critical F)) C'.nodes ⊕ Fin n') :
    closedBall 0 2 ⊆ (I.coord F s).target := fun z hz => by
  have h := I.symm_mem_range F (I.center_site_mem F s) (mem_closedBall_zero_iff.1 hz)
  simp only [coord, OpenPartialHomeomorph.trans_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage]
  exact ⟨F.closedBall_subset _ hz, h⟩

open scoped Classical in
/-- Its inverse in `C`. -/
theorem toFun_coord_symm {s : Cut (Fintype.card (I.Critical F)) C'.nodes ⊕ Fin n'} {z : ℂ}
    (hz : ‖z‖ ≤ 2) : I.toFun ((I.coord F s).symm z) = (F.coord (I.site F s)).symm z := by
  have := nonempty_carrier C'
  simp only [coord, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.coe_trans, comp_apply]
  exact IsOpenEmbedding.toOpenPartialHomeomorph_right_inv _ _
    (I.symm_mem_range F (I.center_site_mem F s) hz)

open scoped Classical in
/-- It is a coordinate of the part. -/
theorem coord_mem (s : Cut (Fintype.card (I.Critical F)) C'.nodes ⊕ Fin n') :
    I.coord F s ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C'.carrier := by
  have := nonempty_carrier C'
  have hf := contMDiffOn_omega_of_mdifferentiableOn isOpen_univ I.mdifferentiable.mdifferentiableOn
  have hg : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
      (I.isOpenEmbedding.toOpenPartialHomeomorph I.toFun).symm (range I.toFun) :=
    contMDiffOn_omega_of_mdifferentiableOn I.isOpenEmbedding.isOpen_range
      ((mdifferentiableOn_invFun I.mdifferentiable I.isOpenEmbedding).congr fun y hy => by
        obtain ⟨x, rfl⟩ := hy
        rw [leftInverse_invFun I.isOpenEmbedding.injective x,
          IsOpenEmbedding.toOpenPartialHomeomorph_left_inv])
  refine (I.coord F s).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact ((F.contMDiffOn_coord _).comp (hf.mono (subset_univ _)) fun x hx => hx.2).congr
      fun x _ => I.coord_apply F s x
  · refine (hg.comp ((F.contMDiffOn_coord_symm _).mono fun z hz => hz.1) fun z hz => ?_).congr
      fun z _ => rfl
    simpa using hz.2

open scoped Classical in
/-- **The discs of a cover restricted to a part** with a critical point in it. -/
abbrev restrict (h : Nonempty (I.Critical F)) : CoverDiscs C' where
  crit := Fintype.card (I.Critical F)
  crit_pos := Fintype.card_pos
  coord := I.coord F
  coord_mem := I.coord_mem F
  closedBall_subset := I.closedBall_subset_coord F
  coord_branch k b := I.isOpenEmbedding.injective ((I.toFun_coord_symm F (by simp)).trans
    ((F.coord_branch (I.node k) b).trans (I.branch_node k b)))
  coord_mark a := I.isOpenEmbedding.injective ((I.toFun_coord_symm F (by simp)).trans (by
    rw [I.mark_eq]
    simp only [site]
    rcases I.mark a with p | j
    exacts [F.coord_branch p.1 p.2, F.coord_mark j]))
  pairwise_disjoint s s' hs := disjoint_left.2 fun x ⟨z, hz, hx⟩ ⟨z', hz', hx'⟩ => by
    rw [mem_closedBall_zero_iff] at hz hz'
    refine hs (I.site_injective F (F.eq_of_symm_eq hz hz' ?_).1)
    rw [← I.toFun_coord_symm F hz, ← I.toFun_coord_symm F hz', hx, hx']

variable {F} (h : Nonempty (I.Critical F))

/-- The centres of the restricted discs. -/
theorem toFun_center (s : Cut (I.restrict F h).crit C'.nodes ⊕ Fin n') :
    I.toFun ((I.restrict F h).center s) = F.center (I.site F s) :=
  I.toFun_coord_symm F (by simp)

/-- A point of the part is in a restricted disc exactly when it is in the disc. -/
theorem toFun_mem_disc_iff {s : Cut (I.restrict F h).crit C'.nodes ⊕ Fin n'} {ρ : ℝ} (hρ : ρ ≤ 2)
    {x : C'.carrier} :
    I.toFun x ∈ (F.coord (I.site F s)).symm '' closedBall 0 ρ ↔
      x ∈ ((I.restrict F h).coord s).symm '' closedBall 0 ρ := by
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨z, hz, I.isOpenEmbedding.injective ?_⟩
    exact (I.toFun_coord_symm F ((mem_closedBall_zero_iff.1 hz).trans hρ)).trans he
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (I.toFun_coord_symm F ((mem_closedBall_zero_iff.1 hz).trans hρ)).symm⟩

/-- **The test points of the restricted discs** are those of the discs in the part. -/
theorem mem_testSet_restrict_iff {ρ : ℝ} (hρ : ρ ≤ 2) {x : C'.carrier} :
    x ∈ (I.restrict F h).testSet ρ ↔ I.toFun x ∈ F.testSet ρ := by
  refine ⟨fun hx t ⟨z, hz, he⟩ => ?_, fun hx s hs => hx _ ((I.toFun_mem_disc_iff h hρ).2 hs)⟩
  have hz2 : ‖z‖ ≤ 2 := (mem_closedBall_zero_iff.1 hz).trans hρ
  have hc : F.center t ∈ range I.toFun :=
    (((convex_closedBall (0 : ℂ) 2).isPreconnected.image _
      ((F.coord t).continuousOn_symm.mono (F.closedBall_subset t))).subset_isClopen
        I.isClopen_range ⟨_, ⟨z, mem_closedBall_zero_iff.2 hz2, he⟩, x, rfl⟩)
      ⟨0, mem_closedBall_self zero_le_two, rfl⟩
  obtain ⟨s, rfl⟩ := I.exists_site_eq F hc
  exact hx s ((I.toFun_mem_disc_iff h hρ).1 ⟨z, hz, he⟩)

variable {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}

/-- The poles in the part. -/
def poles (P : Finset C.carrier) : Finset C'.carrier :=
  P.preimage I.toFun I.isOpenEmbedding.injective.injOn

/-- **The restricted discs normalise the restricted cover.** -/
theorem normalises_restrict (hF : F.Normalises f P r) :
    (I.restrict F h).Normalises (f ∘ I.toFun) (I.poles P) r := by
  classical
  have hld : ∀ x, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω I.toFun x := fun x =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ I.mdifferentiable.mdifferentiableOn
      I.isOpenEmbedding.injective.injOn (mem_univ x)
  have hmem : ∀ x, x ∈ I.poles P ↔ I.toFun x ∈ P := fun x => Finset.mem_preimage
  refine
    { scale_ne_zero := hF.scale_ne_zero
      mdifferentiableAt := fun x hx => (hF.mdifferentiableAt _ fun h' => hx ((hmem x).2 h')).comp x
        (I.mdifferentiable x)
      order_pole := fun x hx =>
        (order_comp_isLocalDiffeomorphAt (hld x) f).trans (hF.order_pole _ ((hmem x).1 hx))
      node_eq := fun k => ?_
      pole_notMem := fun x hx s hs =>
        hF.pole_notMem _ ((hmem x).1 hx) _ ((I.toFun_mem_disc_iff h le_rfl).2 hs)
      crit_eq := fun j z hz => ?_
      branch_eq := fun p z hz => ?_
      mark_eq := fun a z hz => ?_
      regular := fun x hx hj => ?_ }
  · have := hF.node_eq (I.node k)
    rwa [I.node_eq] at this
  · rw [comp_apply, comp_apply, I.toFun_center h]
    exact (congrArg f (I.toFun_coord_symm F hz)).trans (hF.crit_eq _ z hz)
  · rw [comp_apply, comp_apply, I.toFun_center h]
    exact (congrArg f (I.toFun_coord_symm F hz)).trans (hF.branch_eq (I.node p.1, p.2) z hz)
  · rw [comp_apply, comp_apply, I.toFun_center h]
    refine (congrArg f (I.toFun_coord_symm F hz)).trans ?_
    simp only [site]
    rcases I.mark a with p | j
    exacts [hF.branch_eq p z hz, hF.mark_eq j z hz]
  · refine (order_comp_isLocalDiffeomorphAt (hld x) fun y => f y - f (I.toFun x)).trans
      (hF.regular _ (fun h' => hx ((hmem x).2 h')) fun j he => ?_)
    obtain ⟨l, hl⟩ := (I.critEquiv F).surjective ⟨j, x, he⟩
    refine hj l (I.isOpenEmbedding.injective ?_)
    rw [I.toFun_center h, he]
    simp [site, hl]

variable (F)

/-- The parameter of a disc at a mark of the part: the value at the node if it is at a branch. -/
def markParam : (Fin C.nodes × Bool) ⊕ Fin n → (Param F.crit C.nodes n →L[ℂ] ℂ)
  | .inl p => (ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((ContinuousLinearMap.proj p.1).comp
      ((ContinuousLinearMap.fst ℂ (Fin C.nodes → ℂ × ℂ) (Fin n → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin F.crit → ℂ) _)))
  | .inr j => (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.snd ℂ (Fin C.nodes → ℂ × ℂ) (Fin n → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin F.crit → ℂ) _))

open scoped Classical in
/-- **The parameters restricted to a part.** -/
def paramMap : Param F.crit C.nodes n →L[ℂ] Param (Fintype.card (I.Critical F)) C'.nodes n' :=
  ((ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (I.critEquiv F j).1).comp
    (ContinuousLinearMap.fst ℂ (Fin F.crit → ℂ) _)).prod
  (((ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (I.node k)).comp
    ((ContinuousLinearMap.fst ℂ (Fin C.nodes → ℂ × ℂ) (Fin n → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin F.crit → ℂ) _))).prod
    (ContinuousLinearMap.pi fun a => markParam F (I.mark a)))

end PartMap

end StableMappingClass.Moduli
