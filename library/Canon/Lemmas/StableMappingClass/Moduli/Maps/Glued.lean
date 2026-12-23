/-
The nodal curve of a stable curve as a compact Hausdorff space.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism

/-!
# The nodal curve

The node pairs of a stable curve are disjoint pairs of distinct points, so identifying the two
branches of each node gives a compact Hausdorff space whose points are the nodes and the single
smooth points.

## Main results

* `toGlued_eq_iff`, `toGlued_mem_nodeSet_iff`: the fibres of the projection.
* `liftGlued`: maps out of the nodal curve.
* `t2Space_glued`, `compactSpace_glued`: the nodal curve is compact Hausdorff.
-/

open Function Set Topology

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- The branches are the points of the node pairs. -/
theorem mem_branchSet_iff {x : C.carrier} : x ∈ C.branchSet ↔ ∃ z ∈ C.nodePairs, x ∈ z := by
  simp only [StableNodalCurve.branchSet, StableNodalCurve.nodePairs, mem_union, mem_range,
    exists_exists_eq_and, Sym2.mem_iff, eq_comm (a := x), exists_or]

/-- A node pair has two different points. -/
theorem not_isDiag_of_mem_nodePairs {z : Sym2 C.carrier} (hz : z ∈ C.nodePairs) : ¬ z.IsDiag := by
  obtain ⟨k, rfl⟩ := hz
  rw [Sym2.mk_isDiag_iff]
  intro h
  simpa using C.injective_branch (a₁ := (k, false)) (a₂ := (k, true)) h

/-- Different node pairs are disjoint. -/
theorem eq_of_mem_nodePairs {z z' : Sym2 C.carrier} (hz : z ∈ C.nodePairs)
    (hz' : z' ∈ C.nodePairs) {x : C.carrier} (hx : x ∈ z) (hx' : x ∈ z') : z = z' := by
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨l, rfl⟩ := hz'
  have key : ∀ {k : Fin C.nodes}, x ∈ s((C.node k).1, (C.node k).2) →
      ∃ b : Bool, x = if b then (C.node k).2 else (C.node k).1 := fun h => by
    rcases Sym2.mem_iff.1 h with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨b, hb⟩ := key hx
  obtain ⟨b', hb'⟩ := key hx'
  obtain rfl : k = l :=
    congrArg Prod.fst (C.injective_branch (a₁ := (k, b)) (a₂ := (l, b')) (hb.symm.trans hb'))
  rfl

/-- The two branches of every node are identified. -/
theorem toGlued_eq_of_mem_nodePairs {x y : C.carrier} (h : s(x, y) ∈ C.nodePairs) :
    C.toGlued x = C.toGlued y := by
  obtain ⟨k, hk⟩ := h
  rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Quot.sound ⟨k, rfl⟩, (Quot.sound ⟨k, rfl⟩).symm]

/-- Two points have the same image in the nodal curve when they are equal or make a node. -/
theorem toGlued_eq_iff {x y : C.carrier} :
    C.toGlued x = C.toGlued y ↔ x = y ∨ s(x, y) ∈ C.nodePairs := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b h =>
      obtain ⟨k, hk⟩ := h
      exact Or.inr ⟨k, show s((C.node k).1, (C.node k).2) = s(a, b) by rw [hk]⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih => exact ih.imp Eq.symm fun h => Sym2.eq_swap ▸ h
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | hab
      · exact ih'
      rcases ih' with rfl | hbc
      · exact Or.inr hab
      rw [Sym2.eq_swap] at hab
      exact Or.inl (Sym2.congr_right.1
        (eq_of_mem_nodePairs hab hbc (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)))
  · rintro (rfl | h)
    exacts [rfl, toGlued_eq_of_mem_nodePairs h]

/-- A point gives a node exactly when it is a branch. -/
theorem toGlued_mem_nodeSet_iff {x : C.carrier} :
    C.toGlued x ∈ C.nodeSet ↔ x ∈ C.branchSet := by
  constructor
  · rintro ⟨k, hk⟩
    rcases toGlued_eq_iff.1 hk with rfl | h
    exacts [Or.inl ⟨k, rfl⟩, mem_branchSet_iff.2 ⟨_, h, Sym2.mem_mk_right _ _⟩]
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [⟨k, rfl⟩, ⟨k, Quot.sound ⟨k, rfl⟩⟩]

/-- Away from the branches the projection is injective. -/
theorem eq_of_toGlued_eq {x y : C.carrier} (hx : x ∉ C.branchSet)
    (h : C.toGlued x = C.toGlued y) : x = y :=
  (toGlued_eq_iff.1 h).resolve_right fun h' =>
    hx (mem_branchSet_iff.2 ⟨_, h', Sym2.mem_mk_left _ _⟩)

/-- The projection is continuous. -/
theorem continuous_toGlued (C : StableNodalCurve g n) : Continuous C.toGlued :=
  continuous_quot_mk

/-- The projection is surjective. -/
theorem surjective_toGlued (C : StableNodalCurve g n) : Surjective C.toGlued :=
  Quot.mk_surjective

/-- The branches are finitely many. -/
theorem finite_branchSet (C : StableNodalCurve g n) : C.branchSet.Finite :=
  (finite_range _).union (finite_range _)

/-- A continuous map of the normalisation that agrees on the two branches of every node gives a
map of the nodal curve. -/
def liftGlued {W : Type*} [TopologicalSpace W] (C : StableNodalCurve g n) (F : C(C.carrier, W))
    (hF : ∀ k, F (C.node k).1 = F (C.node k).2) : C(C.Glued, W) :=
  ⟨Quot.lift F fun _ _ ⟨k, hk⟩ => by simpa [hk] using hF k, continuous_quot_lift _ F.continuous⟩

/-- The descended map on the image of a point. -/
@[simp] theorem liftGlued_toGlued {W : Type*} [TopologicalSpace W] (C : StableNodalCurve g n)
    (F : C(C.carrier, W)) (hF : ∀ k, F (C.node k).1 = F (C.node k).2) (x : C.carrier) :
    liftGlued C F hF (C.toGlued x) = F x :=
  rfl

/-- The nodal curve is compact. -/
theorem compactSpace_glued (C : StableNodalCurve g n) : CompactSpace C.Glued :=
  haveI := C.compactSpace
  ⟨by simpa only [(surjective_toGlued C).range_eq] using
    isCompact_range (continuous_toGlued C)⟩

/-- The projection is closed. -/
theorem isClosedMap_toGlued (C : StableNodalCurve g n) : IsClosedMap C.toGlued := by
  intro F hF
  rw [← isQuotientMap_quot_mk.isClosed_preimage]
  have h : C.toGlued ⁻¹' (C.toGlued '' F) =
      F ∪ (C.branchSet ∩ C.toGlued ⁻¹' (C.toGlued '' F)) := by
    ext x
    refine ⟨fun hx => ?_, Or.rec (fun hx => ⟨x, hx, rfl⟩) fun hx => hx.2⟩
    obtain ⟨y, hy, hyx⟩ := hx
    by_cases hxb : x ∈ C.branchSet
    · exact Or.inr ⟨hxb, y, hy, hyx⟩
    · exact Or.inl (eq_of_toGlued_eq hxb hyx.symm ▸ hy)
  exact (h ▸ hF.union ((finite_branchSet C).subset inter_subset_left).isClosed :)

/-- The nodal curve is Hausdorff. -/
theorem t2Space_glued (C : StableNodalCurve g n) : T2Space C.Glued := by
  have := C.compactSpace
  refine ⟨fun p q hpq => ?_⟩
  have hfin : ∀ p, (C.toGlued ⁻¹' {p}).Finite := by
    intro p
    obtain ⟨x, rfl⟩ := surjective_toGlued C p
    refine ((finite_branchSet C).insert x).subset fun y hy => ?_
    rcases toGlued_eq_iff.1 hy with rfl | h
    exacts [mem_insert _ _, mem_insert_of_mem _ (mem_branchSet_iff.2 ⟨_, h, Sym2.mem_mk_left _ _⟩)]
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hfin p).isCompact (hfin q).isCompact ((disjoint_singleton.2 hpq).preimage C.toGlued)
  refine ⟨(C.toGlued '' Uᶜ)ᶜ, (C.toGlued '' Vᶜ)ᶜ,
    (isClosedMap_toGlued C _ hU.isClosed_compl).isOpen_compl,
    (isClosedMap_toGlued C _ hV.isClosed_compl).isOpen_compl,
    fun ⟨x, hx, hxp⟩ => hx (hpU hxp), fun ⟨x, hx, hxq⟩ => hx (hqV hxq), ?_⟩
  rw [disjoint_left]
  intro r hrU hrV
  obtain ⟨x, rfl⟩ := surjective_toGlued C r
  exact disjoint_left.1 hUV (not_not.1 fun h => hrU ⟨x, h, rfl⟩)
    (not_not.1 fun h => hrV ⟨x, h, rfl⟩)

end StableMappingClass.Moduli
