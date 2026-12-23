/-
Surfaces with one filling system.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.SimplyConnected
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.AnnulusCut
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcPairs
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CapArc
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.PlanarType

/-!
# Exceptional surfaces

On a disc with at most two ends every arc is constant or cuts off an end, and on an annulus without
ends every other arc joins the two boundary circles. So these surfaces have one filling system.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.isFillingSystem_iff_eq_univ`.
-/

open Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- With a class its reverse is a class of a family of strips. -/
theorem reverse_mem_arcClasses {S ι : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {c : ι → Strip S}
    {A : ArcClass ((𝓡∂ 2).boundary S)} (hA : A ∈ arcClasses c) : A.reverse ∈ arcClasses c := by
  obtain ⟨i, rfl | rfl⟩ := mem_iUnion.1 hA
  · exact mem_iUnion.2 ⟨i, .inr rfl⟩
  · exact mem_iUnion.2 ⟨i, .inl (ArcClass.reverse_reverse _)⟩

namespace CappedSurface

variable {ι : Type} [Finite ι] (M : CappedSurface ι)

/-- If the free boundary of a simply connected capped surface has two components, the half discs lie
between them. -/
theorem exists_mk_start_ne [SimplyConnectedSpace M.carrier]
    (h : Nat.card (ConnectedComponents M.free) = 2) :
    ∃ i, ConnectedComponents.mk (M.arcs.start i) ≠ ConnectedComponents.mk (M.arcs.finish i) := by
  have := M.finite_connectedComponents_free
  have := M.arcs.finite_window
  have hne : (M.free).Nonempty := by
    obtain ⟨⟨x⟩⟩ : Nonempty (ConnectedComponents M.free) := (Nat.card_pos_iff.1 (by omega)).1
    exact ⟨x, x.2⟩
  have h1 := M.card_sameCycle_add_card_window
  rw [(card_boundary_of_simplyConnectedSpace M.orientation (hne.mono fun x hx => hx.1)).1] at h1
  have h2 := Nat.card_congr M.arcs.componentsEquiv
  rw [Nat.card_sum, h] at h2
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid M.arcs.succ)) :=
      ⟨fun c => isEmptyElim c.out⟩
    simp only [Nat.card_of_isEmpty] at h1 h2
    omega
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid M.arcs.succ)) := ⟨Quotient.mk _ i₀⟩
  have h3 := Nat.card_pos (α := Quotient (Equiv.Perm.SameCycle.setoid M.arcs.succ))
  have : Nontrivial ι := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨h4, -⟩ := Nat.card_eq_one_iff_unique.1
    (show Nat.card (Quotient (Equiv.Perm.SameCycle.setoid M.arcs.succ)) = 1 by omega)
  obtain ⟨i, k, hik⟩ := exists_pair_ne ι
  refine ⟨i, fun h5 => hik ?_⟩
  obtain ⟨n, hn⟩ : M.arcs.succ.SameCycle i k :=
    Quotient.exact (s := Equiv.Perm.SameCycle.setoid M.arcs.succ) (Subsingleton.elim _ _)
  rw [← hn, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ((M.arcs.succ_eq_iff i i).2 h5.symm)]

/-- The half circle of radius `1` starts at the first point of the segment. -/
theorem capArc_zero (i : ι) : (M.capArc i ⟨1, self_mem_Ici⟩).1 0 = M.arcs.start i := by
  rw [arcs_start]
  refine congrArg (M.cap i) (Subtype.ext ?_)
  ext k
  fin_cases k <;> simp [HalfPlanePolar.point, edgePoint]

/-- The half circle of radius `1` finishes at the last point of the segment. -/
theorem capArc_one (i : ι) : (M.capArc i ⟨1, self_mem_Ici⟩).1 1 = M.arcs.finish i := by
  rw [arcs_finish]
  refine congrArg (M.cap i) (Subtype.ext ?_)
  ext k
  fin_cases k <;> simp [HalfPlanePolar.point, edgePoint]

variable {M} in
/-- The components of the free boundary are path connected. -/
theorem joinedIn_free {x y : M.free} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    JoinedIn M.free x y := by
  have := M.finite_connectedComponents_free
  refine joinedIn_of_mem_connectedComponentIn M.isClosed_free (fun x hx =>
    TopManifold.boundary_eq_modelBoundary.ge hx.1) x.2 ?_
  rw [connectedComponentIn_eq_image x.2]
  exact ⟨y, ConnectedComponents.coe_eq_coe'.1 h.symm, rfl⟩

variable {M} {S κ : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : C(S, M.carrier)} {c : κ → Strip S}

/-- If the free boundary of a simply connected capped surface has at most two components, all
arcs are constant or cut off a half disc. -/
theorem union_eq_univ_of_simplyConnectedSpace [SimplyConnectedSpace M.carrier]
    (h2 : Nat.card (ConnectedComponents M.free) ≤ 2) (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hji : Injective j) (hjr : range j = M.opened) (hjf : MapsTo j ((𝓡∂ 2).boundary S) M.free)
    (hc : ∀ i, ∃ A ∈ arcClasses c, ∃ r, ArcClass.map j hjf A = .mk (M.capArc i r)) :
    constantArcs ((𝓡∂ 2).boundary S) ∪ arcClasses c = univ := by
  refine eq_univ_of_forall fun A => ?_
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  have hinj := (M.bijective_map_free hj hji hjr hjf).1
  let x : M.free := ⟨j (γ.1 0), hjf γ.2.1⟩
  let y : M.free := ⟨j (γ.1 1), hjf γ.2.2⟩
  by_cases hxy : ConnectedComponents.mk x = ConnectedComponents.mk y
  · refine .inl ⟨⟨γ.1 0, γ.2.1⟩, hinj ?_⟩
    exact ArcClass.mk_eq_mk_of_joinedIn (.refl x.2) (joinedIn_free hxy)
  have := M.finite_connectedComponents_free
  obtain ⟨i, hi⟩ := M.exists_mk_start_ne (h2.antisymm
    ((Finite.one_lt_card_iff_nontrivial (α := ConnectedComponents M.free)).2 ⟨_, _, hxy⟩))
  obtain ⟨A, hA, r, hAr⟩ := hc i
  rw [M.mk_capArc i r ⟨1, self_mem_Ici⟩] at hAr
  have key : ∀ z : M.free, ConnectedComponents.mk z = ConnectedComponents.mk (M.arcs.start i) ∨
      ConnectedComponents.mk z = ConnectedComponents.mk (M.arcs.finish i) := fun z => by
    by_contra! h
    have := Fintype.ofFinite (ConnectedComponents M.free)
    rw [Nat.card_eq_fintype_card] at h2
    exact h2.not_gt (Fintype.two_lt_card_iff.2 ⟨_, _, _, hi, h.1.symm, h.2.symm⟩)
  have h0 := M.capArc_zero i
  have h1 := M.capArc_one i
  rcases key x with hx | hx <;> rcases key y with hy | hy
  · exact absurd (hx.trans hy.symm) hxy
  · refine .inr (hinj (a₁ := .mk γ) (hAr.trans ?_).symm ▸ hA)
    exact ArcClass.mk_eq_mk_of_joinedIn (h0 ▸ joinedIn_free hx.symm) (h1 ▸ joinedIn_free hy.symm)
  · refine .inr (hinj (a₁ := .mk γ) (a₂ := .reverse A) ?_ ▸ reverse_mem_arcClasses hA)
    rw [ArcClass.map_reverse, hAr]
    exact ArcClass.mk_eq_mk_of_joinedIn (γ' := ArcClass.reversePath (M.capArc i ⟨1, self_mem_Ici⟩))
      (by simpa [ArcClass.reversePath, h1] using joinedIn_free hx)
      (by simpa [ArcClass.reversePath, h0] using joinedIn_free hy)
  · exact absurd (hx.trans hy.symm) hxy

/-- **Exceptional surfaces have one filling system**: discs with at most two ends and annuli without
ends. -/
theorem isFillingSystem_iff_eq_univ (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hji : Injective j) (hjr : range j = M.opened) (hjf : MapsTo j ((𝓡∂ 2).boundary S) M.free)
    (hc : ∀ i, ∃ A ∈ arcClasses c, ∃ r, ArcClass.map j hjf A = .mk (M.capArc i r))
    (hcut : ∃ (n : ℕ) (κ : Fin n → Strip S), IsCutSystem κ)
    (hM : SimplyConnectedSpace M.carrier ∧ Nat.card (ConnectedComponents M.free) ≤ 2 ∨
      Surface.IsOfType M.carrier 0 2 0 ∧ M.free = (𝓡∂ 2).boundary M.carrier)
    {A : Set (ArcClass ((𝓡∂ 2).boundary S))} : IsFillingSystem c A ↔ A = univ := by
  have key : ∀ (n : ℕ) (κ : Fin n → Strip S), IsCutSystem κ →
      constantArcs ((𝓡∂ 2).boundary S) ∪ arcClasses c ∪ arcClasses κ = univ := fun n κ hκ => by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hM
    · rw [union_eq_univ_of_simplyConnectedSpace h2 hj hji hjr hjf hc, univ_union]
    · have hr : range j = univ := by
        refine hjr.trans (eq_univ_of_forall fun x hx => ?_)
        obtain ⟨i, y, -, rfl⟩ := mem_iUnion.1 hx
        have h3 : M.cap i (edgePoint 0) ∈ M.free := h2 ▸ (by
          rw [← mem_preimage, (M.isLocalDiffeomorph_cap i).preimage_boundary (by simp),
            HalfSpace.mem_boundary_iff]
          simp [edgePoint])
        exact h3.2 i 0 (by norm_num) rfl
      obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType h1 Surface.isOfType_cylinder
      have hje := (hj.isLocalHomeomorph.isOpenEmbedding_of_injective hji).isEmbedding
      rw [union_right_comm, hκ.union_eq_univ_of_annulus ((hje.toHomeomorph.trans
        ((Homeomorph.setCongr hr).trans (Homeomorph.Set.univ _))).trans e), univ_union]
  constructor
  · rintro ⟨n, κ, hκ, rfl⟩
    exact key n κ hκ
  · rintro rfl
    obtain ⟨n, κ, hκ⟩ := hcut
    exact ⟨n, κ, hκ, (key n κ hκ).symm⟩

end CappedSurface

end StatementNotions.OpenModuli
