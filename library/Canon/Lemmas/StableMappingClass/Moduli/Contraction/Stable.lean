/-
The two ends of the contraction of nodal data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ForgetNearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation

/-!
# Stable data and unstable spheres

Connected nodal data of genus `g` with `n` marks, `2 < 2 g + n`, are those of a stable curve, or
some component is a sphere with one or two special points that is left through a node: an unmarked
tail, a bridge between two nodes, or a sphere with one node and one mark.

## Main results

* `StableMappingClass.Moduli.exists_stableNodalCurve_of_stable`
* `StableMappingClass.Moduli.stable_or_unstable_sphere`
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

namespace NodalCurve

variable (C : NodalCurve n)

/-- The marks and branches are different points. -/
theorem injective_special : Injective (Sum.elim C.branch C.mark) :=
  C.injective_branch.sumElim C.injective_mark fun p i h => C.mark_ne_branch i p h.symm

/-- The node pairs are as many as the nodes. -/
theorem ncard_nodePairs_eq : C.nodePairs.ncard = C.nodes := by
  refine (ncard_range_of_injective fun k l h => ?_).trans (Nat.card_fin _)
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact congrArg Prod.fst (C.injective_branch (a₁ := (k, false)) (a₂ := (l, false)) h1)
  · exact congrArg Prod.fst (C.injective_branch (a₁ := (k, false)) (a₂ := (l, true)) h1)

/-- The branches are the points of the node pairs. -/
theorem mem_branchSet_iff_exists_pair {y : C.carrier} :
    y ∈ C.branchSet ↔ ∃ z ∈ C.nodePairs, y ∈ z := by
  constructor
  · rintro ⟨⟨k, b⟩, rfl⟩
    refine ⟨_, ⟨k, rfl⟩, ?_⟩
    cases b
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
  · rintro ⟨_, ⟨k, rfl⟩, hy⟩
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    exacts [⟨(k, false), rfl⟩, ⟨(k, true), rfl⟩]

/-- A continuous two-valued function equal at the two branches of every node is constant on
connected data. -/
theorem constant_of_eq_on_nodes [ConnectedSpace C.Glued] {F : C.carrier → Bool}
    (hF : Continuous F) (h : ∀ k, F (C.node k).1 = F (C.node k).2) (x y : C.carrier) :
    F x = F y :=
  PreconnectedSpace.constant (α := C.Glued) inferInstance
    (f := Quot.lift F fun a b ⟨k, hk⟩ => by
      have := h k
      rw [hk] at this
      exact this)
    (continuous_quot_lift _ hF) (x := Quot.mk _ x) (y := Quot.mk _ y)

end NodalCurve

/-- **Stable data are those of a stable curve**, and stay nearly within. -/
theorem exists_stableNodalCurve_of_stable (C : NodalCurve n) [ConnectedSpace C.Glued]
    (hgenus : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier))
    (hstable : ∀ x, 3 ≤ 2 * Surface.genus (connectedComponent x) +
      (C.specialSet ∩ connectedComponent x).ncard)
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim C.branch C.mark) z) :
    ∃ (C' : StableNodalCurve g n)
      (z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ),
      IsCoordinateSystem (Sum.elim (toNodalCurve C').branch C'.mark) z' ∧
        ∀ (r ε : ℝ) (D : StableNodalCurve g n),
          IsNearlyWithin z r ε D → IsNearlyWithin z' r ε D := by
  have : Nonempty C.carrier :=
    let ⟨q⟩ := ‹ConnectedSpace C.Glued›.toNonempty
    ⟨q.out⟩
  obtain ⟨C', e, hP, hm⟩ := exists_stableNodalCurve g C.nodePairs (finite_range _)
    (by
      rintro _ ⟨k, rfl⟩
      rw [Sym2.mk_isDiag_iff]
      exact C.node_fst_ne_snd k)
    (by
      rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ x hx hx'
      have key : ∀ {k}, x ∈ s((C.node k).1, (C.node k).2) → ∃ b, C.branch (k, b) = x := fun h => by
        rcases Sym2.mem_iff.1 h with h | h
        exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
      obtain ⟨b, hb⟩ := key hx
      obtain ⟨c, hc⟩ := key hx'
      obtain rfl : k = l := congrArg Prod.fst (C.injective_branch (hb.trans hc.symm))
      rfl)
    C.mark C.injective_mark
    (fun i w hw hi => by
      obtain ⟨p, hp⟩ := C.mem_branchSet_iff_exists_pair.2 ⟨w, hw, hi⟩
      exact C.mark_ne_branch i p hp.symm)
    (fun F hF hFP => C.constant_of_eq_on_nodes hF fun k =>
      hFP _ ⟨k, rfl⟩ _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _))
    (by rw [C.ncard_nodePairs_eq]; exact hgenus)
    (fun x => by
      have hsp : range C.mark ∪ {y | ∃ w ∈ C.nodePairs, y ∈ w} = C.specialSet := by
        rw [NodalCurve.specialSet, union_comm]
        exact congrArg (· ∪ _) (Set.ext fun y => C.mem_branchSet_iff_exists_pair.symm)
      rw [hsp]
      exact hstable x)
  obtain ⟨z', hz', hC⟩ := exists_renamed_coordinates hz C.injective_special (biholSymm e)
    (q := Sum.elim (toNodalCurve C').branch C'.mark)
    ((toNodalCurve C').injective_branch.sumElim C'.injective_mark
      fun p i h => C'.mark_ne_branch i p h.symm)
    (by
      refine (Sym2.map.injective e.toEquiv.injective).image_injective ?_
      rw [← range_comp, ← range_comp]
      simp only [comp_def, Sym2.map_mk, Sum.elim_inl, biholSymm, Equiv.apply_symm_apply]
      rw [show (range fun l => s(e.toEquiv (C.branch (l, false)), e.toEquiv (C.branch (l, true)))) =
        Sym2.map e.toEquiv '' C.nodePairs from by rw [NodalCurve.nodePairs, ← range_comp]; rfl, hP]
      rfl)
    fun i => by
      change e.toEquiv.symm (C'.mark i) = C.mark i
      rw [hm, e.toEquiv.symm_apply_apply]
  exact ⟨C', z', hz', fun r ε D ⟨h, hh⟩ => ⟨_, hC r ε D h hh⟩⟩

/-- **Connected data that are not stable have a sphere to contract**: a component of genus zero
whose special points are one branch, two branches of different nodes, or a branch and a mark, the
partners of the branches lying outside. -/
theorem stable_or_unstable_sphere (C : NodalCurve n) [ConnectedSpace C.Glued]
    (h2 : 2 < 2 * g + n)
    (hgenus : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier)) :
    (∀ x, 3 ≤ 2 * Surface.genus (connectedComponent x) +
      (C.specialSet ∩ connectedComponent x).ncard) ∨
    ∃ x, Surface.genus (connectedComponent x) = 0 ∧ ∃ k b,
      C.branch (k, !b) ∉ connectedComponent x ∧
      (C.specialSet ∩ connectedComponent x = {C.branch (k, b)} ∨
        (∃ l c, k ≠ l ∧ C.branch (l, !c) ∉ connectedComponent x ∧
          C.specialSet ∩ connectedComponent x = {C.branch (k, b), C.branch (l, c)}) ∨
        ∃ i, C.specialSet ∩ connectedComponent x = {C.branch (k, b), C.mark i}) := by
  classical
  by_contra! hcon
  obtain ⟨⟨x, hx⟩, hno⟩ := hcon
  set K := connectedComponent x
  have hKc : IsClopen K :=
    haveI := ChartedSpace.locallyConnectedSpace ℂ C.carrier
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hfin : (C.specialSet ∩ K).Finite := C.finite_specialSet.inter_of_left _
  -- the component is left through a node
  obtain ⟨k, b, hb, hb'⟩ : ∃ k b, C.branch (k, b) ∈ K ∧ C.branch (k, !b) ∉ K := by
    by_contra! hin
    have hF : Continuous K.boolIndicator := (continuous_boolIndicator_iff_isClopen K).2 hKc
    have hu : K = univ := eq_univ_of_forall fun y => (Set.mem_iff_boolIndicator _ _).2 (by
      rw [C.constant_of_eq_on_nodes hF (fun k => ?_) y x, ← Set.mem_iff_boolIndicator]
      · exact mem_connectedComponent
      · by_cases h1 : (C.node k).1 ∈ K
        · rw [(Set.mem_iff_boolIndicator _ _).1 h1,
            (Set.mem_iff_boolIndicator _ _).1 (show (C.node k).2 ∈ K from hin k false h1)]
        · rw [(Set.notMem_iff_boolIndicator _ _).1 h1, (Set.notMem_iff_boolIndicator _ _).1
            fun (h2 : (C.node k).2 ∈ K) => h1 (show (C.node k).1 ∈ K from hin k true h2)])
    have : ConnectedSpace C.carrier :=
      connectedSpace_iff_univ.2 (hu ▸ isConnected_connectedComponent)
    obtain ⟨hs, hc⟩ := sum_genus_of_connected (X := C.carrier)
    rw [hs, hc] at hgenus
    have hcard : C.specialSet.ncard = 2 * C.nodes + n := by
      have : C.specialSet = range (Sum.elim C.branch C.mark) := by
        rw [Sum.elim_range]
        rfl
      rw [this, ncard_range_of_injective C.injective_special, Nat.card_sum, Nat.card_prod,
        Nat.card_fin, Nat.card_fin]
      simp [mul_comm]
    rw [show Surface.genus K = Surface.genus C.carrier from genus_eq_of_homeomorph
      ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _)), hu, inter_univ, hcard] at hx
    omega
  have hbS : C.branch (k, b) ∈ C.specialSet ∩ K := ⟨.inl (mem_range_self _), hb⟩
  have hpos : 1 ≤ (C.specialSet ∩ K).ncard := (ncard_pos hfin).2 ⟨_, hbS⟩
  have hg : Surface.genus K = 0 := by omega
  obtain ⟨h1, h2', h3⟩ := hno x hg k b hb'
  rcases (by omega : (C.specialSet ∩ K).ncard = 1 ∨ (C.specialSet ∩ K).ncard = 2) with hc | hc
  · obtain ⟨u, hu⟩ := ncard_eq_one.1 hc
    exact h1 (by rw [hu]; simpa [hu, eq_comm] using hbS)
  obtain ⟨u, v, huv, hS⟩ := ncard_eq_two.1 hc
  obtain ⟨w, hw, hS⟩ : ∃ w, w ≠ C.branch (k, b) ∧ C.specialSet ∩ K = {C.branch (k, b), w} := by
    rcases (show C.branch (k, b) = u ∨ C.branch (k, b) = v by simpa [hS] using hbS) with rfl | rfl
    exacts [⟨v, huv.symm, hS⟩, ⟨u, huv, hS.trans (pair_comm _ _)⟩]
  obtain ⟨hwS, hwK⟩ : w ∈ C.specialSet ∩ K := by simp [hS]
  rcases hwS with ⟨⟨l, c⟩, rfl⟩ | ⟨i, rfl⟩
  · have hkl : k ≠ l := by
      rintro rfl
      have : c = !b := by cases b <;> cases c <;> first | rfl | exact absurd rfl hw
      exact hb' (this ▸ hwK)
    refine h2' l c hkl (fun hin => ?_) hS
    have : C.branch (l, !c) ∈ ({C.branch (k, b), C.branch (l, c)} : Set _) :=
      hS ▸ ⟨.inl (mem_range_self _), hin⟩
    rcases this with h | h
    · exact hkl (congrArg Prod.fst (C.injective_branch h)).symm
    · exact absurd (congrArg Prod.snd (C.injective_branch h)) (by cases c <;> simp)
  · exact h3 i hS

end StableMappingClass.Moduli
