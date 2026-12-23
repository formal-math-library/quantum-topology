/-
The states of a banded graph with given diagrams have one class, and the coloured graph one skein.
-/
import Canon.Lemmas.Skein.StripGraph.CellHomotopy
import Canon.Lemmas.Skein.StripGraph.Cells
import Canon.Lemmas.Skein.StripGraph.Chords
import Canon.Lemmas.Skein.StripGraph.HomotopyInvariant
import Canon.Lemmas.Skein.StripGraph.Matching
import Canon.Lemmas.Skein.StripGraph.StateExists

/-!
# States with the same diagrams have the same class

A state of a coloured banded graph consists of arcs in the strips, paired as the diagrams pair
them, and of arcs in the discs without crossings and turnbacks.  In a disc this determines the
pairing: there are at most three groups of ends, each consecutive on the circle, and they have
only one noncrossing matching.  So two framed states with the same diagrams are homotopic, and
they have the same class if homotopic systems of curves have (`Skein.HomotopyInvariant`).  For
every choice of diagrams a state exists, so the sum defining the element of the graph has exactly
one value.

## Main results

* `Skein.StripGraph.component_inter_vertexPoints_eq`: in a disc the pairing is forced.
* `Skein.HomotopyInvariant.mk_eq_of_isState`: two framed states of the same diagrams have one
  class.
* `Skein.HomotopyInvariant.existsUnique_isColouredSkein`: there is exactly one element of the
  coloured graph.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Skein.StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C C' : Set F}

/-- A state contains the ends of the strands, and they lie on the discs of their vertices. -/
theorem endPoint_mem_of_isState (hC : G.IsState colour D C) (e : Fin nE) (b : Bool)
    (k : Fin (colour e)) :
    G.endPoint colour e b k ∈ C ∧ G.endPoint colour e b k ∈ G.disc (G.ends e b) :=
  ⟨((hC.2.1 e b).symm ▸ mem_range_self k :
      G.endPoint colour e b k ∈ C ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1).1,
    G.strip_end_mem_disc e b (Ioo_subset_Icc_self (cableCentre_mem_Ioo k))⟩

/-- The marked points of a cell, a disc or a strip. -/
theorem marked_subset_of_isState (hC : G.IsState colour D C) : ∀ c : Fin nV ⊕ Fin nE,
    c.elim (G.vertexPoints colour) (fun e => range (G.diagramPoint colour e)) ⊆
      C ∩ c.elim G.disc (fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  rintro (v | e)
  · rintro _ ⟨h, hh, k, rfl⟩
    obtain ⟨h1, h2⟩ := endPoint_mem_of_isState hC h.1 h.2 k
    exact ⟨h1, (Finset.mem_filter.1 hh).2 ▸ h2⟩
  · rintro _ ⟨(k | k), rfl⟩
    · exact ⟨(endPoint_mem_of_isState hC e false k).1, G.endPoint_mem_strip colour e false k⟩
    · exact ⟨(endPoint_mem_of_isState hC e true k).1, G.endPoint_mem_strip colour e true k⟩

/-- Every piece of a state in a cell has two marked points. -/
theorem exists_pair_of_isState (hC : G.IsState colour D C) : ∀ c : Fin nV ⊕ Fin nE,
    ∀ x ∈ C ∩ c.elim G.disc (fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)), ∃ a b, a ≠ b ∧
      connectedComponentIn (C ∩ c.elim G.disc (fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))) x ∩
        c.elim (G.vertexPoints colour) (fun e => range (G.diagramPoint colour e)) = {a, b} := by
  rintro (v | e) x hx
  · obtain ⟨h, -, h', -, hne, k, k', hk⟩ := hC.2.2.2 v x hx
    exact ⟨_, _, fun he => hne ((G.endPoint_eq_iff colour).1 he).1, hk⟩
  · obtain ⟨a, ha⟩ := hC.2.2.1 e x hx
    exact ⟨_, _, fun he => (D e).2.2.1 a (G.diagramPoint_injective colour e he).symm, ha⟩

/-- Two cells share only marked points of a state. -/
theorem inter_cells_subset_of_isState (hC : G.IsState colour D C) :
    ∀ c c' : Fin nV ⊕ Fin nE, c ≠ c' →
      C ∩ c.elim G.disc (fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∩
          c'.elim G.disc (fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) ⊆
        c.elim (G.vertexPoints colour) (fun e => range (G.diagramPoint colour e)) := by
  rintro (v | e) (w | e') hne x ⟨⟨hxC, hx⟩, hx'⟩
  · exact absurd hx' (Set.disjoint_left.1 (G.disjoint_disc v w fun h => hne (congrArg _ h)) hx)
  · obtain ⟨b, k, hb, rfl⟩ := G.eq_endPoint_of_mem_strip_inter_disc hC hxC hx' hx
    exact ⟨(e', b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, k, rfl⟩
  · obtain ⟨b, k, -, rfl⟩ := G.eq_endPoint_of_mem_strip_inter_disc hC hxC hx hx'
    cases b
    · exact ⟨Sum.inl k, rfl⟩
    · exact ⟨Sum.inr k, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨q', hq', hqq⟩ := hx'
    exact absurd (congrArg _ (G.strip_injective e e' q hq q' hq' hqq.symm).1) hne

/-- The cells cover a state. -/
theorem subset_iUnion_cells_of_isState (hC : G.IsState colour D C) :
    C ⊆ ⋃ c : Fin nV ⊕ Fin nE,
      c.elim G.disc (fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) := fun x hx => by
  rcases hC.1 hx with h | h
  · obtain ⟨v, hv⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨Sum.inl v, hv⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨Sum.inr e, he⟩

/-- Every marked point belongs to two cells. -/
theorem exists_other_cell (c : Fin nV ⊕ Fin nE) {p : F}
    (hp : p ∈ c.elim (G.vertexPoints colour) fun e => range (G.diagramPoint colour e)) :
    ∃ c', c' ≠ c ∧
      p ∈ c'.elim (G.vertexPoints colour) fun e => range (G.diagramPoint colour e) := by
  rcases c with v | e
  · obtain ⟨⟨e, b⟩, -, k, rfl⟩ := hp
    refine ⟨Sum.inr e, Sum.inr_ne_inl, ?_⟩
    cases b
    · exact ⟨Sum.inl k, rfl⟩
    · exact ⟨Sum.inr k, rfl⟩
  · obtain ⟨(k | k), rfl⟩ := hp
    · exact ⟨Sum.inl (G.ends e false), Sum.inl_ne_inr, (e, false),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, k, rfl⟩
    · exact ⟨Sum.inl (G.ends e true), Sum.inl_ne_inr, (e, true),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, k, rfl⟩

/-- The marked points are finitely many. -/
theorem finite_marked (c : Fin nV ⊕ Fin nE) :
    (c.elim (G.vertexPoints colour) fun e => range (G.diagramPoint colour e)).Finite := by
  rcases c with v | e
  · refine (finite_range fun i : Σ h : Fin nE × Bool, Fin (colour h.1) =>
      G.endPoint colour i.1.1 i.1.2 i.2).subset ?_
    rintro _ ⟨h, -, k, rfl⟩
    exact ⟨⟨h, k⟩, rfl⟩
  · exact finite_range _

/-- In a strip a state joins the ends of the strands as its diagram does. -/
theorem component_inter_eq_pair (hC : G.IsState colour D C) (e : Fin nE)
    (c : Fin (colour e) ⊕ Fin (colour e)) :
    connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.diagramPoint colour e c) ∩
        range (G.diagramPoint colour e) =
      {G.diagramPoint colour e c, G.diagramPoint colour e ((D e).1 c)} := by
  have hmem := marked_subset_of_isState hC (Sum.inr e) (mem_range_self c)
  obtain ⟨a, ha⟩ := hC.2.2.1 e _ hmem
  have hc : G.diagramPoint colour e c ∈
      ({G.diagramPoint colour e a, G.diagramPoint colour e ((D e).1 a)} : Set F) :=
    ha ▸ ⟨mem_connectedComponentIn hmem, mem_range_self c⟩
  rcases hc with h | h
  · obtain rfl := G.diagramPoint_injective colour e h
    exact ha
  · have hca : c = (D e).1 a := G.diagramPoint_injective colour e h
    have hac : (D e).1 c = a := hca ▸ (D e).2.1 a
    rw [ha, hac, ← hca, pair_comm]

/-- In a strip two states with the same diagram pair the marked points in the same way. -/
theorem component_inter_diagramPoint_eq (hC : G.IsState colour D C)
    (hC' : G.IsState colour D C') (e : Fin nE) {p : F}
    (hp : p ∈ range (G.diagramPoint colour e)) :
    connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) p ∩
        range (G.diagramPoint colour e) =
      connectedComponentIn (C' ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) p ∩
        range (G.diagramPoint colour e) := by
  obtain ⟨c, rfl⟩ := hp
  rw [component_inter_eq_pair hC, component_inter_eq_pair hC']

/-- Of four ends of strands at a vertex two belong to one half-edge. -/
theorem exists_fst_eq_of_four {v : Fin nV} (a b c d : Σ h : G.halfEdges v, Fin (colour h.1.1)) :
    a.1 = b.1 ∨ a.1 = c.1 ∨ a.1 = d.1 ∨ b.1 = c.1 ∨ b.1 = d.1 ∨ c.1 = d.1 := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hcard := G.valence_le v
  have : Finset.card {a.1.1, b.1.1, c.1.1, d.1.1} ≤ 3 := by
    refine (Finset.card_le_card (t := G.halfEdges v) ?_).trans hcard
    simp [Finset.insert_subset_iff, a.1.2, b.1.2, c.1.2, d.1.2]
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
    Finset.card_insert_of_notMem (by simp [h4, h5]),
    Finset.card_pair (by simp [h6])] at this
  omega

section Framed

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- The curves under a framed state, of period one. -/
theorem exists_loops_of_framedLink {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → F), (∀ i, Continuous (γ i)) ∧
      (∀ i, Function.Periodic (γ i) 1) ∧
      (∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k) ∧ C = ⋃ i, range (γ i) := by
  obtain ⟨n, b, hb, hset⟩ := L.exists_bands
  obtain ⟨γ, hγ, hγp, -, hγi, hγC⟩ :=
    exists_curves_of_prod_Icc_eq_bandSet hb (hL.symm.trans hset) one_ne_zero
  refine ⟨n, γ, fun i => (hγ i).continuous, hγp, fun i j s t h => ?_, hγC⟩
  obtain ⟨h1, k, hk⟩ := hγi i j s t h
  exact ⟨h1, k, by simpa using hk⟩

/-- The partner of an end of a strand in a disc, and the fact that pairs do not cross, read in
any parameter of a cell containing the disc, on whose circle the ends lie. -/
theorem exists_partner (hC : G.IsState colour D C)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    {v : Fin nV} {φ : ℂ → F} (hφ : ContinuousOn φ (closedBall 0 1))
    (hinj : InjOn φ (closedBall 0 1)) (hdisc : G.disc v ⊆ φ '' closedBall 0 1)
    (hnorm : ∀ h ∈ G.halfEdges v, ∀ k, ‖Function.invFunOn φ (closedBall 0 1)
      (G.endPoint colour h.1 h.2 k)‖ = 1) {u : ℂ}
    (hu : ‖u‖ = 1) {key : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → ℝ}
    (hkey : ∀ i, key i = (u * Function.invFunOn φ (closedBall 0 1)
      (G.endPoint colour i.1.1.1 i.1.1.2 i.2)).arg) (hkinj : Function.Injective key) :
    ∃ f : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → Σ h : G.halfEdges v, Fin (colour h.1.1),
      (∀ i, f (f i) = i) ∧ (∀ i, (f i).1 ≠ i.1) ∧
      (∀ i, connectedComponentIn (C ∩ G.disc v) (G.endPoint colour i.1.1.1 i.1.1.2 i.2) ∩
          G.vertexPoints colour v =
        {G.endPoint colour i.1.1.1 i.1.1.2 i.2,
          G.endPoint colour (f i).1.1.1 (f i).1.1.2 (f i).2}) ∧
      ∀ a c, c ≠ a → c ≠ f a → 0 < (key c - key a) * (key c - key (f a)) *
        ((key (f c) - key a) * (key (f c) - key (f a))) := by
  set χ := Function.invFunOn φ (closedBall (0 : ℂ) 1)
  let pt : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → F := fun i =>
    G.endPoint colour i.1.1.1 i.1.1.2 i.2
  have hpt : Function.Injective pt := by
    rintro ⟨⟨h, hh⟩, k⟩ ⟨⟨h', hh'⟩, k'⟩ he
    obtain ⟨he1, he2⟩ := (G.endPoint_eq_iff colour).1 he
    obtain rfl : h = h' := he1
    obtain rfl := Fin.ext he2
    rfl
  have hptP : ∀ i, pt i ∈ G.vertexPoints colour v := fun i => ⟨i.1.1, i.1.2, i.2, rfl⟩
  have hptK : ∀ i, pt i ∈ C ∩ G.disc v := fun i =>
    marked_subset_of_isState hC (Sum.inl v) (hptP i)
  have hex : ∀ i, ∃ j : Σ h : G.halfEdges v, Fin (colour h.1.1), j.1 ≠ i.1 ∧
      connectedComponentIn (C ∩ G.disc v) (pt i) ∩ G.vertexPoints colour v = {pt i, pt j} := by
    intro i
    obtain ⟨h, hh, h', hh', hne, k, k', hk⟩ := hC.2.2.2 v _ (hptK i)
    have hmem : pt i ∈ ({G.endPoint colour h.1 h.2 k, G.endPoint colour h'.1 h'.2 k'} : Set F) :=
      hk ▸ ⟨mem_connectedComponentIn (hptK i), hptP i⟩
    rcases hmem with h1 | h1
    · refine ⟨⟨⟨h', hh'⟩, k'⟩, fun he => hne ?_, by rw [hk, h1]⟩
      exact ((G.endPoint_eq_iff colour).1 h1).1.symm.trans (congrArg Subtype.val he).symm
    · refine ⟨⟨⟨h, hh⟩, k⟩, fun he => hne ?_, by rw [hk, mem_singleton_iff.1 h1, pair_comm]⟩
      exact (congrArg Subtype.val he).trans ((G.endPoint_eq_iff colour).1 h1).1
  choose f hf1 hf2 using hex
  have hcompf : ∀ i, connectedComponentIn (C ∩ G.disc v) (pt (f i)) =
      connectedComponentIn (C ∩ G.disc v) (pt i) := fun i => by
    have h : pt (f i) ∈ connectedComponentIn (C ∩ G.disc v) (pt i) ∩ G.vertexPoints colour v :=
      (hf2 i).symm ▸ mem_insert_of_mem _ rfl
    exact (connectedComponentIn_eq h.1).symm
  have hff : ∀ i, f (f i) = i := fun i => by
    have h : pt (f (f i)) ∈ ({pt i, pt (f i)} : Set F) := by
      rw [← hf2 i, ← hcompf i, hf2 (f i)]
      exact mem_insert_of_mem _ rfl
    rcases h with h | h
    · exact hpt h
    · exact absurd (congrArg Sigma.fst (hpt h)) (hf1 (f i))
  refine ⟨f, hff, hf1, hf2, fun a c hca hcfa => ?_⟩
  obtain ⟨n, γ, hγ, hγp, hγi, hγC⟩ := exists_loops_of_framedLink hL
  have hclosed : ∀ k : Fin nV ⊕ Fin nE,
      IsClosed (k.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    rintro (w | e)
    · obtain ⟨h⟩ := G.disc_homeomorph w
      have : CompactSpace (G.disc w) := h.symm.compactSpace
      exact (isCompact_iff_compactSpace.2 this).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (G.contMDiffOn_strip e).continuousOn).isClosed
  have harc : ∀ i, Jordan.IsArc (connectedComponentIn (C ∩ G.disc v) (pt i)) (pt i) (pt (f i)) :=
    fun i => isArc_component_of_cells (k := Sum.inl v) (x := pt i) hγ hγp hγi hγC hclosed
      finite_marked (subset_iUnion_cells_of_isState hC) (marked_subset_of_isState hC)
      (inter_cells_subset_of_isState hC) (fun k p hp => exists_other_cell k hp)
      (exists_pair_of_isState hC)
      (fun he => hf1 i (congrArg Sigma.fst (hpt he)).symm) (hf2 i)
  have hsub : ∀ i, connectedComponentIn (C ∩ G.disc v) (pt i) ⊆ φ '' closedBall 0 1 := fun i =>
    ((connectedComponentIn_subset _ _).trans inter_subset_right).trans hdisc
  have hχc := Jordan.continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hφ hinj
  have hpath : ∀ i, IsPathConnected (χ '' connectedComponentIn (C ∩ G.disc v) (pt i)) := by
    intro i
    obtain ⟨g, hg, -, himg, -, -⟩ := harc i
    rw [← himg]
    exact (((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image' hg).image'
      (hχc.mono (himg.symm ▸ hsub i))
  have hnorm' : ∀ i, ‖χ (pt i)‖ = 1 := fun i => hnorm i.1.1 i.1.2 i.2
  rcases lt_trichotomy 0 ((key c - key a) * (key c - key (f a)) *
      ((key (f c) - key a) * (key (f c) - key (f a)))) with h | h | h
  · exact h
  · rcases mul_eq_zero.1 h.symm with h | h <;> rcases mul_eq_zero.1 h with h | h
    · exact absurd (hkinj (sub_eq_zero.1 h)) hca
    · exact absurd (hkinj (sub_eq_zero.1 h)) hcfa
    · exact absurd (by rw [← hkinj (sub_eq_zero.1 h), hff]) hcfa
    · exact absurd (by rw [← hff c, hkinj (sub_eq_zero.1 h), hff]) hca
  · exfalso
    simp only [hkey] at h
    have hball : ∀ i, χ '' connectedComponentIn (C ∩ G.disc v) (pt i) ⊆ closedBall 0 1 := by
      rintro i _ ⟨x, hx, rfl⟩
      exact Function.invFunOn_mem (hsub i hx)
    have hin : ∀ i, χ (pt (f i)) ∈ χ '' connectedComponentIn (C ∩ G.disc v) (pt i) := fun i =>
      mem_image_of_mem _ (harc i).right_mem
    obtain ⟨z, ⟨x, hx, rfl⟩, y, hy, hyx⟩ := inter_nonempty_of_linked hu (hnorm' a)
      (hnorm' (f a)) (hnorm' c) (hnorm' (f c)) h (hpath a) (hpath c) (hball a) (hball c)
      (mem_image_of_mem _ (harc a).left_mem) (hin a)
      (mem_image_of_mem _ (harc c).left_mem) (hin c)
    have hxy : y = x := by
      rw [← Function.invFunOn_eq (hsub c hy), ← Function.invFunOn_eq (hsub a hx)]
      exact congrArg φ hyx
    subst hxy
    have heq : connectedComponentIn (C ∩ G.disc v) (pt a) =
        connectedComponentIn (C ∩ G.disc v) (pt c) :=
      (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm
    have hc : pt c ∈ ({pt a, pt (f a)} : Set F) := by
      rw [← hf2 a, heq]
      exact ⟨mem_connectedComponentIn (hptK c), hptP c⟩
    rcases hc with h1 | h1
    · exact hca (hpt h1)
    · exact hcfa (hpt h1)

/-- **In a disc the pairing of a state is forced.** -/
theorem component_inter_vertexPoints_eq (hC : G.IsState colour D C)
    (hC' : G.IsState colour D C') {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (hL' : (L' : Set (F × ℝ)) = C' ×ˢ Icc (-1 : ℝ) 1) (v : Fin nV) {p : F}
    (hp : p ∈ G.vertexPoints colour v) :
    connectedComponentIn (C ∩ G.disc v) p ∩ G.vertexPoints colour v =
      connectedComponentIn (C' ∩ G.disc v) p ∩ G.vertexPoints colour v := by
  obtain ⟨φ, hφ, hinj, him, hd⟩ := G.exists_disc_param v
  obtain ⟨u, hu, hkinj, hcon, -⟩ := G.exists_vertex_key colour hφ hinj him hd
  have hnorm := G.norm_endPoint_eq_one colour him hd
  obtain ⟨f, hff, hf1, hf2, hfc⟩ :=
    exists_partner hC hL hφ hinj him.superset hnorm hu (fun _ => rfl) hkinj
  obtain ⟨f', hff', hf1', hf2', hfc'⟩ :=
    exists_partner hC' hL' hφ hinj him.superset hnorm hu (fun _ => rfl) hkinj
  obtain rfl : f = f' := noncrossing_matching_unique (grp := Sigma.fst) hkinj hcon
    exists_fst_eq_of_four hff hf1 hfc hff' hf1' hfc'
  obtain ⟨h, hh, k, rfl⟩ := hp
  exact (hf2 ⟨⟨h, hh⟩, k⟩).trans (hf2' ⟨⟨h, hh⟩, k⟩).symm

/-- **Two framed states of the same diagrams have the same class,** if homotopic systems of curves
have. -/
theorem _root_.Skein.HomotopyInvariant.mk_eq_of_isState {o : Manifold.Orientation (𝓡 2) F}
    {R : Type*} [CommRing R] {A : Rˣ} (hI : HomotopyInvariant o R A)
    (hC : G.IsState colour D C) (hC' : G.IsState colour D C')
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (hL' : (L' : Set (F × ℝ)) = C' ×ˢ Icc (-1 : ℝ) 1) :
    SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A L' := by
  have hparam : ∀ c : Fin nV ⊕ Fin nE, ∃ φ : ℂ → F, ContinuousOn φ (closedBall 0 1) ∧
      InjOn φ (closedBall 0 1) ∧ φ '' closedBall 0 1 =
        c.elim G.disc (fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    rintro (v | e)
    · obtain ⟨φ, h1, h2, h3, -⟩ := G.exists_disc_param v
      exact ⟨φ, h1, h2, h3⟩
    · obtain ⟨φ, h1, h2, h3, -⟩ := G.exists_strip_param e
      exact ⟨φ, h1, h2, h3⟩
  choose φ hφ hinj himg using hparam
  obtain ⟨n, γ, hγ, hγp, hγi, hγC⟩ := exists_loops_of_framedLink hL
  obtain ⟨n', γ', hγ', hγp', hγi', hγC'⟩ := exists_loops_of_framedLink hL'
  have hcl : ∀ c : Fin nV ⊕ Fin nE,
      IsClosed (c.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) := fun c =>
    himg c ▸ ((isCompact_closedBall _ _).image_of_continuousOn (hφ c)).isClosed
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦC⟩ := exists_homotopy_of_cells hγ hγp hγi hγ' hγp' hγi' hγC hγC'
    hφ hinj himg hcl (fun _ => subset_rfl) (π := fun p _ => p)
    (fun c p hp => ⟨continuousOn_const, fun _ _ => (marked_subset_of_isState hC c hp).2, rfl⟩)
    (fun c => image_id' _) (injOn_id _) finite_marked (fun k p hp => exists_other_cell k hp)
    (subset_iUnion_cells_of_isState hC) (subset_iUnion_cells_of_isState hC')
    (marked_subset_of_isState hC) (marked_subset_of_isState hC')
    (inter_cells_subset_of_isState hC) (inter_cells_subset_of_isState hC')
    (exists_pair_of_isState hC) (exists_pair_of_isState hC') (by
      rintro (v | e) p hp <;> rw [image_id']
      · exact component_inter_vertexPoints_eq hC hC' hL hL' v hp
      · exact component_inter_diagramPoint_eq hC hC' e hp)
  exact hI hL hL' hΦ hΦ0 hΦ1 hΦC

/-- An admissibly coloured banded graph has exactly one skein element, if homotopic systems of
curves have the same class. -/
theorem _root_.Skein.HomotopyInvariant.existsUnique_isColouredSkein
    {o : Manifold.Orientation (𝓡 2) F} {A : ℂˣ} (hI : HomotopyInvariant o ℂ A)
    (G : StripGraph F nV nE) (colour : Fin nE → ℕ)
    (hadm : ∀ v, ∀ h ∈ G.halfEdges v, 2 * colour h.1 ≤ ∑ h2 ∈ G.halfEdges v, colour h2.1)
    (heven : ∀ v, Even (∑ h ∈ G.halfEdges v, colour h.1)) :
    ∃! x, G.IsColouredSkein o A colour x := by
  choose C hC L hL using G.exists_isState_framedLink hadm heven
  refine ⟨_, ⟨L, fun D => ⟨C D, hC D, hL D⟩, rfl⟩, ?_⟩
  rintro x ⟨L', hL', rfl⟩
  refine Finset.sum_congr rfl fun D _ => ?_
  obtain ⟨C', hC', hL''⟩ := hL' D
  rw [hI.mk_eq_of_isState hC' (hC D) hL'' (hL D)]

end Framed

end Skein.StripGraph
