import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.EdgeSlamDunk
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# A tree clasper with a disk-leaf is tame

At the root disk-leaf the component of the far half of its edge bounds a disc, so a slam-dunk
removes the pair. The Borromean rings at a node with a removed edge fall apart: the component at
the next end of the node bounds a disc missing the components left, and slam-dunks spread over the
tree in this cyclic order at every node. Everything happens away from a closed set that misses the
associated link and the discs used, which are at the nodes and at the root.

## Main results

* `Canon.GraphClasper.IsTree.attach_ne`
* `Canon.GraphClasper.exists_isTamingMap_eqOn`
* `Canon.GraphClasper.exists_isTamingMap_of_isAdmissible`
-/

noncomputable section

open Set Topology Module Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace Clasper

/-- The box of the hairpin's disc lies in the box. -/
theorem hairpinBox_subset_slab : hairpinBox ⊆ slab := fun _ ⟨h2, ⟨h0, h0'⟩, h1⟩ =>
  ⟨⟨by linarith, h0'⟩, ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩,
    by simp [h2]⟩

end Clasper

namespace GraphClasper

variable {G : GraphClasper o}

/-- The ends of a constituent other than a node are equal. -/
theorem attach_inj_of_ne_node {i k : Fin G.numEdges × Bool}
    (h : (G.attach i).1 = (G.attach k).1) (hk : G.kind (G.attach k).1 ≠ .node) : i = k := by
  have aux : ∀ x y : Σ v, Fin (G.kind v).numEnds, x.1 = y.1 → G.kind y.1 ≠ .node → x = y := by
    rintro ⟨v, a⟩ ⟨w, b⟩ (rfl : v = w) hw
    have : (G.kind v).numEnds = 1 := ClasperModels.numEnds_eq_one hw
    obtain rfl : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
    rfl
  exact G.endEquiv.symm.injective (aux _ _ h hk)

/-- No edge of a tree clasper has both its ends at one constituent. -/
theorem IsTree.attach_ne (h : G.IsTree) (e : Fin G.numEdges) :
    (G.attach (e, false)).1 ≠ (G.attach (e, true)).1 := by
  classical
  intro hloop
  let Γ : SimpleGraph (Fin G.numConstituents) :=
    SimpleGraph.fromRel fun v w => ∃ f, (G.attach (f, false)).1 = v ∧ (G.attach (f, true)).1 = w
  have hΓ : Γ.Connected := by
    have : Nonempty (Fin G.numConstituents) := ⟨⟨0, h.1.1⟩⟩
    refine ⟨fun v w => ?_⟩
    induction h.1.2 v w with
    | refl => rfl
    | @tail x y _ hadj ih =>
      obtain ⟨p, q, hpq⟩ := hadj
      refine ih.trans ?_
      by_cases hxy : x = y
      · exact hxy ▸ .rfl
      refine SimpleGraph.Adj.reachable (SimpleGraph.fromRel_adj _ _ _ |>.2 ⟨hxy, ?_⟩)
      have hx : G.attach (G.endEquiv ⟨x, p⟩) = ⟨x, p⟩ := G.endEquiv.symm_apply_apply _
      have hy : G.attach (G.endEquiv ⟨y, q⟩) = ⟨y, q⟩ := G.endEquiv.symm_apply_apply _
      revert hpq hx hy
      generalize G.endEquiv ⟨x, p⟩ = i
      generalize G.endEquiv ⟨y, q⟩ = k
      obtain ⟨f, b⟩ := i
      obtain ⟨f', b'⟩ := k
      rintro (rfl : f = f') hx hy
      cases b <;> cases b'
      · exact absurd (congrArg Sigma.fst (hx.symm.trans hy)) hxy
      · exact .inl ⟨f, congrArg Sigma.fst hx, congrArg Sigma.fst hy⟩
      · exact .inr ⟨f, congrArg Sigma.fst hy, congrArg Sigma.fst hx⟩
      · exact absurd (congrArg Sigma.fst (hx.symm.trans hy)) hxy
  have hsub : Γ.edgeSet ⊆ (fun f => s((G.attach (f, false)).1, (G.attach (f, true)).1)) ''
      {f | f ≠ e} := by
    intro z hz
    induction z using Sym2.ind with
    | _ v w =>
      obtain ⟨hne, ⟨f, rfl, rfl⟩ | ⟨f, rfl, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1
        ((SimpleGraph.mem_edgeSet Γ).1 hz : Γ.Adj v w)
      · exact ⟨f, fun hf => hne (hf ▸ hloop), rfl⟩
      · exact ⟨f, fun hf => hne (hf ▸ hloop.symm), Sym2.eq_swap⟩
  have hcard : Nat.card {f : Fin G.numEdges | f ≠ e} = G.numEdges - 1 := by
    simp [Finset.filter_ne']
  have h1 := hΓ.card_vert_le_card_edgeSet_add_one
  have h2 := (Nat.card_mono (Set.toFinite _) hsub).trans (Nat.card_image_le (Set.toFinite _))
  rw [Nat.card_fin] at h1
  have := h.2
  have := e.isLt
  omega

/-- The discs of the hairpins of a half of an edge miss the component of a half of another edge,
unless these are at ends of one node of which the second precedes the first. -/
theorem disjoint_halfEdgeImage {i k : Fin G.numEdges × Bool} (hik : i.1 ≠ k.1)
    (hk : G.kind (G.attach i).1 ≠ .leaf)
    (hnext : (G.attach i).1 = (G.attach k).1 →
      ((G.attach k).2 : ℕ) ≠ ((G.attach i).2 + 2) % 3) :
    Disjoint (G.halfEdgeImage i hairpinBox) (G.halfEdgeImage k hairpin) := by
  have hslab : ∀ p ∈ hairpinBox, p ∈ slab ∧ |p 1| < 2 ∧ |p 2| < 2 := by
    rintro p ⟨h2, ⟨h0, h0'⟩, h1⟩
    obtain ⟨ha, hb⟩ := abs_le.1 h1
    exact ⟨⟨⟨by linarith, h0'⟩, ⟨by linarith, by linarith⟩, by simp [h2]⟩, by linarith,
      by simp [h2]⟩
  have hend : ∀ m : Fin G.numEdges × Bool,
      G.endEquiv ⟨(G.attach m).1, (G.attach m).2⟩ = m := fun m => G.endEquiv.apply_symm_apply m
  -- a point of a hairpin's box at a constituent lies in no other edge
  have hmixed : ∀ {m : Fin G.numEdges × Bool} {f : Fin G.numEdges} {q : V}, m.1 ≠ f →
      q ∈ hairpinBox → (G.kind (G.attach m).1 = .leaf → 1 / 4 ≤ q 0 ^ 2 + q 1 ^ 2) →
      G.constituentChart (G.attach m).1 ((G.kind (G.attach m).1).turn (G.attach m).2 q) ∈
        G.edgeChart f '' edgeRegion → False := by
    intro m f q hmf hq hr hmem
    obtain ⟨hq1, hq2, hq3⟩ := hslab q hq
    obtain ⟨hreg, hdom⟩ := Constituent.turn_mem' _ (G.attach m).2 hq1 hr
    obtain ⟨j, hjf, _, ⟨r, hrj, rfl⟩, e'⟩ := by
      simpa only [mem_iUnion] using G.inter_subset _ f ⟨mem_image_of_mem _ hreg, hmem⟩
    have e'' := (G.constituentChart_isPositiveEmbeddingOn _).injOn
      (Constituent.turn_mem _ _ ⟨⟨by linarith [hrj.1.1], hrj.1.2⟩, hrj.2⟩
        (by nlinarith [hrj.1.1, sq_nonneg (r 1)])).2 hdom e'
    obtain ⟨rfl, -⟩ := turn_joint_eq_turn hrj ⟨hq2, hq3⟩ e''
    exact hmf (by rw [← hjf, hend])
  have hedge : ∀ {b : Bool} {q : V}, q ∈ hairpinBox → edgeTurn b q ∈ edgeRegion :=
    fun hq => mem_iUnion.2 ⟨_, mem_image_of_mem _ (hslab _ hq).1⟩
  refine disjoint_left.2 ?_
  rintro x (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    (⟨_, ⟨q, hq, rfl⟩, hqx⟩ | ⟨_, ⟨q, hq, rfl⟩, hqx⟩)
  · change G.constituentChart (G.attach k).1 ((G.kind _).turn (G.attach k).2 q) =
      G.constituentChart (G.attach i).1 ((G.kind _).turn (G.attach i).2 p) at hqx
    obtain ⟨hp1, -, -⟩ := hslab p hp
    obtain ⟨hpr, hpd⟩ := Constituent.turn_mem' _ (G.attach i).2 hp1 fun h => absurd h hk
    have hne : G.attach i ≠ G.attach k := fun h => hik (by rw [G.endEquiv.symm.injective h])
    revert hqx hpr hpd hnext hne
    generalize G.attach i = X
    generalize G.attach k = Y
    obtain ⟨v, a⟩ := X
    obtain ⟨w, c⟩ := Y
    intro hnext hqx hpr hpd hne
    obtain ⟨hqb, hq2⟩ := hairpin_bounds hq
    obtain ⟨hqr, hqd⟩ := (G.kind w).turn_mem c (hslab q hqb).1 hq2.le
    obtain rfl : v = w := by
      by_contra hvw
      exact disjoint_left.1 (G.constituents_disjoint hvw) (mem_image_of_mem _ hpr) ⟨_, hqr, hqx⟩
    have e := (G.constituentChart_isPositiveEmbeddingOn v).injOn hqd hpd hqx
    rw [Constituent.turn_eq, Constituent.turn_eq] at e
    have key : ∀ s t : Fin 3, s ≠ t → (t : ℕ) ≠ (s + 2) % 3 → t = s + 1 := by decide
    have hca := key (Fin.castLE (G.kind v).numEnds_le a) (Fin.castLE (G.kind v).numEnds_le c)
      (fun h => hne (congrArg (Sigma.mk v) (Fin.castLE_injective _ h))) (hnext rfl)
    rw [hca] at e
    set s := Fin.castLE (G.kind v).numEnds_le a
    have h1 := congrArg (fun r : V => r (s + 2)) e
    have h2 := congrArg (fun r : V => r (s + 1)) e
    simp only [nodeTurn, add_sub_cancel_left, sub_self,
      show s + 2 - (s + 1) = 1 by rw [add_sub_add_left_eq_sub]; rfl] at h1 h2
    rw [hp.1] at h1
    have h3 := eq_of_mem_of_height_eq_zero hq h1
    linarith [(abs_le.1 hp.2.2).1]
  · exact hmixed hik hp (fun h => absurd h hk)
      (hqx ▸ mem_image_of_mem _ (hedge (hairpin_bounds hq).1))
  · exact hmixed (Ne.symm hik) (hairpin_bounds hq).1 (fun _ => (hairpin_bounds hq).2.le)
      ⟨_, hedge hp, hqx.symm⟩
  · exact disjoint_left.1 (G.edges_disjoint hik) (mem_image_of_mem _ (hedge hp))
      ⟨_, hedge (hairpin_bounds hq).1, hqx⟩

variable [T2Space M]

/-- The components of the associated link are disjoint closed sets. -/
theorem halfEdgeImage_hairpin_props (G : GraphClasper o) :
    (∀ i, IsClosed (G.halfEdgeImage i hairpin)) ∧
      Pairwise fun i k => Disjoint (G.halfEdgeImage i hairpin) (G.halfEdgeImage k hairpin) := by
  obtain ⟨τ, hl, hτ⟩ := G.exists_isSurgeryLink
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · rw [← (hτ i).2.1, coreCircle]
    exact (isCompact_range ((hl.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  · show Disjoint _ _
    rw [← (hτ i).2.1, ← (hτ k).2.1]
    exact (hl.disjoint hik).mono (coreCircle_subset_range _) (coreCircle_subset_range _)

end GraphClasper

namespace IsFramedSurgeryGluing

/-- Surgery on no components gives the manifold back by the identity. -/
theorem of_isEmpty {κ : Type*} [IsEmpty κ]
    (τ σ : κ → Circle × ℂ → M) : IsFramedSurgeryGluing o o τ σ id where
  link := ⟨isEmptyElim, fun a => isEmptyElim a, inferInstance⟩
  newTube_isOpenEmbedding := isEmptyElim
  newTube_isLocalDiffeomorph := isEmptyElim
  newTube_disjoint := fun a => isEmptyElim a
  contMDiffOn := contMDiffOn_id
  injOn := injective_id.injOn
  image_compl := by simp
  orientation := fun p _ => preservesOrientationAt_id p
  gluing := isEmptyElim

variable [T2Space M] {κ μ : Type*} {τ σ : κ → Circle × ℂ → M} {τ' σ' : μ → Circle × ℂ → M}
  {ψ φ : M → M}

/-- Surgeries on two links which give the manifold back, the first map fixing the tubes of the
second link, combine to such a surgery on both. -/
theorem combine_of_fixed (h : IsFramedSurgeryGluing o o τ σ ψ)
    (h' : IsFramedSurgeryGluing o o τ' σ' φ)
    (hd : ∀ a b, Disjoint (range (τ a)) (range (τ' b))) (hfix : ∀ b q, ψ (τ' b q) = τ' b q) :
    ∃ σ'', IsFramedSurgeryGluing o o (Sum.elim τ τ') σ'' (φ ∘ ψ) := by
  have hlink : IsFramedLinkTubes o (Sum.elim τ τ') := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · cases x with
      | inl a => exact h.link.tube a
      | inr b => exact h'.link.tube b
    · rintro (a | b) (a' | b') hne
      · exact h.link.disjoint fun e => hne (congrArg _ e)
      · exact hd a b'
      · exact (hd a' b).symm
      · exact h'.link.disjoint fun e => hne (congrArg _ e)
    · have := h.link.finite
      have := h'.link.finite
      exact inferInstance
  exact ⟨_, h.combine hlink
    ((show (fun b => ψ ∘ τ' b) = τ' from funext fun b => funext (hfix b)).symm ▸ h')⟩

end IsFramedSurgeryGluing

namespace GraphClasper

variable [T2Space M] {G : GraphClasper o}

omit [T2Space M] in
/-- Some edges of a tree clasper being removed, one of the others has at one end the root or a
node at which the end before it is removed. -/
theorem IsTree.exists_next_edge (h : G.IsTree) {r : Fin G.numConstituents}
    (hr : G.kind r ≠ .node) {P : Finset (Fin G.numEdges)} (hP : P ≠ Finset.univ) :
    ∃ e b, e ∉ P ∧ ((G.attach (e, b)).1 = r ∨ G.kind (G.attach (e, b)).1 = .node) ∧
      ∀ f ∉ P, f ≠ e → ∀ c, (G.attach (e, b)).1 = (G.attach (f, c)).1 →
        ((G.attach (f, c)).2 : ℕ) ≠ ((G.attach (e, b)).2 + 2) % 3 := by
  classical
  obtain rfl | hne := P.eq_empty_or_nonempty
  · let a : Fin (G.kind r).numEnds := ⟨0, by rw [ClasperModels.numEnds_eq_one hr]; norm_num⟩
    refine ⟨(G.endEquiv ⟨r, a⟩).1, (G.endEquiv ⟨r, a⟩).2, by simp, ?_⟩
    have ha : G.attach (G.endEquiv ⟨r, a⟩) = ⟨r, a⟩ := G.endEquiv.symm_apply_apply _
    rw [Prod.mk.eta, ha]
    refine ⟨.inl rfl, fun f _ hf c hfc => absurd ?_ hf⟩
    exact congrArg Prod.fst (attach_inj_of_ne_node (i := (f, c)) (k := G.endEquiv ⟨r, a⟩)
      (by rw [ha]; exact hfc.symm) (by rw [ha]; exact hr))
  obtain ⟨x, p, q, hp, hq⟩ : ∃ x : Fin G.numConstituents, ∃ p q : Fin (G.kind x).numEnds,
      (G.endEquiv ⟨x, p⟩).1 ∈ P ∧ (G.endEquiv ⟨x, q⟩).1 ∉ P := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ x, (∃ p, (G.endEquiv ⟨x, p⟩).1 ∈ P) → ∀ q, (G.endEquiv ⟨x, q⟩).1 ∈ P :=
      fun x ⟨p, hp⟩ q => hcon x p q hp
    have hspread : ∀ x y, G.InSameComponent x y → (∀ q, (G.endEquiv ⟨x, q⟩).1 ∈ P) →
        ∀ q, (G.endEquiv ⟨y, q⟩).1 ∈ P := by
      intro x y hxy hx
      induction hxy with
      | refl => exact hx
      | @tail z w _ hadj ih =>
        obtain ⟨p, q, hpq⟩ := hadj
        exact hall w ⟨q, hpq ▸ ih p⟩
    obtain ⟨f, hf⟩ := hne
    have hat : ∀ i, G.endEquiv ⟨(G.attach i).1, (G.attach i).2⟩ = i := fun i =>
      G.endEquiv.apply_symm_apply i
    refine hP (Finset.eq_univ_of_forall fun e => ?_)
    have := hspread _ _ (h.1.2 (G.attach (f, false)).1 (G.attach (e, false)).1)
      (hall _ ⟨(G.attach (f, false)).2, by rwa [hat]⟩) (G.attach (e, false)).2
    rwa [hat] at this
  have hx : G.kind x = .node := by
    by_contra hx
    have : (G.kind x).numEnds = 1 := ClasperModels.numEnds_eq_one hx
    exact hq ((show p = q from Fin.ext (by omega)) ▸ hp)
  have h3 : (G.kind x).numEnds = 3 := by rw [hx]; rfl
  let R : Fin 3 → Bool := fun j => decide ((G.endEquiv ⟨x, j.cast h3.symm⟩).1 ∈ P)
  obtain ⟨j, hj, hj2⟩ : ∃ j, R j = false ∧ R (j + 2) = true := by
    have key : ∀ R : Fin 3 → Bool, (∃ a, R a = true) → (∃ a, R a = false) →
        ∃ a, R a = false ∧ R (a + 2) = true := by decide
    exact key R ⟨p.cast h3, by simpa [R] using hp⟩ ⟨q.cast h3, by simpa [R] using hq⟩
  simp only [R, decide_eq_true_eq, decide_eq_false_iff_not] at hj hj2
  refine ⟨_, (G.endEquiv ⟨x, j.cast h3.symm⟩).2, hj, ?_⟩
  have hat : G.attach (G.endEquiv ⟨x, j.cast h3.symm⟩) = ⟨x, j.cast h3.symm⟩ :=
    G.endEquiv.symm_apply_apply _
  rw [Prod.mk.eta, hat]
  refine ⟨.inr hx, fun f hf _ c hxv hprev => hf ?_⟩
  revert hxv hprev
  rcases hX : G.attach (f, c) with ⟨y, b⟩
  rintro (rfl : x = y) (hb : (b : ℕ) = ((j : ℕ) + 2) % 3)
  have he : G.endEquiv ⟨x, b⟩ = (f, c) := hX ▸ G.endEquiv.apply_symm_apply (f, c)
  have hbj : b = (j + 2).cast h3.symm := Fin.ext (by
    simp only [Fin.val_cast, Fin.val_add, hb]; norm_num)
  rw [← hbj, he] at hj2
  exact hj2

/-- A tree clasper with a disk-leaf `r` is tame, by a map that fixes each closed set which misses
the associated link and the discs of the hairpins at the nodes and at `r`. -/
theorem exists_isTamingMap_eqOn (htree : G.IsTree) {r : Fin G.numConstituents}
    (hr : G.kind r = .diskLeaf) {A : Set M} (hA : IsClosed A)
    (hcore : ∀ i, Disjoint (G.halfEdgeImage i hairpin) A)
    (hdisc : ∀ i, (G.attach i).1 = r ∨ G.kind (G.attach i).1 = .node →
      Disjoint (G.halfEdgeImage i hairpinBox) A) :
    ∃ ψ, G.IsTamingMap ψ ∧ EqOn ψ id A := by
  classical
  obtain ⟨hclosed, hdisj⟩ := G.halfEdgeImage_hairpin_props
  let C : Fin G.numEdges × Bool → Set M := fun i => G.halfEdgeImage i hairpin
  let Done : Finset (Fin G.numEdges) → Prop := fun P =>
    ∃ (τ σ : {i : Fin G.numEdges × Bool // i.1 ∈ P} → Circle × ℂ → M) (ψ : M → M) (K : Set M),
      IsFramedSurgeryGluing o o τ σ ψ ∧ IsCompact K ∧ K ⊆ interior G.region ∧ Disjoint K A ∧
      (∀ i, i.1 ∉ P → Disjoint K (C i)) ∧ (∀ p ∉ K, ψ p = p) ∧
      ∀ x, range (τ x) ⊆ K ∧ coreCircle (τ x) = C x ∧
        ∀ z (t : ℝ), τ x (z, (t : ℂ)) ∈ G.halfEdgeImage x framingPlane
  suffices hdone : ∀ n ≤ G.numEdges, ∃ P : Finset (Fin G.numEdges), P.card = n ∧ Done P by
    obtain ⟨P, hP, τ, σ, ψ, K, g, hK, hKr, hKA, -, hfix, hτ⟩ := hdone _ le_rfl
    obtain rfl : P = Finset.univ := Finset.eq_univ_of_card P (by simpa using hP)
    let F : Fin G.numEdges × Bool ≃ {i : Fin G.numEdges × Bool // i.1 ∈ Finset.univ} :=
      (Equiv.subtypeUnivEquiv fun i : Fin G.numEdges × Bool => Finset.mem_univ i.1).symm
    refine ⟨ψ, ⟨_, _, ⟨(g.reindex F).link, fun i => ?_⟩, g.reindex F, fun x hx => ?_⟩, ?_⟩
    · exact ⟨(hτ (F i)).1.trans hKr, (hτ (F i)).2.1, fun z t _ => (hτ (F i)).2.2 z t⟩
    · exact hfix x fun h => hx (interior_subset (hKr h))
    · exact fun x hx => hfix x fun h => disjoint_left.1 hKA h hx
  intro n hn
  induction n with
  | zero =>
    have : IsEmpty {i : Fin G.numEdges × Bool // i.1 ∈ (∅ : Finset (Fin G.numEdges))} :=
      ⟨fun i => Finset.notMem_empty _ i.2⟩
    exact ⟨∅, rfl, isEmptyElim, isEmptyElim, id, ∅, .of_isEmpty _ _, isCompact_empty,
      empty_subset _, empty_disjoint _, fun _ _ => empty_disjoint _, fun _ _ => rfl, isEmptyElim⟩
  | succ n ih =>
    obtain ⟨P, hPn, τ, σ, ψ, K, g, hK, hKr, hKA, hKC, hfix, hτ⟩ := ih (by omega)
    obtain ⟨e, b, heP, hkind, hnext⟩ := htree.exists_next_edge (r := r) (by rw [hr]; decide)
      (P := P) fun h => by
        rw [h, Finset.card_univ, Fintype.card_fin] at hPn
        omega
    have hleaf : G.kind (G.attach (e, b)).1 ≠ .leaf := by
      rcases hkind with h | h
      · rw [h, hr]; decide
      · rw [h]; decide
    set A' : Set M := A ∪ ⋃ i : {i : Fin G.numEdges × Bool // i.1 ∉ P ∧ i.1 ≠ e}, C i with hA'
    have hA'c : IsClosed A' := hA.union (isClosed_iUnion_of_finite fun i => hclosed _)
    obtain ⟨τ₁, σ₁, φ, K₁, g₁, hK₁, hK₁r, hK₁A, hφ, h₁⟩ := exists_edgeSlamDunk e (!b)
      (htree.attach_ne e) (by rwa [Bool.not_not]) hA'c
      (disjoint_union_right.2 ⟨hcore _, disjoint_iUnion_right.2 fun i =>
        hdisj fun h => i.2.2 (congrArg Prod.fst h).symm⟩)
      (by
        rw [Bool.not_not]
        refine disjoint_union_right.2 ⟨hdisc _ hkind, disjoint_iUnion_right.2 ?_⟩
        rintro ⟨⟨f, c⟩, hf, hfe⟩
        exact disjoint_halfEdgeImage (Ne.symm hfe) hleaf fun h => hnext f hf hfe c h)
    obtain ⟨τ₂, σ₂, g₂, hr₂, hc₂, hl₂⟩ := g₁.exists_thin (W := fun _ => Kᶜ)
      (fun _ => hK.isClosed.isOpen_compl) fun c x hx hm =>
        disjoint_left.1 (hKC (e, c) heP) hm ((h₁ c).2.1.subset hx)
    have hin : ∀ c q, τ₂ c q ∈ K₁ ∧ τ₂ c q ∉ K := fun c q =>
      ⟨(h₁ c).1 (hr₂ c (mem_range_self q)).2, (hr₂ c (mem_range_self q)).1⟩
    obtain ⟨σ', g'⟩ := g.combine_of_fixed g₂ (fun a c => disjoint_left.2 (by
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        exact (hin c q).2 (hq ▸ (hτ a).1 (mem_range_self p))))
      fun c q => hfix _ (hin c q).2
    have hor : ∀ i : {i : Fin G.numEdges × Bool // i.1 ∈ insert e P}, i.1.1 ∉ P → i.1.1 = e :=
      fun i hi => (Finset.mem_insert.1 i.2).resolve_right hi
    let F : {i : Fin G.numEdges × Bool // i.1 ∈ insert e P} ≃
        {i : Fin G.numEdges × Bool // i.1 ∈ P} ⊕ Bool :=
      { toFun := fun i => if h : i.1.1 ∈ P then .inl ⟨i.1, h⟩ else .inr i.1.2
        invFun := Sum.elim (fun i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          fun c => ⟨(e, c), Finset.mem_insert_self e P⟩
        left_inv := fun i => by
          by_cases h : i.1.1 ∈ P
          · simp [h]
          · simp only [dif_neg h, Sum.elim_inr]
            exact Subtype.ext (Prod.ext (hor i h).symm rfl)
        right_inv := by
          rintro (i | c)
          · simp [i.2]
          · simp [heP] }
    refine ⟨insert e P, by rw [Finset.card_insert_of_notMem heP, hPn], _, _, φ ∘ ψ, K ∪ K₁,
      g'.reindex F, hK.union hK₁, union_subset hKr hK₁r,
      disjoint_union_left.2 ⟨hKA, hK₁A.mono_right subset_union_left⟩, fun i hi => ?_,
      fun p hp => ?_, fun i => ?_⟩
    · rw [Finset.mem_insert, not_or] at hi
      exact disjoint_union_left.2 ⟨hKC i hi.2, hK₁A.mono_right
        ((subset_iUnion (fun j : {i : Fin G.numEdges × Bool // i.1 ∉ P ∧ i.1 ≠ e} => C j)
          ⟨i, hi.2, hi.1⟩).trans subset_union_right)⟩
    · rw [mem_union, not_or] at hp
      rw [comp_apply, hfix p hp.1, hφ p hp.2]
    · by_cases h : i.1.1 ∈ P
      · rw [comp_apply, show F i = .inl ⟨i.1, h⟩ from dif_pos h, Sum.elim_inl]
        exact ⟨(hτ ⟨i.1, h⟩).1.trans subset_union_left, (hτ ⟨i.1, h⟩).2⟩
      · rw [comp_apply, show F i = .inr i.1.2 from dif_neg h, Sum.elim_inr]
        have hi : i.1 = (e, i.1.2) := Prod.ext (hor i h) rfl
        refine ⟨(hr₂ _).trans inter_subset_right |>.trans
            ((h₁ _).1.trans subset_union_right), ?_, fun z t => ?_⟩
        · rw [hc₂, (h₁ _).2.1, ← hi]
        · obtain ⟨s, hs⟩ := hl₂ i.1.2 z t
          exact hi.symm ▸ hs.symm ▸ (h₁ i.1.2).2.2 z s

/-- An admissible tree clasper is tame. -/
theorem exists_isTamingMap_of_isAdmissible (htree : G.IsTree) (hadm : G.IsAdmissible) :
    ∃ ψ, G.IsTamingMap ψ := by
  obtain ⟨r, -, hr⟩ := hadm ⟨0, htree.1.1⟩
  obtain ⟨ψ, hψ, -⟩ := exists_isTamingMap_eqOn htree hr isClosed_empty (fun _ => disjoint_empty _)
    fun _ _ => disjoint_empty _
  exact ⟨ψ, hψ⟩

end GraphClasper

end Canon
