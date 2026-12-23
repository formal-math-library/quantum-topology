import Mathlib.Topology.Connected.Clopen
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite families of pairwise disjoint connected closed pieces

A set which is the union of finitely many pairwise disjoint, nonempty, connected, closed
pieces has exactly these pieces as its connected components.  In particular the number of
pieces is determined by the set.
-/

open Set Function

namespace FinitePieces

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*}

/-- A preconnected set inside a finite union of pairwise disjoint closed sets lies in every piece
that it meets. -/
theorem subset_of_inter_nonempty [Finite ι] {C : ι → Set X} (hcl : ∀ i, IsClosed (C i))
    (hd : Pairwise (Disjoint on C)) {s : Set X} (hs : IsPreconnected s) (hsub : s ⊆ ⋃ i, C i)
    {i : ι} (hne : (s ∩ C i).Nonempty) : s ⊆ C i := by
  classical
  by_contra hcon
  obtain ⟨x, hxs, hxi⟩ := Set.not_subset.mp hcon
  have hv : IsClosed (⋃ j ∈ {j | j ≠ i}, C j) :=
    (Set.toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hcl j
  have hcover : s ⊆ C i ∪ ⋃ j ∈ {j | j ≠ i}, C j := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hsub hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_biUnion (show j ∈ {j | j ≠ i} from hji) hj)
  have hx' : (s ∩ ⋃ j ∈ {j | j ≠ i}, C j).Nonempty := by
    refine ⟨x, hxs, ?_⟩
    rcases hcover hxs with h | h
    · exact absurd h hxi
    · exact h
  obtain ⟨y, -, hyi, hyv⟩ := isPreconnected_closed_iff.mp hs _ _ (hcl i) hv hcover hne hx'
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hyv
  exact (hd hj).le_bot ⟨hyj, hyi⟩

/-- A connected set inside a finite union of pairwise disjoint closed sets lies in exactly one
piece. -/
theorem exists_subset [Finite ι] {C : ι → Set X} (hcl : ∀ i, IsClosed (C i))
    (hd : Pairwise (Disjoint on C)) {s : Set X} (hs : IsConnected s) (hsub : s ⊆ ⋃ i, C i) :
    ∃ i, s ⊆ C i := by
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hx)
  exact ⟨i, subset_of_inter_nonempty hcl hd hs.isPreconnected hsub ⟨x, hx, hi⟩⟩

/-- Two decompositions of one set into finitely many pairwise disjoint connected closed pieces
have the same pieces: there is a bijection of the index types matching equal pieces. -/
theorem exists_equiv [Finite ι] [Finite κ] {C : ι → Set X} {D : κ → Set X}
    (hC : ∀ i, IsConnected (C i)) (hCcl : ∀ i, IsClosed (C i)) (hCd : Pairwise (Disjoint on C))
    (hD : ∀ j, IsConnected (D j)) (hDcl : ∀ j, IsClosed (D j)) (hDd : Pairwise (Disjoint on D))
    (h : ⋃ i, C i = ⋃ j, D j) : ∃ e : ι ≃ κ, ∀ i, C i = D (e i) := by
  have hCD : ∀ i, ∃ j, C i ⊆ D j := fun i =>
    exists_subset hDcl hDd (hC i) (h ▸ subset_iUnion C i)
  have hDC : ∀ j, ∃ i, D j ⊆ C i := fun j =>
    exists_subset hCcl hCd (hD j) (h ▸ subset_iUnion D j)
  choose f hf using hCD
  choose g hg using hDC
  have hgf : ∀ i, g (f i) = i := by
    intro i
    by_contra hne
    obtain ⟨x, hx⟩ := (hC i).nonempty
    exact (hCd hne).le_bot ⟨hg _ (hf i hx), hx⟩
  have hfg : ∀ j, f (g j) = j := by
    intro j
    by_contra hne
    obtain ⟨x, hx⟩ := (hD j).nonempty
    exact (hDd hne).le_bot ⟨hf _ (hg j hx), hx⟩
  refine ⟨⟨f, g, hgf, hfg⟩, fun i => subset_antisymm (hf i) ?_⟩
  have := hg (f i)
  rwa [hgf] at this

/-- The number of pieces of a decomposition of a set into finitely many pairwise disjoint
connected closed pieces depends only on the set. -/
theorem card_eq [Finite ι] [Finite κ] {C : ι → Set X} {D : κ → Set X}
    (hC : ∀ i, IsConnected (C i)) (hCcl : ∀ i, IsClosed (C i)) (hCd : Pairwise (Disjoint on C))
    (hD : ∀ j, IsConnected (D j)) (hDcl : ∀ j, IsClosed (D j)) (hDd : Pairwise (Disjoint on D))
    (h : ⋃ i, C i = ⋃ j, D j) : Nat.card ι = Nat.card κ := by
  obtain ⟨e, -⟩ := exists_equiv hC hCcl hCd hD hDcl hDd h
  exact Nat.card_congr e

/-- The connected components of a finite union of pairwise disjoint connected closed pieces
correspond to the pieces. -/
theorem nonempty_connectedComponents_equiv [Finite ι] {C : ι → Set X}
    (hC : ∀ i, IsConnected (C i)) (hCcl : ∀ i, IsClosed (C i)) (hCd : Pairwise (Disjoint on C)) :
    Nonempty (ConnectedComponents (⋃ i, C i) ≃ ι) := by
  classical
  set L : Set X := ⋃ i, C i with hL
  -- the pieces inside the subspace `L`
  let C' : ι → Set L := fun i => Subtype.val ⁻¹' C i
  have hC'cl : ∀ i, IsClosed (C' i) := fun i => (hCcl i).preimage continuous_subtype_val
  have hC'd : Pairwise (Disjoint on C') := fun i j hij =>
    (hCd hij).preimage _
  have hC'conn : ∀ i, IsConnected (C' i) := by
    intro i
    have himg : Subtype.val '' C' i = C i := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.mpr (subset_iUnion C i)
    have : IsConnected (Subtype.val '' C' i) := himg ▸ hC i
    exact ⟨(this.nonempty).of_image, (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
      this.isPreconnected⟩
  have hcov : ∀ x : L, ∃ i, x ∈ C' i := fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show (x : X) ∈ ⋃ i, C i from x.2)
    exact ⟨i, hi⟩
  have hC'open : ∀ i, IsOpen (C' i) := by
    intro i
    have : C' i = (⋃ j ∈ {j | j ≠ i}, C' j)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro hx j hj hxj
        exact (hC'd hj).le_bot ⟨hxj, hx⟩
      · intro hx
        obtain ⟨j, hj⟩ := hcov x
        by_cases hji : j = i
        · exact hji ▸ hj
        · exact absurd hj (hx j hji)
    rw [this]
    exact ((Set.toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hC'cl j).isOpen_compl
  have hclopen : ∀ i, IsClopen (C' i) := fun i => ⟨hC'cl i, hC'open i⟩
  -- the component of a point of `C' i` is `C' i`
  have hcomp : ∀ i (x : L), x ∈ C' i → connectedComponent x = C' i := fun i x hx =>
    subset_antisymm ((hclopen i).connectedComponent_subset hx)
      ((hC'conn i).isPreconnected.subset_connectedComponent hx)
  choose idx hidx using hcov
  have hidx_eq : ∀ (x : L) i, x ∈ C' i → idx x = i := by
    intro x i hx
    by_contra hne
    exact (hC'd hne).le_bot ⟨hidx x, hx⟩
  have hwd : ∀ x y : L, connectedComponent x = connectedComponent y → idx x = idx y := by
    intro x y hxy
    rw [hcomp _ x (hidx x), hcomp _ y (hidx y)] at hxy
    apply hidx_eq
    rw [← hxy]
    exact hidx x
  choose pt hpt using fun i => (hC'conn i).nonempty
  refine ⟨⟨Quotient.lift idx fun x y hxy => hwd x y hxy, fun i => ConnectedComponents.mk (pt i),
    ?_, ?_⟩⟩
  · intro c
    induction c using Quotient.inductionOn with
    | _ x =>
      apply ConnectedComponents.coe_eq_coe'.mpr
      show pt (idx x) ∈ connectedComponent x
      rw [hcomp _ _ (hidx x)]
      exact hpt (idx x)
  · intro i
    exact hidx_eq _ _ (hpt i)

/-- The number of connected components of a finite union of pairwise disjoint connected closed
pieces is the number of pieces. -/
theorem card_connectedComponents [Finite ι] {C : ι → Set X}
    (hC : ∀ i, IsConnected (C i)) (hCcl : ∀ i, IsClosed (C i)) (hCd : Pairwise (Disjoint on C)) :
    Nat.card (ConnectedComponents (⋃ i, C i)) = Nat.card ι :=
  Nat.card_congr (nonempty_connectedComponents_equiv hC hCcl hCd).some


/-- A finite type with one more point has one more element. -/
theorem natCard_option [Finite ι] : Nat.card (Option ι) = Nat.card ι + 1 := by
  classical
  cases nonempty_fintype ι
  simp [Nat.card_eq_fintype_card]

/-- Adding one more connected closed piece, disjoint from the others, raises the number of
connected components by one. -/
theorem card_connectedComponents_union [Finite ι] {C : ι → Set X} {W : Set X}
    (hC : ∀ i, IsConnected (C i)) (hCcl : ∀ i, IsClosed (C i)) (hCd : Pairwise (Disjoint on C))
    (hW : IsConnected W) (hWcl : IsClosed W) (hCW : ∀ i, Disjoint (C i) W) :
    Nat.card (ConnectedComponents ((⋃ i, C i) ∪ W : Set X)) = Nat.card ι + 1 := by
  classical
  let D : Option ι → Set X := fun o => o.elim W C
  have hD : ∀ o, IsConnected (D o) := fun o => by cases o <;> simp [D, hW, hC]
  have hDcl : ∀ o, IsClosed (D o) := fun o => by cases o <;> simp [D, hWcl, hCcl]
  have hDd : Pairwise (Disjoint on D) := by
    intro o o' hne
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hne
      | some j => exact (hCW j).symm
    | some i =>
      cases o' with
      | none => exact hCW i
      | some j => exact hCd fun h => hne (congrArg some h)
  have hU : (⋃ o, D o) = (⋃ i, C i) ∪ W := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨o, ho⟩
      cases o with
      | none => exact Or.inr ho
      | some i => exact Or.inl ⟨i, ho⟩
    · rintro (⟨i, hi⟩ | h)
      · exact ⟨some i, hi⟩
      · exact ⟨none, h⟩
  rw [← hU, card_connectedComponents hD hDcl hDd, natCard_option]

/-- Adding two more connected closed pieces, disjoint from each other and from the others, raises
the number of connected components by two. -/
theorem card_connectedComponents_union_union [Finite ι] {C : ι → Set X} {W W' : Set X}
    (hC : ∀ i, IsConnected (C i)) (hCcl : ∀ i, IsClosed (C i)) (hCd : Pairwise (Disjoint on C))
    (hW : IsConnected W) (hWcl : IsClosed W) (hCW : ∀ i, Disjoint (C i) W)
    (hW' : IsConnected W') (hW'cl : IsClosed W') (hCW' : ∀ i, Disjoint (C i) W')
    (hWW' : Disjoint W W') :
    Nat.card (ConnectedComponents ((⋃ i, C i) ∪ W ∪ W' : Set X)) = Nat.card ι + 2 := by
  classical
  let D : Option ι → Set X := fun o => o.elim W C
  have hD : ∀ o, IsConnected (D o) := fun o => by cases o <;> simp [D, hW, hC]
  have hDcl : ∀ o, IsClosed (D o) := fun o => by cases o <;> simp [D, hWcl, hCcl]
  have hDd : Pairwise (Disjoint on D) := by
    intro o o' hne
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hne
      | some j => exact (hCW j).symm
    | some i =>
      cases o' with
      | none => exact hCW i
      | some j => exact hCd fun h => hne (congrArg some h)
  have hU : (⋃ o, D o) = (⋃ i, C i) ∪ W := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨o, ho⟩
      cases o with
      | none => exact Or.inr ho
      | some i => exact Or.inl ⟨i, ho⟩
    · rintro (⟨i, hi⟩ | h)
      · exact ⟨some i, hi⟩
      · exact ⟨none, h⟩
  have hDW' : ∀ o, Disjoint (D o) W' := fun o => by
    cases o with
    | none => exact hWW'
    | some i => exact hCW' i
  rw [← hU, card_connectedComponents_union hD hDcl hDd hW' hW'cl hDW', natCard_option]

/-- A chain of four connected sets, each meeting the next, has a connected union. -/
theorem isConnected_union_chain {a b c d : Set X} (ha : IsConnected a) (hb : IsConnected b)
    (hc : IsConnected c) (hd : IsConnected d) (hab : (a ∩ b).Nonempty) (hbc : (b ∩ c).Nonempty)
    (hcd : (c ∩ d).Nonempty) : IsConnected (a ∪ b ∪ c ∪ d) := by
  have h1 : IsConnected (a ∪ b) := ha.union hab hb
  have h2 : IsConnected (a ∪ b ∪ c) := by
    refine h1.union ?_ hc
    obtain ⟨x, hx⟩ := hbc
    exact ⟨x, Or.inr hx.1, hx.2⟩
  refine h2.union ?_ hd
  obtain ⟨x, hx⟩ := hcd
  exact ⟨x, Or.inr hx.1, hx.2⟩

/-- Homeomorphic spaces have their connected components in bijection. -/
def connectedComponentsEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      e.symm_apply_apply]
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      e.apply_symm_apply]

/-- Homeomorphic spaces have the same number of connected components. -/
theorem card_connectedComponents_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) :=
  Nat.card_congr (connectedComponentsEquiv e)

/-- Removing one index from `Fin n` leaves `n - 1` indices. -/
theorem natCard_ne {n : ℕ} (i : Fin n) : Nat.card {j : Fin n // j ≠ i} + 1 = n := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne' Finset.univ i,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have : 0 < n := Fin.pos i
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt this)

/-- Removing two different indices from `Fin n` leaves `n - 2` indices. -/
theorem natCard_ne_ne {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ ≠ i₂) :
    Nat.card {j : Fin n // j ≠ i₁ ∧ j ≠ i₂} + 2 = n := by
  classical
  have e : (Finset.univ.filter fun j : Fin n => j ≠ i₁ ∧ j ≠ i₂) =
      (Finset.univ.erase i₁).erase i₂ := by
    ext j
    simp [and_comm]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, e,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ i₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
  have : 1 < n := by
    have h1 := i₁.isLt
    have h2 := i₂.isLt
    rcases Nat.lt_or_ge 1 n with h3 | h3
    · exact h3
    · exfalso
      apply h
      ext
      omega
  omega

end FinitePieces
