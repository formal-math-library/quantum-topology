import Canon.Other.Proofs.Lemmas.FiniteGauge.Construction
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.ShrinkingLemma

/-!
# Finitely many homomorphisms from the fundamental group of a compact manifold

For a compact Hausdorff, connected, locally path connected and locally simply connected space, a
homomorphism from the fundamental group is determined by its values on finitely many loops, so
`Hom(π₁(X, x), G)` is finite for finite `G`.
-/

universe u v

open Topology Set

namespace Canon.PathClass

variable {X : Type v} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [LocallyPathConnectedSpace X]

/-- A finite cover by path connected open sets in which any two meeting members lie in one simply
connected set. -/
theorem exists_star_cover (hU : ∀ y : X, ∃ U, IsOpen U ∧ y ∈ U ∧ IsSimplyConnected U) :
    ∃ (t : Finset X) (W : t → Set X), (∀ k, IsOpen (W k)) ∧ (∀ k, IsPathConnected (W k)) ∧
      (∀ k : t, k.1 ∈ W k) ∧ (∀ y, ∃ k, y ∈ W k) ∧
      ∀ k l, (W k ∩ W l).Nonempty → ∃ U, IsSimplyConnected U ∧ W k ⊆ U ∧ W l ⊆ U := by
  choose U hUo hyU hUs using hU
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo fun y _ ↦
    mem_iUnion_of_mem y (hyU y)
  have hs' : ∀ y, ∃ i : s, y ∈ U i := fun y ↦ by
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact ⟨⟨i, hi⟩, hy⟩
  obtain ⟨F, hF, hFc, hFU⟩ := exists_iUnion_eq_closed_subset (u := fun i : s ↦ U i)
    (fun i ↦ hUo i) (fun _ ↦ toFinite _) (eq_univ_of_forall fun y ↦ mem_iUnion.mpr (hs' y))
  classical
  let N : X → Set X := fun y ↦ ⋂ i : s, if y ∈ F i then U i else (F i)ᶜ
  have hNo : ∀ y, IsOpen (N y) := fun y ↦ isOpen_iInter_of_finite fun i ↦ by
    split_ifs
    exacts [hUo i, (hFc i).isOpen_compl]
  have hyN : ∀ y, y ∈ N y := fun y ↦ mem_iInter.mpr fun i ↦ by
    split_ifs with h
    exacts [hFU i h, h]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ pathComponentIn (N y) y)
    (fun y ↦ (hNo y).pathComponentIn y)
    fun y _ ↦ mem_iUnion_of_mem y (mem_pathComponentIn_self (hyN y))
  refine ⟨t, fun k ↦ pathComponentIn (N k) k, fun k ↦ (hNo k).pathComponentIn _,
    fun k ↦ isPathConnected_pathComponentIn (hyN k), fun k ↦ mem_pathComponentIn_self (hyN k),
    fun y ↦ ?_, ?_⟩
  · obtain ⟨k, hk, hy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    exact ⟨⟨k, hk⟩, hy⟩
  · rintro k l ⟨w, hwk, hwl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF ▸ mem_univ w)
    have key : ∀ y : X, w ∈ pathComponentIn (N y) y → pathComponentIn (N y) y ⊆ U i := by
      intro y hw z hz
      have hy : y ∈ F i := by
        by_contra h
        have := mem_iInter.mp (pathComponentIn_subset hw) i
        rw [if_neg h] at this
        exact this hi
      have := mem_iInter.mp (pathComponentIn_subset hz) i
      rwa [if_pos hy] at this
    exact ⟨U i, hUs i, key k hwk, key l hwl⟩

end Canon.PathClass

namespace Canon.FiniteGauge

variable {G : Type u} [Group G] [Finite G] {X : Type v} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

open scoped Classical in
/-- Finitely many homomorphisms leave the fundamental group for a finite group. -/
theorem finite_monoidHom (hU : ∀ y : X, ∃ U, IsOpen U ∧ y ∈ U ∧ IsSimplyConnected U) (x : X) :
    Finite (FundamentalGroup X x →* G) := by
  obtain ⟨t, W, hWo, hWp, hkW, hcov, hstar⟩ := PathClass.exists_star_cover hU
  let D : ∀ (k : t) (y : X), Path.Homotopic.Quotient k.1 y := fun k y ↦
    if h : y ∈ W k then .mk ((hWp k).joinedIn k.1 (hkW k) y h).somePath
    else .mk (PathConnectedSpace.somePath _ _)
  have hD : ∀ (k : t) (y : X), y ∈ W k → ∃ p : Path k.1 y, range p ⊆ W k ∧ D k y = .mk p := by
    intro k y h
    exact ⟨_, range_subset_iff.mpr (JoinedIn.somePath_mem _), dif_pos h⟩
  let K : ∀ k l : t, Path.Homotopic.Quotient k.1 l.1 := fun k l ↦
    if h : (W k ∩ W l).Nonempty then
      .mk (((hstar k l h).choose_spec.1.isPathConnected.joinedIn k.1
        ((hstar k l h).choose_spec.2.1 (hkW k)) l.1
        ((hstar k l h).choose_spec.2.2 (hkW l))).somePath)
    else .mk (PathConnectedSpace.somePath _ _)
  have hK : ∀ (k m : t) (a b : X), a ∈ W k → a ∈ W m → ∀ p : Path a b, range p ⊆ W m →
      (D k a).trans (.mk p) = (K k m).trans (D m b) := by
    intro k m a b hk hm p hp
    have hb : b ∈ W m := p.target ▸ hp (mem_range_self 1)
    have hne : (W k ∩ W m).Nonempty := ⟨a, hk, hm⟩
    obtain ⟨pk, hpk, hDk⟩ := hD k a hk
    obtain ⟨pm, hpm, hDm⟩ := hD m b hb
    obtain ⟨hUs, hkU, hmU⟩ := (hstar k m hne).choose_spec
    rw [hDk, hDm, show K k m = _ from dif_pos hne, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    refine PathClass.eq_of_range_subset hUs ?_ ?_ <;> rw [Path.trans_range]
    · exact union_subset (hpk.trans hkU) (hp.trans hmU)
    · exact union_subset (range_subset_iff.mpr (JoinedIn.somePath_mem _)) (hpm.trans hmU)
  obtain ⟨k₀, hk₀⟩ := hcov x
  let data : (FundamentalGroup X x →* G) → (t → t → G) × G × G := fun β ↦
    (fun k l ↦ pathElement β (K k l), pathElement β (D k₀ x),
      β (FundamentalGroup.fromPath (.mk (PathConnectedSpace.somePath x x))))
  refine Finite.of_injective data fun β β' h ↦ MonoidHom.ext fun γ ↦ ?_
  simp only [data, Prod.mk.injEq] at h
  obtain ⟨hKK, hDD, hcc⟩ := h
  let F : (FundamentalGroup X x →* G) → ∀ (k l : t) {a b : X},
      Path.Homotopic.Quotient a b → G :=
    fun β k l a b p ↦ (pathElement β (D l b))⁻¹ * pathElement β p * pathElement β (D k a)
  have main : ∀ {a b : X} (p : Path.Homotopic.Quotient a b) (k l : t), a ∈ W k → b ∈ W l →
      F β k l p = F β' k l p := by
    intro a b p
    refine PathClass.induction_of_local hWo hcov
      (R := fun a b p ↦ ∀ k l : t, a ∈ W k → b ∈ W l → F β k l p = F β' k l p) ?_ ?_ p
    · intro a b c p q hp hq k l hk hl
      obtain ⟨m, hm⟩ := hcov b
      have split : ∀ δ : FundamentalGroup X x →* G,
          F δ k l (p.trans q) = F δ m l q * F δ k m p := by
        intro δ
        simp only [F, pathElement_trans]
        group
      rw [split β, split β', hp k m hk hm, hq m l hm hl]
    · intro m a b p hp k l hk hl
      have hma : a ∈ W m := p.source ▸ hp (mem_range_self 0)
      have hmb : b ∈ W m := p.target ▸ hp (mem_range_self 1)
      have e₁ := hK k m a b hk hma p hp
      have e₂ := hK m l b b hmb hl (Path.refl b) (by simpa using hl)
      rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at e₂
      have val : ∀ δ : FundamentalGroup X x →* G,
          F δ k l (Path.Homotopic.Quotient.mk p) =
            pathElement δ (K m l) * pathElement δ (K k m) := by
        intro δ
        simp only [F]
        rw [mul_assoc, ← pathElement_trans, e₁, pathElement_trans, e₂, pathElement_trans]
        group
      rw [val, val, congr_fun (congr_fun hKK m) l, congr_fun (congr_fun hKK k) m]
  have h := main γ k₀ k₀ hk₀ hk₀
  simp only [F, hDD, mul_left_inj, mul_right_inj, pathElement_loop, hcc] at h
  exact h

end Canon.FiniteGauge
