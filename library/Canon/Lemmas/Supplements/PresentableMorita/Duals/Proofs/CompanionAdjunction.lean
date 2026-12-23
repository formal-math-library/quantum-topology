import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Companion
import Canon.Lemmas.Supplements.PresentableMorita.Duals.FamilyCells
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ChainSpaces
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.LevelRealisations

/-!
# Companions are left adjoints

In a simplicial infinity-category with the Segal condition let a morphism of level `0` have a
companion and a conjoint.  Then the companion is left adjoint to the conjoint.

## Main results

* `Supplements.exists_unitCounitCellOf_companion`
* `Supplements.Companion.hasRightAdjointArrow`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat
open SimplexCategory (δ σ mkOfLe mkOfLeComp const)

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- The data of a companion `κ` of `v`: the triangle `t` and the morphism `q` of triangles. -/
structure Binding (v : Δ[1] ⟶ Φ _⦋0⦌) (κ : Δ[0] ⟶ Φ _⦋1⦌) (t : Δ[2] ⟶ Φ _⦋1⦌)
    (q : Δ[1] ⟶ Φ _⦋2⦌) : Prop where
  t₁ : part t (𝟙 _) (δ 1) = part v (σ 0) (𝟙 _)
  t₀ : part t (𝟙 _) (δ 0) = part v (σ 1) (𝟙 _)
  tl : part t (δ 1) (𝟙 _) = part v (𝟙 _) (σ 0)
  q₂ : part q (𝟙 _) (δ 2) = part t (δ 2) (𝟙 _)
  q₀ : part q (𝟙 _) (δ 0) = part t (δ 0) (𝟙 _)
  qs : part q (δ 1) (𝟙 _) = part κ (𝟙 _) (σ 0)
  qt : part q (δ 0) (𝟙 _) = part κ (𝟙 _) (σ 1)

/-- The data of a conjoint `κ` of `v`: the triangle `t` and the morphism `q` of triangles. -/
structure CoBinding (v : Δ[1] ⟶ Φ _⦋0⦌) (κ : Δ[0] ⟶ Φ _⦋1⦌) (t : Δ[2] ⟶ Φ _⦋1⦌)
    (q : Δ[1] ⟶ Φ _⦋2⦌) : Prop where
  t₁ : part t (𝟙 _) (δ 1) = part v (σ 1) (𝟙 _)
  t₀ : part t (𝟙 _) (δ 0) = part v (σ 0) (𝟙 _)
  tl : part t (δ 1) (𝟙 _) = part v (𝟙 _) (σ 0)
  q₂ : part q (𝟙 _) (δ 2) = part t (δ 0) (𝟙 _)
  q₀ : part q (𝟙 _) (δ 0) = part t (δ 2) (𝟙 _)
  qs : part q (δ 1) (𝟙 _) = part κ (𝟙 _) (σ 1)
  qt : part q (δ 0) (𝟙 _) = part κ (𝟙 _) (σ 0)

variable {v : Δ[1] ⟶ Φ _⦋0⦌} {κ κ' : Δ[0] ⟶ Φ _⦋1⦌} {t t' : Δ[2] ⟶ Φ _⦋1⦌}
    {q q' : Δ[1] ⟶ Φ _⦋2⦌}

/-- The arrow is the middle vertex. -/
theorem Binding.middle (h : Binding v κ t q) : part t (const _ _ 1) (𝟙 _) = part κ (𝟙 _) (𝟙 _) :=
  calc part t (const _ _ 1) (𝟙 _) = part q (δ 0) (δ 2) := (part_congr h.q₂ (δ 0) (𝟙 _)).symm
    _ = part κ (𝟙 _) (𝟙 _) := part_congr h.qt (𝟙 _) (δ 2)

/-- A companion starts at the source. -/
theorem Binding.source (h : Binding v κ t q) : part κ (𝟙 _) (δ 1) = part v (δ 1) (𝟙 _) :=
  calc part κ (𝟙 _) (δ 1) = part t (const _ _ 1) (δ 1) := (part_congr h.middle (𝟙 _) (δ 1)).symm
    _ = part v (δ 1) (𝟙 _) := part_congr h.t₁ (const _ _ 1) (𝟙 _)

/-- A companion ends at the target. -/
theorem Binding.target (h : Binding v κ t q) : part κ (𝟙 _) (δ 0) = part v (δ 0) (𝟙 _) :=
  calc part κ (𝟙 _) (δ 0) = part t (const _ _ 1) (δ 0) := (part_congr h.middle (𝟙 _) (δ 0)).symm
    _ = part v (δ 0) (𝟙 _) := part_congr h.t₀ (const _ _ 1) (𝟙 _)

/-- The arrow is the middle vertex. -/
theorem CoBinding.middle (h : CoBinding v κ t q) :
    part t (const _ _ 1) (𝟙 _) = part κ (𝟙 _) (𝟙 _) :=
  calc part t (const _ _ 1) (𝟙 _) = part q (δ 0) (δ 0) := (part_congr h.q₀ (δ 0) (𝟙 _)).symm
    _ = part κ (𝟙 _) (𝟙 _) := part_congr h.qt (𝟙 _) (δ 0)

/-- A conjoint starts at the target. -/
theorem CoBinding.source (h : CoBinding v κ t q) : part κ (𝟙 _) (δ 1) = part v (δ 0) (𝟙 _) :=
  calc part κ (𝟙 _) (δ 1) = part t (const _ _ 1) (δ 1) := (part_congr h.middle (𝟙 _) (δ 1)).symm
    _ = part v (δ 0) (𝟙 _) := part_congr h.t₁ (const _ _ 1) (𝟙 _)

/-- A conjoint ends at the source. -/
theorem CoBinding.target (h : CoBinding v κ t q) : part κ (𝟙 _) (δ 0) = part v (δ 1) (𝟙 _) :=
  calc part κ (𝟙 _) (δ 0) = part t (const _ _ 1) (δ 0) := (part_congr h.middle (𝟙 _) (δ 0)).symm
    _ = part v (δ 1) (𝟙 _) := part_congr h.t₀ (const _ _ 1) (𝟙 _)

/-- The first triangle identity. -/
theorem exists_first (hΦ : IsSegalFamily Φ) (h : Binding v κ t q) (h' : CoBinding v κ' t' q') :
    ∃ (m : Δ[2] ⟶ Φ _⦋2⦌) (a : Δ[2] ⟶ Φ _⦋3⦌),
      part m (δ 1) (𝟙 _) = part t (δ 0) (σ 0) ∧ part m (𝟙 _) (δ 2) = part t' (𝟙 _) (𝟙 _) ∧
      part m (𝟙 _) (δ 0) = part t (σ 0 ≫ δ 0) (𝟙 _) ∧
      part a (δ 1) (𝟙 _) = part q (𝟙 _) (σ 1) ∧
      part a (𝟙 _) (initialEdge 1) = part t (σ 1 ≫ δ 2) (𝟙 _) ∧
      part a (𝟙 _) (δ 0) = part m (𝟙 _) (𝟙 _) := by
  obtain ⟨x, hx⟩ := exists_part t (δ 0) (σ 0)
  obtain ⟨b, hb⟩ := exists_part t (σ 0 ≫ δ 0) (𝟙 _)
  obtain ⟨m, hm₁, hmf, hm₀⟩ := hΦ.exists_triangle_of_long 0 x t' b
    (calc part t' (𝟙 _) (δ 0) = part v (σ 0) (𝟙 _) := h'.t₀
      _ = part t (σ 0 ≫ δ 0) (δ 1) := (part_congr h.t₁ (σ 0 ≫ δ 0) (𝟙 _)).symm
      _ = part b (𝟙 _) (const ⦋0⦌ ⦋1⦌ 0) := (part_congr hb (𝟙 _) (δ 1)).symm)
    (calc part t' (δ 1) (𝟙 _) = part v (𝟙 _) (σ 0) := h'.tl
      _ = part t (δ 0) (σ 0 ≫ δ 1) := (part_congr h.t₁ (δ 0) (σ 0)).symm
      _ = part x (𝟙 _) (initialEdge 0) := (part_congr hx (𝟙 _) (initialEdge 0)).symm)
    (calc part b (δ 1) (𝟙 _) = part t (δ 0) (𝟙 _) := part_congr hb (δ 1) (𝟙 _)
      _ = part x (𝟙 _) (δ 0) := (part_congr hx (𝟙 _) (δ 0)).symm)
  obtain ⟨x', hx'⟩ := exists_part q (𝟙 _) (σ 1)
  obtain ⟨c, hc⟩ := exists_part t (σ 1 ≫ δ 2) (𝟙 _)
  obtain ⟨a, ha₁, haf, ha₀⟩ := hΦ.exists_triangle_of_long 1 x' c m
    (calc part c (𝟙 _) (δ 0) = part t (σ 1 ≫ δ 2) (δ 0) := part_congr hc (𝟙 _) (δ 0)
      _ = part v (σ 1) (𝟙 _) := part_congr h.t₀ (σ 1 ≫ δ 2) (𝟙 _)
      _ = part t' (𝟙 _) (δ 1) := h'.t₁.symm
      _ = part m (𝟙 _) (const ⦋0⦌ ⦋2⦌ 0) := (part_congr hmf (𝟙 _) (δ 1)).symm)
    (calc part c (δ 1) (𝟙 _) = part t (δ 2) (𝟙 _) := part_congr hc (δ 1) (𝟙 _)
      _ = part q (𝟙 _) (δ 2) := h.q₂.symm
      _ = part x' (𝟙 _) (initialEdge 1) := (part_congr hx' (𝟙 _) (initialEdge 1)).symm)
    (calc part m (δ 1) (𝟙 _) = part x (𝟙 _) (𝟙 _) := hm₁
      _ = part t (δ 0) (σ 0) := hx
      _ = part q (𝟙 _) (σ 0 ≫ δ 0) := (part_congr h.q₀ (𝟙 _) (σ 0)).symm
      _ = part x' (𝟙 _) (δ 0) := (part_congr hx' (𝟙 _) (δ 0)).symm)
  exact ⟨m, a, hm₁.trans hx, part_congr hmf (𝟙 _) (𝟙 _), hm₀.trans hb, ha₁.trans hx',
    haf.trans hc, ha₀⟩

/-- The simplex of an adjunction, with its two triangle identities. -/
theorem exists_second (hΦ : IsSegalFamily Φ) (h : Binding v κ t q) (h' : CoBinding v κ' t' q') :
    ∃ (m : Δ[2] ⟶ Φ _⦋2⦌) (a : Δ[2] ⟶ Φ _⦋3⦌) (ω : Δ[0] ⟶ Φ _⦋4⦌) (n : Δ[2] ⟶ Φ _⦋2⦌)
      (b : Δ[2] ⟶ Φ _⦋3⦌),
      (part m (δ 1) (𝟙 _) = part t (δ 0) (σ 0) ∧ part m (𝟙 _) (δ 2) = part t' (𝟙 _) (𝟙 _) ∧
        part m (𝟙 _) (δ 0) = part t (σ 0 ≫ δ 0) (𝟙 _)) ∧
      (part a (δ 1) (𝟙 _) = part q (𝟙 _) (σ 1) ∧
        part a (𝟙 _) (initialEdge 1) = part t (σ 1 ≫ δ 2) (𝟙 _) ∧
        part a (𝟙 _) (δ 0) = part m (𝟙 _) (𝟙 _)) ∧
      (part ω (𝟙 _) (initialEdge 2) = part κ' (𝟙 _) (𝟙 _) ∧
        part ω (𝟙 _) (δ 0) = part a (const _ _ 1) (𝟙 _)) ∧
      (part n (δ 2) (𝟙 _) = part a (δ 2) (δ 3) ∧ part n (δ 1) (𝟙 _) = part t' (δ 2) (σ 0) ∧
        part n (𝟙 _) (δ 2) = part t (𝟙 _) (𝟙 _) ∧
        part n (𝟙 _) (δ 0) = part t' (σ 1 ≫ δ 2) (𝟙 _)) ∧
      (part b (const _ _ 1) (𝟙 _) = part ω (𝟙 _) (δ 4) ∧
        part b (δ 1) (𝟙 _) = part q' (𝟙 _) (σ 1) ∧
        part b (𝟙 _) (initialEdge 1) = part t' (σ 0 ≫ δ 0) (𝟙 _) ∧
        part b (𝟙 _) (δ 0) = part n (𝟙 _) (𝟙 _)) := by
  obtain ⟨m, a, hm₁, hmf, hm₀, ha₁, haf, ha₀⟩ := exists_first hΦ h h'
  obtain ⟨A, hA⟩ := exists_part a (const _ _ 1) (𝟙 _)
  have ap : part a (𝟙 _) (const ⦋0⦌ _ 0) = part t (σ 1 ≫ δ 2) (δ 1) :=
    part_congr haf (𝟙 _) (δ 1)
  obtain ⟨ω, hωf, hω₀⟩ := hΦ.exists_vertex_part 2 κ' A
    (calc part κ' (𝟙 _) (δ 0) = part v (δ 1) (𝟙 _) := h'.target
      _ = part t (const _ _ 1 ≫ σ 1 ≫ δ 2) (δ 1) :=
        (part_congr h.t₁ (const _ _ 1 ≫ σ 1 ≫ δ 2) (𝟙 _)).symm
      _ = part a (const _ _ 1) (const _ _ 0) := (part_congr ap (const _ _ 1) (𝟙 _)).symm
      _ = part A (𝟙 _) (const _ _ 0) := (part_congr hA (𝟙 _) (const _ _ 0)).symm)
  obtain ⟨N, hN⟩ := exists_part a (δ 2) (δ 3)
  obtain ⟨y, hy⟩ := exists_part t' (δ 2) (σ 0)
  obtain ⟨c, hc⟩ := exists_part t' (σ 1 ≫ δ 2) (𝟙 _)
  have N₁ : part N (δ 1) (𝟙 _) = part v (δ 1) (σ 0 ≫ σ 0) :=
    calc part N (δ 1) (𝟙 _) = part a (δ 1 ≫ δ 1) (δ 3) := part_congr hN (δ 1) (𝟙 _)
      _ = part q (δ 1) (δ 3 ≫ σ 1) := part_congr ha₁ (δ 1) (δ 3)
      _ = part κ (𝟙 _) (δ 3 ≫ σ 1 ≫ σ 0) := part_congr h.qs (𝟙 _) (δ 3 ≫ σ 1)
      _ = part v (δ 1) (σ 0 ≫ σ 0) := part_congr h.source (𝟙 _) (σ 0 ≫ σ 0)
  obtain ⟨n, hn₂, hn₁, hnf, hn₀⟩ := hΦ.exists_triangle_of_source 0 N y t c
    (calc part t (𝟙 _) (δ 0) = part v (σ 1) (𝟙 _) := h.t₀
      _ = part t' (σ 1 ≫ δ 2) (δ 1) := (part_congr h'.t₁ (σ 1 ≫ δ 2) (𝟙 _)).symm
      _ = part c (𝟙 _) (const _ _ 0) := (part_congr hc (𝟙 _) (δ 1)).symm)
    (calc part N (δ 1) (𝟙 _) = part v (δ 1) (σ 0 ≫ σ 0) := N₁
      _ = part t' (δ 1 ≫ δ 1) (σ 0) := (part_congr h'.tl (δ 1) (σ 0)).symm
      _ = part y (δ 1) (𝟙 _) := (part_congr hy (δ 1) (𝟙 _)).symm)
    (calc part t (δ 2) (𝟙 _) = part a (δ 2) (initialEdge 1) := (part_congr haf (δ 2) (𝟙 _)).symm
      _ = part N (𝟙 _) (initialEdge 0) := (part_congr hN (𝟙 _) (initialEdge 0)).symm)
    (calc part c (δ 2) (𝟙 _) = part t' (δ 2) (𝟙 _) := part_congr hc (δ 2) (𝟙 _)
      _ = part m (δ 2) (δ 2) := (part_congr hmf (δ 2) (𝟙 _)).symm
      _ = part a (δ 2) (δ 2 ≫ δ 0) := (part_congr ha₀ (δ 2) (δ 2)).symm
      _ = part N (𝟙 _) (δ 0) := (part_congr hN (𝟙 _) (δ 0)).symm)
    (calc part t (δ 1) (𝟙 _) = part v (𝟙 _) (σ 0) := h.tl
      _ = part t' (δ 2) (σ 0 ≫ δ 1) := (part_congr h'.t₁ (δ 2) (σ 0)).symm
      _ = part y (𝟙 _) (initialEdge 0) := (part_congr hy (𝟙 _) (initialEdge 0)).symm)
    (calc part c (δ 1) (𝟙 _) = part t' (δ 2) (𝟙 _) := part_congr hc (δ 1) (𝟙 _)
      _ = part y (𝟙 _) (δ 0) := (part_congr hy (𝟙 _) (δ 0)).symm)
  -- the edge to the simplex
  obtain ⟨x, hx⟩ := exists_part κ' (𝟙 _) (σ 1 ≫ σ 1 : ⦋3⦌ ⟶ ⦋1⦌)
  obtain ⟨B, hB⟩ := exists_part ω (𝟙 _) (δ 4)
  obtain ⟨d, hd⟩ := exists_part κ' (σ 0) (𝟙 _)
  obtain ⟨b₀, hb₀₁, hb₀₀, hb₀f, hb₀l⟩ := hΦ.exists_edge_part 1 x B d N
    (calc part d (𝟙 _) (δ 0) = part κ' (σ 0) (δ 0) := part_congr hd (𝟙 _) (δ 0)
      _ = part v (σ 0 ≫ δ 1) (𝟙 _) := part_congr h'.target (σ 0) (𝟙 _)
      _ = part t (δ 2) (δ 1) := (part_congr h.t₁ (δ 2) (𝟙 _)).symm
      _ = part a (δ 2) (const _ _ 0) := (part_congr ap (δ 2) (𝟙 _)).symm
      _ = part N (𝟙 _) (const _ _ 0) := (part_congr hN (𝟙 _) (const _ _ 0)).symm)
    (calc part d (δ 1) (𝟙 _) = part κ' (𝟙 _) (𝟙 _) := part_congr hd (δ 1) (𝟙 _)
      _ = part x (𝟙 _) (initialEdge 1) := (part_congr hx (𝟙 _) (initialEdge 1)).symm)
    (calc part N (δ 1) (𝟙 _) = part v (δ 1) (σ 0 ≫ σ 0) := N₁
      _ = part κ' (𝟙 _) (σ 0 ≫ σ 0 ≫ δ 0) := (part_congr h'.target (𝟙 _) (σ 0 ≫ σ 0)).symm
      _ = part x (𝟙 _) (δ 0) := (part_congr hx (𝟙 _) (δ 0)).symm)
    (calc part d (δ 0) (𝟙 _) = part κ' (𝟙 _) (𝟙 _) := part_congr hd (δ 0) (𝟙 _)
      _ = part ω (𝟙 _) (initialEdge 2) := hωf.symm
      _ = part B (𝟙 _) (initialEdge 1) := (part_congr hB (𝟙 _) (initialEdge 1)).symm)
    (calc part N (δ 0) (𝟙 _) = part a (const _ _ 1) (δ 3) := part_congr hN (δ 0) (𝟙 _)
      _ = part A (𝟙 _) (δ 3) := (part_congr hA (𝟙 _) (δ 3)).symm
      _ = part ω (𝟙 _) (δ 3 ≫ δ 0) := (part_congr hω₀ (𝟙 _) (δ 3)).symm
      _ = part B (𝟙 _) (δ 0) := (part_congr hB (𝟙 _) (δ 0)).symm)
  obtain ⟨z, hz⟩ := exists_part q' (𝟙 _) (σ 1)
  obtain ⟨e, he⟩ := exists_part t' (σ 0 ≫ δ 0) (𝟙 _)
  obtain ⟨b, hb₂, hb₁, hbf, hb₀'⟩ := hΦ.exists_triangle_of_source 1 b₀ z e n
    (calc part e (𝟙 _) (δ 0) = part t' (σ 0 ≫ δ 0) (δ 0) := part_congr he (𝟙 _) (δ 0)
      _ = part v (σ 0) (𝟙 _) := part_congr h'.t₀ (σ 0 ≫ δ 0) (𝟙 _)
      _ = part t (𝟙 _) (δ 1) := h.t₁.symm
      _ = part n (𝟙 _) (const _ _ 0) := (part_congr hnf (𝟙 _) (δ 1)).symm)
    (calc part b₀ (δ 1) (𝟙 _) = part x (𝟙 _) (𝟙 _) := hb₀₁
      _ = part κ' (𝟙 _) (σ 1 ≫ σ 1) := hx
      _ = part q' (δ 1) (σ 1) := (part_congr h'.qs (𝟙 _) (σ 1)).symm
      _ = part z (δ 1) (𝟙 _) := (part_congr hz (δ 1) (𝟙 _)).symm)
    (calc part e (δ 2) (𝟙 _) = part t' (σ 0 ≫ const _ _ 1) (𝟙 _) := part_congr he (δ 2) (𝟙 _)
      _ = part κ' (σ 0) (𝟙 _) := part_congr h'.middle (σ 0) (𝟙 _)
      _ = part d (𝟙 _) (𝟙 _) := hd.symm
      _ = part b₀ (𝟙 _) (initialEdge 1) := hb₀f.symm)
    (calc part n (δ 2) (𝟙 _) = part N (𝟙 _) (𝟙 _) := hn₂
      _ = part b₀ (𝟙 _) (δ 0) := hb₀l.symm)
    (calc part e (δ 1) (𝟙 _) = part t' (δ 0) (𝟙 _) := part_congr he (δ 1) (𝟙 _)
      _ = part q' (𝟙 _) (δ 2) := h'.q₂.symm
      _ = part z (𝟙 _) (initialEdge 1) := (part_congr hz (𝟙 _) (initialEdge 1)).symm)
    (calc part n (δ 1) (𝟙 _) = part y (𝟙 _) (𝟙 _) := hn₁
      _ = part t' (δ 2) (σ 0) := hy
      _ = part q' (𝟙 _) (σ 0 ≫ δ 0) := (part_congr h'.q₀ (𝟙 _) (σ 0)).symm
      _ = part z (𝟙 _) (δ 0) := (part_congr hz (𝟙 _) (δ 0)).symm)
  refine ⟨m, a, ω, n, b, ⟨hm₁, hmf, hm₀⟩, ⟨ha₁, haf, ha₀⟩, ⟨hωf, hω₀.trans hA⟩,
    ⟨hn₂.trans hN, hn₁.trans hy, part_congr hnf (𝟙 _) (𝟙 _), hn₀.trans hc⟩, ?_, hb₁.trans hz,
    hbf.trans he, hb₀'⟩
  calc part b (const _ _ 1) (𝟙 _) = part b₀ (δ 0) (𝟙 _) := part_congr hb₂ (δ 0) (𝟙 _)
    _ = part B (𝟙 _) (𝟙 _) := hb₀₀
    _ = part ω (𝟙 _) (δ 4) := hB

/-- The members of a family of triangles have the sides `f` and `g`. -/
structure PartSides {m : ℕ} (x : Δ[m] ⟶ Φ _⦋2⦌) (f g : Δ[0] ⟶ Φ _⦋1⦌) : Prop where
  first : part x (𝟙 _) (δ 2) = part f (const _ _ 0) (𝟙 _)
  last : part x (𝟙 _) (δ 0) = part g (const _ _ 0) (𝟙 _)

section

variable {f g : Δ[0] ⟶ Φ _⦋1⦌}

/-- Parts have the same sides. -/
theorem PartSides.of_part {l m : ℕ} {x : Δ[m] ⟶ Φ _⦋2⦌} (h : PartSides x f g) {y : Δ[l] ⟶ Φ _⦋2⦌}
    {ψ : ⦋l⦌ ⟶ ⦋m⦌} (hy : part y (𝟙 _) (𝟙 _) = part x ψ (𝟙 _)) : PartSides y f g :=
  ⟨(part_congr hy (𝟙 _) (δ 2) (Category.comp_id _) (by decide) rfl rfl).trans
    (part_congr h.first ψ (𝟙 _) (by simp) (by decide)
      (SimplexCategory.isTerminalZero.hom_ext _ _) (by decide)),
    (part_congr hy (𝟙 _) (δ 0) (Category.comp_id _) (by decide) rfl rfl).trans
    (part_congr h.last ψ (𝟙 _) (by simp) (by decide)
      (SimplexCategory.isTerminalZero.hom_ext _ _) (by decide))⟩

/-- The sides meet. -/
theorem PartSides.meet {m : ℕ} {x : Δ[m] ⟶ Φ _⦋2⦌} (h : PartSides x f g) (l : ℕ) :
    part f (const ⦋l⦌ _ 0) (δ 0) = part g (const ⦋l⦌ _ 0) (δ 1) :=
  have e : part f (𝟙 _) (δ 0) = part g (𝟙 _) (δ 1) :=
    calc part f (𝟙 _) (δ 0) = part x (const _ _ 0) (const _ _ 1) :=
        (part_congr h.first (const _ _ 0) (δ 0) (by simp) (by decide)
          (SimplexCategory.isTerminalZero.hom_ext _ _) (by decide)).symm
      _ = part g (𝟙 _) (δ 1) := part_congr h.last (const _ _ 0) (δ 1) (by simp) (by decide)
          (SimplexCategory.isTerminalZero.hom_ext _ _) (by decide)
  part_congr e (const _ _ 0) (𝟙 _) (Category.comp_id _) (by decide) (Category.comp_id _) (by decide)

/-- Triangles with the same sides are joined by a morphism. -/
theorem PartSides.exists_edge {K L : Δ[0] ⟶ Φ _⦋2⦌} (hK : PartSides K f g) (hL : PartSides L f g)
    (hΦ : IsSegalFamily Φ) : ∃ T : Δ[1] ⟶ Φ _⦋2⦌, PartSides T f g ∧
      part T (δ 1) (𝟙 _) = part K (𝟙 _) (𝟙 _) ∧ part T (δ 0) (𝟙 _) = part L (𝟙 _) (𝟙 _) := by
  obtain ⟨a, ha⟩ := exists_part f (σ 0) (𝟙 _)
  obtain ⟨b, hb⟩ := exists_part g (σ 0) (𝟙 _)
  obtain ⟨T, h₁, h₀, hf, hg⟩ := hΦ.exists_edge_part 0 K L a b
    (calc part a (𝟙 _) (δ 0) = part f (const _ _ 0) (δ 0) := part_congr ha (𝟙 _) (δ 0)
      _ = part g (const _ _ 0) (δ 1) := hK.meet 1
      _ = part b (𝟙 _) (const _ _ 0) := (part_congr hb (𝟙 _) (δ 1)).symm)
    (calc part a (δ 1) (𝟙 _) = part f (𝟙 _) (𝟙 _) := part_congr ha (δ 1) (𝟙 _)
      _ = part K (𝟙 _) (initialEdge 0) := (part_congr hK.first (𝟙 _) (𝟙 _)).symm)
    (calc part b (δ 1) (𝟙 _) = part g (𝟙 _) (𝟙 _) := part_congr hb (δ 1) (𝟙 _)
      _ = part K (𝟙 _) (δ 0) := (part_congr hK.last (𝟙 _) (𝟙 _)).symm)
    (calc part a (δ 0) (𝟙 _) = part f (𝟙 _) (𝟙 _) := part_congr ha (δ 0) (𝟙 _)
      _ = part L (𝟙 _) (initialEdge 0) := (part_congr hL.first (𝟙 _) (𝟙 _)).symm)
    (calc part b (δ 0) (𝟙 _) = part g (𝟙 _) (𝟙 _) := part_congr hb (δ 0) (𝟙 _)
      _ = part L (𝟙 _) (δ 0) := (part_congr hL.last (𝟙 _) (𝟙 _)).symm)
  exact ⟨T, ⟨calc part T (𝟙 _) (δ 2) = part a (𝟙 _) (𝟙 _) := part_congr hf (𝟙 _) (𝟙 _)
      _ = part f (const _ _ 0) (𝟙 _) := part_congr ha (𝟙 _) (𝟙 _),
    hg.trans (part_congr hb (𝟙 _) (𝟙 _))⟩, h₁, h₀⟩

/-- Three such morphisms bound a triangle. -/
theorem PartSides.exists_triangle {x : Fin 3 → (Δ[1] ⟶ Φ _⦋2⦌)} (hx : ∀ i, PartSides (x i) f g)
    (hΦ : IsSegalFamily Φ) (h₀₁ : part (x 0) (δ 0) (𝟙 _) = part (x 1) (δ 0) (𝟙 _))
    (h₀₂ : part (x 0) (δ 1) (𝟙 _) = part (x 2) (δ 0) (𝟙 _))
    (h₁₂ : part (x 1) (δ 1) (𝟙 _) = part (x 2) (δ 1) (𝟙 _)) :
    ∃ z : Δ[2] ⟶ Φ _⦋2⦌, ∀ i, part z (δ i) (𝟙 _) = part (x i) (𝟙 _) (𝟙 _) := by
  obtain ⟨a, ha⟩ := exists_part f (const ⦋2⦌ _ 0) (𝟙 _)
  obtain ⟨b, hb⟩ := exists_part g (const ⦋2⦌ _ 0) (𝟙 _)
  obtain ⟨z, hz, -⟩ := hΦ.exists_triangle_part 0 x a b
    (calc part a (𝟙 _) (δ 0) = part f (const _ _ 0) (δ 0) := part_congr ha (𝟙 _) (δ 0)
      _ = part g (const _ _ 0) (δ 1) := (hx 0).meet 2
      _ = part b (𝟙 _) (const _ _ 0) := (part_congr hb (𝟙 _) (δ 1)).symm) h₀₁ h₀₂ h₁₂
    (fun i => (part_congr ha (δ i) (𝟙 _) (Category.comp_id _) (by decide) rfl rfl).trans
      (part_congr (hx i).first (𝟙 _) (𝟙 _) rfl (by decide)
        (SimplexCategory.isTerminalZero.hom_ext _ _) (by decide)).symm)
    (fun i => (part_congr hb (δ i) (𝟙 _) (Category.comp_id _) (by decide) rfl rfl).trans
      (part_congr (hx i).last (𝟙 _) (𝟙 _) rfl (by decide)
        (SimplexCategory.isTerminalZero.hom_ext _ _) (by decide)).symm)
  exact ⟨z, hz⟩

end

/-- A family indexed by a triangle composes its sides. -/
theorem isComposite_of_part {k : ℕ} {x y w : Δ[1] ⟶ Φ _⦋k⦌} (z : Δ[2] ⟶ Φ _⦋k⦌)
    (hx : part z (δ 2) (𝟙 _) = x) (hy : part z (δ 0) (𝟙 _) = y) (hw : part z (δ 1) (𝟙 _) = w) :
    HoArrow.IsComposite (partCell x) (partCell y) (partCell w) := by
  subst hx hy hw
  exact isComposite_cell z (part_id _).symm (part_id _).symm (part_id _).symm

/-- A companion is left adjoint to the conjoint. -/
theorem exists_unitCounitCellOf_companion (hΦ : IsSegalFamily Φ) (h : Binding v κ t q)
    (h' : CoBinding v κ' t' q')
    (hq : HoArrow.IsComposite (HoArrow.id (chainAt κ)) (partCell (part q (𝟙 _) (δ 1)))
      (HoArrow.id (chainAt κ)))
    (hq' : HoArrow.IsComposite (partCell (part q' (𝟙 _) (δ 1))) (HoArrow.id (chainAt κ'))
      (HoArrow.id (chainAt κ'))) :
    ∃ (ω : Δ[0] ⟶ Φ _⦋4⦌) (η ε : HoArrow (chains Φ _⦋1⦌)),
      UnitCounitCellOf (chains Φ) (chainAt ω) η ε ∧
        part ω (𝟙 _) (mkOfLe 1 2 (by decide)) = part κ (𝟙 _) (𝟙 _) := by
  obtain ⟨m, a, ω, n, b, ⟨m₁, mf, m₀⟩, ⟨a₁, af, a₀⟩, ⟨ωf, ω₀⟩, ⟨n₂, n₁, nf, n₀⟩, bω, b₁, bf, b₀⟩ :=
    exists_second hΦ h h'
  -- the edges of the simplex
  have ω₁₂ : part ω (𝟙 _) (mkOfLe 1 2 (by decide)) = part κ (𝟙 _) (𝟙 _) :=
    calc part ω (𝟙 _) (mkOfLe 1 2 (by decide)) = part a (const _ _ 1) (initialEdge 1) :=
        part_congr ω₀ (𝟙 _) (initialEdge 1)
      _ = part t (const _ _ 1) (𝟙 _) := part_congr af (const _ _ 1) (𝟙 _)
      _ = part κ (𝟙 _) (𝟙 _) := h.middle
  have ω₂₃ : part ω (𝟙 _) (mkOfLe 2 3 (by decide)) = part κ' (𝟙 _) (𝟙 _) :=
    calc part ω (𝟙 _) (mkOfLe 2 3 (by decide)) = part a (const _ _ 1) (δ 2 ≫ δ 0) :=
        part_congr ω₀ (𝟙 _) (δ 2 ≫ δ 0)
      _ = part m (const _ _ 1) (δ 2) := part_congr a₀ (const _ _ 1) (δ 2)
      _ = part t' (const _ _ 1) (𝟙 _) := part_congr mf (const _ _ 1) (𝟙 _)
      _ = part κ' (𝟙 _) (𝟙 _) := h'.middle
  have ω₃₄ : part ω (𝟙 _) (mkOfLe 3 4 (by decide)) = part κ (𝟙 _) (𝟙 _) :=
    calc part ω (𝟙 _) (mkOfLe 3 4 (by decide)) = part a (const _ _ 1) (δ 0 ≫ δ 0) :=
        part_congr ω₀ (𝟙 _) (δ 0 ≫ δ 0)
      _ = part m (const _ _ 1) (δ 0) := part_congr a₀ (const _ _ 1) (δ 0)
      _ = part t (const _ _ 1) (𝟙 _) := part_congr m₀ (const _ _ 1) (𝟙 _)
      _ = part κ (𝟙 _) (𝟙 _) := h.middle
  -- the comparison of the two triangles
  obtain ⟨K, hK⟩ := exists_part ω (𝟙 _) (mkOfLeComp 0 1 2 (by decide) (by decide))
  obtain ⟨L, hL⟩ := exists_part ω (𝟙 _) (mkOfLeComp 2 3 4 (by decide) (by decide))
  have sK : PartSides K κ' κ :=
    ⟨calc part K (𝟙 _) (δ 2) = part ω (𝟙 _) (initialEdge 2) := part_congr hK (𝟙 _) (δ 2)
        _ = part κ' (const _ _ 0) (𝟙 _) := part_congr ωf (𝟙 _) (𝟙 _),
      calc part K (𝟙 _) (δ 0) = part ω (𝟙 _) (mkOfLe 1 2 (by decide)) := part_congr hK (𝟙 _) (δ 0)
        _ = part κ (const _ _ 0) (𝟙 _) := part_congr ω₁₂ (𝟙 _) (𝟙 _)⟩
  have sL : PartSides L κ' κ :=
    ⟨calc part L (𝟙 _) (δ 2) = part ω (𝟙 _) (mkOfLe 2 3 (by decide)) := part_congr hL (𝟙 _) (δ 2)
        _ = part κ' (const _ _ 0) (𝟙 _) := part_congr ω₂₃ (𝟙 _) (𝟙 _),
      calc part L (𝟙 _) (δ 0) = part ω (𝟙 _) (mkOfLe 3 4 (by decide)) := part_congr hL (𝟙 _) (δ 0)
        _ = part κ (const _ _ 0) (𝟙 _) := part_congr ω₃₄ (𝟙 _) (𝟙 _)⟩
  obtain ⟨T, sT, T₁, T₀⟩ := sK.exists_edge sL hΦ
  obtain ⟨T', sT', T₁', T₀'⟩ := sL.exists_edge sK hΦ
  obtain ⟨iK, hiK⟩ := exists_part K (σ 0) (𝟙 _)
  obtain ⟨iL, hiL⟩ := exists_part L (σ 0) (𝟙 _)
  obtain ⟨z, hz⟩ := PartSides.exists_triangle (x := ![T', iK, T]) (f := κ') (g := κ)
    (fun i => by fin_cases i; exacts [sT', sK.of_part hiK, sT]) hΦ
    (T₀'.trans (part_congr hiK (δ 0) (𝟙 _)).symm) (T₁'.trans T₀.symm)
    ((part_congr hiK (δ 1) (𝟙 _)).trans T₁.symm)
  obtain ⟨z', hz'⟩ := PartSides.exists_triangle (x := ![T, iL, T']) (f := κ') (g := κ)
    (fun i => by fin_cases i; exacts [sT, sL.of_part hiL, sT']) hΦ
    (T₀.trans (part_congr hiL (δ 0) (𝟙 _)).symm) (T₁.trans T₀'.symm)
    ((part_congr hiL (δ 1) (𝟙 _)).trans T₁'.symm)
  -- the comparison of the two counits
  obtain ⟨E, hE⟩ := exists_part b (δ 0) (δ 3)
  obtain ⟨E', hE'⟩ := exists_part a (δ 0) (δ 0)
  obtain ⟨c, hc⟩ := exists_part t' (σ 0 ≫ δ 0) (𝟙 _)
  obtain ⟨d, hd⟩ := exists_part t (σ 0 ≫ δ 0) (𝟙 _)
  obtain ⟨w, hw, -⟩ := hΦ.exists_triangle_part 0 ![E, E', T'] c d
    (calc part c (𝟙 _) (δ 0) = part t' (σ 0 ≫ δ 0) (δ 0) := part_congr hc (𝟙 _) (δ 0)
      _ = part v (σ 0) (𝟙 _) := part_congr h'.t₀ (σ 0 ≫ δ 0) (𝟙 _)
      _ = part t (σ 0 ≫ δ 0) (δ 1) := (part_congr h.t₁ (σ 0 ≫ δ 0) (𝟙 _)).symm
      _ = part d (𝟙 _) (const _ _ 0) := (part_congr hd (𝟙 _) (δ 1)).symm)
    (calc part E (δ 0) (𝟙 _) = part b (δ 0 ≫ δ 1) (δ 3) := part_congr hE (δ 0) (𝟙 _)
      _ = part q' (δ 0) (δ 3 ≫ σ 1) := part_congr b₁ (δ 0) (δ 3)
      _ = part κ' (𝟙 _) (σ 0 ≫ σ 0 ≫ δ 1) := part_congr h'.qt (𝟙 _) (δ 3 ≫ σ 1)
      _ = part v (δ 0) (σ 0 ≫ σ 0) := part_congr h'.source (𝟙 _) (σ 0 ≫ σ 0)
      _ = part κ (𝟙 _) (σ 0 ≫ σ 0 ≫ δ 0) := (part_congr h.target (𝟙 _) (σ 0 ≫ σ 0)).symm
      _ = part q (δ 0) (δ 0 ≫ σ 1) := (part_congr h.qt (𝟙 _) (δ 0 ≫ σ 1)).symm
      _ = part a (δ 0 ≫ δ 1) (δ 0) := (part_congr a₁ (δ 0) (δ 0)).symm
      _ = part E' (δ 0) (𝟙 _) := (part_congr hE' (δ 0) (𝟙 _)).symm)
    (calc part E (δ 1) (𝟙 _) = part b (const _ _ 1) (δ 3) := part_congr hE (δ 1) (𝟙 _)
      _ = part ω (𝟙 _) (δ 3 ≫ δ 4) := part_congr bω (𝟙 _) (δ 3)
      _ = part K (𝟙 _) (𝟙 _) := (part_congr hK (𝟙 _) (𝟙 _)).symm
      _ = part T' (δ 0) (𝟙 _) := T₀'.symm)
    (calc part E' (δ 1) (𝟙 _) = part a (const _ _ 1) (δ 0) := part_congr hE' (δ 1) (𝟙 _)
      _ = part ω (𝟙 _) (δ 0 ≫ δ 0) := (part_congr ω₀ (𝟙 _) (δ 0)).symm
      _ = part L (𝟙 _) (𝟙 _) := (part_congr hL (𝟙 _) (𝟙 _)).symm
      _ = part T' (δ 1) (𝟙 _) := T₁'.symm)
    (fun i => by
      fin_cases i
      · exact calc part c (δ 0) (𝟙 _) = part t' (δ 0) (𝟙 _) := part_congr hc (δ 0) (𝟙 _)
          _ = part b (δ 0) (initialEdge 1) := (part_congr bf (δ 0) (𝟙 _)).symm
          _ = part E (𝟙 _) (initialEdge 0) := (part_congr hE (𝟙 _) (initialEdge 0)).symm
      · exact calc part c (δ 1) (𝟙 _) = part t' (δ 0) (𝟙 _) := part_congr hc (δ 1) (𝟙 _)
          _ = part m (δ 0) (δ 2) := (part_congr mf (δ 0) (𝟙 _)).symm
          _ = part a (δ 0) (δ 2 ≫ δ 0) := (part_congr a₀ (δ 0) (δ 2)).symm
          _ = part E' (𝟙 _) (initialEdge 0) := (part_congr hE' (𝟙 _) (initialEdge 0)).symm
      · exact calc part c (δ 2) (𝟙 _) = part t' (σ 0 ≫ const _ _ 1) (𝟙 _) :=
            part_congr hc (δ 2) (𝟙 _)
          _ = part κ' (const _ _ 0) (𝟙 _) := part_congr h'.middle (σ 0) (𝟙 _)
          _ = part T' (𝟙 _) (initialEdge 0) := (part_congr sT'.first (𝟙 _) (𝟙 _)).symm)
    (fun i => by
      fin_cases i
      · exact calc part d (δ 0) (𝟙 _) = part t (δ 0) (𝟙 _) := part_congr hd (δ 0) (𝟙 _)
          _ = part n (δ 0) (δ 2) := (part_congr nf (δ 0) (𝟙 _)).symm
          _ = part b (δ 0) (δ 2 ≫ δ 0) := (part_congr b₀ (δ 0) (δ 2)).symm
          _ = part E (𝟙 _) (δ 0) := (part_congr hE (𝟙 _) (δ 0)).symm
      · exact calc part d (δ 1) (𝟙 _) = part t (δ 0) (𝟙 _) := part_congr hd (δ 1) (𝟙 _)
          _ = part m (δ 0) (δ 0) := (part_congr m₀ (δ 0) (𝟙 _)).symm
          _ = part a (δ 0) (δ 0 ≫ δ 0) := (part_congr a₀ (δ 0) (δ 0)).symm
          _ = part E' (𝟙 _) (δ 0) := (part_congr hE' (𝟙 _) (δ 0)).symm
      · exact calc part d (δ 2) (𝟙 _) = part t (σ 0 ≫ const _ _ 1) (𝟙 _) :=
            part_congr hd (δ 2) (𝟙 _)
          _ = part κ (const _ _ 0) (𝟙 _) := part_congr h.middle (σ 0) (𝟙 _)
          _ = part T' (𝟙 _) (δ 0) := sT'.last.symm)
  obtain ⟨η, hη⟩ := exists_part a (δ 2) (mkOfLe 0 2 (by decide))
  obtain ⟨ε, hε⟩ := exists_part b (δ 0) (mkOfLe 0 2 (by decide))
  obtain ⟨ε', hε'⟩ := exists_part a (δ 0) (mkOfLe 1 3 (by decide))
  obtain ⟨lη, hlη⟩ := exists_part a (δ 2) (mkOfLe 0 3 (by decide))
  obtain ⟨εl, hεl⟩ := exists_part a (δ 0) (mkOfLe 0 3 (by decide))
  obtain ⟨ηr, hηr⟩ := exists_part b (δ 2) (mkOfLe 0 3 (by decide))
  obtain ⟨rε, hrε⟩ := exists_part b (δ 0) (mkOfLe 0 3 (by decide))
  obtain ⟨Wηr, hWηr⟩ := exists_part b (δ 2) (δ 2)
  obtain ⟨Wrε, hWrε⟩ := exists_part b (δ 0) (δ 1)
  obtain ⟨Wlη, hWlη⟩ := exists_part a (δ 2) (δ 1)
  obtain ⟨Wεl, hWεl⟩ := exists_part a (δ 0) (δ 2)
  have η₁ : part η (δ 1) (𝟙 _) = part κ (𝟙 _) (σ 0 ≫ δ 1) :=
    calc part η (δ 1) (𝟙 _) = part a (δ 1 ≫ δ 1) (mkOfLe 0 2 (by decide)) :=
          part_congr hη (δ 1) (𝟙 _)
      _ = part q (δ 1) (δ 2) := part_congr a₁ (δ 1) (mkOfLe 0 2 (by decide))
      _ = part κ (𝟙 _) (σ 0 ≫ δ 1) := part_congr h.qs (𝟙 _) (δ 2)
  have e₁₂ : edgeOf (chains Φ) (chainAt ω) 1 2 = chainAt κ :=
    (edgeOf_chainAt ω 1 2).trans (congrArg chainAt (ω₁₂.trans (part_id κ)))
  have e₀₁ : edgeOf (chains Φ) (chainAt ω) 0 1 = chainAt κ' :=
    (edgeOf_chainAt ω 0 1).trans (congrArg chainAt (ωf.trans (part_id κ')))
  refine ⟨ω, partCell η, partCell ε, ⟨partCell T, partCell T', partCell η, partCell ε', partCell lη,
    partCell εl, partCell ηr, partCell rε,
    src_eq_triangleOf ?_, tgt_eq_triangleOf ?_, ?_, ?_, src_eq_edgeOf ?_, tgt_eq_edgeOf ?_,
    src_eq_edgeOf ?_, tgt_eq_edgeOf ?_, ?_, ?_,
    ⟨partCell Wηr, src_eq_triangleOf ?_, tgt_eq_triangleOf ?_, cell_map_eq_id ?_, cell_map ?_,
      cell_map ?_⟩,
    ⟨partCell Wrε, src_eq_triangleOf ?_, tgt_eq_triangleOf ?_, cell_map ?_, cell_map_eq_id ?_,
      cell_map ?_⟩,
    ⟨partCell Wlη, src_eq_triangleOf ?_, tgt_eq_triangleOf ?_, cell_map ?_, cell_map_eq_id ?_,
      cell_map ?_⟩,
    ⟨partCell Wεl, src_eq_triangleOf ?_, tgt_eq_triangleOf ?_, cell_map_eq_id ?_, cell_map ?_,
      cell_map ?_⟩,
    ⟨partCell (part q (𝟙 _) (δ 1)), ?_, ?_⟩, ⟨partCell (part q' (𝟙 _) (δ 1)), ?_, ?_⟩⟩, ω₁₂⟩
  -- the comparison of the triangles
  · exact T₁.trans (part_congr hK (𝟙 _) (𝟙 _))
  · exact T₀.trans (part_congr hL (𝟙 _) (𝟙 _))
  · rw [id_src (hiK.trans (part_congr T₁ (σ 0) (𝟙 _)).symm)]
    exact isComposite_cell z (hz 2) (hz 0) (hz 1)
  · rw [id_tgt (hiL.trans (part_congr T₀ (σ 0) (𝟙 _)).symm)]
    exact isComposite_cell z' (hz' 2) (hz' 0) (hz' 1)
  -- the unit and the counit
  · exact η₁.trans (part_congr ω₁₂ (𝟙 _) (σ 0 ≫ δ 1)).symm
  · calc part η (δ 0) (𝟙 _) = part a (const _ _ 1) (mkOfLe 0 2 (by decide)) :=
          part_congr hη (δ 0) (𝟙 _)
      _ = _ := (part_congr ω₀ (𝟙 _) (mkOfLe 0 2 (by decide))).symm
  · calc part ε (δ 1) (𝟙 _) = part b (const _ _ 1) (mkOfLe 0 2 (by decide)) :=
          part_congr hε (δ 1) (𝟙 _)
      _ = _ := part_congr bω (𝟙 _) (mkOfLe 0 2 (by decide))
  · calc part ε (δ 0) (𝟙 _) = part b (δ 0 ≫ δ 1) (mkOfLe 0 2 (by decide)) :=
          part_congr hε (δ 0) (𝟙 _)
      _ = part q' (δ 0) (δ 2) := part_congr b₁ (δ 0) (mkOfLe 0 2 (by decide))
      _ = part κ' (𝟙 _) (σ 0 ≫ δ 1) := part_congr h'.qt (𝟙 _) (δ 2)
      _ = _ := (part_congr ω₂₃ (𝟙 _) (σ 0 ≫ δ 1)).symm
  -- the copies of the unit and of the counit
  · obtain ⟨p, hp⟩ := exists_part κ (σ 0) (δ 1)
    obtain ⟨e, he⟩ := exists_part κ (σ 0) (σ 0 ≫ δ 1)
    obtain ⟨x, hx⟩ := exists_part η (σ 0 : ⦋2⦌ ⟶ ⦋1⦌) (𝟙 _)
    obtain ⟨g, hg⟩ := exists_part κ (const ⦋1⦌ _ 0) (𝟙 _)
    rw [show (partCell T').map ((chains Φ).δ 0) = partCell g from cell_map (sT'.last.trans hg.symm),
      show (partCell g).map ((chains Φ).δ 1) = partCell p from cell_map
        (calc part g (𝟙 _) (δ 1) = part κ (σ 0) (δ 1) := part_congr hg (𝟙 _) (δ 1)
          _ = part p (𝟙 _) (𝟙 _) := hp.symm),
      show (partCell p).map ((chains Φ).σ 0) = partCell e from cell_map
        (calc part p (𝟙 _) (σ 0) = part κ (σ 0) (σ 0 ≫ δ 1) := part_congr hp (𝟙 _) (σ 0)
          _ = part e (𝟙 _) (𝟙 _) := he.symm)]
    refine isComposite_cell x ?_ (part_congr hx (δ 0) (𝟙 _)) (part_congr hx (δ 1) (𝟙 _))
    calc part x (δ 2) (𝟙 _) = part η (σ 0 ≫ δ 1) (𝟙 _) := part_congr hx (δ 2) (𝟙 _)
      _ = part κ (σ 0) (σ 0 ≫ δ 1) := part_congr η₁ (σ 0) (𝟙 _)
      _ = part e (𝟙 _) (𝟙 _) := he.symm
  · obtain ⟨x, hx⟩ := exists_part w (𝟙 _) (δ 1)
    obtain ⟨e, he⟩ := exists_part T' (𝟙 _) (δ 1)
    rw [show (partCell T').map ((chains Φ).δ 1) = partCell e from cell_map he.symm]
    refine isComposite_cell x ?_ ?_ ?_
    · calc part x (δ 2) (𝟙 _) = part w (δ 2) (δ 1) := part_congr hx (δ 2) (𝟙 _)
        _ = part T' (𝟙 _) (δ 1) := part_congr (hw 2) (𝟙 _) (δ 1)
        _ = part e (𝟙 _) (𝟙 _) := he.symm
    · calc part x (δ 0) (𝟙 _) = part w (δ 0) (δ 1) := part_congr hx (δ 0) (𝟙 _)
        _ = part E (𝟙 _) (δ 1) := part_congr (hw 0) (𝟙 _) (δ 1)
        _ = part b (δ 0) (mkOfLe 0 2 (by decide)) := part_congr hE (𝟙 _) (δ 1)
        _ = part ε (𝟙 _) (𝟙 _) := hε.symm
    · calc part x (δ 1) (𝟙 _) = part w (δ 1) (δ 1) := part_congr hx (δ 1) (𝟙 _)
        _ = part E' (𝟙 _) (δ 1) := part_congr (hw 1) (𝟙 _) (δ 1)
        _ = part a (δ 0) (mkOfLe 1 3 (by decide)) := part_congr hE' (𝟙 _) (δ 1)
        _ = part ε' (𝟙 _) (𝟙 _) := hε'.symm
  -- the whiskerings
  · calc part Wηr (δ 1) (𝟙 _) = part b (δ 1 ≫ δ 1) (δ 2) := part_congr hWηr (δ 1) (𝟙 _)
      _ = part q' (δ 1) (𝟙 _) := part_congr b₁ (δ 1) (δ 2)
      _ = part κ' (𝟙 _) (σ 1) := h'.qs
      _ = _ := (part_congr ωf (𝟙 _) (σ 1)).symm
  · calc part Wηr (δ 0) (𝟙 _) = part b (const _ _ 1) (δ 2) := part_congr hWηr (δ 0) (𝟙 _)
      _ = _ := part_congr bω (𝟙 _) (δ 2)
  · calc part Wηr (𝟙 _) (δ 2) = part b (δ 2) (initialEdge 1) := part_congr hWηr (𝟙 _) (δ 2)
      _ = part t' (σ 0 ≫ const _ _ 1) (𝟙 _) := part_congr bf (δ 2) (𝟙 _)
      _ = part κ' (σ 0) (𝟙 _) := part_congr h'.middle (σ 0) (𝟙 _)
      _ = _ := (part_congr ωf (σ 0) (𝟙 _)).symm
  · calc part Wηr (𝟙 _) (δ 0) = part b (δ 2) (δ 1 ≫ δ 0) := part_congr hWηr (𝟙 _) (δ 0)
      _ = part n (δ 2) (δ 1) := part_congr b₀ (δ 2) (δ 1)
      _ = part a (δ 2) (mkOfLe 0 2 (by decide)) := part_congr n₂ (𝟙 _) (δ 1)
      _ = part η (𝟙 _) (𝟙 _) := hη.symm
  · exact (part_congr hWηr (𝟙 _) (δ 1)).trans hηr.symm
  · calc part Wrε (δ 1) (𝟙 _) = part b (const _ _ 1) (δ 1) := part_congr hWrε (δ 1) (𝟙 _)
      _ = _ := part_congr bω (𝟙 _) (δ 1)
  · calc part Wrε (δ 0) (𝟙 _) = part b (δ 0 ≫ δ 1) (δ 1) := part_congr hWrε (δ 0) (𝟙 _)
      _ = part q' (δ 0) (𝟙 _) := part_congr b₁ (δ 0) (δ 1)
      _ = part κ' (𝟙 _) (σ 0) := h'.qt
      _ = _ := (part_congr ω₂₃ (𝟙 _) (σ 0)).symm
  · exact (part_congr hWrε (𝟙 _) (δ 2)).trans hε.symm
  · calc part Wrε (𝟙 _) (δ 0) = part b (δ 0) (δ 0 ≫ δ 0) := part_congr hWrε (𝟙 _) (δ 0)
      _ = part n (δ 0) (δ 0) := part_congr b₀ (δ 0) (δ 0)
      _ = part t' (σ 0 ≫ const _ _ 1) (𝟙 _) := part_congr n₀ (δ 0) (𝟙 _)
      _ = part κ' (σ 0) (𝟙 _) := part_congr h'.middle (σ 0) (𝟙 _)
      _ = _ := (part_congr ω₂₃ (σ 0) (𝟙 _)).symm
  · exact (part_congr hWrε (𝟙 _) (δ 1)).trans hrε.symm
  · calc part Wlη (δ 1) (𝟙 _) = part a (δ 1 ≫ δ 1) (δ 1) := part_congr hWlη (δ 1) (𝟙 _)
      _ = part q (δ 1) (𝟙 _) := part_congr a₁ (δ 1) (δ 1)
      _ = part κ (𝟙 _) (σ 0) := h.qs
      _ = _ := (part_congr ω₃₄ (𝟙 _) (σ 0)).symm
  · calc part Wlη (δ 0) (𝟙 _) = part a (const _ _ 1) (δ 1) := part_congr hWlη (δ 0) (𝟙 _)
      _ = _ := (part_congr ω₀ (𝟙 _) (δ 1)).symm
  · exact (part_congr hWlη (𝟙 _) (δ 2)).trans hη.symm
  · calc part Wlη (𝟙 _) (δ 0) = part a (δ 2) (δ 0 ≫ δ 0) := part_congr hWlη (𝟙 _) (δ 0)
      _ = part m (δ 2) (δ 0) := part_congr a₀ (δ 2) (δ 0)
      _ = part t (σ 0 ≫ const _ _ 1) (𝟙 _) := part_congr m₀ (δ 2) (𝟙 _)
      _ = part κ (σ 0) (𝟙 _) := part_congr h.middle (σ 0) (𝟙 _)
      _ = _ := (part_congr ω₃₄ (σ 0) (𝟙 _)).symm
  · exact (part_congr hWlη (𝟙 _) (δ 1)).trans hlη.symm
  · calc part Wεl (δ 1) (𝟙 _) = part a (const _ _ 1) (δ 2) := part_congr hWεl (δ 1) (𝟙 _)
      _ = _ := (part_congr ω₀ (𝟙 _) (δ 2)).symm
  · calc part Wεl (δ 0) (𝟙 _) = part a (δ 0 ≫ δ 1) (δ 2) := part_congr hWεl (δ 0) (𝟙 _)
      _ = part q (δ 0) (𝟙 _) := part_congr a₁ (δ 0) (δ 2)
      _ = part κ (𝟙 _) (σ 1) := h.qt
      _ = _ := (part_congr ω₁₂ (𝟙 _) (σ 1)).symm
  · calc part Wεl (𝟙 _) (δ 2) = part a (δ 0) (initialEdge 1) := part_congr hWεl (𝟙 _) (δ 2)
      _ = part t (σ 0 ≫ const _ _ 1) (𝟙 _) := part_congr af (δ 0) (𝟙 _)
      _ = part κ (σ 0) (𝟙 _) := part_congr h.middle (σ 0) (𝟙 _)
      _ = _ := (part_congr ω₁₂ (σ 0) (𝟙 _)).symm
  · exact (part_congr hWεl (𝟙 _) (δ 0)).trans hε'.symm
  · exact (part_congr hWεl (𝟙 _) (δ 1)).trans hεl.symm
  -- the triangle identities
  · obtain ⟨x, hx⟩ := exists_part a (𝟙 _) (mkOfLe 0 3 (by decide))
    refine isComposite_of_part x ?_ ?_ ?_
    · calc part x (δ 2) (𝟙 _) = part a (δ 2) (mkOfLe 0 3 (by decide)) := part_congr hx (δ 2) (𝟙 _)
        _ = lη := hlη.symm.trans (part_id lη)
    · calc part x (δ 0) (𝟙 _) = part a (δ 0) (mkOfLe 0 3 (by decide)) := part_congr hx (δ 0) (𝟙 _)
        _ = εl := hεl.symm.trans (part_id εl)
    · calc part x (δ 1) (𝟙 _) = part a (δ 1) (mkOfLe 0 3 (by decide)) := part_congr hx (δ 1) (𝟙 _)
        _ = part q (𝟙 _) (δ 1) := part_congr a₁ (𝟙 _) (mkOfLe 0 3 (by decide))
  · rw [show (partCell T).map ((chains Φ).δ 0) = HoArrow.id (edgeOf (chains Φ) (chainAt ω) 1 2) from
      cell_map_eq_id (sT.last.trans (part_congr ω₁₂ (σ 0) (𝟙 _)).symm), e₁₂]
    exact hq
  · obtain ⟨x, hx⟩ := exists_part b (𝟙 _) (mkOfLe 0 3 (by decide))
    refine isComposite_of_part x ?_ ?_ ?_
    · calc part x (δ 2) (𝟙 _) = part b (δ 2) (mkOfLe 0 3 (by decide)) := part_congr hx (δ 2) (𝟙 _)
        _ = ηr := hηr.symm.trans (part_id ηr)
    · calc part x (δ 0) (𝟙 _) = part b (δ 0) (mkOfLe 0 3 (by decide)) := part_congr hx (δ 0) (𝟙 _)
        _ = rε := hrε.symm.trans (part_id rε)
    · calc part x (δ 1) (𝟙 _) = part b (δ 1) (mkOfLe 0 3 (by decide)) := part_congr hx (δ 1) (𝟙 _)
        _ = part q' (𝟙 _) (δ 1) := part_congr b₁ (𝟙 _) (mkOfLe 0 3 (by decide))
  · rw [show (partCell T').map ((chains Φ).δ 2) = HoArrow.id (edgeOf (chains Φ) (chainAt ω) 0 1)
    from
      cell_map_eq_id (sT'.first.trans (part_congr ωf (σ 0) (𝟙 _)).symm), e₀₁]
    exact hq'

/-- The data of a companion, for families of simplices. -/
theorem Companion.binding {v : Φ _⦋0⦌ _⦋1⦌} (K : Companion 1 v) :
    Binding (SSet.yonedaEquiv.symm v) (SSet.yonedaEquiv.symm K.arrow)
      (SSet.yonedaEquiv.symm K.triangle) (SSet.yonedaEquiv.symm K.square) := by
  constructor <;> simp only [part_symm_left, part_symm_right] <;>
    refine congrArg SSet.yonedaEquiv.symm ?_
  exacts [K.end_triangle, K.end_rev_triangle, K.triangle_long, K.square_first, K.square_last,
    K.square_source, K.square_target]

/-- The data of a conjoint, for families of simplices. -/
theorem Companion.coBinding {v : Φ _⦋0⦌ _⦋1⦌} (K : Companion 0 v) :
    CoBinding (SSet.yonedaEquiv.symm v) (SSet.yonedaEquiv.symm K.arrow)
      (SSet.yonedaEquiv.symm K.triangle) (SSet.yonedaEquiv.symm K.square) := by
  constructor <;> simp only [part_symm_left, part_symm_right] <;>
    refine congrArg SSet.yonedaEquiv.symm ?_
  exacts [K.end_rev_triangle, K.end_triangle, K.triangle_long, K.square_last, K.square_first,
    K.square_source, K.square_target]

/-- The point of the family that a simplex gives. -/
theorem chainAt_symm {k : ℕ} (x : Φ _⦋k⦌ _⦋0⦌) : chainAt (SSet.yonedaEquiv.symm x)
    = chainPoint x := by
  rw [chainAt, chainPoint]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- A triangle composes its sides. -/
theorem isComposite_simplex {k : ℕ} {x y w : Δ[1] ⟶ Φ _⦋k⦌} (s : Φ _⦋k⦌ _⦋2⦌)
    (h₂ : SSet.yonedaEquiv.symm ((Φ _⦋k⦌).δ 2 s) = x)
    (h₀ : SSet.yonedaEquiv.symm ((Φ _⦋k⦌).δ 0 s) = y)
    (h₁ : SSet.yonedaEquiv.symm ((Φ _⦋k⦌).δ 1 s) = w) :
    HoArrow.IsComposite (partCell x) (partCell y) (partCell w) :=
  isComposite_of_part (SSet.yonedaEquiv.symm s) ((part_symm_left _ _).trans h₂)
    ((part_symm_left _ _).trans h₀) ((part_symm_left _ _).trans h₁)

/-- An edge whose composite with the identity is the identity can also be composed with it on the
other side. -/
theorem exists_simplex_of_comp_id {X : SSet.{u}} [SSet.Quasicategory X] {x : X _⦋0⦌} (t : X _⦋2⦌)
    (h₀ : X.δ 0 t = X.σ 0 x) (h₁ : X.δ 1 t = X.σ 0 x) :
    ∃ s : X _⦋2⦌, X.δ 2 s = X.σ 0 x ∧ X.δ 0 s = X.δ 2 t ∧ X.δ 1 s = X.σ 0 x := by
  let c : SSet.Edge x x := SSet.Edge.mk (X.δ 2 t)
    ((SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl t).trans ((congrArg _ h₁).trans
      (SSet.δ_comp_σ_succ_apply 0 x)))
    ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).trans
      ((congrArg _ h₀).trans (SSet.δ_comp_σ_succ_apply 0 x)))
  have hc := (TwoCells.nonempty_compStruct_iff c (SSet.Edge.id _) (SSet.Edge.id _)).1
    ⟨SSet.Edge.CompStruct.mk t rfl h₀ h₁⟩
  have hid : SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.id x).toTruncated = 𝟙 _ :=
    SSet.Truncated.HomotopyCategory.homMk_id _
  rw [hid, Category.comp_id] at hc
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (SSet.Edge.id _) c (SSet.Edge.id _)).2
    (by rw [hid, hc, Category.comp_id])
  exact ⟨s.simplex, s.d₂, s.d₀, s.d₁⟩

/-- **A companion has a right adjoint**, the conjoint. -/
theorem Companion.hasRightAdjointArrow (hΦ : IsSegalFamily Φ) {v : Φ _⦋0⦌ _⦋1⦌}
    (K : Companion 1 v) (K' : Companion 0 v) : HasRightAdjointArrow K.arrow := by
  have hd (x : Φ _⦋1⦌ _⦋0⦌) : SSet.yonedaEquiv.symm ((Φ _⦋1⦌).σ 0 x) =
      part (SSet.yonedaEquiv.symm x) (σ 0) (𝟙 _) := (part_symm_left _ _).symm
  have hs (x : Φ _⦋2⦌ _⦋1⦌) : SSet.yonedaEquiv.symm ((Φ.δ 1).app _ x) =
      part (SSet.yonedaEquiv.symm x) (𝟙 _) (δ 1) := (part_symm_right _ _).symm
  have := hΦ.isIsofibration_ends.1
  have := hΦ.quasicategory_zero
  obtain ⟨s, s₂, s₀, s₁⟩ := exists_simplex_of_comp_id K.homotopy K.homotopy_last K.homotopy_long
  have hq : HoArrow.IsComposite (HoArrow.id (chainAt (SSet.yonedaEquiv.symm K.arrow)))
      (partCell (part (SSet.yonedaEquiv.symm K.square) (𝟙 _) (δ 1)))
      (HoArrow.id (chainAt (SSet.yonedaEquiv.symm K.arrow))) := by
    rw [id_chainAt]
    exact isComposite_simplex s ((congrArg _ s₂).trans (hd _))
      ((congrArg _ (s₀.trans K.homotopy_first)).trans (hs _)) ((congrArg _ s₁).trans (hd _))
  have hq' : HoArrow.IsComposite (partCell (part (SSet.yonedaEquiv.symm K'.square) (𝟙 _) (δ 1)))
      (HoArrow.id (chainAt (SSet.yonedaEquiv.symm K'.arrow)))
      (HoArrow.id (chainAt (SSet.yonedaEquiv.symm K'.arrow))) := by
    rw [id_chainAt]
    exact isComposite_simplex K'.homotopy ((congrArg _ K'.homotopy_first).trans (hs _))
      ((congrArg _ K'.homotopy_last).trans (hd _)) ((congrArg _ K'.homotopy_long).trans (hd _))
  obtain ⟨ω, η, ε, h, hω⟩ :=
    exists_unitCounitCellOf_companion hΦ K.binding K'.coBinding hq hq'
  obtain ⟨h₁, h₂⟩ := isTwoMorphism_of_unitCounitCellOf (isCompleteSegalSpace_chains_row _).1 h
  rw [part_id] at hω
  refine ⟨chainAt ω, η, ε, h, h₁, h₂, ?_⟩
  have e : edgeOf (chains Φ) (chainAt ω) 1 2 = chainPoint K.arrow :=
    (edgeOf_chainAt ω 1 2).trans ((congrArg chainAt hω).trans (chainAt_symm _))
  rw [e]

end Supplements
