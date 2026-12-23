/-
The stabilisers of the edges of the flipped tree of a doubled cut.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.DoubleTree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.EdgeEnd
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FlipSplitting
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusGroup

/-!
# Stabilisers of edges

Let the group extended by the flip act on a tree and an injective equivariant map take the regions
of the doubled cut to its vertices.  What fixes the two ends of a wall comes from the torus of the
wall, with a reflection when the torus meets the seam: so it is a toral or an annular end.

## Main definitions

* `LowDimensionalTopology.Chambers.wallStabiliser`: what fixes the images of the ends of a wall.

## Main results

* `LowDimensionalTopology.Chambers.exists_toralEnd_wall`: a torus off the seam.
* `LowDimensionalTopology.Chambers.exists_annularEnd_wall`: a torus turned over by the flip.
-/

noncomputable section

open Set Function Topology MulAction
open Canon (Piece TwoSidedCut Torus)
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] [T2Space M] {D : Doubling X M}
  {a₀ : D.seam} {W : Type} [MulAction (D.FlipGroup a₀) W] {C : TwoSidedCut X}
  {hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam}
  (f : Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ → W)

/-- What fixes the images of the two ends of a wall. -/
def wallStabiliser (e : Piece (D.base a₀) (D.doubledCut hCs).surface) :
    Subgroup (D.FlipGroup a₀) :=
  stabilizer (D.FlipGroup a₀) (f ((D.doubledCut hCs).minus e)) ⊓
    stabilizer (D.FlipGroup a₀) (f ((D.doubledCut hCs).plus e))

variable {f} (hfs : ∀ (g : FundamentalGroup M (D.base a₀)) P,
    f (g • P) = (SemidirectProduct.inl g : D.FlipGroup a₀) • f P)
  (hff : ∀ P : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ),
    f (D.flipPiece a₀ P : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) = D.flipElem a₀ • f P)
  (hinj : Injective f)
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
include hfs hinj hloc

/-- An element of the group fixes the ends exactly when it fixes the wall. -/
theorem inl_mem_wallStabiliser_iff [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (g : FundamentalGroup M (D.base a₀)) (e : Piece (D.base a₀) (D.doubledCut hCs).surface) :
    (SemidirectProduct.inl g : D.FlipGroup a₀) ∈ wallStabiliser f e ↔ g • e = e := by
  have key : ∀ {a : ℝ} (ha : a ≠ 0),
      (SemidirectProduct.inl g : D.FlipGroup a₀) • f ((D.doubledCut hCs).side ha e) =
        f ((D.doubledCut hCs).side ha (g • e)) := fun ha => by
    rw [TwoSidedCut.smul_side, hfs]
  simp only [wallStabiliser, Subgroup.mem_inf, mem_stabilizer_iff]
  rw [key (neg_ne_zero.2 one_ne_zero), key one_ne_zero]
  exact ⟨fun h => (D.doubledCut hCs).ends_injective hloc (hinj h.1) (hinj h.2),
    fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩

include hff

/-- An element times the flip fixes the ends exactly when it carries the flipped wall back. -/
theorem inl_mul_flipElem_mem_wallStabiliser_iff [PathConnectedSpace M]
    [LocallyPathConnectedSpace M]
    (g : FundamentalGroup M (D.base a₀)) (e : Piece (D.base a₀) (D.doubledCut hCs).surface) :
    (SemidirectProduct.inl g * D.flipElem a₀ : D.FlipGroup a₀) ∈ wallStabiliser f e ↔
      g • (D.flipPiece a₀ e : Piece (D.base a₀) (D.doubledCut hCs).surface) = e := by
  have key : ∀ {a : ℝ} (ha : a ≠ 0),
      (SemidirectProduct.inl g * D.flipElem a₀ : D.FlipGroup a₀) •
          f ((D.doubledCut hCs).side ha e) =
        f ((D.doubledCut hCs).side ha
          (g • (D.flipPiece a₀ e : Piece (D.base a₀) (D.doubledCut hCs).surface))) := fun ha => by
    rw [TwoSidedCut.smul_side, hfs, D.side_flipPiece a₀ hCs ha, mul_smul]
    exact congrArg _ (hff _).symm
  simp only [wallStabiliser, Subgroup.mem_inf, mem_stabilizer_iff]
  rw [key (neg_ne_zero.2 one_ne_zero), key one_ne_zero]
  exact ⟨fun h => (D.doubledCut hCs).ends_injective hloc (hinj h.1) (hinj h.2),
    fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩

omit [T2Space M] hfs hinj hloc hff in
/-- An element of the extended group is in the group or one times the flip. -/
theorem exists_eq_inl (s : D.FlipGroup a₀) :
    (SemidirectProduct.rightHom s = 1 ∧ ∃ g, s = SemidirectProduct.inl g) ∨
      ∃ g, s = SemidirectProduct.inl g * D.flipElem a₀ := by
  rcases (by decide : ∀ t : Multiplicative (ZMod 2), t = 1 ∨ t = Multiplicative.ofAdd 1) s.right
    with h | h
  · refine .inl ⟨h, s.left, ?_⟩
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right s, h, map_one, mul_one]
  · refine .inr ⟨s.left, ?_⟩
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right s, h]
    rfl

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M] {y : M} {h : C(Torus, M)}
  {hy : h 1 = y} {κ : Torus → (D.doubledCut hCs).surface} (hκ : IsOpenEmbedding κ)
  (hκc : IsClosed (range κ)) (hhκ : ∀ z, h z = κ z)
  (hh : Injective (FundamentalGroup.map h 1)) (hmem : y ∈ (D.doubledCut hCs).surface)
include hκ hκc hhκ

omit hff in
/-- The even part of the stabiliser is the group of the torus. -/
theorem exists_even_wallStabiliser (γ : Path (D.base a₀) y) :
    (∀ p q, (SemidirectProduct.inl (torusLoop h hy γ p q) : D.FlipGroup a₀) ∈
        wallStabiliser f (Piece.of hmem (qmk γ))) ∧
      ∀ s ∈ wallStabiliser f (Piece.of hmem (qmk γ)), SemidirectProduct.rightHom s = 1 →
        ∃ k n : ℤ, (SemidirectProduct.inl (torusLoop h hy γ 0 1) : D.FlipGroup a₀) ^ k *
          SemidirectProduct.inl (torusLoop h hy γ 1 0) ^ n = s := by
  have hiff := fun g => (inl_mem_wallStabiliser_iff hfs hinj hloc g (Piece.of hmem (qmk γ))).trans
    (smul_torus_piece_iff (hy := hy) (γ := γ) hκ hκc hhκ hmem g)
  refine ⟨fun p q => (hiff _).2 ⟨p, q, rfl⟩, fun s hs hev => ?_⟩
  rcases exists_eq_inl s with ⟨-, g, rfl⟩ | ⟨g, rfl⟩
  · obtain ⟨p, q, rfl⟩ := (hiff g).1 hs
    refine ⟨q, p, ?_⟩
    rw [← map_zpow, ← map_zpow, ← map_mul, torusLoop_zpow, torusLoop_zpow, torusLoop_mul]
    congr 2 <;> ring
  · rw [map_mul, SemidirectProduct.rightHom_inl, one_mul] at hev
    exact absurd hev (by
      show SemidirectProduct.rightHom (SemidirectProduct.inr _) ≠ 1
      rw [SemidirectProduct.rightHom_inr]
      decide)

omit [T2Space M] [LocallyPathConnectedSpace M] [PathConnectedSpace M]
  hfs hff hinj hloc hκ hκc hhκ in
include hh in
/-- The two loops are independent. -/
theorem eq_zero_of_torusLoop (γ : Path (D.base a₀) y) (k n : ℤ)
    (e : (SemidirectProduct.inl (torusLoop h hy γ 0 1) : D.FlipGroup a₀) ^ k *
      SemidirectProduct.inl (torusLoop h hy γ 1 0) ^ n = 1) : k = 0 ∧ n = 0 := by
  rw [← map_zpow, ← map_zpow, ← map_mul, torusLoop_zpow, torusLoop_zpow, torusLoop_mul] at e
  have h1 := (torusLoop_eq_one_iff hh).1
    (SemidirectProduct.inl_injective (e.trans (map_one _).symm))
  exact ⟨by simpa using h1.2, by simpa using h1.1⟩

omit [T2Space M] [LocallyPathConnectedSpace M] [PathConnectedSpace M]
  hfs hff hinj hloc hκ hκc hhκ in
/-- The two loops commute. -/
theorem commute_torusLoop (γ : Path (D.base a₀) y) :
    Commute (SemidirectProduct.inl (torusLoop h hy γ 0 1) : D.FlipGroup a₀)
      (SemidirectProduct.inl (torusLoop h hy γ 1 0)) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, torusLoop_mul, torusLoop_mul, add_comm (0 : ℤ),
    add_comm (1 : ℤ) (0 : ℤ)]

include hh

/-- **The wall of a torus off the seam gives a toral end.** -/
theorem exists_toralEnd_wall (hy : h 1 = y) (γ : Path (D.base a₀) y) (hflip : ∀ z, D.flip y ≠ κ z) :
    ∃ m : MarkedEnd (D.FlipGroup a₀), m.Injective ∧
      m.range = wallStabiliser f (Piece.of hmem (qmk γ)) ∧
        IsEvenEnd SemidirectProduct.rightHom m := by
  obtain ⟨hK, heven⟩ := exists_even_wallStabiliser (hy := hy) hfs hinj hloc hκ hκc hhκ hmem γ
  refine exists_toralEnd (hK 1 0) (hK 0 1) (SemidirectProduct.rightHom_inl _)
    (SemidirectProduct.rightHom_inl _) (commute_torusLoop γ)
    (eq_zero_of_torusLoop hh γ) heven fun s hs => ?_
  rcases exists_eq_inl s with ⟨h1, -⟩ | ⟨g, rfl⟩
  · exact h1
  exfalso
  have e := (inl_mul_flipElem_mem_wallStabiliser_iff hfs hff hinj hloc g _).1 hs
  rw [D.flipPiece_of, Piece.smul_of, Piece.of_eq_of_iff] at e
  obtain ⟨η, hη, -⟩ := e
  let l : Path (⟨D.flip y, D.flip_mem_preimage hmem⟩ : (D.doubledCut hCs).surface) ⟨y, hmem⟩ :=
    ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩
  obtain ⟨z, hz⟩ := (isPreconnected_range l.continuous).subset_isClopen ⟨hκc, hκ.isOpen_range⟩
    ⟨⟨y, hmem⟩, ⟨1, l.target⟩, 1, Subtype.ext ((hhκ 1).symm.trans hy)⟩ (mem_range_self 0)
  exact hflip z ((congrArg Subtype.val hz).trans η.source).symm

omit hy hmem in
/-- **The wall of a torus turned over by the flip gives an annular end.** -/
theorem exists_annularEnd_wall {a : D.seam} (hy : h 1 = D.copy false a)
    (hmem : D.copy false a ∈ (D.doubledCut hCs).surface)
    (γ : Path (D.base a₀) (D.copy false a))
    (hflip : ∀ z w, D.flip (h (z, w)) = h (z, w⁻¹)) :
    ∃ m : MarkedEnd (D.FlipGroup a₀), m.Injective ∧
      m.range = wallStabiliser f (Piece.of hmem (qmk γ)) ∧
        IsEvenEnd SemidirectProduct.rightHom m := by
  obtain ⟨hK, heven⟩ := exists_even_wallStabiliser (hy := hy) hfs hinj hloc hκ hκc hhκ hmem γ
  set k := D.crossing a₀ (qmk γ) with hk
  let r : D.FlipGroup a₀ := SemidirectProduct.inl k * D.flipElem a₀
  have hr : r * r = 1 := D.inl_crossing_flipElem_sq a₀ (qmk γ)
  have hconj : ∀ p q, r * SemidirectProduct.inl (torusLoop h hy γ p q) * r =
      SemidirectProduct.inl (torusLoop h hy γ (-p) q) := fun p q => by
    have h1 := D.crossing_mul_flipHom a₀ (qmk γ)
    rw [← crossing_conj_torusLoop D a₀ hy γ hflip, ← hk, map_mul, map_mul]
    have hF : ∀ x, D.flipElem a₀ * SemidirectProduct.inl x * D.flipElem a₀ =
        SemidirectProduct.inl (D.flipHom a₀ x) := fun x => by
      rw [D.flipElem_mul_inl, mul_assoc, D.flipElem_mul_self, mul_one]
    show SemidirectProduct.inl k * D.flipElem a₀ * SemidirectProduct.inl _ *
      (SemidirectProduct.inl k * D.flipElem a₀) = _
    rw [← show D.flipHom a₀ k = k⁻¹ from eq_inv_of_mul_eq_one_right h1, ← hF k,
      ← hF (torusLoop h hy γ p q)]
    simp only [mul_assoc, ← mul_assoc (D.flipElem a₀) (D.flipElem a₀), D.flipElem_mul_self, one_mul]
  have hrK : r ∈ wallStabiliser f (Piece.of hmem (qmk γ)) :=
    (inl_mul_flipElem_mem_wallStabiliser_iff hfs hff hinj hloc k _).2
      (D.flipPiece_seam a₀ hmem (qmk γ))
  refine exists_annularEnd (hK 1 0) (hK 0 1) (SemidirectProduct.rightHom_inl _)
    (SemidirectProduct.rightHom_inl _) (commute_torusLoop γ)
    (eq_zero_of_torusLoop hh γ) heven hrK hr ?_ ?_ ?_
  · show SemidirectProduct.rightHom (SemidirectProduct.inl k * SemidirectProduct.inr _) = _
    rw [map_mul, SemidirectProduct.rightHom_inl, SemidirectProduct.rightHom_inr, one_mul]
  · have key : ∀ r c : D.FlipGroup a₀, r * r = 1 → r * c * r = c → Commute r c := fun r c h1 h2 =>
      show r * c = c * r by
        conv_rhs => rw [← h2]
        rw [mul_assoc _ r r, h1, mul_one]
    exact key r _ hr (by simpa using hconj 0 1)
  · rw [hconj, ← map_inv, eq_inv_of_mul_eq_one_left (a := torusLoop h hy γ (-1) 0)
      (b := torusLoop h hy γ 1 0) (by rw [torusLoop_mul]; exact torusLoop_zero)]

end LowDimensionalTopology.Chambers

end
