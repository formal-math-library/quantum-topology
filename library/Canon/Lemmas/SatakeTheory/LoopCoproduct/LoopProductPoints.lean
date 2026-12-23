/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.CompositionStrata
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseImage

/-!
# The points of the product of loops and lattices

The coproduct of `H*(Gr)` is read on a closed subset `E × Gr` of a smooth variety. For a connected
reductive group its closed points are the pairs `(g, h Λ₀)` of a loop `g`, modulo the loops
congruent to `1`, and a lattice `h Λ₀`. The maps `π`, `pr₂` and `m` take such a pair to `g Λ₀`,
`h Λ₀` and `g h Λ₀`.

## Main results

* `SatakeTheory.loopProduct_inter_closedPoints`: the closed points of `E × Gr`.
* `SatakeTheory.loopLatticePoint_eq_iff`: when two pairs are one point.
* `SatakeTheory.graphAct_loopLatticePoint`: the multiplication.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LanglandsStatement LanglandsSatake

noncomputable section

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod smooth_graphAmbient

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (b : ℕ) {M N : ℕ} {g g' h h' : LoopGroup k H k}

/-- The point `(g, h Λ₀)` of the product of loops and lattices. -/
def loopLatticePoint (hg : ρ.IsBounded M g) (h : LoopGroup k H k) :
    (graphAmbient ρ b (b + M) ⨯ ρ.latticeAmbient b k).left :=
  (prod.lift (graphPoint ρ b M g hg) (ρ.loopPoint b h)).left (IsLocalRing.closedPoint k)

section Maps

variable (hg : ρ.IsBounded M g)

/-- The first projection takes `(g, h Λ₀)` to the graph of `g`. -/
theorem fst_loopLatticePoint (h : LoopGroup k H k) :
    (prod.fst : _ ⨯ ρ.latticeAmbient b k ⟶ _).left (loopLatticePoint ρ b hg h) =
      (graphPoint ρ b M g hg).left (IsLocalRing.closedPoint k) :=
  congrArg (fun f => f.left (IsLocalRing.closedPoint k))
    (prod.lift_fst (graphPoint ρ b M g hg) (ρ.loopPoint b h))

/-- The projection of the loops to the affine Grassmannian: `π (g, h Λ₀) = g Λ₀`. -/
theorem graphLattice_loopLatticePoint (h : LoopGroup k H k) :
    (prod.fst ≫ graphLattice ρ b (b + M) : _ ⨯ ρ.latticeAmbient b k ⟶ _).left
      (loopLatticePoint ρ b hg h) = ρ.loopClosedPoint (b + M) g :=
  (congrArg (graphLattice ρ b (b + M)).left (fst_loopLatticePoint ρ b hg h)).trans
    (congrArg (fun f => f.left (IsLocalRing.closedPoint k)) (graphPoint_graphLattice (M := b) ρ hg))

/-- The second projection: `(g, h Λ₀) ↦ h Λ₀`. -/
theorem snd_loopLatticePoint (h : LoopGroup k H k) :
    (prod.snd : graphAmbient ρ b (b + M) ⨯ _ ⟶ _).left (loopLatticePoint ρ b hg h) =
      ρ.loopClosedPoint b h :=
  congrArg (fun f => f.left (IsLocalRing.closedPoint k))
    (prod.lift_snd (graphPoint ρ b M g hg) (ρ.loopPoint b h))

/-- **The multiplication of loops and lattices**: `m (g, h Λ₀) = g h Λ₀`. -/
theorem graphAct_loopLatticePoint (hh : ρ.IsBounded b h) :
    (graphAct ρ b (b + M)).left (loopLatticePoint ρ b hg h) =
      ρ.loopClosedPoint (b + M) (g * h) :=
  congrArg (fun f => f.left (IsLocalRing.closedPoint k)) (graphPoint_loopPoint_graphAct ρ hg hh)

end Maps

variable [IsAlgClosed k]

/-- **Two pairs `(g, h Λ₀)` are one point** when the lattices agree and the loops differ on the
right by a loop that is `1` modulo `t^(2 b)`. -/
theorem loopLatticePoint_eq_iff (hg : ρ.IsBounded M g) (hg' : ρ.IsBounded M g') :
    loopLatticePoint ρ b hg h = loopLatticePoint ρ b hg' h' ↔
      (∀ f, (g⁻¹ * g').val.ofConv f - algebraMap k (LaurentSeries k) (Coalgebra.counit f) ∈
        LaurentSeries.degreeGE ((2 * b : ℕ) : ℤ)) ∧
          ρ.loopClosedPoint b h = ρ.loopClosedPoint b h' := by
  rw [← forall_graphWindow_eq_iff ρ hg hg']
  constructor
  · intro e
    have e' := eq_of_closedPoint_eq e
    have h₁ := (prod.lift_fst _ _).symm.trans
      ((congrArg (· ≫ prod.fst) e').trans (prod.lift_fst _ _))
    have h₂ := (prod.lift_snd _ _).symm.trans
      ((congrArg (· ≫ prod.snd) e').trans (prod.lift_snd _ _))
    exact ⟨fun j => graphWindow_eq_of_factor ρ j (graphPoint_factor ρ g hg j)
      ((congrArg (· ≫ _) h₁).trans (graphPoint_factor ρ g' hg' j)),
      congrArg (fun f => f.left (IsLocalRing.closedPoint k)) h₂⟩
  · rintro ⟨e, e'⟩
    have h₁ := eq_graphPoint_of_factor ρ rfl hg' (graphPoint ρ b M g hg) fun j =>
      (graphPoint_factor ρ g hg j).trans (by congr 1; exact e j)
    rw [eqToHom_refl, Category.comp_id] at h₁
    rw [loopLatticePoint, h₁, loopPoint_eq_of_loopClosedPoint_eq ρ e']
    rfl

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The closed points of the product of loops and lattices** of level `N` are the pairs
`(g, h Λ₀)` of loops `g` and `h` of level `N`. -/
theorem loopProduct_inter_closedPoints (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X) (hb : N ≤ b) (hM : N ≤ M) :
    (loopProduct ρ N b (b + M) : Set _) ∩ closedPoints (torsorProduct ρ b (b + M)).left =
      Set.range fun p : {g // ρ.IsBounded N g} × {h // ρ.IsBounded N h} =>
        loopLatticePoint ρ b (isBounded_mono ρ hM p.1.2) p.2.1 := by
  refine subset_antisymm ?_ ?_
  · rintro x ⟨⟨hx₁, hx₂, hx₃⟩, hx⟩
    obtain ⟨z, rfl⟩ := exists_rationalPoint hx
    have hz (Y) [Smooth Y.hom] (f : torsorProduct ρ b (b + M) ⟶ Y) :
        f.left (z.left (IsLocalRing.closedPoint k)) ∈ closedPoints Y.left :=
      closedPoint_mem_closedPoints (z ≫ f)
    obtain ⟨g, hg, hgz⟩ := exists_graphPoint_of_mem_loopGraphLocus ρ hG P b M
      ((coe_graphLocus ρ b M).subset hx₁) (hz _ prod.fst)
    obtain ⟨h, hh, hhz⟩ := (closure_boundedPoints_inter_closedPoints hG P ρ hb).subset
      ⟨hx₃, hz _ prod.snd⟩
    obtain ⟨g', hg', hgz'⟩ := (closure_boundedPoints_inter_closedPoints hG P ρ
      (hM.trans (Nat.le_add_left M b))).subset ⟨hx₂, hz _ (prod.fst ≫ graphLattice ρ b (b + M))⟩
    have e : ρ.loopClosedPoint (b + M) g' = ρ.loopClosedPoint (b + M) g :=
      hgz'.trans ((congrArg (graphLattice ρ b (b + M)).left hgz.symm).trans
        (graphLattice_graphPoint_closedPoint ρ hg))
    obtain ⟨η, hη⟩ := (window_eq_iff ρ (isBounded_mono ρ (hM.trans (Nat.le_add_left M b)) hg')
      (isBounded_mono ρ (Nat.le_add_left M b) hg)).1 (ρ.loopClosedPoint_eq_iff_window_eq.1 e)
    have hgN : ρ.IsBounded N g := by
      simpa [hη] using hg'.arc_mul_mul_arc 1 η
    have e' : prod.lift (graphPoint ρ b M g hg) (ρ.loopPoint b h) = z :=
      prod.hom_ext ((prod.lift_fst _ _).trans (eq_of_closedPoint_eq hgz))
        ((prod.lift_snd _ _).trans (eq_of_closedPoint_eq hhz))
    exact ⟨⟨⟨g, hgN⟩, ⟨h, hh⟩⟩, congrArg (fun f => f.left (IsLocalRing.closedPoint k)) e'⟩
  · rintro _ ⟨⟨⟨g, hg⟩, ⟨h, hh⟩⟩, rfl⟩
    have hgM := isBounded_mono ρ hM hg
    exact ⟨⟨(coe_graphLocus ρ b M).superset
        (subset_closure ⟨⟨g, hgM⟩, (fst_loopLatticePoint ρ b hgM h).symm⟩),
      subset_closure ⟨g, hg, (graphLattice_loopLatticePoint ρ b hgM h).symm⟩,
      subset_closure ⟨h, hh, (snd_loopLatticePoint ρ b hgM h).symm⟩⟩,
      closedPoint_mem_closedPoints _⟩

end SatakeTheory
