import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismManifold
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FactorizationExtension
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Restriction
import Canon.Other.Proofs.HigherCategory.Morita.BimoduleFamily

/-!
# The pieces of a bordism

Open boxes whose sides lie in the cutting intervals of a bordism cut it into open pieces, on
which topological chiral homology gives composite algebras.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Set Simplicial

universe u

namespace Canon

namespace Bordism

variable {n : ℕ}

/-- Open boxes in a grid of intervals over a map `index ⟶ k`: each edge in direction `i` gets an
open interval which starts inside the interval at its first vertex and ends inside that at its
last one, the intervals of the edges being in increasing order.


-/
structure CutBoxes (k : MultiSimplex n) (I : IntervalGrid (fun i ↦ (k i).len) 0) where
  /-- The multi-simplex indexing the boxes. -/
  index : MultiSimplex n
  /-- Its map to the index of the grid. -/
  over : index ⟶ k
  /-- The left ends. -/
  left : ∀ i, Fin (index i).len → ℝ
  /-- The right ends. -/
  right : ∀ i, Fin (index i).len → ℝ
  left_lt_right : ∀ i e, left i e < right i e
  left_mem : ∀ i e, left i e ∈ Ico ((I i).lo ((over i).toOrderHom e.castSucc) point₀)
    ((I i).hi ((over i).toOrderHom e.castSucc) point₀)
  right_mem : ∀ i e, right i e ∈ Ioc ((I i).lo ((over i).toOrderHom e.succ) point₀)
    ((I i).hi ((over i).toOrderHom e.succ) point₀)
  ordered : ∀ i e e', e < e' → right i e ≤ left i e'

namespace CutBoxes

variable {k : MultiSimplex n} {I : IntervalGrid (fun i ↦ (k i).len) 0}

/-- A map of boxes is a map over `k` carrying each interval with a target into that interval. -/
def Nests (X Y : CutBoxes k I) (θ : Y.index ⟶ X.index) : Prop :=
  θ ≫ X.over = Y.over ∧ ∀ i (e : Fin (X.index i).len) (γ : Fin (Y.index i).len),
    SegalGamma.Covers (θ i) γ e → Y.left i γ ≤ X.left i e ∧ X.right i e ≤ Y.right i γ

theorem nests_id (X : CutBoxes k I) : Nests X X (𝟙 X.index) := by
  refine ⟨Category.id_comp _, fun i e γ h ↦ ?_⟩
  obtain rfl : γ = e := h.unique ⟨le_rfl, Nat.lt_succ_self _⟩
  exact ⟨le_rfl, le_rfl⟩

theorem Nests.comp {X Y Z : CutBoxes k I} {θ : Y.index ⟶ X.index} {φ : Z.index ⟶ Y.index}
    (h : Nests X Y θ) (h' : Nests Y Z φ) : Nests X Z (φ ≫ θ) := by
  refine ⟨by rw [Category.assoc, h.1, h'.1], fun i e δ hδ ↦ ?_⟩
  obtain ⟨γ, h₁, h₂, hγ⟩ := SegalGamma.exists_covers_of_between (θ i) e _
    ((φ i).toOrderHom δ.castSucc) ((φ i).toOrderHom δ.succ)
    (Nat.add_sub_cancel' ((φ i).toOrderHom.monotone (Fin.castSucc_le_succ δ))).symm hδ.1 hδ.2
  have hδγ : SegalGamma.Covers (φ i) δ γ :=
    ⟨by simpa [Fin.le_def] using h₁, by simpa [Fin.le_def, Nat.succ_le_iff] using h₂⟩
  exact ⟨(h'.2 i γ δ hδγ).1.trans (h.2 i e γ hγ).1,
    (h.2 i e γ hγ).2.trans (h'.2 i γ δ hδγ).2⟩

instance : Category (CutBoxes k I) where
  Hom X Y := {θ : Y.index ⟶ X.index // Nests X Y θ}
  id X := ⟨𝟙 X.index, nests_id X⟩
  comp f g := ⟨g.1 ≫ f.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.comp_id f.1)
  comp_id f := Subtype.ext (Category.id_comp f.1)
  assoc f g h := Subtype.ext (Category.assoc h.1 g.1 f.1).symm

/-- The map over `k` under a family of boxes, functorially.

-/
def toOver (k : MultiSimplex n) (I : IntervalGrid (fun i ↦ (k i).len) 0) :
    CutBoxes k I ⥤ (Over k)ᵒᵖ where
  obj X := op (Over.mk X.over)
  map f := (Over.homMk f.1 f.2.1).op

/-- The box at a tuple of edges. -/
def box (X : CutBoxes k I) (β : Fin (∏ i, (X.index i).len)) : Set (Fin n → ℝ) :=
  {t | ∀ i, t i ∈ Ioo (X.left i (finPiFinEquiv.symm β i)) (X.right i (finPiFinEquiv.symm β i))}

theorem isOpen_box (X : CutBoxes k I) (β : Fin (∏ i, (X.index i).len)) : IsOpen (X.box β) := by
  simp only [box, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)

theorem disjoint_box (X : CutBoxes k I) {β β' : Fin (∏ i, (X.index i).len)} (h : β ≠ β') :
    Disjoint (X.box β) (X.box β') := by
  obtain ⟨i, hi⟩ : ∃ i, finPiFinEquiv.symm β i ≠ finPiFinEquiv.symm β' i := by
    by_contra hc
    push Not at hc
    exact h (finPiFinEquiv.symm.injective (funext hc))
  refine Set.disjoint_left.2 fun t ht ht' ↦ ?_
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact lt_irrefl _ ((ht i).2.trans_le ((X.ordered i _ _ hlt).trans (ht' i).1.le))
  · exact lt_irrefl _ ((ht' i).2.trans_le ((X.ordered i _ _ hgt).trans (ht i).1.le))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The pieces of a manifold over the open boxes, functorially.

-/
noncomputable def pieces (M : FramedSubmanifold n (E × (Fin n → ℝ))) (k : MultiSimplex n)
    (I : IntervalGrid (fun i ↦ (k i).len) 0) : CutBoxes k I ⥤ OpenTuple M.carrier where
  obj X :=
    { index := SegalGamma.mk (∏ i, (X.index i).len)
      member := fun β ↦ ⟨{p | p.1.2 ∈ X.box β},
        (X.isOpen_box β).preimage (continuous_snd.comp continuous_subtype_val)⟩ }
  map {X Y} f :=
    ⟨SegalGamma.ofSimplicesHom f.1, fun β γ h p hp i ↦ by
      obtain ⟨h₁, h₂⟩ := f.2.2 i _ _ ((SegalGamma.ofSimplicesHom_eq_some_iff f.1 β γ).1 h i)
      exact ⟨h₁.trans_lt (hp i).1, (hp i).2.trans_le h₂⟩,
      fun β β' γ hne _ _ ↦ TopologicalSpace.Opens.coe_disjoint.1
        ((X.disjoint_box hne).preimage _)⟩
  map_id X := Subtype.ext ((SegalGamma.ofSimplices n).map_id (op X.index))
  map_comp f g := Subtype.ext ((SegalGamma.ofSimplices n).map_comp f.1.op g.1.op)

end CutBoxes

end Bordism

open Bordism

namespace DiscAlgebra

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- A composite algebra over a framed bordism is given by topological chiral homology with
coefficients in `A` when, on all families of boxes in the cutting intervals of the bordism and over
the whole parameter simplex of the last index at once, it is equivalent to the chiral homology of
the open pieces of the bordism over the boxes, with the structure maps induced by the inclusions of
pieces, constant in the parameter. Thus boxes in the collars give the algebras of the boundary and
their inclusions into the other boxes give their actions, and the maps along the last index are
equivalences. A piece of a bordism of dimension below `n` is its product with an open
disc.


-/
def IsChiralHomologyOfBordism (A : DiscAlgebra n S) (v : MultiSimplex (n + 1))
    (b : ((PBordFr n).obj (SegalGamma.mk 1, op ((MultiSimplex.firstIndices n).obj v))) _⦋0⦌)
    (x : ((S.moritaGamma n).obj (SegalGamma.mk 1, op v)) _⦋0⦌) : Prop :=
  let M := b.family.isBordismFamily_total.thickenedManifold b.str
  ∃ H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram,
    A.IsChiralHomologyExtension M H ∧
    (H.pullback (fst _ (SSet.stdSimplex.obj (v (Fin.last n))) ≫
      nerveMap (CutBoxes.pieces M ((MultiSimplex.firstIndices n).obj v) b.family.intervals) ≫
        (DiscsAndOpens.ofOpens M).ofNerve)).IsEquivalentTo
      fun {m} c ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
        ((BimoduleFamily.ofCell x).toSection.app (m := m)
          (c.1 ⋙ CutBoxes.toOver ((MultiSimplex.firstIndices n).obj v) b.family.intervals,
            c.2, SSet.stdSimplex.const 0 0 m))

end DiscAlgebra

end Canon
