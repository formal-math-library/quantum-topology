import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.BarConstruction
import Canon.Lemmas.Checks.Proofs.FactorizationHomology.FactorizationUnions
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridFamilies
import Canon.Lemmas.PointedMorita.CutGrids
import Canon.Lemmas.PointedMorita.Proofs.SliceCuts

/-!
# The parts of a box between the slabs

A box without finitely many slabs is the disjoint union of the boxes between the slabs.  So a
factorization algebra sends the inclusions of these boxes in their union to a coCartesian edge.

## Main definitions and results

* `FactorizationHomology.openBox`: the open box with given ends.
* `FactorizationHomology.cutSlab`: the slabs.
* `FactorizationHomology.IsCutBox.isCoCartesianEdge_cutUnion`
-/

universe u

open CategoryTheory SSet Simplicial Opposite TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}
  {y z : ∀ d, Fin ((K d).len + 1) → ℕ → ℝ} {i j : ∀ d, Fin ((K d).len + 1)}
  {lo hi lo' hi' : Fin n → ℝ}

/-- The open box with the ends `lo` and `hi`. -/
def openBox (lo hi : Fin n → ℝ) : Opens (ULift.{u} (Fin n → ℝ)) :=
  ⟨{x | ∀ d, lo d < x.down d ∧ x.down d < hi d}, by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun d => IsOpen.preimage
      (f := fun x : ULift.{u} (Fin n → ℝ) => x.down d)
      ((continuous_apply d).comp continuous_uliftDown) (isOpen_Ioo (a := lo d) (b := hi d))⟩

theorem openBox_mono (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : openBox.{u} lo hi ≤ openBox lo' hi' :=
  fun _ hx d => ⟨(hlo d).trans_lt (hx d).1, (hx d).2.trans_le (hhi d)⟩

variable (y z i j) in
/-- The slabs with the number `k` for all labels between `i` and `j`, in all directions. -/
def cutSlab (k : ℕ) : Closeds (ULift.{u} (Fin n → ℝ)) :=
  ⟨⋃ d, ⋃ v ∈ Set.Ioo (i d) (j d), {x | y d v k ≤ x.down d ∧ x.down d ≤ z d v k},
    isClosed_iUnion_of_finite fun d => (Set.toFinite _).isClosed_biUnion fun v _ =>
      IsClosed.preimage (f := fun x : ULift.{u} (Fin n → ℝ) => x.down d)
        ((continuous_apply d).comp continuous_uliftDown)
        (isClosed_Icc (a := y d v k) (b := z d v k))⟩

theorem mem_cutSlab {k : ℕ} {x : ULift.{u} (Fin n → ℝ)} : x ∈ cutSlab y z i j k ↔
    ∃ d v, (i d < v ∧ v < j d) ∧ y d v k ≤ x.down d ∧ x.down d ≤ z d v k := by
  change x ∈ ⋃ d, _ ↔ _
  simp only [Set.mem_iUnion, Set.mem_Ioo, exists_prop]
  rfl

/-- Every point lies in finitely many slabs. -/
theorem finite_cutSlab (h : ∀ d, IsSlabs (a d) (b d) (y d) (z d)) (x : ULift.{u} (Fin n → ℝ)) :
    {k | x ∈ cutSlab y z i j k}.Finite := by
  refine (Set.finite_iUnion fun d => Set.finite_iUnion fun v => ?_).subset
    (s := ⋃ d, ⋃ v, {k | y d v k ≤ x.down d ∧ x.down d ≤ z d v k}) fun k hk => ?_
  · refine Set.Subsingleton.finite fun k hk k' hk' => ?_
    rcases lt_trichotomy k k' with hlt | rfl | hlt
    · exact absurd ((h d).gap v hlt) (not_lt.2 (hk'.1.trans hk.2))
    · rfl
    · exact absurd ((h d).gap v hlt) (not_lt.2 (hk.1.trans hk'.2))
  · obtain ⟨d, v, -, hk⟩ := mem_cutSlab.1 hk
    exact Set.mem_iUnion₂.2 ⟨d, v, hk⟩

namespace IsCutBox

section Parts

variable (h : IsCutBox a b y z i j lo hi) (κ : Finset ℕ)

/-- A point of a side that lies in none of its slabs lies between two neighbouring vertices. -/
theorem exists_lt_and_lt {d : Fin n} {t : ℝ} (h₀ : lo d < t) (h₁ : t < hi d)
    (ht : ∀ v, i d < v → v < j d → ∀ k ∈ κ, y d v k ≤ t → z d v k < t) :
    ∃ l : Fin (cutVertices (i d) (j d) κ).size, h.stop κ d l.castSucc < t ∧
      t < h.start κ d l.succ := by
  by_contra! H
  have key : ∀ e : Fin ((cutVertices (i d) (j d) κ).size + 1), h.stop κ d e < t ∧
      e ≠ Fin.last _ := fun e => by
    induction e using Fin.induction with
    | zero =>
      refine ⟨(h.stop_zero κ d).trans_lt h₀, fun he => ?_⟩
      have := enum_zero (κ := κ) (h.le d)
      rw [he, enum_last (h.le d)] at this
      exact one_ne_zero (congrArg (fun ω => (ofLex ω).2) this)
    | succ e ih =>
      have h₂ := H e ih.1
      have hne : e.succ ≠ Fin.last _ := fun he => by
        rw [he, h.start_last] at h₂
        exact absurd h₁ (not_lt.2 h₂)
      refine ⟨?_, hne⟩
      have h' := mem_of_enum (h.le d) (Fin.succ_pos e) (Fin.lt_last_iff_ne_last.2 hne)
      rw [start, cutStart, if_neg h'.1.2.ne] at h₂
      rw [stop, cutStop, if_neg h'.1.1.ne']
      exact ht _ h'.1.1 h'.1.2 _ h'.2 h₂
  exact (key (Fin.last _)).2 rfl

/-- A point between two neighbouring vertices lies in none of the slabs. -/
theorem notMem_slab {d : Fin n} {t : ℝ} {l : Fin (cutVertices (i d) (j d) κ).size}
    (h₀ : h.stop κ d l.castSucc < t) (h₁ : t < h.start κ d l.succ) {v} (hv : i d < v ∧ v < j d)
    {k : ℕ} (hk : k ∈ κ) (h₂ : y d v k ≤ t) : z d v k < t := by
  obtain ⟨e, he⟩ := (cutVertices (i d) (j d) κ).exists_enum_eq (ω := toLex (v, k))
    (mem_cutVertices.2 (.inr (.inr ⟨hv, hk⟩)))
  have e₁ : h.start κ d e = y d v k := by
    rw [start, he]
    exact if_neg hv.2.ne
  have e₂ : h.stop κ d e = z d v k := by
    rw [stop, he]
    exact if_neg hv.1.ne'
  by_contra! h₃
  rw [← e₁] at h₂
  rw [← e₂] at h₃
  exact absurd ((h.monotone_start κ d).reflect_lt (h₂.trans_lt h₁)) (not_lt.2
    (Fin.castSucc_lt_iff_succ_le.1 ((h.monotone_stop κ d).reflect_lt (h₀.trans_le h₃))))

end Parts

variable {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of K}
  (h : IsCutBox a b y z (lowerEnd.{u} ξ) (upperEnd.{u} ξ) lo hi)

/-- The points of the box of a cell. -/
theorem mem_box_iff (κ : CutSet.{u}) {x : ULift.{u} (Fin n → ℝ)}
    (c : DeltaN.Cell (h.cutGridObj κ).shape) :
    x ∈ (Grid.toFam.obj (h.cutGridObj κ)).mem (DeltaN.cellEquiv _ c) ↔ ∀ d,
      h.stop κ.cuts d (Fin.castSucc (c d)) < x.down d ∧
        x.down d < h.start κ.cuts d (Fin.succ (c d)) := by
  change (∀ d, (h.cutGridObj κ).lo d ((DeltaN.cellEquiv _).symm (DeltaN.cellEquiv _ c) d) < _ ∧
    _ < (h.cutGridObj κ).hi d ((DeltaN.cellEquiv _).symm (DeltaN.cellEquiv _ c) d)) ↔ _
  rw [Equiv.symm_apply_apply]
  rfl

/-- **The boxes between the slabs** are the parts of the box without the slabs. -/
theorem mem_sliceCut_iff (κ : CutSet.{u}) {x : ULift.{u} (Fin n → ℝ)} :
    x ∈ sliceCut (openBox lo hi) (cutSlab y z (lowerEnd.{u} ξ) (upperEnd.{u} ξ)) κ.cuts ↔
      ∃ i, x ∈ (Grid.toFam.obj (h.cutGridObj κ)).mem i := by
  constructor
  · intro hx
    choose c hc using fun d => h.exists_lt_and_lt κ.cuts (hx.1 d).1 (hx.1 d).2
      fun v h₁ h₂ k hk hy => lt_of_not_ge fun hz =>
        hx.2 (Set.mem_iUnion₂.2 ⟨k, hk, mem_cutSlab.2 ⟨d, v, ⟨h₁, h₂⟩, hy, hz⟩⟩)
    exact ⟨DeltaN.cellEquiv _ c, (h.mem_box_iff κ c).2 hc⟩
  · rintro ⟨i, hx⟩
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (h.cutGridObj κ).shape).surjective i
    replace hx := (h.mem_box_iff κ c).1 hx
    refine ⟨fun d => ⟨?_, ?_⟩, fun hs => ?_⟩
    · rw [← h.stop_zero κ.cuts d]
      exact (h.monotone_stop κ.cuts d (Fin.zero_le _)).trans_lt (hx d).1
    · rw [← h.start_last κ.cuts d]
      exact (hx d).2.trans_le (h.monotone_start κ.cuts d (Fin.le_last _))
    · obtain ⟨k, hk, hs⟩ := Set.mem_iUnion₂.1 hs
      obtain ⟨d, v, hv, h₁, h₂⟩ := mem_cutSlab.1 hs
      exact (h.notMem_slab κ.cuts (hx d).1 (hx d).2 hv hk h₁).not_ge h₂

/-- The inclusions of the boxes between the slabs in their union. -/
def cutUnion : h.cutGrid ⋙ Grid.toFam ⟶
    sliceFunctor (openBox lo hi) (cutSlab y z (lowerEnd.{u} ξ) (upperEnd.{u} ξ)) where
  app κ := ⟨fun _ => some (0 : Fin 1), fun i _ _ _ hx => (h.mem_sliceCut_iff κ.unop).2 ⟨i, hx⟩,
    fun i i' _ _ _ hne => ((h.cutGridObj κ.unop).disjoint_box hne).preimage _⟩
  naturality κ κ' f := Subtype.ext (funext fun i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive
      (f := (h.cutGrid.map f).1.left)
        (DeltaN.ActCell.isActive_val ξ ((cutFactorisation ξ).map f.unop)) i)
    exact congrArg (Option.bind · fun _ => some (0 : Fin 1)) hj)

/-- A factorization algebra sends the inclusions of the boxes between the slabs in their union to a
coCartesian edge. -/
theorem isCoCartesianEdge_cutUnion {C : SymmetricMonoidalInfinityCategory.{u}}
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total} (hF : IsFactorizationAlgebra C F)
    (κ : CutSet.{u}) :
    IsCoCartesianEdge C.proj (F.app _ (ComposableArrows.mk₁ (h.cutUnion.app (op κ)))) :=
  Checks.FactorizationUnions.isCoCartesianEdge_app_of_unions hF _ fun _ _ hx => by
    obtain ⟨i, hi⟩ := (h.mem_sliceCut_iff κ).1 hx
    exact ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _), hi⟩

end IsCutBox

end FactorizationHomology
