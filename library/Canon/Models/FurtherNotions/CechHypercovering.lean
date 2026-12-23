/-
The Čech nerve of a union of smooth varieties as a compactified hypercovering.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Projective
import Canon.Models.FurtherTheory.CechNerve
import Canon.Models.FurtherTheory.TriangleResolution

/-!
# The Čech nerve of a union of smooth varieties

Let `Z_1, …, Z_m` be smooth closed subvarieties of a Grassmannian all of whose intersections are
smooth.  The Čech nerve of the map of their disjoint union to their union is a hypercovering.  Its
faces are no identities, unlike those of the constant hypercovering of a smooth variety.

## Main results

* `FurtherNotions.isHypercovering_cechNerve`.
* `FurtherNotions.exists_cechHypercovering`: the number of points over a point of the union.
* `FurtherNotions.exists_triangle`: the triangle of lines in the plane.
-/

open Module Module.Grassmannian Set FurtherTheory

noncomputable section

namespace FurtherNotions

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- Tuples that fit together like the faces of a simplex are the faces of a tuple. -/
theorem exists_comp_succAbove_eq {α : Type*} {p : ℕ} {I : Fin (p + 3) → Fin (p + 2) → α}
    (h : ∀ i j : Fin (p + 2), i ≤ j → I j.succ ∘ i.succAbove = I i.castSucc ∘ j.succAbove) :
    ∃ J : Fin (p + 3) → α, ∀ i : Fin (p + 3), J ∘ i.succAbove = I i := by
  refine ⟨Fin.cons (I 1 0) (I 0), fun i => funext fun k => ?_⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · rw [Function.comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · rfl
    · have := congrFun (h 1 j.succ (by simp [Fin.le_def])) 0
      simpa using this.symm
  · rw [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]
    exact (congrFun (h 0 j (Fin.zero_le j)) k).symm

variable {n a m : ℕ} {Z : Fin m → Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0)}
  {lab : ∀ p : ℕ, (Fin (p + 1) → Fin m) → Grassmannian ℂ (Fin n → ℂ) 1}
  (hZ : ∀ i, IsZariskiClosedPair (Z i))
  (hZ' : ∀ (p : ℕ) (I : Fin (p + 1) → Fin m), IsNonsingularPair (⋂ k, Z (I k)))
  (hlab : ∀ p, Function.Injective (lab p))

include hZ hZ' hlab in
/-- The Čech nerve of a union of smooth varieties is a hypercovering. -/
theorem isHypercovering_cechNerve (r : ℕ) : IsHypercovering (cechNerve hZ hZ' hlab r) := by
  -- a point over the union with a choice of varieties that contain it
  have key (p : ℕ) (hp : p + 1 < r)
      (y : Fin (p + 2) → coverLevel Z lab (fun _ => univ) p) (J : Fin (p + 2) → Fin m)
      (hy : ∀ i, (y i).1.1 = (y 0).1.1) (hJ : ∀ i, J ∘ i.succAbove = (coverIndex (y i)).1) :
      ∃ x, ∀ i, (cechNerve hZ hZ' hlab r).face p hp i x = y i := by
    have hJZ (k) : ((y 0).1.1, wholeSpace n) ∈ Z (J k) := by
      obtain ⟨i, k, rfl⟩ : ∃ (i : Fin (p + 2)) (k' : Fin (p + 1)), k = i.succAbove k' := by
        obtain ⟨i, hi⟩ := exists_ne k
        obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hi.symm
        exact ⟨i, k', hk'.symm⟩
      have := (mem_coverPiece_coverIndex (y i)).1 k
      rwa [hy, ← hJ] at this
    let x : coverLevel Z lab (fun _ => univ) (p + 1) :=
      ⟨((y 0).1.1, lab (p + 1) J), mem_iUnion.2 ⟨⟨J, mem_univ _⟩, hJZ, rfl⟩⟩
    have hx : (coverIndex x).1 = J := coverIndex_eq hlab rfl
    refine ⟨x, fun i => Subtype.ext (Prod.ext (hy i).symm ?_)⟩
    refine Eq.trans ?_ (mem_coverPiece_coverIndex (y i)).2.symm
    exact congrArg (lab p) ((congrArg (· ∘ i.succAbove) hx).trans (hJ i))
  refine ⟨fun h x => ?_, fun p hp y hy => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
    exact exists_coverBase_eq (lab := lab) (C := fun _ => univ) (subset_iUnion Z) (mem_univ _) hi
  · have hy' (i) : (y i).1.1 = (y 0).1.1 :=
      congrArg (fun x => x.1.1) (hy.toBase_eq i 0)
    let I (i : Fin (p + 2)) : Fin (p + 1) → Fin m :=
      (coverIndex (Z := Z) (lab := lab) (C := fun _ => univ) (y i)).1
    suffices h : ∃ J : Fin (p + 2) → Fin m, ∀ i : Fin (p + 2), J ∘ i.succAbove = I i from
      h.elim fun J hJ => key p hp y J hy' hJ
    cases p with
    | zero =>
      refine ⟨![I 1 0, I 0 0], fun i => ?_⟩
      fin_cases i <;> funext k <;> fin_cases k <;> rfl
    | succ p =>
      refine exists_comp_succAbove_eq fun i j hij => ?_
      have hC (p : ℕ) (i : Fin (p + 2)) (I : Fin (p + 1 + 1) → Fin m)
        (_ : I ∈ (univ : Set (Fin (p + 1 + 1) → Fin m))) :
        I ∘ i.succAbove ∈ (univ : Set (Fin (p + 1) → Fin m)) := mem_univ _
      have := congrArg (fun W => (coverIndex (Z := Z) (lab := lab) (C := fun _ => univ) W).1)
        (hy i j hij)
      exact (coverIndex_coverFace (Z := Z) (C := fun _ => univ) hC hlab p i (y j.succ)).symm.trans
        (this.trans (coverIndex_coverFace (Z := Z) (C := fun _ => univ) hC hlab p j (y i.castSucc)))

/-- The points of the Čech nerve over a point `x` are the choices of varieties that contain `x`. -/
def cechFibreEquiv (r : ℕ) (p : Fin r) (x : ⋃ i, Z i) :
    {y // (cechNerve hZ hZ' hlab r).toBase p y = x} ≃ (Fin (p.1 + 1) → {i // x.1 ∈ Z i}) where
  toFun y k := ⟨(coverIndex (Z := Z) (lab := lab) (C := fun _ => univ) y.1).1 k,
    (congrArg Subtype.val y.2).subst (motive := (· ∈ Z _))
      ((mem_coverPiece_coverIndex (Z := Z) (lab := lab) (C := fun _ => univ) y.1).1 k)⟩
  invFun J := ⟨⟨(x.1.1, lab p fun k => J k), mem_iUnion.2 ⟨⟨_, mem_univ _⟩, fun k => by
      rw [← eq_wholeSpace x.1.2]
      exact (J k).2, rfl⟩⟩, Subtype.ext (Prod.ext rfl (eq_wholeSpace _).symm)⟩
  left_inv y := Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun x => x.1.1) y.2.symm)
    (mem_coverPiece_coverIndex (Z := Z) (lab := lab) (C := fun _ => univ) y.1).2.symm))
  right_inv J := funext fun k => Subtype.ext (congrFun
    (coverIndex_eq (Z := Z) (C := fun _ => univ) (I := fun k => (J k).1) hlab rfl) k)

include hZ hZ' in
/-- **The Čech nerve as a hypercovering.**  Over a point that lies in `s` of the varieties there are
`s ^ (p + 1)` points of the level `p`. -/
theorem exists_cechHypercovering (hn : 2 ≤ n) {T : Set _} (hT : ⋃ i, Z i = T)
    (hT' : IsZariskiClosedPair T) (r : ℕ) :
    ∃ H : CompactifiedHypercovering (ComplexVariety.ofPair hT') r, ∀ p (x : T),
      Nat.card {y // H.toBase p y = x} = Nat.card {i // x.1 ∈ Z i} ^ (p.1 + 1) := by
  subst hT
  choose lab hlab using fun p : ℕ => exists_labels hn (Fin (p + 1) → Fin m)
  refine ⟨.ofIsHypercovering (isHypercovering_cechNerve hZ hZ' hlab (r + 1)), fun p x => ?_⟩
  have e : {y // (CompactifiedHypercovering.ofIsHypercovering (hZ := hT')
      (isHypercovering_cechNerve hZ hZ' hlab (r + 1))).toBase p y = x} ≃
      (Fin (p.1 + 1) → {i // x.1 ∈ Z i}) :=
    (Equiv.subtypeEquivRight fun y => OnePoint.coe_eq_coe).trans
      (cechFibreEquiv hZ hZ' hlab (r + 1) p x)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- The intersections of sides of the triangle are nonsingular. -/
theorem isNonsingularPair_iInter_side (p : ℕ) (I : Fin (p + 1) → Fin 3) :
    IsNonsingularPair (⋂ k, side (I k)) := by
  by_cases h : ∀ k, I k = I 0
  · have : ⋂ k, side (I k) = side (I 0) := by
      simp only [h]
      exact iInter_const _
    exact this ▸ isNonsingularPair_side _
  · push Not at h
    obtain ⟨k, hk⟩ := h
    exact isNonsingularPair_of_subsingleton ((subsingleton_side_inter hk).anti fun W hW =>
      ⟨mem_iInter.1 hW k, mem_iInter.1 hW 0⟩)

/-- The triangle of lines has a hypercovering by its sides. -/
theorem exists_triangle (r : ℕ) :
    ∃ H : CompactifiedHypercovering (ComplexVariety.ofPair isZariskiClosedPair_triangle) r,
      ∀ p (x : triangle),
        Nat.card {y // H.toBase p y = x} = Nat.card {k // x.1 ∈ side k} ^ (p.1 + 1) :=
  exists_cechHypercovering isZariskiClosedPair_side isNonsingularPair_iInter_side (by norm_num)
    iUnion_side _ r

end FurtherNotions
