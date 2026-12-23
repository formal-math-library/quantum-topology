import Canon.Other.Proofs.Lemmas.Algebra.Homology.AlternatingFaces
import Canon.Other.Proofs.Lemmas.Algebra.Homology.LatticeHomology

/-!
# The bar complex of a subgroup acting by translations

For an injective map `ι : F →+ C` of abelian groups the formal combinations of a point of `C` and a
bar simplex of `F` form a complex. A section of a map of `C` with kernel the image of `ι` contracts
it onto the formal combinations of values of that map.

## Main definitions

* `Canon.ActionBar.boundary`: the differential.
* `Canon.ActionBar.contraction`: the contraction.

## Main results

* `Canon.ActionBar.boundary_boundary`
* `Canon.ActionBar.boundary_contraction`
-/

noncomputable section

open Finsupp

namespace Canon.ActionBar

open LatticeBar

variable {F C : Type} [AddCommGroup F] [AddCommGroup C] (ι : F →+ C) {j : ℕ}

/-- The faces: the first one moves the point by the first entry. -/
def face (i : Fin (j + 2)) (v : C × (Fin (j + 1) → F)) : C × (Fin j → F) :=
  (Fin.cases (v.1 + ι (v.2 0)) (fun _ ↦ v.1) i, barFace i v.2)

@[simp]
theorem face_zero (v : C × (Fin (j + 1) → F)) :
    face ι 0 v = (v.1 + ι (v.2 0), Fin.tail v.2) :=
  rfl

@[simp]
theorem face_succ (k : Fin (j + 1)) (v : C × (Fin (j + 1) → F)) :
    face ι k.succ v = (v.1, Fin.contractNth k (· + ·) v.2) :=
  rfl

/-- The alternating sum of the faces. -/
def boundary (j : ℕ) : ((C × (Fin (j + 1) → F)) →₀ ℤ) →+ ((C × (Fin j → F)) →₀ ℤ) :=
  ∑ i : Fin (j + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.mapDomain.addMonoidHom (face ι i)

theorem boundary_single (v : C × (Fin (j + 1) → F)) :
    boundary ι j (single v 1) =
      ∑ i : Fin (j + 2), ((-1 : ℤ) ^ (i : ℕ)) • single (face ι i v) 1 := by
  simp [boundary, AddMonoidHom.finsetSum_apply]

/-- The differential is natural in the subgroup and the group. -/
theorem boundary_mapDomain {F' C' : Type} [AddCommGroup F'] [AddCommGroup C'] (ι' : F' →+ C')
    (φ : C →+ C') (ψ : F →+ F') (h : ∀ a, φ (ι a) = ι' (ψ a))
    (x : (C × (Fin (j + 1) → F)) →₀ ℤ) :
    boundary ι' j (mapDomain (Prod.map φ (ψ ∘ ·)) x) =
      mapDomain (Prod.map φ (ψ ∘ ·)) (boundary ι j x) := by
  refine DFunLike.congr_fun (f := (boundary ι' j).comp (Finsupp.mapDomain.addMonoidHom _))
    (g := (Finsupp.mapDomain.addMonoidHom _).comp (boundary ι j)) (chains_ext fun v ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply, mapDomain_single,
    boundary_single, mapDomain_finsetSum, mapDomain_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  cases i using Fin.cases with
  | zero => exact Prod.ext (by simp [h]) rfl
  | succ k =>
    refine Prod.ext rfl (funext fun p ↦ ?_)
    simp only [face_succ, Prod.map_apply, Prod.map_snd, Function.comp_apply, Fin.contractNth]
    split_ifs <;> simp

/-- Forgetting the point, with the entries read in `C`. -/
def forgetPoint (j : ℕ) : ((C × (Fin j → F)) →₀ ℤ) →+ ((Fin j → C) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun v ↦ ι ∘ v.2

/-- The bar simplex of `C` starting with the point. -/
def withPoint (j : ℕ) : ((C × (Fin j → F)) →₀ ℤ) →+ ((Fin (j + 1) → C) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun v ↦ Fin.cons v.1 (ι ∘ v.2)

theorem forgetPoint_boundary (x : (C × (Fin (j + 1) → F)) →₀ ℤ) :
    forgetPoint ι j (boundary ι j x) = barBoundary C j (forgetPoint ι (j + 1) x) := by
  refine DFunLike.congr_fun (f := (forgetPoint ι j).comp (boundary ι j))
    (g := (barBoundary C j).comp (forgetPoint ι (j + 1))) (chains_ext fun v ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, forgetPoint, Finsupp.mapDomain.addMonoidHom_apply,
    mapDomain_single, boundary_single, barBoundary_single, mapDomain_finsetSum, mapDomain_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  funext p
  cases i using Fin.cases with
  | zero => rfl
  | succ k =>
    simp only [face_succ, Function.comp_apply, barFace, Fin.cases_succ]
    simp only [Fin.contractNth]
    split_ifs <;> simp

theorem barBoundary_withPoint (x : (C × (Fin (j + 1) → F)) →₀ ℤ) :
    barBoundary C (j + 1) (withPoint ι (j + 1) x) =
      forgetPoint ι (j + 1) x - withPoint ι j (boundary ι j x) := by
  refine DFunLike.congr_fun (f := (barBoundary C (j + 1)).comp (withPoint ι (j + 1)))
    (g := forgetPoint ι (j + 1) - (withPoint ι j).comp (boundary ι j)) (chains_ext fun v ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, withPoint, forgetPoint,
    Finsupp.mapDomain.addMonoidHom_apply, mapDomain_single, boundary_single, barBoundary_single,
    mapDomain_finsetSum, mapDomain_smul]
  rw [Fin.sum_univ_succ (n := j + 2)]
  simp only [Fin.val_zero, pow_zero, one_smul, barFace_zero, Fin.tail_cons, Fin.val_succ,
    pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  simp only [barFace, Fin.cases_succ]
  cases i using Fin.cases with
  | zero => rw [barFace_one_cons]; rfl
  | succ k =>
    rw [barFace_succ_succ_cons, face_succ]
    congr 1
    funext p
    simp only [Fin.contractNth, Function.comp_apply]
    split_ifs <;> simp

/-- The alternating sum of the faces squares to zero. -/
theorem boundary_boundary (hι : Function.Injective ι) (x : (C × (Fin (j + 2) → F)) →₀ ℤ) :
    boundary ι j (boundary ι (j + 1) x) = 0 := by
  have hinj : Function.Injective (withPoint ι j) := mapDomain_injective fun v v' h ↦ by
    obtain ⟨h₀, h₁⟩ := Fin.cons_inj.1 h
    exact Prod.ext h₀ (hι.comp_left h₁)
  apply hinj
  have h : barBoundary C (j + 1) (barBoundary C (j + 2) (withPoint ι (j + 2) x)) = 0 :=
    DFunLike.congr_fun barBoundary_comp_barBoundary _
  rw [barBoundary_withPoint, map_sub, ← forgetPoint_boundary, barBoundary_withPoint] at h
  rw [map_zero, ← h]
  abel

section Contraction

variable {Q : Type} (π : C → Q) (s : Q → C) (r : C → F)

/-- The translation of the chosen point of the class, before the simplex. -/
def contraction (j : ℕ) : ((C × (Fin j → F)) →₀ ℤ) →+ ((C × (Fin (j + 1) → F)) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun v ↦ (s (π v.1), Fin.cons (r v.1) v.2)

variable {π s r} (hι : Function.Injective ι) (hπ : ∀ c a, π (c + ι a) = π c)
  (hr : ∀ c, ι (r c) = c - s (π c))

include hr in
/-- In degree zero the contraction leaves the chosen points. -/
theorem boundary_contraction_zero (x : (C × (Fin 0 → F)) →₀ ℤ) :
    boundary ι 0 (contraction π s r 0 x) =
      x - mapDomain (fun q ↦ (s q, finZeroElim)) (mapDomain (fun v ↦ π v.1) x) := by
  refine DFunLike.congr_fun (f := (boundary ι 0).comp (contraction π s r 0))
    (g := AddMonoidHom.id _ - (Finsupp.mapDomain.addMonoidHom fun q ↦ (s q, finZeroElim)).comp
      (Finsupp.mapDomain.addMonoidHom fun v ↦ π v.1)) (chains_ext fun v ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, contraction,
    Finsupp.mapDomain.addMonoidHom_apply, mapDomain_single, boundary_single]
  rw [Fin.sum_univ_two]
  have h₀ : face ι 0 (s (π v.1), (Fin.cons (r v.1) v.2 : Fin 1 → F)) = v :=
    Prod.ext (by simp [hr]) (Subsingleton.elim _ _)
  have h₁ : face ι 1 (s (π v.1), (Fin.cons (r v.1) v.2 : Fin 1 → F)) =
      (s (π v.1), finZeroElim) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  simp [h₀, h₁, sub_eq_add_neg]

include hι hπ hr in
/-- The contraction. -/
theorem boundary_contraction (x : (C × (Fin (j + 1) → F)) →₀ ℤ) :
    boundary ι (j + 1) (contraction π s r (j + 1) x) =
      x - contraction π s r j (boundary ι j x) := by
  refine DFunLike.congr_fun (f := (boundary ι (j + 1)).comp (contraction π s r (j + 1)))
    (g := AddMonoidHom.id _ - (contraction π s r j).comp (boundary ι j))
    (chains_ext fun v ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, contraction,
    Finsupp.mapDomain.addMonoidHom_apply, mapDomain_single, boundary_single, mapDomain_finsetSum,
    mapDomain_smul]
  rw [Fin.sum_univ_succ (n := j + 2)]
  simp only [Fin.val_zero, pow_zero, one_smul, face_zero, Fin.cons_zero, Fin.tail_cons, hr,
    add_sub_cancel, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
    ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [face_succ]
  cases i using Fin.cases with
  | zero =>
    rw [barFace_one_cons, face_zero, hπ]
    exact Prod.ext rfl (congrArg (fun a ↦ (Fin.cons a (Fin.tail v.2) : Fin (j + 1) → F))
      (hι (by dsimp only; rw [map_add, hr, hr, hπ]; abel)))
  | succ k => rw [barFace_succ_succ_cons, face_succ]

end Contraction

/-- The bar chains of a trivial group are exact in positive degrees. -/
theorem exists_barBoundary_eq_of_subsingleton [Subsingleton F]
    {z : (Fin (j + 1) → F) →₀ ℤ} (hz : barBoundary F j z = 0) :
    ∃ w, barBoundary F (j + 1) w = z := by
  let c : ∀ k, (Fin k → F) → Fin (k + 1) → F := fun _ v ↦ Fin.cons 0 v
  refine ⟨mapDomain (c _) z, ?_⟩
  have h := DFunLike.congr_fun (f := (barBoundary F (j + 1)).comp
      (Finsupp.mapDomain.addMonoidHom (c _)))
    (g := AddMonoidHom.id _ - (Finsupp.mapDomain.addMonoidHom (c _)).comp (barBoundary F j))
    (chains_ext fun v ↦ ?_) z
  · simpa [hz] using h
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
    Finsupp.mapDomain.addMonoidHom_apply, mapDomain_single, barBoundary_single,
    mapDomain_finsetSum, mapDomain_smul]
  rw [Fin.sum_univ_succ (n := j + 2), Subsingleton.elim (barFace 0 (c (j + 1) v)) v]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Subsingleton.elim (barFace i.succ (c (j + 1) v)) (c j (barFace i v))]

end Canon.ActionBar
