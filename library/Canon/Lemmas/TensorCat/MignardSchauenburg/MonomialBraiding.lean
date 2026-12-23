import Canon.Lemmas.TensorCat.MignardSchauenburg.ShiftEntries
import Mathlib.Data.Matrix.Mul

/-!
# Central objects with a monomial self-braiding, and isomorphisms of the centre from matrices

* `centerHomOfMat`: a degree-preserving matrix that intertwines the matrices at lines is a
  morphism of the centre;
* `isIso_of_centerMat`: a morphism of the centre whose matrix has an inverse is an isomorphism;
* `centerMat_braiding_pow`: the powers of a self-braiding with monomial entries of one scalar;
* `eq_of_braiding_eq_smul`: an object whose self-braiding is a scalar is a line.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open DrinfeldCenter

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- A degree-preserving matrix that intertwines the matrices at lines, as a morphism of the
centre. -/
noncomputable def centerHomOfMat {X Y : DrinfeldCenter (VecG k ω)}
    (M : Matrix (centerι X) (centerι Y) k) (hdeg : ∀ i j, centerDeg X i ≠ centerDeg Y j → M i j = 0)
    (hcomm : ∀ g, M * centerLineMat Y g = centerLineMat X g * M) : X ⟶ Y :=
  DrinfeldCenter.homMk (ofMat M hdeg) fun U => hom_ext fun p q => by
    classical
    obtain ⟨i, u⟩ := p
    obtain ⟨u', j⟩ := q
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (mat_comp_tensor_apply _ _ _ _ _ _).symm
    have hh := congrFun (congrFun (hcomm (U.deg u)) i) j
    simp only [Matrix.mul_apply] at hh
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      congrArg₂ (· * ·) (mat_whiskerRight_apply (ofMat M hdeg) U i a u b)
        (mat_halfBraiding Y U a b u' j)).trans ?_
    refine Eq.trans ?_ (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      congrArg₂ (· * ·) (mat_halfBraiding X U i u b a).symm
        (mat_whiskerLeft_apply U (ofMat M hdeg) b u' a j).symm)
    by_cases hu : u = u'
    · subst hu
      simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Fintype.sum_eq_single u fun x hx => Finset.sum_eq_zero fun _ _ => if_neg hx]
      simp only [if_true]
      exact hh
    · simp [hu]

/-- A morphism of the centre whose matrix has an inverse that preserves degrees is an
isomorphism. -/
theorem isIso_of_centerMat {X Y : DrinfeldCenter (VecG k ω)} (f : X ⟶ Y)
    (N : Matrix (centerι Y) (centerι X) k)
    (hdeg : ∀ i j, centerDeg Y i ≠ centerDeg X j → N i j = 0)
    (h₁ : centerMat f * N = 1) (h₂ : N * centerMat f = 1) : IsIso f := by
  classical
  have hc : ∀ g, N * centerLineMat X g = centerLineMat Y g * N := fun g => by
    calc N * centerLineMat X g = N * (centerLineMat X g * (centerMat f * N)) := by
            rw [h₁, Matrix.mul_one]
      _ = N * (centerLineMat X g * centerMat f) * N := by simp only [Matrix.mul_assoc]
      _ = N * (centerMat f * centerLineMat Y g) * N := by rw [← mat_mul_centerLineMat f g]
      _ = centerLineMat Y g * N := by rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  refine ⟨centerHomOfMat N hdeg hc, DrinfeldCenter.hom_ext ?_, DrinfeldCenter.hom_ext ?_⟩
  · rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    refine hom_ext fun i j => ?_
    refine ((congrFun (congrFun (mat_comp _ _) i) j).trans ?_).trans (mat_id_apply _ i j).symm
    exact (congrFun (congrFun h₁ i) j).trans Matrix.one_apply
  · rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    refine hom_ext fun i j => ?_
    refine ((congrFun (congrFun (mat_comp _ _) i) j).trans ?_).trans (mat_id_apply _ i j).symm
    exact (congrFun (congrFun h₂ i) j).trans Matrix.one_apply

open scoped Classical in
/-- The powers of a self-braiding whose matrices at the degrees of the object are monomial with
one scalar. -/
theorem centerMat_braiding_pow (X : DrinfeldCenter (VecG k ω)) (c : k)
    (h : centerι X → centerι X → centerι X)
    (hX : ∀ i y j, centerLineMat X (centerDeg X y) i j = if h i y = j then c else 0) (n : ℕ)
    (p q : centerι X × centerι X) :
    centerMat (End.of (β_ X X).hom ^ n) p q =
      if (fun x => (x.2, h x.1 x.2))^[n] p = q then c ^ n else 0 := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero, pow_zero, Function.iterate_zero_apply]
    refine (congrArg (fun f => mat f p q) ((forget (VecG k ω)).map_id (X ⊗ X))).trans ?_
    refine (mat_id_apply ((forget (VecG k ω)).obj (X ⊗ X)) p q).trans ?_
    by_cases hpq : p = q
    · exact (if_pos hpq).trans (if_pos hpq).symm
    · exact (if_neg hpq).trans (if_neg hpq).symm
  | succ m hm =>
    rw [pow_succ]
    change mat ((forget (VecG k ω)).map ((β_ X X).hom ≫ End.of (β_ X X).hom ^ m)) p q = _
    rw [Functor.map_comp]
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine (Fintype.sum_eq_single p.2 fun a ha => Finset.sum_eq_zero fun b _ =>
      mul_eq_zero_of_left ((centerMat_braiding X X p.1 p.2 a b).trans
        (if_neg (Ne.symm ha))) _).trans ?_
    refine (Fintype.sum_eq_single (h p.1 p.2) fun b hb => mul_eq_zero_of_left
      ((centerMat_braiding X X p.1 p.2 p.2 b).trans ((if_pos rfl).trans
        ((hX p.1 p.2 b).trans (if_neg (Ne.symm hb))))) _).trans ?_
    refine (congrArg₂ (· * ·) ((centerMat_braiding X X p.1 p.2 p.2 (h p.1 p.2)).trans
      ((if_pos rfl).trans ((hX p.1 p.2 _).trans (if_pos rfl)))) (hm (p.2, h p.1 p.2))).trans ?_
    rw [Function.iterate_succ_apply, mul_ite, mul_zero, ← pow_succ']

/-- An object with an invertible scalar self-braiding has one basis vector. -/
theorem eq_of_braiding_eq_smul {X : DrinfeldCenter (VecG k ω)} {c : k} (hc : c ≠ 0)
    (h : (β_ X X).hom = c • 𝟙 (X ⊗ X)) (i y : centerι X) : i = y := by
  classical
  by_contra hne
  have e := congrArg (fun f : X ⊗ X ⟶ X ⊗ X => centerMat f (i, y) (i, y)) h
  refine hc ?_
  refine Eq.trans ?_ ((e.symm.trans (centerMat_braiding X X i y i y)).trans
    (if_neg (Ne.symm hne)))
  have hs : centerMat (c • 𝟙 (X ⊗ X)) = c • centerMat (𝟙 (X ⊗ X)) :=
    (congrArg mat (forget_map_smul k c (𝟙 (X ⊗ X)))).trans (mat_smul _ _)
  refine ((congrFun (congrFun hs (i, y)) (i, y)).trans ?_).symm
  refine (congrArg (c * ·) ?_).trans (mul_one c)
  exact (congrArg (fun f => mat f (i, y) (i, y)) ((forget (VecG k ω)).map_id (X ⊗ X))).trans
    ((mat_id_apply ((forget (VecG k ω)).obj (X ⊗ X)) (i, y) (i, y)).trans (if_pos rfl))

end VecG

end TensorCat
