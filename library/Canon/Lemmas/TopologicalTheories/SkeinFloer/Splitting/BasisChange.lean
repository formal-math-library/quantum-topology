/-
The free basis of a handlebody group used for the volume form is immaterial.
-/
import Canon.TopologicalTheories.SkeinFloer.FramedLagrangians
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.TangentGroup
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Volume forms of two free bases

For two families of words which give free bases of the same group, the volume forms read through
them differ by one non-zero constant on the tangent vectors of the tuples which factor through the
group.  A tangent vector is one of these when the dual number tuple `x + ε v` factors.

## Main results

* `FarTopology.SkeinFloer.exists_wordVolume_eq_const_mul`
-/

open Matrix Module TrivSqZeroExt
open scoped MatrixGroups DualNumber

noncomputable section

namespace FarTopology.SkeinFloer

universe u

variable {g : ℕ}

/-- The product of a list of letters in dual number points is the value and derivative of the
product of the matrices. -/
theorem hasFDerivAt_letterProd {x v : SurfaceTuple g} {Z : Fin g ⊕ Fin g → SL(2, ℂ[ε])}
    (hZ : ∀ s a b, (Z s).1 a b = inl (x s a b) + inr (v s a b))
    (l : List ((Fin g ⊕ Fin g) × Bool)) (a b : Fin 2) :
    fst ((l.map fun q => bif q.2 then Z q.1 else (Z q.1)⁻¹).prod.1 a b) =
        (l.map fun q => bif q.2 then matrixAt x q.1 else (matrixAt x q.1).adjugate).prod a b ∧
      ∃ D : SurfaceTuple g →L[ℂ] ℂ, HasFDerivAt (fun y =>
          (l.map fun q => bif q.2 then matrixAt y q.1 else (matrixAt y q.1).adjugate).prod a b)
            D x ∧
        D v = snd ((l.map fun q => bif q.2 then Z q.1 else (Z q.1)⁻¹).prod.1 a b) := by
  induction l generalizing a b with
  | nil =>
    refine ⟨?_, 0, by simpa using hasFDerivAt_const _ _, ?_⟩ <;>
      fin_cases a <;> fin_cases b <;> simp
  | cons q l ih =>
    have hq : ∀ a b, fst ((bif q.2 then Z q.1 else (Z q.1)⁻¹).1 a b) =
          (bif q.2 then matrixAt x q.1 else (matrixAt x q.1).adjugate) a b ∧
        ∃ D : SurfaceTuple g →L[ℂ] ℂ, HasFDerivAt (fun y =>
            (bif q.2 then matrixAt y q.1 else (matrixAt y q.1).adjugate) a b) D x ∧
          D v = snd ((bif q.2 then Z q.1 else (Z q.1)⁻¹).1 a b) := by
      let P : Fin 2 → Fin 2 → SurfaceTuple g →L[ℂ] ℂ := fun c d =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) d).comp
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) c).comp
            (ContinuousLinearMap.proj (R := ℂ)
              (φ := fun _ : Fin g ⊕ Fin g => Fin 2 → Fin 2 → ℂ) q.1))
      intro a b
      obtain ⟨s, e⟩ := q
      cases e
      · fin_cases a <;> fin_cases b
        · exact ⟨by simp [matrixAt, adjugate_fin_two, hZ], P 1 1,
            (P 1 1).hasFDerivAt.congr_of_eventuallyEq
              (.of_forall fun y => by simp [P, matrixAt, adjugate_fin_two]),
            by simp [P, adjugate_fin_two, hZ]⟩
        · exact ⟨by simp [matrixAt, adjugate_fin_two, hZ], -P 0 1,
            (-P 0 1).hasFDerivAt.congr_of_eventuallyEq
              (.of_forall fun y => by simp [P, matrixAt, adjugate_fin_two]),
            by simp [P, adjugate_fin_two, hZ]⟩
        · exact ⟨by simp [matrixAt, adjugate_fin_two, hZ], -P 1 0,
            (-P 1 0).hasFDerivAt.congr_of_eventuallyEq
              (.of_forall fun y => by simp [P, matrixAt, adjugate_fin_two]),
            by simp [P, adjugate_fin_two, hZ]⟩
        · exact ⟨by simp [matrixAt, adjugate_fin_two, hZ], P 0 0,
            (P 0 0).hasFDerivAt.congr_of_eventuallyEq
              (.of_forall fun y => by simp [P, matrixAt, adjugate_fin_two]),
            by simp [P, adjugate_fin_two, hZ]⟩
      · exact ⟨by simp [matrixAt, hZ], P a b, (P a b).hasFDerivAt.congr_of_eventuallyEq
              (.of_forall fun y => by simp [P, matrixAt, adjugate_fin_two]),
          by simp [P, hZ]⟩
    choose hq₁ D hD hD' using hq
    choose hl₁ E hE hE' using fun a b => ih a b
    simp only [List.map_cons, List.prod_cons, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    refine ⟨by simp [hq₁, hl₁], _,
      ((hD a 0).mul (hE 0 b)).add ((hD a 1).mul (hE 1 b)), ?_⟩
    simp [← hq₁, ← hl₁, hD', hE']
    ring

/-- The derivative of the value of a word is its logarithmic derivative at dual number points. -/
theorem wordDeriv_eq_dualLog {x v : SurfaceTuple g} {Z : Fin g ⊕ Fin g → SL(2, ℂ[ε])}
    (hZ : ∀ s a b, (Z s).1 a b = inl (x s a b) + inr (v s a b))
    (w : Fin g → FreeGroup (Fin g ⊕ Fin g)) (r : Fin (g * 3)) :
    wordDeriv w x v r =
      dualLog (FreeGroup.lift Z (w (finProdFinEquiv.symm r).1)) (finProdFinEquiv.symm r).2 := by
  set u := w (finProdFinEquiv.symm r).1 with hu
  have hl : FreeGroup.lift Z u =
      (u.toWord.map fun q => bif q.2 then Z q.1 else (Z q.1)⁻¹).prod := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := u)]
    exact FreeGroup.lift_mk
  choose h₁ D hD hD' using hasFDerivAt_letterProd hZ u.toWord
  have hd : HasFDerivAt (wordArray u)
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b => D a b) x :=
    hasFDerivAt_pi.2 fun a => hasFDerivAt_pi.2 fun b => hD a b
  have hsnd : (Matrix.of (fderiv ℂ (wordArray u) x v) : Matrix (Fin 2) (Fin 2) ℂ) =
      (FreeGroup.lift Z u).1.map snd := by
    rw [hd.fderiv, hl]
    ext a b
    simpa using hD' a b
  have hfst : (Matrix.of (wordArray u x) : Matrix (Fin 2) (Fin 2) ℂ) =
      (dualBase (FreeGroup.lift Z u)).1 := by
    rw [hl]
    ext a b
    exact (h₁ a b).symm
  have hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, ∀ m, tracelessCoord X m = coordsOf X m := fun X m => by
    fin_cases m <;> simp [tracelessCoord, coordsOf]
  simp only [wordDeriv, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_coe, Matrix.coe_ofLinearEquiv, ContinuousLinearMap.coe_coe,
    LinearMap.mulRight_apply, hc]
  rw [← hu, hsnd, hfst]
  rfl

variable {π : Type u} [Group π]

/-- **The free basis is immaterial**: the volume forms of two free bases differ by a non-zero
constant on the tangent vectors of the factoring tuples. -/
theorem exists_wordVolume_eq_const_mul
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π)
    (w w' : Fin g → FreeGroup (Fin g ⊕ Fin g))
    (hw : Function.Bijective (FreeGroup.lift fun j => ι (surfaceClass g (w j))))
    (hw' : Function.Bijective (FreeGroup.lift fun j => ι (surfaceClass g (w' j)))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (x : SurfaceTuple g) (v : Fin (g * 3) → SurfaceTuple g)
      (ρ : Fin (g * 3) → π →* SL(2, ℂ[ε])),
      (∀ r s a b, (ρ r (ι (PresentedGroup.of s))).1 a b = inl (x s a b) + inr (v r s a b)) →
        wordVolume w' x v = c * wordVolume w x v := by
  set e := MulEquiv.ofBijective _ hw with he
  set e' := MulEquiv.ofBijective _ hw' with he'
  set φ : Fin g → FreeGroup (Fin g) := fun j => e.symm (ι (surfaceClass g (w' j))) with hφ
  have hcomp : e.toMonoidHom.comp (FreeGroup.lift φ) = e'.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun j => by simp [hφ, he']
  obtain ⟨c, hc0, hc⟩ := exists_basisJacobian_eq φ
    (fun j => e'.symm (ι (surfaceClass g (w j)))) fun j => e.injective (by
      refine (DFunLike.congr_fun hcomp _).trans ?_
      simp [he])
  refine ⟨c, hc0, fun x v ρ hρ => ?_⟩
  let Z : Fin (g * 3) → Fin g ⊕ Fin g → SL(2, ℂ[ε]) := fun r s => ρ r (ι (PresentedGroup.of s))
  have hlift : ∀ r u, FreeGroup.lift (Z r) u = ρ r (ι (surfaceClass g u)) := fun r u =>
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift (Z r))
      ((ρ r).comp (ι.comp (surfaceClass g)))
      fun s => by simp [Z, surfaceClass, PresentedGroup.of]) u
  let y : Fin g → SL(2, ℂ) := fun j =>
    dualBase (ρ ⟨0, by have := j.isLt; omega⟩ (ι (surfaceClass g (w j))))
  let a : Fin (g * 3) → Fin g → Fin 3 → ℂ := fun r j => dualLog (ρ r (ι (surfaceClass g (w j))))
  have hy : ∀ r j, dualBase (ρ r (ι (surfaceClass g (w j)))) = y j := fun r j => by
    have h : ∀ r s, dualBase (Z r s) = dualBase (Z ⟨0, by have := j.isLt; omega⟩ s) := fun r s => by
      ext p q
      simp [Z, hρ]
    simp only [y, ← hlift]
    exact DFunLike.congr_fun (FreeGroup.ext_hom (dualBase.comp (FreeGroup.lift (Z r)))
      (dualBase.comp (FreeGroup.lift (Z _))) fun s => by simp [h r s]) (w j)
  have hnew : ∀ r j, basisDeriv φ y (a r) j = dualLog (ρ r (ι (surfaceClass g (w' j)))) := by
    intro r j
    have : dualLift y (a r) = (ρ r).comp e.toMonoidHom := FreeGroup.ext_hom _ _ fun i => by
      simp [dualLift, a, ← hy r, he, dualPoint_dualBase_dualLog]
    simp [basisDeriv_apply, this, hφ]
  let b := (Pi.basis fun _ : Fin g => Pi.basisFun ℂ (Fin 3)).reindex
    (Equiv.sigmaEquivProd (Fin g) (Fin 3))
  let T := LinearMap.toMatrix b b (basisDeriv φ y)
  have hM : ∀ (w₀ : Fin g → FreeGroup (Fin g ⊕ Fin g)) (r q : Fin (g * 3)),
      wordDeriv w₀ x (v r) q = dualLog (ρ r (ι (surfaceClass g (w₀ (finProdFinEquiv.symm q).1))))
        (finProdFinEquiv.symm q).2 := fun w₀ r q => by
    rw [wordDeriv_eq_dualLog (Z := Z r) (fun s i k => hρ r s i k), hlift]
  have hmul : (Matrix.of fun r => wordDeriv w' x (v r)) =
      (Matrix.of fun r => wordDeriv w x (v r)) *
        Tᵀ.submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext r q
    rw [of_apply, hM, ← hnew, Matrix.mul_apply]
    have := congrFun (LinearMap.toMatrix_mulVec_repr b b (basisDeriv φ y) (a r))
      (finProdFinEquiv.symm q)
    simp only [Matrix.mulVec, dotProduct, b, Basis.repr_reindex_apply, Pi.basis_repr,
      Equiv.sigmaEquivProd_symm_apply, Pi.basisFun_repr] at this
    rw [← this, ← finProdFinEquiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [of_apply, hM, mul_comm]
    rfl
  calc wordVolume w' x v = (Matrix.of fun r => wordDeriv w' x (v r)).det := rfl
    _ = (Matrix.of fun r => wordDeriv w x (v r)).det * T.det := by
      rw [hmul, det_mul, det_submatrix_equiv_self, det_transpose]
    _ = c * wordVolume w x v := by
      rw [mul_comm]
      exact congrArg (· * _) (hc y)

/-- The value of a word at a tuple of `SL₂(ℂ)` is the value of the homomorphism. -/
theorem coe_lift_eq_wordArray {x : SurfaceTuple g} (X : Fin g ⊕ Fin g → SL(2, ℂ))
    (hX : ∀ s, matrixAt x s = (X s).1) (u : FreeGroup (Fin g ⊕ Fin g)) :
    (FreeGroup.lift X u).1 = Matrix.of (wordArray u x) := by
  have h : ∀ l : List ((Fin g ⊕ Fin g) × Bool),
      (l.map fun q => bif q.2 then X q.1 else (X q.1)⁻¹).prod.1 =
        (l.map fun q => bif q.2 then matrixAt x q.1 else (matrixAt x q.1).adjugate).prod := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      obtain ⟨s, e⟩ := q
      cases e <;> simp [ih, hX, SpecialLinearGroup.coe_inv]
  conv_lhs => rw [← FreeGroup.mk_toWord (x := u)]
  exact (congrArg (fun A : SL(2, ℂ) => A.1) FreeGroup.lift_mk).trans (h _)

/-- The velocity of a curve of tuples which factor through a free group with a basis of words is
a dual number point factoring in the same way. -/
theorem exists_dualRep_of_hasDerivAt
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π)
    (w : Fin g → FreeGroup (Fin g ⊕ Fin g))
    (hw : Function.Bijective (FreeGroup.lift fun j => ι (surfaceClass g (w j))))
    {γ : ℂ → SurfaceTuple g} {v : SurfaceTuple g} (hγ : HasDerivAt γ v 0)
    (hmem : ∀ᶠ t in nhds 0, γ t ∈ factoringTuples ι) :
    ∃ ρ : π →* SL(2, ℂ[ε]), ∀ s a b,
      (ρ (ι (PresentedGroup.of s))).1 a b = inl (γ 0 s a b) + inr (v s a b) := by
  have hd : ∀ s a b, HasDerivAt (fun t => γ t s a b) (v s a b) 0 := fun s a b =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 hγ s) a) b
  have hdet : ∀ s, (Matrix.of fun a b => inl (γ 0 s a b) + inr (v s a b) :
      Matrix (Fin 2) (Fin 2) ℂ[ε]).det = 1 := by
    intro s
    have h1 : HasDerivAt (fun t => γ t s 0 0 * γ t s 1 1 - γ t s 0 1 * γ t s 1 0) 0 0 := by
      refine (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hmem] with t ht
      have := ht.1.1 s
      rwa [det_fin_two] at this
    have h2 := h1.unique (((hd s 0 0).fun_mul (hd s 1 1)).fun_sub ((hd s 0 1).fun_mul (hd s 1 0)))
    have h3 := hmem.self_of_nhds.1.1 s
    rw [det_fin_two] at h3 ⊢
    refine TrivSqZeroExt.ext ?_ ?_
    · simpa [matrixAt] using h3
    · simp
      linear_combination -h2
  let Z : Fin g ⊕ Fin g → SL(2, ℂ[ε]) := fun s => ⟨_, hdet s⟩
  set e := MulEquiv.ofBijective _ hw with he
  refine ⟨(FreeGroup.lift fun j => FreeGroup.lift Z (w j)).comp e.symm.toMonoidHom,
    fun s a b => ?_⟩
  set W := FreeGroup.lift w (e.symm (ι (PresentedGroup.of s))) with hW
  have hWι : ι (surfaceClass g W) = ι (PresentedGroup.of s) := by
    have h : ((ι.comp (surfaceClass g)).comp (FreeGroup.lift w)) = e.toMonoidHom :=
      FreeGroup.ext_hom _ _ fun j => by simp [he]
    exact (DFunLike.congr_fun h _).trans (e.apply_symm_apply _)
  have hval : ((FreeGroup.lift fun j => FreeGroup.lift Z (w j)).comp e.symm.toMonoidHom)
      (ι (PresentedGroup.of s)) = FreeGroup.lift Z W :=
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun j => FreeGroup.lift Z (w j))
      ((FreeGroup.lift Z).comp (FreeGroup.lift w)) fun j => by simp) _
  rw [hval]
  have hfix : ∀ᶠ t in nhds 0, wordArray W (γ t) a b = γ t s a b := by
    filter_upwards [hmem] with t ht
    obtain ⟨-, σ, hσ⟩ := ht
    have h : FreeGroup.lift (fun q => σ (ι (PresentedGroup.of q))) W =
        σ (ι (PresentedGroup.of s)) := by
      rw [← hWι]
      exact DFunLike.congr_fun (FreeGroup.ext_hom
        (FreeGroup.lift fun q => σ (ι (PresentedGroup.of q))) ((σ.comp ι).comp (surfaceClass g))
        fun q => by simp [surfaceClass, PresentedGroup.of]) W
    have h' := coe_lift_eq_wordArray (x := γ t) _ hσ W
    rw [h, ← hσ] at h'
    exact (congrFun (congrFun h' a) b).symm
  obtain ⟨h₁, D, hD, hD'⟩ := hasFDerivAt_letterProd (x := γ 0) (v := v) (Z := Z)
    (fun s a b => rfl) W.toWord a b
  have hl : FreeGroup.lift Z W =
      (W.toWord.map fun q => bif q.2 then Z q.1 else (Z q.1)⁻¹).prod := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := W)]
    exact FreeGroup.lift_mk
  have hchain : HasDerivAt (fun t => wordArray W (γ t) a b) (D v) 0 :=
    hD.comp_hasDerivAt (0 : ℂ) hγ
  rw [hl]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [h₁, fst_add, fst_inl, fst_inr, add_zero]
    exact hfix.self_of_nhds
  · simp only [← hD', snd_add, snd_inl, snd_inr, zero_add]
    exact (hchain.congr_of_eventuallyEq (hfix.mono fun t ht => ht.symm)).unique (hd s a b)

end FarTopology.SkeinFloer
