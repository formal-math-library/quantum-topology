import Canon.Lemmas.SatakeTheory.GroundLinear.SemifreeOverField
import Canon.SatakeTheory.ActionTuple

/-!
# Complexes of modules from complexes with an action

A complex of `k`-modules on which a `k`-algebra `A` acts by chain maps is the sum of the terms of
a complex of left `A`-modules.

## Main results

* `SatakeTheory.exists_total_iso`
-/

universe u

open CategoryTheory DirectSum DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The action of `k` on a complex of `k`-modules. -/
@[implicit_reducible] def groundModule (P : DGModule (groundAlgebra k).obj) : Module k P.carrier :=
  P.module

attribute [local instance] groundModule

/-- Multiplication by an element of `k`, as a map of complexes of `k`-modules. -/
noncomputable def groundScale (P : DGModule (groundAlgebra k).obj) (r : k) : P ⟶ P :=
  have hr : r ∈ groundDeg k 0 := by simp [groundDeg]
  dgModuleHom (DistribSMul.toAddMonoidHom P.carrier r) (fun s x => smul_comm r (show k from s) x)
    (fun {n x} hx => by
      have h := P.smul_mem (m := 0) hr hx
      rwa [zero_add] at h)
    fun x => by
      refine ((P.d_smul x hr).trans ?_).symm
      rw [Int.negOnePow_zero, Units.val_one, one_smul]
      exact (congrArg (· + _) (zero_smul k x)).trans (zero_add _)

/-- **A complex with an action of `A` comes from a complex of `A`-modules.** -/
theorem exists_total_iso (P : DGModule (groundAlgebra k).obj) (act : A → (P ⟶ P))
    (h₁ : act 1 = 𝟙 P) (hmul : ∀ b c, act (b * c) = act c ≫ act b)
    (hadd : ∀ b c, act (b + c) = act b + act c)
    (halg : ∀ (r : k) (x : P.carrier), (act (algebraMap k A r)).toLinearMap x = r • x) :
    ∃ (K : ChainComplex (ModuleCat.{u} A) ℤ) (e : total k K ≅ P), ∀ b (x : (total k K).carrier),
      e.hom.toLinearMap (ActionEntry.scalar b (.inr K) x) =
        (act b).toLinearMap (e.hom.toLinearMap x) := by
  have hzero : act 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  let _ : Module A P.carrier :=
    { smul := fun b x => (act b).toLinearMap x
      one_smul := fun x => congrArg (fun f : P ⟶ P => f.toLinearMap x) h₁
      mul_smul := fun b c x => congrArg (fun f : P ⟶ P => f.toLinearMap x) (hmul b c)
      smul_zero := fun b => map_zero (act b).toLinearMap
      smul_add := fun b x y => map_add (act b).toLinearMap x y
      add_smul := fun b c x => congrArg (fun f : P ⟶ P => f.toLinearMap x) (hadd b c)
      zero_smul := fun x => congrArg (fun f : P ⟶ P => f.toLinearMap x) hzero }
  let piece : ℤ → Submodule A P.carrier := fun n =>
    { (P.deg n) with smul_mem' := fun b _ hx => (act b).map_mem hx }
  let K : ChainComplex (ModuleCat.{u} A) ℤ :=
    { X := fun n => ModuleCat.of A (piece n)
      d := fun i j => if h : j + 1 = i then ModuleCat.ofHom
          { toFun := fun x => ⟨P.d x.1, by
              have := P.d_mem x.2
              rwa [show i - 1 = j by rw [← h, add_sub_cancel_right]] at this⟩
            map_add' := fun x y => Subtype.ext (map_add P.d x.1 y.1)
            map_smul' := fun b x => Subtype.ext ((act b).map_d x.1).symm } else 0
      shape := fun i j h => dif_neg h
      d_comp_d' := fun i j l hij hjl => by
        rw [dif_pos (show j + 1 = i from hij), dif_pos (show l + 1 = j from hjl)]
        exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (P.d_d x.1)) }
  have hd : ∀ n (x : K.X n), ((K.d n (n - 1)).hom x).1 = P.d x.1 := fun n x => by
    change (((dite (n - 1 + 1 = n) _ _ : K.X n ⟶ K.X (n - 1)).hom x : piece (n - 1)) :
      P.carrier) = _
    rw [dif_pos (sub_add_cancel n 1)]
    rfl
  let f : (⨁ n, K.X n) →+ P.carrier := DirectSum.coeAddMonoidHom P.deg
  have hf : ∀ n (x : K.X n), f (term K n x) = x.1 := fun n x =>
    DirectSum.coeAddMonoidHom_of P.deg n x
  have hlin : ∀ (b : A) (x : ⨁ n, K.X n), f (b • x) = (act b).toLinearMap (f x) := fun b x => by
    induction x using total_induction with
    | h₀ => rw [smul_zero, map_zero, map_zero]
    | h₁ n y =>
      exact (congrArg f ((term K n).map_smul b y).symm).trans
        ((hf n _).trans (congrArg (act b).toLinearMap (hf n y)).symm)
    | h₂ y z hy hz => rw [smul_add, map_add, map_add, map_add, hy, hz]
  have hdf : ∀ x : ⨁ n, K.X n, f (totalDifferential K x) = P.d (f x) := fun x => by
    induction x using total_induction with
    | h₀ => rw [map_zero, map_zero, map_zero]
    | h₁ n y =>
      exact (congrArg f (totalDifferential_term K n y)).trans
        ((hf _ _).trans ((hd n y).trans (congrArg P.d (hf n y)).symm))
    | h₂ y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  have hbij : Function.Bijective f := P.isInternal
  let e : total k K ≅ P := dgModuleIso
    (dgModuleHom (M := total k K) f
      (fun r x => (hlin (algebraMap k A r) x).trans (halg r (f x)))
      (by
        rintro n _ ⟨x, rfl⟩
        exact (hf n x).symm ▸ x.2)
      hdf)
    (Equiv.ofBijective f hbij).symm (Equiv.ofBijective f hbij).symm_apply_apply
    (Equiv.ofBijective f hbij).apply_symm_apply
    fun {n y} hy => ⟨⟨y, hy⟩, hbij.1 ((hf n ⟨y, hy⟩).trans
      ((Equiv.ofBijective f hbij).apply_symm_apply y).symm)⟩
  exact ⟨K, e, hlin⟩

end SatakeTheory
