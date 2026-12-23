import Canon.Lemmas.MainEquivalence.ParabolicComodules.Fractions

/-!
# Functions on the open cell of a parabolic subgroup

Let `P` be the attractor of a one-parameter group of a torus in an affine group, let `N` be the
opposite subgroup of points with limit `1`, and let `g` be a character of `P` that extends to a
function which cuts out the open cell `N P`.  The cell is dense.  The coaction on a
finite-dimensional representation of `P`, multiplied by a power of `g`, extends to the group as a
function that is invariant under `N`, and the extension commutes with right translations by `P`.

## Main results

* `MainEquivalence.cellHom`: the restriction of functions to the open cell.
* `MainEquivalence.IsCellFunction.cellHom_injective`: the cell is dense.
* `MainEquivalence.IsCellFunction.exists_lTensor_cellHom_eq`: the extension of the coaction.
* `MainEquivalence.IsCellFunction.mk_lTensor_comul_eq`: it is equivariant up to a power of `g`.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

section Cell

variable (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ ℤ)

/-- The restriction of functions on the group to the open cell `N P`. -/
def cellHom : H →ₐ[k] (H ⧸ unipotentIdeal (innerAction φ) (-l)) ⊗[k] ParabolicFunctions φ l :=
  (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ k _)).comp
    (Bialgebra.comulAlgHom k H)

variable {φ l} {d : H} {g : GroupLike k (ParabolicFunctions φ l)}

/-- The value of a function at a point of the open cell. -/
theorem pointHom_subgroupPoints_mul {R : Type u} [CommRing R] [Algebra k R]
    (u : Points k (H ⧸ unipotentIdeal (innerAction φ) (-l)) R)
    (p : Points k (ParabolicFunctions φ l) R) (a : H) :
    pointHom (subgroupPoints _ u * subgroupPoints _ p) a =
      Algebra.TensorProduct.lift (pointHom u) (pointHom p) (fun _ _ => Commute.all _ _)
        (cellHom φ l a) := by
  rw [pointHom_mul]
  change _ = Algebra.TensorProduct.lift (pointHom u) (pointHom p) (fun _ _ => Commute.all _ _)
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ k _)
      (Coalgebra.comul (R := k) a))
  generalize Coalgebra.comul (R := k) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rfl

/-- A function that is invariant under the opposite subgroup, on the open cell. -/
theorem cellHom_of_forall {a : H} (ha : ∀ {R : Type u} [CommRing R] [Algebra k R]
    {u p : Points k H R}, (∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0) →
      pointHom (u * p) a = pointHom p a) :
    cellHom φ l a = 1 ⊗ₜ[k] Ideal.Quotient.mk (attractorIdeal (innerAction φ) l) a := by
  let B := (H ⧸ unipotentIdeal (innerAction φ) (-l)) ⊗[k] ParabolicFunctions φ l
  let u : Points k (H ⧸ unipotentIdeal (innerAction φ) (-l)) B :=
    Points.ofAlgHom k _ Algebra.TensorProduct.includeLeft
  let p : Points k (ParabolicFunctions φ l) B :=
    Points.ofAlgHom k (H ⧸ attractorIdeal (innerAction φ) l) Algebra.TensorProduct.includeRight
  have h := pointHom_subgroupPoints_mul u p a
  rw [ha fun _ => subgroupPoints_vanish _ _] at h
  have h1 : Algebra.TensorProduct.lift (pointHom u) (pointHom p) (fun _ _ => Commute.all _ _) =
      AlgHom.id k B := Algebra.TensorProduct.lift_includeLeft_includeRight
  rw [h1] at h
  exact h.symm

/-- The open cell is dense. -/
theorem IsCellFunction.cellHom_injective [IsDomain H] (hd : IsCellFunction φ l d g) :
    Function.Injective (cellHom φ l) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have hd0 : d ≠ 0 := fun h => g.2.ne_zero (hd.mk_eq.symm.trans (h ▸ map_zero _))
  let L := Localization.Away d
  let x : Points k H L := pointsMap k H (IsScalarTower.toAlgHom k H L) (universalPoint k H)
  obtain ⟨u, q, hu, hq, huq⟩ := hd.exists_mul_eq (p := x)
    (IsLocalization.Away.algebraMap_isUnit d)
  obtain ⟨u, rfl⟩ := exists_subgroupPoints_eq _ hu
  obtain ⟨q, rfl⟩ := exists_subgroupPoints_eq _ hq
  have h := pointHom_subgroupPoints_mul u q a
  rw [huq, ha, map_zero] at h
  exact IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hd0)
    (h.trans (map_zero _).symm)

/-- Every function on the attractor, multiplied by a high power of `g`, extends to a function on
the group that is invariant under the opposite subgroup. -/
theorem IsCellFunction.eventually_cellHom_eq (hd : IsCellFunction φ l d g)
    (f : ParabolicFunctions φ l) :
    ∀ᶠ b : ℕ in Filter.atTop, ∃ h, cellHom φ l h = 1 ⊗ₜ[k] (g ^ b * f) := by
  obtain ⟨b₀, h, hh, hinv⟩ := hd.exists_mk_eq f
  filter_upwards [Filter.eventually_ge_atTop b₀] with b hb
  refine ⟨d ^ (b - b₀) * h, ?_⟩
  rw [map_mul, map_pow, cellHom_of_forall hd.pointHom_mul, cellHom_of_forall hinv, hd.mk_eq, hh,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]

/-- The restriction to the open cell is compatible with right translations by the attractor. -/
theorem map_cellHom_mk_comul (a : H) :
    TensorProduct.map (cellHom φ l).toLinearMap
        (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap
        (Coalgebra.comul (R := k) a) =
      (TensorProduct.assoc k _ _ _).symm
        ((Coalgebra.comul (R := k)).lTensor _ (cellHom φ l a)) := by
  let p := (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap
  let q := (Ideal.Quotient.mkₐ k (unipotentIdeal (innerAction φ) (-l))).toLinearMap
  have hp : Coalgebra.comul (R := k) ∘ₗ p = TensorProduct.map p p ∘ₗ Coalgebra.comul :=
    (CoalgHomClass.map_comp_comul (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction φ) l))).symm
  have h : (cellHom φ l).toLinearMap = TensorProduct.map q p ∘ₗ Coalgebra.comul := rfl
  have h1 : (Coalgebra.comul (R := k)).lTensor _ (cellHom φ l a) =
      TensorProduct.map q (TensorProduct.map p p)
        ((Coalgebra.comul (R := k)).lTensor _ (Coalgebra.comul (R := k) a)) := by
    change (Coalgebra.comul (R := k)).lTensor _ (TensorProduct.map q p _) = _
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map, hp, ← LinearMap.map_comp_lTensor,
      LinearMap.comp_apply]
    rfl
  rw [h1, ← TensorProduct.map_map_assoc_symm, Coalgebra.coassoc_symm_apply, h,
    ← LinearMap.map_comp_rTensor, LinearMap.comp_apply]

end Cell

section Lift

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} {l : X →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions φ l)}

/-- A function on the attractor, multiplied by `g ^ b`, as a function on the open cell. -/
def extendCell (g : GroupLike k (ParabolicFunctions φ l)) (b : ℕ) : ParabolicFunctions φ l →ₗ[k]
    (H ⧸ unipotentIdeal (innerAction φ) (-l)) ⊗[k] ParabolicFunctions φ l :=
  TensorProduct.mk k _ _ 1 ∘ₗ LinearMap.mulLeft k (g ^ b : ParabolicFunctions φ l)

/-- The coaction on a finite-dimensional representation of the attractor, multiplied by a power of
`g`, extends to the group. -/
theorem IsCellFunction.exists_lTensor_cellHom_eq (hd : IsCellFunction φ l d g)
    (N : Comod.{u, u, u} k (ParabolicFunctions φ l)) [Module.Finite k N] :
    ∃ (b : ℕ) (J : N →ₗ[k] N ⊗[k] H), (cellHom φ l).toLinearMap.lTensor N ∘ₗ J =
      (extendCell g b).lTensor N ∘ₗ N.coact := by
  have hev : ∀ t : N ⊗[k] ParabolicFunctions φ l, ∀ᶠ b : ℕ in Filter.atTop,
      ∃ s, (cellHom φ l).toLinearMap.lTensor N s = (extendCell g b).lTensor N t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact .of_forall fun b => ⟨0, by simp⟩
    | add x y hx hy =>
      filter_upwards [hx, hy] with b ⟨s, hs⟩ ⟨t, ht⟩
      exact ⟨s + t, by rw [map_add, map_add, hs, ht]⟩
    | tmul n a =>
      filter_upwards [hd.eventually_cellHom_eq a] with b ⟨h, hh⟩
      exact ⟨n ⊗ₜ h, congrArg (n ⊗ₜ[k] ·) hh⟩
  let e := Module.finBasis k N
  obtain ⟨b, hb⟩ := (Filter.eventually_all.2 fun i => hev (N.coact (e i))).exists
  choose J hJ using hb
  exact ⟨b, e.constr k J, e.ext fun i => by simp [hJ]⟩

/-- Right translations of the functions on the open cell that extend functions on the attractor. -/
theorem assoc_symm_comul_extendCell (b : ℕ) (a : ParabolicFunctions φ l) :
    (TensorProduct.assoc k _ _ _).symm ((Coalgebra.comul (R := k)).lTensor _ (extendCell g b a)) =
      TensorProduct.map (extendCell g b)
        (LinearMap.mulLeft k (g ^ b : ParabolicFunctions φ l)) (Coalgebra.comul (R := k) a) := by
  have h : ∀ z : ParabolicFunctions φ l ⊗[k] ParabolicFunctions φ l,
      (TensorProduct.assoc k _ _ _).symm ((1 : H ⧸ unipotentIdeal (innerAction φ) (-l)) ⊗ₜ[k]
        (((g ^ b : ParabolicFunctions φ l) ⊗ₜ[k] (g ^ b : ParabolicFunctions φ l)) * z)) =
      TensorProduct.map (extendCell g b)
        (LinearMap.mulLeft k (g ^ b : ParabolicFunctions φ l)) z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, TensorProduct.tmul_add, map_add, hx, hy, map_add]
    | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul]; rfl
  rw [← h]
  change (TensorProduct.assoc k _ _ _).symm (1 ⊗ₜ[k] Coalgebra.comul (R := k) (_ * a)) = _
  rw [Bialgebra.comul_mul, (g.2.pow (n := b)).comul_eq_tmul_self]

/-- The extended coaction is a map of representations of the attractor, up to the power of `g`. -/
theorem IsCellFunction.mk_lTensor_comul_eq [IsDomain H] (hd : IsCellFunction φ l d g)
    {N : Comod.{u, u, u} k (ParabolicFunctions φ l)} {b : ℕ} {J : N →ₗ[k] N ⊗[k] H}
    (hJ : (cellHom φ l).toLinearMap.lTensor N ∘ₗ J = (extendCell g b).lTensor N ∘ₗ N.coact)
    (n : N) :
    (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap.lTensor (N ⊗[k] H)
        ((TensorProduct.assoc k N H H).symm ((Coalgebra.comul (R := k)).lTensor N (J n))) =
      TensorProduct.map J (LinearMap.mulLeft k (g ^ b : ParabolicFunctions φ l)) (N.coact n) := by
  refine Module.Flat.rTensor_preserves_injective_linearMap (M := ParabolicFunctions φ l)
    ((cellHom φ l).toLinearMap.lTensor N)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := N) _ hd.cellHom_injective) ?_
  let P := (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction φ) l)).toLinearMap
  let M := LinearMap.mulLeft k (g ^ b : ParabolicFunctions φ l)
  let Ψ := (TensorProduct.assoc k N _ _).symm.toLinearMap ∘ₗ
    ((TensorProduct.assoc k (H ⧸ unipotentIdeal (innerAction φ) (-l)) (ParabolicFunctions φ l)
      (ParabolicFunctions φ l)).symm.toLinearMap ∘ₗ (Coalgebra.comul (R := k)).lTensor _).lTensor N
  have key₁ : ∀ s : N ⊗[k] H, ((cellHom φ l).toLinearMap.lTensor N).rTensor _
      (P.lTensor (N ⊗[k] H) ((TensorProduct.assoc k N H H).symm
        ((Coalgebra.comul (R := k)).lTensor N s))) =
      Ψ ((cellHom φ l).toLinearMap.lTensor N s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a =>
      rw [← LinearMap.comp_apply (LinearMap.rTensor _ _), LinearMap.rTensor_comp_lTensor]
      refine (TensorProduct.map_map_assoc_symm _ _ _ _).trans ?_
      exact congrArg (fun z => (TensorProduct.assoc k N _ _).symm (x ⊗ₜ[k] z))
        (map_cellHom_mk_comul a)
  have key₂ : ∀ t : N ⊗[k] ParabolicFunctions φ l, Ψ ((extendCell g b).lTensor N t) =
      TensorProduct.map ((extendCell g b).lTensor N) M ((TensorProduct.assoc k N _ _).symm
        ((Coalgebra.comul (R := k)).lTensor N t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a =>
      refine Eq.trans ?_ (TensorProduct.map_map_assoc_symm _ _ _ _).symm
      exact congrArg (fun z => (TensorProduct.assoc k N _ _).symm (x ⊗ₜ[k] z))
        (assoc_symm_comul_extendCell b a)
  refine (key₁ _).trans ((congrArg Ψ (LinearMap.congr_fun hJ n)).trans ((key₂ _).trans ?_))
  rw [← N.coassoc_apply, LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply,
    LinearMap.map_comp_rTensor, ← hJ, ← LinearMap.comp_apply (LinearMap.rTensor _ _),
    LinearMap.rTensor_comp_map]

end Lift

end MainEquivalence
