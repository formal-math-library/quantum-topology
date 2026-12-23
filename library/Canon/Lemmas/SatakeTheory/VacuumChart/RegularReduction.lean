import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Shear
import Canon.Lemmas.SatakeTheory.Parabolic.Levi
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightFunctions

/-!
# Reductions to a maximal torus with given degrees

Two reductions of a torsor to a maximal torus that preserve the degrees for a regular cocharacter
are compared by a point of the group that commutes with the cocharacter. The centraliser of the
cocharacter is the torus, so the reductions have the same image.

## Main definitions

* `SatakeTheory.CoarseFunctor.HasDegree`: functions of a degree on a torsor of a torus.

## Main results

* `LanglandsSpectral.HomAlong.surjective`: reductions to closed subgroups are closed immersions.
* `SatakeTheory.CoarseFunctor.ker_le_ker_of_hasDegree`: **reductions with the same degrees have the
  same image**.
-/

noncomputable section

open TensorProduct RightComodule Coalgebra WithConv
open HopfAlgebra (AffineTorsor)

universe u

namespace LanglandsSpectral.HomAlong

variable {k H H' B B' R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing R]
  [Algebra k R] {π : H →ₐc[k] H'} {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B}
  {U : AffineTorsor k H' B'}

/-- Maps along a map of groups commute with the action of points of the second group. -/
theorem act_comp (r : HomAlong π ψ T U) (x : U →ₐ[k] R) (g : WithConv (H' →ₐ[k] R)) :
    (U.isAlgebraCoaction.act x g).comp r.toAlgHom =
      T.isAlgebraCoaction.act (x.comp r.toAlgHom) (toConv (g.ofConv.comp (π : H →ₐ[k] H'))) := by
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, IsAlgebraCoaction.act_apply, IsAlgebraCoaction.act_apply, r.coact_apply]
  induction T.coaction.coact a with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a h => simp

/-- A reduction to a closed subgroup is a closed immersion. -/
theorem surjective {U : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T U)
    (hπ : Function.Surjective π) : Function.Surjective r.toAlgHom := by
  have := U.isTorsor.faithfullyFlat
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective (R := B) (M := U.A)
    r.toBaseAlgHom.toLinearMap).1 fun z ↦ ?_
  obtain ⟨y, hy⟩ := Algebra.TensorProduct.map_surjective (AlgHom.id k U.A) (π : H →ₐ[k] H')
    Function.surjective_id hπ (U.isAlgebraCoaction.relShear U.isTorsor.isInvariantOver z)
  obtain ⟨y, rfl⟩ := r.bijective_relShearHom.2 y
  refine ⟨y, U.isTorsor.bijective_relShear.1 (Eq.trans ?_ hy)⟩
  clear hy
  induction y with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul u a =>
    rw [relShearHom_tmul, map_mul, LinearMap.lTensor_tmul, IsAlgebraCoaction.relShear_tmul,
      shearHom_apply]
    refine congrArg₂ (· * ·) (by simp) ((r.coact_apply a).trans ?_)
    induction T.coaction.coact a with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a h => simp

end LanglandsSpectral.HomAlong

namespace SatakeTheory.CoarseFunctor

open LanglandsSpectral (HomAlong)
open Parabolic (fixedIdeal innerAction cocharacterPoint orbit forall_fixedIdeal_iff)
open HopfAlgebra (Points pointsMap torusPoint)
open PositiveGradedBialgebra (pointHom)

variable {k H Λ B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B]

/-- A function has degree `n` for a cocharacter `l` if its parts of other degrees are zero. -/
def HasDegree (U : AffineTorsor k (AddMonoidAlgebra k Λ) B) (l : Λ →+ ℤ) (n : ℤ) (u : U) : Prop :=
  ∀ ω, l ω ≠ n → weightPart U.coaction ω u = 0

/-- A cocharacter scales the functions of a degree. -/
theorem HasDegree.act_cocharacterPoint {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} {l : Λ →+ ℤ}
    {n : ℤ} {u : U} (hu : HasDegree U l n u) {R : Type u} [CommRing R] [Algebra k R]
    (x : U →ₐ[k] LaurentPolynomial R) :
    U.isAlgebraCoaction.act x (toConv (AddMonoidAlgebra.lift k _ Λ (cocharacterPoint l R))) u =
      LaurentPolynomial.T n * x u := by
  obtain ⟨s, hs⟩ := exists_sum_weightPart U.coaction u
  rw [← hs s subset_rfl, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : l ω = n
  · rw [IsAlgebraCoaction.act_apply, coact_weightPart, Algebra.TensorProduct.lift_tmul, mul_comm,
      ← hω]
    simp [cocharacterPoint]
  · rw [hu ω hω, map_zero, map_zero, mul_zero]

/-- Functions of a weight on a torus have the degree of the weight. -/
theorem hasDegree_of_mem_torusWeight {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (l : Λ →+ ℤ)
    {χ : Λ} {u : U} (hu : u ∈ torusWeight U χ) : HasDegree U l (l χ) u := fun ω hω ↦ by
  refine (reynolds_apply _ _ _).trans ?_
  rw [show U.coaction.coact u = _ from hu, LinearMap.lTensor_tmul, characterCoefficient_single,
    if_neg fun h ↦ hω (congrArg l h.symm), tmul_zero, map_zero]

variable {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : AffineTorsor k H B}
  {U V : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong π (AlgHom.id k B) T U)

/-- A reduction preserves weights. -/
theorem toAlgHom_mem_torusWeight {χ : Λ} {x : T} (hx : x ∈ weightFunctions r χ) :
    r.toAlgHom x ∈ torusWeight U χ := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul, r.map_algebraMap, ← Algebra.smul_def]
    exact Submodule.smul_mem _ a hx
  | mem x hx =>
    obtain ⟨n, c, v, i, -, hv, rfl⟩ := hx
    exact hv i

/-- The functions of a weight are stable under the group. -/
theorem act_apply_of_mem_weightFunctions {R : Type u} [CommRing R] [Algebra k R] {x y : T →ₐ[k] R}
    (hb : ∀ b, x (algebraMap B T b) = y (algebraMap B T b)) {χ : Λ} {s : R}
    (hs : ∀ a ∈ weightFunctions r χ, x a = s * y a) (g : WithConv (H →ₐ[k] R)) {a : T}
    (ha : a ∈ weightFunctions r χ) :
    T.isAlgebraCoaction.act x g a = s * T.isAlgebraCoaction.act y g a := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | smul b a _ ha =>
    rw [Algebra.smul_def, map_mul, map_mul, ha, T.isAlgebraCoaction.act_algebraMap
      T.isTorsor.isInvariantOver, T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver,
      hb, mul_left_comm]
  | mem a ha =>
    obtain ⟨n, c, v, j, hc, hv, rfl⟩ := ha
    rw [IsAlgebraCoaction.act_apply, IsAlgebraCoaction.act_apply,
      (IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 j, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
      hs _ (Submodule.subset_span ⟨n, c, v, i, hc, hv, rfl⟩), mul_assoc]

/-- The point that compares two reductions with the same degrees for a cocharacter is fixed by the
cocharacter. -/
theorem eq_zero_of_mem_fixedIdeal {l : Λ →+ ℤ} (f : HomAlong π (AlgHom.id k B) T V)
    (hf : ∀ χ, ∀ x ∈ weightFunctions r χ, HasDegree V l (l χ) (f.toAlgHom x)) {S : Type u}
    [CommRing S] [Algebra k S] {x : U →ₐ[k] S} {y : V →ₐ[k] S} {g : WithConv (H →ₐ[k] S)}
    (hg : T.isAlgebraCoaction.act (x.comp r.toAlgHom) g = y.comp f.toAlgHom) {a : H}
    (ha : a ∈ fixedIdeal (innerAction π) l) : g.ofConv a = 0 := by
  let L := LaurentPolynomial S
  let C : S →ₐ[k] L := IsScalarTower.toAlgHom k S L
  let t : AddMonoidAlgebra k Λ →ₐ[k] L := AddMonoidAlgebra.lift k L Λ (cocharacterPoint l S)
  let t' : WithConv (H →ₐ[k] L) := toConv (t.comp (π : H →ₐ[k] AddMonoidAlgebra k Λ))
  let g' : WithConv (H →ₐ[k] L) := toConv (C.comp g.ofConv)
  have hg' : T.isAlgebraCoaction.act ((C.comp x).comp r.toAlgHom) g' =
      (C.comp y).comp f.toAlgHom := by
    rw [AlgHom.comp_assoc, ← T.isAlgebraCoaction.comp_act, hg, AlgHom.comp_assoc]
  have hb (z : WithConv (H →ₐ[k] L)) (b : B) := T.isAlgebraCoaction.act_algebraMap
    T.isTorsor.isInvariantOver ((C.comp x).comp r.toAlgHom) z b
  have hcomm : t' * g' = g' * t' := by
    refine (T.isTorsor.existsUnique_act_eq ((C.comp x).comp r.toAlgHom) _
      fun b ↦ (hb (g' * t') b).symm).unique ?_ rfl
    rw [← T.isAlgebraCoaction.act_act, ← T.isAlgebraCoaction.act_act, hg']
    refine algHom_ext_of_weightFunctions r fun χ a ha ↦ ?_
    have h₁ := act_apply_of_mem_weightFunctions r
      (x := T.isAlgebraCoaction.act ((C.comp x).comp r.toAlgHom) t')
      (y := (C.comp x).comp r.toAlgHom) (s := LaurentPolynomial.T (l χ))
      (hb t') (fun a ha ↦ (DFunLike.congr_fun (r.act_comp (C.comp x) (toConv t)) a).symm.trans
        ((hasDegree_of_mem_torusWeight l (toAlgHom_mem_torusWeight r ha)).act_cocharacterPoint _))
      g' ha
    have h₂ := DFunLike.congr_fun (f.act_comp (C.comp y) (toConv t)) a
    rw [h₁, hg', ← h₂, AlgHom.comp_apply, AlgHom.comp_apply]
    exact ((hf χ a ha).act_cocharacterPoint (C.comp y)).symm
  refine (forall_fixedIdeal_iff (innerAction π) l (Points.ofAlgHom k H g.ofConv)).2
    (fun a ↦ ?_) a ha
  have h : orbit (innerAction π) l (Points.ofAlgHom k H g.ofConv) =
      pointsMap k H C (Points.ofAlgHom k H g.ofConv) :=
    mul_inv_eq_iff_eq_mul.2 (Units.ext hcomm)
  rw [h]
  rfl

/-- **Reductions to a maximal torus with the same degrees for a regular cocharacter have the same
image.** -/
theorem ker_le_ker_of_hasDegree (hπ : Function.Surjective π) {l : Λ →+ ℤ}
    (hl : RingHom.ker (π : H →ₐ[k] AddMonoidAlgebra k Λ) ≤ fixedIdeal (innerAction π) l)
    (f : HomAlong π (AlgHom.id k B) T V)
    (hf : ∀ χ, ∀ x ∈ weightFunctions r χ, HasDegree V l (l χ) (f.toAlgHom x)) :
    RingHom.ker r.toAlgHom ≤ RingHom.ker f.toAlgHom := by
  have := U.isTorsor.faithfullyFlat
  have := V.isTorsor.faithfullyFlat
  let x : U →ₐ[k] U ⊗[B] V := (Algebra.TensorProduct.includeLeft (S := B)).restrictScalars k
  let y : V →ₐ[k] U ⊗[B] V :=
    (Algebra.TensorProduct.includeRight (R := B) (A := U)).restrictScalars k
  have hxy (b) : (x.comp r.toAlgHom) (algebraMap B T b) =
      (y.comp f.toAlgHom) (algebraMap B T b) := by
    simp [x, y, r.map_algebraMap, f.map_algebraMap, Algebra.TensorProduct.algebraMap_apply]
  obtain ⟨g, hg, -⟩ := T.isTorsor.existsUnique_act_eq _ _ hxy
  have hker : RingHom.ker (π : H →ₐ[k] AddMonoidAlgebra k Λ).toRingHom ≤
      RingHom.ker g.ofConv.toRingHom := fun a ha ↦ eq_zero_of_mem_fixedIdeal r f hf hg (hl ha)
  let g₀ := AlgHom.liftOfSurjective (π : H →ₐ[k] AddMonoidAlgebra k Λ) hπ g.ofConv hker
  have hg₀ : g = toConv (g₀.comp (π : H →ₐ[k] AddMonoidAlgebra k Λ)) :=
    ofConv_injective (AlgHom.ext fun a ↦ (AlgHom.liftOfSurjective_apply _ hπ _ hker a).symm)
  intro a ha
  refine Algebra.TensorProduct.includeRight_injective (R := B) (A := U) (B := V)
    (FaithfulSMul.algebraMap_injective B U) ?_
  refine (DFunLike.congr_fun hg a).symm.trans ?_
  rw [hg₀]
  refine (DFunLike.congr_fun (r.act_comp x (toConv g₀)) a).symm.trans ?_
  rw [AlgHom.comp_apply, show r.toAlgHom a = 0 from ha, map_zero, map_zero]

end SatakeTheory.CoarseFunctor
