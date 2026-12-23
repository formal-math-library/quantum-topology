/-
The R-matrix with one leg in the quantum group at a root of unity gives a loop family.
-/
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrix
import Canon.Lemmas.StatementNotions.TwistedTrace.LoopReflection

/-!
# The loop family of the R-matrix

The matrices of `R₂₁ R` with one leg in the quantum group are natural, `1` on the unit object and
have the fusion of the matrices of a loop.

## Main results

* `StatementNotions.GenusOne.finite_setOf_rho_mul_proj_ne_zero`: of the elements of a homogeneous
  family with finitely many members in each degree, finitely many act on an object.
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.isLoopFamily`: `R₂₁ R` is a loop family.
-/

open CategoryTheory MonoidalCategory TensorProduct
open QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.GenusOne

/-- A map that intertwines the terms of two sums intertwines the sums. -/
theorem endIntertwines_finsum {k U U' B ι : Type*} [CommRing k] [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] [Ring B] [Algebra k B] {F : U →ₗ[k] U'}
    {a : ι → Module.End k U} {a' : ι → Module.End k U'} (b : ι → B)
    (ha : {i | a i ≠ 0}.Finite) (ha' : {i | a' i ≠ 0}.Finite)
    (h : ∀ i, F ∘ₗ a i = a' i ∘ₗ F) :
    EndIntertwines F (∑ᶠ i, a i ⊗ₜ[k] b i) (∑ᶠ i, a' i ⊗ₜ[k] b i) := by
  have h1 : (fun i => a i ⊗ₜ[k] b i).HasFiniteSupport :=
    ha.subset fun i hi h0 => hi (by simp [h0])
  have h2 : (fun i => a' i ⊗ₜ[k] b i).HasFiniteSupport :=
    ha'.subset fun i hi h0 => hi (by simp [h0])
  unfold EndIntertwines
  rw [map_finsum _ h1, map_finsum _ h2]
  exact finsum_congr fun i => by rw [afterMap_tmul, beforeMap_tmul, h]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

section Degree

variable {ι : Type*} {deg : ι → I →₀ ℕ}
  {u : ι → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
  {X : I → ℕ → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
  (hu : ∀ ν, Submodule.span ℂ (u '' {n | deg n = ν}) = Submodule.span ℂ
    {a | ∃ w : List (I × ℕ), (w.map fun p => Finsupp.single p.1 p.2).sum = ν ∧
      (w.map fun p => X p.1 p.2).prod = a})
  {V : LusztigRep G ℂ q} {ε : ℤ}
  (hX : ∀ i r x, ∀ v ∈ V.weight x,
    V.ρ (RestrictedUq.ofRootLattice _ ℂ q (X i r)) v ∈ V.weight (x + ε • r • G.root i))

include hu hX

/-- The members of a homogeneous family move the weights by their degree. -/
theorem rho_mem_weight (n : ι) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.ρ (RestrictedUq.ofRootLattice _ ℂ q (u n)) v ∈
      V.weight (x + ε • Finsupp.linearCombination ℕ G.root (deg n)) := by
  let ψ : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q →ₗ[ℂ] V.V :=
    LinearMap.applyₗ (R := ℂ) v ∘ₗ
      (V.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q)).toLinearMap
  have h : u n ∈ Submodule.span ℂ (u '' {m | deg m = deg n}) := Submodule.subset_span ⟨n, rfl, rfl⟩
  rw [hu] at h
  refine (Submodule.span_le (p := (V.weight _).comap ψ)).2 ?_ h
  rintro _ ⟨w, hw, rfl⟩
  rw [← hw]
  clear hw h
  induction w with
  | nil => simpa [ψ] using hv
  | cons p w ih =>
    have h := hX p.1 p.2 _ _ ih
    simp only [List.map_cons, List.sum_cons, List.prod_cons, map_add,
      Finsupp.linearCombination_single, smul_add]
    rw [add_comm (ε • p.2 • G.root p.1), ← add_assoc]
    simpa [ψ] using h

/-- **Finitely many members of a homogeneous family act on an object.** -/
theorem finite_setOf_rho_mul_proj_ne_zero [Module.Finite ℂ V.V] (hε : ε ≠ 0)
    (hdeg : ∀ ν, {n | deg n = ν}.Finite) :
    {p : ι × Λ | V.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) * V.proj p.2 ≠ 0}.Finite := by
  classical
  obtain ⟨S, hS⟩ := V.exists_finset_weight
  have hbot : ∀ {z v}, v ∈ V.weight z → v ≠ 0 → z ∈ S := fun {z v} hv h0 => by
    by_contra hz
    refine h0 ?_
    rw [← LinearMap.id_apply (R := ℂ) v, ← V.sum_proj hS, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun x hx => V.proj_of_mem_of_ne hv fun e => hz (e ▸ hx)
  have hinj : Function.Injective fun ν : I →₀ ℕ => ε • Finsupp.linearCombination ℕ G.root ν :=
    (smul_right_injective Λ hε).comp (LinearIndependent.restrict_scalars (R := ℕ) (K := ℤ)
      (fun m n h => by simpa using h) G.linearCombination_root_injective)
  refine ((((S ×ˢ S).image fun p => p.2 - p.1).finite_toSet.preimage hinj.injOn).biUnion
    fun ν _ => hdeg ν).prod S.finite_toSet |>.subset fun p hp => ?_
  obtain ⟨v, hv⟩ : ∃ v, V.ρ (RestrictedUq.ofRootLattice _ ℂ q (u p.1)) (V.proj p.2 v) ≠ 0 := by
    by_contra! h
    exact hp (LinearMap.ext h)
  have h1 : p.2 ∈ S := hbot (V.proj_mem p.2 v) fun h0 => hv (by rw [h0, map_zero])
  have h2 := hbot (rho_mem_weight hu hX p.1 (V.proj_mem p.2 v)) hv
  refine ⟨Set.mem_biUnion (x := deg p.1) ?_ rfl, h1⟩
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p.2, _), Finset.mem_product.2 ⟨h1, h2⟩,
    add_sub_cancel_left _ _⟩)

end Degree

/-- The action of an element on a weight space commutes with the morphisms. -/
theorem comp_rho_mul_proj {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W)
    (a : RestrictedUq G.latticeDatum ℂ q) (x : Λ) :
    f.hom.1 ∘ₗ (V.obj.ρ a * V.obj.proj x) = (W.obj.ρ a * W.obj.proj x) ∘ₗ f.hom.1 := by
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, f.hom.2.1,
    LinearMap.comp_assoc, V.obj.comp_proj f.hom.2.2, LinearMap.comp_assoc]

namespace HalfRMatrix

variable (P : HalfRMatrix G q) {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W)

theorem endIntertwines_upperMatrix :
    EndIntertwines f.hom.1 (P.upperMatrix V) (P.upperMatrix W) :=
  have h (V : FreeLusztigRep G ℂ q) := finite_setOf_rho_mul_proj_ne_zero P.span_raise (V := V.obj)
    (ε := 1) (fun i r x v hv => by
      rw [RestrictedUq.ofRootLattice_E, one_smul]
      exact V.obj.E_mem i r x v hv) one_ne_zero P.finite_deg
  endIntertwines_finsum _ (h V) (h W) fun _ => comp_rho_mul_proj f _ _

theorem endIntertwines_lowerMatrix :
    EndIntertwines f.hom.1 (P.lowerMatrix V) (P.lowerMatrix W) :=
  have h (V : FreeLusztigRep G ℂ q) := finite_setOf_rho_mul_proj_ne_zero P.span_lower (V := V.obj)
    (ε := -1) (fun i r x v hv => by
      rw [RestrictedUq.ofRootLattice_F, neg_one_smul, ← sub_eq_add_neg]
      exact V.obj.F_mem i r x v hv) (neg_ne_zero.2 one_ne_zero) P.finite_deg
  endIntertwines_finsum _ (h V) (h W) fun _ => comp_rho_mul_proj f _ _

variable {P} in
/-- **`R₂₁ R` is a loop family.** -/
theorem IsRMatrix.isLoopFamily (hP : P.IsRMatrix) (D : RibbonDatum G ℂ q) :
    IsLoopFamily (rFamily D) P.matrix where
  natural f := (P.endIntertwines_upperMatrix f).mul (P.endIntertwines_lowerMatrix f)
  unit := by rw [matrix, hP.upper_unit, hP.lower_unit, one_mul]
  fusion V W := by
    let B := Uq.latticeSpecialization ℂ G.weightDatum q
    let κ : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) →ₐ[ℂ] Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
      ((TensorProduct.comm ℂ V.obj.V W.obj.V).symm.conjAlgEquiv ℂ).toAlgHom
    have hr : Slot.mat B κ (rightFactor W.obj.V (P.upperMatrix V)) =
        leftFactor W.obj.V (P.upperMatrix V) :=
      (Slot.mat_mat κ _ _).trans (congrArg (Slot.mat B · (P.upperMatrix V))
        (AlgHom.ext fun f => TensorProduct.ext' fun v w => rfl))
    have hl : Slot.mat B κ (leftFactor V.obj.V (P.upperMatrix W)) =
        rightFactor V.obj.V (P.upperMatrix W) :=
      (Slot.mat_mat κ _ _).trans (congrArg (Slot.mat B · (P.upperMatrix W))
        (AlgHom.ext fun f => TensorProduct.ext' fun v w => rfl))
    have h : Slot.sc B (rFamily D V W).1 * tensorValue P.upperMatrix V W =
        leftFactor W.obj.V (P.upperMatrix V) * rightFactor V.obj.V (P.upperMatrix W) *
          Slot.sc B (rFamily D V W).1 := by
      obtain ⟨c, hc⟩ := (isRMatrixFamily_rFamily D).exists_iso V W
      have h := P.endIntertwines_upperMatrix c.hom
      rw [hc] at h
      refine (TwistedTrace.sc_mul_eq_of_endIntertwines _ h).trans (congrArg (· * _) ?_)
      exact (congrArg (Slot.mat B κ) (hP.upper_tensor W V)).trans
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) hr hl))
    calc _ = Slot.sc B (rFamily D V W).1 * tensorValue P.upperMatrix V W *
          tensorValue P.lowerMatrix V W := (mul_assoc _ _ _).symm
      _ = leftFactor W.obj.V (P.upperMatrix V) * (leftFactor W.obj.V (P.lowerMatrix V) *
          Slot.sc B (rFamily D V W).1 * rightFactor V.obj.V (P.upperMatrix W)) *
            rightFactor V.obj.V (P.lowerMatrix W) := by
        rw [h, hP.lower_tensor, hP.exchange]
        simp only [mul_assoc]
      _ = _ := by
        rw [matrix, matrix, map_mul, map_mul]
        simp only [mul_assoc]

end HalfRMatrix

end StatementNotions.GenusOne

end
