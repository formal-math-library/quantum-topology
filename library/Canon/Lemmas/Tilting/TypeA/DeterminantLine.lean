/-
The determinant line in the tensor power of a representation of quantum type A.
-/
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Braid.SortBraid
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.QuantumGroup.RestrictedSmall
import Canon.Lemmas.Tilting.General.Weights
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.Tilting.TypeA.InvariantLine
import Canon.Lemmas.Tilting.TypeA.WordPower
import Canon.Lemmas.VerlindeSL.SignEltSum

/-!
# The determinant line

Let `P` be a class of representations of a restricted quantum group that is closed under tensor
products, `J` a tensor ideal of it and `Y` an object of the quotient by `J` with a basis `e` of
`n + 1` weight vectors whose weights add up to zero.  Suppose that the braiding of `Y` with
itself is the class of a homomorphism that acts as the braiding of the defining representation
of type `A` at parameters `x` and `q`, and that the order of `q ^ 2` is larger than `n + 1`.

* `QuantumGroup.TypeAVector.antisymmetriser_eq`: the quantum antisymmetriser of a tensor power
  of `Y` is the class of the action of the sign element of the Hecke algebra.
* `QuantumGroup.TypeAVector.exists_determinant`: the quantum antisymmetriser of the power
  `n + 1` splits off the unit object, and every braid generator acts on it as `-x q⁻¹`.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct Garside.Perm

open HeckeAlgebraB.TensorRep (bas op)

noncomputable section

namespace QuantumGroup.TypeAVector

section Antisymmetriser

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Bialgebra k A]
  {P : ObjectProperty (Hopf.FDRep k A)} [P.IsMonoidal] {J : TensorIdeal k P.FullSubcategory}
  [BraidedCategory (CategoryTheory.Quotient J.homRel)] {Y : CategoryTheory.Quotient J.homRel}
  {n : ℕ} {e : Module.Basis (Fin (n + 1)) k Y.as.obj.V} {b : Y.as ⊗ Y.as ⟶ Y.as ⊗ Y.as}
  {x q : kˣ}

/-- The quantum antisymmetriser of a tensor power is the action of the sign element. -/
theorem antisymmetriser_eq (hb : b.hom.1 = vectorBraiding e x q)
    (hβ : J.proj.map b = (β_ Y Y).hom) {m : ℕ} (h1 : 1 + (q : k) ^ 2 ≠ 0)
    (hm : m + 1 < orderOf (q ^ 2)) :
    Homfly.antisymmetriser x q Y (m + 1) = powerHom x.ne_zero hb m (FRT.signElt q (m + 1)) := by
  let a : k := (x : k) * (↑q⁻¹ : k)
  let Φ := powerHom x.ne_zero hb m
  have hσ : ∀ i : Fin m, Homfly.braidEnd Y (m + 1) (Braid.BraidGroup.σ (n := m + 1) i) =
      a • Φ (FRT.genSq q i) := by
    intro i
    change (BraidRep.rep Y (m + 1) (Braid.BraidGroup.σ (n := m + 1) i)).hom = _
    rw [BraidRep.rep_σ]
    exact (smul_powerHom_T x.ne_zero hb hβ i).symm
  have hπ : ∀ π : Equiv.Perm (Fin (m + 1)),
      Homfly.braidEnd Y (m + 1) (Hecke.positivePermBraid π) =
        a ^ invCount π • Φ (permBraid (FRT.genSq q) π) := by
    intro π
    obtain ⟨w, rfl, hw⟩ := exists_isReduced π
    have h : Hecke.positivePermBraid (wordPerm w) =
        (w.map fun i : Fin m => Braid.BraidGroup.σ (n := m + 1) i).prod :=
      permBraid_wordPerm (Braid.braidRel_σ m) hw
    rw [h, permBraid_wordPerm (FRT.braidRel_genSq q) hw,
      show invCount (wordPerm w) = w.length from hw, map_list_prod, map_list_prod, List.map_map,
      List.map_map, ← List.prod_map_smul_const]
    exact congrArg List.prod (List.map_congr_left fun i _ => hσ i)
  have hsum : Homfly.braidSumEnd k Y (m + 1) (∑ π : Equiv.Perm (Fin (m + 1)),
      MonoidAlgebra.single (Hecke.positivePermBraid π) ((-(↑(x * q)⁻¹ : k)) ^ invCount π)) =
      Φ (∑ π : Equiv.Perm (Fin (m + 1)),
        (-(↑(q ^ 2)⁻¹ : k)) ^ invCount π • permBraid (FRT.genSq q) π) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hb' : Homfly.braidSumEnd k Y (m + 1) (MonoidAlgebra.single (Hecke.positivePermBraid π)
        ((-(↑(x * q)⁻¹ : k)) ^ invCount π)) = (-(↑(x * q)⁻¹ : k)) ^ invCount π •
          Homfly.braidEnd Y (m + 1) (Hecke.positivePermBraid π) :=
      MonoidAlgebra.lift_single _ _ _
    rw [hb', hπ, smul_smul, map_smul, ← mul_pow]
    congr 2
    simp only [a, Units.val_inv_eq_inv_val, Units.val_mul, Units.val_pow_eq_pow_val]
    have := x.ne_zero
    have := q.ne_zero
    field_simp
  rw [FRT.signElt_eq_smul_permSum q hm h1, map_smul, Homfly.antisymmetriser]
  exact congrArg (_ • ·) hsum

end Antisymmetriser

section Line

/-- If a conjugate of `T` is a multiple of `G` and `T` negates a vector, then `G` scales its
image. -/
theorem apply_eq_smul_of_conj_eq {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {φ : V ≃ₗ[R] W} {T : Module.End R V} {G : Module.End R W}
    {r r' : R} (h : φ.conj T = r • G) {v : V} (hv : T v = -v) (hr : r' * r = 1) :
    G (φ v) = (-r') • φ v := by
  have h' := LinearMap.congr_fun h (φ v)
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hv, map_neg,
    LinearMap.smul_apply] at h'
  rw [← one_smul R (G (φ v)), ← hr, mul_smul, ← h', smul_neg, neg_smul]

variable {I : Type v} {C : CartanDatum I} {k : Type u} [Field k] {ζ : kˣ}

/-- An idempotent homomorphism onto a line of weight zero factors through the trivial
representation. -/
theorem exists_unit_factorisation [Algebra ℚ k]
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (A : M ⟶ M) {ω : M.V}
    {f : M.V →ₗ[k] k} (hA : ∀ v, A.1 v = f v • ω) (hfω : f ω = 1)
    (hwt : ω ∈ RestrictedUq.weightSpace M.ρ 0) :
    ∃ (ν₀ : 𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) ⟶ M)
      (ν₁ : M ⟶ 𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))),
      ν₁ ≫ ν₀ = A ∧ ν₀ ≫ ν₁ = 𝟙 _ ∧
        ∀ g : M ⟶ M, ∀ c : k, g.1 ω = c • ω → ν₀ ≫ g = c • ν₀ := by
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hfω
  have hcomm : ∀ a v, A.1 (M.ρ a v) = M.ρ a (A.1 v) := fun a v => LinearMap.congr_fun (A.2 a) v
  have hinv := rep_eq_counit_smul hwt fun a => ⟨f (M.ρ a ω), by
    rw [← hA, hcomm, hA, hfω, one_smul]⟩
  have hin : Hopf.IsRepHom (Hopf.trivialRep k _) M.ρ (LinearMap.id.smulRight ω) := fun a => by
    ext
    simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      Hopf.trivialRep_apply, mul_one, one_smul]
    exact (hinv a).symm
  have hout : Hopf.IsRepHom M.ρ (Hopf.trivialRep k _) f := fun a => by
    ext v
    refine smul_left_injective k hω0 ?_
    simp only [LinearMap.comp_apply, Hopf.trivialRep_apply]
    rw [← hA, hcomm, hA, map_smul, hinv, smul_smul, mul_comm]
  refine ⟨⟨_, hin⟩, ⟨f, hout⟩, Hopf.FDRep.hom_ext (LinearMap.ext fun v => (hA v).symm),
    Hopf.FDRep.hom_ext (LinearMap.ext_ring ?_), fun g c hg => Hopf.FDRep.hom_ext
    (LinearMap.ext_ring ?_)⟩
  · show f ((1 : k) • ω) = 1
    rw [one_smul, hfω]
  · show g.1 ((1 : k) • ω) = c • (1 : k) • ω
    rw [one_smul, hg]

end Line

variable {I : Type v} {C : CartanDatum I} {k : Type u} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))}
  [P.IsMonoidal] {J : TensorIdeal k P.FullSubcategory}
  {Y : CategoryTheory.Quotient J.homRel} {n : ℕ}
  {e : Module.Basis (Fin (n + 1)) k Y.as.obj.V} {b : Y.as ⊗ Y.as ⟶ Y.as ⊗ Y.as}
  {x q : kˣ} {wt : Fin (n + 1) → I → ℤ}

/-- A word has the sum of the weights of its letters. -/
theorem wordBasis_mem_weightSpace
    (he : ∀ a, e a ∈ RestrictedUq.weightSpace Y.as.obj.ρ (wt a)) :
    ∀ (m : ℕ) (w : Fin m → Fin (n + 1)), wordBasis Y e m w ∈
      RestrictedUq.weightSpace (BraidRep.tensorPow Y m).as.obj.ρ (∑ i, wt (w i))
  | 0, w => by
    rw [Fin.sum_univ_zero]
    exact (Tilting.weightSpace_trivialRep_zero C k ζ).ge Submodule.mem_top
  | m + 1, w => by
    obtain ⟨a, w, rfl⟩ : ∃ a w', w = Fin.cons a w' := ⟨_, _, (Fin.cons_self_tail w).symm⟩
    rw [wordBasis_cons, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact RestrictedUq.tmul_mem_weightSpace (he a) (wordBasis_mem_weightSpace he m w)

/-- When the weights of the letters add up to zero, the sign vector has weight zero. -/
theorem wordEquiv_signVec_mem_weightSpace
    (he : ∀ a, e a ∈ RestrictedUq.weightSpace Y.as.obj.ρ (wt a)) (hsum : ∑ a, wt a = 0) :
    wordEquiv e (n + 1) (FRT.signVec q (n + 1)) ∈
      RestrictedUq.weightSpace (BraidRep.tensorPow Y (n + 1)).as.obj.ρ 0 := by
  rw [FRT.signVec_eq_sum, map_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [map_smul, wordEquiv_bas]
  by_cases hw : Function.Injective w
  · refine Submodule.smul_mem _ _ ?_
    have h := wordBasis_mem_weightSpace he (n + 1) w
    rwa [Function.Bijective.sum_comp (Finite.injective_iff_bijective.1 hw) wt, hsum] at h
  · rw [FRT.signCoeff_of_not_injective q hw, zero_smul]
    exact Submodule.zero_mem _

/-- The action of the sign element in the coordinates of the tensor power. -/
theorem powerLift_signElt_apply (hb : b.hom.1 = vectorBraiding e x q)
    (v : (BraidRep.tensorPow Y (n + 1)).as.obj.V) :
    (powerLift x.ne_zero hb n (FRT.signElt q (n + 1))).hom.1 v =
      (FRT.signFn q (n + 1) ((wordEquiv e (n + 1)).symm v) /
          FRT.signFn q (n + 1) (FRT.signVec q (n + 1))) •
        wordEquiv e (n + 1) (FRT.signVec q (n + 1)) := by
  change (wordEquiv e (n + 1)).conj (OqSL.wordRep q (n + 1) (n + 1) _) v = _
  rw [LinearEquiv.conj_apply_apply, FRT.wordRep_signElt, map_smul]

/-- **The quantum antisymmetriser splits off the unit object.** -/
theorem exists_determinant [BraidedCategory (CategoryTheory.Quotient J.homRel)]
    (hb : b.hom.1 = vectorBraiding e x q)
    (hβ : J.proj.map b = (β_ Y Y).hom) (h1 : 1 + (q : k) ^ 2 ≠ 0)
    (hN : n + 1 < orderOf (q ^ 2)) (he : ∀ a, e a ∈ RestrictedUq.weightSpace Y.as.obj.ρ (wt a))
    (hsum : ∑ a, wt a = 0) :
    ∃ (ν : 𝟙_ (CategoryTheory.Quotient J.homRel) ⟶ BraidRep.tensorPow Y (n + 1))
      (ν' : BraidRep.tensorPow Y (n + 1) ⟶ 𝟙_ (CategoryTheory.Quotient J.homRel)),
      ν' ≫ ν = Homfly.antisymmetriser x q Y (n + 1) ∧ ν ≫ ν' = 𝟙 _ ∧
        ∀ i : Fin n, ν ≫ (BraidRep.rep Y (n + 1) (Braid.BraidGroup.σ (n := n + 1) i)).hom =
          (-((x : k) * (↑q⁻¹ : k))) • ν := by
  have hne := FRT.signFn_signVec_ne_zero_of_lt_orderOf q hN
  obtain ⟨ν₀, ν₁, hA, h01, hg⟩ := exists_unit_factorisation
    (powerLift x.ne_zero hb n (FRT.signElt q (n + 1))).hom
    (ω := wordEquiv e (n + 1) (FRT.signVec q (n + 1)))
    (f := (FRT.signFn q (n + 1) (FRT.signVec q (n + 1)))⁻¹ •
      (FRT.signFn q (n + 1) ∘ₗ (wordEquiv e (n + 1)).symm.toLinearMap))
    (fun v => by rw [powerLift_signElt_apply hb, div_eq_inv_mul]; rfl)
    (by rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, smul_eq_mul, inv_mul_cancel₀ hne])
    (wordEquiv_signVec_mem_weightSpace he hsum)
  refine ⟨J.proj.map (X := 𝟙_ P.FullSubcategory) (ObjectProperty.homMk ν₀),
    J.proj.map (Y := 𝟙_ P.FullSubcategory) (ObjectProperty.homMk ν₁), ?_, ?_, fun i => ?_⟩
  · rw [antisymmetriser_eq hb hβ h1 hN]
    exact (J.proj.map_comp _ _).symm.trans (congrArg J.proj.map (ObjectProperty.hom_ext _ hA))
  · exact (J.proj.map_comp _ _).symm.trans
      ((congrArg J.proj.map (ObjectProperty.hom_ext _ h01)).trans (J.proj.map_id _))
  · rw [BraidRep.rep_σ, ← map_placeEnd hβ n i]
    refine (J.proj.map_comp _ _).symm.trans ((congrArg J.proj.map ?_).trans (J.proj.map_smul _ _))
    refine ObjectProperty.hom_ext _ (hg _ _ ?_)
    refine apply_eq_smul_of_conj_eq (conj_op_eq_placeEnd x.ne_zero hb n i)
      (FRT.op_signVec q (u := i.castSucc) (v := i.succ) (Fin.val_succ i)) ?_
    rw [mul_mul_mul_comm, mul_inv_cancel₀ x.ne_zero, one_mul, Units.inv_mul]

end QuantumGroup.TypeAVector

end
