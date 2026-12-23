/-
An indecomposable tilting module of highest weight `0` is the unit object.
-/
import Canon.Tilting.Category
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.Tilting.General.MaximalWeight
import Canon.Lemmas.Tilting.General.WeylWeights
import Canon.Lemmas.Tilting.Linkage.BraidConjugateOne
import Canon.Lemmas.Tilting.Linkage.WeightShift
import Canon.Lemmas.Tilting.TrivialModule

/-!
# The indecomposable tilting module of highest weight `0`

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero and `s` a unit of
`k`, and consider the restricted quantum group at `q = s ^ D`.

* `QuantumGroup.RestrictedUq.weightSpace_simpleReflection_ne_bot`: the weights of a
  finite-dimensional module of type 1 are stable under the simple reflections (Lusztig's braid
  elements are invertible and carry the weight space of `y` to that of `s_i y`).
* `QuantumGroup.RestrictedUq.eq_zero_of_weightSpace_ne_bot_of_forall_neg_mem_closure`: a
  finite-dimensional module of type 1 all of whose weights are below `0` has no weight but `0`.
* `Tilting.apply_eq_counit_smul_of_weightSpace_zero_eq_top`: on a finite-dimensional module
  with no weight but `0`, the quantum group acts through the counit.
* `Tilting.nonempty_iso_unit_of_isIndecomposableTilting_zero`: an indecomposable tilting module
  of highest weight `0` is isomorphic to the unit object of the category of tilting modules.
-/

universe u

namespace QuantumGroup.RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {s : kˣ} {U : Type*} [AddCommGroup U] [Module k U]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}

/-- The weights of a finite-dimensional module of type 1 of the restricted quantum group of
finite type are stable under the simple reflections. -/
theorem weightSpace_simpleReflection_ne_bot [Module.Finite k U] (hC : C.IsFiniteType)
    (hρ : IsTypeOne ρ) (i : I) {y : I → ℤ} (hy : weightSpace ρ y ≠ ⊥) :
    weightSpace ρ (C.simpleReflection i y) ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hy
  refine (Submodule.ne_bot_iff _).2
    ⟨_, braidElt_inv_mem_weightMaps (ρ := ρ) i (qRoot C s i)⁻¹ y v hv, fun h0 => hv0 ?_⟩
  have h := LinearMap.congr_fun (braidElt_mul_braidElt_inv hC hρ i) v
  rw [Module.End.mul_apply, h0, map_zero, Module.End.one_apply] at h
  exact h.symm

/-- A finite-dimensional module of type 1 of the restricted quantum group of finite type, all
of whose weights are below `0`, has no weight but `0`. -/
theorem eq_zero_of_weightSpace_ne_bot_of_forall_neg_mem_closure [Module.Finite k U]
    (hC : C.IsFiniteType) (hρ : IsTypeOne ρ)
    (h : ∀ y : I → ℤ, weightSpace ρ y ≠ ⊥ →
      -y ∈ AddSubmonoid.closure (Set.range C.simpleRoot))
    {y : I → ℤ} (hy : weightSpace ρ y ≠ ⊥) : y = 0 := by
  have key : ∀ (n : ℕ) (β : I → ℤ), 0 ≤ β → (∑ i, β i).toNat = n → ∀ y : I → ℤ,
      weightSpace ρ y ≠ ⊥ → C.toWeight β = -y → y = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro β hβ hn y hy hβy
      by_contra hy0
      have hβ0 : β ≠ 0 := by
        rintro rfl
        rw [C.toWeight_zero] at hβy
        exact hy0 (neg_eq_zero.1 hβy.symm)
      have hpos := hC β hβ0
      rw [CartanDatum.rootNorm, CartanDatum.form, hβy] at hpos
      obtain ⟨i, hi⟩ : ∃ i, 0 < β i * ((C.d i : ℤ) * (-y) i) := by
        by_contra hall
        push Not at hall
        exact absurd hpos (not_lt.2 (Finset.sum_nonpos fun i _ => hall i))
      have hβi : 0 < β i := by
        rcases (hβ i).lt_or_eq with h1 | h1
        · exact h1
        · rw [Pi.zero_apply] at h1
          rw [← h1, zero_mul] at hi
          exact absurd hi (lt_irrefl _)
      have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
      have hyi : y i < 0 := by
        have h1 := (mul_pos_iff_of_pos_left hd).1 ((mul_pos_iff_of_pos_left hβi).1 hi)
        rw [Pi.neg_apply] at h1
        omega
      have hy' := weightSpace_simpleReflection_ne_bot hC hρ i hy
      obtain ⟨γ, hγ, hγy⟩ := CartanDatum.exists_toWeight_eq_of_mem_closure (h _ hy')
      have hγβ : γ = β + y i • Pi.single i 1 := by
        apply hC.toWeight_injective
        rw [hγy, C.toWeight_add, C.toWeight_smul, C.toWeight_single, hβy,
          CartanDatum.simpleReflection]
        abel
      have hsum : ∑ j, γ j = ∑ j, β j + y i := by
        rw [hγβ]
        simp [Finset.sum_add_distrib, Pi.single_apply]
      have hsum0 : 0 ≤ ∑ j, γ j := Finset.sum_nonneg fun j _ => hγ j
      have hz := ih (∑ j, γ j).toNat (by omega) γ hγ rfl _ hy' hγy
      have hzi := congrFun hz i
      simp only [CartanDatum.simpleReflection, CartanDatum.simpleRoot, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, C.cartan_diag, Pi.zero_apply] at hzi
      omega
  obtain ⟨β, hβ, hβy⟩ := CartanDatum.exists_toWeight_eq_of_mem_closure (h y hy)
  exact key _ β hβ rfl y hy hβy

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- On a finite-dimensional module of the restricted quantum group of finite type all of whose
vectors have weight `0`, every element of the quantum group acts as the scalar given by the
counit. -/
theorem apply_eq_counit_smul_of_weightSpace_zero_eq_top (hC : C.IsFiniteType) {X : Type*}
    [AddCommGroup X] [Module k X] [Module.Finite k X]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k X}
    (htop : RestrictedUq.weightSpace ρ 0 = ⊤)
    (a : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)) (v : X) :
    ρ a v = Coalgebra.counit (R := k) a • v := by
  by_cases hv0 : v = 0
  · rw [hv0, map_zero, smul_zero]
  have hv : v ∈ RestrictedUq.weightSpace ρ 0 := htop ▸ Submodule.mem_top
  have hE : ∀ i (r : ℕ), r ≠ 0 →
      ρ (RestrictedUq.E (RootDatum.rootLattice C) k (s ^ C.index) i r) v = 0 := by
    intro i r hr
    have h := RestrictedUq.E_apply_mem_weightSpace_add hv i r
    rw [htop] at hv
    have h0 : ρ (RestrictedUq.E (RootDatum.rootLattice C) k (s ^ C.index) i r) v ∈
        RestrictedUq.weightSpace ρ 0 := htop ▸ Submodule.mem_top
    by_contra hne
    have heq := RestrictedUq.eq_of_mem_weightSpace_of_mem_weightSpace h h0 hne
    have hi := congrFun heq i
    simp only [Pi.zero_apply, C.cartan_diag] at hi
    have : (r : ℤ) ≠ 0 := by exact_mod_cast hr
    omega
  obtain ⟨-, f, hf, hfv⟩ :=
    isDominant_and_exists_isRepHom_weylModule C (s ^ C.index) hC hv hv0 hE
  rw [← hfv, ← hf.apply a, action_weylZero_apply, map_smul]

/-- **An indecomposable tilting module of highest weight `0` is the unit object.**  For a
Cartan datum of finite type, all weights of such a module are below `0` and stable under the
simple reflections, so `0` is its only weight; the quantum group then acts through the counit,
every linear projection onto a line is an endomorphism of the module, and the module is a
line with the trivial action. -/
theorem nonempty_iso_unit_of_isIndecomposableTilting_zero (hC : C.IsFiniteType)
    [Fact C.IsFiniteType] [(isTilting C (s ^ C.index)).IsMonoidal]
    (T : (isTilting C (s ^ C.index)).FullSubcategory)
    (hT : IsIndecomposableTilting C (s ^ C.index) 0 T.obj) :
    Nonempty (T ≅ 𝟙_ (isTilting C (s ^ C.index)).FullSubcategory) := by
  obtain ⟨htilt, ⟨hnt, hidem⟩, -, hle⟩ := hT
  have hρ : RestrictedUq.IsTypeOne T.obj.ρ := htilt.1
  have hw : ∀ y : I → ℤ, RestrictedUq.weightSpace T.obj.ρ y ≠ ⊥ → y = 0 := fun y hy =>
    RestrictedUq.eq_zero_of_weightSpace_ne_bot_of_forall_neg_mem_closure hC hρ
      (fun z hz => by simpa using hle z hz) hy
  have htop : RestrictedUq.weightSpace T.obj.ρ 0 = ⊤ := by
    rw [eq_top_iff, ← hρ]
    refine iSup_le fun y => ?_
    by_cases hy : RestrictedUq.weightSpace T.obj.ρ y = ⊥
    · rw [hy]
      exact bot_le
    · rw [hw y hy]
  have hact := apply_eq_counit_smul_of_weightSpace_zero_eq_top C s hC htop
  obtain ⟨v, hv0⟩ := exists_ne (0 : T.obj.V)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hv0
  -- the projection onto the line of `v` is an idempotent endomorphism of the module
  let e : T.obj ⟶ T.obj := ⟨φ.smulRight v, fun a => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, hact, map_smul]⟩
  have he : e ≫ e = e := Hopf.FDRep.hom_ext (LinearMap.ext fun x => by
    change φ (φ x • v) • v = φ x • v
    rw [map_smul, hφ, smul_eq_mul, mul_one])
  have he1 : e = 𝟙 T.obj := by
    refine (hidem e he).resolve_left fun h0 => hv0 ?_
    have h1 : e.1 v = 0 := by rw [h0]; rfl
    change φ v • v = 0 at h1
    rwa [hφ, one_smul] at h1
  have hx : ∀ x : T.obj.V, φ x • v = x := fun x => by
    have h1 : e.1 x = x := by rw [he1]; rfl
    exact h1
  let ε : T.obj.V ≃ₗ[k] k := LinearEquiv.ofLinearMap φ (LinearMap.toSpanSingleton k T.obj.V v)
    (LinearMap.ext fun c => by simp [hφ])
    (LinearMap.ext fun x => by simpa using hx x)
  have hε : Hopf.IsRepHom T.obj.ρ (Hopf.trivialRep k _) ε.toLinearMap := fun a =>
    LinearMap.ext fun x => by
      change φ (T.obj.ρ a x) = Hopf.trivialRep k _ a (φ x)
      rw [hact, map_smul, Hopf.trivialRep_apply, smul_eq_mul]
  exact ⟨(isTilting C (s ^ C.index)).isoMk (Hopf.FDRep.isoOfLinearEquiv ε hε)⟩

end Tilting
