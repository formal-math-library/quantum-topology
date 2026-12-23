import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Radical
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.MainEquivalence.VacuumCharacter.Coordinate

/-!
# The coordinate of a simple root in terms of the root subgroups

On a product of points of the positive root subgroups the coordinate of a simple root is a non-zero
multiple of the parameter of that root: it is additive, so it is linear in each parameter, and has
the weight of the root under the torus.

## Main results

* `LanglandsStatement.IsSimpleRootCoordinate.exists_pointHom_prod`: the value at the product.
* `LanglandsStatement.IsSimpleRootCoordinate.exists_pointHom_eq`: every value is taken.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra
open Multiplicative (ofAdd)
open scoped TensorProduct

/-- An additive polynomial in characteristic zero is linear. -/
theorem Polynomial.eq_smul_X_of_eval_add {k : Type*} [Field k] [CharZero k] {f : Polynomial k}
    (hf : ∀ s t, f.eval (s + t) = f.eval s + f.eval t) : f = f.coeff 1 • Polynomial.X := by
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have h0 : f.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simpa using hf 0 0
  have h (s : k) : taylor s f = f + C (f.eval s) :=
    Polynomial.funext fun t ↦ by rw [taylor_eval, eval_add, eval_C, hf]
  have h' : derivative f = C (f.coeff 1) := Polynomial.funext fun s ↦ by
    have := congrArg (fun g ↦ coeff g 1) (h s)
    simpa [taylor_coeff_one] using this
  refine Polynomial.ext fun n ↦ ?_
  rcases n with _ | _ | n
  · simpa using h0
  · simp
  · have := congrArg (fun g ↦ coeff g (n + 1)) h'
    rw [coeff_derivative, coeff_C_succ, mul_eq_zero] at this
    simpa [coeff_X] using this.resolve_right (by exact_mod_cast (n + 1).succ_ne_zero)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  {α : X} {ξ a : H ⧸ P.borel} (h : IsSimpleRootCoordinate P α ξ a)

include h

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] in
/-- The coordinate at a product of points of the Borel subgroup. -/
theorem IsSimpleRootCoordinate.pointHom_mul {R : Type*} [CommRing R] [Algebra k R]
    (g g' : Points k (H ⧸ P.borel) R) :
    pointHom (g * g') a = pointHom g ξ * pointHom g' a + pointHom g a := by
  rw [PositiveGradedBialgebra.pointHom_mul, h.comul_coordinate, map_add,
    Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

/-- **The coordinate on a product of positive root subgroups**: it is a non-zero multiple of the
parameter of its root. -/
theorem IsSimpleRootCoordinate.exists_pointHom_prod (hH : IsReductive k H) {ι Y : Type u} [Finite ι]
    [AddCommGroup Y] (D : CellDatum k H ι X Y) (hD : D.torus = P.torus) (b : D.P.Base)
    (F : RootDecomposition P.torus D.P) (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hrad : P.radical = F.radicalIdeal b) :
    ∃ i ∈ D.lpos, D.P.root i = α ∧ ∃ c : k, c ≠ 0 ∧ ∀ {R : Type u} [CommRing R] [Algebra k R]
      (r : ι → R) (n : Points k (H ⧸ P.radical) R),
      subgroupPoints P.radical n = (D.lpos.map fun i ↦ D.x i (r i)).prod →
        pointHom n (P.radicalRestriction a) = c • r i := by
  classical
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨ξ', hξ'⟩ := Ideal.Quotient.mk_surjective ξ
  have hle : P.borel ≤ P.radical := P.isUnipotentRadical.1.1
  -- the values at points of the Borel subgroup and of the radical
  have hmul {R : Type u} [CommRing R] [Algebra k R] {g g' : Points k H R}
      (hg : ∀ x ∈ P.borel, g.toAlgHom x = 0) (hg' : ∀ x ∈ P.borel, g'.toAlgHom x = 0) :
      (g * g').toAlgHom a' = g.toAlgHom ξ' * g'.toAlgHom a' + g.toAlgHom a' := by
    obtain ⟨y, rfl⟩ := exists_subgroupPoints_eq P.borel hg
    obtain ⟨y', rfl⟩ := exists_subgroupPoints_eq P.borel hg'
    have := h.pointHom_mul y y'
    rw [← ha', ← hξ'] at this
    rw [← map_mul]
    exact this
  have hone {R : Type u} [CommRing R] [Algebra k R] {g : Points k H R}
      (hg : ∀ x ∈ P.radical, g.toAlgHom x = 0) : g.toAlgHom ξ' = 1 := by
    obtain ⟨n, rfl⟩ := exists_subgroupPoints_eq P.radical hg
    have := congrArg (pointHom n) (h.radicalRestriction_eq_one hH)
    rw [map_one, ← hξ'] at this
    exact this
  have hx {R : Type u} [CommRing R] [Algebra k R] {i : ι} (hi : i ∈ D.lpos) (r : R) :
      ∀ x ∈ P.radical, (D.x i r).toAlgHom x = 0 := fun x hx ↦
    D.x_apply_eq_zero F hD b ((hb i).1 hi) r (hrad ▸ hx)
  have hval {R : Type u} [CommRing R] [Algebra k R] (i : ι) (r : R) :
      (D.x i r).toAlgHom a' = Polynomial.aeval r (D.root i a') := by
    rw [CellDatum.x, rootPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply]
  let c (i : ι) : k := (D.root i a').coeff 1
  have hc {R : Type u} [CommRing R] [Algebra k R] {i : ι} (hi : i ∈ D.lpos) (r : R) :
      (D.x i r).toAlgHom a' = c i • r := by
    rw [hval, Polynomial.eq_smul_X_of_eval_add (f := D.root i a') fun s t ↦ ?_, map_smul,
      Polynomial.aeval_X]
    have := hmul (fun x h ↦ hx hi s x (hle h)) fun x h ↦ hx hi t x (hle h)
    rw [hone (hx hi s), one_mul, CellDatum.x, CellDatum.x,
      ← (D.isRootHom i).rootPoint_add s t] at this
    have e (z : k) : (D.root i a').eval z = (rootPoint (D.root i) z).toAlgHom a' :=
      (hval i z).symm
    rw [e, e, e, this, add_comm]
  have hprod {R : Type u} [CommRing R] [Algebra k R] (r : ι → R) (l : List ι)
      (hl : ∀ i ∈ l, i ∈ D.lpos) :
      (∀ x ∈ P.borel, (l.map fun i ↦ D.x i (r i)).prod.toAlgHom x = 0) ∧
        (l.map fun i ↦ D.x i (r i)).prod.toAlgHom a' = (l.map fun i ↦ c i • r i).sum := by
    induction l with
    | nil =>
      have h1 : ∀ x ∈ P.radical, (1 : Points k H R).toAlgHom x = 0 := fun x hx ↦ by
        have := subgroupPoints_vanish P.radical (1 : Points k (H ⧸ P.radical) R) hx
        rwa [map_one] at this
      have h2 := hmul (fun x h ↦ h1 x (hle h)) fun x h ↦ h1 x (hle h)
      rw [mul_one, hone h1, one_mul, left_eq_add] at h2
      exact ⟨fun x h ↦ h1 x (hle h), h2⟩
    | cons i l ih =>
      obtain ⟨h₁, h₂⟩ := ih fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)
      have hi := hl i List.mem_cons_self
      have hi' : ∀ x ∈ P.borel, (D.x i (r i)).toAlgHom x = 0 := fun x h ↦ hx hi _ x (hle h)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      refine ⟨fun x hx ↦ HopfPoint.mul_apply_eq_zero _ hi' h₁ hx, ?_⟩
      rw [hmul hi' h₁, hone (hx hi _), one_mul, h₂, hc hi, add_comm]
  have hroot {i : ι} (hi : i ∈ D.lpos) (h0 : c i ≠ 0) : D.P.root i = α := by
    let t : Multiplicative X →* AddMonoidAlgebra k X := AddMonoidAlgebra.of k X
    have ht (x : H) : (D.tor t).toAlgHom x = P.torus x := by
      have hid : AddMonoidAlgebra.lift k (AddMonoidAlgebra k X) X t = AlgHom.id k _ :=
        algHom_ext_single fun x ↦ by simp [t]
      rw [CellDatum.tor, torusPoint, Points.toAlgHom_ofAlgHom, hid, AlgHom.id_comp, hD]
      rfl
    have hB : ∀ x ∈ P.borel, (D.tor t).toAlgHom x = 0 := fun x hx ↦
      (ht x).trans (P.borel_le_ker_torus hx)
    have hta : (D.tor t).toAlgHom a' = 0 := by
      rw [ht]
      have := h.coordinate_torus
      rw [← ha'] at this
      exact this
    have htξ : (D.tor t).toAlgHom ξ' = AddMonoidAlgebra.single α 1 := by
      rw [ht]
      have := h.character_torus
      rw [← hξ'] at this
      exact this
    have e := D.tor_x t i 1
    rw [mul_inv_eq_iff_eq_mul, mul_one] at e
    have e' := congrArg (fun g ↦ Points.toAlgHom g a') e
    have hi' (r : AddMonoidAlgebra k X) : ∀ x ∈ P.borel, (D.x i r).toAlgHom x = 0 :=
      fun x h ↦ hx hi _ x (hle h)
    rw [hmul hB (hi' _), hmul (hi' _) hB, hta, htξ, hc hi, hc hi, mul_zero, zero_add, add_zero,
      mul_smul_comm, mul_one] at e'
    have e₂ := smul_right_injective _ h0 e'
    exact (AddMonoidAlgebra.of_injective (R := k) (M := X) e₂).symm
  obtain ⟨i, hi, h0⟩ : ∃ i ∈ D.lpos, c i ≠ 0 := by
    by_contra! hall
    have h0 : P.radicalRestriction a = 0 := by
      let n := universalPoint k (H ⧸ P.radical)
      obtain ⟨r, hr⟩ := D.exists_pos_eq F hD b hb (g := subgroupPoints P.radical n)
        fun x hx ↦ subgroupPoints_vanish _ n (hrad.symm ▸ hx)
      have := (hprod r D.lpos fun _ h ↦ h).2
      rw [← hr, List.sum_eq_zero] at this
      · rw [← ha']
        exact this
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
        rw [hall i hi, zero_smul]
    have := h.coordinate_rootVector 0 (by
      rw [map_zero, eq_comm]
      refine (injective_iff_map_eq_zero _).1 (P.injective_torus_radical hH) a ?_
      rw [LinearMap.comp_apply, h.comul_coordinate, map_add, TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      have h₁ : P.torusRestriction.toCoalgHom.toLinearMap a = 0 := h.coordinate_torus
      have h₂ : P.radicalRestriction.toCoalgHom.toLinearMap a = 0 := h0
      rw [h₁, h₂, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero])
    rw [map_zero] at this
    exact zero_ne_one this
  refine ⟨i, hi, hroot hi h0, c i, h0, fun r n hn ↦ ?_⟩
  have := (hprod r D.lpos fun _ h ↦ h).2
  rw [← hn, ← List.sum_toFinset _ D.lpos_nodup, Finset.sum_eq_single i] at this
  · rw [← this, ← ha']
    rfl
  · intro j hj hne
    by_contra hj0
    have hj' : c j ≠ 0 := fun h ↦ hj0 (by rw [h, zero_smul])
    exact hne (D.P.root.injective ((hroot (List.mem_toFinset.1 hj) hj').trans (hroot hi h0).symm))
  · exact fun h ↦ absurd (List.mem_toFinset.2 hi) h

/-- Every value is the coordinate of a point of the radical. -/
theorem IsSimpleRootCoordinate.exists_pointHom_eq (hH : IsReductive k H) {R : Type u} [CommRing R]
    [Algebra k R] (z : R) :
    ∃ n : Points k (H ⧸ P.radical) R, pointHom n (P.radicalRestriction a) = z := by
  classical
  obtain ⟨ι, _, D, b, F, hD, -, -, -, -, hb, -, hrad, -, -⟩ := P.toBorelTorus.exists_cellDatum hH
  obtain ⟨i, -, -, c, hc, h'⟩ := h.exists_pointHom_prod hH D hD b F hb hrad
  obtain ⟨n, hn⟩ := exists_subgroupPoints_eq P.radical
    (g := (D.lpos.map fun j ↦ D.x j (if j = i then c⁻¹ • z else 0)).prod)
    (List.prod_induction (fun p ↦ ∀ x ∈ P.radical, Points.toAlgHom p x = 0)
      (fun p q hp hq x hx ↦ HopfPoint.mul_apply_eq_zero _ hp hq hx)
      (fun x hx ↦ by
        have := subgroupPoints_vanish P.radical (1 : Points k (H ⧸ P.radical) R) hx
        rwa [map_one] at this)
      fun p hp x hx ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
        exact D.x_apply_eq_zero F hD b ((hb j).1 hj) _ (hrad ▸ hx))
  exact ⟨n, by rw [h' _ n hn, if_pos rfl, smul_inv_smul₀ hc]⟩

end LanglandsStatement
