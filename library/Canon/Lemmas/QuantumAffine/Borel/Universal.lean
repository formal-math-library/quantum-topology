import Canon.Lemmas.QuantumAffine.Borel.PositivePart
import Canon.Lemmas.QuantumAffine.Transfer.AffineWords
import Canon.Lemmas.QuantumAffine.Transfer.BorelCoproduct

/-!
# The universal property of the Borel algebra

The Borel algebra maps to every algebra with elements at the nodes of the affine diagram and
monomials that commute as the generators do, as soon as the combinations of words in the radical
of the affine form go to zero.

## Main statements

* `QuantumGroup.QuantumAffine.Loop.exists_borelHom`: the universal property.
-/

open Module Finsupp

namespace QuantumGroup.QuantumAffine.Loop

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The evaluation at rescaled elements is the evaluation of the rescaled combination. -/
theorem eval_smul_family {J A : Type*} [Ring A] [Algebra ℂ A] (d : J → ℂ) (a : J → A)
    (x : List J →₀ ℂ) :
    Words.eval (fun o => d o • a o) x =
      Words.eval a (Words.scale (fun ν => (ν.map d).prod) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    induction w generalizing c with
    | nil => simp
    | cons o w ih =>
      rw [← Words.consL_single, Words.eval_consL, ih, Words.consL_single, Words.scale_single,
        Words.scale_single, Words.eval_single, Words.eval_single, Multiset.map_coe,
        Multiset.map_coe, Multiset.prod_coe, Multiset.prod_coe, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons, smul_mul_smul_comm, ← mul_assoc, mul_assoc (d o)]

/-- A monomial in elements with the commutation of the generators past a monomial. -/
theorem smul_prod_of_commutation {A : Type*} [Ring A] [Algebra ℂ A] {a : Option I → A}
    {g : (I → ℤ) → A}
    (hga : ∀ μ o, g μ * a o =
      ((q ^ C.form μ (C.toWeight (nodeRoot C o)) : ℂˣ) : ℂ) • (a o * g μ))
    (μ : I → ℤ) (w : List (Option I)) :
    g μ * (w.map a).prod =
      ((q ^ (w.map fun o => C.form μ (C.toWeight (nodeRoot C o))).sum : ℂˣ) : ℂ) •
        ((w.map a).prod * g μ) := by
  induction w with
  | nil => simp
  | cons o w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, hga, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, mul_assoc, List.map_cons, List.sum_cons, zpow_add, Units.val_mul]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable)

/-- The form of the affine datum is the form of the finite weights of its roots. -/
theorem affineExtension_pairing_eq (o o' : Option I) :
    (C.affineExtension hC hind).pairing o o' =
      C.form (nodeRoot C o) (C.toWeight (nodeRoot C o')) := by
  set R := RootDatum.rootLattice (C.affineExtension hC hind)
  have hroot : C.finiteWeight (R.root o') = nodeRoot C o' := by
    cases o' with
    | none => exact CartanDatum.finiteWeight_single_none
    | some i => exact CartanDatum.finiteWeight_single_some i
  obtain ⟨h1, h2⟩ := CartanDatum.rootLattice_affineExtension_pairing hC hind (R.root o')
  rw [hroot] at h1 h2
  have hp : R.pairing o (R.root o') = (C.affineExtension hC hind).pairing o o' := by
    simp [R, RootDatum.rootLattice, LatticeDatum.pairing, LatticeDatum.root, LatticeDatum.mk,
      CartanDatum.pairing]
    exact (C.affineExtension hC hind).symm o' o
  rw [← hp]
  cases o with
  | some i =>
    rw [h1, C.form_toWeight_comm]
    exact (form_toWeight_single (C := C) (nodeRoot C o') i).symm
  | none =>
    rw [h2, C.form_toWeight_comm, nodeRoot, C.toWeight_neg]
    simp only [CartanDatum.form, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

variable {e₀ : borel C q} {f₀ : QuantumLoop C q} (hpair : IsNodeZeroPair C q e₀ f₀)
  (hq : ¬ IsOfFinOrder q)
include hC hind hpair hq

omit hC hind hq in
/-- The generators of the nodes are multiples of the raising generators along one path. -/
theorem exists_path_nodeE :
    ∃ (l : List I) (j : I) (d : Option I → ℂ), IsHighestRootPath C l j ∧ (∀ o, d o ≠ 0) ∧
      ∀ o, (nodeE C q e₀ o : QuantumLoop C q) = d o • toLoop C q (affineE C q l j o) := by
  obtain ⟨l, j, hpath, ⟨c, hc⟩, -, -⟩ := hpair
  refine ⟨l, j, fun o => o.elim (c : ℂ) fun _ => 1, hpath, ?_, ?_⟩
  · rintro (_ | i)
    exacts [c.ne_zero, one_ne_zero]
  · rintro (_ | i)
    exacts [hc, (one_smul _ _).symm]

/-- **The kernel at the generators of the nodes is the radical, weightwise.** -/
theorem mem_radical_of_sum_eval_nodeE_eq_zero (S : Finset (I → ℤ))
    (xs : (I → ℤ) → List (Option I) →₀ ℂ)
    (h : ∑ ν ∈ S, Words.eval (nodeE C q e₀) (xs ν) * kBorel C q ν = 0) {ν : I → ℤ} (hν : ν ∈ S) :
    xs ν ∈ Words.radical q (C.affineExtension hC hind) := by
  obtain ⟨l, j, d, hpath, hd, he⟩ := exists_path_nodeE hpair
  have h' := mem_radical_of_sum_eq_zero hC hind hq hpath S
    (fun μ => Words.scale (fun m => (m.map d).prod) (xs μ)) ?_ hν
  · have h'' := Words.scale_mem_radical q _ (fun m => (m.map d).prod⁻¹) h'
    rwa [show Words.scale (fun m => (m.map d).prod⁻¹) (Words.scale (fun m => (m.map d).prod)
      (xs ν)) = xs ν from Finsupp.ext fun w => by
        have hne : ((w : Multiset (Option I)).map d).prod ≠ 0 := by
          refine Multiset.prod_ne_zero ?_
          intro hmem
          obtain ⟨o, -, ho⟩ := Multiset.mem_map.1 hmem
          exact hd o ho
        rw [Words.scale_apply, Words.scale_apply, inv_mul_cancel_left₀ hne]] at h''
  · rw [← map_zero (borel C q).val, ← h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_mul, map_mul, Words.map_eval, ← eval_smul_family, Words.map_eval]
    simp only [← he, Subalgebra.coe_val]
    rfl

/-- **The radical vanishes at the generators of the nodes.** -/
theorem eval_nodeE_eq_zero {x : List (Option I) →₀ ℂ}
    (hx : x ∈ Words.radical q (C.affineExtension hC hind)) :
    Words.eval (nodeE C q e₀) x = 0 := by
  obtain ⟨l, j, d, hpath, -, he⟩ := exists_path_nodeE hpair
  refine Subtype.val_injective (?_ : (borel C q).val _ = (borel C q).val 0)
  rw [Words.map_eval, map_zero, show (fun o => (borel C q).val (nodeE C q e₀ o)) =
    fun o => d o • toLoop C q (affineE C q l j o) from funext he, eval_smul_family,
    ← Words.map_eval]
  exact toLoop_eval_affineE_eq_zero hC hind hq hpath (Words.scale_mem_radical q _ _ hx)

/-- **The universal property of the Borel algebra.** -/
theorem exists_borelHom {A : Type*} [Ring A] [Algebra ℂ A] (a : Option I → A) (g : (I → ℤ) → A)
    (hg0 : g 0 = 1) (hgadd : ∀ μ ν, g (μ + ν) = g μ * g ν)
    (hga : ∀ μ o, g μ * a o =
      ((q ^ C.form μ (C.toWeight (nodeRoot C o)) : ℂˣ) : ℂ) • (a o * g μ))
    (hrad : ∀ x ∈ Words.radical q (C.affineExtension hC hind), Words.eval a x = 0) :
    ∃ φ : borel C q →ₐ[ℂ] A,
      (∀ μ, φ (kBorel C q μ) = g μ) ∧ ∀ o, φ (nodeE C q e₀ o) = a o := by
  classical
  let b := nodeE C q e₀
  let L : ((I → ℤ) →₀ (List (Option I) →₀ ℂ)) →ₗ[ℂ] borel C q :=
    Finsupp.lsum ℂ fun ν => (LinearMap.mulRight ℂ (kBorel C q ν)).comp (Words.eval b)
  let L' : ((I → ℤ) →₀ (List (Option I) →₀ ℂ)) →ₗ[ℂ] A :=
    Finsupp.lsum ℂ fun ν => (LinearMap.mulRight ℂ (g ν)).comp (Words.eval a)
  have hL1 : ∀ w μ, L (single μ (single w 1)) = (w.map b).prod * kBorel C q μ := fun w μ => by
    simp [L]
  have hL1' : ∀ w μ, L' (single μ (single w 1)) = (w.map a).prod * g μ := fun w μ => by
    simp [L']
  have hsurj : Function.Surjective L := by
    intro u
    suffices h : wordSpan C q e₀ ≤ L.range.map (borel C q).val.toLinearMap by
      obtain ⟨v, ⟨p, rfl⟩, hv⟩ := h (borel_le_wordSpan hpair hC hq u.2)
      exact ⟨p, Subtype.ext hv⟩
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨w, μ⟩, rfl⟩
    exact ⟨_, ⟨single μ (single w 1), rfl⟩, by simp [hL1, b]⟩
  have hker : L.ker ≤ L'.ker := by
    intro p hp
    rw [LinearMap.mem_ker, Finsupp.lsum_apply, Finsupp.sum] at hp
    rw [LinearMap.mem_ker, Finsupp.lsum_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun ν hν => ?_
    show Words.eval a (p ν) * g ν = 0
    rw [hrad _ (mem_radical_of_sum_eval_nodeE_eq_zero hC hind hpair hq p.support p hp hν),
      zero_mul]
  obtain ⟨S, hS⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hS' : ∀ p, L' (S (L p)) = L' p := fun p => by
    rw [← sub_eq_zero, ← map_sub]
    refine hker ?_
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hS (L p)
  let φ : borel C q →ₗ[ℂ] A := L' ∘ₗ S
  have hφ : ∀ (w : List (Option I)) μ,
      φ ((w.map b).prod * kBorel C q μ) = (w.map a).prod * g μ := fun w μ => by
    rw [← hL1, ← hL1']
    exact hS' _
  have hφ1 : φ 1 = 1 := by simpa [hg0] using hφ [] 0
  have hmul : ∀ u v, φ (u * v) = φ u * φ v := by
    suffices h : ((LinearMap.mul ℂ (borel C q)).compl₂ L ∘ₗ L).compr₂ φ =
        (LinearMap.mul ℂ A).compl₂ (φ ∘ₗ L) ∘ₗ (φ ∘ₗ L) by
      intro u v
      obtain ⟨p, rfl⟩ := hsurj u
      obtain ⟨p', rfl⟩ := hsurj v
      exact LinearMap.congr_fun (LinearMap.congr_fun h p) p'
    ext μ w ν w'
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.mul_apply', hL1, hφ]
    rw [mul_assoc, ← mul_assoc (kBorel C q μ),
      smul_prod_of_commutation (a := b) (g := kBorel C q) (kBorel_mul_nodeE hpair) μ w',
      smul_mul_assoc, mul_smul_comm, mul_assoc (w'.map b).prod, ← kBorel_add, ← mul_assoc,
      ← List.prod_append, ← List.map_append, map_smul, hφ, List.map_append, List.prod_append,
      mul_assoc (w.map a).prod (g μ), ← mul_assoc (g μ) (w'.map a).prod,
      smul_prod_of_commutation hga μ w', smul_mul_assoc, mul_smul_comm, hgadd]
    simp only [mul_assoc]
  refine ⟨AlgHom.ofLinearMap φ hφ1 hmul, fun μ => ?_, fun o => ?_⟩
  · simpa using hφ [] μ
  · simpa [b, hg0] using hφ [o] 0

end QuantumGroup.QuantumAffine.Loop
