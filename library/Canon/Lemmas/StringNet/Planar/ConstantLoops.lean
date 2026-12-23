/-
Functionals of string nets on the sphere that remove loops of one colour around all vertices.
-/
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.StringNet.SphereEvaluation
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Loops of the same colour around all vertices

A functional on the string nets of a sphere is a multiple of the evaluation if it removes loops
around the vertices at the price of their dimensions.  It is enough to know this for loops around
all vertices at once that have the same colour: the multiplicities of the simple objects in this
colour may be varied, and a polynomial is determined by its values at natural numbers.

## Main results

* `StringNet.loops_eq_sum`: loops around the vertices are sums of loops coloured by simple objects.
* `StringNet.eq_smul_sphereEvaluation_of_loops_const`: the criterion.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat

section Loops

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- There is an object that contains every simple object with a given multiplicity. -/
theorem exists_finrank_out_hom_eq [IsFusion k C] (m : SimpleClass C → ℕ) :
    ∃ X : C, ∀ b : SimpleClass C, Module.finrank k (b.out ⟶ X) = m b := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleClass C)
  refine ⟨⨁ fun t : Σ j : Fin r, Fin (m (e.symm j)) => (e.symm t.1).out, fun b => ?_⟩
  rw [(homBiproductEquiv (k := k) _ _).finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
  simp only [SimpleClass.finrank_hom_out k
    (fun X _ f => IsLocallyFinite.exists_eq_smul_id_of_simple k X inferInstance f)]
  rw [Finset.sum_eq_single (e b)]
  · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun _ _ => if_neg fun h => hj (by rw [h, e.apply_symm_apply])
  · simp

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion k C] {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- A loop around one of the vertices is a sum of loops coloured by simple objects. -/
theorem loops_update_eq_sum [DecidableEq V] [Fintype (SimpleClass C)]
    (hbase : ∀ f, M.face (base f) = f) (a : V → C) (p : V) :
    loops k M o base a = ∑ b : SimpleClass C, (Module.finrank k (b.out ⟶ a p) : k) •
      loops k M o base (Function.update a p b.out) := by
  have h (A : C) : loops k M o base (Function.update a p A) =
      loops k M o base (Function.update a p (𝟙_ C)) ∘ₗ loops k M o base (loopAt p A) := by
    rw [loops_comp]
    refine loops_congr_iso o base _ _ fun v => ?_
    unfold loopAt
    by_cases hv : v = p
    · subst hv
      rw [if_pos rfl, Function.update_self, Function.update_self]
      exact ⟨(ρ_ A).symm⟩
    · rw [if_neg hv, Function.update_of_ne hv, Function.update_of_ne hv]
      exact ⟨(λ_ _).symm⟩
  conv_lhs => rw [← Function.update_eq_self p a, h, loops_loopAt_eq_finsum k M o base hbase,
    finsum_eq_sum_of_fintype]
  ext x
  rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_nsmul, h b.out, Nat.cast_smul_eq_nsmul]
  rfl

/-- Loops around the vertices are sums of loops coloured by simple objects. -/
theorem loops_eq_sum [Fintype V] [DecidableEq V] [Fintype (SimpleClass C)]
    (hbase : ∀ f, M.face (base f) = f) (a : V → C) :
    loops k M o base a = ∑ κ : V → SimpleClass C,
      (∏ v, (Module.finrank k ((κ v).out ⟶ a v) : k)) •
        loops k M o base (fun v => (κ v).out) := by
  classical
  let T : MultilinearMap k (fun _ : V => SimpleClass C → k)
      (Module.End k (space k C M o base)) :=
    ∑ κ : V → SimpleClass C, ((MultilinearMap.mkPiAlgebra k V k).compLinearMap
      fun v => LinearMap.proj (κ v)).smulRight (loops k M o base fun v => (κ v).out)
  have hT (m : V → SimpleClass C → k) : T m = ∑ κ : V → SimpleClass C,
      (∏ v, m v (κ v)) • loops k M o base (fun v => (κ v).out) := by
    simp [T]
  have hm (i j : SimpleClass C) : (Module.finrank k (i.out ⟶ j.out) : k) =
      (Pi.single j 1 : SimpleClass C → k) i := by
    rw [SimpleClass.finrank_hom_out k
      (fun X _ f => IsLocallyFinite.exists_eq_smul_id_of_simple k X inferInstance f),
      Pi.single_apply]
    split_ifs <;> simp
  suffices h : ∀ (s : Finset V) (a : V → C), (∀ v ∉ s, ∃ i : SimpleClass C, a v = i.out) →
      loops k M o base a = T fun v i => (Module.finrank k (i.out ⟶ a v) : k) from
    (h Finset.univ a fun v hv => absurd (Finset.mem_univ v) hv).trans (hT _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    choose κ hκ using fun v => ha v (Finset.notMem_empty v)
    obtain rfl : a = fun v => (κ v).out := funext hκ
    rw [hT, Finset.sum_eq_single κ]
    · simp [hm]
    · intro κ' _ hκ'
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hκ'
      rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_smul]
      rw [hm, Pi.single_eq_of_ne hv]
    · simp
  | insert p s hp ih =>
    intro a ha
    let m : V → SimpleClass C → k := fun v i => (Module.finrank k (i.out ⟶ a v) : k)
    have hb (b : SimpleClass C) : loops k M o base (Function.update a p b.out) =
        T (Function.update m p (Pi.single b 1)) := by
      refine (ih _ fun v hv => ?_).trans (congrArg T ?_)
      · by_cases h : v = p
        · exact ⟨b, by rw [h, Function.update_self]⟩
        · rw [Function.update_of_ne h]
          exact ha v fun h' => (Finset.mem_insert.1 h').elim h hv
      · funext v i
        by_cases h : v = p
        · subst h
          rw [Function.update_self, Function.update_self, hm]
        · rw [Function.update_of_ne h, Function.update_of_ne h]
    rw [loops_update_eq_sum k M o base hbase a p]
    simp only [hb, ← T.map_update_smul, ← T.map_update_sum]
    refine congrArg T ((congrArg (Function.update m p) ?_).trans (Function.update_eq_self p m))
    funext i
    simp [m, Finset.sum_apply, Pi.single_apply]

end Loops

section Sphere

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- A functional that removes loops of the same colour around all vertices at once takes a string
net and its image under the product of the plaquette operators to the same value. -/
theorem comp_noncommProd_plaquette_of_loops_const {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M) {base : F → D}
    (hbase : ∀ f, M.face (base f) = f) [Fintype V] [DecidableEq V]
    (φ : space k C M o base →ₗ[k] k)
    (h : ∀ A : C, φ ∘ₗ loops k M o base (fun _ => A) =
      PivotalCategoryB.scalarDim k A ^ Nat.card V • φ) :
    φ ∘ₗ Finset.univ.noncommProd (plaquette k (C := C) M o base)
      (fun p _ q _ _ => commute_plaquette k M o base p q) = φ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  ext x
  let d (i : SimpleClass C) : k := PivotalCategoryB.scalarDim k i.out
  let f (κ : V → SimpleClass C) : k := φ (loops k M o base (fun v => (κ v).out) x)
  have key : (∑ κ : V → SimpleClass C, MvPolynomial.C (f κ) * ∏ v, MvPolynomial.X (κ v)) =
      MvPolynomial.C (φ x) * (∑ i, MvPolynomial.C (d i) * MvPolynomial.X i) ^ Nat.card V := by
    refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℕ → k))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun y hy => ?_
    choose m hm using fun i => hy i trivial
    obtain rfl : (fun i => (m i : k)) = y := funext hm
    obtain ⟨A, hA⟩ := exists_finrank_out_hom_eq k (C := C) m
    have h' := LinearMap.congr_fun (h A) x
    rw [LinearMap.comp_apply, loops_eq_sum k M o base hbase, LinearMap.sum_apply, map_sum,
      LinearMap.smul_apply, scalarDim_eq_sum_finrank_mul] at h'
    simp only [hA, LinearMap.smul_apply, map_smul, smul_eq_mul] at h'
    simpa [f, d, mul_comm] using h'
  have hd := congrArg (MvPolynomial.eval d) key
  have hD := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hD
  rw [LinearMap.comp_apply, noncommProd_plaquette k M o base]
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, LinearMap.smul_apply, map_smul,
    LinearMap.sum_apply, map_sum, smul_eq_mul]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X] at hd
  have hd' : ∑ κ : V → SimpleClass C, (∏ v, d (κ v)) * f κ =
      φ x * (∑ i, d i ^ 2) ^ Nat.card V := by
    simpa only [mul_comm, sq] using hd
  rw [inv_pow]
  exact (congrArg _ hd').trans (by
    rw [mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hD), mul_one])

/-- **A functional on the string nets of a sphere that removes loops of the same colour around all
vertices at once is a multiple of the evaluation.** -/
theorem eq_smul_sphereEvaluation_of_loops_const {D V E F : Type} [Finite D]
    {M : CombinatorialMapB D V E F} (hM : M.HasGenus 0) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (φ : space k C M o base.1 →ₗ[k] k)
    (h : ∀ A : C, φ ∘ₗ loops k M o base.1 (fun _ => A) =
      PivotalCategoryB.scalarDim k A ^ Nat.card V • φ) :
    φ = φ (emptyNet k M o base.1) •
      (sphereEvaluation k M hM o base ∘ₗ toClosed k C M o base.1) := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hφ := comp_noncommProd_plaquette_of_loops_const k M o base.2 φ h
  have hker : crossRelations k C M o base.1 ≤ LinearMap.ker φ := by
    rw [crossRelations_eq_loopRelations k C M o base.1 base.2,
      ← ker_noncommProd_plaquette k M o base.1 base.2]
    exact fun x hx => (LinearMap.congr_fun hφ x).symm.trans ((congrArg φ hx).trans (map_zero φ))
  let q : closedSpace k C M o base.1 →ₗ[k] k := (crossRelations k C M o base.1).liftQ φ hker
  have hex := existsUnique_sphereFunctional k hM (isTrivialNet_emptyNet k (C := C) M o base.1)
  have h1 : sphereEvaluation k M hM o base (toClosed k C M o base.1 (emptyNet k M o base.1)) = 1 :=
    hex.exists.choose_spec
  have hq (x : space k C M o base.1) : q (toClosed k C M o base.1 x) = φ x := rfl
  have hu := hex.unique h1 (y₂ := q + (1 - φ (emptyNet k M o base.1)) •
    sphereEvaluation k M hM o base) (by simp [h1, hq])
  ext x
  have hx := LinearMap.congr_fun hu (toClosed k C M o base.1 x)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, hq]
    at hx ⊢
  linear_combination -hx

end Sphere

end StringNet
