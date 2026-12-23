import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ExtremalFamily
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.LatticeSum
import Canon.Published3.QuantumGroup.UhHighestWeightModule

/-!
# Lattices of simple modules and highest weight modules

A `LatticeRep` with `IsSimpleLattice Λ l top` is a lattice over `k⟦ℏ⟧` in the simple module of
highest weight `l` of the quantum group over the Laurent series, whose basis vector `top` is a
highest weight vector.  For finite type this says that the official quantum group over `k⟦ℏ⟧` acts
on the lattice as on a highest weight module of weight `l` that `top` generates.

Both directions compare the lattice with its constant terms.  In one direction the constant terms of
the first column give a highest weight vector of the classical limit; it generates since the lattice
has the rank of the classical simple module.  In the other direction a module over the Laurent
series that a highest weight vector generates is simple, as its dimension is finite.

## Main result

* `isSimpleLattice_iff`: the two notions agree.
-/

noncomputable section

namespace Published3.Links.SimpleLattice

open PowerSeries Canon Canon.FormalQuantumGroup Canon.SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} {D : Canon.CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {d : I → kˣ}
  {n : ℕ} {Λ : LatticeRep D (1 : k) d n} {l : I → ℤ} {top : Fin n}

/-- The `E i` kill the highest weight vector of the lattice. -/
theorem matrixEntry_E (h : IsSimpleLattice Λ l top) (i : I) (a : Fin n) :
    matrixEntry a top (Λ.action (freeE i)) = 0 := by
  have h1 := congrFun (h.rep_E_mulVec i) a
  rw [Λ.rep_E, Matrix.mulVec_single_one, Matrix.col_apply, laurentMatrix_apply,
    Pi.zero_apply] at h1
  exact HahnSeries.ofPowerSeries_injective (h1.trans (map_zero _).symm)

/-- An element of the classical limit acts on a basis vector by the constant terms of a column. -/
theorem classicalRep_mk_single (Λ : LatticeRep D (1 : k) d n) (z : Free I k) (b : Fin n) :
    Λ.toMatrixRep.classicalRep (Classical.mk D.a k z) (Pi.single b 1) =
      fun a => coeff 0 (Λ.action z) a b := by
  rw [MatrixRep.classicalRep_mk, Matrix.mulVec_single_one]
  rfl

/-- At `ℏ = 0` the `E i` kill the highest weight vector. -/
theorem classicalRep_E (h : IsSimpleLattice Λ l top) (i : I) :
    Λ.toMatrixRep.classicalRep (Classical.E D.a k i) (Pi.single top 1) = 0 :=
  (classicalRep_mk_single Λ (freeE i) top).trans <| funext fun a => by
    simpa using congrArg (coeff 0) (matrixEntry_E h i a)

/-- At `ℏ = 0` the highest weight vector has the weight `l`. -/
theorem classicalRep_H (h : IsSimpleLattice Λ l top) (hD : D.IsFiniteType)
    (hl : D.weightLattice.IsDominant l) (i : I) :
    Λ.toMatrixRep.classicalRep (Classical.H D.a k i) (Pi.single top 1) =
      (l i : k) • Pi.single top 1 := by
  ext a
  rw [Λ.classicalRep_H, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne a top with rfl | ha
  · rw [(h.weight_spec hD hl).1]
  · simp [ha]

/-- The weight of a lattice in the module of a weight is dominant. -/
theorem isDominant (h : IsSimpleLattice Λ l top) : D.weightLattice.IsDominant l := by
  obtain ⟨e, -, he⟩ := h
  have := Module.Finite.equiv e.symm
  obtain ⟨hv, hE, -⟩ := QuantumGroup.generator_spec (D := D) (q := laurentParam (1 : k)) (l := l)
  refine QuantumGroup.isDominant_of_singular (laurentParam_pow_ne_one one_ne_zero)
    ⟨fun h0 => ?_, hv, hE⟩
  rw [h0, map_zero] at he
  exact one_ne_zero (α := LaurentSeries k) (by simpa using (congrFun he top).symm)

/-- At `ℏ = 0` the highest weight vector generates the representation. -/
theorem exists_coeff_zero_eq (h : IsSimpleLattice Λ l top) (hD : D.IsFiniteType)
    (hd : ∀ i, (d i : k) = D.d i) (hl : D.weightLattice.IsDominant l) (y : Fin n → k) :
    ∃ z : Free I k, (fun a => coeff 0 (Λ.action z) a top) = y := by
  classical
  have : CharZero k := algebraRat.charZero k
  obtain ⟨n₀, Λ₀, e₀, top₀, -, he₀, ht₀, hspan₀⟩ :=
    exists_latticeRep hD one_ne_zero (fun i => by rw [hd, one_mul]) hl
  have h₀ : IsSimpleLattice Λ₀ l top₀ := ⟨e₀, he₀, ht₀⟩
  have hn : n₀ = n := by
    obtain ⟨e, -⟩ := h
    simpa using (e₀.symm.trans e).finrank_eq
  let ρ : Classical D.a k →ₐ[k] Module.End k ((Fin n₀ → k) × (Fin n → k)) :=
    (LinearMap.prodMapAlgHom k _ _).comp
      (Λ₀.toMatrixRep.classicalRep.prod Λ.toMatrixRep.classicalRep)
  let v : (Fin n₀ → k) × (Fin n → k) := (Pi.single top₀ 1, Pi.single top 1)
  have hEv (i : I) : ρ (Classical.E D.a k i) v = 0 :=
    Prod.ext (classicalRep_E h₀ i) (classicalRep_E h i)
  have hHv (i : I) : ρ (Classical.H D.a k i) v = (l i : k) • v :=
    Prod.ext (classicalRep_H h₀ hD hl i) (classicalRep_H h hD hl i)
  let T : Submodule k ((Fin n₀ → k) × (Fin n → k)) :=
    Submodule.span k (Set.range fun w : List I => ρ (w.map (Classical.F D.a k)).prod v)
  have hF (i : I) : ∀ x ∈ T, ρ (Classical.F D.a k i) x ∈ T := by
    refine fun x hx => (Submodule.span_le.2 ?_ : T ≤ T.comap (ρ (Classical.F D.a k i))) hx
    rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span ⟨i :: w, by simp⟩
  have hw (w : List I) : ∀ i,
      ρ (Classical.H D.a k i) (ρ (w.map (Classical.F D.a k)).prod v) ∈ T ∧
        ρ (Classical.E D.a k i) (ρ (w.map (Classical.F D.a k)).prod v) ∈ T := by
    induction w with
    | nil =>
      intro i
      have h1 : v ∈ T := Submodule.subset_span ⟨[], by simp⟩
      simp only [List.map_nil, List.prod_nil, map_one, Module.End.one_apply, hHv, hEv]
      exact ⟨T.smul_mem _ h1, T.zero_mem⟩
    | cons j w ih =>
      intro i
      have h1 : ρ (w.map (Classical.F D.a k)).prod v ∈ T := Submodule.subset_span ⟨w, rfl⟩
      have hH := congrArg (fun u => ρ u (ρ (w.map (Classical.F D.a k)).prod v))
        (Classical.ad_H_F (a := D.a) (k := k) i j)
      simp only [ExpAdjoint.adjoint_apply, map_sub, map_mul, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, Module.End.mul_apply, sub_eq_iff_eq_add] at hH
      simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
      refine ⟨?_, ?_⟩
      · rw [hH]
        exact add_mem (T.smul_mem _ (hF j _ h1)) (hF j _ (ih i).1)
      · rcases eq_or_ne i j with rfl | hij
        · have hE := congrArg (fun u => ρ u (ρ (w.map (Classical.F D.a k)).prod v))
            (Classical.ad_E_F_self (a := D.a) (k := k) i)
          simp only [ExpAdjoint.adjoint_apply, map_sub, map_mul, LinearMap.sub_apply,
            Module.End.mul_apply, sub_eq_iff_eq_add] at hE
          rw [hE]
          exact add_mem (ih i).1 (hF i _ (ih i).2)
        · have hE := congrArg (fun u => ρ u (ρ (w.map (Classical.F D.a k)).prod v))
            (Classical.ad_E_F_ne (a := D.a) (k := k) hij)
          simp only [ExpAdjoint.adjoint_apply, map_sub, map_mul, LinearMap.sub_apply,
            Module.End.mul_apply, map_zero, LinearMap.zero_apply, sub_eq_zero] at hE
          rw [hE]
          exact hF j _ (ih i).2
  have hE (i : I) : ∀ x ∈ T, ρ (Classical.E D.a k i) x ∈ T := by
    refine fun x hx => (Submodule.span_le.2 ?_ : T ≤ T.comap (ρ (Classical.E D.a k i))) hx
    rintro _ ⟨w, rfl⟩
    exact (hw w i).2
  let π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k ((Fin n₀ → k) × (Fin n → k)) :=
    (ρ : Classical D.a k →ₗ⁅k⁆ _).comp (Classical.serreToClassical D k)
  have hπH (i : I) : π (genH k (Matrix.of D.a) i) = ρ (Classical.H D.a k i) :=
    congrArg ρ (Classical.serreToClassical_gen D k (.H i))
  have hπE (i : I) : π (genE k (Matrix.of D.a) i) = ρ (Classical.E D.a k i) :=
    congrArg ρ (Classical.serreToClassical_gen D k (.E i))
  have hπF (i : I) : π (genF k (Matrix.of D.a) i) = ρ (Classical.F D.a k i) :=
    congrArg ρ (Classical.serreToClassical_gen D k (.F i))
  have hsnd (u : Classical D.a k) (x : (Fin n₀ → k) × (Fin n → k))
      (hx : x ∈ LinearMap.ker (LinearMap.snd k (Fin n₀ → k) (Fin n → k))) :
      ρ u x ∈ LinearMap.ker (LinearMap.snd k (Fin n₀ → k) (Fin n → k)) :=
    (congrArg (Λ.toMatrixRep.classicalRep u) hx).trans (map_zero _)
  have hbot : T ⊓ LinearMap.ker (LinearMap.snd k (Fin n₀ → k) (Fin n → k)) = ⊥ := by
    refine eq_bot_of_le_lowered hD π (v := v) (μ := fun i => (l i : k))
      (fun i => by rw [hπH, hHv])
      (WeightRepresentation.serreAction_mem π
        (fun i x hx => hπE i ▸ ⟨hE i x hx.1, hsnd _ x hx.2⟩)
        fun i x hx => hπF i ▸ ⟨hF i x hx.1, hsnd _ x hx.2⟩)
      (fun S hvS hS => inf_le_left.trans (Submodule.span_le.2 ?_)) fun h1 => ?_
    · rintro _ ⟨w, rfl⟩
      induction w with
      | nil => simpa using hvS
      | cons i w ih => simpa [hπF] using hS i _ ih
    · exact one_ne_zero (α := k) (by simpa [v] using congrFun (LinearMap.mem_ker.1 h1.2) top)
  have hword (w : List I) : (w.map (Classical.F D.a k)).prod =
      Classical.mk D.a k (w.map freeF).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  have hfst : T.map (LinearMap.fst k (Fin n₀ → k) (Fin n → k)) = ⊤ := by
    rw [← Λ₀.span_constantCoeff_word_eq_top hspan₀, Submodule.map_span, ← Set.range_comp]
    refine congrArg (fun f => Submodule.span k (Set.range f)) (funext fun w => ?_)
    rw [Function.comp_apply, hword]
    exact classicalRep_mk_single Λ₀ _ top₀
  have hsnd : T.map (LinearMap.snd k (Fin n₀ → k) (Fin n → k)) = ⊤ := by
    have h1 := LinearMap.injective_domRestrict_iff.2 (disjoint_iff.2 hbot)
    have h2 := Submodule.finrank_map_le (LinearMap.fst k (Fin n₀ → k) (Fin n → k)) T
    rw [hfst, finrank_top, Module.finrank_fin_fun] at h2
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj h1, Module.finrank_fin_fun]
    exact hn.symm.le.trans h2
  obtain ⟨x, hx, rfl⟩ : y ∈ T.map (LinearMap.snd k (Fin n₀ → k) (Fin n → k)) :=
    hsnd ▸ Submodule.mem_top
  have hle : T ≤ LinearMap.range (LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ
      (Classical.mk D.a k).toLinearMap) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨(w.map freeF).prod, (congrArg (fun u => ρ u v) (hword w)).symm⟩
  obtain ⟨z, rfl⟩ := hle hx
  exact ⟨z, (classicalRep_mk_single Λ z top).symm⟩

omit [Algebra ℚ k] in
/-- A submodule that contains every vector up to multiples of `ℏ` is everything. -/
theorem eq_top_of_forall_exists {N : Submodule k⟦X⟧ (Fin n → k⟦X⟧)}
    (h : ∀ w, ∃ y ∈ N, ∃ w', w = y + (X : k⟦X⟧) • w') : N = ⊤ := by
  refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {(X : k⟦X⟧)})
    Module.Finite.fg_top ?_ fun w _ => ?_)
  · rw [← PowerSeries.maximalIdeal_eq_span_X, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  · obtain ⟨y, hy, w', rfl⟩ := h w
    exact Submodule.add_mem_sup hy
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self X) Submodule.mem_top)

/-- The weights of the basis vectors, as a diagonal matrix, come from the quantum group. -/
theorem exists_rep_eq_diagonal (Λ : LatticeRep D (1 : k) d n) (i : I) :
    ∃ x, Λ.rep x = Matrix.diagonal fun a => (Λ.weight a i : LaurentSeries k) := by
  set q := laurentParam (1 : k)
  let v : ℤ → LaurentSeries k := fun m => (q ^ (D.d i * m) : (LaurentSeries k)ˣ)
  have hv : Function.Injective v := fun a b hab => by
    have h1 := injective_zpow_iff_not_isOfFinOrder.2 (fun hf => by
      obtain ⟨m, hm, em⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
      exact laurentParam_pow_ne_one (one_ne_zero (α := k)) m hm em) (Units.ext hab)
    exact mul_left_cancel₀ (by exact_mod_cast (D.d_pos i).ne') h1
  let p := Lagrange.interpolate (Finset.univ.image fun a => Λ.weight a i) v
    fun m => (m : LaurentSeries k)
  have hp (a : Fin n) : p.eval (v (Λ.weight a i)) = Λ.weight a i :=
    Lagrange.eval_interpolate_at_node _ hv.injOn (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  refine ⟨Polynomial.aeval (Canon.QuantumGroup.K (Finsupp.single i 1)) p, ?_⟩
  rw [← Polynomial.aeval_algHom_apply, Λ.rep_K]
  refine (Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom (LaurentSeries k)) _ p).trans
    (congrArg Matrix.diagonal (funext fun a => ?_))
  refine (Polynomial.aeval_algHom_apply (Pi.evalAlgHom (LaurentSeries k) _ a) _ p).symm.trans ?_
  rw [Polynomial.coe_aeval_eq_eval, Pi.evalAlgHom_apply, D.weightPairing_single, one_mul]
  exact hp a

/-- Every element of the free algebra acts on the Laurent series as an element of the quantum
group. -/
theorem exists_rep_eq (Λ : LatticeRep D (1 : k) d n) (z : Free I k) :
    ∃ x, Λ.rep x = laurentMatrix k (Fin n) (Λ.action z) := by
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨algebraMap (LaurentSeries k) _ (HahnSeries.C r), ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes, PowerSeries.algebraMap_apply, laurentMatrix_C,
      Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_map (map_zero _)]
    rfl
  | grade1 x =>
    rcases x with i | i | i
    · exact (exists_rep_eq_diagonal Λ i).imp fun x hx => hx.trans (by
        change _ = laurentMatrix k (Fin n) (Λ.action (freeH i))
        rw [Λ.action_H, laurentMatrix_C, Matrix.diagonal_map (map_zero _)]
        exact congrArg Matrix.diagonal (funext fun a => (map_intCast HahnSeries.C _).symm))
    · exact ⟨_, Λ.rep_E i⟩
    · exact ⟨_, Λ.rep_F i⟩
  | mul a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x * y, by rw [map_mul, hx, hy, map_mul, map_mul]⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, hx, hy, map_add, map_add]⟩

open Canon.QuantumGroup in
/-- If `top` has the weight `l`, is killed by the `E i` and generates the lattice modulo `ℏ`, then
the lattice is one of the simple module of highest weight `l`. -/
theorem isSimpleLattice_of_generated (hD : D.IsFiniteType) (hw : Λ.weight top = l)
    (hE : ∀ i a, matrixEntry a top (Λ.action (freeE i)) = 0)
    (hgen : ∀ w : Fin n → k⟦X⟧, ∃ (z : Free I k) (w' : Fin n → k⟦X⟧),
      w = (fun a => matrixEntry a top (Λ.action z)) + (X : k⟦X⟧) • w') :
    IsSimpleLattice Λ l top := by
  set q := laurentParam (1 : k)
  let _ : Module (Canon.QuantumGroup D.rootLattice q) (Fin n → LaurentSeries k) :=
    Module.compHom (Fin n → LaurentSeries k)
      ((Matrix.toLinAlgEquiv' (R := LaurentSeries k) (n := Fin n)).toAlgHom.comp Λ.rep).toRingHom
  have hsmul (x : Canon.QuantumGroup D.rootLattice q) (v : Fin n → LaurentSeries k) :
    x • v = (Λ.rep x).mulVec v := rfl
  have : IsScalarTower (LaurentSeries k) (Canon.QuantumGroup D.rootLattice q)
      (Fin n → LaurentSeries k) :=
    ⟨fun r x v => by rw [hsmul, hsmul, map_smul, Matrix.smul_mulVec]⟩
  have hv : Pi.single top 1 ∈ weightSpace D q (Fin n → LaurentSeries k) l :=
    mem_weightSpace_iff.2 fun i => funext fun b => by
      rw [hsmul, Λ.rep_K, Matrix.mulVec_diagonal]
      rcases eq_or_ne b top with rfl | hb
      · simp [hw, D.weightPairing_single, q]
      · simp [hb]
  have hv' (i : I) : (E i : Canon.QuantumGroup D.rootLattice q) •
      (Pi.single top 1 : Fin n → LaurentSeries k) = 0 := funext fun a => by
    rw [hsmul, Λ.rep_E, Matrix.mulVec_single_one, Matrix.col_apply, laurentMatrix_apply, hE]
    exact map_zero _
  have hspan : Submodule.span (Canon.QuantumGroup D.rootLattice q)
      {(Pi.single top 1 : Fin n → LaurentSeries k)} = ⊤ := by
    set S := Submodule.span (Canon.QuantumGroup D.rootLattice q)
      {(Pi.single top 1 : Fin n → LaurentSeries k)}
    let φ : (Fin n → k⟦X⟧) →ₗ[k⟦X⟧] Fin n → LaurentSeries k :=
      (Algebra.linearMap k⟦X⟧ (LaurentSeries k)).compLeft (Fin n)
    have htop : ((S.restrictScalars (LaurentSeries k)).restrictScalars k⟦X⟧).comap φ = ⊤ :=
      eq_top_of_forall_exists fun w => by
        obtain ⟨z, w', rfl⟩ := hgen w
        refine ⟨_, ?_, w', rfl⟩
        obtain ⟨x, hx⟩ := exists_rep_eq Λ z
        refine Submodule.mem_span_singleton.2 ⟨x, ?_⟩
        rw [hsmul, hx, Matrix.mulVec_single_one]
        rfl
    have hb (a : Fin n) : (Pi.single a 1 : Fin n → LaurentSeries k) ∈ S := by
      have h1 : Pi.single a (1 : k⟦X⟧) ∈
        ((S.restrictScalars (LaurentSeries k)).restrictScalars k⟦X⟧).comap φ :=
        htop ▸ Submodule.mem_top
      have h2 : φ (Pi.single a 1) = Pi.single a 1 := by
        ext b
        rcases eq_or_ne b a with rfl | h <;> simp [φ, *]
      exact h2 ▸ h1
    refine eq_top_iff.2 fun y _ => ?_
    rw [← Finset.univ_sum_single y]
    refine sum_mem fun a _ => ?_
    rw [← mul_one (y a), ← smul_eq_mul, Pi.single_smul]
    exact (S.restrictScalars (LaurentSeries k)).smul_mem (y a) (hb a)
  have hq := laurentParam_pow_ne_one (one_ne_zero (α := k))
  have h0 : (Pi.single top 1 : Fin n → LaurentSeries k) ≠ 0 := by simp
  have := isSimpleModule_of_generated hv hv' hspan hD hq h0
  obtain ⟨f⟩ := nonempty_equiv_dominantModule hq hD ⟨h0, hv, hv'⟩
  obtain ⟨hg, hg', hgen'⟩ := generator_spec (D := D) (q := q) (l := l)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (mem_span_of_mem_weightSpace hg hg' hgen' hD hq
    (smul_mem_weightSpace_map f.toLinearMap hv))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact h0 (f.map_eq_zero_iff.1 hc.symm)
  refine ⟨(f.symm.restrictScalars (LaurentSeries k)).trans (LinearEquiv.smulOfNeZero _ _ c hc0),
    fun x v => ?_, ?_⟩
  · change c • f.symm (x • v) = (Λ.rep x).mulVec (c • f.symm v)
    rw [map_smul, hsmul, Matrix.mulVec_smul]
  · exact (LinearMap.map_smul_of_tower f.symm.toLinearMap c _).symm.trans (f.symm_apply_eq.2 hc)

section Representation

open FormalQuantumCharacter (representation representation_equiv)

variable {C : QuantumGroup.CartanDatum I} (hd : ∀ i, (d i : k) = C.d i)
  (φ : MatrixRep C.toOther.a d n) (b : Fin n)

/-- The class of a series acts on a basis vector by a column of the value of the series. -/
theorem representation_mk_single (u : PowerSeries (Free I k)) :
    representation hd φ (FormalQuantumGroup.equiv C d hd (Canon.FormalQuantumGroup.mk _ d u))
      (Pi.single b 1) = fun a => matrixEntry a b (HAdic.extend φ.action u) := by
  rw [representation_equiv, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  rfl

/-- Modulo `ℏ` an element of the quantum group acts as an element of the free algebra. -/
theorem exists_representation_single (x : QuantumGroup.UhB k C (QuantumGroup.UhB.halfParameter k)) :
    ∃ (z : Free I k) (w : Fin n → k⟦X⟧), representation hd φ x (Pi.single b 1) =
      (fun a => matrixEntry a b (φ.action z)) + (X : k⟦X⟧) • w := by
  obtain ⟨x, rfl⟩ := (FormalQuantumGroup.equiv C d hd).surjective x
  obtain ⟨u, rfl⟩ := Canon.FormalQuantumGroup.mk_surjective x
  refine ⟨constantCoeff u, fun a => matrixEntry a b (HAdic.extend φ.action
    (PowerSeries.mk fun p => coeff (p + 1) u)), ?_⟩
  rw [representation_mk_single]
  conv_lhs => rw [u.eq_X_mul_shift_add_const]
  rw [map_add, HAdic.extend_X_mul, HAdic.extend_apply_C]
  refine funext fun a => PowerSeries.ext fun m => ?_
  rcases m with _ | m <;> simp [-coeff_zero_eq_constantCoeff, coeff_zero_X_mul, coeff_succ_X_mul,
    add_comm]

/-- The `E i` act on a basis vector by a column of their matrices. -/
theorem representation_E (i : I) :
    representation hd φ (QuantumGroup.UhB.E k C _ i) (Pi.single b 1) =
      fun a => matrixEntry a b (φ.action (freeE i)) := by
  rw [← FormalQuantumGroup.equiv_E hd]
  refine (representation_mk_single hd φ b _).trans ?_
  rw [HAdic.extend_apply_C]

/-- The `H i` act on a basis vector by its weight. -/
theorem representation_H (Λ : LatticeRep C.toOther (1 : k) d n) (i : I) :
    representation hd Λ.toMatrixRep (QuantumGroup.UhB.H k C _ i) (Pi.single b 1) =
      (Λ.weight b i : k⟦X⟧) • Pi.single b 1 := by
  rw [← FormalQuantumGroup.equiv_H hd]
  refine (representation_mk_single hd _ b _).trans ?_
  refine funext fun a => PowerSeries.ext fun m => ?_
  rw [HAdic.extend_apply_C, Λ.action_H, coeff_matrixEntry, Pi.smul_apply, smul_eq_mul,
    ← map_intCast (PowerSeries.C (R := k))]
  rcases eq_or_ne a b with rfl | hab
  · rcases m with _ | m <;> simp [-map_intCast, coeff_C]
  · rcases m with _ | m <;> simp [-map_intCast, coeff_C, hab]

/-- **Lattices of simple modules.**  For finite type, a representation over `k⟦ℏ⟧` is a lattice in
the simple module of highest weight `l` over the Laurent series, with the highest weight vector
`top`, if and only if it is a highest weight module of weight `l` that `top` generates. -/
theorem isSimpleLattice_iff {Λ : LatticeRep C.toOther (1 : k) d n} (hC : C.toOther.IsFiniteType) :
    IsSimpleLattice Λ l top ↔ DrinfeldJimbo.IsHighestWeightModule
      (representation hd Λ.toMatrixRep) l (Pi.single top 1) := by
  constructor
  · intro h
    have hl := isDominant h
    refine ⟨inferInstance, inferInstance, fun h0 => ?_, fun i => ?_, fun i => ?_, fun w => ?_⟩
    · exact one_ne_zero (α := k⟦X⟧) (by simpa using congrFun h0 top)
    · rw [representation_E]
      exact funext (matrixEntry_E h i)
    · rw [representation_H, (h.weight_spec hC hl).1]
    · have htop : LinearMap.range (LinearMap.applyₗ (Pi.single top 1) ∘ₗ
          (representation hd Λ.toMatrixRep).toLinearMap) = ⊤ :=
        eq_top_of_forall_exists fun w => by
          obtain ⟨z, hz⟩ := exists_coeff_zero_eq h hC hd hl fun a => coeff 0 (w a)
          have h1 (a : Fin n) : (X : k⟦X⟧) ∣ w a - matrixEntry a top (Λ.action z) :=
            X_dvd_iff.2 (by
              rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_matrixEntry,
                ← congrFun hz a, sub_self])
          choose w' hw' using h1
          refine ⟨_, ⟨FormalQuantumGroup.equiv C d hd (Canon.FormalQuantumGroup.mk _ d
            (PowerSeries.C z)), representation_mk_single hd _ top _⟩, w', funext fun a => ?_⟩
          rw [HAdic.extend_apply_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hw',
            add_sub_cancel]
      exact LinearMap.range_eq_top.1 htop w
  · rintro ⟨-, -, -, hE, hH, hgen⟩
    have : CharZero k⟦X⟧ := algebraRat.charZero k⟦X⟧
    refine isSimpleLattice_of_generated hC (funext fun i => Int.cast_injective (α := k⟦X⟧) ?_)
      (fun i a => ?_) fun w => ?_
    · simpa using congrFun ((representation_H hd top Λ i).symm.trans (hH i)) top
    · exact congrFun ((representation_E hd Λ.toMatrixRep top i).symm.trans (hE i)) a
    · obtain ⟨u, rfl⟩ := hgen w
      exact exists_representation_single hd _ top u

end Representation

end Published3.Links.SimpleLattice
