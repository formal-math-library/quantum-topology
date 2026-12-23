import Canon.Other.Proofs.Category.Fusion.GlobalDim
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.SquaredNorm
import Canon.Other.Proofs.Lemmas.Category.TwoSidedDual.Turn
import Canon.Other.Proofs.Lemmas.Algebra.TotallyPositive

/-!
# The global dimension is an eigenvalue of a positive definite integer matrix

For each simple object an isomorphism with the double dual can be chosen whose two quantum traces
agree. The traces of turning on the spaces of morphisms between simple objects and their tensor
products are then integers, which form matrices with the vector of these traces as a common
eigenvector of them and of their transposes. The global dimension is the eigenvalue of the sum of
the products of each matrix with its transpose, so it is a totally positive algebraic integer,
in particular not zero.
-/

open CategoryTheory MonoidalCategory ExactPairing Module

namespace Canon

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

include k

omit [IsAlgClosed k] in
/-- The dual of a simple object of a fusion category is simple. -/
theorem simple_rightDual_of_fusion (X : C) [Simple X] : Simple (Xᘁ : C) :=
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  simple_of_idempotents (rightDual_id_ne_zero (id_nonzero X))
    (rightDual_idempotents (idempotent_of_simple X))

/-- The left quantum trace of an isomorphism of a simple object with its double dual is not
zero. -/
theorem leftQuantumTrace_ne_zero_of_simple (X : C) [Simple X] (ψ : X ≅ (Xᘁ)ᘁ) :
    leftQuantumTrace ψ.hom ≠ 0 := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have := simple_unit k (C := C)
  have hη : η_ X Xᘁ ≠ 0 := fun h => id_nonzero X <| by
    have h2 : 𝟙 X = (λ_ X).inv ≫ η_ X Xᘁ ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom := by
      rw [evaluation_coevaluation_assoc]; simp
    rw [h2, h]
    simp
  have := mono_of_nonzero_from_simple hη
  obtain ⟨r, hr⟩ := exists_retraction_of_simple (η_ X Xᘁ)
  let e := tensorRightHomEquiv X Xᘁ (Xᘁ)ᘁ (𝟙_ C)
  let u := e r ≫ (λ_ _).hom
  have hr' : r = u ▷ (Xᘁ : C) ≫ ε_ Xᘁ (Xᘁ)ᘁ := e.injective <| by
    rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
    simp [u]
  have hu : u = endScalar k (u ≫ ψ.inv) • ψ.hom := by
    rw [← Category.id_comp ψ.hom, ← Linear.smul_comp, endScalar_smul_id, Category.assoc,
      ψ.inv_hom_id, Category.comp_id]
  intro h0
  refine id_nonzero (𝟙_ C) ?_
  rw [← hr, hr', hu, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  rw [show η_ X Xᘁ ≫ ψ.hom ▷ (Xᘁ : C) ≫ ε_ Xᘁ (Xᘁ)ᘁ = 0 from h0, smul_zero]

/-- The right quantum trace of the inverse of an isomorphism of a simple object with its double
dual is not zero. -/
theorem rightQuantumTrace_ne_zero_of_simple (X : C) [Simple X] (ψ : X ≅ (Xᘁ)ᘁ) :
    rightQuantumTrace ψ.inv ≠ 0 := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have := simple_unit k (C := C)
  have hε : ε_ X Xᘁ ≠ 0 := fun h => id_nonzero X <| by
    have h2 : 𝟙 X = (λ_ X).inv ≫ η_ X Xᘁ ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom := by
      rw [evaluation_coevaluation_assoc]; simp
    rw [h2, h]
    simp
  have := epi_of_nonzero_to_simple hε
  obtain ⟨s, hs⟩ := exists_section_of_simple (ε_ X Xᘁ)
  let e := tensorLeftHomEquiv (𝟙_ C) Xᘁ (Xᘁ)ᘁ X
  let u := (ρ_ _).inv ≫ e.symm s
  have hs' : s = η_ Xᘁ (Xᘁ)ᘁ ≫ (Xᘁ : C) ◁ u := e.symm.injective <| by
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft]
    simp [u]
  have hu : u = endScalar k (ψ.hom ≫ u) • ψ.inv := by
    rw [← Category.comp_id ψ.inv, ← Linear.comp_smul, endScalar_smul_id, ← Category.assoc,
      ψ.inv_hom_id, Category.id_comp]
  intro h0
  refine id_nonzero (𝟙_ C) ?_
  rw [← hs, hs', hu, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp,
    Category.assoc]
  rw [show η_ Xᘁ (Xᘁ)ᘁ ≫ (Xᘁ : C) ◁ ψ.inv ≫ ε_ X Xᘁ = 0 from h0, smul_zero]

/-- Every simple object has an isomorphism with its double dual whose two traces agree. -/
theorem exists_balanced_doubleDual_iso (X : C) [Simple X] :
    ∃ ψ : X ≅ (Xᘁ)ᘁ, leftQuantumTrace ψ.hom = rightQuantumTrace ψ.inv := by
  obtain ⟨ψ⟩ := nonempty_doubleDual_iso k X
  have hl : endScalar k (leftQuantumTrace ψ.hom) ≠ 0 := fun h =>
    leftQuantumTrace_ne_zero_of_simple k X ψ
      ((endScalar_eq_iff.1 h).trans (zero_smul k _))
  have hr : endScalar k (rightQuantumTrace ψ.inv) ≠ 0 := fun h =>
    rightQuantumTrace_ne_zero_of_simple k X ψ
      ((endScalar_eq_iff.1 h).trans (zero_smul k _))
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq
    (endScalar k (rightQuantumTrace ψ.inv) / endScalar k (leftQuantumTrace ψ.hom)) two_pos
  have hc0 : c ≠ 0 := fun h => by
    subst h
    rw [zero_pow two_ne_zero] at hc
    exact div_ne_zero hr hl hc.symm
  refine ⟨⟨c • ψ.hom, c⁻¹ • ψ.inv, by simp [smul_smul, hc0], by simp [smul_smul, hc0]⟩, ?_⟩
  calc
    leftQuantumTrace (c • ψ.hom) = c • leftQuantumTrace ψ.hom := by simp [leftQuantumTrace]
    _ = c⁻¹ • rightQuantumTrace ψ.inv := by
      rw [← endScalar_smul_id (k := k) (leftQuantumTrace ψ.hom),
        ← endScalar_smul_id (k := k) (rightQuantumTrace ψ.inv), smul_smul, smul_smul]
      congr 1
      rw [← (eq_div_iff hl).1 hc]
      field_simp
    _ = rightQuantumTrace (c⁻¹ • ψ.inv) := by simp [rightQuantumTrace]

open scoped Matrix in
variable (C) in
/-- In characteristic zero there are integer matrices `n i`, indexed by the simple classes, with
the row of the unit class invertible, and a vector without zero entries which is an eigenvector
of each of them and of its transpose, for the same eigenvalue, namely its own entry; the sum of
the squares of the entries is the global dimension. -/
theorem exists_integer_fusion_eigenvector [CharZero k] [Fintype (SimpleClass C)] :
    ∃ (n : SimpleClass C → SimpleClass C → SimpleClass C → ℤ) (d : SimpleClass C → k)
      (i₀ : SimpleClass C),
      (∀ j, d j ≠ 0) ∧ globalDim k C = ∑ i, d i * d i ∧
      (∀ i j, d i * d j = ∑ l, (n i j l : k) * d l) ∧
      (∀ i l, d i * d l = ∑ j, (n i j l : k) * d j) ∧
      (∀ j l, j ≠ l → n i₀ j l = 0) ∧ ∀ j, n i₀ j j ≠ 0 := by
  classical
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have := simple_unit k (C := C)
  have hsplit := isSplittingFamily_simpleRep k (C := C)
  choose ψ hψ using fun s : SimpleClass C => exists_balanced_doubleDual_iso k s.rep
  let _P : ∀ s : SimpleClass C, ExactPairing (s.repᘁ : C) s.rep :=
    fun s => exactPairingCongrRight (ψ s)
  have hsimple : ∀ s : SimpleClass C, Simple (s.repᘁ : C) :=
    fun s => simple_rightDual_of_fusion k s.rep
  have hloop : ∀ s : SimpleClass C,
      TwoSidedDual.loopLeft (s.repᘁ : C) (𝟙 s.rep) = leftQuantumTrace (ψ s).hom := fun s => by
    simp [TwoSidedDual.loopLeft, leftQuantumTrace]
    rfl
  have hloop' : ∀ s : SimpleClass C,
      TwoSidedDual.loopRight (s.repᘁ : C) (𝟙 s.rep) = rightQuantumTrace (ψ s).inv := fun s => by
    show (η_ (s.repᘁ : C) ((s.repᘁ)ᘁ) ≫ _ ◁ (ψ s).inv) ≫ _ ◁ 𝟙 s.rep ≫ ε_ _ _ = _
    simp [rightQuantumTrace]
  have hbal : ∀ s : SimpleClass C, TwoSidedDual.IsBalanced s.rep (s.repᘁ : C) := fun s =>
    TwoSidedDual.isBalanced_of_hasScalarEnd k (by rw [hloop, hloop', hψ])
  have hswap : ∀ s : SimpleClass C,
      TwoSidedDual.loopLeft s.rep (𝟙 (s.repᘁ : C)) =
        TwoSidedDual.loopLeft (s.repᘁ : C) (𝟙 s.rep) := fun s => by
    rw [hbal s (𝟙 _)]
    simp [TwoSidedDual.loopLeft, TwoSidedDual.loopRight]
  have hbal' : ∀ s : SimpleClass C, TwoSidedDual.IsBalanced (s.repᘁ : C) s.rep := fun s => by
    have := hsimple s
    refine TwoSidedDual.isBalanced_of_hasScalarEnd k ?_
    rw [hswap]
    simp [TwoSidedDual.loopLeft, TwoSidedDual.loopRight]
  let d : SimpleClass C → k := fun s => TwoSidedDual.loopScalar k (s.repᘁ : C) (𝟙 s.rep)
  have hd : ∀ s, d s ≠ 0 := fun s h =>
    leftQuantumTrace_ne_zero_of_simple k s.rep (ψ s)
      ((endScalar_eq_iff.1 (show endScalar k (leftQuantumTrace (ψ s).hom) = 0 by
        rw [← hloop]; exact h)).trans (zero_smul k _))
  have hdim : globalDim k C = ∑ i, d i * d i := by
    rw [globalDim]
    refine Finset.sum_congr (by ext; simp) fun s _ => ?_
    rw [squaredNorm_eq k s.rep (ψ s), squaredNormOf, ← hψ s, ← hloop]
    rfl
  let T : ∀ i j l : SimpleClass C, (l.rep ⟶ i.rep ⊗ j.rep) →ₗ[k] (l.rep ⟶ i.rep ⊗ j.rep) :=
    fun i j l =>
      TwoSidedDual.turnHom k (l.repᘁ : C) ((j.repᘁ : C) ⊗ (i.repᘁ : C))
  have hinv : ∀ i j l f, T i j l (T i j l f) = f := fun i j l f =>
    TwoSidedDual.turn_turn k (hbal l) ((hbal i).tensor (hbal j)) (hd l)
      (fun h hh => by
        by_contra hne
        have := mono_of_nonzero_from_simple hne
        obtain ⟨r, hr⟩ := exists_retraction_of_simple h
        exact id_nonzero l.rep (hr ▸ hh r)) f
  have hint : ∀ i j l, ∃ z : ℤ, LinearMap.trace k (l.rep ⟶ i.rep ⊗ j.rep) (T i j l) = z ∧
      (finrank k (l.rep ⟶ i.rep ⊗ j.rep) = 1 → z ≠ 0) := fun i j l => by
    obtain ⟨r, hr⟩ := exists_trace_eq_of_involutive (T i j l) (hinv i j l)
    exact ⟨_, hr, fun h => by rw [h]; omega⟩
  choose n hn hn1 using hint
  have hdec : ∀ U : C, ∃ (π : ∀ s : SimpleClass C, Fin (finrank k (s.rep ⟶ U)) → (U ⟶ s.rep))
      (ι' : ∀ s : SimpleClass C, Fin (finrank k (s.rep ⟶ U)) → (s.rep ⟶ U)),
      ∑ s, ∑ a, π s a ≫ ι' s a = 𝟙 U := fun U => by
    obtain ⟨π, ι', htot, -⟩ :=
      hsplit.exists_total U Finset.univ fun s hs => absurd (Finset.mem_univ s) hs
    refine ⟨fun s a => π ⟨⟨s, Finset.mem_univ s⟩, a⟩, fun s a => ι' ⟨⟨s, Finset.mem_univ s⟩, a⟩, ?_⟩
    rw [← htot, Fintype.sum_sigma, ← Finset.sum_coe_sort Finset.univ]
  obtain ⟨e⟩ := SimpleClass.rep_mk (𝟙_ C)
  let i₀ := SimpleClass.mk (𝟙_ C)
  let E : ∀ j l : SimpleClass C, (l.rep ⟶ i₀.rep ⊗ j.rep) ≃ₗ[k] (l.rep ⟶ j.rep) :=
    fun j l => Linear.homCongr k (Iso.refl _) (whiskerRightIso e j.rep ≪≫ λ_ j.rep)
  refine ⟨n, d, i₀, hd, hdim, fun i j => ?_, fun i l => ?_, fun j l hjl => ?_, fun j => ?_⟩
  · obtain ⟨π, ι', htot⟩ := hdec (i.rep ⊗ j.rep)
    have := TwoSidedDual.loopScalar_id_eq_sum_into (U' := (j.repᘁ : C) ⊗ (i.repᘁ : C)) k
      (fun s : SimpleClass C => s.rep) (fun s => (s.repᘁ : C)) hsplit.eq_zero π ι' htot
    rw [TwoSidedDual.loopScalar_tensor_id] at this
    rw [this]
    exact Finset.sum_congr rfl fun s _ => by rw [← hn i j s]
  · obtain ⟨π, ι', htot⟩ := hdec ((i.repᘁ : C) ⊗ l.rep)
    have := TwoSidedDual.loopScalar_id_eq_sum_out (U' := (l.repᘁ : C) ⊗ i.rep) k
      ((hbal' i).tensor (hbal l))
      (fun s : SimpleClass C => s.rep) (fun s => (s.repᘁ : C)) hbal hsplit.eq_zero π ι' htot
    rw [TwoSidedDual.loopScalar_tensor_id] at this
    have hi : TwoSidedDual.loopScalar k i.rep (𝟙 (i.repᘁ : C)) = d i :=
      congrArg (endScalar k) (hswap i)
    rw [hi] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hn i j l]
    congr 1
    let Φ : (l.rep ⟶ i.rep ⊗ j.rep) ≃ₗ[k] ((i.repᘁ : C) ⊗ l.rep ⟶ j.rep) :=
      { (tensorLeftHomEquiv l.rep i.rep (i.repᘁ : C) j.rep).symm with
        map_add' := fun f g => by simp [tensorLeftHomEquiv]
        map_smul' := fun c f => by simp [tensorLeftHomEquiv] }
    have hconj : TwoSidedDual.turnHom k ((l.repᘁ : C) ⊗ i.rep) (j.repᘁ : C) =
        Φ.conj (T i j l) := by
      refine LinearMap.ext fun f => ?_
      obtain ⟨g, rfl⟩ := Φ.surjective f
      rw [LinearEquiv.conj_apply_apply, Φ.symm_apply_apply]
      exact (TwoSidedDual.bendLeft_turn g).symm
    rw [hconj, LinearMap.trace_conj']
  · have : Subsingleton (l.rep ⟶ i₀.rep ⊗ j.rep) := ⟨fun f g => (E j l).injective <| by
      rw [hsplit.eq_zero l j hjl.symm (E j l f), hsplit.eq_zero l j hjl.symm (E j l g)]⟩
    have h0 : T i₀ j l = 0 := LinearMap.ext fun f => Subsingleton.elim _ _
    have := hn i₀ j l
    rw [h0, map_zero, eq_comm, Int.cast_eq_zero] at this
    exact this
  · refine hn1 i₀ j j ?_
    rw [(E j j).finrank_eq]
    exact hsplit.finrank_end_eq_one j

open scoped Matrix in
variable (C) in
/-- The global dimension is an eigenvalue of `Nᵀ * N` for an integer matrix `N` that is injective
over the complex numbers. -/
theorem exists_integer_gram_eigenvector [CharZero k] [Fintype (SimpleClass C)] :
    ∃ (N : Matrix (SimpleClass C × SimpleClass C) (SimpleClass C) ℤ) (d : SimpleClass C → k),
      d ≠ 0 ∧ Function.Injective (N.map (Int.castRingHom ℂ)).mulVec ∧
        (Nᵀ * N).map (Int.castRingHom k) *ᵥ d = globalDim k C • d := by
  classical
  obtain ⟨n, d, i₀, hd, hdim, h₁, h₂, hoff, hdiag⟩ := exists_integer_fusion_eigenvector k C
  refine ⟨Matrix.of fun il j => n il.1 j il.2, d, fun h => hd i₀ (congrFun h i₀),
    fun v w hvw => funext fun j => ?_, ?_⟩
  · have h := congrFun hvw (i₀, j)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, eq_intCast] at h
    rw [Finset.sum_eq_single j (fun m _ hm => by rw [hoff m j hm, Int.cast_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h),
      Finset.sum_eq_single j (fun m _ hm => by rw [hoff m j hm, Int.cast_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h)] at h
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (hdiag j)) h
  · rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.of_apply, eq_intCast, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    calc ∑ i, ∑ l, (n i j l : k) * ∑ m, (n i m l : k) * d m
        = ∑ i, d i * ∑ l, (n i j l : k) * d l := by
          simp only [← h₂, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      _ = globalDim k C * d j := by
          rw [hdim, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [← h₁, mul_assoc]

/-- The global dimension is an algebraic integer. -/
theorem isIntegral_globalDim [CharZero k] : IsIntegral ℤ (globalDim k C) := by
  classical
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨N, d, hd, -, hN⟩ := exists_integer_gram_eigenvector k C
  exact ⟨_, Matrix.charpoly_monic _, aeval_charpoly_eq_zero_of_mulVec_eq_smul _ hd hN⟩

/-- The global dimension is totally positive. -/
theorem isTotallyPositive_globalDim [CharZero k] : IsTotallyPositive (globalDim k C) := by
  classical
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨N, d, hd, hinj, hN⟩ := exists_integer_gram_eigenvector k C
  exact isTotallyPositive_of_mulVec_eq_smul N hinj hd hN

/-- The global dimension is not zero. -/
theorem globalDim_ne_zero_of_charZero [CharZero k] : globalDim k C ≠ 0 := fun h => by
  have := ((isTotallyPositive_globalDim k (C := C)).2 0 (by simp [h])).2
  simp at this

end Canon
