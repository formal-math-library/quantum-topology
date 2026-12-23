import Canon.MatrixFactorization.Equivariant.FibreOperator
import Canon.MatrixFactorization.Equivariant.Strict
import Canon.OblomkovRozansky.Convolution

/-!
# Examples of operators that descend along a projection

The identity descends with degree zero and no other, and induces the identity on the forms on the
fibre.  Multiplication by an odd generator descends with degree one towards the character of its
root.  Discarding all forms of positive degree does not descend, as it is not linear over the forms
of the base.
-/

noncomputable section

open OblomkovRozansky

namespace MatrixFactorization.FibreOperatorSanity

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}

/-- The representation on `ℂ` by a character. -/
abbrev charRep {H : Type} [Monoid H] (χ : H →* ℂ) : Representation ℂ H ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp χ

/-- Multiplication by the generator of a root descends with degree one towards a character by
which `μ` times the weight of the root is one. -/
theorem ext_isFibreOperator (P : BorelSpace.Projection S' S) (c : Root n (ℓ + 1))
    (χ : EquivGroup G n (ℓ + 1) →* ℂ)
    (hχ : ∀ s : StrongGroup G n (ℓ + 1),
      (s.2.2.2 : ℂ) * (rootWeight G c s : ℂ) * χ (strongIncl G n (ℓ + 1) s) = 1) :
    P.IsFibreOperator (1 : Representation ℂ (EquivGroup G n (ℓ + 1)) ℂ) (charRep χ)
      LinearMap.id LinearMap.id 1 (Forms.ext c) where
  mem _ hx := BorelSpace.ext_mem_cochains c hx
  add x y _ _ := Forms.ext_add c x y
  smul r x _ := Forms.ext_smul c r x
  weight s x _ := by
    have e : S'.formRep (charRep χ) s x =
        χ (strongIncl G n (ℓ + 1) s) •
          S'.formRep (1 : Representation ℂ (EquivGroup G n (ℓ + 1)) ℂ) s x := by
      funext T z
      simp [BorelSpace.formRep]
      ring
    rw [BorelSpace.formRep_ext, e, Forms.ext_smul, smul_smul, smul_smul, zpow_one, hχ, one_smul]
  parity x _ := by
    funext T z
    simp only [Forms.totalSign, Pi.smul_apply, Forms.ext_apply, LinearMap.id_coe, id_eq, zpow_one]
    split_ifs with h
    · rw [← Finset.card_erase_add_one h, pow_succ]
      simp only [smul_eq_mul]
      ring
    · simp
  linear α _ x _ := by
    have e : Forms.totalSign LinearMap.id (P.toMorphism.comap α) =
        P.toMorphism.comap (Forms.parityTwist 1 α) := by
      funext T z
      by_cases h : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy P.toMorphism.copies)
      · obtain ⟨U, rfl⟩ := h
        simp [Forms.totalSign, BorelSpace.Morphism.comap, Forms.comap_apply_map]
      · push Not at h
        simp [Forms.totalSign, BorelSpace.Morphism.comap,
          Forms.comap_apply_of_forall_ne _ _ h]
    rw [← e]
    exact Forms.ext_mul' _ _ (fun _ => rfl) c _ x

/-- The character of a root: the quotient of the diagonal entries at its row and its column. -/
def rootChar (c : Root n ℓ) : EquivGroup G n ℓ →* ℂ where
  toFun h := (h.2.1 c.copy : GL (Fin n) ℂ).val c.row c.row *
    ((h.2.1 c.copy)⁻¹ : borelSubgroup n).1.val c.col c.col
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, mul_inv_rev, borel_diag_mul]
    ring

/-- On the projection that forgets the middle copy of `𝒳_3`, the generator of a root descends
towards the character of that root. -/
theorem forget_middle_generator (c : Root n 3) :
    (proj13 n).IsFibreOperator (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ)
      (charRep (rootChar c)) LinearMap.id LinearMap.id 1 (Forms.ext c) :=
  ext_isFibreOperator (proj13 n) c (rootChar c) fun s => by
    show (s.2.2.2 : ℂ) * _ * ((borelDiag (s.2.1 c.copy) : GL (Fin n) ℂ).val c.row c.row *
      ((borelDiag (s.2.1 c.copy))⁻¹ : borelSubgroup n).1.val c.col c.col) = 1
    rw [eq_inv_of_mul_eq_one_right (borel_diag_mul_inv (borelDiag (s.2.1 c.copy)) c.col)]
    simp [rootWeight]
    field_simp

/-- The identity descends with degree zero and no other. -/
theorem id_degree (P : BorelSpace.Projection S' S) (z : S'.Point) (p : ℤ) :
    P.IsFibreOperator (1 : Representation ℂ (EquivGroup G n (ℓ + 1)) ℂ) 1
      LinearMap.id LinearMap.id p id ↔ p = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrFun (congrFun (h.weight (1, 1, 1, Units.mk0 2 two_ne_zero)
      (Forms.single ∅ fun _ => (1 : ℂ))
      (BorelSpace.single_mem_cochains _ (const_mem_regularMaps _))) ∅) z
    simp [BorelSpace.formRep, monomialWeight, Forms.single_apply_self] at this
    have h2 : ((2 : ℝ) : ℂ) ^ p = ((1 : ℝ) : ℂ) := by simpa using this.symm
    rw [← Complex.ofReal_zpow, Complex.ofReal_inj] at h2
    exact zpow_right_injective₀ two_pos (by norm_num) (h2.trans (zpow_zero 2).symm)
  · subst h
    exact ⟨fun _ h => h, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp,
      fun _ _ => by simp, fun _ _ _ _ => by simp⟩

/-- The identity induces the identity on the forms on the fibre. -/
theorem pushField_id (P : BorelSpace.Projection S' S) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W) (σ : W →ₗ[ℂ] W)
    (hQ : P.IsFibreOperator ρ ρ σ σ 0 id) (U : Finset (Root n ℓ)) (x : S.Point)
    (w : P.fibreModule ρ) :
    BorelSpace.Projection.pushField hQ U x w = if U = ∅ then w else 0 := by
  refine Subtype.ext ?_
  rw [BorelSpace.Projection.pushField_apply]
  funext V y
  simp only [BorelSpace.Projection.unflatten, id_eq, BorelSpace.Projection.fibreConst_join]
  split_ifs with h
  · subst h
    simp
  · simp

/-- Discarding the forms of positive degree does not descend when the base has a generator. -/
theorem degree_zero_part_not_isFibreOperator (P : BorelSpace.Projection S' S) (a : Root n ℓ)
    (z : S'.Point) :
    ¬ P.IsFibreOperator (1 : Representation ℂ (EquivGroup G n (ℓ + 1)) ℂ) 1
      LinearMap.id LinearMap.id 0 fun x => Forms.single ∅ (x ∅) := by
  intro h
  have e := congrFun (congrFun (h.linear (Forms.single {a} fun _ => 1)
    (BorelSpace.single_mem_cochains _ (const_mem_regularMaps _))
    (Forms.single ∅ fun _ => (1 : ℂ))
    (BorelSpace.single_mem_cochains _ (const_mem_regularMaps _)))
    {Root.mapCopy P.toMorphism.copies a}) z
  simp [Forms.comap_single, Forms.scalarMul_const, Forms.single_apply_self,
    Forms.single_apply_ne] at e

/-- Property. The composite of two operators that descend descends, and the degrees add. -/
theorem comp_isFibreOperator (P : BorelSpace.Projection S' S) {W W' W'' : Type} [AddCommGroup W]
    [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']
    {ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W}
    {ρ' : Representation ℂ (EquivGroup G n (ℓ + 1)) W'}
    {ρ'' : Representation ℂ (EquivGroup G n (ℓ + 1)) W''} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}
    {σ'' : W'' →ₗ[ℂ] W''} {p q : ℤ}
    {Q : (Finset (Root n (ℓ + 1)) → S'.Point → W) → Finset (Root n (ℓ + 1)) → S'.Point → W'}
    {Q' : (Finset (Root n (ℓ + 1)) → S'.Point → W') → Finset (Root n (ℓ + 1)) → S'.Point → W''}
    (hQ' : P.IsFibreOperator ρ' ρ'' σ' σ'' q Q') (hQ : P.IsFibreOperator ρ ρ' σ σ' p Q)
    (hσ : ∀ x ∈ S'.cochains W, Forms.totalSign σ x ∈ S'.cochains W) :
    P.IsFibreOperator ρ ρ'' σ σ'' (p + q) (Q' ∘ Q) where
  mem x hx := hQ'.mem _ (hQ.mem x hx)
  add x y hx hy := by
    simp only [Function.comp_apply, hQ.add x y hx hy,
      hQ'.add _ _ (hQ.mem x hx) (hQ.mem y hy)]
  smul c x hx := by simp only [Function.comp_apply, hQ.smul c x hx, hQ'.smul c _ (hQ.mem x hx)]
  weight s x hx := by
    have hm : S'.formRep ρ' s (Q x) ∈ S'.cochains W' := fun T =>
      Submodule.smul_mem _ _ (BorelSpace.mapRep_mem_regularMaps _ (hQ.mem x hx T))
    simp only [Function.comp_apply, hQ.weight s x hx, hQ'.smul _ _ hm,
      hQ'.weight s _ (hQ.mem x hx), smul_smul]
    rw [zpow_add₀ (Units.ne_zero _)]
  parity x hx := by
    have hn : Q (Forms.totalSign σ x) ∈ S'.cochains W' := hQ.mem _ (hσ x hx)
    simp only [Function.comp_apply, hQ'.parity _ (hQ.mem x hx), hQ.parity x hx,
      hQ'.smul _ _ hn, smul_smul]
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_comm]
  linear α hα x hx := by
    simp only [Function.comp_apply, hQ.linear α hα x hx,
      hQ'.linear _ (BorelSpace.parityTwist_mem_cochains p hα) _ (hQ.mem x hx)]
    congr 2
    funext U z
    simp only [Forms.parityTwist]
    rw [← mul_assoc, ← mul_pow, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_comm q p]

/-- Property. The induced field is the only one whose action on forms on the target with values in
invariant forms on the fibre is the operator. -/
theorem pushField_unique (P : BorelSpace.Projection S' S) {W W' : Type} [AddCommGroup W]
    [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W}
    {ρ' : Representation ℂ (EquivGroup G n (ℓ + 1)) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}
    (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) (hσρ' : ∀ h w, σ' (ρ' h w) = ρ' h (σ' w))
    (hσ : ∀ w, σ (σ w) = w) {p : ℤ}
    {Q : (Finset (Root n (ℓ + 1)) → S'.Point → W) → Finset (Root n (ℓ + 1)) → S'.Point → W'}
    (hQ : P.IsFibreOperator ρ ρ' σ σ' p Q) (g : S.Field (P.fibreModule ρ) (P.fibreModule ρ'))
    (hg : ∀ m ∈ S.cochains (P.fibreModule ρ),
      P.flattenFibre ρ' (S.act (P.fibreSign ρ σ hσρ) (P.fibreSign ρ' σ' hσρ') g m) =
        Q (P.flattenFibre ρ m)) :
    g = BorelSpace.Projection.pushField hQ :=
  BorelSpace.field_ext_of_const fun w => P.flattenFibre_injective ρ'
    ((hg _ (BorelSpace.const_mem_cochains w)).trans
      (BorelSpace.Projection.flatten_act_pushField hσρ hσρ' hσ hQ
        (BorelSpace.const_mem_cochains w)).symm)

/-- Example, from the source. For two factorizations of the potential of `𝒳_2` the differential
`d_ce + D + ∂` of their tensor product, with `d_ce` that of the middle copy alone, descends along
`π₁₃` with degree and parity one. -/
theorem convolution_differential
    (X Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    (proj13 n).IsFibreOperator (convolutionKernel X Y).rep (convolutionKernel X Y).rep
      (convolutionKernel X Y).sign (convolutionKernel X Y).sign 1 fun x =>
        (configurationSpace n 3).ceOn (convolutionKernel X Y).rep {(proj13 n).copy} x +
          (configurationSpace n 3).act (convolutionKernel X Y).sign (convolutionKernel X Y).sign
            (convolutionKernel X Y).diff x :=
  (proj13 n).isFibreOperator_inner (convolutionKernel X Y).rational
    (convolutionKernel X Y).sign_sign (convolutionKernel X Y).sign_rep
    (convolutionKernel X Y).homogeneous

/-- Non-example. The differential of all copies does not descend: it is not linear over the forms
of the target, whose generators it differentiates. -/
theorem ce_not_isFibreOperator {S₃ : BorelSpace G R₀ 3 (ℓ + 1)} {S₂ : BorelSpace G R₀ 3 ℓ}
    (P : BorelSpace.Projection S₃ S₂) (k : Fin ℓ) (z : S₃.Point) :
    ¬ P.IsFibreOperator (1 : Representation ℂ (EquivGroup G 3 (ℓ + 1)) ℂ) 1
      LinearMap.id LinearMap.id 1 (S₃.ce 1) := by
  intro h
  let a₁ : Root 3 ℓ := ⟨k, 0, 1, by decide⟩
  let a₂ : Root 3 ℓ := ⟨k, 1, 2, by decide⟩
  let b : Root 3 ℓ := ⟨k, 0, 2, by decide⟩
  have hone : Forms.single ∅ (fun _ => (1 : ℂ)) ∈ S₃.cochains ℂ := BorelSpace.const_mem_cochains _
  have hα : Forms.ext b (Forms.single ∅ fun _ => (1 : ℂ)) ∈ S₂.cochains ℂ :=
    BorelSpace.ext_mem_cochains b (BorelSpace.const_mem_cochains _)
  have e := h.linear _ hα _ hone
  simp only [BorelSpace.ce] at e
  rw [BorelSpace.ceOn_scalarMul isRationalRep_trivial _
    (P.toMorphism.comap_mem_cochains hα) hone, BorelSpace.ceOn_one] at e
  simp only [Forms.scalarMul, Forms.mul_zero, add_zero] at e
  rw [Forms.mul_single_empty] at e
  have hce := P.toMorphism.ce_comap (isRationalRep_trivial (R₀ := R₀)) hα
  rw [show P.toMorphism.pullRep (1 : Representation ℂ (EquivGroup G 3 ℓ) ℂ) = 1 from
    MonoidHom.one_comp _] at hce
  have e' := congrFun (congrFun e (({a₁, a₂} : Finset (Root 3 ℓ)).map
    (Root.mapCopy P.toMorphism.copies))) z
  rw [← BorelSpace.ce, hce] at e'
  simp only [BorelSpace.Morphism.comap, Forms.comap_apply_map, LinearMap.lsmul_apply, smul_eq_mul,
    mul_one, Pi.zero_apply] at e'
  have h12 : a₁ ≠ a₂ := fun e =>
    absurd (congrArg Root.row e : (0 : Fin 3) = 1) Fin.zero_ne_one
  have hj : (Finset.univ : Finset {j : Fin 3 // b.row < j ∧ j < b.col}) =
      {⟨1, show (0 : Fin 3) < 1 by decide, show (1 : Fin 3) < 2 by decide⟩} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ => Subtype.ext ?_⟩
    obtain ⟨⟨j, hj⟩, h1, h2⟩ := j
    simp only [b, Fin.lt_def] at h1 h2
    refine Fin.ext ?_
    simp at h1 h2 ⊢
    omega
  have hce₂ : S₂.ce (1 : Representation ℂ (EquivGroup G 3 ℓ) ℂ)
      (Forms.ext b (Forms.single ∅ fun _ => (1 : ℂ))) =
      -Forms.ext a₁ (Forms.ext a₂ (Forms.single ∅ fun _ => (1 : ℂ))) := by
    rw [BorelSpace.ce, BorelSpace.ceOn_ext_single_empty b (Finset.mem_univ _),
      Finset.sum_eq_zero fun a _ => ?_, zero_sub, hj, Finset.sum_singleton]
    have hl : S₂.lie (1 : Representation ℂ (EquivGroup G 3 ℓ) ℂ) a (fun _ => (1 : ℂ)) = 0 := by
      rw [BorelSpace.lie, show (fun t => S₂.mapRep (1 : Representation ℂ (EquivGroup G 3 ℓ) ℂ)
        (rootSubgroup a t) fun _ => (1 : ℂ)) = fun _ => fun _ => (1 : ℂ) from by funext t z; simp]
      exact curveDeriv_const _
    funext T z
    simp [hl, Forms.ext_apply, Forms.single]
  have hlt : a₁ < a₂ := Root.lt_iff.2 (Or.inr ⟨rfl, Or.inl (show (0 : Fin 3) < 1 by decide)⟩)
  rw [hce₂] at e'
  simp [Forms.ext_apply, Forms.single_apply_self, Finset.erase_eq_of_notMem, h12, hlt.not_gt,
    Forms.shuffle, Finset.filter_singleton] at e'

/-- Non-example. A generator does not descend towards the trivial character, in any degree: the
torus of its copy scales it. -/
theorem generator_not_invariant (P : BorelSpace.Projection S' S) (c : Root n (ℓ + 1))
    (z : S'.Point) (p : ℤ) :
    ¬ P.IsFibreOperator (1 : Representation ℂ (EquivGroup G n (ℓ + 1)) ℂ) 1
      LinearMap.id LinearMap.id p (Forms.ext c) := by
  intro h
  let s : StrongGroup G n (ℓ + 1) :=
    (1, Function.update 1 c.copy (Function.update 1 c.col (Units.mk0 2 two_ne_zero)), 1)
  have e := congrFun (congrFun (h.weight s (Forms.single ∅ fun _ => (1 : ℂ))
    (BorelSpace.const_mem_cochains _)) {c}) z
  simp [BorelSpace.formRep, monomialWeight, rootWeight, Forms.ext_apply, Forms.single_apply_self,
    Function.update_of_ne c.row_lt_col.ne, s] at e

end MatrixFactorization.FibreOperatorSanity

end
