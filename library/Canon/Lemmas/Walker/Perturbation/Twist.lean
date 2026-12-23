/-
Twists of the SU(2)-representations of a surface group along a separating curve of genus one.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.TwistAutomorphism
import Canon.Lemmas.Walker.Perturbation.SmoothFamily

/-!
# Twists along a separating curve of genus one

Let `a`, `b` be standard generators of the group `Γ` of a closed surface and let `c = ⁅a i, b i⁆` be
the curve that cuts off a handle.  The twist at time `t` of a representation `ρ` of `Γ` in `SU(2)`
conjugates the values `ρ (a i)` and `ρ (b i)` by the element `twistPower t (ρ c)` of the
one-parameter subgroup of the traceless part of `ρ c`, and keeps the values of the other generators.
It keeps `ρ c`, so the twists form an isotopy, and it is the identity on reducible representations,
where `ρ c = 1`.

## Main definitions

* `ComparisonTheorems.Walker.handleTwist hab i`: the family of twists.

## Main results

* `ComparisonTheorems.Walker.isStratifiedIsotopy_handleTwist`: it is compatible with the stratification.
-/

open Matrix SU2Rep WittenVolume
open scoped ContDiff ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

/-! ### Conjugation of one handle of a tuple -/

section Group

variable {G H : Type*} [Group G] [Group H] {g : ℕ}

/-- The tuple `x` with the two members of the handle `i` conjugated by `h`. -/
def handleMove (i : Fin g) (h : G) (x : Fin g × Fin 2 → G) (p : Fin g × Fin 2) : G :=
  if p.1 = i then h * x p * h⁻¹ else x p

/-- Conjugating a handle by an element that commutes with its commutator keeps all commutators. -/
theorem handle_handleMove {i : Fin g} {h : G} {x : Fin g × Fin 2 → G}
    (hc : Commute h (handle x i)) : handle (handleMove i h x) = handle x := by
  funext k
  by_cases hk : k = i
  · subst hk
    have e : h * handle x k * h⁻¹ = handle x k := by rw [hc.eq, mul_inv_cancel_right]
    conv_rhs => rw [← e]
    simp [handle, handleMove, mul_assoc]
  · simp [handle, handleMove, hk]

/-- Conjugating a handle by an element that commutes with its commutator keeps the relator. -/
theorem relator_handleMove {i : Fin g} {h : G} {x : Fin g × Fin 2 → G}
    (hc : Commute h (handle x i)) (k : ℕ) : relator (handleMove i h x) k = relator x k := by
  rw [relator, relator, handle_handleMove hc]

/-- Successive conjugations of one handle. -/
theorem handleMove_handleMove (i : Fin g) (h k : G) (x : Fin g × Fin 2 → G) :
    handleMove i h (handleMove i k x) = handleMove i (h * k) x := by
  funext p
  by_cases hp : p.1 = i <;> simp [handleMove, hp, mul_assoc]

/-- Conjugating a handle by `1` does nothing. -/
theorem handleMove_one (i : Fin g) (x : Fin g × Fin 2 → G) : handleMove i 1 x = x := by
  funext p
  simp [handleMove]

/-- Conjugation of a handle commutes with homomorphisms. -/
theorem map_handleMove (φ : G →* H) (i : Fin g) (h : G) (x : Fin g × Fin 2 → G) :
    φ ∘ handleMove i h x = handleMove i (φ h) (φ ∘ x) := by
  funext p
  by_cases hp : p.1 = i <;> simp [handleMove, hp]

/-- The commutator of a handle commutes with homomorphisms. -/
theorem map_handle (φ : G →* H) (x : Fin g × Fin 2 → G) (i : Fin g) :
    φ (handle x i) = handle (φ ∘ x) i := by
  simp [handle]

end Group

/-! ### The twist flow of a handle -/

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- The twist flow of the handle `i` on tuples of elements of `SU(2)`. -/
def handleFlow (i : Fin g) (t : ℝ) (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ :=
  handleMove i (twistPower t (handle x i)) x

/-- The flow keeps the commutators of the handles. -/
theorem handle_handleFlow (i : Fin g) (t : ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) : handle (handleFlow i t x) = handle x :=
  handle_handleMove (commute_twistPower t _)

/-- The flow is additive in the time. -/
theorem handleFlow_add (i : Fin g) (s t : ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    handleFlow i (s + t) x = handleFlow i s (handleFlow i t x) := by
  conv_rhs =>
    rw [handleFlow, handle_handleFlow, handleFlow, handleMove_handleMove, ← twistPower_add]
  rfl

/-- At time zero the flow is the identity. -/
theorem handleFlow_zero (i : Fin g) (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    handleFlow i 0 x = x := by
  rw [handleFlow, twistPower_zero, handleMove_one]

/-- The twist at time `t` of a representation along the curve that cuts off the handle `i`. -/
def handleTwistHom (hab : IsStandardGenerators a b) (i : Fin g) (t : ℝ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : Γ →* specialUnitaryGroup (Fin 2) ℂ :=
  (hab.exists_hom_of_relator (x := handleFlow i t (ρ ∘ standardTuple a b))
    (by rw [handleFlow, relator_handleMove (commute_twistPower t _)]
        exact hab.relator_comp_eq_one ρ)).choose

/-- The values of a twisted representation on the standard generators. -/
theorem handleTwistHom_comp (hab : IsStandardGenerators a b) (i : Fin g) (t : ℝ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    handleTwistHom hab i t ρ ∘ standardTuple a b = handleFlow i t (ρ ∘ standardTuple a b) :=
  (hab.exists_hom_of_relator (x := handleFlow i t (ρ ∘ standardTuple a b))
    (by rw [handleFlow, relator_handleMove (commute_twistPower t _)]
        exact hab.relator_comp_eq_one ρ)).choose_spec

/-- The twists are additive in the time. -/
theorem handleTwistHom_add (hab : IsStandardGenerators a b) (i : Fin g) (s t : ℝ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    handleTwistHom hab i (s + t) ρ = handleTwistHom hab i s (handleTwistHom hab i t ρ) :=
  hab.hom_ext_tuple (by simp only [handleTwistHom_comp, handleFlow_add])

/-- At time zero the twist is the identity. -/
theorem handleTwistHom_zero (hab : IsStandardGenerators a b) (i : Fin g)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : handleTwistHom hab i 0 ρ = ρ :=
  hab.hom_ext_tuple (by rw [handleTwistHom_comp, handleFlow_zero])

/-- The twists of the representations of `Γ` along the curve `⁅a i, b i⁆` that cuts off the handle
`i`, a one-parameter group of permutations of `Hom(Γ, SU(2))`. -/
def handleTwist (hab : IsStandardGenerators a b) (i : Fin g) (t : ℝ) :
    Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) where
  toFun := handleTwistHom hab i t
  invFun := handleTwistHom hab i (-t)
  left_inv ρ := by rw [← handleTwistHom_add, neg_add_cancel, handleTwistHom_zero]
  right_inv ρ := by rw [← handleTwistHom_add, add_neg_cancel, handleTwistHom_zero]

/-- The values of a twisted representation on the standard generators. -/
theorem handleTwist_comp (hab : IsStandardGenerators a b) (i : Fin g) (t : ℝ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    handleTwist hab i t ρ ∘ standardTuple a b =
      handleMove i (twistPower t (handle (ρ ∘ standardTuple a b) i)) (ρ ∘ standardTuple a b) :=
  handleTwistHom_comp hab i t ρ

/-- The twists commute with conjugation. -/
theorem handleTwist_conj (hab : IsStandardGenerators a b) (i : Fin g) (t : ℝ)
    (k : specialUnitaryGroup (Fin 2) ℂ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    handleTwist hab i t (SU2Rep.conj k ρ) = SU2Rep.conj k (handleTwist hab i t ρ) := by
  refine hab.hom_ext_tuple ?_
  have hk : ∀ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ, SU2Rep.conj k σ ∘ standardTuple a b =
      (MulAut.conj k).toMonoidHom ∘ (σ ∘ standardTuple a b) := fun σ => rfl
  rw [handleTwist_comp, hk, hk, handleTwist_comp, map_handleMove, ← map_handle]
  exact congrArg (fun h => handleMove i h _) (twistPower_conj t k _)

/-- The one-parameter subgroup of the element `1` is trivial. -/
theorem twistPower_one (t : ℝ) : twistPower t (1 : specialUnitaryGroup (Fin 2) ℂ) = 1 := by
  refine Subtype.ext ?_
  show NormedSpace.exp ((t / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - star 1)) = 1
  rw [star_one, sub_self, smul_zero, NormedSpace.exp_zero]

/-- The twists fix the reducible representations. -/
theorem handleTwist_of_not_isIrreducible (hab : IsStandardGenerators a b) (i : Fin g) (t : ℝ)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : ¬IsIrreducible ρ) :
    handleTwist hab i t ρ = ρ := by
  refine hab.hom_ext_tuple ?_
  have hc : ∀ γ δ, ρ γ * ρ δ = ρ δ * ρ γ := by
    by_contra h
    push Not at h
    exact hρ ((forall_invariant_iff_exists_not_commute ρ).2 h)
  have h1 : handle (ρ ∘ standardTuple a b) i = 1 := by
    simp only [handle, Function.comp_apply]
    rw [hc, mul_assoc (ρ _), mul_inv_cancel, mul_one, mul_inv_cancel]
  rw [handleTwist_comp, h1, twistPower_one, handleMove_one]

/-! ### Smoothness -/

/-- The entries of a product of matrices with smooth entries are smooth. -/
theorem contDiff_entries_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Fin 2 → Fin 2 → ℂ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ fun z p q => ∑ r, A z p r * B z r q :=
  contDiff_pi.2 fun p => contDiff_pi.2 fun q => ContDiff.sum fun r _ =>
    (contDiff_pi.1 (contDiff_pi.1 hA p) r).mul (contDiff_pi.1 (contDiff_pi.1 hB r) q)

/-- The entries of `twistPower t γ` are a smooth function of the time and the entries of `γ`. -/
theorem exists_contDiff_twistPower :
    ∃ P : ℝ × (Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ P ∧
      ∀ t (γ : specialUnitaryGroup (Fin 2) ℂ),
        P (t, fun p q => γ.1 p q) = fun p q => (twistPower t γ).1 p q := by
  let := Matrix.linftyOpNormedRing (n := Fin 2) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin 2) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := Fin 2) (α := ℂ)
  let M : ℝ × (Fin 2 → Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    ∑ i, ∑ j, ((z.1 / 2 : ℝ) • (z.2 i j - conj (z.2 j i))) • Matrix.single i j (1 : ℂ)
  have he : ∀ i j, ContDiff ℝ ∞ fun z : ℝ × (Fin 2 → Fin 2 → ℂ) => z.2 i j := fun i j =>
    contDiff_pi.1 (contDiff_pi.1 contDiff_snd i) j
  have hM : ContDiff ℝ ∞ M := ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((contDiff_fst.div_const 2).smul ((he i j).sub
      (Complex.conjCLE.contDiff.comp (he j i)))).smul contDiff_const
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    AnalyticOnNhd.contDiff fun z _ => NormedSpace.exp_analytic z
  refine ⟨fun z p q => NormedSpace.exp (M z) p q, contDiff_pi.2 fun p => contDiff_pi.2 fun q =>
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun N => N p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ)).contDiff.comp (hexp.comp hM), fun t γ => ?_⟩
  have e : M (t, fun p q => γ.1 p q) = (t / 2 : ℝ) • (γ.1 - star γ.1) := by
    rw [Matrix.matrix_eq_sum_single ((t / 2 : ℝ) • (γ.1 - star γ.1))]
    simp [M, Matrix.smul_single, Matrix.star_apply]
  funext p q
  exact congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => (NormedSpace.exp N : Matrix _ _ ℂ) p q) e

/-- The letters of a group with standard generators, as one family, generate it. -/
theorem surjective_lift_standardTuple (hab : IsStandardGenerators a b) :
    Function.Surjective (FreeGroup.lift (standardTuple a b)) := by
  intro γ
  obtain ⟨w, rfl⟩ := hab.1 γ
  refine ⟨FreeGroup.lift (Sum.elim (fun i => FreeGroup.of (i, 0)) fun i => FreeGroup.of (i, 1)) w,
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift (standardTuple a b)).comp
      (FreeGroup.lift (Sum.elim (fun i => FreeGroup.of (i, 0)) fun i => FreeGroup.of (i, 1))))
      (FreeGroup.lift (Sum.elim a b)) ?_) w⟩
  rintro (i | i) <;> simp

/-- The twists form a smooth family. -/
theorem isSmoothFamily_handleTwist (hab : IsStandardGenerators a b) (i : Fin g) :
    IsSmoothFamily fun t ρ => handleTwist hab i t ρ := by
  rw [isSmoothFamily_iff_of_surjective (surjective_lift_standardTuple hab)]
  obtain ⟨P, hP, hPt⟩ := exists_contDiff_twistPower
  obtain ⟨C, hC, hCu⟩ := exists_contDiff_lift (handle (FreeGroup.of (α := Fin g × Fin 2)) i)
  have hc : ContDiff ℝ ∞ fun z : ℝ × (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) => P (z.1, C z.2) :=
    hP.comp (contDiff_fst.prodMk (hC.comp contDiff_snd))
  have hc' : ContDiff ℝ ∞ fun z : ℝ × (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) => P (-z.1, C z.2) :=
    hP.comp (contDiff_fst.neg.prodMk (hC.comp contDiff_snd))
  have hx : ∀ r, ContDiff ℝ ∞ fun z : ℝ × (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) => z.2 r := fun r =>
    contDiff_pi.1 contDiff_snd r
  refine ⟨fun z r => if r.1 = i then fun p q =>
      ∑ s, (∑ l, P (z.1, C z.2) p l * z.2 r l s) * P (-z.1, C z.2) s q else z.2 r,
    contDiff_pi.2 fun r => ?_, fun t ρ => funext fun r => ?_⟩
  · by_cases hr : r.1 = i
    · simpa only [hr, if_true] using contDiff_entries_mul (contDiff_entries_mul hc (hx r)) hc'
    · simpa only [hr, if_false] using hx r
  · have h1 := congrFun (handleTwist_comp hab i t ρ) r
    have h2 : FreeGroup.lift (fun r => ρ (standardTuple a b r))
        (handle (FreeGroup.of (α := Fin g × Fin 2)) i) = handle (ρ ∘ standardTuple a b) i := by
      rw [map_handle]
      exact congrArg (fun x => handle x i) (funext fun r => FreeGroup.lift_apply_of ..)
    have h3 : ∀ s : ℝ, P (s, C fun r p q => (ρ (standardTuple a b r)).1 p q) = fun p q =>
        (twistPower s (handle (ρ ∘ standardTuple a b) i)).1 p q := fun s => by
      rw [← hPt, ← h2]
      exact congrArg (fun e => P (s, e)) (hCu fun r => ρ (standardTuple a b r))
    have h4 : (twistPower t (handle (ρ ∘ standardTuple a b) i))⁻¹ =
        twistPower (-t) (handle (ρ ∘ standardTuple a b) i) :=
      inv_eq_of_mul_eq_one_left (by rw [← twistPower_add, neg_add_cancel, twistPower_zero])
    refine Eq.trans ?_ (congrArg (fun A p q => A.1 p q) h1).symm
    by_cases hr : r.1 = i
    · simp only [hr, if_true, handleMove, h3, h4]
      rfl
    · simp only [hr, if_false, handleMove]
      rfl

/-- **Twists along a separating curve of genus one form a stratified isotopy.** -/
theorem isStratifiedIsotopy_handleTwist (hab : IsStandardGenerators a b) (i : Fin g) :
    IsStratifiedIsotopy (handleTwist hab i) :=
  ⟨Equiv.ext fun ρ => handleTwistHom_zero hab i ρ, isSmoothFamily_handleTwist hab i,
    (isSmoothFamily_handleTwist hab i).reparam contDiff_neg, handleTwist_conj hab i,
    fun t _ => handleTwist_of_not_isIrreducible hab i t⟩

end ComparisonTheorems.Walker

end
