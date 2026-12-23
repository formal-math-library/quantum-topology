/-
Twists along separating curves of genus one make two sets of representations meet cleanly.
-/
import Canon.Lemmas.Walker.Frames.Form
import Canon.Lemmas.Walker.Passage.Reducible
import Canon.Lemmas.Walker.Perturbation.Curves
import Canon.Lemmas.Walker.Perturbation.Duality
import Canon.Lemmas.Walker.Perturbation.Transvection

/-!
# Clean meetings by twists

Let `Q₁`, `Q₂` be two sets of representations of a surface group `Γ` in `SU(2)`, closed under
conjugation, whose normal vectors at an abelian representation form complex subspaces.  For all but
two times the twist of `Q₁` along a curve that cuts off a handle cuts the common normal vectors down
to those that vanish at this curve.  So the twists along finitely many such curves, at almost any
times, make the two sets meet cleanly.

## Main definitions

* `ComparisonTheorems.Walker.IsRegularAt Q χ`: the condition on the sets.
* `ComparisonTheorems.Walker.HandleCurve Γ g`: a curve that cuts off a handle.
* `ComparisonTheorems.Walker.twistProd T s`: the composite of the twists along finitely many such curves.
* `ComparisonTheorems.Walker.IsDetecting T`: the curves `T` detect all crossed homomorphisms.

## Main results

* `ComparisonTheorems.Walker.exists_normalVectors_twist_inter`: the effect of one twist.
* `ComparisonTheorems.Walker.exists_handleCurve_detecting`: finitely many curves suffice.
* `ComparisonTheorems.Walker.IsDetecting.exists_meetCleanly`: finitely many twists make meetings clean.
-/

open Matrix SU2Rep WittenVolume
open scoped ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ} {χ : Γ →* Circle}
  {Q Q₁ Q₂ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-! ### Sets with complex normal spaces -/

/-- The set `Q` of representations is closed under conjugation and contains the abelian
representation of `χ`, and its normal vectors there form a complex subspace. -/
structure IsRegularAt (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) (χ : Γ →* Circle) : Prop where
  /-- The set is closed under conjugation. -/
  conj_mem : ∀ k, ∀ ρ ∈ Q, SU2Rep.conj k ρ ∈ Q
  /-- The set contains the abelian representation. -/
  mem : abelianRep χ ∈ Q
  /-- The normal vectors form a complex subspace. -/
  exists_eq : ∃ L : Submodule ℂ (Γ → ℂ), normalVectors Q χ = L

/-- The velocities of conjugation are normal vectors. -/
theorem IsRegularAt.coboundary_mem (h : IsRegularAt Q χ) (c : ℂ) :
    (fun γ => c * ((χ γ : ℂ) ^ 2 - 1)) ∈ normalVectors Q χ := by
  have h1 := hasVelocity_conj (abelianRep χ) (su2Mat_mem 0 c.re c.im)
  refine ⟨_, _, fun t => h.conj_mem _ _ h.mem, ?_, h1, fun γ => ?_⟩
  · ext1 γ
    simp [su2Curve_zero, SU2Rep.conj]
  · have h2 : su2Mat 0 c.re c.im 0 1 = c := by simp [su2Mat, Complex.re_add_im]
    refine (?_ : _ = ((abelianRep χ γ).1 * su2Mat 0 c.re c.im * (abelianRep χ γ)⁻¹.1) 0 1 -
      su2Mat 0 c.re c.im 0 1)
    rw [abelianRep_mul_mul_inv_apply, h2]
    ring

/-- The normal vectors are orthogonal to each other for the hermitian form of every system of
standard generators. -/
theorem IsRegularAt.hermitianForm_eq_zero (h : IsRegularAt Q χ) (hab : IsStandardGenerators a b)
    {z w : Γ → ℂ} (hz : z ∈ normalVectors Q χ) (hw : w ∈ normalVectors Q χ) :
    hermitianForm a b χ z w = 0 := by
  have h0 : ∀ y ∈ normalVectors Q χ, hermitianMap a b χ y y = 0 := fun y hy =>
    hermitianForm_self_eq_zero (fun ρ _ => by rw [hab.commutatorProd_eq_one, map_one]) hy
  obtain ⟨L, hL⟩ := h.exists_eq
  rw [hL] at h0 hz hw
  have h1 := h0 _ (L.add_mem hz hw)
  have h2 := h0 _ (L.add_mem hz (L.smul_mem Complex.I hw))
  simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply, h0 z hz,
    h0 w hw, smul_eq_mul, Complex.conj_I] at h1 h2
  change hermitianMap a b χ w z = 0
  linear_combination h1 / 2 + Complex.I * h2 / 2 -
    (hermitianMap a b χ z w - hermitianMap a b χ w z) / 2 * Complex.I_sq

/-! ### One twist -/

/-- A curve that cuts off a handle of a surface with the group `Γ`: standard generators `a`, `b` of
`Γ` and the number `i` of the handle.  The curve is `⁅a i, b i⁆`. -/
structure HandleCurve (Γ : Type*) [Group Γ] (g : ℕ) where
  /-- The first generators of the handles. -/
  a : Fin g → Γ
  /-- The second generators of the handles. -/
  b : Fin g → Γ
  /-- They are standard generators. -/
  isStandardGenerators : IsStandardGenerators a b
  /-- The number of the handle. -/
  i : Fin g

namespace HandleCurve

variable (T : HandleCurve Γ g)

/-- The generators of the curve define the same fundamental class as `a`, `b`: all real 2-cocycles
have the same values on the two classes. -/
def IsPositive (a b : Fin g → Γ) : Prop :=
  ∀ f : TwoCocycle Γ, foxSum T.a T.b f.toFun = foxSum a b f.toFun

/-- The element of the group that the curve represents. -/
def curve : Γ := handle (standardTuple T.a T.b) T.i

/-- The twist of representations along the curve. -/
def twist (r : ℝ) : Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
  handleTwist T.isStandardGenerators T.i r

/-- The twists along a curve form a stratified isotopy. -/
theorem isStratifiedIsotopy_twist : IsStratifiedIsotopy T.twist :=
  isStratifiedIsotopy_handleTwist T.isStandardGenerators T.i

/-- The twists are additive in the time. -/
theorem twist_add (r s : ℝ) : T.twist (r + s) = T.twist r * T.twist s :=
  Equiv.ext (handleTwistHom_add T.isStandardGenerators T.i r s)

/-- The twist at time zero is the identity. -/
theorem twist_zero : T.twist 0 = 1 := T.isStratifiedIsotopy_twist.zero

/-- The image of a set under two successive twists. -/
theorem image_twist_twist (r s : ℝ) (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    T.twist r '' (T.twist s '' Q) = T.twist (r + s) '' Q := by
  rw [Set.image_image, twist_add]
  rfl

end HandleCurve

variable (T : HandleCurve Γ g)

/-- A twist moves the normal vectors by a transvection. -/
theorem HandleCurve.normalVectors_image_twist {e : Γ → ℂ} (he : IsHandleDirection T.a T.b T.i χ e)
    (r : ℝ) (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    normalVectors (T.twist r '' Q) χ =
      LinearMap.transvection (LinearMap.proj (φ := fun _ => ℂ) T.curve) ((r : ℂ) • e) ''
        normalVectors Q χ := by
  refine (normalVectors_image_handleTwist _ _ r he Q).trans (Set.image_congr fun z _ => ?_)
  funext γ
  simp [LinearMap.transvection.apply, HandleCurve.curve]
  ring

/-- Twists keep the conditions on a set. -/
theorem IsRegularAt.twist (h : IsRegularAt Q χ) (r : ℝ) : IsRegularAt (T.twist r '' Q) χ where
  conj_mem := by
    rintro k _ ⟨ρ, hρ, rfl⟩
    exact ⟨_, h.conj_mem k ρ hρ, T.isStratifiedIsotopy_twist.map_conj r k ρ⟩
  mem := ⟨_, h.mem, T.isStratifiedIsotopy_twist.map_reducible r (not_isIrreducible_abelianRep χ)⟩
  exists_eq := by
    obtain ⟨L, hL⟩ := h.exists_eq
    obtain ⟨e, he⟩ := exists_isHandleDirection T.isStandardGenerators T.i χ
    exact ⟨L.map (LinearMap.transvection (LinearMap.proj T.curve) ((r : ℂ) • e)), by
      rw [T.normalVectors_image_twist he, hL, Submodule.map_coe]⟩

/-- **A twist makes the intersection small.**  For all but two times the normal vectors that a
twisted set has in common with another one are the common normal vectors of the two given sets that
vanish at the curve of the twist. -/
theorem exists_normalVectors_twist_inter (h₁ : IsRegularAt Q₁ χ) (h₂ : IsRegularAt Q₂ χ) :
    ∃ s : ℝ, ∀ r : ℝ, r ≠ 0 → r ≠ s → normalVectors (T.twist r '' Q₁) χ ∩ normalVectors Q₂ χ =
      {z | z ∈ normalVectors Q₁ χ ∩ normalVectors Q₂ χ ∧ z T.curve = 0} := by
  obtain ⟨L₁, hL₁⟩ := h₁.exists_eq
  obtain ⟨L₂, hL₂⟩ := h₂.exists_eq
  obtain ⟨e, he⟩ := exists_isHandleDirection T.isStandardGenerators T.i χ
  have hv : ∀ z ∈ L₁, (hermitianMap T.a T.b χ).flip z e =
      -Complex.I * LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) T.curve z :=
    fun z hz => hermitianForm_handleDirection he (isCrossed_of_mem_normalVectors (hL₁.ge hz))
  obtain ⟨s, hs⟩ := exists_map_transvection_inf_eq (h := (hermitianMap T.a T.b χ).flip)
    (e := LinearMap.proj T.curve) (v := e) (κ := -Complex.I) (L₁ := L₁)
    (L₂ := L₂) (neg_ne_zero.2 Complex.I_ne_zero) (by simp) hv
    (fun z hz => by
      rw [← hv z hz]
      exact (hermitianForm_conj T.a T.b χ z e).symm)
    (by
      refine (hermitianForm_handleDirection he he.1).trans ?_
      rw [he.apply_handle, mul_zero])
    (fun z hz w hw => h₁.hermitianForm_eq_zero T.isStandardGenerators (hL₁.ge hz) (hL₁.ge hw))
    (fun z hz w hw => h₂.hermitianForm_eq_zero T.isStandardGenerators (hL₂.ge hz) (hL₂.ge hw))
  refine ⟨s, fun r hr hrs => ?_⟩
  rw [T.normalVectors_image_twist he, hL₁, hL₂]
  exact congrArg (fun L : Submodule ℂ (Γ → ℂ) => (L : Set (Γ → ℂ))) (hs r hr hrs)

/-- The velocities of conjugation vanish on the curve of a twist. -/
theorem HandleCurve.coboundary_curve (χ : Γ →* Circle) (c : ℂ) :
    c * ((χ T.curve : ℂ) ^ 2 - 1) = 0 := by
  have h : χ T.curve = 1 := by simp [HandleCurve.curve, handle]
  simp [h]

/-- Sets that meet cleanly do so after almost every twist of the first. -/
theorem MeetCleanly.eventually_twist (h : MeetCleanly Q₁ Q₂ χ) (h₁ : IsRegularAt Q₁ χ)
    (h₂ : IsRegularAt Q₂ χ) :
    ∀ᶠ r in Filter.cofinite, MeetCleanly (T.twist r '' Q₁) Q₂ χ := by
  obtain ⟨s, hs⟩ := exists_normalVectors_twist_inter T h₁ h₂
  refine (Set.toFinite ({0, s} : Set ℝ)).subset fun r hr => ?_
  by_contra hrs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hrs
  refine hr ((hs r hrs.1 hrs.2).trans ?_)
  rw [h]
  refine Set.Subset.antisymm (fun z hz => hz.1) ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨⟨c, rfl⟩, T.coboundary_curve χ c⟩

/-- Sets that meet cleanly do so after a common twist. -/
theorem MeetCleanly.twist (h : MeetCleanly Q₁ Q₂ χ) (r : ℝ) :
    MeetCleanly (T.twist r '' Q₁) (T.twist r '' Q₂) χ := by
  obtain ⟨e, he⟩ := exists_isHandleDirection T.isStandardGenerators T.i χ
  have hinj : Function.Injective (LinearMap.transvection
      (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) T.curve) ((r : ℂ) • e)) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    rw [LinearMap.transvection.apply] at hz
    have h1 := congrFun hz T.curve
    have h2 : e T.curve = 0 := he.apply_handle
    simp only [LinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, h2, smul_zero, add_zero,
      Pi.zero_apply] at h1
    rwa [LinearMap.proj_apply, h1, zero_smul, add_zero] at hz
  rw [MeetCleanly, T.normalVectors_image_twist he, T.normalVectors_image_twist he,
    ← Set.image_inter hinj, h, ← Set.range_comp]
  refine congrArg Set.range (funext fun c => ?_)
  rw [Function.comp_apply, LinearMap.transvection.apply, LinearMap.proj_apply,
    T.coboundary_curve χ c, zero_smul, add_zero]

/-! ### Finitely many twists -/

/-- The composite of the twists along the curves `T j` at the times `s j`; the last of them acts
first. -/
def twistProd {m : ℕ} (T : Fin m → HandleCurve Γ g) (s : Fin m → ℝ) :
    Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
  (List.ofFn fun j => (T j).twist (s j)).prod

variable {m : ℕ}

/-- The composite of the twists, with the first of them split off. -/
theorem twistProd_succ (T : Fin (m + 1) → HandleCurve Γ g) (s : Fin (m + 1) → ℝ) :
    twistProd T s = (T 0).twist (s 0) * twistProd (T ∘ Fin.succ) (s ∘ Fin.succ) := by
  rw [twistProd, List.ofFn_succ, List.prod_cons]
  rfl

/-- The image of a set under the composite of the twists. -/
theorem image_twistProd_succ (T : Fin (m + 1) → HandleCurve Γ g) (s : Fin (m + 1) → ℝ)
    (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    twistProd T s '' Q = (T 0).twist (s 0) '' (twistProd (T ∘ Fin.succ) (s ∘ Fin.succ) '' Q) := by
  rw [twistProd_succ, Set.image_image]
  rfl

/-- The composites of the twists form a stratified isotopy. -/
theorem isStratifiedIsotopy_twistProd (T : Fin m → HandleCurve Γ g) (s : Fin m → ℝ) :
    IsStratifiedIsotopy fun t => twistProd T fun j => t * s j := by
  induction m with
  | zero => simpa [twistProd] using IsStratifiedIsotopy.one (Γ := Γ)
  | succ m ih =>
    simp only [twistProd_succ]
    exact ((T 0).isStratifiedIsotopy_twist.reparam (τ := fun t => t * s 0)
      (contDiff_id.mul contDiff_const) (zero_mul _)).mul (ih (T ∘ Fin.succ) (s ∘ Fin.succ))

/-- The composite of the twists keeps the conditions on a set. -/
theorem IsRegularAt.twistProd (h : IsRegularAt Q χ) (T : Fin m → HandleCurve Γ g) (s : Fin m → ℝ) :
    IsRegularAt (Walker.twistProd T s '' Q) χ := by
  induction m with
  | zero => simpa [Walker.twistProd] using h
  | succ m ih =>
    rw [image_twistProd_succ]
    exact (ih _ _).twist (T 0) _

/-- **Finitely many twists make intersections small.**  For finitely many pairs of sets, and
infinite sets of times, the twists at some of these times cut the common normal vectors down to
those that vanish at all curves. -/
theorem exists_normalVectors_twistProd_inter {κ : Type*} [Finite κ]
    {Q₁ Q₂ : κ → Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {χ : κ → Γ →* Circle}
    (h₁ : ∀ k, IsRegularAt (Q₁ k) (χ k)) (h₂ : ∀ k, IsRegularAt (Q₂ k) (χ k))
    (T : Fin m → HandleCurve Γ g) {S : Fin m → Set ℝ} (hS : ∀ j, (S j).Infinite) :
    ∃ s : Fin m → ℝ, (∀ j, s j ∈ S j) ∧ ∀ k,
      normalVectors (twistProd T s '' Q₁ k) (χ k) ∩ normalVectors (Q₂ k) (χ k) =
        {z | z ∈ normalVectors (Q₁ k) (χ k) ∩ normalVectors (Q₂ k) (χ k) ∧
          ∀ j, z (T j).curve = 0} := by
  induction m with
  | zero => exact ⟨fun j => j.elim0, fun j => j.elim0, fun k => by simp [twistProd]⟩
  | succ m ih =>
    obtain ⟨s, hs, h⟩ := ih (T ∘ Fin.succ) fun j => hS j.succ
    choose r hr using fun k =>
      exists_normalVectors_twist_inter (T 0) ((h₁ k).twistProd (T ∘ Fin.succ) s) (h₂ k)
    obtain ⟨s₀, hs₀, hs₀'⟩ := (hS 0).exists_notMem_finite
      ((Set.finite_range r).union (Set.finite_singleton 0))
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hs₀'
    refine ⟨Fin.cons s₀ s, Fin.cases hs₀ hs, fun k => ?_⟩
    rw [image_twistProd_succ]
    refine (hr k s₀ hs₀'.2 (Ne.symm (hs₀'.1 k))).trans ?_
    rw [h k]
    ext z
    simp only [Fin.forall_fin_succ, Set.mem_ofPred_eq, Function.comp_apply]
    tauto

/-- The curves `T` detect crossed homomorphisms: for every character whose square is not trivial, a
crossed homomorphism that vanishes on them is a velocity of conjugation. -/
def IsDetecting (T : Fin m → HandleCurve Γ g) : Prop :=
  ∀ (χ : Γ →* Circle) (z : Γ → ℂ), (∃ γ, (χ γ : ℂ) ^ 2 ≠ 1) → IsCrossed χ z →
    (∀ j, z (T j).curve = 0) → ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1)

/-- **Finitely many curves suffice**: there are finitely many curves that cut off handles and detect
all crossed homomorphisms; their generators define the same fundamental class. -/
theorem exists_handleCurve_detecting (hab : IsStandardGenerators a b) :
    ∃ (m : ℕ) (T : Fin m → HandleCurve Γ g), (∀ j, (T j).IsPositive a b) ∧ IsDetecting T := by
  obtain ⟨ι, _, a', b', hab', hf, h⟩ := exists_standardGenerators_detecting ℂ hab
  let e := Fintype.equivFin (ι × Fin g)
  refine ⟨_, fun j => ⟨a' (e.symm j).1, b' (e.symm j).1, hab' _, (e.symm j).2⟩,
    fun j f => hf _ f, fun χ z hχ hz hj => h (squareCharacter χ) z ?_ hz fun s k => ?_⟩
  · rintro hχ'
    obtain ⟨γ, hγ⟩ := hχ
    exact hγ (DFunLike.congr_fun hχ' γ)
  · simpa [HandleCurve.curve, handle] using hj (e (s, k))

/-- **Clean meetings by twists.**  For finitely many pairs of sets, the twists along curves that
detect all crossed homomorphisms make all the pairs meet cleanly at suitable times, which may be
taken from given infinite sets.  At the characters with trivial square the sets must meet cleanly
from the beginning. -/
theorem IsDetecting.exists_meetCleanly {T : Fin m → HandleCurve Γ g} (hT : IsDetecting T)
    {κ : Type*} [Finite κ] {Q₁ Q₂ : κ → Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    {χ : κ → Γ →* Circle} (h₁ : ∀ k, IsRegularAt (Q₁ k) (χ k)) (h₂ : ∀ k, IsRegularAt (Q₂ k) (χ k))
    (h₀ : ∀ k, (∀ γ, (χ k γ : ℂ) ^ 2 = 1) → MeetCleanly (Q₁ k) (Q₂ k) (χ k)) {S : Fin m → Set ℝ}
    (hS : ∀ j, (S j).Infinite) :
    ∃ s : Fin m → ℝ, (∀ j, s j ∈ S j) ∧
      ∀ k, MeetCleanly (twistProd T s '' Q₁ k) (Q₂ k) (χ k) := by
  obtain ⟨s, hs, h⟩ := exists_normalVectors_twistProd_inter h₁ h₂ T hS
  refine ⟨s, hs, fun k => (h k).trans (Set.Subset.antisymm ?_ ?_)⟩
  · rintro z ⟨hz, hz'⟩
    by_cases hχ : ∃ γ, (χ k γ : ℂ) ^ 2 ≠ 1
    · obtain ⟨c, hc⟩ := hT (χ k) z hχ (isCrossed_of_mem_normalVectors hz.1) hz'
      exact ⟨c, funext fun γ => (hc γ).symm⟩
    · push Not at hχ
      exact (h₀ k hχ).subset hz
  · rintro _ ⟨c, rfl⟩
    exact ⟨⟨(h₁ k).coboundary_mem c, (h₂ k).coboundary_mem c⟩, fun j =>
      (T j).coboundary_curve (χ k) c⟩

end ComparisonTheorems.Walker

end
