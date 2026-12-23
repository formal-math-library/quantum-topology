/-
Nondegenerate Poisson brackets and symplectic forms.
-/
import Canon.AlgebraicGeometry.PoissonScheme
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.Basic

/-!
# The symplectic form of a nondegenerate bracket

A Poisson bracket on an algebra pairs differentials, over the algebra and over each étale algebra
over it.  If the differentials are projective and the pairing is perfect, its inverse is a
symplectic form on the vector fields: it is alternating and perfect, and it is closed by the Jacobi
identity.

## Main definitions

* `PoissonAlgebra.cotangentPairing`: the pairing of differentials.

## Main results

* `PoissonAlgebra.bijective_of_forall_isMaximal`: perfect pairings are perfect at closed points.
* `PoissonAlgebra.existsUnique_form`: the symplectic form of a perfect bracket.
* `PoissonAlgebra.isNondegenerate_iff_existsUnique_form`: nondegenerate brackets on a smooth algebra
  are those of symplectic forms.
-/

open KaehlerDifferential TensorProduct

noncomputable section

namespace PoissonAlgebra

section Pairing

variable {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]

/-- A functional takes values in an ideal on the multiples of the ideal. -/
theorem apply_mem_of_mem_smul_top {I : Ideal B} (φ : M →ₗ[B] B) {x : M}
    (hx : x ∈ I • (⊤ : Submodule B M)) : φ x ∈ I := by
  refine (Submodule.smul_le.2 fun r hr y _ => ?_ :
    I • (⊤ : Submodule B M) ≤ Submodule.comap φ I) hx
  rw [Submodule.mem_comap, map_smul]
  exact Ideal.mul_mem_right _ _ hr

variable [Module.Finite B M] [Module.Projective B M]

variable (B M) in
/-- A finitely generated projective module has a finite system of coordinates. -/
theorem exists_coordinates :
    ∃ (n : ℕ) (e : Fin n → M) (ε : Fin n → Module.Dual B M), ∀ x, ∑ i, ε i x • e i = x := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' B M
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun i => f (Pi.single i 1), fun i => LinearMap.proj i ∘ₗ g, fun x => ?_⟩
  have h := LinearMap.congr_fun hg x
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
  conv_rhs => rw [← h, ← Finset.univ_sum_single (g x), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, LinearMap.proj_apply, ← map_smul, ← Pi.single_smul, smul_eq_mul,
    mul_one]

/-- A functional with values in an ideal lies in the multiples of the ideal. -/
theorem mem_smul_top_of_forall_mem {I : Ideal B} {φ : Module.Dual B M} (h : ∀ x, φ x ∈ I) :
    φ ∈ I • (⊤ : Submodule B (Module.Dual B M)) := by
  obtain ⟨n, e, ε, he⟩ := exists_coordinates B M
  have h1 : φ = ∑ i, φ (e i) • ε i := LinearMap.ext fun x => by
    conv_lhs => rw [← he x, map_sum]
    simp [mul_comm]
  rw [h1]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (h _) trivial

/-- An element on which all functionals take values in an ideal lies in the multiples of the
ideal. -/
theorem mem_smul_top_of_forall_dual {I : Ideal B} {x : M} (h : ∀ φ : Module.Dual B M, φ x ∈ I) :
    x ∈ I • (⊤ : Submodule B M) := by
  obtain ⟨n, e, ε, he⟩ := exists_coordinates B M
  rw [← he x]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (h _) trivial

/-- An alternating pairing on a finitely generated projective module is perfect if it is
nondegenerate at every closed point. -/
theorem bijective_of_forall_isMaximal {π : M →ₗ[B] Module.Dual B M} (hπ : ∀ x, π x x = 0)
    (h : ∀ (n : Ideal B) [n.IsMaximal] (x : M), (∀ y, π x y ∈ n) →
      x ∈ n • (⊤ : Submodule B M)) : Function.Bijective π := by
  have hs : LinearMap.range π = ⊤ := by
    by_contra hne
    have hann : Module.annihilator B (Module.Dual B M ⧸ LinearMap.range π) ≠ ⊤ := fun h0 => by
      rw [Module.annihilator_eq_top_iff] at h0
      exact hne (Submodule.Quotient.subsingleton_iff.1 h0)
    obtain ⟨n, hn, hle⟩ := Ideal.exists_le_maximal _ hann
    have htop : (⊤ : Submodule B (Module.Dual B M)) ≤ LinearMap.range π ⊔ n • ⊤ := by
      intro φ _
      let := Ideal.Quotient.field n
      let β : LinearMap.BilinForm (B ⧸ n) ((B ⧸ n) ⊗[B] M) :=
        LinearMap.BilinForm.baseChange (B ⧸ n) π
      have hv (v : (B ⧸ n) ⊗[B] M) : ∃ x : M, 1 ⊗ₜ x = v := by
        induction v with
        | zero => exact ⟨0, tmul_zero _ _⟩
        | add v w hv hw =>
          obtain ⟨x, rfl⟩ := hv
          obtain ⟨y, rfl⟩ := hw
          exact ⟨x + y, tmul_add _ _ _⟩
        | tmul a x =>
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          exact ⟨a • x, by rw [← smul_tmul, Algebra.smul_def, mul_one]; rfl⟩
      have hβ (x y : M) : β (1 ⊗ₜ x) (1 ⊗ₜ y) = Ideal.Quotient.mk n (π x y) := by
        rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one]
        rfl
      have hinj : Function.Injective β := (injective_iff_map_eq_zero β).2 fun v hv0 => by
        obtain ⟨x, rfl⟩ := hv v
        have hx := h n x fun y => Ideal.Quotient.eq_zero_iff_mem.1 (by
          rw [← hβ, hv0, LinearMap.zero_apply])
        refine (Submodule.smul_le.2 fun a ha y _ => ?_ :
          n • ⊤ ≤ LinearMap.ker (TensorProduct.mk B (B ⧸ n) M 1)) hx
        have ha' : algebraMap B (B ⧸ n) a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
        rw [LinearMap.mem_ker, mk_apply, ← smul_tmul, Algebra.smul_def, mul_one, ha', zero_tmul]
      obtain ⟨v, hv1⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq).symm).1 hinj (Module.Dual.baseChange (B ⧸ n) φ)
      obtain ⟨x, rfl⟩ := hv v
      refine Submodule.mem_sup.2 ⟨π x, ⟨x, rfl⟩, φ - π x, mem_smul_top_of_forall_mem fun y => ?_,
        add_sub_cancel _ _⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, LinearMap.sub_apply, map_sub, ← hβ, hv1,
        Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one, sub_eq_zero]
      rfl
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (Module.Finite.fg_top (R := B) (M := Module.Dual B M)) le_rfl htop
    refine hn.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have h2 : r ∈ n := hle <| Module.mem_annihilator.2 fun x => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hr' (Submodule.smul_mem_pointwise_smul _ _ _ trivial)
    simpa using sub_mem h2 hr
  refine ⟨(injective_iff_map_eq_zero π).2 fun x hx => ?_, LinearMap.range_eq_top.1 hs⟩
  refine (Module.forall_dual_apply_eq_zero_iff B x).1 fun φ => ?_
  obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.1 hs φ
  have h1 := hπ (x + y)
  simpa only [map_add, LinearMap.add_apply, hπ, zero_add, add_zero, hx, LinearMap.zero_apply]
    using h1

end Pairing

section Differentials

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (P : PoissonAlgebra k A)
  (B : Type*) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
  [Algebra.FormallyEtale A B]

/-- The bracket is antisymmetric. -/
theorem bracket_eq_neg (a b : A) : P.bracket a b = -P.bracket b a := by
  have h := P.bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, P.bracket_self, add_zero, zero_add] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The pairing `(df, dg) ↦ {f, g}` of differentials, over an étale algebra. -/
def cotangentPairing : Ω[B⁄k] →ₗ[B] Module.Dual B Ω[B⁄k] :=
  (LinearMap.BilinForm.baseChange B ((linearMapEquivDerivation k A).symm.toLinearMap ∘ₗ
    P.hamiltonianMap.liftKaehlerDifferential)).compl₁₂
      (tensorKaehlerEquivOfFormallyEtale k A B).symm.toLinearMap
      (tensorKaehlerEquivOfFormallyEtale k A B).symm.toLinearMap

/-- The pairing of the differentials of two functions is their bracket. -/
theorem cotangentPairing_D (a b : A) :
    P.cotangentPairing B (D k B (algebraMap A B a)) (D k B (algebraMap A B b)) =
      algebraMap A B (P.bracket a b) := by
  rw [cotangentPairing, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.BilinForm.baseChange_tmul,
    mul_one, Algebra.smul_def, mul_one, LinearMap.comp_apply,
    Derivation.liftKaehlerDifferential_comp_D]
  congr 1
  exact (P.hamiltonianMap a).liftKaehlerDifferential_comp_D b

variable (k A) in
/-- The differentials over an étale algebra are generated by those of the functions below. -/
theorem span_D_algebraMap :
    Submodule.span B (Set.range fun a : A => D k B (algebraMap A B a)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := (tensorKaehlerEquivOfFormallyEtale k A B).surjective x
  induction y with
  | zero => simp
  | add y z hy hz => rw [map_add]; exact add_mem (hy trivial) (hz trivial)
  | tmul b ω =>
    have hω : ω ∈ Submodule.span A (Set.range (D k A)) := (span_range_derivation k A).ge trivial
    rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul]
    refine Submodule.smul_mem _ _ ?_
    induction hω using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨a, rfl⟩ := hω
      rw [map_D]
      exact Submodule.subset_span ⟨a, rfl⟩
    | zero => simp
    | add ω η _ _ hω hη => rw [map_add]; exact add_mem (hω trivial) (hη trivial)
    | smul a ω _ hω =>
      rw [map_smul, ← algebraMap_smul B]
      exact Submodule.smul_mem _ _ (hω trivial)

/-- The pairing of differentials is antisymmetric. -/
theorem cotangentPairing_eq_neg (x y : Ω[B⁄k]) :
    P.cotangentPairing B x y = -P.cotangentPairing B y x := by
  have h : P.cotangentPairing B = -(P.cotangentPairing B).flip := by
    refine LinearMap.ext_on (span_D_algebraMap k A B) ?_
    rintro _ ⟨a, rfl⟩
    refine LinearMap.ext_on (span_D_algebraMap k A B) ?_
    rintro _ ⟨b, rfl⟩
    rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.flip_apply, cotangentPairing_D,
      cotangentPairing_D, ← map_neg, P.bracket_eq_neg a b]
  exact congr($h x y)

/-- The pairing of differentials is alternating. -/
theorem cotangentPairing_self (x : Ω[B⁄k]) : P.cotangentPairing B x x = 0 := by
  have hx : x ∈ Submodule.span B (Set.range fun a : A => D k B (algebraMap A B a)) :=
    (span_D_algebraMap k A B).ge trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [cotangentPairing_D, P.bracket_self, map_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy,
      P.cotangentPairing_eq_neg B x y]
    ring
  | smul b x _ hx => simp [hx]

end Differentials

section Closed

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
  {ω : Derivation k B B →ₗ[B] Derivation k B B →ₗ[B] B}

/-- The exterior derivative of a two-form on three vector fields. -/
def exteriorDeriv (ω : Derivation k B B →ₗ[B] Derivation k B B →ₗ[B] B)
    (X Y Z : Derivation k B B) : B :=
  X (ω Y Z) + Y (ω Z X) + Z (ω X Y) - (ω ⁅X, Y⁆ Z + ω ⁅Y, Z⁆ X + ω ⁅Z, X⁆ Y)

/-- The exterior derivative does not change if the fields are rotated. -/
theorem exteriorDeriv_rotate (X Y Z : Derivation k B B) :
    exteriorDeriv ω X Y Z = exteriorDeriv ω Y Z X := by
  simp only [exteriorDeriv]
  ring

/-- The exterior derivative vanishes if it does so on generators. -/
theorem exteriorDeriv_eq_zero_of_span (hω : ∀ X, ω X X = 0) {S : Set (Derivation k B B)}
    (hS : Submodule.span B S = ⊤) {X Y : Derivation k B B}
    (h : ∀ Z ∈ S, exteriorDeriv ω X Y Z = 0) (Z : Derivation k B B) :
    exteriorDeriv ω X Y Z = 0 := by
  have hZ : Z ∈ Submodule.span B S := hS.ge trivial
  have hskew (Z : Derivation k B B) : ω Z Y = - ω Y Z := by
    have h1 := hω (Y + Z)
    simp only [map_add, LinearMap.add_apply, hω, zero_add, add_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  induction hZ using Submodule.span_induction with
  | mem Z hZ => exact h Z hZ
  | zero => simp [exteriorDeriv]
  | add Z W _ _ hZ hW =>
    have h1 : exteriorDeriv ω X Y (Z + W) = exteriorDeriv ω X Y Z + exteriorDeriv ω X Y W := by
      simp only [exteriorDeriv, map_add, LinearMap.add_apply, Derivation.add_apply, lie_add,
        add_lie]
      ring
    rw [h1, hZ, hW, add_zero]
  | smul b Z _ hZ =>
    have h1 : ⁅Y, b • Z⁆ = b • ⁅Y, Z⁆ + Y b • Z := by
      ext c
      simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.add_apply,
        smul_eq_mul, Derivation.leibniz]
      ring
    have h2 : ⁅b • Z, X⁆ = b • ⁅Z, X⁆ - X b • Z := by
      ext c
      simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.sub_apply,
        smul_eq_mul, Derivation.leibniz]
      ring
    have h3 : exteriorDeriv ω X Y (b • Z) = b * exteriorDeriv ω X Y Z := by
      simp only [exteriorDeriv, map_smul, LinearMap.smul_apply, h1, h2, map_add, map_sub,
        LinearMap.add_apply, LinearMap.sub_apply, Derivation.smul_apply, smul_eq_mul,
        Derivation.leibniz, hskew Z]
      ring
    rw [h3, hZ, mul_zero]

end Closed

section Form

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (P : PoissonAlgebra k A)
  {B : Type*} [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
  [Algebra.FormallyEtale A B]

/-- A vector field with the values `{a, b}` on the functions `b` is the one that the pairing gives
for the differential of `a`. -/
theorem eq_linearMapEquivDerivation {a : A} {X : Derivation k B B}
    (h : ∀ b, X (algebraMap A B b) = algebraMap A B (P.bracket a b)) :
    X = linearMapEquivDerivation k B (P.cotangentPairing B (D k B (algebraMap A B a))) := by
  refine (linearMapEquivDerivation k B).symm.injective (LinearMap.ext_on
    (span_D_algebraMap k A B) ?_)
  rintro _ ⟨b, rfl⟩
  rw [LinearEquiv.symm_apply_apply, cotangentPairing_D]
  exact (X.liftKaehlerDifferential_comp_D _).trans (h b)

variable [Module.Finite B Ω[B⁄k]] [Module.Projective B Ω[B⁄k]]

/-- **The symplectic form of a perfect Poisson bracket.** If the bracket pairs the differentials
over `B` perfectly, then exactly one alternating, closed and perfect form `ω` on the vector fields
over `B` satisfies `ω(X, Y) = Y a` for each function `a` and its field `X = {a, ·}`. -/
theorem existsUnique_form (h : Function.Bijective (P.cotangentPairing B)) :
    ∃! ω : Derivation k B B →ₗ[B] Derivation k B B →ₗ[B] B,
      (∀ X, ω X X = 0) ∧
      (∀ X Y Z, X (ω Y Z) + Y (ω Z X) + Z (ω X Y) = ω ⁅X, Y⁆ Z + ω ⁅Y, Z⁆ X + ω ⁅Z, X⁆ Y) ∧
      Function.Bijective ω ∧
      ∀ a X, (∀ b, X (algebraMap A B b) = algebraMap A B (P.bracket a b)) →
        ∀ Y, ω X Y = Y (algebraMap A B a) := by
  let T : Ω[B⁄k] ≃ₗ[B] Derivation k B B :=
    (LinearEquiv.ofBijective _ h).trans (linearMapEquivDerivation k B)
  let ω : Derivation k B B →ₗ[B] Derivation k B B →ₗ[B] B :=
    (linearMapEquivDerivation k B).symm.toLinearMap.dualMap ∘ₗ
      Module.Dual.eval B Ω[B⁄k] ∘ₗ T.symm.toLinearMap
  have hT (a : A) (X : Derivation k B B)
      (hX : ∀ b, X (algebraMap A B b) = algebraMap A B (P.bracket a b)) :
      X = T (D k B (algebraMap A B a)) := P.eq_linearMapEquivDerivation hX
  have hω (x : Ω[B⁄k]) (Y : Derivation k B B) : ω (T x) Y = Y.liftKaehlerDifferential x := by
    change Y.liftKaehlerDifferential (T.symm (T x)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hωD (a : A) (Y : Derivation k B B) :
      ω (T (D k B (algebraMap A B a))) Y = Y (algebraMap A B a) := by
    rw [hω, Derivation.liftKaehlerDifferential_comp_D]
  have hTD (a b : A) : T (D k B (algebraMap A B a)) (algebraMap A B b) =
      algebraMap A B (P.bracket a b) := P.cotangentPairing_D B a b
  have hS : Submodule.span B (Set.range fun a : A => T (D k B (algebraMap A B a))) = ⊤ := by
    rw [Set.range_comp' T, ← LinearEquiv.coe_coe, Submodule.span_image, span_D_algebraMap,
      Submodule.map_top, LinearEquiv.range]
  have halt (X : Derivation k B B) : ω X X = 0 := by
    obtain ⟨x, rfl⟩ := T.surjective X
    rw [hω]
    exact (congr($((linearMapEquivDerivation k B).symm_apply_apply
      (P.cotangentPairing B x)) x)).trans (P.cotangentPairing_self B x)
  refine ⟨ω, ⟨halt, fun X Y Z => sub_eq_zero.1 ?_, ?_, fun a X hX Y => by rw [hT a X hX, hωD]⟩, ?_⟩
  · refine exteriorDeriv_eq_zero_of_span halt hS ?_ Z
    rintro _ ⟨c, rfl⟩
    rw [exteriorDeriv_rotate, exteriorDeriv_rotate]
    refine exteriorDeriv_eq_zero_of_span halt hS ?_ Y
    rintro _ ⟨b, rfl⟩
    rw [exteriorDeriv_rotate, exteriorDeriv_rotate]
    refine exteriorDeriv_eq_zero_of_span halt hS ?_ X
    rintro _ ⟨a, rfl⟩
    have hlie (a b : A) : ⁅T (D k B (algebraMap A B a)), T (D k B (algebraMap A B b))⁆ =
        T (D k B (algebraMap A B (P.bracket a b))) := hT _ _ fun c => by
      rw [Derivation.commutator_apply, hTD, hTD, hTD, hTD, P.jacobi a b c, map_add,
        add_sub_cancel_right]
    have hneg (a b c : A) : P.bracket a (P.bracket b c) = -P.bracket a (P.bracket c b) := by
      rw [P.bracket_eq_neg b c, map_neg]
    simp only [exteriorDeriv, hlie, hωD, hTD, ← map_add, ← map_sub]
    refine (congrArg _ ?_).trans (map_zero _)
    linear_combination hneg b a c + hneg c b a + hneg a c b -
      2 * (P.jacobi a b c + P.bracket_eq_neg (P.bracket a b) c + hneg b a c)
  · exact (linearMapEquivDerivation k B).symm.dualMap.bijective.comp
      ((Module.bijective_dual_eval B Ω[B⁄k]).comp T.symm.bijective)
  · rintro ω' ⟨-, -, -, hω'⟩
    refine LinearMap.ext_on hS ?_
    rintro _ ⟨a, rfl⟩
    exact LinearMap.ext fun Y => by rw [hω' a _ (hTD a), hωD]

/-- **Nondegenerate brackets on a smooth algebra are those of symplectic forms.** The bracket is
nondegenerate exactly when one alternating, closed and perfect form `ω` on the vector fields
satisfies `ω({a, ·}, Y) = Y a`; there is only one such form. -/
theorem isNondegenerate_iff_existsUnique_form [Algebra.Smooth k A] :
    P.IsNondegenerate ↔ ∃! ω : Derivation k A A →ₗ[A] Derivation k A A →ₗ[A] A,
      (∀ X, ω X X = 0) ∧
      (∀ X Y Z, X (ω Y Z) + Y (ω Z X) + Z (ω X Y) = ω ⁅X, Y⁆ Z + ω ⁅Y, Z⁆ X + ω ⁅Z, X⁆ Y) ∧
      Function.Bijective ω ∧ ∀ a Y, ω (P.hamiltonianMap a) Y = Y a := by
  have h1 : P.hamiltonianMap.liftKaehlerDifferential =
      (linearMapEquivDerivation k A).toLinearMap ∘ₗ P.cotangentPairing A := by
    refine LinearMap.ext_on (span_range_derivation k A) ?_
    rintro _ ⟨a, rfl⟩
    rw [Derivation.liftKaehlerDifferential_comp_D]
    exact P.eq_linearMapEquivDerivation fun b => rfl
  constructor
  · intro h
    refine (existsUnique_congr fun ω => ?_).1 (P.existsUnique_form (B := A) ?_)
    · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        ⟨fun h a Y => h a _ (fun b => rfl) Y, fun h a X hX Y => ?_⟩
      rw [show X = P.hamiltonianMap a from Derivation.ext hX]
      exact h a Y
    · rw [IsNondegenerate, h1, LinearMap.coe_comp] at h
      exact (Function.Bijective.of_comp_iff' (linearMapEquivDerivation k A).bijective _).1 h
  · rintro ⟨ω, ⟨-, -, hω, hωD⟩, -⟩
    have h2 : ω ∘ₗ P.hamiltonianMap.liftKaehlerDifferential =
        (linearMapEquivDerivation k A).symm.toLinearMap.dualMap ∘ₗ Module.Dual.eval A Ω[A⁄k] := by
      refine LinearMap.ext_on (span_range_derivation k A) ?_
      rintro _ ⟨a, rfl⟩
      refine LinearMap.ext fun Y => ?_
      rw [LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D, hωD]
      exact (Y.liftKaehlerDifferential_comp_D a).symm
    refine (Function.Bijective.of_comp_iff' hω _).1 ?_
    rw [← LinearMap.coe_comp, h2]
    exact (linearMapEquivDerivation k A).symm.dualMap.bijective.comp
      (Module.bijective_dual_eval A Ω[A⁄k])

end Form

end PoissonAlgebra
