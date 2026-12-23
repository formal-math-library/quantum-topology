import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Weil restriction of affine schemes

Let `C` be an algebra that is finite and projective as a module. The points of a finitely presented
algebra `H` in the algebras `R ⊗ C` are the points in `R` of a finitely presented algebra, which is
smooth when `H` is.

## Main definitions

* `SatakeTheory.IsWeilRestriction`

## Main results

* `SatakeTheory.exists_isWeilRestriction`
* `SatakeTheory.IsWeilRestriction.formallySmooth`
-/

universe u

open scoped TensorProduct

namespace SatakeTheory

variable {A : Type u} [CommRing A]

/-- The coordinate of an element of `B ⊗ C` along a linear form on `C`. -/
noncomputable def tensorCoordinate (B : Type u) [CommRing B] [Algebra A B] {C : Type u}
    [AddCommGroup C] [Module A C] (l : Module.Dual A C) : B ⊗[A] C →ₗ[A] B :=
  (TensorProduct.rid A B).toLinearMap ∘ₗ l.lTensor B

theorem tensorCoordinate_tmul {B : Type u} [CommRing B] [Algebra A B] {C : Type u}
    [AddCommGroup C] [Module A C] (l : Module.Dual A C) (b : B) (c : C) :
    tensorCoordinate B l (b ⊗ₜ c) = l c • b := by
  simp [tensorCoordinate]

/-- Coordinates are natural in the algebra of coefficients. -/
theorem tensorCoordinate_map {B R C : Type u} [CommRing B] [Algebra A B] [CommRing R] [Algebra A R]
    [CommRing C] [Algebra A C] (l : Module.Dual A C) (ψ : B →ₐ[A] R) (z : B ⊗[A] C) :
    tensorCoordinate R l (Algebra.TensorProduct.map ψ (AlgHom.id A C) z) =
      ψ (tensorCoordinate B l z) := by
  induction z with
  | zero => simp
  | tmul b c => simp [tensorCoordinate_tmul]
  | add x y hx hy => simp [hx, hy]

theorem tensorMap_tensorMap {P B R C : Type u} [CommRing P] [Algebra A P] [CommRing B] [Algebra A B]
    [CommRing R] [Algebra A R] [CommRing C] [Algebra A C] (q : P →ₐ[A] B) (ψ : B →ₐ[A] R)
    (z : P ⊗[A] C) :
    Algebra.TensorProduct.map ψ (AlgHom.id A C) (Algebra.TensorProduct.map q (AlgHom.id A C) z) =
      Algebra.TensorProduct.map (ψ.comp q) (AlgHom.id A C) z :=
  (AlgHom.congr_fun (Algebra.TensorProduct.map_comp ψ q (AlgHom.id A C) (AlgHom.id A C)) z).symm

theorem tensorMap_comm {B R C C' : Type u} [CommRing B] [Algebra A B] [CommRing R] [Algebra A R]
    [CommRing C] [Algebra A C] [CommRing C'] [Algebra A C'] (ψ : B →ₐ[A] R) (t : C' →ₐ[A] C)
    (z : B ⊗[A] C') :
    Algebra.TensorProduct.map ψ (AlgHom.id A C) (Algebra.TensorProduct.map (AlgHom.id A B) t z) =
      Algebra.TensorProduct.map (AlgHom.id A R) t
        (Algebra.TensorProduct.map ψ (AlgHom.id A C') z) := by
  induction z with
  | zero => simp
  | tmul b c => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A finite projective module has finitely many elements and linear forms that recover each element
of a tensor product from its coordinates. -/
theorem exists_sum_tensorCoordinate (C : Type u) [AddCommGroup C] [Module A C] [Module.Finite A C]
    [Module.Projective A C] :
    ∃ (n : ℕ) (c : Fin n → C) (l : Fin n → Module.Dual A C),
      ∀ (B : Type u) [CommRing B] [Algebra A B] (z : B ⊗[A] C),
        ∑ i, tensorCoordinate B (l i) z ⊗ₜ[A] c i = z := by
  obtain ⟨n, f, g, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective A C
  have hc (x : C) : ∑ i, g x i • f (Pi.single i 1) = x := by
    simp_rw [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
      Finset.univ_sum_single]
    exact LinearMap.congr_fun h x
  refine ⟨n, fun i => f (Pi.single i 1), fun i => LinearMap.proj i ∘ₗ g, fun B _ _ z => ?_⟩
  induction z with
  | zero => simp
  | tmul b x =>
    simp only [tensorCoordinate_tmul, LinearMap.coe_comp, LinearMap.coe_proj, Function.comp_apply,
      Function.eval, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hc]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

/-- Elements of `P ⊗ C` vanish over the points of a closed subscheme of the spectrum of `P`. -/
theorem exists_ideal_forall_map_eq_zero {P : Type u} [CommRing P] [Algebra A P] {E : Type u}
    (C : E → Type u) [∀ e, CommRing (C e)] [∀ e, Algebra A (C e)] [∀ e, Module.Finite A (C e)]
    [∀ e, Module.Projective A (C e)] (z : ∀ e, P ⊗[A] C e) :
    ∃ I : Ideal P, (Finite E → I.FG) ∧ ∀ (R : Type u) [CommRing R] [Algebra A R] (ψ : P →ₐ[A] R),
      (∀ e, Algebra.TensorProduct.map ψ (AlgHom.id A (C e)) (z e) = 0) ↔ ∀ p ∈ I, ψ p = 0 := by
  choose d c l hc using fun e => exists_sum_tensorCoordinate (A := A) (C e)
  refine ⟨Ideal.span (Set.range fun p : Σ e, Fin (d e) => tensorCoordinate P (l p.1 p.2) (z p.1)),
    fun _ => Submodule.fg_span (Set.finite_range _), fun R _ _ ψ => ⟨fun h => ?_, fun h e => ?_⟩⟩
  · refine (Ideal.span_le (I := RingHom.ker ψ)).2 ?_
    rintro _ ⟨⟨e, i⟩, rfl⟩
    exact (tensorCoordinate_map _ _ _).symm.trans (by rw [h, map_zero])
  · rw [← hc e R (Algebra.TensorProduct.map ψ (AlgHom.id A (C e)) (z e))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [tensorCoordinate_map, h _ (Ideal.subset_span ⟨⟨e, i⟩, rfl⟩), TensorProduct.zero_tmul]

/-- Families of elements of the algebras `R ⊗ C e` are the points of an algebra. -/
theorem exists_forall_existsUnique_map_eq {E : Type u} (C : E → Type u) [∀ e, CommRing (C e)]
    [∀ e, Algebra A (C e)] [∀ e, Module.Finite A (C e)] [∀ e, Module.Projective A (C e)] :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra A P) (y : ∀ e, P ⊗[A] C e),
      (Finite E → Algebra.FinitePresentation A P) ∧
      ∀ (R : Type u) [CommRing R] [Algebra A R] (w : ∀ e, R ⊗[A] C e),
        ∃! ψ : P →ₐ[A] R, ∀ e, Algebra.TensorProduct.map ψ (AlgHom.id A (C e)) (y e) = w e := by
  choose d c l hc using fun e => exists_sum_tensorCoordinate (A := A) (C e)
  let P := MvPolynomial (Σ e, Fin (d e)) A
  let y : ∀ e, P ⊗[A] C e := fun e => ∑ i, MvPolynomial.X ⟨e, i⟩ ⊗ₜ c e i
  let f : (Σ e, Fin (d e)) → P := fun p => MvPolynomial.X p - tensorCoordinate P (l p.1 p.2) (y p.1)
  let q : P →ₐ[A] P ⧸ Ideal.span (Set.range f) := Ideal.Quotient.mkₐ A _
  refine ⟨P ⧸ Ideal.span (Set.range f), inferInstance, inferInstance,
    fun e => Algebra.TensorProduct.map q (AlgHom.id A (C e)) (y e),
    fun _ => .quotient (Submodule.fg_span (Set.finite_range _)), fun R _ _ w => ?_⟩
  have hy (ψ : P →ₐ[A] R) (e : E) : Algebra.TensorProduct.map ψ (AlgHom.id A (C e)) (y e) =
      ∑ i, ψ (MvPolynomial.X ⟨e, i⟩) ⊗ₜ c e i := by simp [y]
  let ψ₀ : P →ₐ[A] R := MvPolynomial.aeval fun p => tensorCoordinate R (l p.1 p.2) (w p.1)
  have hX₀ (p : Σ e, Fin (d e)) :
      ψ₀ (MvPolynomial.X p) = tensorCoordinate R (l p.1 p.2) (w p.1) := MvPolynomial.aeval_X _ _
  have hψ₀ (e : E) : Algebra.TensorProduct.map ψ₀ (AlgHom.id A (C e)) (y e) = w e := by
    simp only [hy, hX₀, hc]
  have hf : ∀ p ∈ Ideal.span (Set.range f), ψ₀ p = 0 := by
    refine (Ideal.span_le (I := RingHom.ker ψ₀)).2 ?_
    rintro _ ⟨p, rfl⟩
    refine (map_sub ψ₀ _ _).trans ?_
    rw [← tensorCoordinate_map, hψ₀, hX₀, sub_self]
  have hX (p : Σ e, Fin (d e)) : q (MvPolynomial.X p) = tensorCoordinate _ (l p.1 p.2)
      (Algebra.TensorProduct.map q (AlgHom.id A (C p.1)) (y p.1)) := by
    rw [tensorCoordinate_map, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨p, rfl⟩)
  refine ⟨Ideal.Quotient.liftₐ _ ψ₀ hf, fun e => ?_, fun ψ hψ => ?_⟩
  · exact (tensorMap_tensorMap _ _ _).trans (hψ₀ e)
  · refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun p => ?_)
    change ψ (q _) = ψ₀ _
    rw [hX₀, hX, ← tensorCoordinate_map, hψ]

/-- A map of algebras that kills the kernel of a surjection factors over it. -/
theorem exists_comp_eq_of_ker_le {P H D : Type u} [CommRing P] [Algebra A P] [CommRing H]
    [Algebra A H] [CommRing D] [Algebra A D] {π : P →ₐ[A] H} (hπ : Function.Surjective π)
    {F : P →ₐ[A] D} (h : RingHom.ker π ≤ RingHom.ker F) : ∃ φ : H →ₐ[A] D, φ.comp π = F := by
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker π) F h).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom, AlgHom.ext fun x => ?_⟩
  have hx : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π x) = Ideal.Quotient.mk _ x :=
    (AlgEquiv.symm_apply_eq _).2 rfl
  exact (congrArg (Ideal.Quotient.liftₐ (RingHom.ker π) F h) hx).trans rfl

/-- `B` with the point `υ` is the Weil restriction of `H` along `C`: the points of `H` in `R ⊗ C`
are the points of `B` in `R`. -/
def IsWeilRestriction {H B C : Type u} [CommRing H] [Algebra A H] [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] (υ : H →ₐ[A] B ⊗[A] C) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra A R] (φ : H →ₐ[A] R ⊗[A] C),
    ∃! ψ : B →ₐ[A] R, (Algebra.TensorProduct.map ψ (AlgHom.id A C)).comp υ = φ

/-- A finitely presented algebra has a finitely presented Weil restriction along each finite
projective algebra. -/
theorem exists_isWeilRestriction (H C : Type u) [CommRing H] [Algebra A H]
    [Algebra.FinitePresentation A H] [CommRing C] [Algebra A C] [Module.Finite A C]
    [Module.Projective A C] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (υ : H →ₐ[A] B ⊗[A] C),
      Algebra.FinitePresentation A B ∧ IsWeilRestriction υ := by
  obtain ⟨ι, _, π, hπ, G, hG⟩ :=
    Algebra.FinitePresentation.iff_quotient_mvPolynomial'.{u, u, u}.1 ‹_›
  obtain ⟨P, _, _, y, hP, hy⟩ := exists_forall_existsUnique_map_eq (A := A) fun _ : ι => C
  obtain ⟨I, hI, h⟩ := exists_ideal_forall_map_eq_zero (A := A) (fun _ : G => C)
    fun g => MvPolynomial.aeval y g.1
  have := hP inferInstance
  let q : P →ₐ[A] P ⧸ I := Ideal.Quotient.mkₐ A I
  have hker {D : Type u} [CommRing D] [Algebra A D] (F : MvPolynomial ι A →ₐ[A] D)
      (hF : ∀ g : G, F g = 0) : RingHom.ker π ≤ RingHom.ker F :=
    hG.symm.trans_le (Ideal.span_le.2 fun g hg => hF ⟨g, hg⟩)
  obtain ⟨υ, hυ⟩ := exists_comp_eq_of_ker_le hπ <| hker
    ((Algebra.TensorProduct.map q (AlgHom.id A C)).comp (MvPolynomial.aeval y)) <|
      (h _ q).2 fun p => Ideal.Quotient.eq_zero_iff_mem.2
  refine ⟨P ⧸ I, inferInstance, inferInstance, υ, .quotient (hI inferInstance), fun R _ _ φ => ?_⟩
  obtain ⟨ψ₀, h₀, hu⟩ := hy R fun i => φ (π (.X i))
  have h₁ : (Algebra.TensorProduct.map ψ₀ (AlgHom.id A C)).comp (MvPolynomial.aeval y) =
      φ.comp π := MvPolynomial.algHom_ext fun i => by simp [h₀]
  have h₂ : ∀ p ∈ I, ψ₀ p = 0 := (h R ψ₀).1 fun g => (AlgHom.congr_fun h₁ g.1).trans <| by
    have hg : π g = 0 := (hG.le (Ideal.subset_span g.2) : g.1 ∈ RingHom.ker π.toRingHom)
    rw [AlgHom.comp_apply, hg, map_zero]
  refine ⟨Ideal.Quotient.liftₐ I ψ₀ h₂, ?_, fun ψ hψ => ?_⟩
  · refine (AlgHom.cancel_right hπ).1 (.trans ?_ h₁)
    rw [AlgHom.comp_assoc, hυ]
    exact AlgHom.ext fun x => tensorMap_tensorMap q (Ideal.Quotient.liftₐ I ψ₀ h₂) _
  · refine Ideal.Quotient.algHom_ext _ (.trans (hu (ψ.comp q) fun i => ?_) ?_)
    · rw [← tensorMap_tensorMap, ← hψ, AlgHom.comp_apply, ← AlgHom.comp_apply υ, hυ]
      simp
    · exact AlgHom.ext fun x => rfl

/-- Weil restrictions of formally smooth algebras are formally smooth. -/
theorem IsWeilRestriction.formallySmooth {H B C : Type u} [CommRing H] [Algebra A H] [CommRing B]
    [Algebra A B] [CommRing C] [Algebra A C] [Algebra.FormallySmooth A H] {υ : H →ₐ[A] B ⊗[A] C}
    (h : IsWeilRestriction υ) : Algebra.FormallySmooth A B := by
  refine .of_comp_surjective fun S _ _ I hI f => ?_
  let g := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ A I) (AlgHom.id A C)
  have hg : Function.Surjective g :=
    TensorProduct.map_surjective (Ideal.Quotient.mkₐ_surjective A I) Function.surjective_id
  have hn : IsNilpotent (RingHom.ker (g : S ⊗[A] C →+* (S ⧸ I) ⊗[A] C)) := by
    refine ⟨2, ?_⟩
    have hk : RingHom.ker (Ideal.Quotient.mkₐ A I) = I := Ideal.Quotient.mkₐ_ker A I
    change RingHom.ker g ^ 2 = 0
    rw [Algebra.TensorProduct.rTensor_ker _ (Ideal.Quotient.mkₐ_surjective A I), hk,
      ← Ideal.map_pow, hI, Ideal.map_bot, Ideal.zero_eq_bot]
  let φ := (Algebra.TensorProduct.map f (AlgHom.id A C)).comp υ
  obtain ⟨ψ, hψ, -⟩ := h S (Algebra.FormallySmooth.liftOfSurjective φ g hg hn)
  refine ⟨ψ, (h _ φ).unique ?_ rfl⟩
  rw [← Algebra.FormallySmooth.comp_liftOfSurjective φ g hg hn, ← hψ]
  exact AlgHom.ext fun x => (tensorMap_tensorMap _ _ _).symm

end SatakeTheory
