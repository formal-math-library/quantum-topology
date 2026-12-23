/-
The universal commuting pair in a Lie algebra.
-/
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# The universal commuting pair

The pairs of commuting points of a finite-dimensional Lie algebra are the points of an affine
scheme. The Lie algebra acts on its functions by derivations, and every function lies in a
representation of finite dimension.

## Main results

* `StatementNotions.CommutingPairs.exists_universalPair`
-/

open TensorProduct

namespace StatementNotions.CommutingPairs

universe u v w

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

section Coordinates

variable {R S : Type*} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

/-- The coordinate of a point of `L` over `R` that belongs to a linear form. -/
private noncomputable def coord (R : Type*) [CommRing R] [Algebra K R] (ξ : Module.Dual K L) :
    R ⊗[K] L →ₗ[K] R :=
  (TensorProduct.rid K R).toLinearMap ∘ₗ ξ.lTensor R

private theorem coord_tmul (ξ : Module.Dual K L) (r : R) (x : L) :
    coord R ξ (r ⊗ₜ x) = ξ x • r := by
  simp [coord]

private theorem coord_rTensor (ξ : Module.Dual K L) (g : R →ₗ[K] S) (z : R ⊗[K] L) :
    coord S ξ (g.rTensor L z) = g (coord R ξ z) := by
  induction z with
  | zero => simp
  | tmul r x => simp [coord_tmul]
  | add z z' h h' => simp only [map_add, h, h']

private theorem coord_lTensor (ξ : Module.Dual K L) (f : L →ₗ[K] L) (z : R ⊗[K] L) :
    coord R ξ (f.lTensor R z) = coord R (ξ ∘ₗ f) z := by
  induction z with
  | zero => simp
  | tmul r x => simp [coord_tmul]
  | add z z' h h' => simp only [map_add, h, h']

/-- The coordinates in a basis determine a point. -/
private theorem eq_of_coord_eq {ι : Type*} [Finite ι] (v : Module.Basis ι K L) {z z' : R ⊗[K] L}
    (h : ∀ i, coord R (v.coord i) z = coord R (v.coord i) z') : z = z' := by
  refine (v.baseChange R).ext_elem fun i => ?_
  have h1 : ∀ z : R ⊗[K] L, (v.baseChange R).repr z i = coord R (v.coord i) z := fun z => by
    induction z with
    | zero => simp
    | tmul r x => simp [coord_tmul, Module.Basis.baseChange_repr_tmul]
    | add z z' h h' => simp only [map_add, Finsupp.add_apply, h, h']
  rw [h1, h1, h]

private theorem lie_rTensor (D : Derivation K R R) (z z' : R ⊗[K] L) :
    (D : R →ₗ[K] R).rTensor L ⁅z, z'⁆ =
      ⁅(D : R →ₗ[K] R).rTensor L z, z'⁆ + ⁅z, (D : R →ₗ[K] R).rTensor L z'⁆ := by
  induction z with
  | zero => simp
  | add z₁ z₂ h h' => simp only [add_lie, map_add, h, h']; abel
  | tmul r x =>
    induction z' with
    | zero => simp
    | add z₁ z₂ h h' => simp only [lie_add, map_add, h, h']; abel
    | tmul r' x' =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul,
        Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, add_tmul]
      rw [add_comm, mul_comm r']

private theorem lie_lTensor (x : L) (z z' : R ⊗[K] L) :
    (LieAlgebra.ad K L x).lTensor R ⁅z, z'⁆ =
      ⁅(LieAlgebra.ad K L x).lTensor R z, z'⁆ + ⁅z, (LieAlgebra.ad K L x).lTensor R z'⁆ := by
  induction z with
  | zero => simp
  | add z₁ z₂ h h' => simp only [add_lie, map_add, h, h']; abel
  | tmul r y =>
    induction z' with
    | zero => simp
    | add z₁ z₂ h h' => simp only [lie_add, map_add, h, h']; abel
    | tmul r' y' =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.lTensor_tmul,
        LieAlgebra.ad_apply, ← tmul_add]
      rw [← leibniz_lie]

private theorem map_lie_rTensor (g : R →ₐ[K] S) (z z' : R ⊗[K] L) :
    g.toLinearMap.rTensor L ⁅z, z'⁆ = ⁅g.toLinearMap.rTensor L z, g.toLinearMap.rTensor L z'⁆ :=
  LieHom.map_lie (LieAlgebra.ExtendScalars.map g (LieHom.id : L →ₗ⁅K⁆ L)) z z'

end Coordinates

/-- Finite-dimensional representations in an algebra on which a Lie algebra acts by derivations. -/
private theorem exists_lieSubmodule_mul {Q : Type*} [CommRing Q] [Algebra K Q] [LieRingModule L Q]
    [LieModule K L Q] (h : ∀ (x : L) (q r : Q), ⁅x, q * r⁆ = q * ⁅x, r⁆ + r * ⁅x, q⁆) {q r : Q}
    (hq : ∃ N : LieSubmodule K L Q, FiniteDimensional K N ∧ q ∈ N)
    (hr : ∃ N : LieSubmodule K L Q, FiniteDimensional K N ∧ r ∈ N) :
    ∃ N : LieSubmodule K L Q, FiniteDimensional K N ∧ q * r ∈ N := by
  obtain ⟨N, hN, hq⟩ := hq
  obtain ⟨N', hN', hr⟩ := hr
  refine ⟨⟨N.toSubmodule * N'.toSubmodule, fun {x m} hm => ?_⟩,
    Module.Finite.iff_fg.2 (.mul (Module.Finite.iff_fg.1 hN) (Module.Finite.iff_fg.1 hN')),
    Submodule.mul_mem_mul hq hr⟩
  refine Submodule.mul_induction_on hm (fun a ha b hb => ?_) fun a b ha hb => ?_
  · rw [h]
    exact add_mem (Submodule.mul_mem_mul ha (N'.lie_mem hb))
      (mul_comm b _ ▸ Submodule.mul_mem_mul (N.lie_mem ha) hb)
  · rw [lie_add]
    exact (N.toSubmodule * N'.toSubmodule).add_mem ha hb

/-- **The universal commuting pair** of a finite-dimensional Lie algebra. -/
theorem exists_universalPair (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] :
    ∃ (Q : Type u) (_ : CommRing Q) (_ : Algebra K Q) (_ : LieRingModule L Q)
      (_ : LieModule K L Q) (d : L → Derivation K Q Q) (a b : Q ⊗[K] L),
      (∀ x q, ⁅x, q⁆ = d x q) ∧
      (∀ x, (d x : Q →ₗ[K] Q).rTensor L a + (LieAlgebra.ad K L x).lTensor Q a = 0) ∧
      (∀ x, (d x : Q →ₗ[K] Q).rTensor L b + (LieAlgebra.ad K L x).lTensor Q b = 0) ∧
      ⁅a, b⁆ = 0 ∧ (∀ q : Q, ∃ N : LieSubmodule K L Q, FiniteDimensional K N ∧ q ∈ N) ∧
      ∀ (R : Type w) [CommRing R] [Algebra K R] (a' b' : R ⊗[K] L), ⁅a', b'⁆ = 0 →
        ∃ g : Q →ₐ[K] R, g.toLinearMap.rTensor L a = a' ∧ g.toLinearMap.rTensor L b = b' := by
  classical
  obtain ⟨n, v⟩ : ∃ n, Nonempty (Module.Basis (Fin n) K L) := ⟨_, ⟨Module.finBasis K L⟩⟩
  obtain ⟨v⟩ := v
  let P := MvPolynomial (Bool × Fin n) K
  let a : Bool → P ⊗[K] L := fun p => ∑ i, MvPolynomial.X (p, i) ⊗ₜ v i
  have ha : ∀ p i, coord P (v.coord i) (a p) = MvPolynomial.X (p, i) := fun p i => by
    simp [a, coord_tmul, Finsupp.single_apply]
  -- the derivations of the polynomials
  let d : L → Derivation K P P := fun x => MvPolynomial.mkDerivation K fun s =>
    -coord P (v.coord s.2) ((LieAlgebra.ad K L x).lTensor P (a s.1))
  have hda : ∀ x p, (d x : P →ₗ[K] P).rTensor L (a p) = -(LieAlgebra.ad K L x).lTensor P (a p) :=
    fun x p => eq_of_coord_eq v fun i => by
      rw [coord_rTensor, ha, Derivation.coeFn_coe, MvPolynomial.mkDerivation_X, map_neg]
  have hadd : ∀ x y, d (x + y) = d x + d y := fun x y => MvPolynomial.derivation_ext fun s => by
    simp only [d, Derivation.add_apply, MvPolynomial.mkDerivation_X, map_add, LinearMap.lTensor_add,
      LinearMap.add_apply, neg_add]
  have hsmul : ∀ (c : K) x, d (c • x) = c • d x := fun c x =>
    MvPolynomial.derivation_ext fun s => by
      simp only [d, Derivation.smul_apply, MvPolynomial.mkDerivation_X, map_smul,
        LinearMap.lTensor_smul, LinearMap.smul_apply, smul_neg]
  have hdd : ∀ x y p i, d x (d y (MvPolynomial.X (p, i))) = coord P (v.coord i)
      ((LieAlgebra.ad K L y * LieAlgebra.ad K L x).lTensor P (a p)) := fun x y p i => by
    rw [← ha, ← Derivation.coeFn_coe (d y), ← coord_rTensor, hda, ← Derivation.coeFn_coe (d x),
      ← coord_rTensor, map_neg, ← LinearMap.comp_apply (LinearMap.rTensor _ _),
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hda]
    simp only [map_neg, neg_neg, LinearMap.lTensor_mul, Module.End.mul_apply]
  have hlie : ∀ x y, d ⁅x, y⁆ = ⁅d x, d y⁆ := fun x y => MvPolynomial.derivation_ext fun s => by
    rw [Derivation.commutator_apply, hdd, hdd, ← map_sub, ← LinearMap.sub_apply,
      ← LinearMap.lTensor_sub, ← ha, ← Derivation.coeFn_coe, ← coord_rTensor, hda,
      ← LinearMap.neg_apply, ← LinearMap.lTensor_neg]
    refine congrArg (fun f : L →ₗ[K] L => coord P (v.coord s.2) (f.lTensor P (a s.1))) ?_
    ext z
    simp
  -- the ideal of the relations
  let J : Ideal P := Ideal.span (Set.range fun ξ : Module.Dual K L => coord P ξ ⁅a false, a true⁆)
  have hJ : ∀ x, ∀ f ∈ J, d x f ∈ J := fun x f hf => by
    induction hf using Submodule.span_induction with
    | zero => simp
    | add f g _ _ hf hg => simpa using J.add_mem hf hg
    | smul r f hf' hf =>
      simpa using J.add_mem (J.mul_mem_left r hf) (J.mul_mem_right (d x r) hf')
    | mem f hf =>
      obtain ⟨ξ, rfl⟩ := hf
      dsimp only
      rw [← Derivation.coeFn_coe, ← coord_rTensor, lie_rTensor, hda, hda, neg_lie, lie_neg,
        ← neg_add, ← lie_lTensor, map_neg, coord_lTensor]
      exact J.neg_mem (Ideal.subset_span ⟨_, rfl⟩)
  let π : P →ₐ[K] P ⧸ J := Ideal.Quotient.mkₐ K J
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective K J
  have hπ0 : ∀ f, π f = 0 ↔ f ∈ J := fun f => Ideal.Quotient.eq_zero_iff_mem
  let D : L → Derivation K (P ⧸ J) (P ⧸ J) := fun x =>
    Derivation.liftOfSurjective hπ (d := d x) fun f hf => (hπ0 _).2 (hJ x f ((hπ0 f).1 hf))
  have hD : ∀ x f, D x (π f) = π (d x f) := fun x f => Derivation.liftOfSurjective_apply hπ _ f
  let : LieRingModule L (P ⧸ J) :=
    { bracket := fun x q => D x q
      add_lie := fun x y q => by
        obtain ⟨f, rfl⟩ := hπ q
        change D (x + y) (π f) = D x (π f) + D y (π f)
        simp only [hD, hadd, Derivation.add_apply, map_add]
      lie_add := fun x q r => map_add (D x) q r
      leibniz_lie := fun x y q => by
        obtain ⟨f, rfl⟩ := hπ q
        change D x (D y (π f)) = D ⁅x, y⁆ (π f) + D y (D x (π f))
        simp only [hD, hlie, Derivation.commutator_apply, map_sub, sub_add_cancel] }
  let : LieModule K L (P ⧸ J) :=
    { smul_lie := fun c x q => by
        obtain ⟨f, rfl⟩ := hπ q
        change D (c • x) (π f) = c • D x (π f)
        simp only [hD, hsmul, Derivation.smul_apply, map_smul]
      lie_smul := fun c x q => (D x).map_smul c q }
  have hDa : ∀ x p, (D x : P ⧸ J →ₗ[K] P ⧸ J).rTensor L (π.toLinearMap.rTensor L (a p)) +
      (LieAlgebra.ad K L x).lTensor (P ⧸ J) (π.toLinearMap.rTensor L (a p)) = 0 := fun x p => by
    have h : (D x : P ⧸ J →ₗ[K] P ⧸ J) ∘ₗ π.toLinearMap = π.toLinearMap ∘ₗ (d x : P →ₗ[K] P) :=
      LinearMap.ext fun f => hD x f
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h, LinearMap.rTensor_comp,
      LinearMap.comp_apply, hda, ← LinearMap.comp_apply (LinearMap.lTensor _ _),
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
      ← map_add, neg_add_cancel, map_zero]
  refine ⟨P ⧸ J, inferInstance, inferInstance, inferInstance, inferInstance, D,
    π.toLinearMap.rTensor L (a false), π.toLinearMap.rTensor L (a true), fun _ _ => rfl,
    fun x => hDa x false, fun x => hDa x true, ?_, fun q => ?_, fun R _ _ a' b' hab => ?_⟩
  · refine eq_of_coord_eq v fun i => ?_
    rw [← map_lie_rTensor, coord_rTensor, map_zero]
    exact (hπ0 _).2 (Ideal.subset_span ⟨_, rfl⟩)
  · obtain ⟨f, rfl⟩ := hπ q
    induction f using MvPolynomial.induction_on with
    | C c =>
      refine ⟨⟨Submodule.span K {1}, fun {x m} hm => ?_⟩, Module.Finite.iff_fg.2
        (Submodule.fg_span (Set.finite_singleton _)), Submodule.mem_span_singleton.2 ⟨c, ?_⟩⟩
      · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
        change D x (r • 1) ∈ Submodule.span K {1}
        rw [Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]
        exact zero_mem _
      · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    | add f g hf hg =>
      obtain ⟨N, hN, hf⟩ := hf
      obtain ⟨N', hN', hg⟩ := hg
      refine ⟨N ⊔ N', ?_, map_add π f g ▸
        add_mem (le_sup_left (a := N) hf) (le_sup_right (a := N) hg)⟩
      change FiniteDimensional K (N ⊔ N').toSubmodule
      rw [LieSubmodule.sup_toSubmodule]
      exact Submodule.finiteDimensional_sup _ _
    | mul_X f s hf =>
      rw [map_mul]
      refine exists_lieSubmodule_mul (fun x q r => (D x).leibniz q r) hf ?_
      obtain ⟨V, hV⟩ : ∃ V, V = Submodule.span K (Set.range fun i => π (MvPolynomial.X (s.1, i))) :=
        ⟨_, rfl⟩
      have hmem : ∀ i, π (MvPolynomial.X (s.1, i)) ∈ V := fun i =>
        hV ▸ Submodule.subset_span ⟨i, rfl⟩
      have h : ∀ x, V ≤ V.comap (D x : P ⧸ J →ₗ[K] P ⧸ J) := fun x => by
        rw (occs := .pos [1]) [hV]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        change D x (π _) ∈ V
        rw [hD, ← ha, ← Derivation.coeFn_coe, ← coord_rTensor, hda, map_neg, map_neg, coord_lTensor]
        simp only [a, map_sum, coord_tmul, map_smul]
        exact V.neg_mem (sum_mem fun j _ => V.smul_mem _ (hmem j))
      exact ⟨⟨V, fun {x m} hm => h x hm⟩, Module.Finite.iff_fg.2 (hV ▸
        Submodule.fg_span (Set.finite_range _)), hmem s.2⟩
  · let c : Bool → R ⊗[K] L := fun p => cond p b' a'
    let g₀ : P →ₐ[K] R := MvPolynomial.aeval fun s => coord R (v.coord s.2) (c s.1)
    have hg : ∀ p, g₀.toLinearMap.rTensor L (a p) = c p := fun p => eq_of_coord_eq v fun i => by
      rw [coord_rTensor, ha]
      exact MvPolynomial.aeval_X _ _
    have hgJ : J ≤ RingHom.ker g₀ := Ideal.span_le.2 (by
      rintro _ ⟨ξ, rfl⟩
      change g₀.toLinearMap _ = 0
      rw [← coord_rTensor, map_lie_rTensor, hg, hg]
      exact (congrArg _ hab).trans (map_zero _))
    have hgπ : (Ideal.Quotient.liftₐ J g₀ fun f hf => hgJ hf).toLinearMap ∘ₗ π.toLinearMap =
        g₀.toLinearMap := LinearMap.ext fun f => rfl
    refine ⟨Ideal.Quotient.liftₐ J g₀ fun f hf => hgJ hf, ?_, ?_⟩ <;>
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hgπ, hg] <;> rfl

end StatementNotions.CommutingPairs
