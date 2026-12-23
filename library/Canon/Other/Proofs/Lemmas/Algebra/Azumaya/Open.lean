import Canon.Other.Proofs.Algebra.AzumayaLocus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The Azumaya locus is open

For an algebra `A`, finite and faithful over `B`, a point lies in the Azumaya locus exactly when
some `c : B` invertible there admits elements of `A` which span up to the factor `c` and are
separated, up to the same factor, by sums of maps `x ↦ u * x * w`. So the locus is open.
-/

open scoped TensorProduct
open MulOpposite

namespace Canon

variable {B A : Type*} [CommRing B] [Ring A] [Algebra B A]

/-- Elements spanning up to a factor `c` and separated by two-sided combinations give the Azumaya
property at every point where `c` is invertible. -/
theorem mem_azumayaLocus_of_separated [Module.Finite B A] [FaithfulSMul B A]
    {m : MaximalSpectrum B} {c : B} (hc : c ∉ m.asIdeal) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → A)
    (hb : ∀ a, c • a ∈ Submodule.span B (Set.range b))
    (hsep : ∀ i j, ∃ L : List (A × A),
      ∀ p, (L.map fun q => q.1 * b p * q.2).sum = if p = i then c • b j else 0) :
    m ∈ azumayaLocus B A := by
  let S := Localization.AtPrime m.asIdeal
  let T := S ⊗[B] A
  let u : A →ₗ[B] T := TensorProduct.mk B S A 1
  have hcu : IsUnit (algebraMap B S c) :=
    IsLocalization.map_units S (⟨c, hc⟩ : m.asIdeal.primeCompl)
  have hu : ∀ a, u (c • a) = algebraMap B S c • u a := fun a => by
    rw [map_smul, algebraMap_smul]
  have hmul : ∀ a a', u (a * a') = u a * u a' := fun a a' => by
    simp [u, T, Algebra.TensorProduct.tmul_mul_tmul]
  have h1 : u 1 = 1 := rfl
  have hspan : ⊤ ≤ Submodule.span S (Set.range fun i => u (b i)) := by
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      have h : ∀ y ∈ Submodule.span B (Set.range b),
          u y ∈ Submodule.span S (Set.range fun i => u (b i)) := fun y hy => by
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          exact Submodule.subset_span ⟨i, rfl⟩
        | zero => simp
        | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
        | smul r y _ hy =>
          rw [map_smul, ← algebraMap_smul S r]; exact Submodule.smul_mem _ _ hy
      have hca := h _ (hb a)
      rw [hu, Submodule.smul_mem_iff_of_isUnit _ hcu] at hca
      rw [show x ⊗ₜ[B] a = x • u a by simp [u, T, TensorProduct.smul_tmul']]
      exact Submodule.smul_mem _ _ hca
    | add y z hy hz => exact add_mem hy hz
  have key : ∀ L : List (A × A), ∃ t : T ⊗[S] Tᵐᵒᵖ, ∀ a,
      AlgHom.mulLeftRight S T t (u a) = u ((L.map fun q => q.1 * a * q.2).sum) := fun L => by
    induction L with
    | nil => exact ⟨0, fun a => by simp⟩
    | cons q L ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨u q.1 ⊗ₜ op (u q.2) + t, fun a => by simp [ht, hmul]⟩
  have hunit : ∀ i j, ∃ t : T ⊗[S] Tᵐᵒᵖ, ∀ p,
      AlgHom.mulLeftRight S T t (u (b p)) = if p = i then u (b j) else 0 := fun i j => by
    obtain ⟨L, hL⟩ := hsep i j
    obtain ⟨t, ht⟩ := key L
    refine ⟨(↑hcu.unit⁻¹ : S) • t, fun p => ?_⟩
    rw [map_smul, LinearMap.smul_apply, ht, hL, apply_ite u, map_zero, hu, smul_ite, smul_zero,
      smul_smul, IsUnit.val_inv_mul, one_smul]
  choose t ht using hunit
  have hinj : ∀ r : S, r • (1 : T) = 0 → r = 0 := fun r hr => by
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (M := m.asIdeal.primeCompl) r
    have hx : u (x • 1) = 0 := by
      rw [map_smul, h1, ← algebraMap_smul S x, ← IsLocalization.mk'_spec' S x s, mul_smul, hr,
        smul_zero]
    obtain ⟨s', hs'⟩ := (IsLocalizedModule.eq_zero_iff m.asIdeal.primeCompl u).1 hx
    refine (IsLocalization.mk'_eq_zero_iff x s).2 ⟨s', FaithfulSMul.algebraMap_injective B A ?_⟩
    rw [map_zero, Algebra.algebraMap_eq_smul_one, mul_smul]
    exact hs'
  have hli : LinearIndependent S fun i => u (b i) :=
    Fintype.linearIndependent_iff.2 fun g hg i => by
    have h0 : ∀ j, g i • u (b j) = 0 := fun j => by
      have := congrArg (AlgHom.mulLeftRight S T (t i j)) hg
      simpa [map_sum, map_smul, ht] using this
    refine hinj _ ?_
    have hall : ∀ y ∈ Submodule.span S (Set.range fun i => u (b i)), g i • y = 0 := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h0 j
      | zero => simp
      | add y z _ _ hy hz => rw [smul_add, hy, hz, add_zero]
      | smul r y _ hy => rw [smul_comm, hy, smul_zero]
    exact hall 1 (hspan trivial)
  let e : Module.Basis ι S T := Module.Basis.mk hli hspan
  have he : ∀ i, e i = u (b i) := fun i => by simp [e]
  have : Module.Free S T := Module.Free.of_basis e
  have hsurj : Function.Surjective (AlgHom.mulLeftRight S T) := fun f => by
    refine ⟨∑ i, ∑ j, e.repr (f (e i)) j • t i j, e.ext fun p => ?_⟩
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he, ht]
    rw [Finset.sum_eq_single p (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    conv_rhs => rw [← e.sum_repr (f (u (b p)))]
    simp [he]
  have : Module.Free S Tᵐᵒᵖ := Module.Free.of_equiv (MulOpposite.opLinearEquiv S)
  have : Module.Finite S Tᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv S)
  let E : Module.End S T ≃ₗ[S] T ⊗[S] Tᵐᵒᵖ := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_linearMap, Module.finrank_tensorProduct (M := T) (M' := Tᵐᵒᵖ),
      ← (MulOpposite.opLinearEquiv S : T ≃ₗ[S] Tᵐᵒᵖ).finrank_eq])
  have hinj' : Function.Injective (AlgHom.mulLeftRight S T) := fun x y hxy =>
    OrzechProperty.injective_of_surjective_endomorphism
      ((E : _ →ₗ[S] _).comp (AlgHom.mulLeftRight S T).toLinearMap)
      (E.surjective.comp hsurj) (congrArg E hxy)
  have : FaithfulSMul S T := ⟨fun {r r'} h => sub_eq_zero.1 (hinj _ (by
    rw [sub_smul (r) r' (1 : T), h 1, sub_self]))⟩
  exact mem_azumayaLocus.2 ⟨hinj', hsurj⟩

/-- At a point of the Azumaya locus of a finite algebra some `c` invertible there admits elements
spanning up to the factor `c` and separated by two-sided combinations. -/
theorem exists_separated_of_mem_azumayaLocus [Module.Finite B A] {m : MaximalSpectrum B}
    (hm : m ∈ azumayaLocus B A) :
    ∃ (n : ℕ) (c : B) (b : Fin n → A), c ∉ m.asIdeal ∧
      (∀ a, c • a ∈ Submodule.span B (Set.range b)) ∧
      ∀ i j, ∃ L : List (A × A),
        ∀ p, (L.map fun q => q.1 * b p * q.2).sum =
          if p = i then c • b j else 0 := by
  classical
  let S := Localization.AtPrime m.asIdeal
  let T := S ⊗[B] A
  let M := m.asIdeal.primeCompl
  let u : A →ₗ[B] T := TensorProduct.mk B S A 1
  have := mem_azumayaLocus.1 hm
  have : Module.Free S T := Module.free_of_flat_of_isLocalRing
  have hmul : ∀ a a', u (a * a') = u a * u a' := fun a a' => by
    simp [u, T, Algebra.TensorProduct.tmul_mul_tmul]
  have hsurj := fun y => IsLocalizedModule.surj M u y
  choose p₀ hp₀ using fun i => hsurj (Module.finBasis S T i)
  let num := fun i => (p₀ i).1
  let den := fun i => (p₀ i).2
  have hden : ∀ i, algebraMap B S (den i).1 • Module.finBasis S T i = u (num i) := fun i => by
    rw [algebraMap_smul, ← Submonoid.smul_def, hp₀ i]
  let e := (Module.finBasis S T).unitsSMul fun i => (IsLocalization.map_units S (den i)).unit
  have he : ∀ i, e i = u (num i) := fun i => by
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, IsUnit.unit_spec, hden]
  have key : ∀ t : T ⊗[S] Tᵐᵒᵖ, ∃ (s : M) (L : List (A × A)), ∀ a,
      u (L.map fun q => q.1 * a * q.2).sum = (s : B) • AlgHom.mulLeftRight S T t (u a) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨1, [], by simp⟩
    | tmul y w =>
      obtain ⟨⟨v, s⟩, hv⟩ := hsurj y
      obtain ⟨⟨v', s'⟩, hv'⟩ := hsurj w.unop
      refine ⟨s * s', [(v, v')], fun a => ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hmul, ← hv,
        ← hv', Submonoid.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul,
        AlgHom.mulLeftRight_apply, Submonoid.coe_mul]
      rw [mul_comm (s' : B) s]
    | add t t' ih ih' =>
      obtain ⟨s, L, hL⟩ := ih
      obtain ⟨s', L', hL'⟩ := ih'
      have hsum : ∀ (r : B) (a : A) (l : List (A × A)),
          ((l.map fun q => (r • q.1, q.2)).map fun q => q.1 * a * q.2).sum =
            r • (l.map fun q => q.1 * a * q.2).sum := fun r a l => by
        induction l <;> simp_all [smul_add]
      refine ⟨s * s', (L.map fun q => ((s' : B) • q.1, q.2)) ++
        (L'.map fun q => ((s : B) • q.1, q.2)), fun a => ?_⟩
      simp only [List.map_append, List.sum_append, hsum, map_add, map_smul, hL, hL',
        LinearMap.add_apply, smul_add, smul_smul, Submonoid.coe_mul]
      rw [mul_comm (s' : B) s]
  have hij : ∀ i j, ∃ (s : M) (L : List (A × A)), ∀ p,
      (L.map fun q => q.1 * num p * q.2).sum = if p = i then (s : B) • num j else 0 := by
    intro i j
    obtain ⟨t, ht⟩ := (IsAzumaya.bij (R := S) (A := T)).2
      (e.constr S fun p => if p = i then u (num j) else 0)
    obtain ⟨s, L, hL⟩ := key t
    have heq : ∀ p, ∃ r : M, r • (L.map fun q => q.1 * num p * q.2).sum =
        r • (if p = i then (s : B) • num j else 0 : A) := fun p => by
      refine (IsLocalizedModule.eq_iff_exists M u).1 ?_
      rw [hL, ht, ← he p, Module.Basis.constr_basis]
      split_ifs <;> simp
    choose r hr using heq
    refine ⟨(∏ p, r p) * s, L.map fun q => (((∏ p, r p : M) : B) • q.1, q.2), fun p => ?_⟩
    have hsum : ∀ (x : B) (l : List (A × A)),
        ((l.map fun q => (x • q.1, q.2)).map fun q => q.1 * num p * q.2).sum =
          x • (l.map fun q => q.1 * num p * q.2).sum := fun x l => by
      induction l <;> simp_all [smul_add]
    have hp := hr p
    simp only [Submonoid.smul_def] at hp
    rw [hsum, ← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ p), Submonoid.coe_mul,
      mul_comm, mul_smul, hp, ← mul_smul]
    split_ifs
    · rw [smul_smul, Submonoid.coe_mul, Submonoid.coe_mul]; ring_nf
    · simp
  choose s L hL using hij
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := B) (M := A)
  have hgen : ∀ g : A, ∃ r : M, (r : B) • g ∈ Submodule.span B (Set.range num) := fun g => by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite M fun p => e.repr (u g) p
    choose z hz using hd
    have hu : u ((d : B) • g) = u (∑ p, z p • num p) := by
      rw [map_smul, map_sum]
      conv_lhs => rw [← e.sum_repr (u g), Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, ← he, ← algebraMap_smul S (z p), hz, smul_assoc]
    obtain ⟨r, hr⟩ := (IsLocalizedModule.eq_iff_exists M u).1 hu
    simp only [Submonoid.smul_def] at hr
    refine ⟨r * d, ?_⟩
    rw [Submonoid.coe_mul, mul_smul, hr]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  choose r hr using hgen
  let cs : M := ∏ i, ∏ j, s i j
  let cg : M := ∏ g ∈ G, r g
  refine ⟨_, (cs * cg : M), num, (cs * cg).2, fun a => ?_, fun i j => ?_⟩
  · have ha : a ∈ Submodule.span B (G : Set A) := hG ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem g hg =>
      rw [show cg = r g * ∏ g' ∈ G.erase g, r g' from (Finset.mul_prod_erase G r hg).symm,
        ← mul_assoc, mul_comm cs, mul_assoc, mul_comm (r g), Submonoid.coe_mul, mul_smul]
      exact Submodule.smul_mem _ _ (hr g)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul x y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy
  · have hfac : cs * cg = s i j * ((∏ j' ∈ Finset.univ.erase j, s i j') *
        (∏ i' ∈ Finset.univ.erase i, ∏ j', s i' j') * cg) := by
      have h1 := Finset.mul_prod_erase Finset.univ (fun j' => s i j') (Finset.mem_univ j)
      have h2 := Finset.mul_prod_erase Finset.univ (fun i' => ∏ j', s i' j') (Finset.mem_univ i)
      simp only [← mul_assoc]
      rw [h1, h2]
    let x : B := ((∏ j' ∈ Finset.univ.erase j, s i j') *
      (∏ i' ∈ Finset.univ.erase i, ∏ j', s i' j') * cg : M)
    refine ⟨(L i j).map fun q => (x • q.1, q.2), fun p => ?_⟩
    have hsum : ∀ l : List (A × A),
        ((l.map fun q => (x • q.1, q.2)).map fun q => q.1 * num p * q.2).sum =
          x • (l.map fun q => q.1 * num p * q.2).sum := fun l => by
      induction l <;> simp_all [smul_add]
    rw [hsum, hL, hfac, Submonoid.coe_mul, mul_comm, smul_ite, smul_zero, smul_smul]

/-- The Azumaya locus of a finite faithful algebra is open. -/
theorem isOpen_azumayaLocus [Module.Finite B A] [FaithfulSMul B A] :
    IsOpen (azumayaLocus B A) := by
  rw [isOpen_iff_forall_mem_open]
  intro m hm
  obtain ⟨n, c, b, hc, hb, hsep⟩ := exists_separated_of_mem_azumayaLocus hm
  exact ⟨MaximalSpectrum.toPrimeSpectrum ⁻¹' (PrimeSpectrum.basicOpen c),
    fun m' hm' => mem_azumayaLocus_of_separated hm' b hb hsep,
    isOpen_induced PrimeSpectrum.isOpen_basicOpen, hc⟩

end Canon
