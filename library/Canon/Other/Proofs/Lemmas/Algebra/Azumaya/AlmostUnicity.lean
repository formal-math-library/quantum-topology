import Canon.Other.Proofs.Algebra.AlmostAzumaya
import Canon.Other.Proofs.Algebra.ClassicalShadow
import Canon.Other.Proofs.Lemmas.Algebra.AffinePoints
import Canon.Other.Proofs.Lemmas.Algebra.Center.ArtinTate
import Canon.Other.Proofs.Lemmas.Algebra.Center.CentralFibre
import Canon.Other.Proofs.Lemmas.Algebra.Center.GenericFibre
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Classical shadows of prime affine algebras finite over their centres

Over an algebraically closed field the shadow map of such an algebra is onto, and over a dense open
set of shadows it is injective, onto representations of the top dimension; every module on which
the centre acts through such a shadow is semisimple.
-/

namespace Canon

open Module (End)

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- A point of a commutative algebra is determined by its kernel. -/
theorem toMaximalSpectrum_injective {Z : Type*} [CommRing Z] [Algebra k Z] :
    Function.Injective (toMaximalSpectrum (k := k) (Z := Z)) := fun τ τ' h => AlgHom.ext fun z => by
  have hz : z - algebraMap k Z (τ z) ∈ (toMaximalSpectrum τ).asIdeal := by
    simp [toMaximalSpectrum, RingHom.mem_ker]
  rw [h] at hz
  exact (sub_eq_zero.1 (by simpa [toMaximalSpectrum, RingHom.mem_ker] using hz)).symm

/-- Over an algebraically closed field every maximal ideal of an affine algebra is the kernel of a
point. -/
theorem toMaximalSpectrum_surjective [IsAlgClosed k] {Z : Type*} [CommRing Z] [Algebra k Z]
    [Algebra.FiniteType k Z] : Function.Surjective (toMaximalSpectrum (k := k) (Z := Z)) :=
  fun m => by
    have := m.isMaximal
    let : Field (Z ⧸ m.asIdeal) := Ideal.Quotient.field _
    have : Module.Finite k (Z ⧸ m.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing k (Z ⧸ m.asIdeal)
    let e : k ≃ₐ[k] Z ⧸ m.asIdeal := AlgEquiv.ofBijective (Algebra.ofId k _)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m.asIdeal),
      MaximalSpectrum.ext (Ideal.ext fun z => ?_)⟩
    simp [toMaximalSpectrum, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

/-- A module on which the centre acts by the character of a class at which the generic factor is
invertible is semisimple. -/
theorem isSemisimpleModule_of_generic [IsAlgClosed k] {d : ℕ} {c : Subring.center A}
    {b : Fin d → A} (hb : ∀ a, c • a ∈ Submodule.span (Subring.center A) (Set.range b))
    (hsep : ∀ i j, ∃ L : List (A × A),
      ∀ p, (L.map fun q => q.1 * b p * q.2).sum = if p = i then c • b j else 0)
    (x : Irrep k A) (hc : x.centralCharacter (toAlgebraCenter c) ≠ 0)
    (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    (hV : ∀ (z : Subalgebra.center k A) (v : V), (z : A) • v = x.centralCharacter z • v) :
    IsSemisimpleModule A V := by
  classical
  obtain ⟨ρ, rfl⟩ := x.exists_rep
  have hτ := ρ.isCentralCharacter_centralCharacter
  obtain ⟨hli, -⟩ := ρ.linearIndependent_and_span_of_generic hb hsep hc
  have hker : ∀ a, ρ.rep a = 0 → ∀ v : V, a • v = 0 := fun a ha v => by
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hb a)
    have h0 : ∑ i, (Irrep.mk ρ).centralCharacter (toAlgebraCenter (f i)) • ρ.rep (b i) = 0 := by
      have := congrArg ρ.rep hf
      simpa [map_sum, hτ.map_smul, ha] using this
    have hf0 := Fintype.linearIndependent_iff.1 hli _ h0
    have hcv : (Irrep.mk ρ).centralCharacter (toAlgebraCenter c) • a • v = 0 := by
      rw [← hV, smul_smul, show ((toAlgebraCenter c : Subalgebra.center k A) : A) * a = c • a
        from rfl, ← hf, Finset.sum_smul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Subring.smul_def, smul_eq_mul, mul_smul]
      exact (hV (toAlgebraCenter (f i)) _).trans (by rw [hf0 i, zero_smul])
    exact (smul_eq_zero.1 hcv).resolve_left hc
  let f : A →+* End k (Fin ρ.dim → k) := ρ.rep.toRingHom
  have hf : Function.Surjective f := surjective_of_isIrreducible ρ.isIrreducible
  let g := Function.surjInv hf
  have hg : ∀ (a : A) (v : V), g (f a) • v = a • v := fun a v =>
    sub_eq_zero.1 (by
      rw [← sub_smul]
      refine hker _ ?_ v
      rw [map_sub, sub_eq_zero]
      exact Function.surjInv_eq hf (f a))
  let : SMul (End k (Fin ρ.dim → k)) V := ⟨fun φ v => g φ • v⟩
  let : Module (End k (Fin ρ.dim → k)) V := Function.Surjective.moduleLeft f hf hg
  have : RingHomSurjective f := ⟨hf⟩
  have : IsSemisimpleRing (End k (Fin ρ.dim → k)) := IsSemisimpleRing.moduleEnd _ _
  let e : V →ₛₗ[f] V := { AddMonoidHom.id V with map_smul' := fun a v => (hg a v).symm }
  rw [e.isSemisimpleModule_iff_of_bijective Function.bijective_id]
  infer_instance

/-- The shadows of an algebra with affine domain centre at which a given nonzero central element
does not vanish form a dense open set. -/
theorem isOpen_and_dense_compl_zeroLocus [IsAlgClosed k] {Z : Type*} [CommRing Z] [IsDomain Z]
    [Algebra k Z] [Algebra.FiniteType k Z] {c : Z} (hc : c ≠ 0) :
    IsOpen {m : MaximalSpectrum Z | c ∉ m.asIdeal} ∧
      Dense {m : MaximalSpectrum Z | c ∉ m.asIdeal} := by
  have ho : IsOpen (MaximalSpectrum.toPrimeSpectrum ⁻¹'
      (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum Z))) :=
    isOpen_induced PrimeSpectrum.isOpen_basicOpen
  refine ⟨ho, fun m => ?_⟩
  rw [mem_closure_iff]
  intro O hO hmO
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨_, ⟨f, rfl⟩, hfm, hfW⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmO hW
  have hf : f ≠ 0 := fun h => hfm (by rw [h]; exact Ideal.zero_mem _)
  obtain ⟨σ, hσ⟩ := exists_algHom_ne_zero (k := k) (mul_ne_zero hf hc)
  rw [map_mul, mul_ne_zero_iff] at hσ
  exact ⟨toMaximalSpectrum σ, hfW hσ.1, hσ.2⟩

namespace IsAffineAlmostAzumaya

variable (hA : IsAffineAlmostAzumaya k A)
include hA

/-- An affine almost-Azumaya algebra is finite over the centre read as a subring. -/
theorem finite_subringCenter : Module.Finite (Subring.center A) A := by
  obtain ⟨s, hs⟩ := hA.finite_center.fg_top
  refine ⟨⟨s, Submodule.eq_top_iff'.2 fun a => ?_⟩⟩
  obtain ⟨f, _, rfl⟩ := Submodule.mem_span_finset.1
    (hs.symm ▸ Submodule.mem_top : a ∈ Submodule.span (Subalgebra.center k A) (s : Set A))
  exact Submodule.sum_mem _ fun x hx =>
    Submodule.smul_mem _ (⟨(f x).1, (f x).2⟩ : Subring.center A) (Submodule.subset_span hx)

/-- The centre of an affine almost-Azumaya algebra is a domain. -/
theorem isDomain_center : IsDomain (Subalgebra.center k A) :=
  have := hA.isPrimeRing
  let f : Subalgebra.center k A ≃+* Subring.center A :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  f.toMulEquiv.isDomain

variable [IsAlgClosed k]

/-- An affine almost-Azumaya algebra has a number of classes over one shadow bounded
independently of the shadow. -/
theorem exists_encard_classicalShadow_le :
    ∃ r : ℕ, ∀ y : classicalShadowVariety k A,
      {x : Irrep k A | x.classicalShadow = y}.encard ≤ (r : ℕ∞) := by
  classical
  have := hA.finite_subringCenter
  obtain ⟨r, e, he⟩ := Module.Finite.exists_fin (R := Subring.center A) (M := A)
  refine ⟨r, fun y => ?_⟩
  rcases Set.eq_empty_or_nonempty {x : Irrep k A | x.classicalShadow = y} with h | ⟨x₀, hx₀⟩
  · simp [h]
  · refine le_trans (Set.encard_le_encard fun x hx => ?_)
      (encard_fibre_le x₀.centralCharacter e he)
    exact toMaximalSpectrum_injective (Eq.trans hx hx₀.symm)

/-- The unicity theorem for affine almost-Azumaya algebras: the shadow map is onto, some `N > 0`
has square the rank over the centre and bounds all dimensions, and over a dense open set of
shadows there is one class, of dimension `N`, and every module with that central character is
semisimple. -/
theorem exists_unicity :
    Function.Surjective (Irrep.classicalShadow (k := k) (A := A)) ∧
      ∃ N : ℕ, 0 < N ∧ rankOverCenter A = ((N ^ 2 : ℕ) : Cardinal) ∧
        (∀ x : Irrep k A, x.dim ≤ N) ∧
        ∃ U : Set (classicalShadowVariety k A), IsOpen U ∧ Dense U ∧
          (∀ x : Irrep k A, x.classicalShadow ∈ U → x.dim = N) ∧
          (∀ x y : Irrep k A, x.classicalShadow = y.classicalShadow → x.classicalShadow ∈ U →
            x = y) ∧
          ∀ (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
            (τ : Subalgebra.center k A →ₐ[k] k),
            (∀ (z : Subalgebra.center k A) (v : V), (z : A) • v = τ z • v) →
            toMaximalSpectrum τ ∈ U → IsSemisimpleModule A V := by
  classical
  have := hA.isPrimeRing
  have := hA.finiteType
  have := hA.finite_center
  have := hA.finite_subringCenter
  have := hA.isDomain_center
  have := finiteType_center k A
  obtain ⟨d, c, b, hd, hrank, hc0, hb, hsep⟩ := exists_generic_basis (A := A)
  have hc0' : toAlgebraCenter (k := k) c ≠ 0 := fun h =>
    hc0 (Subtype.ext (congrArg (fun z : Subalgebra.center k A => (z : A)) h))
  obtain ⟨τ₀, hτ₀⟩ := exists_algHom_ne_zero (k := k) hc0'
  obtain ⟨x₀, hx₀⟩ := exists_centralCharacter_eq (A := A) τ₀
  have hN : x₀.dim ^ 2 = d := sq_dim_eq_of_generic hb hsep (by rwa [hx₀])
  obtain ⟨hopen, hdense⟩ := isOpen_and_dense_compl_zeroLocus (k := k) hc0'
  have hdim : ∀ x : Irrep k A, x.centralCharacter (toAlgebraCenter c) ≠ 0 → x.dim = x₀.dim :=
    fun x hx => Nat.pow_left_injective two_ne_zero
      ((sq_dim_eq_of_generic hb hsep hx).trans hN.symm)
  refine ⟨fun y => ?_, x₀.dim, x₀.dim_pos, by rw [hrank, hN], fun x => ?_, _, hopen, hdense, hdim,
    fun x y hxy hx => ?_, fun V _ _ _ _ τ hV hτ => ?_⟩
  · obtain ⟨τ, rfl⟩ := toMaximalSpectrum_surjective (k := k) y
    obtain ⟨x, rfl⟩ := exists_centralCharacter_eq (A := A) τ
    exact ⟨x, rfl⟩
  · have h := sq_dim_le_rankOverCenter x
    rw [hrank, ← hN, Nat.cast_le] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) h
  · have hτ := toMaximalSpectrum_injective hxy
    by_contra hne
    have h := sum_sq_dim_le y.centralCharacter {x, y} (by simp [hτ]) b c
      (by rw [← hτ]; exact hx) hb
    rw [Finset.sum_pair hne, sq_dim_eq_of_generic hb hsep (x := x) hx,
      sq_dim_eq_of_generic hb hsep (x := y) (by rw [← hτ]; exact hx)] at h
    omega
  · obtain ⟨x, rfl⟩ := exists_centralCharacter_eq (A := A) τ
    exact isSemisimpleModule_of_generic hb hsep x hτ V hV

/-- An affine almost-Azumaya algebra has a PI degree, a positive integer. -/
theorem exists_hasPIDegree : ∃ D : ℕ, 0 < D ∧ HasPIDegree A D := by
  obtain ⟨-, N, hN0, hN, -⟩ := exists_unicity.{_, _, 0} hA
  exact ⟨N, hN0, hA.isPrimeRing, by rw [hN, Nat.cast_pow]⟩

end IsAffineAlmostAzumaya

/-- Part (1) of the unicity theorem for representations, with the PI degree given. -/
theorem IsAffineAlmostAzumaya.unicity_of_hasPIDegree [IsAlgClosed k]
    (hA : IsAffineAlmostAzumaya k A) {D : ℕ} (hD : HasPIDegree A D) :
    Function.Surjective (Irrep.classicalShadow (k := k) (A := A)) ∧
      (∀ x : Irrep k A, x.dim ≤ D) ∧
      ∃ U : Set (classicalShadowVariety k A), IsOpen U ∧ Dense U ∧
        (∀ x y : Irrep k A, x.classicalShadow = y.classicalShadow → x.classicalShadow ∈ U →
          x = y ∧ x.dim = D ∧ y.dim = D) ∧
        ∀ (V : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
          (τ : Subalgebra.center k A →ₐ[k] k),
          (∀ (z : Subalgebra.center k A) (v : V), (z : A) • v = τ z • v) →
          ∀ m ∈ U, m.asIdeal = RingHom.ker τ.toRingHom → IsSemisimpleModule A V := by
  obtain ⟨hsurj, N, _, hN, hle, U, hU, hU', hdim, huniq, hss⟩ := hA.exists_unicity
  obtain rfl : D = N := hD.unique ⟨hA.isPrimeRing, by rw [hN, Nat.cast_pow]⟩
  refine ⟨hsurj, hle, U, hU, hU', fun x y hxy hx => ⟨huniq x y hxy hx, hdim x hx,
    hdim y (hxy ▸ hx)⟩, fun V _ _ _ _ τ hV m hm hker => hss V τ hV ?_⟩
  rwa [show toMaximalSpectrum τ = m from MaximalSpectrum.ext hker.symm]

end Canon
