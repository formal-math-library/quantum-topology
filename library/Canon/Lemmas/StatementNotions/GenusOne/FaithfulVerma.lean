/-
Baby Verma modules over a ring are faithful up to torsion.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeRank
import Canon.Lemmas.QuantumGroup.DCK.VermaModule
import Canon.Lemmas.StatementNotions.GenusOne.BlockRanks
import Canon.Lemmas.StatementNotions.GenusOne.RegularFibre
import Canon.Lemmas.StatementNotions.GenusOne.SeparatedFibres

/-!
# Baby Verma modules over a ring are faithful up to torsion

Let `A` be a domain over a central subalgebra `Z₁` of the specialised form `U` of a lattice, such
that the `l`-th powers of the positive root vectors vanish in `A`, and at one prime ideal those of
the negative root vectors, too, while the torus part is regular.  At the generic point `U` spans the
endomorphisms of each baby Verma module over `A`.  There are enough of them, with highest weights
that differ by `l`-th roots of unity, to exhaust the rank of `U`.  So if `Z₁` tells them apart, then
the elements of `A ⊗ U` that act on one of them as `0` are torsion.

## Main result

* `StatementNotions.GenusOne.exists_smul_sum_tmul_eq_zero`: the faithfulness.
-/

noncomputable section

open LeadingExponent Module QuantumGroup QuantumGroup.Uq TensorProduct

namespace StatementNotions.GenusOne

/-- A homomorphism that agrees with the scalars on the base ring extends to a base change. -/
private theorem exists_algHom_tensorProduct {P A U E : Type*} [CommRing P] [CommRing A]
    [Algebra P A] [Ring U] [Algebra P U] [Ring E] [Algebra A E] (π : U →+* E)
    (hπ : ∀ f, π (algebraMap P U f) = algebraMap A E (algebraMap P A f)) :
    ∃ ρ : A ⊗[P] U →ₐ[A] E, ∀ a u, ρ (a ⊗ₜ u) = a • π u := by
  let _ : Algebra P E := ((algebraMap A E).comp (algebraMap P A)).toAlgebra' fun _ _ =>
    Algebra.commutes _ _
  have : IsScalarTower P A E := .of_algebraMap_eq fun _ => rfl
  exact ⟨Algebra.TensorProduct.lift (Algebra.ofId A E) { π with commutes' := hπ }
    fun a u => Algebra.commutes a (π u), fun a u =>
      (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (Algebra.smul_def a (π u)).symm⟩

variable {I Λ k A : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ] [Field k] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {ζ : kˣ} {l : ℕ} {w : List I} {G : Type*} [AddCommGroup G]
  {cl : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →+ G}
  {ρ : G → (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)}
  {div : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →
    (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)} [CommRing A] [IsDomain A] [Algebra k A]

/-- At the generic point, the algebra spans the endomorphisms of a baby Verma module. -/
private theorem exists_fibre (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ)
    (hw : C.IsLongestWord w)
    (b : Basis ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) k (latticeSpecialization k R ζ))
    (hb : ⇑b = latticeSpecialization.monomial R hC hg hw) (h : IsCentralLattice b l cl ρ div)
    (φ : AddMonoidAlgebra k ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) →ₐ[k] A)
    (hφ : ∀ a x b, b ≠ 0 → φ (.single (a, x, b) 1) = 0)
    {P : Type} [CommRing P] [Algebra P (latticeSpecialization k R ζ)] [Algebra P A]
    [Module.Finite P (latticeSpecialization k R ζ)]
    (hP : ∀ f, ∃ z, algebraMap P (latticeSpecialization k R ζ) z = h.latticeHom f ∧
      algebraMap P A z = φ f)
    {ξ : Ideal A} [ξ.IsPrime] (hξ : ∀ r, φ (.single (Pi.single r 1, 0, 0) 1) ∈ ξ)
    (hξ' : ∀ r, φ (.single (0, rootSum R (C.wordRoot w r), 0) 1) ^ 2 - 1 ∉ ξ)
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module k Z] [IsScalarTower k A Z] [Module.Free A Z]
    [Module.Finite A Z] (hZ : finrank A Z = l ^ w.length)
    (π : latticeSpecialization k R ζ →ₐ[k] End A Z)
    (hπ : ∀ z, π (algebraMap P _ z) = algebraMap A (End A Z) (algebraMap P A z)) :
    ∃ τ : A ⊗[P] latticeSpecialization k R ζ →+* End (FractionRing A) (FractionRing A ⊗[A] Z),
      (∀ a u, τ (a ⊗ₜ u) = (a • π u).baseChange (FractionRing A)) ∧
      Submodule.span (FractionRing A) (Set.range τ) = ⊤ := by
  obtain ⟨τ, hτ⟩ := exists_algHom_tensorProduct (π : latticeSpecialization k R ζ →+* End A Z) hπ
  let κ := FractionRing A
  let σ : A ⊗[P] latticeSpecialization k R ζ →+* End κ (κ ⊗[A] Z) :=
    (Module.End.baseChangeHom A κ Z).toRingHom.comp τ.toRingHom
  have hσ a u : σ (a ⊗ₜ u) = (a • π u).baseChange κ := congrArg (LinearMap.baseChange κ) (hτ a u)
  let ι : deConciniKacSpecialization k C ζ →ₐ[k] A ⊗[P] latticeSpecialization k R ζ :=
    { toRingHom := Algebra.TensorProduct.includeRight.toRingHom.comp
        (latticeSpecialization.ofRootLattice R).toRingHom
      commutes' := fun t => by
        obtain ⟨z, hz, hz'⟩ := hP (algebraMap k _ t)
        rw [AlgHom.commutes] at hz hz'
        change 1 ⊗ₜ latticeSpecialization.ofRootLattice R (algebraMap k _ t) = algebraMap k A t ⊗ₜ 1
        rw [AlgHom.commutes, ← hz, ← hz', Algebra.TensorProduct.tmul_one_eq_one_tmul] }
  have key (s) (y : deConciniKacSpecialization k C ζ)
      (hy : latticeSpecialization.ofRootLattice R y =
        latticeSpecialization.monomial R hC hg hw (l • s)) :
      algebraMap A (A ⊗[P] latticeSpecialization k R ζ) (φ (.single s 1)) = ι y := by
    obtain ⟨z, hz, hz'⟩ := hP (.single s 1)
    rw [h.latticeHom_single, one_smul, hb, ← hy] at hz
    change _ ⊗ₜ 1 = 1 ⊗ₜ latticeSpecialization.ofRootLattice R y
    rw [← hz, ← Algebra.TensorProduct.tmul_one_eq_one_tmul, hz']
    rfl
  refine ⟨σ, hσ, span_range_eq_top_of_regular hC hl hodd hd hζ hw (R := A) (L := κ)
    (V := κ ⊗[A] Z) ?_ σ ?_ ι ξ ?_ ?_ (z := fun μ => φ (.single (0, rootSum R μ, 0) 1)) ?_ hξ'⟩
  · rw [finrank_baseChange, hZ]
  · exact fun a => (hσ a 1).trans (by ext; simp)
  · refine fun r => ⟨_, ?_, key (0, 0, Pi.single r 1) _ ?_⟩
    · rw [hφ]
      · exact zero_mem ξ
      · simp
    · rw [← specMonomial_single_pos hC hg hw, latticeSpecialization.ofRootLattice_specMonomial]
      simp [← Pi.single_smul]
  · intro r
    obtain ⟨c, -, hc⟩ := exists_negRootVector_eq_smul hC hg w r
    refine ⟨c ^ l • φ (.single (Pi.single r 1, 0, 0) 1),
      Algebra.smul_def (c ^ l) (φ _) ▸ ξ.mul_mem_left _ (hξ r), ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, ← Algebra.algebraMap_eq_smul_one,
      key _ (specMonomial hC hg hw (Pi.single r l, 0, 0)), specMonomial_single_neg, hc, smul_pow,
      map_smul]
    rw [latticeSpecialization.ofRootLattice_specMonomial]
    simp [← Pi.single_smul]
  · refine fun μ => key (0, rootSum R μ, 0) _ ?_
    rw [← specHom_K hg, ← map_pow, ← K_nsmul, specHom_K, ← specMonomial_torus hC hg hw,
      latticeSpecialization.ofRootLattice_specMonomial]
    simp

omit [Fintype I] [DecidableEq I] [IsDomain A] in
/-- A central element that multiplies a generator acts by a scalar. -/
theorem apply_eq_algebraMap {Z : Type} [AddCommGroup Z] [Module A Z] [Module k Z]
    [IsScalarTower k A Z] {π : latticeSpecialization k R ζ →ₐ[k] End A Z} {v : Z}
    (hv : Submodule.span A (Set.range fun u => π u v) = ⊤) {z : latticeSpecialization k R ζ}
    (hz : ∀ u, z * u = u * z) {s : A} (h : π z v = s • v) : π z = algebraMap A (End A Z) s := by
  refine LinearMap.ext_on_range hv fun u => ?_
  rw [← Module.End.mul_apply, ← map_mul, hz, map_mul, Module.End.mul_apply, h, map_smul,
    Module.algebraMap_end_apply]

/-- **Baby Verma modules are faithful up to torsion.**  Let `Z` be the baby Verma module with
highest weight `c` over a domain `A` with a regular point `ξ` of the torus, and let `Z₁` tell apart
the baby Verma modules whose highest weights are multiples of `c` by `l`-th roots of unity.  Then
the elements of `A ⊗ U` that act on `Z` as `0` are torsion. -/
theorem exists_smul_sum_tmul_eq_zero [IsAlgClosed k] [CharZero k] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ)
    (hw : C.IsLongestWord w) (hR : Function.Injective (rootSum R))
    (b : Basis ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) k (latticeSpecialization k R ζ))
    (hb : ⇑b = latticeSpecialization.monomial R hC hg hw) (h : IsCentralLattice b l cl ρ div)
    (φ : AddMonoidAlgebra k ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) →ₐ[k] A)
    (hφ : ∀ a x b, b ≠ 0 → φ (.single (a, x, b) 1) = 0) {c : Multiplicative Λ →* A}
    (hc : ∀ x, φ (.single (0, x, 0) 1) = c (.ofAdd x) ^ l)
    {Z₁ : Type} [CommRing Z₁] [Algebra Z₁ (latticeSpecialization k R ζ)] [Algebra Z₁ A]
    (hZ₁ : ∀ f, ∃ z, algebraMap Z₁ (latticeSpecialization k R ζ) z = h.latticeHom f ∧
      algebraMap Z₁ A z = φ f)
    (hsep : ∀ ε ε' : Multiplicative Λ →* kˣ, ε ^ l = 1 → ε' ^ l = 1 → ε ≠ ε' →
      ∃ (z : Z₁) (χ : (Multiplicative Λ →* A) → A), (∀ {Z : Type} [AddCommGroup Z] [Module A Z]
        [Module k Z] [IsScalarTower k A Z] {π : latticeSpecialization k R ζ →ₐ[k] End A Z} {v : Z}
        {c : Multiplicative Λ →* A}, (∀ i, π (latticeSpecialization.E k R ζ i) v = 0) →
        (∀ x, π (latticeSpecialization.K k R ζ x) v = c (.ofAdd x) • v) →
        π (algebraMap Z₁ _ z) v = χ c • v) ∧
      χ ((algebraMap k A : k →* A).comp ((Units.coeHom k).comp ε) * c) ≠
        χ ((algebraMap k A : k →* A).comp ((Units.coeHom k).comp ε') * c))
    {ξ : Ideal A} [ξ.IsPrime] (hξ : ∀ r, φ (.single (Pi.single r 1, 0, 0) 1) ∈ ξ)
    (hξ' : ∀ r, φ (.single (0, rootSum R (C.wordRoot w r), 0) 1) ^ 2 - 1 ∉ ξ)
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module k Z] [IsScalarTower k A Z]
    (π : latticeSpecialization k R ζ →ₐ[k] End A Z) {v : Z} (e : Basis (Fin w.length → Fin l) A Z)
    (hE : ∀ i, π (latticeSpecialization.E k R ζ i) v = 0)
    (hK : ∀ x, π (latticeSpecialization.K k R ζ x) v = c (.ofAdd x) • v)
    (he : ∀ a, e a = π (latticeSpecialization.monomial R hC hg hw (fun r => a r, 0, 0)) v)
    (hπ : ∀ z, π (algebraMap Z₁ _ z) = algebraMap A (End A Z) (algebraMap Z₁ A z))
    {ι : Type*} (t : Finset ι) (a : ι → A) (u : ι → latticeSpecialization k R ζ)
    (h0 : ∑ i ∈ t, a i • π (u i) = 0) : ∃ s : A, s ≠ 0 ∧ s • ∑ i ∈ t, a i ⊗ₜ[Z₁] u i = 0 := by
  classical
  have : NeZero l := ⟨by omega⟩
  let P := AddMonoidAlgebra k ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ))
  let U := latticeSpecialization k R ζ
  let κ := FractionRing A
  let _ : Algebra P U := h.latticeHom.toRingHom.toAlgebra' fun f x => h.latticeHom_commute f x
  let _ : Algebra P A := φ.toRingHom.toAlgebra
  obtain ⟨_, _, hrank⟩ := latticeSpecialization.free_and_finite_and_finrank hC hl hodd hd hζ hg hw
    hR (Z := P) h.latticeHom_injective fun x => by
      rw [← hb, ← h.range_latticeHom]
      exact Iff.rfl
  let tw (ε : Multiplicative Λ →* kˣ) : Multiplicative Λ →* A :=
    (algebraMap k A : k →* A).comp ((Units.coeHom k).comp ε) * c
  have htw (ε : Multiplicative Λ →* kˣ) (x) : tw ε x = algebraMap k A (ε x) * c x := rfl
  have htw1 : tw 1 = c := MonoidHom.ext fun x => by simp [htw]
  let J := {ε : Multiplicative Λ →* kˣ // ε ^ l = 1}
  have hJ : Nat.card J = l ^ finrank ℤ Λ := natCard_pow_eq (NeZero.ne l) 1
  have : Finite J := Nat.finite_of_card_ne_zero (hJ ▸ pow_ne_zero _ (NeZero.ne l))
  have : Fintype J := Fintype.ofFinite J
  have hspan' {Z : Type} [AddCommGroup Z] [Module A Z] [Module k Z] [IsScalarTower k A Z]
      {π : U →ₐ[k] End A Z} {v : Z} (e : Basis (Fin w.length → Fin l) A Z)
      (he : ∀ a, e a = π (latticeSpecialization.monomial R hC hg hw (fun r => a r, 0, 0)) v) :
      Submodule.span A (Set.range fun u => π u v) = ⊤ := by
    refine top_le_iff.mp (e.span_eq ▸ Submodule.span_mono ?_)
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (he a).symm⟩
  have key (ε : J) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module κ V) (_ : FiniteDimensional κ V)
      (τ : A ⊗[P] U →+* End κ V), finrank κ V = l ^ w.length ∧
      (∀ a, τ (algebraMap A _ a) = algebraMap A κ a • 1) ∧
      Submodule.span κ (Set.range τ) = ⊤ ∧
      (∀ (z : Z₁) (s : A), (∀ {Z : Type} [AddCommGroup Z] [Module A Z] [Module k Z]
        [IsScalarTower k A Z] {π : U →ₐ[k] End A Z} {v : Z},
        (∀ i, π (latticeSpecialization.E k R ζ i) v = 0) →
        (∀ x, π (latticeSpecialization.K k R ζ x) v = tw ε.1 (.ofAdd x) • v) →
        π (algebraMap Z₁ U z) v = s • v) → τ (1 ⊗ₜ algebraMap Z₁ U z) = algebraMap A κ s • 1) ∧
      (ε.1 = 1 → τ (∑ i ∈ t, a i ⊗ₜ u i) = 0) := by
    obtain ⟨Z', _, _, _, _, π', v', e', hE', hK', hπ', he', h0'⟩ : ∃ (Z' : Type)
        (_ : AddCommGroup Z') (_ : Module A Z') (_ : Module k Z') (_ : IsScalarTower k A Z')
        (π' : U →ₐ[k] End A Z') (v' : Z') (e' : Basis (Fin w.length → Fin l) A Z'),
        (∀ i, π' (latticeSpecialization.E k R ζ i) v' = 0) ∧
        (∀ x, π' (latticeSpecialization.K k R ζ x) v' = tw ε.1 (.ofAdd x) • v') ∧
        (∀ f, π' (h.latticeHom f) = algebraMap A (End A Z') (φ f)) ∧
        (∀ a, e' a = π' (latticeSpecialization.monomial R hC hg hw (fun r => a r, 0, 0)) v') ∧
        (ε.1 = 1 → ∑ i ∈ t, a i • π' (u i) = 0) := by
      by_cases hε : ε.1 = 1
      · refine ⟨Z, _, _, _, ‹_›, π, v, e, hE, fun x => ?_, fun f => ?_, he, fun _ => h0⟩
        · rw [hε, hK, htw1]
        · obtain ⟨z, hz, hz'⟩ := hZ₁ f
          rw [← hz, hπ, hz']
      · obtain ⟨Z', i1, i2, i3, i4, π', v', e', hE', hK', hπ', he'⟩ :=
          latticeSpecialization.exists_vermaModule hC hl hg hw b hb h φ hφ (tw ε.1) fun x => by
            have h1 : ε.1 (.ofAdd x) ^ l = 1 := DFunLike.congr_fun ε.2 _
            rw [hc, htw, mul_pow, ← map_pow (algebraMap k A), ← Units.val_pow_eq_pow_val, h1,
              Units.val_one, map_one, one_mul]
        exact ⟨Z', i1, i2, i3, i4, π', v', e', hE', hK', hπ', he', fun h => absurd h hε⟩
    have : Module.Free A Z' := .of_basis e'
    have : Module.Finite A Z' := .of_basis e'
    obtain ⟨τ, hτ, hspan⟩ := exists_fibre hC hl hodd hd hζ hg hw b hb h φ hφ (P := P)
      (fun f => ⟨f, rfl, rfl⟩) hξ hξ' (Z := Z') (by simp [finrank_eq_card_basis e']) π' hπ'
    refine ⟨κ ⊗[A] Z', inferInstance, inferInstance, inferInstance, τ, ?_, fun a => ?_, hspan,
      fun z s hs => ?_, fun hε => ?_⟩
    · rw [finrank_baseChange, finrank_eq_card_basis e']
      simp
    · exact (hτ a 1).trans (by ext; simp)
    · rw [hτ, one_smul, apply_eq_algebraMap (hspan' e' he') (Algebra.commutes z) (hs hE' hK')]
      ext
      simp
    · rw [map_sum, Finset.sum_congr rfl fun i _ => hτ (a i) (u i)]
      exact (map_sum (Module.End.baseChangeHom A κ Z') _ _).symm.trans
        ((congrArg _ (h0' hε)).trans (map_zero _))
  choose V i1 i2 i3 τ hV hτ hspan hval hzero using key
  obtain ⟨θ, hθ⟩ := exists_algHom_tensorProduct (P := P) (A := A)
    (Algebra.TensorProduct.includeRight : U →ₐ[Z₁] A ⊗[Z₁] U).toRingHom fun f => by
      obtain ⟨z, hz, hz'⟩ := hZ₁ f
      change 1 ⊗ₜ h.latticeHom f = φ f ⊗ₜ 1
      rw [← hz, ← hz', Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hprod (T : Finset J) (hT : (1 : Multiplicative Λ →* kˣ) ∉ T.image Subtype.val) :
      ∃ q : A ⊗[P] U, ∃ s : A, s ≠ 0 ∧ (∀ ε ∈ T, τ ε q = 0) ∧ θ q = algebraMap A _ s := by
    induction T using Finset.induction with
    | empty => exact ⟨1, 1, one_ne_zero, by simp, by rw [map_one, map_one]⟩
    | insert ε T _ ih =>
      rw [Finset.image_insert, Finset.mem_insert, not_or] at hT
      obtain ⟨q, s, hs, hq, hθq⟩ := ih hT.2
      obtain ⟨z, χ, hχ, hne⟩ := hsep 1 ε.1 (one_pow (M := Multiplicative Λ →* kˣ) l) ε.2 hT.1
      have hz : algebraMap Z₁ A z = χ c := by
        have h1 := LinearMap.congr_fun ((hπ z).symm.trans
          (apply_eq_algebraMap (hspan' e he) (Algebra.commutes z) (hχ hE hK))) (e 0)
        rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply] at h1
        simpa [Algebra.algebraMap_eq_smul_one] using congrArg (fun z => e.repr z 0) h1
      refine ⟨q * (1 ⊗ₜ algebraMap Z₁ U z - algebraMap A _ (χ (tw ε.1))),
        s * (algebraMap Z₁ A z - χ (tw ε.1)), mul_ne_zero hs (sub_ne_zero.mpr ?_),
        fun ε' hε' => ?_, ?_⟩
      · rwa [hz, ← htw1]
      · rcases Finset.mem_insert.mp hε' with rfl | hε'
        · rw [map_mul, map_sub, hval _ z _ hχ, hτ, sub_self, mul_zero]
        · rw [map_mul, hq ε' hε', zero_mul]
      · rw [map_mul, hθq, map_sub, hθ, AlgHom.commutes, map_mul, map_sub, one_smul]
        congr 2
        exact (Algebra.TensorProduct.tmul_one_eq_one_tmul z).symm
  obtain ⟨q, s, hs, hq, hθq⟩ := hprod (Finset.univ.filter fun ε => ε.1 ≠ 1) (by simp)
  refine ⟨s, hs, ?_⟩
  have hy : (∑ i ∈ t, a i ⊗ₜ[P] u i) * q = 0 := by
    refine eq_zero_of_forall_apply_eq_zero (κ := κ) τ hτ hspan ?_ ?_ fun ε => ?_
    · intro ε ε' hε
      obtain ⟨z, χ, hχ, hne⟩ := hsep ε.1 ε'.1 ε.2 ε'.2 fun h => hε (Subtype.ext h)
      exact ⟨_, _, _, fun h => hne (IsFractionRing.injective A κ h), hval ε z _ hχ, hval ε' z _ hχ⟩
    · rw [finrank_baseChange, hrank, Finset.sum_congr rfl fun ε _ => by rw [hV ε], Finset.sum_const,
        Finset.card_univ, ← Nat.card_eq_fintype_card, hJ, smul_eq_mul, ← pow_mul, ← pow_add,
        add_comm, mul_comm 2]
    · by_cases hε : ε.1 = 1
      · rw [map_mul, hzero ε hε, zero_mul]
      · rw [map_mul, hq ε (by simpa using hε), mul_zero]
  have h1 := congrArg θ hy
  rw [map_mul, hθq, map_zero, map_sum, Finset.sum_congr rfl fun i _ => hθ (a i) (u i),
    ← Algebra.commutes, ← Algebra.smul_def] at h1
  refine (congrArg (s • ·) (Finset.sum_congr rfl fun i _ => ?_)).trans h1
  change _ = a i • (1 ⊗ₜ[Z₁] u i)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end StatementNotions.GenusOne

end
