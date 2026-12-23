import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization

/-!
# Homomorphisms from the specialised form of a lattice

A homomorphism from the specialised form of a lattice datum to an algebra is a homomorphism from
`U_ζ` and a homomorphism from the torus that agree on the root lattice and satisfy the commutation
relations.

## Main result

* `Uq.latticeSpecialization.existsUnique_algHom`
-/

namespace QuantumGroup.Uq.latticeSpecialization

variable {I Λ k B : Type*} [AddCommGroup Λ] {C : CartanDatum I} [Field k] {R : LatticeDatum C Λ}
  {ζ : kˣ} [Ring B] [Algebra k B]

/-- **Homomorphisms from the specialised form of a lattice**: the values on `U_ζ` and on the torus
elements determine a homomorphism. -/
theorem existsUnique_algHom (hR : Function.Injective (rootSum R))
    (φ : deConciniKacSpecialization k C ζ →ₐ[k] B) (κ : Multiplicative Λ →* B)
    (hκ : ∀ μ, φ (deConciniKacSpecialization.K k C ζ μ) = κ (.ofAdd (rootSum R μ)))
    (hE : ∀ x i, κ (.ofAdd x) * φ (deConciniKacSpecialization.E k C ζ i) =
      ((ζ ^ R.pairing i x : kˣ) : k) • (φ (deConciniKacSpecialization.E k C ζ i) * κ (.ofAdd x)))
    (hF : ∀ x i, κ (.ofAdd x) * φ (deConciniKacSpecialization.F k C ζ i) =
      ((ζ ^ (-R.pairing i x) : kˣ) : k) •
        (φ (deConciniKacSpecialization.F k C ζ i) * κ (.ofAdd x))) :
    ∃! Φ : latticeSpecialization k R ζ →ₐ[k] B,
      Φ.comp (ofRootLattice R) = φ ∧ ∀ x, Φ (K k R ζ x) = κ (.ofAdd x) := by
  -- torus elements can be moved to the right
  have hcomm (x : Λ) (u : deConciniKacSpecialization k C ζ) :
      ∃ v, K k R ζ x * ofRootLattice R u = ofRootLattice R v * K k R ζ x ∧
        κ (.ofAdd x) * φ u = φ v * κ (.ofAdd x) := by
    have hu : u ∈ Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ) ∪
        Set.range (deConciniKacSpecialization.F k C ζ) ∪
        Set.range (deConciniKacSpecialization.K k C ζ)) := by
      rw [deConciniKacSpecialization.adjoin_eq_top]
      trivial
    induction hu using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
      · refine ⟨((ζ ^ R.pairing i x : kˣ) : k) • deConciniKacSpecialization.E k C ζ i, ?_, ?_⟩
        · rw [map_smul, ofRootLattice_E, K_mul_E, smul_mul_assoc]
        · rw [map_smul, hE, smul_mul_assoc]
      · refine ⟨((ζ ^ (-R.pairing i x) : kˣ) : k) • deConciniKacSpecialization.F k C ζ i, ?_, ?_⟩
        · rw [map_smul, ofRootLattice_F, K_mul_F, smul_mul_assoc]
        · rw [map_smul, hF, smul_mul_assoc]
      · refine ⟨deConciniKacSpecialization.K k C ζ μ, ?_, ?_⟩
        · rw [ofRootLattice_K, K_mul_K, K_mul_K, add_comm]
        · rw [hκ, ← map_mul κ, ← map_mul κ, mul_comm]
    | algebraMap r =>
      refine ⟨algebraMap k _ r, ?_, ?_⟩
      · rw [AlgHom.commutes, Algebra.commutes]
      · rw [AlgHom.commutes, Algebra.commutes]
    | add y z _ _ hy hz =>
      obtain ⟨y', hy, hy'⟩ := hy
      obtain ⟨z', hz, hz'⟩ := hz
      exact ⟨y' + z', by rw [map_add, map_add, mul_add, add_mul, hy, hz],
        by rw [map_add, map_add, mul_add, add_mul, hy', hz']⟩
    | mul y z _ _ hy hz =>
      obtain ⟨y', hy, hy'⟩ := hy
      obtain ⟨z', hz, hz'⟩ := hz
      exact ⟨y' * z', by rw [map_mul, map_mul, ← mul_assoc, hy, mul_assoc, hz, mul_assoc],
        by rw [map_mul, map_mul, ← mul_assoc, hy', mul_assoc, hz', mul_assoc]⟩
  -- the value at `u K_x` is `φ u κ x`
  let s : Λ ⧸ (rootSum R).range → Λ := Quotient.out
  have hs (c) : (s c : Λ ⧸ (rootSum R).range) = c := QuotientAddGroup.out_eq' c
  let e : ((Λ ⧸ (rootSum R).range) →₀ deConciniKacSpecialization k C ζ) ≃ₗ[k]
      latticeSpecialization k R ζ :=
    LinearEquiv.ofBijective _ (bijective_sumMap (k := k) (R := RootDatum.rootLattice C)
      (rootSum R) (rootSum_root R) (pairing_rootSum R) ζ hR hs)
  have he (c) (u : deConciniKacSpecialization k C ζ) :
      e (Finsupp.single c u) = ofRootLattice R u * K k R ζ (s c) :=
    sumMap_single (R := RootDatum.rootLattice C) _ _ _ ζ s c u
  let Φ : latticeSpecialization k R ζ →ₗ[k] B := (Finsupp.lsum k fun c =>
    LinearMap.mulRight k (κ (.ofAdd (s c))) ∘ₗ φ.toLinearMap) ∘ₗ e.symm.toLinearMap
  have hΦ (u) (x) : Φ (ofRootLattice R u * K k R ζ x) = φ u * κ (.ofAdd x) := by
    obtain ⟨μ, hμ⟩ : x - s x ∈ (rootSum R).range := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hs, sub_self]
    have h : e (Finsupp.single (x : Λ ⧸ (rootSum R).range)
        (u * deConciniKacSpecialization.K k C ζ μ)) = ofRootLattice R u * K k R ζ x := by
      rw [he, map_mul, ofRootLattice_K, mul_assoc, K_mul_K, hμ, sub_add_cancel]
    rw [← h]
    change Finsupp.lsum k _ (e.symm (e _)) = _
    rw [e.symm_apply_apply, Finsupp.lsum_single]
    change φ (u * deConciniKacSpecialization.K k C ζ μ) * κ (.ofAdd (s x)) = _
    rw [map_mul, hκ, mul_assoc, ← map_mul, ← ofAdd_add, hμ, sub_add_cancel]
  have hind {p : latticeSpecialization k R ζ → Prop} (h0 : p 0)
      (hadd : ∀ y z, p y → p z → p (y + z)) (h : ∀ u x, p (ofRootLattice R u * K k R ζ x)) (y) :
      p y := by
    obtain ⟨a, rfl⟩ := e.surjective y
    induction a using Finsupp.induction_linear with
    | zero => rwa [map_zero]
    | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
    | single c u => exact he c u ▸ h u _
  have hΦ0 (u) : Φ (ofRootLattice R u) = φ u := by
    simpa [K_zero] using hΦ u 0
  have hmul (y z) : Φ (y * z) = Φ y * Φ z := by
    refine hind (p := fun y => Φ (y * z) = Φ y * Φ z) (by simp)
      (fun y y' h h' => by rw [add_mul, map_add, map_add, add_mul, h, h']) (fun u x => ?_) y
    refine hind (p := fun z => Φ (ofRootLattice R u * K k R ζ x * z) = _ * Φ z) (by simp)
      (fun y y' h h' => by rw [mul_add, map_add, map_add, mul_add, h, h']) (fun v y => ?_) z
    obtain ⟨v', h, h'⟩ := hcomm x v
    rw [mul_assoc, ← mul_assoc (K k R ζ x), h, mul_assoc, K_mul_K, ← mul_assoc, ← map_mul, hΦ, hΦ,
      hΦ, mul_assoc (φ u), ← mul_assoc (κ _), h', map_mul, ofAdd_add, map_mul]
    simp only [mul_assoc]
  refine ⟨AlgHom.ofLinearMap Φ (by simpa using hΦ0 1) hmul,
    ⟨AlgHom.ext hΦ0, fun x => by simpa using hΦ 1 x⟩, fun Ψ hΨ => AlgHom.ext fun y => ?_⟩
  refine hind (p := fun y => Ψ y = Φ y) (by simp)
    (fun y y' h h' => by rw [map_add, map_add, h, h']) (fun u x => ?_) y
  rw [map_mul, hΨ.2, hΦ, ← hΨ.1]
  rfl

end QuantumGroup.Uq.latticeSpecialization
