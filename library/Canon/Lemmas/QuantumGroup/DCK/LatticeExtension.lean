/-
Algebra maps out of the specialised form of a lattice datum.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeRelations
import Canon.QuantumGroup.DeConciniKacSpecialization.Sanity

/-!
# Algebra maps out of the specialised form of a lattice

## Main definitions

* `Uq.latticeSpecialization.ofRootLattice`: the inclusion of the form of the root lattice.

## Main results

* `Uq.latticeSpecialization.exists_algHom`: an algebra map on the form of the root lattice and
  values of the torus elements with the right commutation rules have a common extension.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

namespace latticeSpecialization

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  (R : LatticeDatum C Λ) (ζ : kˣ)

/-- The map from the root lattice to the lattice of a lattice datum. -/
private def rootSum : (I →₀ ℤ) →+ Λ :=
  (Finsupp.linearCombination ℤ R.root).toAddMonoidHom

private theorem rootSum_root (i : I) :
    rootSum R ((RootDatum.rootLattice C).root i) = R.root i := by
  have h : rootSum R (Finsupp.single i 1) = R.root i := by simp [rootSum]
  exact h

private theorem pairing_rootSum (i : I) (μ : I →₀ ℤ) :
    R.pairing i (rootSum R μ) = (RootDatum.rootLattice C).pairing i μ := by
  have h (S : LatticeDatum C (I →₀ ℤ)) (j : I) :
      R.pairing i (R.root j) = S.pairing i (S.root j) := by
    first
      | rw [R.pairing_root, S.pairing_root]
      | (cases R; cases S; simp only [*])
  let f : (I →₀ ℤ) →+ ℤ := AddMonoidHom.mk' (fun ν => R.pairing i (rootSum R ν))
    fun a b => by simp only [map_add]
  let g : (I →₀ ℤ) →+ ℤ := AddMonoidHom.mk' (fun ν => (RootDatum.rootLattice C).pairing i ν)
    fun a b => by simp only [map_add]
  have hfg : f = g := Finsupp.addHom_ext' fun j => AddMonoidHom.ext_int
    ((congrArg (fun x => R.pairing i x) (rootSum_root R j)).trans (h (RootDatum.rootLattice C) j))
  exact DFunLike.congr_fun hfg μ

/-- The specialised form of the root lattice in the one of a lattice datum. -/
def ofRootLattice : deConciniKacSpecialization k C ζ →ₐ[k] latticeSpecialization k R ζ :=
  map (rootSum R) (rootSum_root R) (fun _ _ => pairing_rootSum R _ _)

@[simp]
theorem ofRootLattice_E (i : I) :
    ofRootLattice R ζ (deConciniKacSpecialization.E k C ζ i) = E k R ζ i :=
  map_E _ _ _ i

@[simp]
theorem ofRootLattice_F (i : I) :
    ofRootLattice R ζ (deConciniKacSpecialization.F k C ζ i) = F k R ζ i :=
  map_F _ _ _ i

@[simp]
theorem ofRootLattice_K (μ : I →₀ ℤ) :
    ofRootLattice R ζ (deConciniKacSpecialization.K k C ζ μ) = K k R ζ (rootSum R μ) :=
  map_K _ _ _ μ

variable {R ζ}

/-- The form of a lattice is the direct sum of the products of the form of the root lattice with
torus elements. -/
theorem exists_equiv (hR : Function.Injective (rootSum R)) :
    ∃ e : (Λ ⧸ (rootSum R).range →₀ deConciniKacSpecialization k C ζ) ≃ₗ[k]
      latticeSpecialization k R ζ,
        ∀ c u, e (Finsupp.single c u) = ofRootLattice R ζ u * K k R ζ c.out :=
  ⟨LinearEquiv.ofBijective _ (bijective_sumMap (k := k) (rootSum R) (rootSum_root R)
    (fun _ _ => pairing_rootSum R _ _) ζ hR fun c => QuotientAddGroup.out_eq' c),
    sumMap_single _ _ _ ζ _⟩

/-- Every element is a sum of products of elements of the form of the root lattice with torus
elements. -/
theorem induction_on (hR : Function.Injective (rootSum R)) {p : latticeSpecialization k R ζ → Prop}
    (hadd : ∀ a b, p a → p b → p (a + b)) (hmul : ∀ u x, p (ofRootLattice R ζ u * K k R ζ x)) (a) :
    p a := by
  obtain ⟨e, he⟩ := exists_equiv (ζ := ζ) hR
  obtain ⟨a, rfl⟩ := e.surjective a
  induction a using Finsupp.induction_linear with
  | zero => simpa using hmul 0 0
  | add a b ha hb => exact map_add e a b ▸ hadd _ _ ha hb
  | single c u => exact he c u ▸ hmul u _

variable {A : Type*} [Ring A] [Algebra k A]

/-- **Algebra maps out of the form of a lattice.** -/
theorem exists_algHom (hR : Function.Injective (rootSum R))
    (φ : deConciniKacSpecialization k C ζ →ₐ[k] A) {κ : Λ → A} (hκ : ∀ x y, κ x * κ y = κ (x + y))
    (hK : ∀ μ, κ (rootSum R μ) = φ (deConciniKacSpecialization.K k C ζ μ))
    (hE : ∀ x i, κ x * φ (deConciniKacSpecialization.E k C ζ i) =
      ((ζ ^ R.pairing i x : kˣ) : k) • (φ (deConciniKacSpecialization.E k C ζ i) * κ x))
    (hF : ∀ x i, κ x * φ (deConciniKacSpecialization.F k C ζ i) =
      ((ζ ^ (-R.pairing i x) : kˣ) : k) • (φ (deConciniKacSpecialization.F k C ζ i) * κ x)) :
    ∃ ψ : latticeSpecialization k R ζ →ₐ[k] A,
      (∀ u, ψ (ofRootLattice R ζ u) = φ u) ∧ ∀ x, ψ (K k R ζ x) = κ x := by
  have hφK : φ (deConciniKacSpecialization.K k C ζ 0) = 1 :=
    (congrArg φ (K_zero (R := RootDatum.rootLattice C))).trans (map_one φ)
  have hκ0 : κ 0 = 1 := by rw [← map_zero (rootSum R), hK, hφK]
  -- the torus elements move through the form of the root lattice in the same way
  have hmove (x : Λ) (u : deConciniKacSpecialization k C ζ) :
      ∃ u', K k R ζ x * ofRootLattice R ζ u = ofRootLattice R ζ u' * K k R ζ x ∧
        κ x * φ u = φ u' * κ x := by
    have hu : u ∈ Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ) ∪
        Set.range (deConciniKacSpecialization.F k C ζ) ∪
        Set.range (deConciniKacSpecialization.K k C ζ)) := by
      first
        | exact (deConciniKacSpecialization.adjoin_eq_top k C ζ).ge Algebra.mem_top
        | exact (Checks.DeConciniKacSpecialization.adjoin_eq_top k C ζ).ge Algebra.mem_top
    induction hu using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
      · refine ⟨((ζ ^ R.pairing i x : kˣ) : k) • deConciniKacSpecialization.E k C ζ i, ?_, ?_⟩
        · rw [ofRootLattice_E, K_mul_E, map_smul, ofRootLattice_E, smul_mul_assoc]
        · rw [hE, map_smul, smul_mul_assoc]
      · refine ⟨((ζ ^ (-R.pairing i x) : kˣ) : k) • deConciniKacSpecialization.F k C ζ i, ?_, ?_⟩
        · rw [ofRootLattice_F, K_mul_F, map_smul, ofRootLattice_F, smul_mul_assoc]
        · rw [hF, map_smul, smul_mul_assoc]
      · refine ⟨deConciniKacSpecialization.K k C ζ μ, ?_, ?_⟩
        · rw [ofRootLattice_K, K_mul_K, K_mul_K, add_comm]
        · rw [← hK, hκ, hκ, add_comm]
    | algebraMap r => exact ⟨algebraMap k _ r, by simp [Algebra.commutes], by
        simp [Algebra.commutes]⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha, ha'⟩ := ha
      obtain ⟨b', hb, hb'⟩ := hb
      exact ⟨a' + b', by simp only [map_add, mul_add, add_mul, ha, hb], by
        simp only [map_add, mul_add, add_mul, ha', hb']⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a', ha, ha'⟩ := ha
      obtain ⟨b', hb, hb'⟩ := hb
      exact ⟨a' * b', by rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc], by
        rw [map_mul, map_mul, ← mul_assoc, ha', mul_assoc, hb', mul_assoc]⟩
  obtain ⟨e, he⟩ := exists_equiv (ζ := ζ) hR
  let T : latticeSpecialization k R ζ →ₗ[k] A :=
    (Finsupp.lsum k fun c : Λ ⧸ (rootSum R).range =>
      LinearMap.mulRight k (κ c.out) ∘ₗ φ.toLinearMap) ∘ₗ e.symm.toLinearMap
  have hT (u x) : T (ofRootLattice R ζ u * K k R ζ x) = φ u * κ x := by
    obtain ⟨⟨_, μ, rfl⟩, hμ⟩ := QuotientAddGroup.mk_out_eq_add (rootSum R).range x
    have hx : x = rootSum R (-μ) + ((x : Λ ⧸ (rootSum R).range)).out := by
      rw [hμ, map_neg]
      abel
    have h : e (Finsupp.single (x : Λ ⧸ (rootSum R).range)
        (u * deConciniKacSpecialization.K k C ζ (-μ))) = ofRootLattice R ζ u * K k R ζ x := by
      rw [he, map_mul, ofRootLattice_K, mul_assoc, K_mul_K, ← hx]
    rw [← h, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, Finsupp.lsum_single,
      LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_mul, mul_assoc,
      ← hK, hκ, ← hx]
  have hmul (a b) : T (a * b) = T a * T b := by
    induction a using induction_on hR with
    | hadd a a' h h' => rw [add_mul, map_add, map_add, h, h', add_mul]
    | hmul u x =>
      induction b using induction_on hR with
      | hadd b b' h h' => rw [mul_add, map_add, map_add, h, h', mul_add]
      | hmul v y =>
        obtain ⟨v', h, h'⟩ := hmove x v
        rw [mul_assoc, ← mul_assoc (K k R ζ x), h, mul_assoc, K_mul_K, ← mul_assoc, ← map_mul, hT,
          hT, hT, map_mul, mul_assoc, mul_assoc, ← mul_assoc (κ x), h', mul_assoc, hκ]
  refine ⟨AlgHom.ofLinearMap T ?_ hmul, fun u => ?_, fun x => ?_⟩
  · simpa [K_zero, hκ0] using hT 1 0
  · simpa [K_zero, hκ0] using hT u 0
  · simpa using hT 1 x

end latticeSpecialization

end Uq

end QuantumGroup

end
