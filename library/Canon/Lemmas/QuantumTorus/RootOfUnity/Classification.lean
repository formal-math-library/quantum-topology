/-
Classification of the irreducible representations of a quantum torus at a root of unity.
-/
import Canon.Lemmas.QuantumTorus.RootOfUnity.Irrep
import Canon.Lemmas.MatrixRep.Kernel

/-!
# Classification of the irreducible representations of a quantum torus

Let `T = Skein.QuantumTorus k q ω` be a quantum torus over an algebraically closed field whose
subgroup `C` of central exponents has finite index in the lattice.  In an irreducible
representation of `T` on a finite-dimensional vector space every `e a` with `a` in `C` is a
scalar `χ a`.  These scalars satisfy `χ a * χ b = q ^ ω a b * χ (a + b)`, they determine the
representation up to isomorphism, and every such family of scalars with `χ 0 = 1` occurs.  The
square of the dimension is the index of `C`.

Irreducibility of a representation `ρ` on a space `V` is expressed here by `Nontrivial V` and the
condition that a subspace mapped into itself by every `ρ x` is `⊥` or `⊤`.

## Main results

* `Skein.QuantumTorus.existsUnique_apply_e_eq_smul_one`: central generators act by scalars.
* `Skein.QuantumTorus.finrank_sq_eq_index`: the dimension formula.
* `Skein.QuantumTorus.exists_linearEquiv_of_apply_e_eq`: the scalars determine the
  representation.
* `Skein.QuantumTorus.exists_irreducible_apply_e_eq`: every twisted character of the central
  exponents is realised.
-/

namespace Skein

namespace QuantumTorus

universe u v w w'

variable {k : Type u} [Field k] {q : kˣ} {Λ : Type v} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The matrix representation attached to a representation on a finite-dimensional space, in the
coordinates of a chosen basis. -/
noncomputable def toMatrixRep (ρ : QuantumTorus k q ω →ₐ[k] Module.End k V) :
    QuantumTorus k q ω →ₐ[k] Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis k V)).toAlgHom.comp ρ

/-- The action of `toMatrixRep ρ` on coordinates is the action of `ρ`. -/
theorem toMatrixRep_mulVec (ρ : QuantumTorus k q ω →ₐ[k] Module.End k V)
    (x : QuantumTorus k q ω) (v : V) :
    (toMatrixRep ρ x).mulVec ((Module.finBasis k V).equivFun v) =
      (Module.finBasis k V).equivFun (ρ x v) := by
  change (LinearMap.toMatrixAlgEquiv (Module.finBasis k V) (ρ x)).mulVec _ = _
  exact LinearMap.toMatrix_mulVec_repr (Module.finBasis k V) (Module.finBasis k V) (ρ x) v

/-- An irreducible representation on a finite-dimensional space gives an irreducible matrix
representation. -/
theorem isIrreducible_toMatrixRep [Nontrivial V]
    (ρ : QuantumTorus k q ω →ₐ[k] Module.End k V)
    (hρ : ∀ W : Submodule k V, (∀ x, ∀ v ∈ W, ρ x v ∈ W) → W = ⊥ ∨ W = ⊤) :
    MatrixRep.IsIrreducible (toMatrixRep ρ) := by
  refine ⟨Module.finrank_pos, fun W hW => ?_⟩
  set φ := (Module.finBasis k V).equivFun with hφ
  have h : W.comap φ.toLinearMap = ⊥ ∨ W.comap φ.toLinearMap = ⊤ := by
    refine hρ _ fun x v hv => ?_
    change φ (ρ x v) ∈ W
    rw [hφ, ← toMatrixRep_mulVec]
    exact hW x _ hv
  have hW' : (W.comap φ.toLinearMap).map φ.toLinearMap = W :=
    Submodule.map_comap_eq_of_surjective φ.surjective W
  rcases h with h | h
  · left
    rw [← hW', h, Submodule.map_bot]
  · right
    rw [← hW', h, Submodule.map_top, LinearEquiv.range]

/-- An element is a scalar in `toMatrixRep ρ` exactly when it is that scalar in `ρ`. -/
theorem toMatrixRep_eq_smul_one_iff (ρ : QuantumTorus k q ω →ₐ[k] Module.End k V)
    (x : QuantumTorus k q ω) (c : k) : toMatrixRep ρ x = c • 1 ↔ ρ x = c • 1 := by
  set Φ := LinearMap.toMatrixAlgEquiv (Module.finBasis k V)
  have h : Φ (c • 1) = c • 1 := by rw [map_smul, map_one]
  rw [← h]
  exact Φ.injective.eq_iff

/-- An isomorphism of the modules of two matrix representations `toMatrixRep` gives an isomorphism
of the representations on the spaces. -/
theorem exists_linearEquiv_of_asModule {W : Type w'} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (ρ₁ : QuantumTorus k q ω →ₐ[k] Module.End k V)
    (ρ₂ : QuantumTorus k q ω →ₐ[k] Module.End k W)
    (f : MatrixRep.asModule (toMatrixRep ρ₁) ≃ₗ[QuantumTorus k q ω]
      MatrixRep.asModule (toMatrixRep ρ₂)) :
    ∃ L : V ≃ₗ[k] W, ∀ x v, L (ρ₁ x v) = ρ₂ x (L v) := by
  let g : (Fin (Module.finrank k V) → k) ≃ₗ[k] (Fin (Module.finrank k W) → k) :=
    f.restrictScalars k
  have hg : ∀ x w, g ((toMatrixRep ρ₁ x).mulVec w) = (toMatrixRep ρ₂ x).mulVec (g w) :=
    fun x w => f.map_smul x w
  refine ⟨((Module.finBasis k V).equivFun.trans g).trans (Module.finBasis k W).equivFun.symm,
    fun x v => (Module.finBasis k W).equivFun.injective ?_⟩
  rw [← toMatrixRep_mulVec ρ₂]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [← toMatrixRep_mulVec ρ₁]
  exact hg x _

variable [IsAlgClosed k]

/-- In an irreducible finite-dimensional representation, the generator of a central exponent acts
by one non-zero scalar. -/
theorem existsUnique_apply_e_eq_smul_one [Nontrivial V]
    (ρ : QuantumTorus k q ω →ₐ[k] Module.End k V)
    (hρ : ∀ W : Submodule k V, (∀ x, ∀ v ∈ W, ρ x v ∈ W) → W = ⊥ ∨ W = ⊤) {a : Λ}
    (ha : a ∈ centralExponents q ω) :
    (∃! c : k, ρ (e q ω a) = c • 1) ∧ ∀ c : k, ρ (e q ω a) = c • 1 → c ≠ 0 := by
  obtain ⟨c, hc⟩ := (isIrreducible_toMatrixRep ρ hρ).exists_eq_smul_one_of_mem_center
    (⟨e q ω a, (e_mem_center_iff a).2 ha⟩ : Subalgebra.center k (QuantumTorus k q ω))
  refine ⟨⟨c, (toMatrixRep_eq_smul_one_iff ρ _ c).1 hc, fun c' hc' => ?_⟩, fun c' hc' h0 => ?_⟩
  · exact smul_left_injective k (one_ne_zero : (1 : Module.End k V) ≠ 0)
      (hc'.symm.trans ((toMatrixRep_eq_smul_one_iff ρ _ c).1 hc))
  · rw [h0, zero_smul] at hc'
    exact ((isUnit_e a).map ρ).ne_zero hc'

omit [FiniteDimensional k V] [IsAlgClosed k] in
/-- The scalars by which the central generators act form a twisted character:
`χ a * χ b = q ^ ω a b * χ (a + b)`. -/
theorem mul_eq_of_apply_e_eq_smul_one [Nontrivial V]
    (ρ : QuantumTorus k q ω →ₐ[k] Module.End k V) {a b : Λ} {x y z : k}
    (ha : ρ (e q ω a) = x • 1) (hb : ρ (e q ω b) = y • 1) (hab : ρ (e q ω (a + b)) = z • 1) :
    x * y = ((q ^ ω a b : kˣ) : k) * z := by
  apply smul_left_injective k (one_ne_zero : (1 : Module.End k V) ≠ 0)
  have h := congrArg ρ (e_mul_e (q := q) (ω := ω) a b)
  rw [map_mul, map_smul, ha, hb, hab, smul_mul_smul_comm, one_mul, smul_smul] at h
  exact h

variable [Finite (Λ ⧸ centralExponents q ω)]

/-- **Dimension of an irreducible representation.**  The square of the dimension of an
irreducible representation of a quantum torus over an algebraically closed field is the index
of the central exponents, when this is finite. -/
theorem finrank_sq_eq_index [Nontrivial V] (ρ : QuantumTorus k q ω →ₐ[k] Module.End k V)
    (hρ : ∀ W : Submodule k V, (∀ x, ∀ v ∈ W, ρ x v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Module.finrank k V ^ 2 = (centralExponents q ω).index :=
  sq_eq_index_of_isIrreducible _ (isIrreducible_toMatrixRep ρ hρ)

/-- If the index of the central exponents is `d ^ 2`, every irreducible representation has
dimension `d`. -/
theorem finrank_eq_of_index_eq_sq [Nontrivial V] (ρ : QuantumTorus k q ω →ₐ[k] Module.End k V)
    (hρ : ∀ W : Submodule k V, (∀ x, ∀ v ∈ W, ρ x v ∈ W) → W = ⊥ ∨ W = ⊤) {d : ℕ}
    (hd : (centralExponents q ω).index = d ^ 2) : Module.finrank k V = d :=
  Nat.pow_left_injective two_ne_zero ((finrank_sq_eq_index ρ hρ).trans hd)

/-- **The central scalars determine the representation.**  Two irreducible finite-dimensional
representations of a quantum torus over an algebraically closed field, whose central exponents
have finite index, are isomorphic when every central generator acts in both by the same
scalar. -/
theorem exists_linearEquiv_of_apply_e_eq {W : Type w'} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Nontrivial V] [Nontrivial W]
    (ρ₁ : QuantumTorus k q ω →ₐ[k] Module.End k V)
    (h₁ : ∀ U : Submodule k V, (∀ x, ∀ v ∈ U, ρ₁ x v ∈ U) → U = ⊥ ∨ U = ⊤)
    (ρ₂ : QuantumTorus k q ω →ₐ[k] Module.End k W)
    (h₂ : ∀ U : Submodule k W, (∀ x, ∀ v ∈ U, ρ₂ x v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hc : ∀ a ∈ centralExponents q ω, ∃ c : k, ρ₁ (e q ω a) = c • 1 ∧ ρ₂ (e q ω a) = c • 1) :
    ∃ L : V ≃ₗ[k] W, ∀ x v, L (ρ₁ x v) = ρ₂ x (L v) := by
  classical
  have hi₁ := isIrreducible_toMatrixRep ρ₁ h₁
  have hi₂ := isIrreducible_toMatrixRep ρ₂ h₂
  choose c hc₁ hc₂ using hc
  let r : Λ → Λ := fun a => Quotient.out (a : Λ ⧸ centralExponents q ω)
  -- coordinates on the representatives of the cosets, common to the two representations
  let Ψ : QuantumTorus k q ω →ₗ[k] (Λ ⧸ centralExponents q ω) →₀ k :=
    (basis q ω).constr k fun a => Finsupp.single (a : Λ ⧸ centralExponents q ω)
      (((q ^ (-ω (a - r a) (r a)) : kˣ) : k) * c (a - r a) (sub_out_mem_centralExponents a))
  have key : ∀ {n : ℕ} (σ : QuantumTorus k q ω →ₐ[k] Matrix (Fin n) (Fin n) k),
      (∀ a (ha : a ∈ centralExponents q ω), σ (e q ω a) = c a ha • 1) →
      ∀ x, σ x = Finsupp.linearCombination k (fun g => σ (centerFamily q ω g)) (Ψ x) := by
    intro n σ hσ x
    have h : σ.toLinearMap =
        (Finsupp.linearCombination k fun g => σ (centerFamily q ω g)).comp Ψ := by
      refine (basis q ω).ext fun a => ?_
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ψ, Module.Basis.constr_basis,
        Finsupp.linearCombination_single]
      have h1 : e q ω (a - r a) * e q ω (r a) =
          ((q ^ ω (a - r a) (r a) : kˣ) : k) • e q ω a := by
        rw [e_mul_e, sub_add_cancel]
      have h2 := congrArg σ h1
      rw [map_mul, map_smul, hσ _ (sub_out_mem_centralExponents a), smul_mul_assoc, one_mul] at h2
      rw [basis_apply, centerFamily, mul_smul, h2, smul_smul, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    exact LinearMap.congr_fun h x
  have hk₁ := key (toMatrixRep ρ₁) fun a ha =>
    (toMatrixRep_eq_smul_one_iff ρ₁ _ _).2 (hc₁ a ha)
  have hk₂ := key (toMatrixRep ρ₂) fun a ha =>
    (toMatrixRep_eq_smul_one_iff ρ₂ _ _).2 (hc₂ a ha)
  clear_value Ψ
  have hind := linearIndependent_map_centerFamily_of_isIrreducible (toMatrixRep ρ₁) hi₁
  have hsurj := ((MatrixRep.isIrreducible_iff_surjective _).1 hi₁).2
  have hvanish : ∀ x, toMatrixRep ρ₁ x = 0 → toMatrixRep ρ₂ x = 0 := by
    intro x hx
    rw [hk₁] at hx
    have h0 : Ψ x = 0 := (linearIndependent_iff.1 hind) (Ψ x) hx
    rw [hk₂, h0, map_zero]
  have hf := MatrixRep.nonempty_linearEquiv_of_surjective_of_ker_le hi₁.1 hsurj hi₂
    (fun x hx => hvanish x hx)
  obtain ⟨f⟩ := hf
  exact exists_linearEquiv_of_asModule ρ₁ ρ₂ f

omit [Finite (Λ ⧸ centralExponents q ω)] [IsAlgClosed k] in
/-- A twisted character of the central exponents is the restriction of a character of the
centre. -/
theorem exists_centerCharacter_apply_e_eq (χ : Λ → k) (hχ₀ : χ 0 = 1)
    (hχ : ∀ a ∈ centralExponents q ω, ∀ b ∈ centralExponents q ω,
      χ a * χ b = ((q ^ ω a b : kˣ) : k) * χ (a + b)) :
    ∃ τ : Subalgebra.center k (QuantumTorus k q ω) →ₐ[k] k,
      ∀ (a : Λ) (ha : a ∈ centralExponents q ω),
        τ ⟨e q ω a, (e_mem_center_iff a).2 ha⟩ = χ a := by
  let L : QuantumTorus k q ω →ₗ[k] k := (basis q ω).constr k χ
  have hL : ∀ a, L (e q ω a) = χ a := fun a => by
    rw [← basis_apply]
    exact Module.Basis.constr_basis _ _ _ _
  have hmem : ∀ {x : QuantumTorus k q ω}, x ∈ Subalgebra.center k (QuantumTorus k q ω) →
      x ∈ Submodule.span k (e q ω '' {a | a ∈ centralExponents q ω}) := by
    intro x hx
    have h := (center_toSubmodule (R := k) (q := q) (ω := ω)).le ((Subalgebra.mem_toSubmodule _).2 hx)
    exact h
  have hgen : ∀ a ∈ centralExponents q ω, ∀ y,
      y ∈ Submodule.span k (e q ω '' {a | a ∈ centralExponents q ω}) →
      L (e q ω a * y) = χ a * L y := by
    intro a ha y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [e_mul_e, map_smul, hL, hL, smul_eq_mul, ← hχ a ha b hb]
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y y' _ _ h h' => rw [mul_add, map_add, map_add, h, h', mul_add]
    | smul c y _ h =>
      rw [mul_smul_comm, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hmul : ∀ x y, x ∈ Submodule.span k (e q ω '' {a | a ∈ centralExponents q ω}) →
      y ∈ Submodule.span k (e q ω '' {a | a ∈ centralExponents q ω}) →
      L (x * y) = L x * L y := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [hgen a ha y hy, hL]
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add x x' _ _ h h' => rw [add_mul, map_add, map_add, h, h', add_mul]
    | smul c x _ h =>
      rw [smul_mul_assoc, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hone : L 1 = 1 := by rw [← e_zero (q := q) (ω := ω), hL, hχ₀]
  exact ⟨AlgHom.ofLinearMap (L.comp (Subalgebra.center k (QuantumTorus k q ω)).val.toLinearMap)
    hone fun x y => hmul _ _ (hmem x.2) (hmem y.2), fun a _ => hL a⟩

omit [IsAlgClosed k] in
/-- **Existence.**  Every twisted character of the central exponents of a quantum torus over a
field, whose central exponents have finite index, gives the scalars of an
irreducible finite-dimensional representation. -/
theorem exists_irreducible_apply_e_eq (χ : Λ → k) (hχ₀ : χ 0 = 1)
    (hχ : ∀ a ∈ centralExponents q ω, ∀ b ∈ centralExponents q ω,
      χ a * χ b = ((q ^ ω a b : kˣ) : k) * χ (a + b)) :
    ∃ (n : ℕ) (ρ : QuantumTorus k q ω →ₐ[k] Module.End k (Fin n → k)),
      Nontrivial (Fin n → k) ∧
      (∀ W : Submodule k (Fin n → k), (∀ x, ∀ v ∈ W, ρ x v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∀ a ∈ centralExponents q ω, ρ (e q ω a) = χ a • 1 := by
  obtain ⟨τ, hτ⟩ := exists_centerCharacter_apply_e_eq χ hχ₀ hχ
  have h1 : Module.Finite (Subring.center (QuantumTorus k q ω)) (QuantumTorus k q ω) :=
    finite_subringCenter
  have h2 : Module.Finite (Subalgebra.center k (QuantumTorus k q ω)) (QuantumTorus k q ω) :=
    Module.Finite.subalgebraCenter_of_subringCenter k _
  obtain ⟨r, x, hx⟩ := Module.Finite.exists_fin (R := Subalgebra.center k (QuantumTorus k q ω))
    (M := QuantumTorus k q ω)
  obtain ⟨n, σ, hσ, hchar⟩ := MatrixRep.exists_isIrreducible_hasCentralCharacter x hx τ
  let Φ : Matrix (Fin n) (Fin n) k ≃ₐ[k] Module.End k (Fin n → k) := Matrix.toLinAlgEquiv'
  have : Nonempty (Fin n) := ⟨⟨0, hσ.1⟩⟩
  refine ⟨n, Φ.toAlgHom.comp σ, inferInstance, fun W hW => hσ.2 W fun x v hv => ?_,
    fun a ha => ?_⟩
  · have h := hW x v hv
    exact h
  · have h := hchar ⟨e q ω a, (e_mem_center_iff a).2 ha⟩
    rw [hτ a ha] at h
    change Φ (σ (e q ω a)) = χ a • 1
    rw [h, map_smul, map_one]

end QuantumTorus

end Skein
