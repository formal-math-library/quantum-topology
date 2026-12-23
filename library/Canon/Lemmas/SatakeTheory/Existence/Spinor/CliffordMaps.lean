import Canon.Lemmas.SatakeTheory.Existence.Spinor.VacuumCharacter
import Canon.Lemmas.SatakeTheory.Existence.Spinor.VectorGroup

/-!
# Semilinear isometries on Clifford algebras and Fock modules

A semilinear map of quadratic modules that keeps the form gives a homomorphism of Clifford algebras,
and a map of Fock modules where it takes one submodule to the other.  Products of vectors of
invertible length go to such products, so the images of spinors are spinors, and these move the
images of lattices.

## Main definitions

* `SatakeTheory.cliffordMap g hg`: the homomorphism of Clifford algebras.
* `SatakeTheory.fockMap g hg hL`: the map of Fock modules.
* `SatakeTheory.IsLatticeImage Q' g L L'`: the image of `L` spans `L'` up to vectors orthogonal to
  given ones.

## Main results

* `SatakeTheory.exists_mem_vectorGroup_map`: images of products of vectors of invertible length.
* `SatakeTheory.IsSpinor.of_cliffordMap`: the action and the norm of the image of a spinor.
* `SatakeTheory.IsSpinor.map_eq_of_cliffordMap`: the image of a spinor moves the images of lattices.
-/

open CliffordAlgebra QuadraticMap

namespace SatakeTheory

variable {R R' V V' : Type*} [CommRing R] [CommRing R'] [AddCommGroup V] [Module R V]
  [AddCommGroup V'] [Module R' V'] {σ : R →+* R'} {Q : QuadraticForm R V} {Q' : QuadraticForm R' V'}

/-- Ring homomorphisms from a Clifford algebra agree when they agree on scalars and vectors. -/
theorem cliffordHom_ext {S : Type*} [Ring S] {f f' : CliffordAlgebra Q →+* S}
    (h : ∀ x, f (ι Q x) = f' (ι Q x)) (h' : ∀ r, f (algebraMap R _ r) = f' (algebraMap R _ r)) :
    f = f' := by
  refine RingHom.ext fun y => ?_
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r => exact h' r
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | ι_mul x v hx => rw [map_mul, map_mul, h, hx]

variable (g : V →ₛₗ[σ] V') (hg : ∀ x, Q' (g x) = σ (Q x))

/-- The map of Clifford algebras of a semilinear isometry. -/
noncomputable def cliffordMap : CliffordAlgebra Q →+* CliffordAlgebra Q' :=
  letI : Algebra R (CliffordAlgebra Q') := Algebra.compHom _ σ
  (CliffordAlgebra.lift Q ⟨{
    toFun := fun x => ι Q' (g x)
    map_add' := fun x y => by rw [map_add, map_add]
    map_smul' := fun r x => by rw [map_smulₛₗ, map_smul]; rfl }, fun x => by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ι_sq_scalar, hg]; rfl⟩).toRingHom

theorem cliffordMap_ι (x : V) : cliffordMap g hg (ι Q x) = ι Q' (g x) :=
  letI : Algebra R (CliffordAlgebra Q') := Algebra.compHom _ σ
  CliffordAlgebra.lift_ι_apply _ _ _

theorem cliffordMap_algebraMap (r : R) :
    cliffordMap g hg (algebraMap R _ r) = algebraMap R' _ (σ r) :=
  letI : Algebra R (CliffordAlgebra Q') := Algebra.compHom _ σ
  AlgHom.commutes _ r

theorem cliffordMap_smul (r : R) (y : CliffordAlgebra Q) :
    cliffordMap g hg (r • y) = σ r • cliffordMap g hg y := by
  rw [Algebra.smul_def, map_mul, cliffordMap_algebraMap, Algebra.smul_def]

theorem involute_cliffordMap (y : CliffordAlgebra Q) :
    involute (cliffordMap g hg y) = cliffordMap g hg (involute y) := by
  refine DFunLike.congr_fun (f := (involute (Q := Q')).toRingHom.comp (cliffordMap g hg))
    (g := (cliffordMap g hg).comp (involute (Q := Q)).toRingHom)
    (cliffordHom_ext (fun x => ?_) fun r => ?_) y
  · simp [cliffordMap_ι]
  · simp [cliffordMap_algebraMap]

theorem reverse_cliffordMap (y : CliffordAlgebra Q) :
    reverse (cliffordMap g hg y) = cliffordMap g hg (reverse y) := by
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [cliffordMap_algebraMap, reverse.commutes, reverse.commutes, cliffordMap_algebraMap]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | ι_mul x v hx =>
    rw [map_mul, reverse.map_mul, reverse.map_mul, map_mul, hx, cliffordMap_ι, reverse_ι, reverse_ι,
      cliffordMap_ι]

/-- Products of vectors of invertible length are taken to such products. -/
theorem exists_mem_vectorGroup_map {c : (CliffordAlgebra Q)ˣ} (hc : c ∈ vectorGroup Q) :
    ∃ c' ∈ vectorGroup Q', (c' : CliffordAlgebra Q') = cliffordMap g hg c := by
  refine ⟨Units.map (cliffordMap g hg) c, ?_, rfl⟩
  refine (Subgroup.closure_le
    ((vectorGroup Q').comap (Units.map (cliffordMap g hg).toMonoidHom))).2 ?_ hc
  rintro c ⟨v, hv, hc⟩
  refine Subgroup.subset_closure ⟨g v, hg v ▸ hv.map σ, ?_⟩
  rw [← cliffordMap_ι g hg, ← hc]
  rfl

section Fock

variable {L : Submodule R V} {L' : Submodule R' V'} (hL : ∀ x ∈ L, g x ∈ L')

include hL in
theorem cliffordMap_mem_vectorIdeal {y : CliffordAlgebra Q} (hy : y ∈ vectorIdeal Q L) :
    cliffordMap g hg y ∈ vectorIdeal Q' L' := by
  refine Submodule.span_le
    (p := (vectorIdeal Q' L').comap (cliffordMap g hg).toSemilinearMap).2 ?_ hy
  rintro _ ⟨l, hl, rfl⟩
  exact Submodule.subset_span ⟨g l, hL l hl, (cliffordMap_ι g hg l).symm⟩

/-- The map of Fock modules of a semilinear isometry. -/
noncomputable def fockMap : FockModule Q L →ₛₗ[σ] FockModule Q' L' :=
  let φ : FockModule Q L →ₛₗ[cliffordMap g hg] FockModule Q' L' :=
    (vectorIdeal Q L).mapQ (vectorIdeal Q' L') (cliffordMap g hg).toSemilinearMap
      fun _ => cliffordMap_mem_vectorIdeal g hg hL
  { toFun := φ
    map_add' := map_add φ
    map_smul' := fun r s => by
      rw [← algebraMap_smul (CliffordAlgebra Q) r s, map_smulₛₗ, cliffordMap_algebraMap,
        algebraMap_smul] }

theorem fockMap_smul (y : CliffordAlgebra Q) (s : FockModule Q L) :
    fockMap g hg hL (y • s) = cliffordMap g hg y • fockMap g hg hL s :=
  map_smulₛₗ ((vectorIdeal Q L).mapQ (vectorIdeal Q' L') (cliffordMap g hg).toSemilinearMap
    fun _ => cliffordMap_mem_vectorIdeal g hg hL) y s

theorem fockMap_smul_vacuum (y : CliffordAlgebra Q) :
    fockMap g hg hL (y • vacuum Q L) = cliffordMap g hg y • vacuum Q' L' := by
  rw [fockMap_smul]
  exact congrArg _ (congrArg (vectorIdeal Q' L').mkQ (map_one (cliffordMap g hg)))

end Fock

/-- Every vector of `L'` is in the span of the image of `L` up to a vector of `L'` orthogonal to
any given ones. -/
structure IsLatticeImage (Q' : QuadraticForm R' V') (g : V →ₛₗ[σ] V') (L : Submodule R V)
    (L' : Submodule R' V') : Prop where
  map_mem : ∀ x ∈ L, g x ∈ L'
  exists_add : ∀ (F : Finset V'), ∀ x ∈ L', ∃ y ∈ Submodule.span R' (g '' L), ∃ z ∈ L', x = y + z ∧
    ∀ v ∈ F, polar Q' z v = 0

namespace IsSpinor

variable [Invertible (2 : R')] {ρ : V ≃ₗ[R] V} {ν ε : Rˣ} {c : (CliffordAlgebra Q)ˣ}
  {ρ' : V' ≃ₗ[R'] V'} {ν' ε' : R'ˣ} {c' : (CliffordAlgebra Q')ˣ}

/-- The action and the norm of the image of a spinor. -/
theorem of_cliffordMap (h : IsSpinor Q ρ ν ε c) (h' : IsSpinor Q' ρ' ν' ε' c')
    (hc : (c' : CliffordAlgebra Q') = cliffordMap g hg c) :
    (∀ x, ρ' (g x) = g (ρ x)) ∧ (ν' : R') = σ ν := by
  have key {a b : R'} {c : (CliffordAlgebra Q')ˣ}
      (h : a • (c : CliffordAlgebra Q') = b • (c : CliffordAlgebra Q')) : a = b := by
    refine algebraMap_injective_of_invertible_two Q' ((Units.mul_left_inj c).1 ?_)
    rwa [← Algebra.smul_def, ← Algebra.smul_def]
  have hc' : (↑c'⁻¹ : CliffordAlgebra Q') = cliffordMap g hg ↑c⁻¹ := by
    refine (Units.mul_right_inj c').1 ?_
    rw [Units.mul_inv, hc, ← map_mul, Units.mul_inv, map_one]
  have hε : (ε' : R') = σ ε := by
    refine key (c := c') ?_
    rw [← Units.smul_def, ← h'.involute_eq, hc, involute_cliffordMap, h.involute_eq, Units.smul_def,
      cliffordMap_smul]
  refine ⟨fun x => ι_injective_of_invertible_two Q' ((Units.mul_left_inj c').1 ?_), ?_⟩
  · have := congrArg (cliffordMap g hg) (h.ι_mul x)
    rw [map_mul, Units.smul_def, cliffordMap_smul, map_mul, cliffordMap_ι, cliffordMap_ι, ← hc,
      ← hε] at this
    rw [h'.ι_mul, this, Units.smul_def]
  · refine key (c := c'⁻¹) ?_
    rw [← Units.smul_def, ← h'.reverse_eq, hc, reverse_cliffordMap, h.reverse_eq, Units.smul_def,
      cliffordMap_smul, hc']

variable {L₀ L₁ : Submodule R V} {L₀' L₁' : Submodule R' V'}

/-- **The image of a spinor moves the images of lattices.** -/
theorem map_eq_of_cliffordMap (h : IsSpinor Q ρ ν ε c) (h' : IsSpinor Q' ρ' ν' ε' c')
    (hc : (c' : CliffordAlgebra Q') = cliffordMap g hg c) (hρ : L₀.map (ρ : V →ₗ[R] V) = L₁)
    (h₀ : IsLatticeImage Q' g L₀ L₀') (h₁ : IsLatticeImage Q' g L₁ L₁')
    (h₀₁ : ∃ F : Finset V', ∀ x ∈ L₀', (∀ y ∈ F, polar Q' x y = 0) → x ∈ L₁')
    (h₁₀ : ∃ F : Finset V', ∀ x ∈ L₁', (∀ y ∈ F, polar Q' x y = 0) → x ∈ L₀') :
    L₀'.map (ρ' : V' →ₗ[R'] V') = L₁' := by
  classical
  subst hρ
  obtain ⟨F, hF⟩ := h'.exists_finset_apply_eq
  obtain ⟨F₀, hF₀⟩ := h₀₁
  obtain ⟨F₁, hF₁⟩ := h₁₀
  have hg' := (h.of_cliffordMap g hg h' hc).1
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, z, hz, rfl, hz'⟩ := h₀.exists_add (F ∪ F₀) x hx
    have hy' : Submodule.span R' (g '' L₀) ≤ L₁'.comap (ρ' : V' →ₗ[R'] V') := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg (· ∈ L₁') (hg' l)).mpr (h₁.map_mem _ (Submodule.mem_map_of_mem hl))
    refine (map_add (ρ' : V' →ₗ[R'] V') y z).symm ▸ add_mem (hy' hy) ?_
    exact (hF z fun v hv => hz' v (Finset.mem_union_left _ hv)).symm ▸
      hF₀ z hz fun v hv => hz' v (Finset.mem_union_right _ hv)
  · obtain ⟨y, hy, z, hz, rfl, hz'⟩ := h₁.exists_add (F ∪ F₁) x hx
    refine add_mem (Submodule.span_le.2 ?_ hy)
      ⟨z, hF₁ z hz fun v hv => hz' v (Finset.mem_union_right _ hv),
        hF z fun v hv => hz' v (Finset.mem_union_left _ hv)⟩
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨g l, h₀.map_mem l hl, hg' l⟩

end IsSpinor

end SatakeTheory
