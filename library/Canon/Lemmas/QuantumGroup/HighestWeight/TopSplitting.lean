/-
The simple quotient of a representation with a top weight.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.QuantumGroup.HighestWeight.TopWeight

/-!
# Splitting off the top simple representation

A representation of a quantum group with the top weight `x` splits off the simple representation of
highest weight `x`, and the rest factors through any chosen representations of smaller top weights
(`QuantumGroup.HasTopWeight.exists_splitting`).  A representation whose top weight is not `x` plus a
sum of simple roots has no non-zero morphism to that simple representation
(`QuantumGroup.HasTopWeight.eq_zero_of_hom`) or from it
(`QuantumGroup.HasTopWeight.eq_zero_of_simple_hom`).
-/

open CategoryTheory

namespace QuantumGroup

section Hom

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A]

/-- A linear map over the algebra between the modules of two representations, as a morphism of
representations. -/
def RepModule.toHom {M N : Hopf.FDRep k A} (f : RepModule M.ρ →ₗ[A] RepModule N.ρ) : M ⟶ N :=
  ⟨f.restrictScalars k, fun a => LinearMap.ext fun v => f.map_smul a v⟩

theorem RepModule.toHom_comp {M N P : Hopf.FDRep k A} (f : RepModule M.ρ →ₗ[A] RepModule N.ρ)
    (g : RepModule N.ρ →ₗ[A] RepModule P.ρ) : toHom (g ∘ₗ f) = toHom f ≫ toHom g := rfl

theorem RepModule.toHom_id (M : Hopf.FDRep k A) :
    toHom (LinearMap.id : RepModule M.ρ →ₗ[A] RepModule M.ρ) = 𝟙 M := rfl

end Hom

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

namespace HasTopWeight

variable {M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C))} {x y : I → ℤ}

/-- A simple representation of highest weight `x` receives no non-zero morphism from a
representation whose top weight is not `x` plus a sum of simple roots. -/
theorem eq_zero_of_hom (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (h : HasTopWeight M y) {S : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C))}
    (e : RepModule S.ρ ≃ₗ[Uq k q (RootDatum.rootLattice C)]
      SimpleModule q (RootDatum.rootLattice C) (C.weight x))
    (hxy : ¬ ∃ ν : I → ℤ, 0 ≤ ν ∧ x = y - C.toWeight ν) (f : M ⟶ S) : f = 0 := by
  have h0 : e.toLinearMap ∘ₗ RepModule.mapOfIsRepHom f.1 f.2 = 0 := by
    by_contra h1
    exact hxy (h.exists_sub_of_ne_zero hC hq h1)
  refine Hopf.FDRep.hom_ext (LinearMap.ext fun v => ?_)
  have h1 := LinearMap.congr_fun h0 (RepModule.of M.ρ v)
  exact e.injective (h1.trans (map_zero e).symm)

/-- A simple representation has no non-zero morphism to a representation of top weight `y` if its
highest weight is not `y` less a sum of simple roots. -/
theorem eq_zero_of_simple_hom (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h : HasTopWeight M y) (hx : C.IsDominant x)
    {S : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C))}
    (e : RepModule S.ρ ≃ₗ[Uq k q (RootDatum.rootLattice C)]
      SimpleModule q (RootDatum.rootLattice C) (C.weight x))
    (hxy : ¬ ∃ ν : I → ℤ, 0 ≤ ν ∧ x = y - C.toWeight ν) (f : S ⟶ M) : f = 0 := by
  classical
  obtain ⟨n, z, i, hi, hz, hlow, ⟨φ⟩⟩ := h.exists_equiv_pi h2 hC hq
  have hsep := Uq.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice C hC)
  have h0 (j : Fin n) : LinearMap.proj j ∘ₗ φ.toLinearMap ∘ₗ RepModule.mapOfIsRepHom f.1 f.2 ∘ₗ
      e.symm.toLinearMap = 0 := by
    by_contra hne
    have := isSimpleModule_simpleModule (wt := C.weight x) hsep
    have := isSimpleModule_simpleModule (wt := C.weight (z j)) hsep
    have := finiteDimensional_simpleModule (k := k) hC hq hx
    have hxz : x = z j := (existsUnique_dominant_equiv_simpleModule hC hq
      (isTypeOne_simpleModule x)).unique ⟨hx, ⟨LinearEquiv.refl _ _⟩⟩ ⟨hz j,
        ⟨LinearEquiv.ofBijective _ ((LinearMap.bijective_or_eq_zero _).resolve_right hne)⟩⟩
    by_cases hji : j = i
    · exact hxy ⟨0, le_rfl, by rw [hxz, hji, hi, C.toWeight_zero, sub_zero]⟩
    · obtain ⟨ν, hν, -, h⟩ := hlow j hji
      exact hxy ⟨ν, hν, hxz.trans h⟩
  refine Hopf.FDRep.hom_ext (LinearMap.ext fun v => φ.injective (funext fun j => ?_))
  have h1 := LinearMap.congr_fun (h0 j) (e (RepModule.of S.ρ v))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
  exact h1.trans (congrFun (map_zero φ) j).symm

/-- A representation with the top weight `x` splits off the simple representation of highest
weight `x`, and the identity of the rest is a combination of endomorphisms that factor through
representations of smaller top weights. -/
theorem exists_splitting (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h : HasTopWeight M x)
    (T : (I → ℤ) → Hopf.FDRep k (Uq k q (RootDatum.rootLattice C)))
    (hT : ∀ z, C.IsDominant z → HasTopWeight (T z) z)
    {S : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C))}
    (e : RepModule S.ρ ≃ₗ[Uq k q (RootDatum.rootLattice C)]
      SimpleModule q (RootDatum.rootLattice C) (C.weight x)) :
    ∃ (π : M ⟶ S) (ι : S ⟶ M), ι ≫ π = 𝟙 S ∧
      𝟙 M - π ≫ ι ∈ Submodule.span k {f : M ⟶ M | ∃ z ν : I → ℤ, C.IsDominant z ∧ 0 ≤ ν ∧
        ν ≠ 0 ∧ z = x - C.toWeight ν ∧ ∃ (u : M ⟶ T z) (v : T z ⟶ M), f = u ≫ v} := by
  classical
  obtain ⟨n, z, i, hi, hz, hlow, ⟨φ⟩⟩ := h.exists_equiv_pi h2 hC hq
  -- a simple summand of highest weight `z` splits off `T z`
  have hsplit : ∀ z : I → ℤ, C.IsDominant z →
      ∃ (a : SimpleModule q (RootDatum.rootLattice C) (C.weight z)
            →ₗ[Uq k q (RootDatum.rootLattice C)] RepModule (T z).ρ)
        (b : RepModule (T z).ρ →ₗ[Uq k q (RootDatum.rootLattice C)]
          SimpleModule q (RootDatum.rootLattice C) (C.weight z)), b ∘ₗ a = LinearMap.id := by
    intro z hz
    obtain ⟨m, w, j, hj, -, -, ⟨ψ⟩⟩ := (hT z hz).exists_equiv_pi h2 hC hq
    subst hj
    refine ⟨ψ.symm.toLinearMap ∘ₗ LinearMap.single _ (fun j => SimpleModule q
      (RootDatum.rootLattice C) (C.weight (w j))) j, LinearMap.proj j ∘ₗ ψ.toLinearMap,
      LinearMap.ext fun v => ?_⟩
    simp
  subst hi
  let σ : ∀ j, SimpleModule q (RootDatum.rootLattice C) (C.weight (z j)) →ₗ[Uq k q
      (RootDatum.rootLattice C)] ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C)
        (C.weight (z j))) := fun j => LinearMap.single _ (fun j => SimpleModule q
          (RootDatum.rootLattice C) (C.weight (z j))) j
  have hσ : ∀ j v, σ j v = Pi.single j v := fun _ _ => rfl
  refine ⟨RepModule.toHom (e.symm.toLinearMap ∘ₗ LinearMap.proj i ∘ₗ φ.toLinearMap),
    RepModule.toHom (φ.symm.toLinearMap ∘ₗ σ i ∘ₗ e.toLinearMap), ?_, ?_⟩
  · rw [← RepModule.toHom_comp, ← RepModule.toHom_id]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    simp [hσ]
  · have h1 : ∀ v : RepModule M.ρ, φ.symm (∑ j, σ j (φ v j)) = v := fun v => by
      simp only [hσ, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]
    have h2 : ∀ (s : Finset (Fin n)) (v : RepModule M.ρ),
        (∑ j ∈ s, RepModule.toHom (M := M) (N := M)
          (φ.symm.toLinearMap ∘ₗ σ j ∘ₗ LinearMap.proj j ∘ₗ φ.toLinearMap)).1 v =
        φ.symm (∑ j ∈ s, σ j (φ v j)) := fun s v => by
      induction s using Finset.induction_on with
      | empty => exact (map_zero φ.symm).symm
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ← ih]
        rfl
    have hsum : 𝟙 M - RepModule.toHom (e.symm.toLinearMap ∘ₗ LinearMap.proj i ∘ₗ φ.toLinearMap) ≫
        RepModule.toHom (φ.symm.toLinearMap ∘ₗ σ i ∘ₗ e.toLinearMap) =
        ∑ j ∈ Finset.univ.erase i, RepModule.toHom
          (φ.symm.toLinearMap ∘ₗ σ j ∘ₗ LinearMap.proj j ∘ₗ φ.toLinearMap) := by
      have h3 : 𝟙 M = ∑ j, RepModule.toHom
          (φ.symm.toLinearMap ∘ₗ σ j ∘ₗ LinearMap.proj j ∘ₗ φ.toLinearMap) :=
        Hopf.FDRep.hom_ext (LinearMap.ext fun v => ((h2 Finset.univ v).trans (h1 v)).symm)
      rw [sub_eq_iff_eq_add, h3, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      congr 1
      rw [← RepModule.toHom_comp]
      refine congrArg _ (LinearMap.ext fun v => ?_)
      simp
    rw [hsum]
    refine Submodule.sum_mem _ fun j hj => Submodule.subset_span ?_
    obtain ⟨ν, hν, hν0, hzj⟩ := hlow j (Finset.ne_of_mem_erase hj)
    obtain ⟨a, b, hab⟩ := hsplit (z j) (hz j)
    refine ⟨z j, ν, hz j, hν, hν0, hzj, RepModule.toHom (a ∘ₗ LinearMap.proj j ∘ₗ φ.toLinearMap),
      RepModule.toHom (φ.symm.toLinearMap ∘ₗ σ j ∘ₗ b), ?_⟩
    rw [← RepModule.toHom_comp]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    have := LinearMap.congr_fun hab (φ v j)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    simp [this]

end HasTopWeight

end QuantumGroup
