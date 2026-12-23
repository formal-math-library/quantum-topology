import Canon.Lemmas.Soergel.Hochschild

/-!
# Triply graded homology from Koszul cochains, and retracts

The triply graded homology of a complex `M` of graded bimodules is a subquotient of the module
of Koszul cochains: the cocycles whose image under the differential of `M` is a coboundary,
modulo the coboundaries and the images under the differential of cocycles
(`Soergel.HHH.ofCocycle`). This gives a criterion for two complexes, possibly over different
numbers of variables, to have isomorphic triply graded homology: linear maps between their
modules of Koszul cochains that commute with the Koszul differentials, commute with the
differentials of the complexes up to coboundaries, and are inverse to each other up to a homotopy
which commutes with the Koszul differential (`Soergel.HHH.nonempty_linearEquiv_of_retract`).
The homotopy need not be a map of bimodules.
-/

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The Koszul cocycles that represent classes of the triply graded homology: the cocycles of
homological degree `b` whose image under the differential of `M` is a coboundary. -/
def tripleCocycle (a j b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  M.hochschildCocycle a j b ⊓
    (M.hochschildCoboundary a j (b + 1)).comap (LinearMap.compLeft M.d (Finset (Fin n)))

/-- The Koszul cocycles that represent the zero class of the triply graded homology: sums of a
coboundary and of the image under the differential of `M` of a cocycle. -/
def tripleCoboundary (a j b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  M.hochschildCoboundary a j b ⊔
    (M.hochschildCocycle a j (b - 1)).map (LinearMap.compLeft M.d (Finset (Fin n)))

end BimoduleComplex

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The class in the triply graded homology of a Koszul cocycle whose image under the
differential is a coboundary. -/
noncomputable def HHH.ofCocycle (M : BimoduleComplex k n) (a j b : ℤ) :
    M.tripleCocycle a j b →ₗ[k] HHH M a j b :=
  HHH.mk M a j b ∘ₗ
    LinearMap.codRestrict (LinearMap.ker (M.hochschildMap a j b (b + 1) rfl))
      (M.hochschildClass a j b ∘ₗ Submodule.inclusion inf_le_left)
      (fun φ => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, hochschildMap_hochschildClass,
          hochschildClass_eq_zero_iff]
        exact φ.2.2)

/-- Every class of the triply graded homology is represented by a Koszul cocycle. -/
theorem HHH.ofCocycle_surjective (M : BimoduleComplex k n) (a j b : ℤ) :
    Function.Surjective (HHH.ofCocycle M a j b) := by
  intro z
  obtain ⟨⟨x, hx⟩, rfl⟩ := HHH.mk_surjective M a j b z
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
  have hx' := LinearMap.mem_ker.mp hx
  rw [hochschildMap_hochschildClass, hochschildClass_eq_zero_iff] at hx'
  exact ⟨⟨φ.1, φ.2, hx'⟩, rfl⟩

/-- A Koszul cocycle represents the zero class of the triply graded homology exactly when it is
the sum of a coboundary and of the image under the differential of a cocycle. -/
theorem HHH.ofCocycle_eq_zero_iff (M : BimoduleComplex k n) {a j b : ℤ}
    (φ : M.tripleCocycle a j b) :
    HHH.ofCocycle M a j b φ = 0 ↔ φ.1 ∈ M.tripleCoboundary a j b := by
  rw [HHH.ofCocycle, LinearMap.comp_apply, HHH.mk_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨ψ, rfl⟩ := M.hochschildClass_surjective a j (b - 1) y
    rw [hochschildMap_hochschildClass] at hy
    have hy' : M.hochschildClass a j b ⟨_, M.compLeft_d_mem_hochschildCocycle a j (b - 1) b
        (sub_add_cancel b 1) ψ.1 ψ.2⟩ = M.hochschildClass a j b ⟨φ.1, φ.2.1⟩ := hy
    rw [hochschildClass_eq_iff] at hy'
    have h : φ.1 = -(LinearMap.compLeft M.d (Finset (Fin n)) ψ.1 - φ.1) +
        LinearMap.compLeft M.d (Finset (Fin n)) ψ.1 := by abel
    rw [h]
    exact Submodule.add_mem_sup (neg_mem hy') (Submodule.mem_map_of_mem ψ.2)
  · intro h
    obtain ⟨β, hβ, γ, ⟨ψ, hψ, rfl⟩, hsum⟩ := Submodule.mem_sup.mp h
    refine ⟨M.hochschildClass a j (b - 1) ⟨ψ, hψ⟩, ?_⟩
    rw [hochschildMap_hochschildClass]
    change M.hochschildClass a j b ⟨_, _⟩ = M.hochschildClass a j b ⟨φ.1, φ.2.1⟩
    rw [hochschildClass_eq_iff]
    have h' : LinearMap.compLeft M.d (Finset (Fin n)) ψ - φ.1 = -β := by
      rw [← hsum]
      abel
    change LinearMap.compLeft M.d (Finset (Fin n)) ψ - φ.1 ∈ _
    rw [h']
    exact neg_mem hβ

/-- **Retracts of Koszul cochains.** Let `N` and `C` be complexes of graded bimodules, possibly
over different numbers of variables, and let `Φ`, `Ψ` be linear maps between their modules of
Koszul cochains and `H` a linear endomorphism of the cochains of `N`, such that: `Φ` and `Ψ`
exchange the cochains of tridegree `(a, j, b)` of `N` and those of tridegree `(a', j', b)` of
`C`, and also those of Hochschild degrees `j - 1` and `j' - 1`, while `H` lowers the homological
degree by one; all three commute with the Koszul differentials; `Φ` and `Ψ` commute with the
differentials of the complexes up to coboundaries, on cocycles; `Φ ∘ Ψ` is the identity up to
coboundaries, on cocycles; and `1 - Ψ ∘ Φ - (d ∘ H + H ∘ d)` takes cocycles to coboundaries.
Then the triply graded homologies of `N` in tridegree `(a, j, b)` and of `C` in tridegree
`(a', j', b)` are isomorphic. -/
theorem HHH.nonempty_linearEquiv_of_retract {n₁ n₂ : ℕ} (N : BimoduleComplex k n₁)
    (C : BimoduleComplex k n₂) (a a' j j' : ℤ)
    (Φ : (Finset (Fin n₁) → N.carrier) →ₗ[k] (Finset (Fin n₂) → C.carrier))
    (Ψ : (Finset (Fin n₂) → C.carrier) →ₗ[k] (Finset (Fin n₁) → N.carrier))
    (H : (Finset (Fin n₁) → N.carrier) →ₗ[k] (Finset (Fin n₁) → N.carrier))
    (hΦ : ∀ b φ, φ ∈ N.hochschildCochain a j b → Φ φ ∈ C.hochschildCochain a' j' b)
    (hΦ' : ∀ b φ, φ ∈ N.hochschildCochain a (j - 1) b →
      Φ φ ∈ C.hochschildCochain a' (j' - 1) b)
    (hΨ : ∀ b χ, χ ∈ C.hochschildCochain a' j' b → Ψ χ ∈ N.hochschildCochain a j b)
    (hΨ' : ∀ b χ, χ ∈ C.hochschildCochain a' (j' - 1) b →
      Ψ χ ∈ N.hochschildCochain a (j - 1) b)
    (hH : ∀ b φ, φ ∈ N.hochschildCochain a j b → H φ ∈ N.hochschildCochain a j (b - 1))
    (hH' : ∀ b φ, φ ∈ N.hochschildCochain a (j - 1) b →
      H φ ∈ N.hochschildCochain a (j - 1) (b - 1))
    (hΦδ : ∀ φ, Φ (N.koszulD φ) = C.koszulD (Φ φ))
    (hΨδ : ∀ χ, Ψ (C.koszulD χ) = N.koszulD (Ψ χ))
    (hHδ : ∀ φ, H (N.koszulD φ) = N.koszulD (H φ))
    (hΦd : ∀ b φ, φ ∈ N.hochschildCocycle a j b →
      Φ (LinearMap.compLeft N.d (Finset (Fin n₁)) φ) -
        LinearMap.compLeft C.d (Finset (Fin n₂)) (Φ φ) ∈ C.hochschildCoboundary a' j' (b + 1))
    (hΨd : ∀ b χ, χ ∈ C.hochschildCocycle a' j' b →
      Ψ (LinearMap.compLeft C.d (Finset (Fin n₂)) χ) -
        LinearMap.compLeft N.d (Finset (Fin n₁)) (Ψ χ) ∈ N.hochschildCoboundary a j (b + 1))
    (hΦΨ : ∀ b χ, χ ∈ C.hochschildCocycle a' j' b →
      Φ (Ψ χ) - χ ∈ C.hochschildCoboundary a' j' b)
    (hΨΦ : ∀ b φ, φ ∈ N.hochschildCocycle a j b →
      φ - Ψ (Φ φ) - (LinearMap.compLeft N.d (Finset (Fin n₁)) (H φ) +
        H (LinearMap.compLeft N.d (Finset (Fin n₁)) φ)) ∈ N.hochschildCoboundary a j b)
    (b : ℤ) : Nonempty (HHH N a j b ≃ₗ[k] HHH C a' j' b) := by
  -- cocycles and coboundaries are preserved
  have hΦZ : ∀ b φ, φ ∈ N.hochschildCocycle a j b → Φ φ ∈ C.hochschildCocycle a' j' b := by
    intro b φ h
    refine Submodule.mem_inf.mpr ⟨hΦ b φ (Submodule.mem_inf.mp h).1, ?_⟩
    rw [LinearMap.mem_ker, ← hΦδ, LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2, map_zero]
  have hΦB : ∀ b φ, φ ∈ N.hochschildCoboundary a j b →
      Φ φ ∈ C.hochschildCoboundary a' j' b := by
    rintro b _ ⟨ψ, hψ, rfl⟩
    exact ⟨Φ ψ, hΦ' b ψ hψ, (hΦδ ψ).symm⟩
  have hΨZ : ∀ b χ, χ ∈ C.hochschildCocycle a' j' b → Ψ χ ∈ N.hochschildCocycle a j b := by
    intro b χ h
    refine Submodule.mem_inf.mpr ⟨hΨ b χ (Submodule.mem_inf.mp h).1, ?_⟩
    rw [LinearMap.mem_ker, ← hΨδ, LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2, map_zero]
  have hΨB : ∀ b χ, χ ∈ C.hochschildCoboundary a' j' b →
      Ψ χ ∈ N.hochschildCoboundary a j b := by
    rintro b _ ⟨ψ, hψ, rfl⟩
    exact ⟨Ψ ψ, hΨ' b ψ hψ, (hΨδ ψ).symm⟩
  have hHZ : ∀ b φ, φ ∈ N.hochschildCocycle a j b → H φ ∈ N.hochschildCocycle a j (b - 1) := by
    intro b φ h
    refine Submodule.mem_inf.mpr ⟨hH b φ (Submodule.mem_inf.mp h).1, ?_⟩
    rw [LinearMap.mem_ker, ← hHδ, LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2, map_zero]
  have hHB : ∀ b φ, φ ∈ N.hochschildCoboundary a j b →
      H φ ∈ N.hochschildCoboundary a j (b - 1) := by
    rintro b _ ⟨ψ, hψ, rfl⟩
    exact ⟨H ψ, hH' b ψ hψ, (hHδ ψ).symm⟩
  -- the representatives of classes and of the zero class are preserved
  have hΦT : ∀ φ, φ ∈ N.tripleCocycle a j b → Φ φ ∈ C.tripleCocycle a' j' b := by
    intro φ h
    refine ⟨hΦZ b φ h.1, ?_⟩
    have h1 := hΦB (b + 1) _ h.2
    have h2 := hΦd b φ h.1
    have : LinearMap.compLeft C.d (Finset (Fin n₂)) (Φ φ) =
        Φ (LinearMap.compLeft N.d (Finset (Fin n₁)) φ) -
          (Φ (LinearMap.compLeft N.d (Finset (Fin n₁)) φ) -
            LinearMap.compLeft C.d (Finset (Fin n₂)) (Φ φ)) := by abel
    show LinearMap.compLeft C.d (Finset (Fin n₂)) (Φ φ) ∈ C.hochschildCoboundary a' j' (b + 1)
    rw [this]
    exact sub_mem h1 h2
  have hΨT : ∀ χ, χ ∈ C.tripleCocycle a' j' b → Ψ χ ∈ N.tripleCocycle a j b := by
    intro χ h
    refine ⟨hΨZ b χ h.1, ?_⟩
    have h1 := hΨB (b + 1) _ h.2
    have h2 := hΨd b χ h.1
    have : LinearMap.compLeft N.d (Finset (Fin n₁)) (Ψ χ) =
        Ψ (LinearMap.compLeft C.d (Finset (Fin n₂)) χ) -
          (Ψ (LinearMap.compLeft C.d (Finset (Fin n₂)) χ) -
            LinearMap.compLeft N.d (Finset (Fin n₁)) (Ψ χ)) := by abel
    show LinearMap.compLeft N.d (Finset (Fin n₁)) (Ψ χ) ∈ N.hochschildCoboundary a j (b + 1)
    rw [this]
    exact sub_mem h1 h2
  have hΦT0 : ∀ φ, φ ∈ N.tripleCoboundary a j b → Φ φ ∈ C.tripleCoboundary a' j' b := by
    intro φ h
    obtain ⟨β, hβ, _, ⟨ψ, hψ, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
    have h2 := hΦd (b - 1) ψ hψ
    rw [sub_add_cancel] at h2
    have : Φ (β + LinearMap.compLeft N.d (Finset (Fin n₁)) ψ) =
        (Φ β + (Φ (LinearMap.compLeft N.d (Finset (Fin n₁)) ψ) -
          LinearMap.compLeft C.d (Finset (Fin n₂)) (Φ ψ))) +
          LinearMap.compLeft C.d (Finset (Fin n₂)) (Φ ψ) := by
      rw [map_add]
      abel
    rw [this]
    exact Submodule.add_mem_sup (add_mem (hΦB b β hβ) h2)
      (Submodule.mem_map_of_mem (hΦZ (b - 1) ψ hψ))
  have hΨT0 : ∀ χ, χ ∈ C.tripleCoboundary a' j' b → Ψ χ ∈ N.tripleCoboundary a j b := by
    intro χ h
    obtain ⟨β, hβ, _, ⟨ψ, hψ, rfl⟩, rfl⟩ := Submodule.mem_sup.mp h
    have h2 := hΨd (b - 1) ψ hψ
    rw [sub_add_cancel] at h2
    have : Ψ (β + LinearMap.compLeft C.d (Finset (Fin n₂)) ψ) =
        (Ψ β + (Ψ (LinearMap.compLeft C.d (Finset (Fin n₂)) ψ) -
          LinearMap.compLeft N.d (Finset (Fin n₁)) (Ψ ψ))) +
          LinearMap.compLeft N.d (Finset (Fin n₁)) (Ψ ψ) := by
      rw [map_add]
      abel
    rw [this]
    exact Submodule.add_mem_sup (add_mem (hΨB b β hβ) h2)
      (Submodule.mem_map_of_mem (hΨZ (b - 1) ψ hψ))
  -- the induced maps on the quotients
  let eN := (HHH.ofCocycle N a j b).quotKerEquivOfSurjective (HHH.ofCocycle_surjective N a j b)
  let eC := (HHH.ofCocycle C a' j' b).quotKerEquivOfSurjective
    (HHH.ofCocycle_surjective C a' j' b)
  let f : (N.tripleCocycle a j b ⧸ LinearMap.ker (HHH.ofCocycle N a j b)) →ₗ[k]
      (C.tripleCocycle a' j' b ⧸ LinearMap.ker (HHH.ofCocycle C a' j' b)) :=
    Submodule.mapQ _ _ (Φ.restrict hΦT) (by
      intro φ hφ
      rw [Submodule.mem_comap, LinearMap.mem_ker, HHH.ofCocycle_eq_zero_iff]
      rw [LinearMap.mem_ker, HHH.ofCocycle_eq_zero_iff] at hφ
      exact hΦT0 _ hφ)
  let g : (C.tripleCocycle a' j' b ⧸ LinearMap.ker (HHH.ofCocycle C a' j' b)) →ₗ[k]
      (N.tripleCocycle a j b ⧸ LinearMap.ker (HHH.ofCocycle N a j b)) :=
    Submodule.mapQ _ _ (Ψ.restrict hΨT) (by
      intro χ hχ
      rw [Submodule.mem_comap, LinearMap.mem_ker, HHH.ofCocycle_eq_zero_iff]
      rw [LinearMap.mem_ker, HHH.ofCocycle_eq_zero_iff] at hχ
      exact hΨT0 _ hχ)
  have hfg : f ∘ₗ g = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨χ, rfl⟩ := Submodule.mkQ_surjective _ x
    change Submodule.Quotient.mk (⟨Φ (Ψ χ.1), _⟩ : C.tripleCocycle a' j' b) =
      Submodule.Quotient.mk χ
    rw [Submodule.Quotient.eq, LinearMap.mem_ker, HHH.ofCocycle_eq_zero_iff]
    exact Submodule.mem_sup_left (hΦΨ b χ.1 χ.2.1)
  have hgf : g ∘ₗ f = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ x
    change Submodule.Quotient.mk (⟨Ψ (Φ φ.1), _⟩ : N.tripleCocycle a j b) =
      Submodule.Quotient.mk φ
    rw [Submodule.Quotient.eq, LinearMap.mem_ker, HHH.ofCocycle_eq_zero_iff]
    have h1 := hΨΦ b φ.1 φ.2.1
    have h2 : H (LinearMap.compLeft N.d (Finset (Fin n₁)) φ.1) ∈
        N.hochschildCoboundary a j b := by
      have := hHB (b + 1) _ φ.2.2
      rwa [add_sub_cancel_right] at this
    have h3 : LinearMap.compLeft N.d (Finset (Fin n₁)) (H φ.1) ∈
        (N.hochschildCocycle a j (b - 1)).map (LinearMap.compLeft N.d (Finset (Fin n₁))) :=
      Submodule.mem_map_of_mem (hHZ b φ.1 φ.2.1)
    have : Ψ (Φ φ.1) - φ.1 =
        (-(φ.1 - Ψ (Φ φ.1) - (LinearMap.compLeft N.d (Finset (Fin n₁)) (H φ.1) +
          H (LinearMap.compLeft N.d (Finset (Fin n₁)) φ.1))) -
          H (LinearMap.compLeft N.d (Finset (Fin n₁)) φ.1)) +
        -(LinearMap.compLeft N.d (Finset (Fin n₁)) (H φ.1)) := by abel
    change Ψ (Φ φ.1) - φ.1 ∈ _
    rw [this]
    exact Submodule.add_mem_sup (sub_mem (neg_mem h1) h2) (neg_mem h3)
  have e : (N.tripleCocycle a j b ⧸ LinearMap.ker (HHH.ofCocycle N a j b)) ≃ₗ[k]
      (C.tripleCocycle a' j' b ⧸ LinearMap.ker (HHH.ofCocycle C a' j' b)) :=
    LinearEquiv.ofLinearMap f g hfg hgf
  exact ⟨eN.symm.trans (e.trans eC)⟩

end Soergel
