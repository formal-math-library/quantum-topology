/-
The root lattice is the universal lattice datum of a Cartan datum.
-/
import Canon.Lemmas.QuantumGroup.RepFd.QuasiLegs
import Canon.QuantumGroup.RootLattice
import Canon.StandardForms.CanonicalBasis

/-!
# The root lattice among the lattice data

The lattice data of a Cartan datum `C` index the elements `K_μ` of its quantum groups. The root
lattice `RootDatum.rootLattice C` is the universal one: it maps to every lattice datum `R` in
exactly one way, `α_i ↦ root i`, and the quantum group of the root lattice maps to that of `R`. For
the lattice `Y` of a root datum `(Y, X)` (`StandardForms.CanonicalBasis.rootDatumLattice`) this is
the map `α_i ↦ d_i α_i^∨`; it is bijective exactly when every `d_i` is `1` and the simple coroots
are a basis of `Y`.

## Main results

* `existsUnique_hom`: the root lattice is universal among the lattice data.
* `uqMapOf`, `uqMapOf_bijective`: the map of quantum groups of a map of lattice data, an isomorphism
  when the map of lattices is bijective.
* `bijective_rootSum_iff`: when the lattice `Y` of a root datum is the root lattice.
-/

noncomputable section

namespace SharedLemmasB.RootLatticeData

open QuantumGroup

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)

/-- Additive maps out of the root lattice are determined by their values on the simple roots. -/
theorem hom_ext {φ ψ : (I →₀ ℤ) →+ Λ}
    (h : ∀ i, φ ((RootDatum.rootLattice C).root i) = ψ ((RootDatum.rootLattice C).root i)) :
    φ = ψ :=
  Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int (h i)

/-- **The root lattice is universal**: there is exactly one additive map to a lattice datum that
takes the simple roots to the elements `root i`, and it respects the pairings. -/
theorem existsUnique_hom : ∃! φ : (I →₀ ℤ) →+ Λ,
    (∀ i, φ ((RootDatum.rootLattice C).root i) = R.root i) ∧
      ∀ j μ, R.pairing j (φ μ) = (RootDatum.rootLattice C).pairing j μ :=
  ⟨Uq.rootSum R, ⟨Uq.rootSum_root R, Uq.pairing_rootSum R⟩, fun _ h =>
    hom_ext (C := C) fun i => (h.1 i).trans (Uq.rootSum_root R i).symm⟩

/-! ### The quantum groups -/

section

variable {k : Type*} [Field k] (q : kˣ) {Λ' : Type*} [AddCommGroup Λ'] {R} {R' : LatticeDatum C Λ'}

/-- The map of quantum groups `E_i ↦ E_i`, `F_i ↦ F_i`, `K_μ ↦ K_(φ μ)` of a map `φ` of lattice
data. -/
def uqMapOf (φ : Λ →+ Λ') (h : ∀ i, φ (R.root i) = R'.root i)
    (h' : ∀ j μ, R'.pairing j (φ μ) = R.pairing j μ) : Uq k q R →ₐ[k] Uq k q R' :=
  Uq.lift (Uq.E k q R') (Uq.F k q R') (fun μ => Uq.K k q R' (φ μ))
    (by rw [map_zero, Uq.K_zero]) (fun μ ν => by rw [Uq.K_mul_K, map_add])
    (fun μ i => by rw [Uq.K_mul_E, h']) (fun μ i => by rw [Uq.K_mul_F, h'])
    (fun i => by rw [Uq.E_mul_F_sub, map_neg, h]) (fun _ _ => Uq.E_mul_F_comm)
    (fun _ _ => Uq.qSerre_E) fun _ _ => Uq.qSerre_F

/-- A bijective map of lattice data gives an isomorphism of quantum groups. -/
theorem uqMapOf_bijective {φ : Λ →+ Λ'} (h : ∀ i, φ (R.root i) = R'.root i)
    (h' : ∀ j μ, R'.pairing j (φ μ) = R.pairing j μ) (hφ : Function.Bijective φ) :
    Function.Bijective (uqMapOf (k := k) q φ h h') := by
  let e := AddEquiv.ofBijective φ hφ
  have h₁ (i : I) : e.symm.toAddMonoidHom (R'.root i) = R.root i := e.symm_apply_eq.mpr (h i).symm
  have h₂ (j : I) (μ : Λ') : R.pairing j (e.symm.toAddMonoidHom μ) = R'.pairing j μ := by
    rw [← h']
    exact congrArg _ (e.apply_symm_apply μ)
  refine Function.bijective_iff_has_inverse.mpr
    ⟨uqMapOf q e.symm.toAddMonoidHom h₁ h₂, fun x => ?_, fun x => ?_⟩
  · refine DFunLike.congr_fun (f := (uqMapOf q e.symm.toAddMonoidHom h₁ h₂).comp
      (uqMapOf q φ h h')) (g := AlgHom.id k _) (Uq.hom_ext ?_ ?_ ?_) x
    · simp [uqMapOf]
    · simp [uqMapOf]
    · intro μ
      simp only [uqMapOf, AlgHom.comp_apply, Uq.lift_K, AlgHom.id_apply]
      exact congrArg _ (e.symm_apply_apply μ)
  · refine DFunLike.congr_fun (f := (uqMapOf q φ h h').comp
      (uqMapOf q e.symm.toAddMonoidHom h₁ h₂)) (g := AlgHom.id k _) (Uq.hom_ext ?_ ?_ ?_) x
    · simp [uqMapOf]
    · simp [uqMapOf]
    · intro μ
      simp only [uqMapOf, AlgHom.comp_apply, Uq.lift_K, AlgHom.id_apply]
      exact congrArg _ (e.apply_symm_apply μ)

end

/-! ### Root data -/

section

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] (D : C.cartan.RootDatumOfType X Y)

open StandardForms.CanonicalBasis

/-- The map from the root lattice to the lattice `Y` of a root datum is `α_i ↦ d_i α_i^∨`. -/
theorem rootSum_rootDatumLattice (μ : I →₀ ℤ) :
    Uq.rootSum (rootDatumLattice D) μ =
      Finsupp.linearCombination ℤ (fun i => C.d i • D.coroot i) μ := by
  refine DFunLike.congr_fun (hom_ext (C := C) (ψ := (Finsupp.linearCombination ℤ
    fun i => C.d i • D.coroot i).toAddMonoidHom) fun i => ?_) μ
  rw [Uq.rootSum_root]
  simp [RootDatum.rootLattice, rootDatumLattice]

/-- The lattice `Y` of a root datum is the root lattice, by `α_i ↦ d_i α_i^∨`, exactly when every
symmetrizer `d_i` is `1` and the simple coroots are a basis of `Y`. -/
theorem bijective_rootSum_iff : Function.Bijective (Uq.rootSum (rootDatumLattice D)) ↔
    (∀ i, C.d i = 1) ∧ LinearIndependent ℤ D.coroot ∧
      Submodule.span ℤ (Set.range D.coroot) = ⊤ := by
  have h : ⇑(Uq.rootSum (rootDatumLattice D)) =
      Finsupp.linearCombination ℤ (fun i => C.d i • D.coroot i) :=
    funext (rootSum_rootDatumLattice D)
  have h₁ (hd : ∀ i, C.d i = 1) : (fun i => C.d i • D.coroot i) = D.coroot :=
    funext fun i => by rw [hd, one_smul]
  rw [h]
  constructor
  · intro hb
    have hd (i : I) : C.d i = 1 := by
      obtain ⟨y, hy⟩ := hb.2 (D.coroot i)
      have h₂ : Finsupp.single i 1 = (C.d i : ℤ) • y := hb.1 (by
        rw [map_smul, hy, Finsupp.linearCombination_single, one_smul, natCast_zsmul])
      have h₃ := DFunLike.congr_fun h₂ i
      rw [Finsupp.single_eq_same, Finsupp.smul_apply, smul_eq_mul] at h₃
      exact Int.natCast_dvd_natCast.mp ⟨y i, h₃⟩ |> Nat.dvd_one.mp
    rw [h₁ hd] at hb
    refine ⟨hd, hb.1, ?_⟩
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.range_eq_top.mpr hb.2
  · rintro ⟨hd, hl, hs⟩
    rw [h₁ hd]
    rw [← Finsupp.range_linearCombination] at hs
    exact ⟨hl, LinearMap.range_eq_top.mp hs⟩

end

end SharedLemmasB.RootLatticeData
