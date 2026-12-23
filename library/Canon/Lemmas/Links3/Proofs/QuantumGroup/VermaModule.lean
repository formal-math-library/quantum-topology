import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Verma

/-!
# Verma modules: two versions that agree

A proof in the library builds the Verma module `Canon.QuantumGroup.Verma D q l` of weight `l` on the
half of the quantum group of a Cartan datum, with explicit operators. It is the official Verma
module `QuantumGroup.VermaModuleB`, the module with one generator and the relations of a highest
weight vector. The weight `l` is given by its coordinates in the fundamental weights; the official
notion takes it as the map `C.weight l` of exponents on the root lattice.

## Main results

In the namespace `Published3.Links.VermaModule`:

* `toOther_bijective`: the Cartan data of the two versions are the same data.
* `weight_eq`: the weights are the same.
* `exists_equiv`: the Verma modules are isomorphic, and the isomorphism respects the action of the
  quantum group and the highest weight vectors.
-/

noncomputable section

open QuantumGroup

namespace Published3.Links.VermaModule

variable {I : Type*} {k : Type*} [Field k]

/-- The Cartan data of the official library and of the proof correspond one to one: the matrix and
the symmetrisers are the same. -/
theorem toOther_bijective : Function.Bijective (CartanDatum.toOther (I := I)) := by
  refine ⟨fun C C' h => ?_, fun D => ⟨⟨D.a, D.d, D.a_self, fun _ _ h => D.a_nonpos h, D.d_pos,
    D.symmetrizable⟩, rfl⟩⟩
  obtain ⟨a, d, h1, h2, h3, h4⟩ := C
  obtain ⟨a', d', h1', h2', h3', h4'⟩ := C'
  cases h
  rfl

variable (C : CartanDatum I) (q : kˣ) (l : I → ℤ)

/-- The exponent of `q` by which `K γ` acts on a vector of weight `l` is the same in both
versions. -/
theorem weight_eq (γ : I →₀ ℤ) : C.weight l γ = C.toOther.weightPairing l γ := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i n => simp [CartanDatum.weight]

/-- **Verma modules.** For every Cartan datum `C`, every non-zero `q` and every integral weight `l`
the official Verma module and the one of the proof are isomorphic over the isomorphism
`QuantumGroup.Uq.otherEquiv` of the quantum groups, which keeps the generators `E i`, `F i` and
`K γ`. The isomorphism sends the highest weight vector to the highest weight vector. -/
theorem exists_equiv :
    ∃ e : VermaModuleB q (RootDatum.rootLattice C) (C.weight l) ≃ₗ[k]
        Canon.QuantumGroup.Verma C.toOther q l,
      (∀ u x, e (u • x) = Uq.otherEquiv C q u • e x) ∧
        e (vermaVac q (RootDatum.rootLattice C) (C.weight l)) =
          Canon.QuantumGroup.Verma.mk C.toOther q l 1 := by
  set R := RootDatum.rootLattice C
  set M := VermaModuleB q R (C.weight l)
  set N := Canon.QuantumGroup.Verma C.toOther q l
  set φ := Uq.otherEquiv C q
  let v : M := vermaVac q R (C.weight l)
  let w : N := Canon.QuantumGroup.Verma.mk C.toOther q l 1
  let _ : Module (Canon.QuantumGroup C.toOther.rootLattice q) M :=
    Module.compHom M φ.symm.toAlgHom.toRingHom
  let _ : Module (Uq k q R) N := Module.compHom N φ.toAlgHom.toRingHom
  have hM : ∀ (u : Canon.QuantumGroup C.toOther.rootLattice q) (x : M),
      u • x = φ.symm u • x := fun _ _ => rfl
  have hN : ∀ (u : Uq k q R) (x : N), u • x = φ u • x := fun _ _ => rfl
  have : IsScalarTower k (Canon.QuantumGroup C.toOther.rootLattice q) M :=
    ⟨fun c u x => by rw [hM, hM, map_smul, smul_assoc]⟩
  have : IsScalarTower k (Uq k q R) N := ⟨fun c u x => by rw [hN, hN, map_smul, smul_assoc]⟩
  have hK : ∀ γ, (Canon.QuantumGroup.K γ : Canon.QuantumGroup C.toOther.rootLattice q) • v =
      ((q ^ C.weight l γ : kˣ) : k) • v := fun γ => by
    rw [hM, ← Uq.otherEquiv_K, AlgEquiv.symm_apply_apply]
    exact K_smul_vermaVac q R _ γ
  have hv : v ∈ Canon.QuantumGroup.weightSpace C.toOther q M l := by
    rw [Canon.QuantumGroup.mem_weightSpace_iff]
    intro i
    rw [hK, weight_eq, C.toOther.weightPairing_single, one_mul]
  have hE : ∀ i, (Canon.QuantumGroup.E i : Canon.QuantumGroup C.toOther.rootLattice q) • v = 0 :=
    fun i => by
      rw [hM, ← Uq.otherEquiv_E, AlgEquiv.symm_apply_apply]
      exact E_smul_vermaVac q R _ i
  let g := Canon.QuantumGroup.Verma.desc hv hE
  let f : M →ₗ[Uq k q R] N := VermaModuleB.lift q R (C.weight l) w
    (fun i => by rw [hN, Uq.otherEquiv_E]; exact Canon.QuantumGroup.Verma.E_smul_mk_one i)
    fun γ => by
      rw [hN, Uq.otherEquiv_K, weight_eq]
      exact Canon.QuantumGroup.K_smul_of_mem_weightSpace
        Canon.QuantumGroup.Verma.mk_one_mem_weightSpace γ
  have hg : g w = v := by
    rw [show g w = Canon.QuantumGroup.negHom C.toOther q 1 • v from
      Canon.QuantumGroup.Verma.desc_mk hv hE 1, map_one, one_smul]
  have hf : f v = w := VermaModuleB.lift_vermaVac
  have hgf : ∀ x, g (f x) = x := fun x => by
    obtain ⟨u, rfl⟩ := VermaModuleB.mk_surjective q R (C.weight l) x
    rw [VermaModuleB.mk_eq_smul_vermaVac, map_smul, hf, hN, map_smul, hg, hM,
      AlgEquiv.symm_apply_apply]
  have hfg : ∀ y, f (g y) = y := fun y => by
    obtain ⟨a, rfl⟩ := (Canon.QuantumGroup.Verma.mk C.toOther q l).surjective y
    rw [show g (Canon.QuantumGroup.Verma.mk C.toOther q l a) =
      Canon.QuantumGroup.negHom C.toOther q a • v from Canon.QuantumGroup.Verma.desc_mk hv hE a,
      hM, map_smul, hf, hN, AlgEquiv.apply_symm_apply, Canon.QuantumGroup.Verma.negHom_smul,
      mul_one]
  exact ⟨{ toFun := f
           map_add' := map_add f
           map_smul' := (f.restrictScalars k).map_smul
           invFun := g
           left_inv := hgf
           right_inv := hfg }, map_smul f, hf⟩

end Published3.Links.VermaModule
