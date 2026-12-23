/-
Invariant elements of equivariant modules over the functions on a torsor.
-/
import Canon.CharacterStack.Torsor
import Canon.Lemmas.Published5.TorsorDescent

/-!
# Invariants of equivariant modules on a torsor

Let `P` be a torsor under `G = Spec H` over `Spec R`, and let `N` be a module over the functions on
`P` with a coaction of `H` that is semilinear along the coaction on the functions, that is, a
`G`-equivariant module on `P`.  Its invariant elements form an `R`-module, and `N` is the extension
of scalars of this module.

## Main definitions

* `Published5.Invariants`: the invariant elements, as an `R`-module.

## Main results

* `Published5.Invariants.isBaseChange_val`: an equivariant module is the extension of scalars of its
  invariant elements.
* `Published5.Invariants.existsUnique_lift`: the formation of the invariants commutes with a
  change of the torsor and its base.
* `Published5.Invariants.bijective_comp_val`: the pullback of an equivariant module along a section
  of the torsor is the module of its invariant elements.
-/

open AffineGroup TensorProduct

universe u

noncomputable section

namespace Published5

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {S : Type u} [CommRing S] [Algebra k S]

section

variable (P : Torsor k H R) {N : Type u} [AddCommGroup N] [Module k N] [Module P.carrier N]
  [IsScalarTower k P.carrier N]

/-- The coaction `ρ` on the module `N` over the functions on the torsor `P` is semilinear along the
coaction on the functions. -/
def IsSemilinear (ρ : N →ₗ[k] N ⊗[k] H) : Prop :=
  ∀ (b : P.carrier) (n : N), ρ (b • n) = tensorSMul (P.coact b) (ρ n)

variable {P} in
/-- The **invariant elements** of a module over the functions on a torsor, for a semilinear
coaction `ρ`: the elements `n` with `ρ n = n ⊗ 1`. -/
def Invariants {ρ : N →ₗ[k] N ⊗[k] H} (_ : IsSemilinear P ρ) : Type u :=
  LinearMap.eqLocus ρ ((TensorProduct.mk k N H).flip 1)

end

namespace Invariants

variable {P : Torsor k H R} {N : Type u} [AddCommGroup N] [Module k N] [Module P.carrier N]
  [IsScalarTower k P.carrier N] {ρ : N →ₗ[k] N ⊗[k] H} (hρ : IsSemilinear P ρ)

instance instAddCommGroup : AddCommGroup (Invariants hρ) :=
  inferInstanceAs (AddCommGroup (LinearMap.eqLocus ρ ((TensorProduct.mk k N H).flip 1)))

/-- The underlying element of the module. -/
def val : Invariants hρ →+ N :=
  (LinearMap.eqLocus ρ ((TensorProduct.mk k N H).flip 1)).subtype.toAddMonoidHom

/-- An invariant element is fixed by the coaction. -/
theorem coact_val (n : Invariants hρ) : ρ (val hρ n) = val hρ n ⊗ₜ[k] (1 : H) :=
  n.2

theorem val_injective : Function.Injective (val hρ) :=
  Subtype.val_injective

/-- The functions on the base act on the invariant elements through the functions on the
torsor. -/
instance instSMul : SMul R (Invariants hρ) where
  smul r n := ⟨P.str r • val hρ n, by
    rw [LinearMap.mem_eqLocus, hρ, P.coact_str, coact_val]
    simp⟩

theorem val_smul (r : R) (n : Invariants hρ) : val hρ (r • n) = P.str r • val hρ n :=
  rfl

instance instModule : Module R (Invariants hρ) where
  one_smul n := val_injective hρ (by rw [val_smul, map_one, one_smul])
  mul_smul r s n := val_injective hρ (by simp only [val_smul, map_mul, mul_smul])
  smul_zero r := val_injective hρ (by simp only [val_smul, map_zero, smul_zero])
  smul_add r m n := val_injective hρ (by simp only [val_smul, map_add, smul_add])
  add_smul r s n := val_injective hρ (by simp only [val_smul, map_add, add_smul])
  zero_smul n := val_injective hρ (by simp only [val_smul, map_zero, zero_smul])

variable {Q : Torsor k H S} {f : R →ₐ[k] S} {φ : P.carrier →ₐ[k] Q.carrier}
  {N' : Type u} [AddCommGroup N'] [Module k N'] [Module Q.carrier N'] [IsScalarTower k Q.carrier N']
  {ρ' : N' →ₗ[k] N' ⊗[k] H} (hρ' : IsSemilinear Q ρ')

/-- The map of invariant elements of an equivariant map of modules that is semilinear along a map
of torsors. -/
def map (hφ : Torsor.IsHom f P Q φ) (j : N →ₗ[k] N') (hj : ∀ b n, j (b • n) = φ b • j n)
    (hjρ : ∀ n, ρ' (j n) = j.rTensor H (ρ n)) : Invariants hρ →ₛₗ[f.toRingHom] Invariants hρ' where
  toFun n := ⟨j (val hρ n), by
    rw [LinearMap.mem_eqLocus, hjρ, coact_val]
    rfl⟩
  map_add' m n := val_injective hρ' (map_add j (val hρ m) (val hρ n))
  map_smul' r n := val_injective hρ' <| by
    change j (P.str r • val hρ n) = Q.str (f r) • j (val hρ n)
    rw [hj, hφ.1]

/-- An equivariant module on a torsor is the extension of scalars of its invariant elements. -/
theorem isBaseChange_val [Algebra R P.carrier] (hP : algebraMap R P.carrier = P.str.toRingHom)
    [Module R N] [IsScalarTower R P.carrier N]
    (hassoc : ∀ n, TensorProduct.assoc k N H H (ρ.rTensor H (ρ n)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor N (ρ n))
    (hcounit : ∀ n, (Coalgebra.counit (R := k) (A := H)).lTensor N (ρ n) = n ⊗ₜ[k] (1 : k))
    (v : Invariants hρ →ₗ[R] N) (hv : ∀ n, v n = val hρ n) : IsBaseChange P.carrier v := by
  have hmap : ∀ r, algebraMap R P.carrier r = P.str r := fun r => congrArg (fun g => g r) hP
  have : IsScalarTower k R P.carrier := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hmap, AlgHom.commutes]
  have : IsScalarTower k R N := IsScalarTower.of_algebraMap_smul fun c n => by
    rw [← algebraMap_smul P.carrier (algebraMap k R c) n, ← IsScalarTower.algebraMap_apply,
      algebraMap_smul]
  have hflat : Module.Flat R P.carrier := by
    have h := P.faithfullyFlat.flat
    rw [← hP] at h
    exact (RingHom.flat_algebraMap_iff).1 h
  obtain ⟨e, he⟩ := exists_linearEquiv_canonicalMap (R := R) P.coact
    (fun r => by rw [hmap, P.coact_str]) P.canonicalMap_surjective
    (by simp only [hmap]; exact P.ker_canonicalMap)
  let N₀ : Submodule R N := LinearMap.range v
  have hN₀ : ∀ n, n ∈ N₀ ↔ ρ n = n ⊗ₜ[k] (1 : H) := fun n =>
    ⟨fun ⟨m, hm⟩ => by rw [← hm, hv, coact_val], fun h => ⟨⟨n, h⟩, hv _⟩⟩
  have h := isBaseChange_invariants P.coact e he P.counit P.coassoc ρ hρ hcounit hassoc N₀ hN₀
  have hinj : Function.Injective v := fun m n h => val_injective hρ (by rw [← hv, h, hv])
  exact h.comp_equiv (LinearEquiv.ofInjective v hinj)

/-- The formation of the invariant elements commutes with a change of the torsor: if the module `N'`
is the extension of scalars of `N` along a map of torsors, then the invariant elements of `N'` are
the extension of scalars of the invariant elements of `N` along the map of the bases. -/
theorem existsUnique_lift
    (hassoc : ∀ n, TensorProduct.assoc k N H H (ρ.rTensor H (ρ n)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor N (ρ n))
    (hcounit : ∀ n, (Coalgebra.counit (R := k) (A := H)).lTensor N (ρ n) = n ⊗ₜ[k] (1 : k))
    (hassoc' : ∀ n, TensorProduct.assoc k N' H H (ρ'.rTensor H (ρ' n)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor N' (ρ' n))
    (hcounit' : ∀ n, (Coalgebra.counit (R := k) (A := H)).lTensor N' (ρ' n) = n ⊗ₜ[k] (1 : k))
    (hφ : Torsor.IsHom f P Q φ) (j : N →ₗ[k] N') (hj : ∀ b n, j (b • n) = φ b • j n)
    (hjρ : ∀ n, ρ' (j n) = j.rTensor H (ρ n))
    (hbc : ∀ (X : Type u) [AddCommGroup X] [Module Q.carrier X] (g : N →+ X),
      (∀ b n, g (b • n) = φ b • g n) → ∃! h : N' →ₗ[Q.carrier] X, ∀ n, h (j n) = g n)
    (X : Type u) [AddCommGroup X] [Module S X] (g : Invariants hρ →ₛₗ[f.toRingHom] X) :
    ∃! h : Invariants hρ' →ₗ[S] X, ∀ n, h (map hρ hρ' hφ j hj hjρ n) = g n := by
  let : Algebra R P.carrier := P.str.toRingHom.toAlgebra
  let : Algebra S Q.carrier := Q.str.toRingHom.toAlgebra
  let : Algebra R S := f.toRingHom.toAlgebra
  let : Algebra P.carrier Q.carrier := φ.toRingHom.toAlgebra
  let : Algebra R Q.carrier := (Q.str.comp f).toRingHom.toAlgebra
  have : IsScalarTower R S Q.carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R P.carrier Q.carrier := IsScalarTower.of_algebraMap_eq fun r =>
    (hφ.1 r).symm
  let : Module R N := Module.compHom N P.str.toRingHom
  have : IsScalarTower R P.carrier N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module S N' := Module.compHom N' Q.str.toRingHom
  have : IsScalarTower S Q.carrier N' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module R N' := Module.compHom N' (Q.str.comp f).toRingHom
  have : IsScalarTower R Q.carrier N' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S N' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module P.carrier N' := Module.compHom N' φ.toRingHom
  have : IsScalarTower P.carrier Q.carrier N' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R P.carrier N' := IsScalarTower.of_algebraMap_smul fun r n =>
    congrArg (fun q : Q.carrier => q • n) (hφ.1 r)
  let : Module R (Invariants hρ') := Module.compHom _ f.toRingHom
  have : IsScalarTower R S (Invariants hρ') := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module R X := Module.compHom X f.toRingHom
  have : IsScalarTower R S X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.FaithfullyFlat S Q.carrier := Q.faithfullyFlat
  let v : Invariants hρ →ₗ[R] N := { val hρ with map_smul' := val_smul hρ }
  let v' : Invariants hρ' →ₗ[S] N' := { val hρ' with map_smul' := val_smul hρ' }
  let l : N →ₗ[P.carrier] N' := { j with map_smul' := hj }
  let m : Invariants hρ →ₗ[R] Invariants hρ' :=
    { map hρ hρ' hφ j hj hjρ with map_smul' := (map hρ hρ' hφ j hj hjρ).map_smulₛₗ }
  have hv : IsBaseChange P.carrier v := isBaseChange_val hρ rfl hassoc hcounit v fun _ => rfl
  have hv' : IsBaseChange Q.carrier v' := isBaseChange_val hρ' rfl hassoc' hcounit' v' fun _ => rfl
  have hl : IsBaseChange Q.carrier l := isBaseChange_of_existsUnique l hbc
  have e : v'.restrictScalars R ∘ₗ m = l.restrictScalars R ∘ₗ v := LinearMap.ext fun _ => rfl
  have hvl : IsBaseChange Q.carrier (v'.restrictScalars R ∘ₗ m) := by
    rw [e]
    exact hv.comp hl
  have hm : IsBaseChange S m := isBaseChange_of_faithfullyFlat hv' hvl
  let g' : Invariants hρ →ₗ[R] X := { g with map_smul' := g.map_smulₛₗ }
  exact ⟨hm.lift g', hm.lift_eq g', fun h e => hm.algHom_ext _ _ fun n =>
    (e n).trans (hm.lift_eq g' n).symm⟩

section Bijective

variable (hassoc : ∀ n, TensorProduct.assoc k N H H (ρ.rTensor H (ρ n)) =
    (Coalgebra.comul (R := k) (A := H)).lTensor N (ρ n))
  (hcounit : ∀ n, (Coalgebra.counit (R := k) (A := H)).lTensor N (ρ n) = n ⊗ₜ[k] (1 : k))
  {M : Type u} [AddCommGroup M] [Module R M]

include hassoc hcounit

/-- The pullback of an equivariant module along a section of the torsor is the module of its
invariant elements. -/
theorem bijective_comp_val (s : P.carrier →ₐ[k] R) (hs : ∀ r, s (P.str r) = r) (j : N →+ M)
    (hj : ∀ b n, j (b • n) = s b • j n)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module R X] (g : N →+ X),
      (∀ b n, g (b • n) = s b • g n) → ∃! l : M →ₗ[R] X, ∀ n, l (j n) = g n) :
    Function.Bijective fun n => j (val hρ n) := by
  let : Algebra R P.carrier := P.str.toRingHom.toAlgebra
  let : Algebra P.carrier R := s.toRingHom.toAlgebra
  have : IsScalarTower R P.carrier R := IsScalarTower.of_algebraMap_eq fun r => (hs r).symm
  let : Module R N := Module.compHom N P.str.toRingHom
  have : IsScalarTower R P.carrier N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module P.carrier M := Module.compHom M s.toRingHom
  have : IsScalarTower P.carrier R M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R P.carrier M := IsScalarTower.of_algebraMap_smul fun r m =>
    congrArg (· • m) (hs r)
  let v : Invariants hρ →ₗ[R] N := { val hρ with map_smul' := val_smul hρ }
  let l : N →ₗ[P.carrier] M := { j with map_smul' := hj }
  have hv : IsBaseChange P.carrier v := isBaseChange_val hρ rfl hassoc hcounit v fun _ => rfl
  exact bijective_of_isBaseChange (hv.comp (isBaseChange_of_existsUnique l h))

/-- If an equivariant module is the extension of scalars of a module on the base, along a map to the
invariant elements, then the module on the base is the module of the invariant elements. -/
theorem bijective_codRestrict (j : M →+ N) (hj : ∀ r m, j (r • m) = P.str r • j m)
    (h : ∀ (X : Type u) [AddCommGroup X] [Module P.carrier X] (g : M →+ X),
      (∀ r m, g (r • m) = P.str r • g m) → ∃! l : N →ₗ[P.carrier] X, ∀ m, l (j m) = g m)
    (t : M →ₗ[R] Invariants hρ) (ht : ∀ m, val hρ (t m) = j m) : Function.Bijective t := by
  let : Algebra R P.carrier := P.str.toRingHom.toAlgebra
  have : Module.FaithfullyFlat R P.carrier := P.faithfullyFlat
  let : Module R N := Module.compHom N P.str.toRingHom
  have : IsScalarTower R P.carrier N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let v : Invariants hρ →ₗ[R] N := { val hρ with map_smul' := val_smul hρ }
  let l : M →ₗ[R] N := { j with map_smul' := hj }
  have hv : IsBaseChange P.carrier v := isBaseChange_val hρ rfl hassoc hcounit v fun _ => rfl
  have hl : IsBaseChange P.carrier l := isBaseChange_of_existsUnique l h
  have e : v ∘ₗ t = l := LinearMap.ext ht
  exact bijective_of_isBaseChange (isBaseChange_of_faithfullyFlat hv (by rwa [← e] at hl))

end Bijective

end Invariants

end Published5
