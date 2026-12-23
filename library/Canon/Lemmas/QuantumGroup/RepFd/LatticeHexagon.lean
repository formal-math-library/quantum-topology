/-
The hexagon identities for the restriction of the braiding of a quantum group to lattices.
-/
import Canon.Lemmas.QuantumGroup.RepFd.Hexagon
import Canon.Lemmas.QuantumGroup.RepFd.Lattice

/-!
# The hexagon identities on lattices

Let `L` be a field over a commutative ring `k`.  A *lattice braiding* of two `k`-modules `X`,
`Z` with `k`-linear maps `j : X → X_L`, `j' : Z → Z_L` to weight modules of the quantum group
over `L` is a `k`-linear map `c : X ⊗ Z → Z ⊗ X` that extends to the braiding of `X_L` and
`Z_L`: `(j' ⊗ j) (c t) = c_L ((j ⊗ j') t)`.  This file shows that lattice braidings

* can be transported along a comparison map `M_L → X_L` in either factor
  (`Uq.latticeTensor_braidOp_of_map_left`, `Uq.latticeTensor_braidOp_of_map_right`), which is
  how the generic fibre of a tensor product is replaced by the tensor product of the generic
  fibres;
* satisfy the two hexagon identities (`Uq.lattice_braid_tensor_left`,
  `Uq.lattice_braid_tensor_right`) as soon as the map from the triple tensor product of the
  lattices to that of the modules over `L` is injective.
-/

open scoped TensorProduct

namespace QuantumGroup

section tensor

variable {k : Type*} [CommRing k] (L : Type*) [CommRing L] [Algebra k L] {X V W XL VL WL : Type*}
  [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup XL] [Module k XL] [Module L XL] [IsScalarTower k L XL] [AddCommGroup VL]
  [Module k VL] [Module L VL] [IsScalarTower k L VL] [AddCommGroup WL] [Module k WL]
  [Module L WL] [IsScalarTower k L WL]

/-- The maps `latticeTensor` commute with the inverses of the associativity isomorphisms. -/
theorem assoc_symm_latticeTensor (jX : X →ₗ[k] XL) (jV : V →ₗ[k] VL) (jW : W →ₗ[k] WL)
    (t : X ⊗[k] (V ⊗[k] W)) :
    (TensorProduct.assoc L XL VL WL).symm (latticeTensor L jX (latticeTensor L jV jW) t) =
      latticeTensor L (latticeTensor L jX jV) jW ((TensorProduct.assoc k X V W).symm t) := by
  rw [LinearEquiv.symm_apply_eq, assoc_latticeTensor, LinearEquiv.apply_symm_apply]

end tensor

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [DecidableEq Λ] {G : ReductiveDatum I Λ} {k : Type*} [CommRing k]
  {L : Type*} [Field L] [Algebra k L] {qL : Lˣ} {χL : Λ → Λ → Lˣ}

section transport

variable {M Z ML ZL NL : Type*} [AddCommGroup M] [Module k M] [AddCommGroup Z] [Module k Z]
  [AddCommGroup ML] [Module k ML] [Module L ML] [IsScalarTower k L ML] [AddCommGroup ZL]
  [Module k ZL] [Module L ZL] [IsScalarTower k L ZL] [AddCommGroup NL] [Module k NL]
  [Module L NL] [IsScalarTower k L NL]
  {τ : Uq L qL G.latticeDatum →ₐ[L] Module.End L ML}
  {ρN : Uq L qL G.latticeDatum →ₐ[L] Module.End L NL}
  {ρZ : Uq L qL G.latticeDatum →ₐ[L] Module.End L ZL} {wM : Λ → Submodule L ML}
  {wN : Λ → Submodule L NL} {wZ : Λ → Submodule L ZL} {jM : M →ₗ[k] ML} {jZ : Z →ₗ[k] ZL}
  {jN : M →ₗ[k] NL}

/-- **Transport of a lattice braiding in the first factor.**  Let `d : M_L → N_L` be a linear
map of graded modules of the quantum group over `L` that commutes with the `E_i`, preserves the
degree and carries a lattice map `j : M → M_L` to `j' : M → N_L`.  A linear map
`c : M ⊗ Z → Z ⊗ M` that extends to the braiding of `M_L` and `Z_L` also extends to the braiding
of `N_L` and `Z_L`. -/
theorem latticeTensor_braidOp_of_map_left [FiniteDimensional L ML] [FiniteDimensional L NL]
    (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1) (hM : DirectSum.IsInternal wM)
    (hZ : DirectSum.IsInternal wZ) (hN : DirectSum.IsInternal wN) (d : ML →ₗ[L] NL)
    (hd : ∀ m, d (jM m) = jN m)
    (hdE : ∀ i, d ∘ₗ τ (E L qL G.latticeDatum i) = ρN (E L qL G.latticeDatum i) ∘ₗ d)
    (hdw : ∀ x, ∀ v ∈ wM x, d v ∈ wN x) {c : M ⊗[k] Z →ₗ[k] Z ⊗[k] M}
    (hc : ∀ t, latticeTensor L jZ jM (c t) = braidOp χL τ ρZ hM hZ (latticeTensor L jM jZ t))
    (t : M ⊗[k] Z) :
    latticeTensor L jZ jN (c t) = braidOp χL ρN ρZ hN hZ (latticeTensor L jN jZ t) := by
  have h1 := map_latticeTensor (L := L) jZ jM (jV' := jZ) (jW' := jN) (f := LinearMap.id)
    (g := LinearMap.id) (fL := LinearMap.id) (gL := d) (fun _ => rfl) hd (c t)
  have h2 := map_latticeTensor (L := L) jM jZ (jV' := jN) (jW' := jZ) (f := LinearMap.id)
    (g := LinearMap.id) (fL := d) (gL := LinearMap.id) hd (fun _ => rfl) t
  have h3 := LinearMap.congr_fun (map_comp_braidOp (χ := χL) (σ := ρZ) (σ' := ρZ) hq hM hZ hN hZ
    d LinearMap.id hdE (fun i => rfl) hdw (fun y w hw => hw)) (latticeTensor L jM jZ t)
  rw [TensorProduct.map_id, LinearMap.id_apply] at h1 h2
  rw [← h1, hc, ← h2]
  exact h3

/-- **Transport of a lattice braiding in the second factor.**  Let `d : M_L → N_L` be a linear
map of graded modules of the quantum group over `L` that commutes with the `F_i`, preserves the
degree and carries a lattice map `j : M → M_L` to `j' : M → N_L`.  A linear map
`c : Z ⊗ M → M ⊗ Z` that extends to the braiding of `Z_L` and `M_L` also extends to the braiding
of `Z_L` and `N_L`. -/
theorem latticeTensor_braidOp_of_map_right [FiniteDimensional L ZL]
    (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1) (hM : DirectSum.IsInternal wM)
    (hZ : DirectSum.IsInternal wZ) (hN : DirectSum.IsInternal wN) (d : ML →ₗ[L] NL)
    (hd : ∀ m, d (jM m) = jN m)
    (hdF : ∀ i, d ∘ₗ τ (F L qL G.latticeDatum i) = ρN (F L qL G.latticeDatum i) ∘ₗ d)
    (hdw : ∀ x, ∀ v ∈ wM x, d v ∈ wN x) {c : Z ⊗[k] M →ₗ[k] M ⊗[k] Z}
    (hc : ∀ t, latticeTensor L jM jZ (c t) = braidOp χL ρZ τ hZ hM (latticeTensor L jZ jM t))
    (t : Z ⊗[k] M) :
    latticeTensor L jN jZ (c t) = braidOp χL ρZ ρN hZ hN (latticeTensor L jZ jN t) := by
  have h1 := map_latticeTensor (L := L) jM jZ (jV' := jN) (jW' := jZ) (f := LinearMap.id)
    (g := LinearMap.id) (fL := d) (gL := LinearMap.id) hd (fun _ => rfl) (c t)
  have h2 := map_latticeTensor (L := L) jZ jM (jV' := jZ) (jW' := jN) (f := LinearMap.id)
    (g := LinearMap.id) (fL := LinearMap.id) (gL := d) (fun _ => rfl) hd t
  have h3 := LinearMap.congr_fun (map_comp_braidOp (χ := χL) (ρ := ρZ) (ρ' := ρZ) hq hZ hM hZ hN
    LinearMap.id d (fun i => rfl) hdF (fun y w hw => hw) hdw) (latticeTensor L jZ jM t)
  rw [TensorProduct.map_id, LinearMap.id_apply] at h1 h2
  rw [← h1, hc, ← h2]
  exact h3

end transport

section hexagon

variable {X Y Z XL YL ZL : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup XL] [Module k XL] [Module L XL]
  [IsScalarTower k L XL] [AddCommGroup YL] [Module k YL] [Module L YL] [IsScalarTower k L YL]
  [AddCommGroup ZL] [Module k ZL] [Module L ZL] [IsScalarTower k L ZL]
  {ρX : Uq L qL G.latticeDatum →ₐ[L] Module.End L XL}
  {ρY : Uq L qL G.latticeDatum →ₐ[L] Module.End L YL}
  {ρZ : Uq L qL G.latticeDatum →ₐ[L] Module.End L ZL} {wX : Λ → Submodule L XL}
  {wY : Λ → Submodule L YL} {wZ : Λ → Submodule L ZL} {jX : X →ₗ[k] XL} {jY : Y →ₗ[k] YL}
  {jZ : Z →ₗ[k] ZL}

/-- **The hexagon identity for lattice braidings, tensor product in the first factor.**  Let
`c_(X,Z)`, `c_(Y,Z)` and `c_(X ⊗ Y,Z)` be linear maps between tensor products of lattices that
extend to the braidings of the weight modules `X_L`, `Y_L`, `Z_L` over `L`.  If the map from
`(Z ⊗ X) ⊗ Y` to `(Z_L ⊗ X_L) ⊗ Y_L` is injective, then
`c_(X ⊗ Y,Z) = (c_(X,Z) ⊗ 1) (1 ⊗ c_(Y,Z))` up to associativity isomorphisms. -/
theorem lattice_braid_tensor_left [FiniteDimensional L XL] [FiniteDimensional L YL]
    (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1) (hχ : IsBraidingForm G qL χL) (hX : IsWeightRep ρX wX)
    (hY : IsWeightRep ρY wY) (hZ : IsWeightRep ρZ wZ) {wXY : Λ → Submodule L (XL ⊗[L] YL)}
    (hXY : DirectSum.IsInternal wXY)
    (hmem : ∀ a b, ∀ x ∈ wX a, ∀ y ∈ wY b, x ⊗ₜ[L] y ∈ wXY (a + b))
    {cXZ : X ⊗[k] Z →ₗ[k] Z ⊗[k] X} {cYZ : Y ⊗[k] Z →ₗ[k] Z ⊗[k] Y}
    {cXYZ : (X ⊗[k] Y) ⊗[k] Z →ₗ[k] Z ⊗[k] (X ⊗[k] Y)}
    (hcXZ : ∀ t, latticeTensor L jZ jX (cXZ t) =
      braidOp χL ρX ρZ hX.isInternal hZ.isInternal (latticeTensor L jX jZ t))
    (hcYZ : ∀ t, latticeTensor L jZ jY (cYZ t) =
      braidOp χL ρY ρZ hY.isInternal hZ.isInternal (latticeTensor L jY jZ t))
    (hcXYZ : ∀ t, latticeTensor L jZ (latticeTensor L jX jY) (cXYZ t) =
      braidOp χL (tensorRep ρX ρY) ρZ hXY hZ.isInternal
        (latticeTensor L (latticeTensor L jX jY) jZ t))
    (hinj : Function.Injective (latticeTensor L (latticeTensor L jZ jX) jY))
    (t : (X ⊗[k] Y) ⊗[k] Z) :
    (TensorProduct.assoc k Z X Y).symm (cXYZ t) =
      TensorProduct.map cXZ LinearMap.id ((TensorProduct.assoc k X Z Y).symm
        (TensorProduct.map LinearMap.id cYZ (TensorProduct.assoc k X Y Z t))) := by
  refine hinj ?_
  have hex := LinearMap.congr_fun (braidOp_tensor_left hq hχ hX hY hZ hXY hmem)
    (latticeTensor L (latticeTensor L jX jY) jZ t)
  have h1 := map_latticeTensor (L := L) (latticeTensor L jX jZ) jY
    (jV' := latticeTensor L jZ jX) (jW' := jY) (f := cXZ) (g := LinearMap.id)
    (fL := braidOp χL ρX ρZ hX.isInternal hZ.isInternal) (gL := LinearMap.id)
    (fun v => (hcXZ v).symm) (fun _ => rfl)
    ((TensorProduct.assoc k X Z Y).symm
      (TensorProduct.map LinearMap.id cYZ (TensorProduct.assoc k X Y Z t)))
  have h2 := map_latticeTensor (L := L) jX (latticeTensor L jY jZ) (jV' := jX)
    (jW' := latticeTensor L jZ jY) (f := LinearMap.id) (g := cYZ) (fL := LinearMap.id)
    (gL := braidOp χL ρY ρZ hY.isInternal hZ.isInternal) (fun _ => rfl)
    (fun w => (hcYZ w).symm) (TensorProduct.assoc k X Y Z t)
  rw [← assoc_symm_latticeTensor, hcXYZ, ← h1, ← assoc_symm_latticeTensor, ← h2,
    ← assoc_latticeTensor]
  exact hex

/-- **The hexagon identity for lattice braidings, tensor product in the second factor.**  Let
`c_(X,Y)`, `c_(X,Z)` and `c_(X,Y ⊗ Z)` be linear maps between tensor products of lattices that
extend to the braidings of the weight modules `X_L`, `Y_L`, `Z_L` over `L`.  If the map from
`Y ⊗ (Z ⊗ X)` to `Y_L ⊗ (Z_L ⊗ X_L)` is injective, then
`c_(X,Y ⊗ Z) = (1 ⊗ c_(X,Z)) (c_(X,Y) ⊗ 1)` up to associativity isomorphisms. -/
theorem lattice_braid_tensor_right [FiniteDimensional L XL]
    (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1) (hχ : IsBraidingForm G qL χL) (hX : IsWeightRep ρX wX)
    (hY : IsWeightRep ρY wY) (hZ : IsWeightRep ρZ wZ) {wYZ : Λ → Submodule L (YL ⊗[L] ZL)}
    (hYZ : DirectSum.IsInternal wYZ)
    (hmem : ∀ b c, ∀ y ∈ wY b, ∀ z ∈ wZ c, y ⊗ₜ[L] z ∈ wYZ (b + c))
    {cXY : X ⊗[k] Y →ₗ[k] Y ⊗[k] X} {cXZ : X ⊗[k] Z →ₗ[k] Z ⊗[k] X}
    {cXYZ : X ⊗[k] (Y ⊗[k] Z) →ₗ[k] (Y ⊗[k] Z) ⊗[k] X}
    (hcXY : ∀ t, latticeTensor L jY jX (cXY t) =
      braidOp χL ρX ρY hX.isInternal hY.isInternal (latticeTensor L jX jY t))
    (hcXZ : ∀ t, latticeTensor L jZ jX (cXZ t) =
      braidOp χL ρX ρZ hX.isInternal hZ.isInternal (latticeTensor L jX jZ t))
    (hcXYZ : ∀ t, latticeTensor L (latticeTensor L jY jZ) jX (cXYZ t) =
      braidOp χL ρX (tensorRep ρY ρZ) hX.isInternal hYZ
        (latticeTensor L jX (latticeTensor L jY jZ) t))
    (hinj : Function.Injective (latticeTensor L jY (latticeTensor L jZ jX)))
    (t : (X ⊗[k] Y) ⊗[k] Z) :
    TensorProduct.assoc k Y Z X (cXYZ (TensorProduct.assoc k X Y Z t)) =
      TensorProduct.map LinearMap.id cXZ (TensorProduct.assoc k Y X Z
        (TensorProduct.map cXY LinearMap.id t)) := by
  refine hinj ?_
  have hex := LinearMap.congr_fun (braidOp_tensor_right hq hχ hX hY hZ hYZ hmem)
    (latticeTensor L (latticeTensor L jX jY) jZ t)
  have h1 := map_latticeTensor (L := L) jY (latticeTensor L jX jZ) (jV' := jY)
    (jW' := latticeTensor L jZ jX) (f := LinearMap.id) (g := cXZ) (fL := LinearMap.id)
    (gL := braidOp χL ρX ρZ hX.isInternal hZ.isInternal) (fun _ => rfl)
    (fun v => (hcXZ v).symm)
    (TensorProduct.assoc k Y X Z (TensorProduct.map cXY LinearMap.id t))
  have h2 := map_latticeTensor (L := L) (latticeTensor L jX jY) jZ
    (jV' := latticeTensor L jY jX) (jW' := jZ) (f := cXY) (g := LinearMap.id)
    (fL := braidOp χL ρX ρY hX.isInternal hY.isInternal) (gL := LinearMap.id)
    (fun v => (hcXY v).symm) (fun _ => rfl) t
  rw [← assoc_latticeTensor, hcXYZ, ← assoc_latticeTensor, ← h1, ← assoc_latticeTensor, ← h2]
  exact hex

end hexagon

end Uq

end QuantumGroup
