import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.MainEquivalence.Doubled.CharacterLines
import Canon.Lemmas.MainEquivalence.Doubled.OrbitWithLine
import Canon.Lemmas.MainEquivalence.Reducible.ScalarRepresentations

/-!
# The graph of a character as a stabiliser

The graph of a character `χ` of a group `G` is a subgroup of the product of `G` with the
multiplicative group.  It is the stabiliser of a point of a line, on which the product acts through
the character that divides the weight by `χ`.

## Main definitions

* `MainEquivalence.exteriorRepresentations`: exterior products of representations.
* `MainEquivalence.weightLine`: the representations of the multiplicative group on lines.

## Main results

* `MainEquivalence.exists_isOpenOrbit_graph`: the open orbit.
* `MainEquivalence.exists_graphLabels`: the line and its inverse as exterior products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra SatakeTheory.DerivedFoundations FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]

/-- **Exterior products of representations** of two groups. -/
abbrev exteriorRepresentations (k L T : Type u) [Field k] [CommRing L] [HopfAlgebra k L]
    [CommRing T] [HopfAlgebra k T] :
    FDComod.{u, u} k L × FDComod.{u, u} k T ⥤ FDComod.{u, u} k (L ⊗[k] T) :=
  (corestrict (includeLeftBialgHom k L T).toCoalgHom).prod
    (corestrict (includeRightBialgHom k L T).toCoalgHom) ⋙ MonoidalCategory.tensor _

/-- The representation of the multiplicative group on a line, with a weight. -/
abbrev weightLine (k : Type u) [Field k] (n : ℤ) : FDComod.{u, u} k (AddMonoidAlgebra k ℤ) :=
  characterObj (.single n 1) (AddMonoidAlgebra.isGroupLikeElem_single_one n)

/-- The inverse of a character. -/
theorem antipode_map_single (χ : AddMonoidAlgebra k ℤ →ₐc[k] L) (n : ℤ) :
    antipode k (χ (.single n 1)) = χ (.single (-n) 1) := by
  have h := (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) n).map χ
  refine left_inv_eq_right_inv h.antipode_mul_cancel ?_
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
  exact map_one χ

/-- Products of elements of the two factors. -/
theorem includeLeft_mul_includeRight {T : Type u} [CommRing T] [HopfAlgebra k T] (a : L) (b : T) :
    includeLeftBialgHom k L T a * includeRightBialgHom k L T b = a ⊗ₜ b := by
  change (a ⊗ₜ[k] (1 : T)) * ((1 : L) ⊗ₜ[k] b) = a ⊗ₜ b
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- **The graph of a character** is the stabiliser of a point of a line. -/
theorem exists_isOpenOrbit_graph (χ : AddMonoidAlgebra k ℤ →ₐc[k] L) :
    let y : L ⊗[k] AddMonoidAlgebra k ℤ := χ (.single (-1) 1) ⊗ₜ .single 1 1
    ∃ (π : L ⊗[k] AddMonoidAlgebra k ℤ →ₐc[k] L)
      (c : AffineCoaction k (L ⊗[k] AddMonoidAlgebra k ℤ) (MvPolynomial Unit k)),
      π.comp (includeLeftBialgHom k L (AddMonoidAlgebra k ℤ)) = BialgHom.id k L ∧
      π.comp (includeRightBialgHom k L (AddMonoidAlgebra k ℤ)) = χ ∧ IsGroupLikeElem k y ∧
      c.coact (.X ()) = antipode k y ⊗ₜ .X () ∧
      IsOpenOrbit c (MvPolynomial.aeval 1) π (Ideal.span {.X ()}) := by
  intro y
  have hℓ (n : ℤ) : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k)) :=
    AddMonoidAlgebra.isGroupLikeElem_single_one n
  let g : GroupLike k L := ⟨χ (.single (-1) 1), (hℓ (-1)).map χ⟩
  have hg : (g⁻¹ : GroupLike k L).val = χ (.single 1 1) :=
    (GroupLike.val_inv g).trans ((antipode_map_single χ (-1)).trans (by rw [neg_neg]))
  have hχ : (groupLikeHom g⁻¹ : AddMonoidAlgebra k ℤ →ₐ[k] L) = χ :=
    (AddMonoidAlgebra.lift k L ℤ).symm.injective (MonoidHom.ext_mint
      (((groupLikeHom_single g⁻¹ 1).trans (congrArg GroupLike.val (zpow_one _))).trans hg))
  have hy : IsGroupLikeElem k y := by
    have h := (g.2.map (includeLeftBialgHom k L (AddMonoidAlgebra k ℤ))).mul
      ((hℓ 1).map (includeRightBialgHom k L (AddMonoidAlgebra k ℤ)))
    rwa [includeLeft_mul_includeRight] at h
  obtain ⟨c, hc, hv⟩ := exists_isOpenOrbit_line (y := y) rfl hy (g := g) rfl
  refine ⟨graphHom (BialgHom.id k L) g, c, BialgHom.ext fun a => ?_, BialgHom.ext fun a => ?_, hy,
    hc, hv⟩
  · change a * groupLikeHom g⁻¹ 1 = a
    rw [map_one, mul_one]
  · change 1 * groupLikeHom g⁻¹ a = χ a
    rw [one_mul]
    exact DFunLike.congr_fun hχ a

/-- **The line of the graph of a character**, and its inverse, as exterior products. -/
theorem exists_graphLabels (χ : AddMonoidAlgebra k ℤ →ₐc[k] L) {U : FDComod.{u, u} k L}
    (hU : Nonempty (U ≅ (corestrict χ.toCoalgHom).obj (weightLine k (-1)))) :
    let K := exteriorRepresentations k L (AddMonoidAlgebra k ℤ)
    let J := (U, weightLine k 1)
    let y : L ⊗[k] AddMonoidAlgebra k ℤ := χ (.single (-1) 1) ⊗ₜ .single 1 1
    ∃ l, (∀ m : K.obj J, (K.obj J).coact m = m ⊗ₜ y) ∧ Module.finrank k (K.obj J) = 1 ∧
      (∀ m : K.obj l, (K.obj l).coact m = m ⊗ₜ antipode k y) ∧ Module.finrank k (K.obj l) = 1 ∧
      Nonempty (𝟙_ _ ≅ l ⊗ J) := by
  intro K J y
  obtain ⟨u⟩ := hU
  let l : FDComod.{u, u} k L × FDComod.{u, u} k (AddMonoidAlgebra k ℤ) :=
    ((corestrict χ.toCoalgHom).obj (weightLine k 1), weightLine k (-1))
  have hU := coact_of_iso u (coact_corestrict_of_coact χ fun _ => rfl)
  have hU₁ : Module.finrank k U = 1 := (finrank_eq_of_iso u).trans (Module.finrank_self k)
  have h₁ : (AddMonoidAlgebra.single (-1) 1 * .single 1 1 : AddMonoidAlgebra k ℤ) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
    rfl
  have h₂ : χ (.single 1 1) * χ (.single (-1) 1) = 1 := by
    rw [mul_comm, ← map_mul, h₁, map_one]
  have hy : antipode k y = χ (.single 1 1) ⊗ₜ .single (-1) 1 := by
    obtain ⟨-, -, -, -, hy, -⟩ := exists_isOpenOrbit_graph χ
    refine left_inv_eq_right_inv hy.antipode_mul_cancel ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_comm, h₂, mul_comm (AddMonoidAlgebra.single 1 1),
      h₁]
    rfl
  have hK {M : FDComod.{u, u} k L} {N : FDComod.{u, u} k (AddMonoidAlgebra k ℤ)} {a : L}
      {b : AddMonoidAlgebra k ℤ} (hM : ∀ m : M, M.coact m = m ⊗ₜ a)
      (hN : ∀ n : N, N.coact n = n ⊗ₜ b) (m : K.obj (M, N)) :
      (K.obj (M, N)).coact m = m ⊗ₜ (a ⊗ₜ b) :=
    (coact_tensor_of_coact (coact_corestrict_of_coact _ hM) (coact_corestrict_of_coact _ hN)
      m).trans (congrArg (m ⊗ₜ[k] ·) (includeLeft_mul_includeRight a b))
  have hf (M : FDComod.{u, u} k L) (N : FDComod.{u, u} k (AddMonoidAlgebra k ℤ))
      (hM : Module.finrank k M = 1) (hN : Module.finrank k N = 1) :
      Module.finrank k (K.obj (M, N)) = 1 :=
    (finrank_tensorObj ((corestrict _).obj M) ((corestrict _).obj N)).trans
      ((congrArg₂ (· * ·) hM hN).trans (one_mul 1))
  refine ⟨l, hK hU fun _ => rfl, hf _ _ hU₁ (Module.finrank_self k), fun m => (hK (M := l.1)
    (N := l.2) (coact_corestrict_of_coact χ fun _ => rfl) (fun _ => rfl) m).trans
      (congrArg (m ⊗ₜ[k] ·) hy.symm), hf _ _ (Module.finrank_self k) (Module.finrank_self k), ?_⟩
  obtain ⟨a⟩ : Nonempty (𝟙_ (FDComod.{u, u} k L) ≅ l.1 ⊗ U) :=
    nonempty_iso_of_coact finrank_tensorUnit ((finrank_tensorObj _ _).trans
      ((congrArg₂ (· * ·) (Module.finrank_self k) hU₁).trans (one_mul 1))) (fun _ => rfl) fun m =>
        (coact_tensor_of_coact (coact_corestrict_of_coact χ fun _ => rfl) hU m).trans
          (congrArg (m ⊗ₜ[k] ·) h₂)
  obtain ⟨b⟩ : Nonempty (𝟙_ (FDComod.{u, u} k (AddMonoidAlgebra k ℤ)) ≅ l.2 ⊗ weightLine k 1) :=
    nonempty_iso_of_coact finrank_tensorUnit ((finrank_tensorObj _ _).trans
      ((congrArg₂ (· * ·) (Module.finrank_self k) (Module.finrank_self k)).trans (one_mul 1)))
        (fun _ => rfl) fun m => (coact_tensor_of_coact (fun _ => rfl) (fun _ => rfl) m).trans
          (congrArg (m ⊗ₜ[k] ·) h₁)
  exact ⟨Iso.prod a b⟩

end MainEquivalence

end
