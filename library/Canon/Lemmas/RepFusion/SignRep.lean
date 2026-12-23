import Canon.CategoryTheory.Monoidal.Fusion.RepFiniteGroup

/-!
# The sign representation of the group with two elements

The group `ℤˣ = {1, -1}` acts on the line `k` by its sign.  Over an algebraically closed field
of characteristic zero this representation is irreducible and is not isomorphic to the trivial
representation; its character is the sign, and its braiding with itself is the identity.
-/

open CategoryTheory MonoidalCategory

namespace RepFusion

/-- The sign character of `ℤˣ`, as a representation on the line `k`: the unit `u` acts as the
multiplication by `u`. -/
def signHom (k : Type) [Field k] : Representation k ℤˣ k where
  toFun u := ((u : ℤ) : k) • LinearMap.id
  map_one' := by
    ext
    simp
  map_mul' u v := by
    ext
    simp [mul_comm]

/-- The sign representation of `ℤˣ = {1, -1}` on the line `k`. -/
noncomputable def signRep (k : Type) [Field k] : FDRep k ℤˣ :=
  FDRep.of (signHom k)

/-- An endomorphism of the sign representation is the multiplication by its value at `1`. -/
noncomputable def endSignRepEquiv (k : Type) [Field k] : (signRep k ⟶ signRep k) ≃ₗ[k] k where
  toFun f := f.hom.hom.hom (1 : k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := c • 𝟙 _
  left_inv f := by
    ext : 3
    exact mul_one (M := k) _
  right_inv c := mul_one c

/-- The sign representation is irreducible. -/
theorem simple_signRep (k : Type) [Field k] [IsAlgClosed k] [CharZero k] : Simple (signRep k) := by
  have : NeZero (Nat.card ℤˣ : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact (FDRep.simple_iff_end_is_rank_one _).mpr
    ((endSignRepEquiv k).finrank_eq.trans (Module.finrank_self k))

/-- The sign representation is not isomorphic to the trivial representation. -/
theorem not_nonempty_tensorUnit_iso_signRep (k : Type) [Field k] [CharZero k] :
    ¬ Nonempty (𝟙_ (FDRep k ℤˣ) ≅ signRep k) := by
  rintro ⟨e⟩
  have hcomm := e.hom.comm (-1 : ℤˣ)
  have h1 := congrArg (fun F => F.hom.hom (1 : k)) hcomm
  let x : k := e.hom.hom.hom.hom (1 : k)
  have h2' : x = (((-1 : ℤˣ) : ℤ) : k) • x := h1
  have h2 : x = -x := by
    simpa using h2'
  have h3 : x = 0 := by
    have : (2 : k) * x = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have h4 : endTensorUnitEquiv k ℤˣ (e.hom ≫ e.inv) = 0 := by
    have hx : e.hom.hom.hom.hom (1 : k) = (0 : signRep k) := h3
    show e.inv.hom.hom.hom (e.hom.hom.hom.hom (1 : k)) = 0
    rw [hx, map_zero]
  rw [e.hom_inv_id, endTensorUnitEquiv_id] at h4
  exact one_ne_zero h4

/-- The character of the sign representation is the sign. -/
theorem character_signRep (k : Type) [Field k] (u : ℤˣ) :
    (signRep k).character u = ((u : ℤ) : k) := by
  have h : (signRep k).character u =
      LinearMap.trace k k ((((u : ℤ) : k)) • (LinearMap.id : k →ₗ[k] k)) := rfl
  rw [h, map_smul, ← Module.End.one_eq_id, LinearMap.trace_one, Module.finrank_self]
  simp

/-- The character of the trivial representation is `1`. -/
theorem character_tensorUnit (k : Type) [Field k] (G : Type) [Group G] (g : G) :
    (𝟙_ (FDRep k G)).character g = 1 := by
  have h : (𝟙_ (FDRep k G)).character g = LinearMap.trace k k (1 : k →ₗ[k] k) := rfl
  rw [h, LinearMap.trace_one, Module.finrank_self]
  simp

/-- On the line `k ⊗ k` the exchange of the two factors is the identity. -/
theorem comm_line_apply (k : Type) [Field k] (t : TensorProduct k k k) :
    TensorProduct.comm k k k t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have key : ∀ a b : k, TensorProduct.tmul k a b =
        (a * b) • TensorProduct.tmul k (1 : k) (1 : k) := fun a b => by
      rw [← TensorProduct.smul_tmul_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rw [TensorProduct.comm_tmul, key y x, key x y, mul_comm]
  | add a b ha hb => rw [map_add, ha, hb]

/-- The braiding of the sign representation with itself is the identity. -/
theorem braiding_signRep (k : Type) [Field k] : (β_ (signRep k) (signRep k)).hom = 𝟙 _ := by
  ext v
  exact comm_line_apply k v

/-- For a morphism `ψ` from the trivial representation to `sign ⊗ sign`, bracketing
`(sign ⊗ sign) ⊗ sign` to the right after `ψ ⊗ id` is the same as `id ⊗ ψ` after the unit
isomorphisms `𝟙 ⊗ sign ≅ sign ≅ sign ⊗ 𝟙`: the braiding of the sign representation with itself
is trivial. -/
theorem whiskerRight_comp_associator_signRep (k : Type) [Field k]
    (ψ : 𝟙_ (FDRep k ℤˣ) ⟶ signRep k ⊗ signRep k) :
    (ψ ▷ signRep k) ≫ (α_ (signRep k) (signRep k) (signRep k)).hom =
      (λ_ (signRep k)).hom ≫ (ρ_ (signRep k)).inv ≫ (signRep k ◁ ψ) := by
  have h1 := BraidedCategory.braiding_naturality_left ψ (signRep k)
  have h2 := BraidedCategory.hexagon_reverse (signRep k) (signRep k) (signRep k)
  rw [braiding_signRep] at h2
  simp only [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id] at h2
  have h3 : (β_ (signRep k ⊗ signRep k) (signRep k)).hom =
      (α_ (signRep k) (signRep k) (signRep k)).hom :=
    (Iso.comp_inv_eq_id _).mp ((cancel_epi (α_ (signRep k) (signRep k) (signRep k)).inv).mp
      (h2.trans (Category.comp_id _).symm))
  rw [h3, braiding_tensorUnit_left, Category.assoc] at h1
  exact h1

end RepFusion
