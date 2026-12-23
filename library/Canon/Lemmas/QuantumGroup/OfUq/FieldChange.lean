/-
The change of the ground field of a quantum group followed by the comparison map to the h-adic
quantum group.
-/
import Canon.Lemmas.QuantumGroup.UhIntegral.FieldChange
import Canon.Lemmas.QuantumGroup.UqBar
import Canon.QuantumGroup.IntegralForm

/-!
# The comparison map after a change of the ground field

Let `σ : K₀ → Frac k⟦X⟧` be a homomorphism of fields that carries a unit `q₀` of `K₀` to the
image of `q = e^{t h}`.  The change of the ground field `U_{q₀}(𝔤)_{K₀} → U_q(𝔤)_{Frac k⟦X⟧}`
along `σ`, followed by the comparison map `UhB.ofUq` to the extension of scalars of `U_h(𝔤)`,
is a ring homomorphism that is semilinear over `σ`
(`QuantumGroup.UhB.ofUq_comp_fieldChange_smul`) and sends `E_i`, `F_i`, `K_i` and `K_i⁻¹` to
`1 ⊗ E_i`, `1 ⊗ F_i`, `1 ⊗ K_i` and `1 ⊗ K_i⁻¹`.

For a homomorphism of fields `σ : ℚ(q) → Frac k⟦X⟧` that carries `q` to the inverse `e^{-t h}`
of that image, `QuantumGroup.UhB.ofUqBar` is the bar involution of `U_q(𝔤)` followed by the
change of the ground field along `σ ∘ bar` and the comparison map: a ring homomorphism that is
semilinear over `σ` and sends `E_i`, `F_i`, `K_i` to `1 ⊗ E_i`, `1 ⊗ F_i`, `1 ⊗ K_i⁻¹`.
-/

namespace QuantumGroup

open PowerSeries TensorProduct

namespace UhB

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {K₀ : Type*} [Field K₀] {σ : K₀ →+* FractionRing k⟦X⟧} {q₀ : K₀ˣ}
  (hq : Units.map (σ : K₀ →* FractionRing k⟦X⟧) q₀ = qFrac k t) (ht : constantCoeff t ≠ 0)

/-- The change of the ground field along `σ` followed by the comparison map is semilinear over
`σ`. -/
theorem ofUq_comp_fieldChange_smul (c : K₀) (x : Uq K₀ q₀ (RootDatum.rootLattice C)) :
    (ofUq k C t ht).toRingHom.comp
        (Uq.fieldChange σ q₀ (qFrac k t) (RootDatum.rootLattice C) hq) (c • x) =
      σ c • (ofUq k C t ht).toRingHom.comp
        (Uq.fieldChange σ q₀ (qFrac k t) (RootDatum.rootLattice C) hq) x := by
  rw [RingHom.comp_apply, Uq.fieldChange_smul]
  exact map_smul (ofUq k C t ht) _ _

/-- The change of the ground field followed by the comparison map sends `E_i` to `1 ⊗ E_i`. -/
theorem ofUq_comp_fieldChange_E (i : I) :
    (ofUq k C t ht).toRingHom.comp
        (Uq.fieldChange σ q₀ (qFrac k t) (RootDatum.rootLattice C) hq) (Uq.E K₀ q₀ _ i) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] E k C t i := by
  rw [RingHom.comp_apply, Uq.fieldChange_E]
  exact ofUq_E ht i

/-- The change of the ground field followed by the comparison map sends `F_i` to `1 ⊗ F_i`. -/
theorem ofUq_comp_fieldChange_F (i : I) :
    (ofUq k C t ht).toRingHom.comp
        (Uq.fieldChange σ q₀ (qFrac k t) (RootDatum.rootLattice C) hq) (Uq.F K₀ q₀ _ i) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] F k C t i := by
  rw [RingHom.comp_apply, Uq.fieldChange_F]
  exact ofUq_F ht i

/-- The change of the ground field followed by the comparison map sends `K_i` to `1 ⊗ K_i`. -/
theorem ofUq_comp_fieldChange_K_single (i : I) :
    (ofUq k C t ht).toRingHom.comp
        (Uq.fieldChange σ q₀ (qFrac k t) (RootDatum.rootLattice C) hq)
        (Uq.K K₀ q₀ _ (Finsupp.single i 1)) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (K k C t i : UhB k C t) := by
  rw [RingHom.comp_apply, Uq.fieldChange_K]
  exact ofUq_K_single ht i

/-- The change of the ground field followed by the comparison map sends `K_i⁻¹` to
`1 ⊗ K_i⁻¹`. -/
theorem ofUq_comp_fieldChange_K_single_neg (i : I) :
    (ofUq k C t ht).toRingHom.comp
        (Uq.fieldChange σ q₀ (qFrac k t) (RootDatum.rootLattice C) hq)
        (Uq.K K₀ q₀ _ (Finsupp.single i (-1))) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [RingHom.comp_apply, Uq.fieldChange_K]
  exact ofUq_K_single_neg ht i

section Bar

variable {σ : RatFunc ℚ →+* FractionRing k⟦X⟧}
  (hσ : Units.map (σ : RatFunc ℚ →* FractionRing k⟦X⟧) (genericParameter ℚ) = (qFrac k t)⁻¹)
  (ht : constantCoeff t ≠ 0)

/-- The bar involution of `ℚ(q)` sends the generic parameter `q` to `q⁻¹`. -/
theorem map_ratFuncBar_genericParameter :
    Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) (genericParameter ℚ) =
      (genericParameter ℚ)⁻¹ :=
  Uq.units_map_ratFuncBar_indeterminate

include hσ in
/-- A homomorphism of fields `σ : ℚ(q) → Frac k⟦X⟧` that carries `q` to the inverse of the
image of `e^{t h}`, composed with the bar involution of `ℚ(q)`, carries `q` to that image. -/
theorem map_comp_ratFuncBar_genericParameter :
    Units.map ((σ.comp ratFuncBar : RatFunc ℚ →+* FractionRing k⟦X⟧) :
      RatFunc ℚ →* FractionRing k⟦X⟧) (genericParameter ℚ) = qFrac k t := by
  have h : Units.map ((σ.comp ratFuncBar : RatFunc ℚ →+* FractionRing k⟦X⟧) :
      RatFunc ℚ →* FractionRing k⟦X⟧) (genericParameter ℚ) =
      Units.map (σ : RatFunc ℚ →* FractionRing k⟦X⟧)
        (Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) (genericParameter ℚ)) := rfl
  rw [h, map_ratFuncBar_genericParameter, map_inv, hσ, inv_inv]

/-- The comparison map at the inverse parameter: for a homomorphism of fields
`σ : ℚ(q) → Frac k⟦X⟧` that carries `q` to the inverse `e^{-t h}` of the image of `e^{t h}`,
the bar involution of `U_q(𝔤)` over `ℚ(q)` followed by the change of the ground field along
`σ ∘ bar` and the comparison map to the extension of scalars of `U_h(𝔤)`. -/
noncomputable def ofUqBar :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C t :=
  ((ofUq k C t ht).toRingHom.comp
    (Uq.fieldChange (σ.comp ratFuncBar) (genericParameter ℚ) (qFrac k t)
      (RootDatum.rootLattice C) (map_comp_ratFuncBar_genericParameter hσ))).comp
    (Uq.barHom (RootDatum.rootLattice C) ratFuncBar map_ratFuncBar_genericParameter)

/-- The comparison map at the inverse parameter is semilinear over `σ`. -/
theorem ofUqBar_smul (c : RatFunc ℚ)
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    ofUqBar hσ ht (c • x) = σ c • ofUqBar (C := C) hσ ht x := by
  rw [ofUqBar, RingHom.comp_apply, Uq.barHom_smul, ofUq_comp_fieldChange_smul,
    RingHom.comp_apply σ ratFuncBar, ratFuncBar_ratFuncBar]
  rfl

/-- The comparison map at the inverse parameter sends `E_i` to `1 ⊗ E_i`. -/
theorem ofUqBar_E (i : I) :
    ofUqBar hσ ht (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] E k C t i := by
  rw [ofUqBar, RingHom.comp_apply, Uq.barHom_E]
  exact ofUq_comp_fieldChange_E _ ht i

/-- The comparison map at the inverse parameter sends `F_i` to `1 ⊗ F_i`. -/
theorem ofUqBar_F (i : I) :
    ofUqBar hσ ht (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] F k C t i := by
  rw [ofUqBar, RingHom.comp_apply, Uq.barHom_F]
  exact ofUq_comp_fieldChange_F _ ht i

/-- The comparison map at the inverse parameter sends `K_i` to `1 ⊗ K_i⁻¹`. -/
theorem ofUqBar_K_single (i : I) :
    ofUqBar hσ ht
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1)) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [ofUqBar, RingHom.comp_apply, Uq.barHom_K, ← Finsupp.single_neg]
  exact ofUq_comp_fieldChange_K_single_neg _ ht i

end Bar

end UhB

end QuantumGroup
