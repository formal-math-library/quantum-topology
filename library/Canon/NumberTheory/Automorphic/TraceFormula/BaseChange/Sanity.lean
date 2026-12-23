import Canon.NumberTheory.Automorphic.TraceFormula.BaseChange

noncomputable section

open MeasureTheory LGroup TraceFormula

namespace BaseChangeSanity

/-- `Multiplicative (ZMod 3)`. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

/-- `Multiplicative ℤ`. -/
abbrev Zm : Type := Multiplicative ℤ

/-- `Multiplicative (ZMod 2)`. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

instance (priority := high) : MeasurableSpace C3 := ⊤

instance (s : Setoid C3) : MeasurableSingletonClass (Quotient s) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Inversion on `C3`. -/
def invAut : MulAut C3 := MulEquiv.inv C3

/-- `Zm` acting on `C3` by `n ↦ invAut^n`. -/
def ρinv : Zm →* MulAut C3 := zpowersHom (MulAut C3) invAut

/-- `n ↦ 2n` on `Zm`. -/
def e2 : Zm →* Zm := zpowersHom Zm (Multiplicative.ofAdd 2)

/-- The generator of `C3`. -/
def g3 : C3 := Multiplicative.ofAdd 1

/-- `τ ↦ τ mod 3`, `Zm → C3`. -/
def gmod : Zm → C3 := fun τ => Multiplicative.ofAdd ((Multiplicative.toAdd τ : ℤ) : ZMod 3)

/-- The indicator `1_{g3}` on `C3`. -/
def ind3 : C3 → ℂ := fun x => if x = g3 then 1 else 0

/-- `a2(1) = 4`, `a2(ofAdd 1) = 2` on `C2`. -/
def a2 : C2 → ℂ := fun ξ => if ξ = 1 then 4 else 2

/-- The 3-cycle `(0 1 2)` of `S₃`. -/
def c3 : S3 := finRotate 3

/-- The inner twist `Int((0 1))` of `S₃`. -/
def ψ3 : S3 ≃* S3 := MulAut.conj (Equiv.swap 0 1)

theorem ρinv_ofAdd_one : ρinv (Multiplicative.ofAdd 1) = invAut := by
  simp only [ρinv, zpowersHom_apply, toAdd_ofAdd, zpow_one]

theorem univ_C2 : (Finset.univ : Finset C2) = {1, Multiplicative.ofAdd 1} := by decide

/-- `ι_e` is the identity on `Ĝ`: `ι_e(g3) = g3`. -/
theorem localEmbedding_inl :
    localEmbedding ρinv e2 (SemidirectProduct.inl g3) = SemidirectProduct.inl g3 := by
  rw [localEmbedding, SemidirectProduct.map_inl, MonoidHom.id_apply]

/-- `ι_e` lies over `e`: `ι_e(ofAdd 1) = ofAdd 2` on the Galois factor. -/
theorem localEmbedding_inr :
    localEmbedding ρinv e2 (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
      SemidirectProduct.inr (Multiplicative.ofAdd 2) := by
  rw [localEmbedding, SemidirectProduct.map_inr]
  simp only [e2, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- Agreement with `SemidirectProduct.map (id, e)` on the example. -/
theorem localEmbedding_eq_map :
    localEmbedding ρinv e2 =
      SemidirectProduct.map (MonoidHom.id C3) e2 fun _ => MonoidHom.ext fun _ => rfl := rfl

/-- `Int(ofAdd 1) ∘ ι_e` is in the class, and it is not `ι_e` (it inverts `Ĝ`). -/
theorem conj_mem_localEmbeddingClass :
    (MulAut.conj (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))).toMonoidHom.comp
        (localEmbedding ρinv e2) ∈ localEmbeddingClass ρinv e2 ∧
      (MulAut.conj (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))).toMonoidHom.comp
        (localEmbedding ρinv e2) ≠ localEmbedding ρinv e2 := by
  refine ⟨⟨_, rfl⟩, fun h => ?_⟩
  have h1 := congrArg (fun φ : C3 ⋊[ρinv.comp e2] Zm →* C3 ⋊[ρinv] Zm =>
    (φ (SemidirectProduct.inl g3)).left) h
  simp only [MonoidHom.comp_apply, localEmbedding_inl, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.left_inr, SemidirectProduct.right_inr, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, SemidirectProduct.mul_right, ρinv_ofAdd_one, map_one,
    inv_one, one_mul, mul_one] at h1
  exact absurd h1 (by decide)

/-- Agreement with `Set.range` of the `Γ`-conjugates on the example. -/
theorem localEmbeddingClass_eq_range :
    localEmbeddingClass ρinv e2 = Set.range fun γ : Zm =>
      (MulAut.conj (SemidirectProduct.inr γ)).toMonoidHom.comp (localEmbedding ρinv e2) := rfl

/-- For trivial `Γ` and `Ĝ = S₃` the class is the single embedding `ι_e` (no `Ĝ`-conjugates). -/
theorem localEmbeddingClass_unit :
    localEmbeddingClass (1 : Unit →* MulAut S3) (1 : Unit →* Unit) = {localEmbedding 1 1} := by
  have key : ∀ γ : Unit, (MulAut.conj (SemidirectProduct.inr γ)).toMonoidHom.comp
      (localEmbedding (1 : Unit →* MulAut S3) (1 : Unit →* Unit)) = localEmbedding 1 1 :=
    fun γ => MonoidHom.ext fun x => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, show γ = 1 from rfl, map_one,
        MulAut.one_apply]
  ext φ
  exact ⟨fun ⟨γ, h⟩ => h.symm.trans (key γ), fun h => ⟨(), (key ()).trans h.symm⟩⟩

/-- For `Γ_E = Γ` the constant function `g3` is not in `Ĝ`: `g(σ) = g3 ≠ σ(g3) = g3⁻¹`. -/
theorem const_not_mem_inducedDual_top : (fun _ => g3) ∉ inducedDual ρinv (⊤ : Subgroup Zm) := by
  intro h
  have h1 : g3 = invAut g3 := by
    simpa only [ρinv_ofAdd_one] using h (Multiplicative.ofAdd 1) (Subgroup.mem_top _) 1
  exact absurd h1 (by decide)

/-- For `Γ_E = 1` every function is in `Ĝ = Ĝ'^Γ`, e.g. `τ ↦ τ mod 3`. -/
theorem gmod_mem_inducedDual_bot : gmod ∈ inducedDual ρinv (⊥ : Subgroup Zm) :=
  fun σ hσ τ => by rw [Subgroup.mem_bot.mp hσ, one_mul, map_one, MulAut.one_apply]

/-- `(τ₁g)(τ) = g(ττ₁)`: `(ofAdd 1 · gmod)(1) = gmod(ofAdd 1) = g3`. -/
theorem inducedAction_apply_one :
    (inducedAction ρinv ⊥ (Multiplicative.ofAdd 1) ⟨gmod, gmod_mem_inducedDual_bot⟩).1 1 = g3 := by
  show gmod (1 * Multiplicative.ofAdd 1) = g3
  simp only [gmod, one_mul, toAdd_ofAdd, Int.cast_one]
  rfl

/-- Right, not left, translation: for `Γ = S₃` (trivial `ρ`, `Γ_E = 1`) and `g = id`,
`((0 1) · g)(c3) = c3 · (0 1)`, which differs from the left translate `(0 1) · c3`. -/
theorem inducedAction_right_translation :
    (inducedAction (1 : S3 →* MulAut S3) ⊥ (Equiv.swap 0 1)
        ⟨id, fun σ hσ τ => by rw [Subgroup.mem_bot.mp hσ, one_mul, map_one, MulAut.one_apply]⟩).1
        c3 = c3 * Equiv.swap 0 1 ∧ c3 * Equiv.swap 0 1 ≠ Equiv.swap 0 1 * c3 :=
  ⟨rfl, by decide⟩

/-- `ρ(g3)` is `τ ↦ τ g3`: at `τ = ofAdd 1` it is `g3⁻¹ ≠ g3`. -/
theorem baseChangeHom_inl :
    (baseChangeHom ρinv ⊥ (SemidirectProduct.inl g3)).left.1 (Multiplicative.ofAdd 1) = g3⁻¹ ∧
      g3⁻¹ ≠ g3 := by
  refine ⟨?_, by decide⟩
  show ρinv (Multiplicative.ofAdd 1) g3 = g3⁻¹
  rw [ρinv_ofAdd_one]
  rfl

/-- For `E = F` (`Γ_E = Γ`) the base change map `ᴸG' → ᴸG` is bijective: evaluation at `1`
inverts it on `Ĝ`. -/
theorem baseChangeHom_top_bijective {Ghat Γ : Type*} [Group Ghat] [Group Γ]
    (ρ : Γ →* MulAut Ghat) : Function.Bijective (baseChangeHom ρ ⊤) := by
  constructor
  · intro x y h
    have hl : ρ 1 x.left = ρ 1 y.left := congrArg (fun z => z.left.1 1) h
    have hr : x.right = y.right :=
      congrArg (fun z : inducedDual ρ ⊤ ⋊[inducedAction ρ ⊤] Γ => z.right) h
    rw [map_one] at hl
    exact SemidirectProduct.ext hl hr
  · rintro ⟨g, w⟩
    refine ⟨⟨g.1 1, w⟩, SemidirectProduct.ext (Subtype.ext (funext fun τ => ?_)) rfl⟩
    show ρ τ (g.1 1) = g.1 τ
    rw [← g.2 τ (Subgroup.mem_top τ) 1, mul_one]

/-- The diagonal `g ↦ (τ ↦ τ g)`, `C3 → Ĝ`, for `Γ_E = 1`. -/
def diag3 : C3 →* inducedDual ρinv (⊥ : Subgroup Zm) where
  toFun g := ⟨fun τ => ρinv τ g, fun σ _ τ =>
    show ρinv (σ * τ) g = ρinv σ (ρinv τ g) by rw [map_mul, MulAut.mul_apply]⟩
  map_one' := Subtype.ext <| funext fun τ => show ρinv τ 1 = 1 from map_one _
  map_mul' g h := Subtype.ext <| funext fun τ => show ρinv τ (g * h) = _ from map_mul _ g h

/-- Agreement with `SemidirectProduct.map (diag, id)` on the example. -/
theorem baseChangeHom_eq_map :
    baseChangeHom ρinv ⊥ = SemidirectProduct.map (φ₁ := ρinv) (φ₂ := inducedAction ρinv ⊥) diag3
      (MonoidHom.id Zm) fun w =>
      MonoidHom.ext fun g => Subtype.ext <| funext fun τ =>
        show ρinv τ (ρinv w g) = ρinv (τ * w) g by rw [map_mul, MulAut.mul_apply] := rfl

/-- `θ` = inversion, `γ = 1`, `dx = δ_{[g3]}`: `O_{θγ}(1_{g3}) = 1_{g3}(g3⁻¹ g3⁻¹) = 1`. -/
theorem twistedOrbitalIntegral_inv :
    twistedOrbitalIntegral invAut 1 (Measure.dirac (Quotient.mk _ g3)) ind3 = 1 := by
  rw [twistedOrbitalIntegral, integral_dirac]
  show ind3 (g3⁻¹ * 1 * g3⁻¹) = 1
  simp only [ind3]
  rw [if_pos (by decide)]

/-- Untwisted (`θ = 1`), same data: `O_γ(1_{g3}) = 1_{g3}(g3⁻¹ g3) = 0`. -/
theorem twistedOrbitalIntegral_one :
    twistedOrbitalIntegral 1 1 (Measure.dirac (Quotient.mk _ g3)) ind3 = 0 := by
  rw [twistedOrbitalIntegral, integral_dirac]
  show ind3 (g3⁻¹ * 1 * g3) = 0
  simp only [ind3]
  rw [if_neg (by decide)]

/-- `π^θ = (1 2) π` on `Fin 3`, `m = (2, 5, 7)`, all twisted traces `1`: only `π = 0` is
`θ`-stable, and the spectral side is `m(0) = 2`. -/
theorem twistedSpectralSide_swap :
    twistedSpectralSide (Equiv.swap (1 : Fin 3) 2) ![2, 5, 7] (fun _ _ => (1 : ℂ)) () = 2 := by
  have h0 : (0 : Fin 3) ∈ Function.fixedPoints (Equiv.swap (1 : Fin 3) 2) := by
    show Equiv.swap (1 : Fin 3) 2 0 = 0; decide
  have h1 : (1 : Fin 3) ∉ Function.fixedPoints (Equiv.swap (1 : Fin 3) 2) := by
    show ¬ Equiv.swap (1 : Fin 3) 2 1 = 1; decide
  have h2 : (2 : Fin 3) ∉ Function.fixedPoints (Equiv.swap (1 : Fin 3) 2) := by
    show ¬ Equiv.swap (1 : Fin 3) 2 2 = 2; decide
  rw [twistedSpectralSide, tsum_eq_single ⟨0, h0⟩]
  · norm_num
  · rintro ⟨x, hx⟩ hne
    fin_cases x
    · exact absurd rfl hne
    · exact absurd hx h1
    · exact absurd hx h2

/-- No `θ`-stable representation (`π^θ = (0 1) π` on `Fin 2`): the spectral side is `0`. -/
theorem twistedSpectralSide_empty :
    twistedSpectralSide (Equiv.swap (0 : Fin 2) 1) ![2, 5] (fun _ _ => (1 : ℂ)) () = 0 := by
  have : IsEmpty (Function.fixedPoints (Equiv.swap (0 : Fin 2) 1)) :=
    ⟨fun ⟨x, hx⟩ => by
      have hx' : Equiv.swap (0 : Fin 2) 1 x = x := hx
      fin_cases x <;> simp at hx'⟩
  rw [twistedSpectralSide, tsum_empty]

/-- `R = {1}`, `vol = 2`, data of `twistedOrbitalIntegral_inv`: the geometric side is `2 · 1`. -/
theorem twistedGeometricSide_test :
    twistedGeometricSide invAut {1} (fun _ => 2) (fun _ => Measure.dirac (Quotient.mk _ g3))
      ind3 = 2 := by
  rw [twistedGeometricSide, tsum_eq_single ⟨1, rfl⟩]
  · rw [twistedOrbitalIntegral_inv]
    norm_num
  · rintro ⟨x, hx⟩ hne
    exact absurd (Subtype.ext (Set.mem_singleton_iff.mp hx)) hne

/-- `R = ∅`: the geometric side is `0`. -/
theorem twistedGeometricSide_empty :
    twistedGeometricSide invAut ∅ (fun _ => 2) (fun _ => Measure.dirac (Quotient.mk _ g3))
      ind3 = 0 := by
  rw [twistedGeometricSide, tsum_empty]

theorem ofAdd_one_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide

/-- `Ξ = C2` twisting `Π(M') = C2`, `a^{M'} = (4, 2)`: `a^{M,E}(1) = (4 + 2)/2 = 3`. -/
theorem endoscopicSpectralCoefficient_test : endoscopicSpectralCoefficient C2 a2 1 = 3 := by
  rw [endoscopicSpectralCoefficient, Fintype.expect_eq_sum_div_card, univ_C2,
    Finset.sum_pair ofAdd_one_ne_one.symm]
  simp only [a2, smul_eq_mul, mul_one, if_pos, if_neg ofAdd_one_ne_one, Fintype.card_multiplicative,
    ZMod.card]
  norm_num

/-- `I^E_M` is the same at `τ` and `τ ⊗ η`: `I^E_M(ofAdd 1, f) = (2 + 4)/2 = 3` for
`Î_{M'}(τ, f') = a2(τ)`. -/
theorem endoscopicSpectralTerm_test :
    endoscopicSpectralTerm C2 (fun τ (_ : Unit) => a2 τ) id (Multiplicative.ofAdd 1) () = 3 := by
  have h : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  rw [endoscopicSpectralTerm, Fintype.expect_eq_sum_div_card, univ_C2,
    Finset.sum_pair ofAdd_one_ne_one.symm]
  simp only [a2, smul_eq_mul, one_mul, h, if_pos, if_neg ofAdd_one_ne_one,
    Fintype.card_multiplicative, ZMod.card]
  norm_num

/-- `I^E_M` is `Ξ`-invariant, `I^E_M(ξ • τ, f) = I^E_M(τ, f)`, so it descends to `π`. -/
theorem endoscopicSpectralTerm_smul (Ξ : Type*) {P' H H' : Type*} [Group Ξ] [Fintype Ξ]
    [MulAction Ξ P'] (I' : P' → H' → ℂ) (fPrime : H → H') (ξ : Ξ) (τ : P') (f : H) :
    endoscopicSpectralTerm Ξ I' fPrime (ξ • τ) f = endoscopicSpectralTerm Ξ I' fPrime τ f :=
  Fintype.expect_equiv (Equiv.mulRight ξ) _ _ fun η => by
    rw [Equiv.coe_mulRight, mul_smul]

/-- `a^{M,E}` is `Ξ`-invariant, `a^{M,E}(ξ • τ) = a^{M,E}(τ)`, so it descends to `π`. -/
theorem endoscopicSpectralCoefficient_smul (Ξ : Type*) {P' : Type*} [Group Ξ] [Fintype Ξ]
    [MulAction Ξ P'] (a' : P' → ℂ) (ξ : Ξ) (τ : P') :
    endoscopicSpectralCoefficient Ξ a' (ξ • τ) = endoscopicSpectralCoefficient Ξ a' τ :=
  Fintype.expect_equiv (Equiv.mulRight ξ) _ _ fun η => by
    rw [Equiv.coe_mulRight, mul_smul]

/-- Trivial `Ξ`: `I^E_M(τ, f) = Î_{M'}(τ, f')`. -/
theorem endoscopicSpectralTerm_unit {P' H H' : Type*} [MulAction Unit P'] (I' : P' → H' → ℂ)
    (fPrime : H → H') (τ : P') (f : H) :
    endoscopicSpectralTerm Unit I' fPrime τ f = I' τ (fPrime f) := by
  rw [endoscopicSpectralTerm, Finset.univ_unique, Finset.expect_singleton,
    show (default : Unit) = 1 from rfl, one_smul]

/-- Trivial `Ξ`: `a^{M,E}(τ) = a^{M'}(τ)`. -/
theorem endoscopicSpectralCoefficient_unit {P' : Type*} [MulAction Unit P'] (a' : P' → ℂ)
    (τ : P') : endoscopicSpectralCoefficient Unit a' τ = a' τ := by
  rw [endoscopicSpectralCoefficient, Finset.univ_unique, Finset.expect_singleton,
    show (default : Unit) = 1 from rfl, one_smul]

/-- The class of the regular `c3` is a stable class. -/
theorem mk_mem_stableReg : ConjClasses.mk c3 ∈ ConjClasses.stableReg (MonoidHom.id S3) {c3} :=
  ⟨c3, rfl, rfl⟩

/-- The class of the non-regular `1` is not in `Δ_reg`. -/
theorem mk_one_not_mem_stableReg :
    ConjClasses.mk 1 ∉ ConjClasses.stableReg (MonoidHom.id S3) {c3} := by
  rintro ⟨γ, hγ, h⟩
  rw [Set.mem_singleton_iff] at hγ
  subst hγ
  have h1 : IsConj c3 1 := ConjClasses.mk_eq_mk_iff_isConj.mp h
  rw [isConj_one_left] at h1
  exact absurd h1 (by decide)

/-- Agreement with `Set.image` on the example. -/
theorem stableReg_eq_image : ConjClasses.stableReg (MonoidHom.id S3) {c3} =
    Set.image (fun γ => ConjClasses.mk (MonoidHom.id S3 γ)) {c3} := rfl

theorem hψ3 : Set.MapsTo (ConjClasses.map ψ3.toMonoidHom)
    (ConjClasses.stableReg (MonoidHom.id S3) {c3})
    (ConjClasses.stableReg (MonoidHom.id S3) {c3}) := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨γ, hγ, ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨Equiv.swap 0 1, rfl⟩)⟩

/-- `δ* = [ψ3(c3)] = [c3]` although `ψ3(c3) ≠ c3`. -/
theorem innerTwistTransfer_c3 :
    (ConjClasses.innerTwistTransfer (MonoidHom.id S3) {c3} (MonoidHom.id S3) {c3} ψ3 hψ3
        ⟨_, mk_mem_stableReg⟩).1 = ConjClasses.mk c3 ∧ ψ3 c3 ≠ c3 :=
  ⟨(ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨Equiv.swap 0 1, rfl⟩)).symm, by decide⟩

/-- `δ ↦ δ*` is injective. -/
theorem innerTwistTransfer_injective {G Gbar Gs Gsbar : Type*} [Group G] [Group Gbar] [Group Gs]
    [Group Gsbar] (ι : G →* Gbar) (reg : Set G) (ιs : Gs →* Gsbar) (regS : Set Gs)
    (ψ : Gbar ≃* Gsbar)
    (hψ : Set.MapsTo (ConjClasses.map ψ.toMonoidHom) (ConjClasses.stableReg ι reg)
      (ConjClasses.stableReg ιs regS)) :
    Function.Injective (ConjClasses.innerTwistTransfer ι reg ιs regS ψ hψ) := by
  intro a b h
  have key : ∀ x : ConjClasses Gbar,
      ConjClasses.map ψ.symm.toMonoidHom (ConjClasses.map ψ.toMonoidHom x) = x := by
    intro x
    obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective x
    show ConjClasses.mk (ψ.symm (ψ y)) = ConjClasses.mk y
    rw [MulEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [← key a.1, ← key b.1]
  exact congrArg (fun z => ConjClasses.map ψ.symm.toMonoidHom z.1) h

end BaseChangeSanity

