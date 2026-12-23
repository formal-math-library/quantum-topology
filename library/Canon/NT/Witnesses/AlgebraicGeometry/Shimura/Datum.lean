import Canon.AlgebraicGeometry.Shimura.Datum

noncomputable section

open CategoryTheory TensorProduct Complex

namespace NT.Witnesses.AlgebraicGeometry.Shimura.Datum

/-- Products of elements `p + qi` with `p q : ℚ`. -/
theorem gauss_mul (p q p' q' : ℚ) :
    ((p : ℂ) + q * I) * ((p' : ℂ) + q' * I) =
      ((p * p' - q * q' : ℚ) : ℂ) + ((p * q' + q * p' : ℚ) : ℂ) * I := by
  push_cast
  linear_combination (q * q' : ℂ) * I_sq

/-- Inverses of elements `p + qi` with `p q : ℚ`. -/
theorem gauss_inv (p q : ℚ) :
    ((p : ℂ) + q * I)⁻¹ =
      ((p / (p ^ 2 + q ^ 2) : ℚ) : ℂ) + ((-q / (p ^ 2 + q ^ 2) : ℚ) : ℂ) * I := by
  by_cases h : p ^ 2 + q ^ 2 = 0
  · have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    subst hp hq
    simp
  have h' : ((p ^ 2 + q ^ 2 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast h
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  push_cast at h' ⊢
  field_simp
  linear_combination (-(q : ℂ) ^ 2) * I_sq

/-- The Gaussian field `ℚ(i) = {p + qi | p, q ∈ ℚ}` as a subfield of `ℂ`. -/
def gaussField : Subfield ℂ where
  carrier := {z | ∃ p q : ℚ, z = p + q * I}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    exact ⟨p + p', q + q', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨p, q, rfl⟩
    exact ⟨-p, -q, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    exact ⟨_, _, gauss_mul p q p' q'⟩
  inv_mem' := by
    rintro _ ⟨p, q, rfl⟩
    exact ⟨_, _, gauss_inv p q⟩

local notation "E" => gaussField

/-- `i ∈ ℚ(i)`. -/
def iE : E := ⟨I, 0, 1, by simp⟩

theorem iE_mul_iE : iE * iE = -1 := Subtype.ext (by simp [iE])

/-- Every `e ∈ ℚ(i)` is `p • 1 + q • i`. -/
theorem exists_eq_smul (e : E) : ∃ p q : ℚ, e = p • (1 : E) + q • iE := by
  obtain ⟨p, q, h⟩ := e.2
  exact ⟨p, q, Subtype.ext (by simp [h, iE, Rat.smul_def])⟩

instance : FiniteDimensional ℚ E := by
  classical
  refine ⟨⟨{1, iE}, eq_top_iff.2 fun e _ => ?_⟩⟩
  obtain ⟨p, q, rfl⟩ := exists_eq_smul e
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact Submodule.mem_span_pair.2 ⟨p, q, rfl⟩

/-- The embedding `σ₁ : ℚ(i) ⊆ ℂ`, `i ↦ i`. -/
def σ₁ : E →ₐ[ℚ] ℂ := gaussField.subtype.toRatAlgHom

/-- The embedding `σ₂ = conj ∘ σ₁`, `i ↦ -i`. -/
def σ₂ : E →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp gaussField.subtype).toRatAlgHom

@[simp] theorem σ₁_iE : σ₁ iE = I := rfl

@[simp] theorem σ₂_iE : σ₂ iE = -I := conj_I

theorem algHom_apply (σ : E →ₐ[ℚ] ℂ) (p q : ℚ) :
    σ (p • (1 : E) + q • iE) = p + q * σ iE := by
  simp [map_add, Rat.smul_def]

/-- An embedding is fixed by the image of `i`. -/
theorem algHom_ext (σ σ' : E →ₐ[ℚ] ℂ) (h : σ iE = σ' iE) : σ = σ' := by
  ext e
  obtain ⟨p, q, rfl⟩ := exists_eq_smul e
  rw [algHom_apply, algHom_apply, h]

theorem algHom_iE (σ : E →ₐ[ℚ] ℂ) : σ iE = I ∨ σ iE = -I := by
  have h : σ iE * σ iE = -1 := by rw [← map_mul, iE_mul_iE, map_neg, map_one]
  have h' : (σ iE - I) * (σ iE + I) = 0 := by linear_combination h - I_sq
  rcases mul_eq_zero.1 h' with h' | h'
  · exact Or.inl (sub_eq_zero.1 h')
  · exact Or.inr (eq_neg_of_add_eq_zero_left h')

/-- `σ₁` and `σ₂` are the only embeddings `ℚ(i) → ℂ`. -/
theorem algHom_cases (σ : E →ₐ[ℚ] ℂ) : σ = σ₁ ∨ σ = σ₂ := by
  rcases algHom_iE σ with h | h
  · exact Or.inl (algHom_ext _ _ (h.trans σ₁_iE.symm))
  · exact Or.inr (algHom_ext _ _ (h.trans σ₂_iE.symm))

theorem σ₁_ne_σ₂ : σ₁ ≠ σ₂ := fun h => by
  have := congrArg (fun σ : E →ₐ[ℚ] ℂ => σ iE) h
  simp only [σ₁_iE, σ₂_iE] at this
  have h2 : (2 : ℂ) * I = 0 := by linear_combination this
  simp at h2

/-- Every `x ∈ E ⊗ ℂ` is `1 ⊗ a + i ⊗ b`. -/
theorem exists_tmul (x : E ⊗[ℚ] ℂ) : ∃ a b : ℂ, x = (1 : E) ⊗ₜ a + iE ⊗ₜ b := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul e z =>
    obtain ⟨p, q, rfl⟩ := exists_eq_smul e
    exact ⟨p • z, q • z, by rw [add_tmul, smul_tmul, smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by rw [tmul_add, tmul_add]; abel⟩

/-- The coordinate `e ⊗ z ↦ σ(e) z` of `E ⊗ ℂ`. -/
abbrev coord (σ : E →ₐ[ℚ] ℂ) : E ⊗[ℚ] ℂ →ₐ[ℚ] ℂ :=
  Algebra.TensorProduct.productMap σ (AlgHom.id ℚ ℂ)

theorem coord_tmul (σ : E →ₐ[ℚ] ℂ) (a b : ℂ) :
    coord σ ((1 : E) ⊗ₜ a + iE ⊗ₜ b) = a + σ iE * b := by
  simp

theorem splitting_injective {x y : E ⊗[ℚ] ℂ} (h₁ : coord σ₁ x = coord σ₁ y)
    (h₂ : coord σ₂ x = coord σ₂ y) : x = y := by
  obtain ⟨a, b, rfl⟩ := exists_tmul x
  obtain ⟨a', b', rfl⟩ := exists_tmul y
  simp only [coord_tmul, σ₁_iE, σ₂_iE] at h₁ h₂
  have hb : I * (2 * (b - b')) = 0 := by linear_combination h₁ - h₂
  have hb' : b = b' := by
    rcases mul_eq_zero.1 hb with h | h
    · exact absurd h I_ne_zero
    · linear_combination h / 2
  have ha : a = a' := by linear_combination h₁ - I * hb'
  rw [ha, hb']

/-- `E ⊗ ℂ ≅ ℂ × ℂ`, `e ⊗ z ↦ (ez, ēz)`. -/
def splitting : E ⊗[ℚ] ℂ ≃ₐ[ℚ] ℂ × ℂ :=
  AlgEquiv.ofBijective ((coord σ₁).prod (coord σ₂))
    ⟨fun x y h => splitting_injective (congrArg Prod.fst h) (congrArg Prod.snd h), fun v =>
      ⟨(1 : E) ⊗ₜ ((v.1 + v.2) / 2) + iE ⊗ₜ (-I * (v.1 - v.2) / 2), by
        ext <;> simp only [AlgHom.prod_apply, coord_tmul, σ₁_iE, σ₂_iE]
        · linear_combination -(v.1 - v.2) / 2 * I_sq
        · linear_combination (v.1 - v.2) / 2 * I_sq⟩⟩

theorem coord_σ₁_splitting_symm (v : ℂ × ℂ) : coord σ₁ (splitting.symm v) = v.1 :=
  congrArg Prod.fst (splitting.apply_symm_apply v)

theorem coord_σ₂_splitting_symm (v : ℂ × ℂ) : coord σ₂ (splitting.symm v) = v.2 :=
  congrArg Prod.snd (splitting.apply_symm_apply v)

/-- Twisting by `τ ∈ Aut(ℂ)`: if `σ(i) = τ(i)`, the `σ`-coordinate of `(1 ⊗ τ) x` is `τ` of the
`σ₁`-coordinate of `x`; if `σ(i) = -τ(i)`, it is `τ` of the `σ₂`-coordinate. -/
theorem coord_map_of_eq (τ : ℂ ≃ₐ[ℚ] ℂ) (σ : E →ₐ[ℚ] ℂ) (h : σ iE = τ I) (x : E ⊗[ℚ] ℂ) :
    coord σ (Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ : ℂ →ₐ[ℚ] ℂ) x) = τ (coord σ₁ x) := by
  obtain ⟨a, b, rfl⟩ := exists_tmul x
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgHom.id_apply, coord_tmul, coord_tmul, σ₁_iE, map_add, map_mul, h]
  rfl

theorem coord_map_of_eq_neg (τ : ℂ ≃ₐ[ℚ] ℂ) (σ : E →ₐ[ℚ] ℂ) (h : σ iE = -τ I)
    (x : E ⊗[ℚ] ℂ) :
    coord σ (Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ : ℂ →ₐ[ℚ] ℂ) x) = τ (coord σ₂ x) := by
  obtain ⟨a, b, rfl⟩ := exists_tmul x
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgHom.id_apply, coord_tmul, coord_tmul, σ₂_iE, map_add, map_mul, map_neg, h]
  simp

/-- The CM torus `T = Res_{E/ℚ} 𝔾_m`, `A ↦ (E ⊗ A)ˣ`. -/
abbrev cmTorus : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} := AlgebraicTorus.weilRestrictionGm E

/-- The cocharacter `μ_Φ` of `T` for the CM type `Φ = {σ₁}`: `μ(z) = (z, 1)` in `ℂ × ℂ`. -/
def muId : ℂˣ →* cmTorus.obj (.of ℚ ℂ) :=
  (Units.map splitting.symm.toRingEquiv.toMonoidHom).comp
    ((MulEquiv.prodUnits (M := ℂ) (N := ℂ)).symm.toMonoidHom.comp (MonoidHom.inl ℂˣ ℂˣ))

/-- The cocharacter `μ_Φ` of `T` for the CM type `Φ = {σ₂}`: `μ(z) = (1, z)` in `ℂ × ℂ`. -/
def muConj : ℂˣ →* cmTorus.obj (.of ℚ ℂ) :=
  (Units.map splitting.symm.toRingEquiv.toMonoidHom).comp
    ((MulEquiv.prodUnits (M := ℂ) (N := ℂ)).symm.toMonoidHom.comp (MonoidHom.inr ℂˣ ℂˣ))

theorem muId_apply (w : ℂˣ) :
    Units.val (α := E ⊗[ℚ] ℂ) (muId w) = splitting.symm ((w : ℂ), 1) := rfl

theorem muConj_apply (w : ℂˣ) :
    Units.val (α := E ⊗[ℚ] ℂ) (muConj w) = splitting.symm (1, (w : ℂ)) := rfl

theorem map_val (τ : ℂ ≃ₐ[ℚ] ℂ) (u : cmTorus.obj (.of ℚ ℂ)) :
    Units.val (α := E ⊗[ℚ] ℂ) ((cmTorus.map (CommAlgCat.ofHom (τ : ℂ →ₐ[ℚ] ℂ))).hom u) =
      Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ : ℂ →ₐ[ℚ] ℂ) (Units.val (α := E ⊗[ℚ] ℂ) u) :=
  rfl

open Classical in
/-- For `τ` extending `σ`, `(1 ⊗ τ)` carries `v ∈ ℂ × ℂ ≅ E ⊗ ℂ` to the element with
`σ`-coordinate `τ v.1` and other coordinate `τ v.2`. -/
theorem coord_map_splitting_symm (τ : ℂ ≃ₐ[ℚ] ℂ) (σ σ' : E →ₐ[ℚ] ℂ) (hτ : τ I = σ iE)
    (v : ℂ × ℂ) :
    coord σ' (Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ : ℂ →ₐ[ℚ] ℂ) (splitting.symm v)) =
      if σ' = σ then τ v.1 else τ v.2 := by
  rcases algHom_cases σ with rfl | rfl <;> rcases algHom_cases σ' with rfl | rfl <;>
    simp only [σ₁_iE, σ₂_iE] at hτ <;>
    simp only [σ₁_ne_σ₂, σ₁_ne_σ₂.symm, if_true, if_false]
  · rw [coord_map_of_eq τ σ₁ (by rw [hτ, σ₁_iE]), coord_σ₁_splitting_symm]
  · rw [coord_map_of_eq_neg τ σ₂ (by rw [hτ, σ₂_iE]), coord_σ₂_splitting_symm]
  · rw [coord_map_of_eq_neg τ σ₁ (by rw [hτ, σ₁_iE, neg_neg]), coord_σ₂_splitting_symm]
  · rw [coord_map_of_eq τ σ₂ (by rw [hτ, σ₂_iE]), coord_σ₁_splitting_symm]

/-- `r(T, μ_Φ)` for the CM torus `T = Res_{E/ℚ} 𝔾_m`, `E = ℚ(i)`, and the CM type `Φ = {σ₁}`:
the reflex norm `N_{Φ*} = id` (the reflex of `(ℚ(i), {σ₁})` is itself). Its `ℂ`-points satisfy
`y = ∏_σ τ_σ(μ_Φ(τ_σ⁻¹ y_σ))` for every choice of extensions `τ_σ`. -/
def inhabitant_ReciprocityHom : ShimuraDatum.ReciprocityHom gaussField muId where
  toHom := 𝟙 _
  app_complex τ hτ y := by
    classical
    rw [finprod_eq_prod_of_mulSupport_subset (s := {σ₁, σ₂}) _ fun σ _ => by
      rcases algHom_cases σ with rfl | rfl <;> simp, Finset.prod_pair σ₁_ne_σ₂]
    apply Units.ext
    show (y : E ⊗[ℚ] ℂ) =
      Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ σ₁ : ℂ →ₐ[ℚ] ℂ)
          (splitting.symm ((τ σ₁).symm (coord σ₁ y), 1)) *
        Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ σ₂ : ℂ →ₐ[ℚ] ℂ)
          (splitting.symm ((τ σ₂).symm (coord σ₂ y), 1))
    apply splitting_injective <;>
    · rw [map_mul, coord_map_splitting_symm _ σ₁ _ (hτ σ₁ iE),
        coord_map_splitting_symm _ σ₂ _ (hτ σ₂ iE)]
      simp [σ₁_ne_σ₂, σ₁_ne_σ₂.symm]

/-- Complex conjugation on `ℚ(i)`. -/
def conjE : E →ₐ[ℚ] E :=
  (((starRingEnd ℂ).comp gaussField.subtype).codRestrict gaussField fun e => by
    obtain ⟨p, q, h⟩ := e.2
    exact ⟨p, -q, by simp [h]⟩).toRatAlgHom

@[simp] theorem conjE_one : conjE 1 = 1 := map_one _

@[simp] theorem conjE_iE : conjE iE = -iE := Subtype.ext (by simp [conjE, iE])

/-- `(conj ⊗ 1)` swaps the two coordinates of `E ⊗ ℂ`. -/
theorem coord_map_conjE (σ : E →ₐ[ℚ] ℂ) (x : E ⊗[ℚ] ℂ) :
    coord σ (Algebra.TensorProduct.map conjE (AlgHom.id ℚ ℂ) x) = coord (σ.comp conjE) x := by
  obtain ⟨a, b, rfl⟩ := exists_tmul x
  simp

theorem σ₁_comp_conjE : σ₁.comp conjE = σ₂ := algHom_ext _ _ (by simp)

theorem σ₂_comp_conjE : σ₂.comp conjE = σ₁ := algHom_ext _ _ (by simp)

/-- `r(T, μ_Φ)` for the CM torus `T = Res_{E/ℚ} 𝔾_m`, `E = ℚ(i)`, and the CM type `Φ = {σ₂}`:
the reflex norm `N_{Φ*}`, which is the conjugation `e ⊗ a ↦ ē ⊗ a` of `Res_{E/ℚ} 𝔾_m`. -/
def inhabitant_ReciprocityHom_conj : ShimuraDatum.ReciprocityHom gaussField muConj where
  toHom := AlgebraicTorus.weilRestrictionGmMap conjE
  app_complex τ hτ y := by
    classical
    rw [finprod_eq_prod_of_mulSupport_subset (s := {σ₁, σ₂}) _ fun σ _ => by
      rcases algHom_cases σ with rfl | rfl <;> simp, Finset.prod_pair σ₁_ne_σ₂]
    apply Units.ext
    show Algebra.TensorProduct.map conjE (AlgHom.id ℚ ℂ) (y : E ⊗[ℚ] ℂ) =
      Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ σ₁ : ℂ →ₐ[ℚ] ℂ)
          (splitting.symm (1, (τ σ₁).symm (coord σ₁ y))) *
        Algebra.TensorProduct.map (AlgHom.id ℚ E) (τ σ₂ : ℂ →ₐ[ℚ] ℂ)
          (splitting.symm (1, (τ σ₂).symm (coord σ₂ y)))
    apply splitting_injective <;>
    · rw [map_mul, coord_map_splitting_symm _ σ₁ _ (hτ σ₁ iE),
        coord_map_splitting_symm _ σ₂ _ (hτ σ₂ iE), coord_map_conjE]
      simp [σ₁_ne_σ₂, σ₁_ne_σ₂.symm, σ₁_comp_conjE, σ₂_comp_conjE]

/-- The reciprocity homomorphism of the Gaussian CM point exists (`Φ = {σ₁}`). -/
theorem ReciprocityHom_nonempty : Nonempty (ShimuraDatum.ReciprocityHom gaussField muId) :=
  ⟨inhabitant_ReciprocityHom⟩

/-- The roots `±α` of `SL₂` in `X*(T) = ℤ`: `α = 2` (`t ↦ t²`). -/
def rootSL2 : Fin 2 ↪ ℤ := ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The coroots `±α∨` of `SL₂` in `X_*(T) = Hom(ℤ, ℤ)`: `α∨ = 1`. -/
def corootSL2 : Fin 2 ↪ Module.Dual ℤ ℤ :=
  ⟨fun i => ![1, -1] i • LinearMap.id, fun i j h => by
    have := LinearMap.congr_fun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this⟩

@[simp] theorem rootSL2_apply (i : Fin 2) : rootSL2 i = ![2, -2] i := rfl

@[simp] theorem corootSL2_apply (i : Fin 2) : corootSL2 i = ![1, -1] i • LinearMap.id := rfl

/-- The root datum of `SL₂`: `X* = ℤ`, roots `±2`, coroots `±1`. -/
def rootDatumSL2 : RootPairing (Fin 2) ℤ ℤ (Module.Dual ℤ ℤ) where
  toLinearMap := Module.Dual.eval ℤ ℤ
  root := rootSL2
  coroot := corootSL2
  root_coroot_two i := by fin_cases i <;> simp
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> simp
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> (ext; simp)

/-- The base `Δ = {α}` of `SL₂`. -/
def baseSL2 : rootDatumSL2.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [rootDatumSL2]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    intro h
    have := LinearMap.congr_fun h 1
    simp [rootDatumSL2] at this
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [rootDatumSL2]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [rootDatumSL2]⟩)

/-- The reflection `s_α` squares to `1`. -/
theorem reflection_mul_self_SL2 :
    RootPairing.Equiv.reflection rootDatumSL2 0 * RootPairing.Equiv.reflection rootDatumSL2 0 =
      1 := by
  nth_rewrite 1 [← RootPairing.Equiv.reflection_inv]
  exact inv_mul_cancel _

/-- `Γ = Gal(ℚ(i)/ℚ) ≅ ℤˣ` acting on `X*(T)` of the anisotropic torus `T = ker(N : ℚ(i)ˣ → ℚˣ)`
of `SL₂`: complex conjugation acts by `-1 = s_α`. -/
def galoisActionSL2 : ℤˣ →* RootPairing.Aut rootDatumSL2 where
  toFun u := if u = 1 then 1 else RootPairing.Equiv.reflection rootDatumSL2 0
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · simp only [mul_neg, mul_one, neg_neg]
      exact reflection_mul_self_SL2.symm

theorem galoisActionSL2_mem (σ : ℤˣ) : galoisActionSL2 σ ∈ rootDatumSL2.weylGroup := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact one_mem _
  · simpa [galoisActionSL2] using RootPairing.reflection_mem_weylGroup rootDatumSL2 0

/-- The `*`-action of `Gal(ℚ(i)/ℚ)` on the Dynkin diagram `{α}` of `SL₂` (with the maximal torus
split by `ℚ(i)`): conjugation sends `α ↦ -α`, and `σ * α = s_α(σα) = α` with `w_σ = s_α`.
Degenerate: one-node diagram, `Γ` acts through the Weyl group, so `toFun = id`. Not a model; the
labelled `StarAction` model is `RootPairing.Base.Sanity.starActionA1A1` (Sanity.lean). -/
def starActionSL2 : baseSL2.StarAction ℤˣ galoisActionSL2 where
  toFun _ i := i
  exists_weylGroup σ := ⟨(galoisActionSL2 σ)⁻¹, inv_mem (galoisActionSL2_mem σ), fun i => by
    rw [map_inv]; exact (Equiv.symm_apply_apply _ _).symm⟩

open Matrix

section SO21

open Matrix

variable (R : Type*) [CommRing R]

/-- The Gram matrix `J = diag(1, 1, -1)` of `q = x² + y² - z²`. -/
def jmat : Matrix (Fin 3) (Fin 3) R := Matrix.diagonal ![1, 1, -1]

theorem jmat_mul_jmat : jmat R * jmat R = 1 := by
  rw [jmat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i <;> simp

variable {R}

theorem jmat_map {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) :
    (jmat R).map f = jmat S := by
  rw [jmat, jmat, Matrix.diagonal_map (map_zero f)]
  congr 1; ext i; fin_cases i <;> simp

variable (R)

/-- `SO(q)(R) = {g ∈ GL₃(R) | gᵀ J g = J, det g = 1}`. -/
def so21 : Subgroup (GL (Fin 3) R) where
  carrier := {g | (g : Matrix (Fin 3) (Fin 3) R)ᵀ * jmat R * g = jmat R ∧
    (g : Matrix (Fin 3) (Fin 3) R).det = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · change ((a * b : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)ᵀ * jmat R *
          ((a * b : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = jmat R
      rw [Units.val_mul, Matrix.transpose_mul]
      calc _ = (b : Matrix (Fin 3) (Fin 3) R)ᵀ *
            ((a : Matrix (Fin 3) (Fin 3) R)ᵀ * jmat R * a) * b := by simp only [Matrix.mul_assoc]
        _ = jmat R := by rw [ha.1, hb.1]
    · rw [Units.val_mul, Matrix.det_mul, ha.2, hb.2, one_mul]
  inv_mem' {a} ha := by
    have h1 : (a : Matrix (Fin 3) (Fin 3) R) * ((a⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
        1 := a.mul_inv
    refine ⟨?_, ?_⟩
    · calc (↑a⁻¹ : Matrix (Fin 3) (Fin 3) R)ᵀ * jmat R * ↑a⁻¹
          = (↑a⁻¹ : Matrix (Fin 3) (Fin 3) R)ᵀ *
              ((a : Matrix (Fin 3) (Fin 3) R)ᵀ * jmat R * a) * ↑a⁻¹ := by rw [ha.1]
        _ = ((a : Matrix (Fin 3) (Fin 3) R) * ((a⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R))ᵀ *
              jmat R * ((a : Matrix (Fin 3) (Fin 3) R) *
                ((a⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = jmat R := by rw [h1]; simp
    · have := congrArg Matrix.det h1
      rw [Matrix.det_mul, ha.2, one_mul, Matrix.det_one] at this
      exact this

variable {R}

/-- The element of `SO(q)(R)` given by a matrix `M` with `MᵀJM = J`, `det M = 1`. -/
def so21Mk (M : Matrix (Fin 3) (Fin 3) R) (h : Mᵀ * jmat R * M = jmat R) (hd : M.det = 1) :
    so21 R :=
  have hi : jmat R * Mᵀ * jmat R * M = 1 := by
    calc _ = jmat R * (Mᵀ * jmat R * M) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, jmat_mul_jmat]
  ⟨⟨M, jmat R * Mᵀ * jmat R, mul_eq_one_comm.mp hi, hi⟩, h, hd⟩

/-- The matrix of an element of `SO(q)(R)`. -/
abbrev mat21 (g : so21 R) : Matrix (Fin 3) (Fin 3) R := ((g : GL (Fin 3) R) : Matrix _ _ R)

@[simp]
theorem mat21_so21Mk (M : Matrix (Fin 3) (Fin 3) R) (h : Mᵀ * jmat R * M = jmat R)
    (hd : M.det = 1) : mat21 (so21Mk M h hd) = M := rfl

theorem mat21_orth (g : so21 R) : (mat21 g)ᵀ * jmat R * mat21 g = jmat R := g.2.1

theorem det_mat21 (g : so21 R) : (mat21 g).det = 1 := g.2.2

theorem so21_ext {g h : so21 R} (e : mat21 g = mat21 h) : g = h := Subtype.ext (Units.ext e)

/-- `SO(q)(R) → SO(q)(S)` induced by a ring map. -/
def so21Map {S : Type*} [CommRing S] (f : R →+* S) : so21 R →* so21 S :=
  ((Matrix.GeneralLinearGroup.map f).comp (so21 R).subtype).codRestrict (so21 S) fun g => by
    refine ⟨?_, ?_⟩
    · change (f.mapMatrix (mat21 g))ᵀ * jmat S * f.mapMatrix (mat21 g) = jmat S
      rw [← jmat_map f, RingHom.mapMatrix_apply, ← Matrix.transpose_map,
        ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
        ← map_mul, ← map_mul, mat21_orth]
    · change (f.mapMatrix (mat21 g)).det = 1
      rw [← RingHom.map_det, det_mat21, map_one]

end SO21

/-- The group scheme `SO(q) ≅ PGL₂` over `ℚ`, `q = x² + y² - z²`, as a group functor. -/
def so21Functor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (so21 R)
  map f := GrpCat.ofHom (so21Map f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => so21_ext rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => so21_ext rfl)

section Corep

open MvPolynomial Matrix

/-- The generic matrix `X = (x_ij)` over `ℚ[x_ij]`. -/
def genMat21 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  Matrix.of fun i j => X (i, j)

/-- The relation matrix `XᵀJX - J` over `ℚ[x_ij]`. -/
def relMat21 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  genMat21ᵀ * jmat _ * genMat21 - jmat _

/-- The ideal `(XᵀJX - J, det X - 1)` of `ℚ[x_ij]`. -/
def so21Ideal : Ideal (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  Ideal.span (Set.range (fun p : Fin 3 × Fin 3 => relMat21 p.1 p.2) ∪ {genMat21.det - 1})

/-- The coordinate ring `ℚ[x_ij] / (XᵀJX - J, det X - 1)` of `SO(q)`. -/
abbrev so21Ring : Type := MvPolynomial (Fin 3 × Fin 3) ℚ ⧸ so21Ideal

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem map_genMat21_relations (φ : MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] A) :
    relMat21.map φ = (genMat21.map φ)ᵀ * jmat A * genMat21.map φ - jmat A := by
  unfold relMat21
  have := map_sub φ.toRingHom.mapMatrix (genMat21ᵀ * jmat _ * genMat21) (jmat _)
  rw [map_mul, map_mul] at this
  simpa [RingHom.mapMatrix_apply, Matrix.transpose_map, jmat_map] using this

theorem so21Ideal_le_ker_iff (φ : MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] A) :
    so21Ideal ≤ RingHom.ker φ ↔
      (genMat21.map φ)ᵀ * jmat A * genMat21.map φ = jmat A ∧ (genMat21.map φ).det = 1 := by
  have hd : φ (genMat21.det - 1) = (genMat21.map φ).det - 1 := by
    rw [map_sub, map_one]; exact congrArg (· - 1) (RingHom.map_det φ.toRingHom genMat21)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_zero, ← map_genMat21_relations]
      ext i j
      exact h (Ideal.subset_span (Or.inl ⟨(i, j), rfl⟩))
    · rw [← sub_eq_zero, ← hd]
      exact h (Ideal.subset_span (Or.inr rfl))
  · rintro ⟨h1, h2⟩
    refine Ideal.span_le.mpr ?_
    rintro x (⟨p, rfl⟩ | hx)
    · change φ _ = 0
      have := congrFun (congrFun (map_genMat21_relations φ) p.1) p.2
      rw [Matrix.map_apply, h1, sub_self] at this
      exact this
    · rw [Set.mem_singleton_iff.mp hx]
      change φ _ = 0
      rw [hd, h2, sub_self]

theorem so21Ideal_le_ker_comp (q : so21Ring →ₐ[ℚ] A) :
    so21Ideal ≤ RingHom.ker (q.comp (Ideal.Quotient.mkₐ ℚ so21Ideal)) := fun x hx => by
  rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- The point of `SO(q)(A)` given by `q : ℚ[x_ij] / (XᵀJX - J, det X - 1) → A`. -/
def toSO21 (q : so21Ring →ₐ[ℚ] A) : so21 A :=
  so21Mk (genMat21.map (q.comp (Ideal.Quotient.mkₐ ℚ so21Ideal)))
    ((so21Ideal_le_ker_iff _).mp (so21Ideal_le_ker_comp q)).1
    ((so21Ideal_le_ker_iff _).mp (so21Ideal_le_ker_comp q)).2

theorem mat21_toSO21 (q : so21Ring →ₐ[ℚ] A) (i j : Fin 3) :
    mat21 (toSO21 q) i j = q (Ideal.Quotient.mk so21Ideal (X (i, j))) := rfl

theorem genMat21_map_aeval (g : so21 A) :
    genMat21.map (aeval fun p : Fin 3 × Fin 3 => mat21 g p.1 p.2) = mat21 g := by
  ext i j; simp [genMat21]

/-- The map `ℚ[x_ij] / (XᵀJX - J, det X - 1) → A`, `x_ij ↦ g_ij`, of a point `g ∈ SO(q)(A)`. -/
def ofSO21 (g : so21 A) : so21Ring →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ so21Ideal (aeval fun p => mat21 g p.1 p.2) fun _ hx =>
    (so21Ideal_le_ker_iff _).mpr
      (by rw [genMat21_map_aeval]; exact ⟨mat21_orth g, det_mat21 g⟩) hx

theorem ofSO21_mk (g : so21 A) (p : Fin 3 × Fin 3) :
    ofSO21 g (Ideal.Quotient.mk so21Ideal (X p)) = mat21 g p.1 p.2 :=
  aeval_X (fun p : Fin 3 × Fin 3 => mat21 g p.1 p.2) p

theorem ofSO21_toSO21 (q : so21Ring →ₐ[ℚ] A) : ofSO21 (toSO21 q) = q :=
  Ideal.Quotient.algHom_ext ℚ (MvPolynomial.algHom_ext fun p => by
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ofSO21_mk, mat21_toSO21])

theorem toSO21_ofSO21 (g : so21 A) : toSO21 (ofSO21 g) = g :=
  so21_ext (by ext i j; rw [mat21_toSO21, ofSO21_mk])

end Corep

/-- `SO(q)` is affine: it is corepresented by `ℚ[x_ij] / (XᵀJX - J, det X - 1)`. -/
def so21CorepresentableBy :
    (so21Functor ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ so21Ring) where
  homEquiv :=
    { toFun := fun q => toSO21 q.hom
      invFun := fun g => CommAlgCat.ofHom (ofSO21 g)
      left_inv := fun q => CommAlgCat.hom_ext (ofSO21_toSO21 q.hom)
      right_inv := fun g => toSO21_ofSO21 g }
  homEquiv_comp _ _ := so21_ext rfl

/-- A `ℚ`-algebra `R` has `2` invertible: `x + x = 0 → x = 0`. -/
theorem eq_zero_of_add_self {R : Type*} [CommRing R] [Algebra ℚ R] {x : R} (h : x + x = 0) :
    x = 0 := by
  have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [← one_mul x, ← h2, mul_assoc, two_mul, h, mul_zero]

/-- A `ℚ`-algebra `R` has `4/3` invertible: `(4/3) x = 0 → x = 0`. -/
theorem eq_zero_of_four_thirds {R : Type*} [CommRing R] [Algebra ℚ R] {x : R}
    (h : algebraMap ℚ R (4 / 3) * x = 0) : x = 0 := by
  have h2 : algebraMap ℚ R (3 / 4) * algebraMap ℚ R (4 / 3) = 1 := by
    rw [← map_mul]; norm_num
  rw [← one_mul x, ← h2, mul_assoc, h, mul_zero]

/-- `SO(q)(R)` has trivial centre for a `ℚ`-algebra `R`: an element commuting with
`diag(1, -1, -1)`, `diag(-1, 1, -1)`, the swap `e₁ ↔ e₂` (with `e₃ ↦ -e₃`) and the boost
`(5/3, 4/3)` in the `(e₁, e₃)`-plane is `1`. -/
theorem so21_eq_one_of_commute {R : Type*} [CommRing R] [Algebra ℚ R] (g : so21 R)
    (hg : ∀ h : so21 R, Commute g h) : g = 1 := by
  let c : R := algebraMap ℚ R (5 / 3)
  let s : R := algebraMap ℚ R (4 / 3)
  have hcs : c * c - s * s = 1 := by
    simp only [c, s, ← map_mul, ← map_sub]; norm_num
  let D₁ : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  let D₂ : Matrix (Fin 3) (Fin 3) R := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  let P : Matrix (Fin 3) (Fin 3) R := !![0, 1, 0; 1, 0, 0; 0, 0, -1]
  let B : Matrix (Fin 3) (Fin 3) R := !![c, 0, s; 0, 1, 0; s, 0, c]
  have hD₁ : D₁ᵀ * jmat R * D₁ = jmat R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D₁, jmat, Matrix.mul_apply, Fin.sum_univ_three]
  have hD₂ : D₂ᵀ * jmat R * D₂ = jmat R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D₂, jmat, Matrix.mul_apply, Fin.sum_univ_three]
  have hP : Pᵀ * jmat R * P = jmat R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, jmat, Matrix.mul_apply, Fin.sum_univ_three]
  have hB : Bᵀ * jmat R * B = jmat R := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, jmat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination hcs | linear_combination -hcs
  have dD₁ : D₁.det = 1 := by simp [D₁, Matrix.det_fin_three]
  have dD₂ : D₂.det = 1 := by simp [D₂, Matrix.det_fin_three]
  have dP : P.det = 1 := by simp [P, Matrix.det_fin_three]
  have dB : B.det = 1 := by simp [B, Matrix.det_fin_three]; linear_combination hcs
  have key : ∀ (M : Matrix (Fin 3) (Fin 3) R) (hM : Mᵀ * jmat R * M = jmat R) (hd : M.det = 1),
      mat21 g * M = M * mat21 g := fun M hM hd =>
    congrArg mat21 (hg (so21Mk M hM hd)).eq
  have e₁ := key D₁ hD₁ dD₁
  have e₂ := key D₂ hD₂ dD₂
  have e₃ := key P hP dP
  have e₄ := key B hB dB
  set a := mat21 g with ha
  have o := mat21_orth g
  have d := det_mat21 g
  rw [← ha] at o d
  have t1 := congrFun (congrFun e₁ 0) 1
  have t2 := congrFun (congrFun e₁ 0) 2
  have t3 := congrFun (congrFun e₁ 1) 0
  have t4 := congrFun (congrFun e₁ 2) 0
  have t5 := congrFun (congrFun e₂ 1) 2
  have t6 := congrFun (congrFun e₂ 2) 1
  have t7 := congrFun (congrFun e₃ 0) 1
  have t8 := congrFun (congrFun e₄ 0) 2
  have t9 := congrFun (congrFun o 0) 0
  simp [D₁, D₂, P, B, jmat, Matrix.mul_apply, Fin.sum_univ_three] at t1 t2 t3 t4 t5 t6 t7 t8 t9
  rw [Matrix.det_fin_three] at d
  have z01 : a 0 1 = 0 := eq_zero_of_add_self (by linear_combination -t1)
  have z02 : a 0 2 = 0 := eq_zero_of_add_self (by linear_combination -t2)
  have z10 : a 1 0 = 0 := eq_zero_of_add_self (by linear_combination t3)
  have z20 : a 2 0 = 0 := eq_zero_of_add_self (by linear_combination t4)
  have z12 : a 1 2 = 0 := eq_zero_of_add_self (by linear_combination -t5)
  have z21 : a 2 1 = 0 := eq_zero_of_add_self (by linear_combination t6)
  simp only [z01, z02, z10, z20, z12, z21, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    at d t7 t8 t9
  have h11 : a 1 1 = a 0 0 := by linear_combination -t7
  have h22 : a 2 2 = a 0 0 := by
    have := eq_zero_of_four_thirds (R := R) (x := a 2 2 - a 0 0) (by linear_combination -t8)
    linear_combination this
  rw [h11, h22] at d
  have h00 : a 0 0 = 1 := by linear_combination d - a 0 0 * t9
  refine so21_ext ?_
  change a = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [z01, z02, z10, z20, z12, z21, h00, h11, h22]

/-- `SO(q) ≅ PGL₂` is its own adjoint group (`ad = id`): its centre is trivial over `ℚ`. -/
theorem isAdjointQuotient_so21_id : AlgebraicGroup.IsAdjointQuotient (𝟙 so21Functor) where
  corepresentable := so21CorepresentableBy.isCorepresentable
  ker_eq_center R := by
    ext g
    rw [MonoidHom.mem_ker]
    change g = 1 ↔ _
    constructor
    · rintro rfl; exact (AlgebraicGroup.center so21Functor R).one_mem
    · rintro ⟨-, hc⟩
      refine so21_eq_one_of_commute g fun h => ?_
      have e := (hc R (𝟙 R) h trivial).eq
      have hid : so21Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom g = g := so21_ext rfl
      change so21Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom g * h =
        h * so21Map (CommAlgCat.Hom.hom (𝟙 R)).toRingHom g at e
      rwa [hid] at e
  locally_surjective R g' := ⟨R, 𝟙 R, RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    RingHom.FinitePresentation.id R, g', rfl⟩

/-- The rotation matrix of `z ∈ U₁` in the `(e₁, e₂)`-plane, fixing `e₃`. -/
def rotMat (z : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(z : ℂ).re, -(z : ℂ).im, 0; (z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1]

theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  have := Circle.normSq_coe z
  rwa [Complex.normSq_apply] at this

theorem rotMat_orth (z : Circle) : (rotMat z)ᵀ * jmat ℝ * rotMat z = jmat ℝ := by
  have h := re_sq_add_im_sq z
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat, jmat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

theorem rotMat_det (z : Circle) : (rotMat z).det = 1 := by
  simp [rotMat, Matrix.det_fin_three]; linear_combination re_sq_add_im_sq z

/-- `u₀ = u_h : U₁ → SO(q)(ℝ) ≅ PGL₂(ℝ)`, `z ↦` rotation by `arg z` in the `(e₁, e₂)`-plane:
`u₀(z²) = ad h(z)` for `h(a + bi) = (a -b; b a)`. -/
def u₀ : Circle →* so21Functor.obj (.of ℚ ℝ) where
  toFun z := so21Mk (rotMat z) (rotMat_orth z) (rotMat_det z)
  map_one' := so21_ext (by
    change rotMat 1 = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat])
  map_mul' z w := so21_ext (by
    change rotMat (z * w) = rotMat z * rotMat w
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring)

/-- `X⁺ = ℍ`: the conjugates `g u₀ g⁻¹` by `g ∈ SO⁺(2,1)(ℝ)` (`g₃₃ > 0`, the identity component,
which preserves the upper sheet `{q = -1, z > 0}`; the centraliser of `u₀` is `SO(2)`). -/
def hPlus : Set (Circle →* so21Functor.obj (.of ℚ ℝ)) :=
  {u | ∃ g : so21Functor.obj (.of ℚ ℝ), 0 < mat21 g 2 2 ∧
    u = (MulAut.conj g).toMonoidHom.comp u₀}

/-- MODEL of `ConnectedPair`: `(PGL₂, ℍ)`, the connected Shimura datum of the modular curves in
its adjoint form — `H = H^ad = SO(x² + y² - z²) ≅ PGL₂` over `ℚ`, `ad = id`, and
`X⁺ = ℍ ⊆ Hom(U₁, PGL₂(ℝ))` the `PGL₂(ℝ)⁺`-conjugacy class of `u_h`, `h(a + bi) = (a -b; b a)`.
See more: Milne, *Introduction to Shimura Varieties*, Definition 9.2(b), p. 91 (the pair `(H, X⁺)`). -/
def pgl2Pair : ShimuraDatum.ConnectedPair where
  H := so21Functor
  Had := so21Functor
  ad := 𝟙 _
  isAdjointQuotient := isAdjointQuotient_so21_id
  X := hPlus

/-- `u₀ ∈ X⁺`. -/
theorem u₀_mem_hPlus : u₀ ∈ pgl2Pair.X :=
  ⟨1, by change (0 : ℝ) < (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2; simp,
    MonoidHom.ext fun z => by simp⟩

/-- `u₀` is not trivial: `u₀(i)` is the quarter turn. -/
theorem u₀_ne_one : u₀ ≠ 1 := fun h => by
  have := congrArg (fun g => mat21 g 0 0) (DFunLike.congr_fun h (Circle.exp (Real.pi / 2)))
  change (rotMat (Circle.exp (Real.pi / 2))) 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 at this
  simp [rotMat, Circle.coe_exp] at this

/-- `SO(q)(ℚ)` is not trivial: `diag(-1, 1, -1)` is a non-identity point. -/
theorem so21_rat_nontrivial : Nontrivial (so21Functor.obj (.of ℚ ℚ)) := by
  refine ⟨⟨so21Mk !![-1, 0, 0; 0, 1, 0; 0, 0, -1] ?_ ?_, 1, fun h => ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [jmat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]
  · have := congrArg (fun g => mat21 g 0 0) h
    change (-1 : ℚ) = (1 : Matrix (Fin 3) (Fin 3) ℚ) 0 0 at this
    norm_num at this

end NT.Witnesses.AlgebraicGeometry.Shimura.Datum

