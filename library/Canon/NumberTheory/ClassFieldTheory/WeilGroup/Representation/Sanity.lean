import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.LFunction.Sanity
import Canon.NumberTheory.ClassFieldTheory.WeilGroup.Representation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

noncomputable section

namespace WeilGroupRepresentationSanity

open WeilRepresentation

variable {W G W' G' : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [Group G]
  [Group W'] [TopologicalSpace W'] [IsTopologicalGroup W'] [Group G']
  {Γ V X : Type*} [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- The sign character `n ↦ (-1)^n` of `ℤ`. -/
def sgn : Multiplicative ℤ →* ℂˣ := zpowersHom ℂˣ (-1)

/-- The nilpotent `N e₁ = e₀`, `N e₀ = 0` on `ℂ²`. -/
def nilp : Module.End ℂ (Fin 2 → ℂ) :=
  (LinearMap.single ℂ (fun _ => ℂ) 0).comp (LinearMap.proj 1)

/-- `N² = 0`. -/
theorem nilp_mul_nilp : nilp * nilp = 0 := by
  ext x i
  fin_cases i <;> simp [nilp, Pi.single_apply]

/-- The unipotent unit `1 + N` (inverse `1 - N`). -/
def unip : (Module.End ℂ (Fin 2 → ℂ))ˣ where
  val := 1 + nilp
  inv := 1 - nilp
  val_inv := by
    rw [mul_sub, mul_one, add_mul, one_mul, nilp_mul_nilp, add_zero, add_sub_cancel_right]
  inv_val := by
    rw [mul_add, mul_one, sub_mul, one_mul, nilp_mul_nilp, sub_zero, sub_add_cancel]

/-- The unipotent representation `n ↦ (1 + N)^n` of `ℤ` on `ℂ²`. -/
def unipRep : Representation ℂ (Multiplicative ℤ) (Fin 2 → ℂ) :=
  (Units.coeHom _).comp (zpowersHom _ unip)

/-- The trivial representation of `Γ` on `V` as a Weil-group representation. -/
def trivialRep (Γ V : Type*) [Group Γ] [TopologicalSpace Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : WeilRepresentation Γ V :=
  ⟨Representation.trivial ℂ Γ V, fun v f => by simpa using continuous_const,
    fun g => by simp⟩

/-- An endomorphism acting as the scalar `a` has determinant `a ^ dim`. -/
theorem det_eq_pow_of_forall {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (a : ℂ) (T : Module.End ℂ M) (h : ∀ x, T x = a • x) :
    LinearMap.det T = a ^ Module.finrank ℂ M := by
  rw [show T = a • LinearMap.id from LinearMap.ext h, LinearMap.det_smul, LinearMap.det_id,
    mul_one]

/-- `α_v(x W'^c) = ι(x) W^c`: `α_v` is induced by `ι`.
Catalogue: nt-con-local-to-global-homomorphism-of-weil-groups-at-a-place. -/
theorem relativeWeilGroupMap_mk (φ' : W' →* G') (U' : Subgroup G') [U'.Normal] (φ : W →* G)
    (U : Subgroup G) [U.Normal] (ι : W' →* W) (hι : Continuous ι)
    (h : U'.comap φ' ≤ (U.comap φ).comap ι) (x : W') :
    MonoidHom.relativeWeilGroupMap φ' U' φ U ι hι h x = (ι x : φ.RelativeWeilGroup U) :=
  rfl

/-- `α_v` is onto when `ι` is.
Catalogue: nt-con-local-to-global-homomorphism-of-weil-groups-at-a-place. -/
theorem relativeWeilGroupMap_surjective (φ' : W' →* G') (U' : Subgroup G') [U'.Normal]
    (φ : W →* G) (U : Subgroup G) [U.Normal] (ι : W' →* W) (hι : Continuous ι)
    (h : U'.comap φ' ≤ (U.comap φ).comap ι) (hs : Function.Surjective ι) :
    Function.Surjective (MonoidHom.relativeWeilGroupMap φ' U' φ U ι hι h) := by
  intro y
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨x, rfl⟩ := hs w
  exact ⟨x, relativeWeilGroupMap_mk φ' U' φ U ι hι h x⟩

/-- Degenerate: for `ι = 1` the map `α_v` is the trivial homomorphism.
Catalogue: nt-con-local-to-global-homomorphism-of-weil-groups-at-a-place. -/
theorem relativeWeilGroupMap_one (φ' : W' →* G') (U' : Subgroup G') [U'.Normal] (φ : W →* G)
    (U : Subgroup G) [U.Normal] (h : U'.comap φ' ≤ (U.comap φ).comap (1 : W' →* W)) :
    ⇑(MonoidHom.relativeWeilGroupMap φ' U' φ U 1 continuous_const h) = 1 :=
  funext fun x => QuotientGroup.induction_on x fun _ => rfl

/-- `τ_{L/F,K/F}(w W_L^c) = w W_K^c`.
Catalogue: nt-con-transition-homomorphism-of-weil-groups. -/
theorem weilTransition_mk (φ : W →* G) {U U' : Subgroup G} [U.Normal] [U'.Normal] (h : U ≤ U')
    (w : W) : φ.weilTransition h w = (w : φ.RelativeWeilGroup U') :=
  rfl

/-- `τ_{L/F,K/F}` is onto `W_{K/F}`.
Catalogue: nt-con-transition-homomorphism-of-weil-groups. -/
theorem weilTransition_surjective (φ : W →* G) {U U' : Subgroup G} [U.Normal] [U'.Normal]
    (h : U ≤ U') : Function.Surjective (φ.weilTransition h) := by
  intro y
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨w, weilTransition_mk φ h w⟩

/-- Degenerate: `τ_{K/F,K/F} = id`.
Catalogue: nt-con-transition-homomorphism-of-weil-groups. -/
theorem weilTransition_refl (φ : W →* G) (U : Subgroup G) [U.Normal] :
    ⇑(φ.weilTransition (le_refl U)) = id :=
  funext fun x => QuotientGroup.induction_on x fun _ => rfl

/-- Every representation of `Γ` on `ℂ` is a continuous character (for `Γ = C_F`, a
quasi-character).
Catalogue: nt-def-representation-of-the-weil-group. -/
theorem exists_ofChar_eq (σ : WeilRepresentation Γ ℂ) :
    ∃ (χ : Γ →* ℂˣ) (hχ : Continuous fun g => (χ g : ℂ)),
      (ofChar χ hχ).toRepresentation = σ.toRepresentation := by
  have hs : ∀ (g : Γ) (z : ℂ), σ.toRepresentation g z = z * σ.toRepresentation g 1 :=
    fun g z => by simpa using map_smul (σ.toRepresentation g) z (1 : ℂ)
  have hm : ∀ a b : Γ,
      σ.toRepresentation (a * b) 1 = σ.toRepresentation a 1 * σ.toRepresentation b 1 :=
    fun a b => by rw [map_mul, Module.End.mul_apply, hs, mul_comm]
  let χ : Γ →* ℂˣ :=
    { toFun g := Units.mkOfMulEqOne (σ.toRepresentation g 1) (σ.toRepresentation g⁻¹ 1)
        (by rw [← hm, mul_inv_cancel]; simp)
      map_one' := Units.ext (by simp)
      map_mul' a b := Units.ext (by
        simp only [Units.val_mkOfMulEqOne, Units.val_mul]; exact hm a b) }
  refine ⟨χ, by simpa [χ] using σ.continuous_coeff 1 LinearMap.id, ?_⟩
  ext g
  simp [ofChar, χ]

/-- Non-instance: the unipotent `n ↦ (1 + N)^n` is not diagonalizable, so not a representation.
Catalogue: nt-def-representation-of-the-weil-group. -/
theorem not_exists_weilRepresentation_unipRep :
    ¬ ∃ σ : WeilRepresentation (Multiplicative ℤ) (Fin 2 → ℂ), σ.toRepresentation = unipRep := by
  rintro ⟨σ, hσ⟩
  have h := σ.isSemisimple (Multiplicative.ofAdd 1)
  rw [hσ, show unipRep (Multiplicative.ofAdd 1) = 1 + nilp by simp [unipRep, unip]] at h
  have h' : nilp.IsSemisimple := by
    simpa using (Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : ℂ))).2 h
  have hN := Module.End.eq_zero_of_isNilpotent_isSemisimple ⟨2, by rw [sq, nilp_mul_nilp]⟩ h'
  have := congrFun (LinearMap.congr_fun hN (Pi.single 1 1)) 0
  simp [nilp] at this

/-- `ofChar χ` acts on `ℂ` by multiplication by `χ(g)`.
Catalogue: nt-con-a-character-of-c-f-viewed-as-a-one-dimensional-weil-group-re. -/
theorem ofChar_apply (χ : Γ →* ℂˣ) (hχ : Continuous fun g => (χ g : ℂ)) (g : Γ) (z : ℂ) :
    (ofChar χ hχ).toRepresentation g z = χ g * z := by
  simp [ofChar]

/-- `det σ` acts on `ℂ` by `det σ(g)`.
Catalogue: nt-con-determinant-of-a-weil-group-representation-as-a-generalized. -/
theorem det_toRepresentation_apply_one (σ : WeilRepresentation Γ V) (g : Γ) :
    σ.det.toRepresentation g 1 = LinearMap.det (σ.toRepresentation g) := by
  simp [det, ofChar, Representation.asGroupHom_apply]

/-- The scalar `χ(g)` on `ℂ` has determinant `χ(g)`. -/
theorem det_ofChar_toRepresentation (χ : Γ →* ℂˣ) (hχ : Continuous fun g => (χ g : ℂ)) (g : Γ) :
    LinearMap.det ((ofChar χ hχ).toRepresentation g) = χ g := by
  rw [det_eq_pow_of_forall (χ g : ℂ) _ fun x => by simp [ofChar], Module.finrank_self, pow_one]

/-- `det(ω ⊗ σ) = ω^{dim σ} det σ`.
Catalogue: nt-con-a-character-of-c-f-viewed-as-a-one-dimensional-weil-group-re. -/
theorem det_twist (ω : WeilRepresentation Γ ℂ) (σ : WeilRepresentation Γ V) (g : Γ) :
    (twist ω σ).det.toRepresentation g 1 =
      ω.toRepresentation g 1 ^ Module.finrank ℂ V * σ.det.toRepresentation g 1 := by
  rw [det_toRepresentation_apply_one, det_toRepresentation_apply_one]
  exact LinearMap.det_smul _ _

/-- Twisting by the trivial character is the identity: `1 ⊗ σ = σ`.
Catalogue: nt-con-a-character-of-c-f-viewed-as-a-one-dimensional-weil-group-re. -/
theorem twist_ofChar_one (σ : WeilRepresentation Γ V) :
    (twist (ofChar 1 continuous_const) σ).toRepresentation = σ.toRepresentation := by
  ext g v
  simp only [twist, ofChar, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp,
    Function.comp_apply, MonoidHom.one_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    map_one, Module.End.one_apply, one_smul]

/-- `det σ (r⁻¹(w W^c)) = det σ(w W_K^c)`: `det σ` is `det ∘ σ` through `C_F ≅ W_{F/F}`.
Catalogue: nt-con-determinant-of-a-weil-group-representation-as-a-generalized. -/
theorem detCharacter_apply {C : Type*} [Group C] [TopologicalSpace C] (φ : W →* G)
    {U : Subgroup G} [U.Normal] (r : C ≃ₜ* φ.RelativeWeilGroup ⊤)
    (σ : WeilRepresentation (φ.RelativeWeilGroup U) V) (w : W) :
    (detCharacter φ r σ (r.symm (w : φ.RelativeWeilGroup ⊤)) : ℂ) =
      LinearMap.det (σ.toRepresentation (w : φ.RelativeWeilGroup U)) := by
  have e : r.toMulEquiv.toMonoidHom (r.symm (w : φ.RelativeWeilGroup ⊤)) =
      (w : φ.RelativeWeilGroup ⊤) := r.apply_symm_apply _
  simp only [detCharacter, MonoidHom.coe_comp, Function.comp_apply, e]
  rfl

/-- Class field theory round trip: `det` of the representation `ω ∘ r⁻¹ ∘ τ` of `W_{K/F}` attached
to a character `ω` of `C_F` is `ω`.
Catalogue: nt-con-determinant-of-a-weil-group-representation-as-a-generalized. -/
theorem detCharacter_ofClassCharacter {C : Type*} [Group C] [TopologicalSpace C] (φ : W →* G)
    (U : Subgroup G) [U.Normal] (r : C ≃ₜ* φ.RelativeWeilGroup ⊤) (ω : C →* ℂˣ)
    (hω : Continuous fun c => (ω c : ℂ)) :
    detCharacter φ r (ofClassCharacter φ U r ω hω) = ω := by
  ext c
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (r c)
  have hc : c = r.symm (w : φ.RelativeWeilGroup ⊤) := by
    rw [hw, ContinuousMulEquiv.symm_apply_apply]
  subst hc
  exact (detCharacter_apply φ r (ofClassCharacter φ U r ω hω) w).trans
    (det_ofChar_toRepresentation _ _ _)

/-- `det` of a character is the character.
Catalogue: nt-con-determinant-of-a-weil-group-representation-as-a-generalized. -/
theorem det_ofChar (χ : Γ →* ℂˣ) (hχ : Continuous fun g => (χ g : ℂ)) (g : Γ) :
    (ofChar χ hχ).det.toRepresentation g 1 = χ g := by
  rw [det_toRepresentation_apply_one, det_ofChar_toRepresentation]

/-- `(σ ∘ τ)(w W_L^c) = σ(w W_K^c)`.
Catalogue: nt-con-inflation-of-a-weil-group-representation-along-the-transitio. -/
theorem inflation_apply (φ : W →* G) {U U' : Subgroup G} [U.Normal] [U'.Normal] (h : U ≤ U')
    (σ : WeilRepresentation (φ.RelativeWeilGroup U') V) (w : W) :
    (inflation φ h σ).toRepresentation (w : φ.RelativeWeilGroup U) =
      σ.toRepresentation (w : φ.RelativeWeilGroup U') :=
  rfl

/-- Inflation from `W_{K/F}` to itself is the identity.
Catalogue: nt-con-inflation-of-a-weil-group-representation-along-the-transitio. -/
theorem inflation_refl (φ : W →* G) {U : Subgroup G} [U.Normal]
    (σ : WeilRepresentation (φ.RelativeWeilGroup U) V) :
    (inflation φ le_rfl σ).toRepresentation = σ.toRepresentation :=
  MonoidHom.ext fun x => QuotientGroup.induction_on x fun w => inflation_apply φ le_rfl σ w

/-- `σ_v(x W_{K_w}^c) = σ(ι(x) W_K^c)`.
Catalogue: nt-con-local-component-of-a-global-weil-group-representation. -/
theorem localComponent_apply (φ' : W' →* G') (U' : Subgroup G') [U'.Normal] (φ : W →* G)
    (U : Subgroup G) [U.Normal] (ι : W' →* W) (hι : Continuous ι)
    (h : U'.comap φ' ≤ (U.comap φ).comap ι) (σ : WeilRepresentation (φ.RelativeWeilGroup U) V)
    (x : W') :
    (localComponent φ' U' φ U ι hι h σ).toRepresentation (x : φ'.RelativeWeilGroup U') =
      σ.toRepresentation (ι x : φ.RelativeWeilGroup U) :=
  rfl

/-- For `ι = id` the local component is the inflation.
Catalogue: nt-con-local-component-of-a-global-weil-group-representation. -/
theorem localComponent_id (φ : W →* G) {U U' : Subgroup G} [U.Normal] [U'.Normal] (h : U ≤ U')
    (σ : WeilRepresentation (φ.RelativeWeilGroup U') V) :
    (localComponent φ U φ U' (.id W) continuous_id (fun _ hx => h hx) σ).toRepresentation =
      (inflation φ h σ).toRepresentation :=
  MonoidHom.ext fun x => QuotientGroup.induction_on x fun w =>
    (localComponent_apply φ U φ U' _ _ _ σ w).trans (inflation_apply φ h σ w).symm

/-- `Ind` acts by right translation: `(σ(v)f)(w) = f(wv)`.
Catalogue: nt-con-induced-representation-2. -/
theorem induced_apply (φ : W →* G) (U E : Subgroup G) [U.Normal] (hUE : U ≤ E)
    [(E.comap φ).FiniteIndex] (hE : IsOpen (E.comap φ : Set W))
    (ρ : WeilRepresentation ((φ.comp (E.comap φ).subtype).RelativeWeilGroup U) X)
    (v : φ.RelativeWeilGroup U) (f) (w : φ.RelativeWeilGroup U) :
    ((induced φ U E hUE hE ρ).toRepresentation v f : φ.RelativeWeilGroup U → X) w =
      (f : φ.RelativeWeilGroup U → X) (w * v) :=
  rfl

/-- Evaluation at `1` intertwines: `(σ(u)f)(1) = ρ(u)f(1)` for `u ∈ W_{K/E}`.
Catalogue: nt-con-induced-representation-2. -/
theorem induced_apply_one (φ : W →* G) (U E : Subgroup G) [U.Normal] (hUE : U ≤ E)
    [(E.comap φ).FiniteIndex] (hE : IsOpen (E.comap φ : Set W))
    (ρ : WeilRepresentation ((φ.comp (E.comap φ).subtype).RelativeWeilGroup U) X) (u) (f) :
    ((induced φ U E hUE hE ρ).toRepresentation (MonoidHom.relativeWeilGroupMap _ U φ U
      (E.comap φ).subtype continuous_subtype_val (fun _ hx => hx) u) f :
        φ.RelativeWeilGroup U → X) 1 =
      ρ.toRepresentation u ((f : φ.RelativeWeilGroup U → X) 1) := by
  rw [induced_apply, one_mul]
  exact (congrArg (f : φ.RelativeWeilGroup U → X) (mul_one _).symm).trans (f.2 u 1)

/-- `dim Ind ρ = [W_F : W_E] · dim ρ`: `f ↦ (f(w_q⁻¹))_q`, over coset representatives `w_q` of
`W_F / W_E`, is a linear isomorphism `Y ≃ (W_F / W_E → X)`.
Catalogue: nt-con-induced-representation-2. -/
theorem finrank_induced (φ : W →* G) (U E : Subgroup G) [U.Normal] (hUE : U ≤ E)
    [(E.comap φ).FiniteIndex] (hE : IsOpen (E.comap φ : Set W))
    (ρ : WeilRepresentation ((φ.comp (E.comap φ).subtype).RelativeWeilGroup U) X) :
    Module.finrank ℂ (Representation.coindV
      (MonoidHom.relativeWeilGroupMap _ U φ U (E.comap φ).subtype continuous_subtype_val
        fun _ hx => hx).toMonoidHom ρ.toRepresentation) =
      (E.comap φ).index * Module.finrank ℂ X := by
  classical
  have := Fintype.ofFinite (W ⧸ E.comap φ)
  set α := (MonoidHom.relativeWeilGroupMap (φ.comp (E.comap φ).subtype) U φ U
    (E.comap φ).subtype continuous_subtype_val fun _ hx => hx).toMonoidHom
  have hN : φ.weilCommutator U ≤
      ((φ.comp (E.comap φ).subtype).weilCommutator U).map (E.comap φ).subtype := by
    refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · refine le_trans ?_ (Subgroup.map_mono (Subgroup.le_topologicalClosure _))
      rw [Subgroup.map_commutator]
      refine Subgroup.commutator_mono ?_ ?_ <;>
        exact fun w hw => ⟨⟨w, hUE hw⟩, hw, rfl⟩
    · rw [Subgroup.coe_map]
      exact ((E.comap φ).isClosed_of_isOpen hE).isClosedMap_subtype_val _
        (Subgroup.isClosed_topologicalClosure
          ⁅U.comap (φ.comp (E.comap φ).subtype), U.comap (φ.comp (E.comap φ).subtype)⁆)
  let ρ' : W → Module.End ℂ X := fun y =>
    if hy : y ∈ E.comap φ then ρ.toRepresentation (QuotientGroup.mk ⟨y, hy⟩) else 0
  have hρ' : ∀ h : E.comap φ, ρ' h = ρ.toRepresentation (QuotientGroup.mk h) :=
    fun h => dif_pos h.2
  have hρ'mul : ∀ a b : W, a ∈ E.comap φ → b ∈ E.comap φ → ρ' (a * b) = ρ' a * ρ' b :=
    fun a b ha hb => by
      rw [show a * b = ((⟨a, ha⟩ * ⟨b, hb⟩ : E.comap φ) : W) from rfl, hρ', hρ' ⟨a, ha⟩,
        hρ' ⟨b, hb⟩, QuotientGroup.mk_mul, map_mul]
  have hρ'N : ∀ c ∈ φ.weilCommutator U, ρ' c = 1 := fun c hc => by
    obtain ⟨c', hc', rfl⟩ := hN hc
    show ρ' (c' : W) = 1
    rw [hρ', (QuotientGroup.eq_one_iff c').2 hc', map_one]
  have hNH : ∀ c ∈ φ.weilCommutator U, c ∈ E.comap φ := fun c hc => by
    obtain ⟨c', -, rfl⟩ := hN hc
    exact c'.2
  have hout : ∀ w : W, w * (QuotientGroup.mk w⁻¹ : W ⧸ E.comap φ).out ∈ E.comap φ :=
    fun w => by simpa only [inv_inv] using
      QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk w⁻¹ : W ⧸ E.comap φ)).symm
  let g : (W ⧸ E.comap φ → X) → W → X := fun x w =>
    ρ' (w * (QuotientGroup.mk w⁻¹ : W ⧸ E.comap φ).out) (x (QuotientGroup.mk w⁻¹))
  have hg : ∀ x w, ∀ c ∈ φ.weilCommutator U, g x (w * c) = g x w := fun x w c hc => by
    have hwc : w * c * w⁻¹ ∈ φ.weilCommutator U :=
      (inferInstance : (φ.weilCommutator U).Normal).conj_mem c hc w
    have hq : (QuotientGroup.mk (w * c)⁻¹ : W ⧸ E.comap φ) = QuotientGroup.mk w⁻¹ :=
      QuotientGroup.eq.2 (by simpa only [mul_inv_rev, inv_inv, mul_assoc] using hNH _ hwc)
    simp only [g, hq]
    rw [show w * c * (QuotientGroup.mk w⁻¹ : W ⧸ E.comap φ).out =
        w * c * w⁻¹ * (w * (QuotientGroup.mk w⁻¹ : W ⧸ E.comap φ).out) by group,
      hρ'mul _ _ (hNH _ hwc) (hout w), hρ'N _ hwc, one_mul]
  let f : (W ⧸ E.comap φ → X) → φ.RelativeWeilGroup U → X := fun x w => g x w.out
  have hf : ∀ x w, f x (QuotientGroup.mk w) = g x w := fun x w => by
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (φ.weilCommutator U) w
    simp only [f, hc, hg x w c c.2]
  have hmem : ∀ x, f x ∈ Representation.coindV α ρ.toRepresentation := fun x =>
    (Representation.mem_coindV _ _ _).2 fun u w => by
      obtain ⟨h₀, rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective w
      have hq : (QuotientGroup.mk ((h₀ : W) * y)⁻¹ : W ⧸ E.comap φ) = QuotientGroup.mk y⁻¹ :=
        QuotientGroup.eq.2 (by simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel,
          mul_one] using h₀.2)
      show f x (QuotientGroup.mk ((h₀ : W) * y)) = _
      rw [hf, hf]
      simp only [g, hq]
      rw [mul_assoc, hρ'mul _ _ h₀.2 (hout y), hρ' h₀, Module.End.mul_apply]
  let T := LinearMap.pi fun q : W ⧸ E.comap φ =>
    (LinearMap.proj (R := ℂ) (φ := fun _ : φ.RelativeWeilGroup U => X)
      (QuotientGroup.mk q.out⁻¹)).comp
        (Submodule.subtype (Representation.coindV α ρ.toRepresentation))
  have hT : Function.Injective T := fun f f' hff' => Subtype.ext (funext fun w => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective w
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (E.comap φ) y⁻¹
    have hy : y = h * (QuotientGroup.mk y⁻¹ : W ⧸ E.comap φ).out⁻¹ := by rw [hh]; group
    have e := congrFun hff' (QuotientGroup.mk y⁻¹)
    simp only [T, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply] at e
    rw [hy]
    exact ((Representation.mem_coindV _ _ _).1 f.2 (QuotientGroup.mk h)
      (QuotientGroup.mk _)).trans ((congrArg _ e).trans ((Representation.mem_coindV _ _ _).1
        f'.2 (QuotientGroup.mk h) (QuotientGroup.mk _)).symm))
  have hTs : Function.Surjective T := fun x => ⟨⟨f x, hmem x⟩, funext fun q => by
    simp only [T, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply]
    rw [hf]
    simp only [g, inv_inv, QuotientGroup.out_eq', inv_mul_cancel]
    rw [show (1 : W) = ((1 : E.comap φ) : W) from rfl, hρ', QuotientGroup.mk_one, map_one,
      Module.End.one_apply]⟩
  rw [(LinearEquiv.ofBijective T ⟨hT, hTs⟩).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card]

/-- Degenerate: the L-factor of the zero representation is `1`.
Catalogue: nt-def-artin-l-function-2. -/
theorem lFactor_zero (I : Subgroup Γ) [I.Normal] (Φ : Γ) (q : ℕ) (s : ℂ) :
    (trivialRep Γ (Fin 0 → ℂ)).lFactor I Φ q s = 1 := by
  simp [lFactor, LinearMap.det_eq_one_of_subsingleton]

/-- Unramified character: `L(s, χ) = (1 - χ(Φ)q^{-s})⁻¹` (Tate's factor).
Catalogue: nt-def-artin-l-function-2. -/
theorem lFactor_ofChar_bot (χ : Γ →* ℂˣ) (hχ : Continuous fun g => (χ g : ℂ)) (Φ : Γ) (q : ℕ)
    (s : ℂ) : (ofChar χ hχ).lFactor ⊥ Φ q s = (1 - χ Φ * (q : ℂ) ^ (-s))⁻¹ := by
  have hM : Representation.invariants
      ((ofChar χ hχ).toRepresentation.comp (⊥ : Subgroup Γ).subtype) = ⊤ := by
    refine eq_top_iff.2 fun v _ => (Representation.mem_invariants _ _).2 ?_
    rintro ⟨g, hg⟩
    rw [Subgroup.mem_bot] at hg
    subst hg
    simp
  have hT : ∀ (hf : ∀ x ∈ Representation.invariants
      ((ofChar χ hχ).toRepresentation.comp (⊥ : Subgroup Γ).subtype),
        (ofChar χ hχ).toRepresentation Φ x ∈ Representation.invariants
          ((ofChar χ hχ).toRepresentation.comp (⊥ : Subgroup Γ).subtype)) (x),
      (1 - ((q : ℂ) ^ (-s)) • ((ofChar χ hχ).toRepresentation Φ).restrict hf) x =
        (1 - χ Φ * (q : ℂ) ^ (-s)) • x :=
    fun hf x => Subtype.ext (by
      simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
        Submodule.coe_sub, Submodule.coe_smul, LinearMap.coe_restrict_apply, ofChar_apply,
        smul_eq_mul]
      ring)
  unfold lFactor
  rw [det_eq_pow_of_forall _ _ (hT _), hM, finrank_top, Module.finrank_self, pow_one]

/-- Ramified: for `I = ⊤` and the sign character `V^I = 0`, so `L(s, sgn) = 1`.
Catalogue: nt-def-artin-l-function-2. -/
theorem lFactor_sgn_top (q : ℕ) (s : ℂ) :
    (ofChar sgn (continuous_of_discreteTopology)).lFactor ⊤ (Multiplicative.ofAdd 1) q s = 1 := by
  have hM : Representation.invariants
      ((ofChar sgn continuous_of_discreteTopology).toRepresentation.comp
        (⊤ : Subgroup (Multiplicative ℤ)).subtype) = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    have := (Representation.mem_invariants _ _).1 hv ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩
    simp [ofChar, sgn] at this
    rw [Submodule.mem_bot]
    linear_combination -this / 2
  have : Subsingleton (Representation.invariants
      ((ofChar sgn continuous_of_discreteTopology).toRepresentation.comp
        (⊤ : Subgroup (Multiplicative ℤ)).subtype)) := by
    rw [hM]; infer_instance
  simp [lFactor, LinearMap.det_eq_one_of_subsingleton]

/-- Degenerate: over no places the global L-function is the empty product `1`.
Catalogue: nt-def-artin-l-function. -/
theorem artinLFunction_empty (Γv : Empty → Type) [∀ v, Group (Γv v)]
    [∀ v, TopologicalSpace (Γv v)] (α : ∀ v, Γv v →* Γ) (hα : ∀ v, Continuous (α v))
    (I : ∀ v, Subgroup (Γv v)) [∀ v, (I v).Normal] (Φ : ∀ v, Γv v) (q : Empty → ℕ)
    (β : Empty → Real.weilGroup →ₜ* Γ) (γ : Empty → ℂˣ →ₜ* Γ) (σ : WeilRepresentation Γ V) (s : ℂ) :
    artinLFunction Γv α hα I Φ q β γ σ s = 1 := by
  simp [artinLFunction]

/-- Two nonarchimedean places, a real and a complex place: `L(s, σ)` is the product of the four
local factors.
Catalogue: nt-def-artin-l-function. -/
theorem artinLFunction_bool (Γv : Bool → Type) [∀ v, Group (Γv v)]
    [∀ v, TopologicalSpace (Γv v)] (α : ∀ v, Γv v →* Γ) (hα : ∀ v, Continuous (α v))
    (I : ∀ v, Subgroup (Γv v)) [∀ v, (I v).Normal] (Φ : ∀ v, Γv v) (q : Bool → ℕ)
    (β : Unit → Real.weilGroup →ₜ* Γ) (γ : Unit → ℂˣ →ₜ* Γ) (σ : WeilRepresentation Γ V) (s : ℂ) :
    artinLFunction Γv α hα I Φ q β γ σ s =
      (σ.comap (α true) (hα true)).lFactor (I true) (Φ true) (q true) s *
        (σ.comap (α false) (hα false)).lFactor (I false) (Φ false) (q false) s *
      ComplementaryLemmas.realLFactor (σ.comap (β ()).toMonoidHom (β ()).continuous) s *
      ComplementaryLemmas.complexLFactor (σ.comap (γ ()).toMonoidHom (γ ()).continuous) s := by
  rw [artinLFunction, tprod_fintype, Fintype.prod_bool, Fintype.prod_unique, Fintype.prod_unique]

/-- The quasi-character `x ↦ |x|` of `C_ℝ = ℝˣ`, with values in `ℂˣ`. -/
def absChar : ℝˣ →* ℂˣ :=
  (Units.map Complex.ofRealHom.toMonoidHom).comp (Units.map (absHom : ℝ →*₀ ℝ).toMonoidHom)

/-- `absChar x = |x|`. -/
theorem absChar_apply (x : ℝˣ) : (absChar x : ℂ) = ((|(x : ℝ)| : ℝ) : ℂ) := rfl

/-- The one-dimensional representation of `W_{ℝ/ℝ} = C_ℝ = ℝˣ` given by the unramified
quasi-character `x ↦ |x|` (representations of `W_{F/F}` on `ℂ` are the
quasi-characters of `C_F`).
 -/
def absRep : WeilRepresentation ℝˣ ℂ :=
  ofChar absChar <| by
    simp only [absChar_apply]
    exact Complex.continuous_ofReal.comp (continuous_abs.comp Units.continuous_val)

/-- Non-degenerate: `absRep` is not the trivial representation (`2` acts by `2`). -/
theorem absRep_ne_trivial :
    absRep.toRepresentation ≠ (trivialRep ℝˣ ℂ).toRepresentation := by
  intro h
  have := LinearMap.congr_fun (DFunLike.congr_fun h (Units.mk0 (2 : ℝ) two_ne_zero)) 1
  simp [absRep, ofChar_apply, absChar_apply, trivialRep] at this

end WeilGroupRepresentationSanity

namespace ComplementaryLemmas

open Quaternion WeilGroupRepresentationSanity

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `j z j⁻¹ = z̄` in `W_ℝ`. -/
theorem weilGroupJ_mul (z : ℂˣ) : Real.weilGroupJ * Real.weilGroupOfComplex z =
    Real.weilGroupOfComplex (Units.map (starRingEnd ℂ).toMonoidHom z) * Real.weilGroupJ := by
  have h : ((Real.weilGroupJ : ℍ[ℝ]ˣ) : ℍ[ℝ]).re = 0 ∧ ((Real.weilGroupJ : ℍ[ℝ]ˣ) : ℍ[ℝ]).imI = 0 ∧
      ((Real.weilGroupJ : ℍ[ℝ]ˣ) : ℍ[ℝ]).imJ = 1 ∧ ((Real.weilGroupJ : ℍ[ℝ]ˣ) : ℍ[ℝ]).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  refine Subtype.ext (Units.ext ?_)
  change ((Real.weilGroupJ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * ((z : ℂ) : ℍ[ℝ]) =
    ((starRingEnd ℂ (z : ℂ) : ℂ) : ℍ[ℝ]) * ((Real.weilGroupJ : ℍ[ℝ]ˣ) : ℍ[ℝ])
  ext <;> simp [h]

/-- The point `e^{iθ}` of the unit circle. -/
def circlePoint (θ : ℝ) : ℂˣ := Units.mk0 (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _)

theorem norm_circlePoint (θ : ℝ) : ‖(circlePoint θ : ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem circlePoint_pow (θ : ℝ) (k : ℕ) : circlePoint θ ^ k = circlePoint (k * θ) := Units.ext <| by
  change Complex.exp (θ * Complex.I) ^ k = Complex.exp ((k * θ : ℝ) * Complex.I)
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem circlePoint_pi : (circlePoint Real.pi : ℂ) = -1 := Complex.exp_pi_mul_I

theorem conj_circlePoint (θ : ℝ) :
    Units.map (starRingEnd ℂ).toMonoidHom (circlePoint θ) = (circlePoint θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| Units.ext <| by
    change starRingEnd ℂ (circlePoint θ : ℂ) * (circlePoint θ : ℂ) = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circlePoint]
    norm_num

open scoped commutatorElement in
/-- The unit circle is trivial in `W_ℝ^ab`. -/
theorem mk_circlePoint (θ : ℝ) :
    (Real.weilGroupOfComplex (circlePoint θ) : Real.weilGroupToGal.RelativeWeilGroup ⊤) = 1 := by
  let u := circlePoint (-(θ / 2))
  have h : Real.weilGroupOfComplex (circlePoint θ) =
      ⁅Real.weilGroupJ, Real.weilGroupOfComplex u⁆ := by
    rw [commutatorElement_def, weilGroupJ_mul, conj_circlePoint, mul_assoc, mul_assoc,
      mul_inv_cancel_left, ← map_inv, ← map_mul]
    refine congrArg _ ?_
    rw [← mul_inv, ← sq, eq_inv_iff_mul_eq_one, circlePoint_pow]
    refine Units.ext ?_
    change Complex.exp (θ * Complex.I) *
      Complex.exp ((((2 : ℕ) * -(θ / 2) : ℝ) : ℂ) * Complex.I) = 1
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  exact (QuotientGroup.eq_one_iff _).2 (h ▸ Subgroup.le_topologicalClosure _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))

theorem mem_complexWeightSpace {σ : Representation ℂ ℂˣ V} {χ : ℂˣ →* ℂˣ} {v : V} :
    v ∈ complexWeightSpace σ χ ↔ ∀ z, σ z v = (χ z : ℂ) • v := by
  simp only [complexWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem mem_realWeightSpace {σ : Representation ℂ Real.weilGroup V} {μ : ℝˣ →* ℂˣ} {v : V} :
    v ∈ realWeightSpace σ μ ↔ ∀ (x : ℝˣ) (w : Real.weilGroup),
      (w : Real.weilGroupToGal.RelativeWeilGroup ⊤) = Real.weilReciprocity x →
        σ w v = (μ x : ℂ) • v := by
  simp only [realWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- The unit circle acts trivially on the one-dimensional constituents. -/
theorem apply_circlePoint {σ : Representation ℂ Real.weilGroup V} {μ : ℝˣ →* ℂˣ} {v : V}
    (hv : v ∈ realWeightSpace σ μ) (θ : ℝ) :
    σ (Real.weilGroupOfComplex (circlePoint θ)) v = v := by
  rw [mem_realWeightSpace.1 hv 1 _ ((mk_circlePoint θ).trans (map_one _).symm), map_one,
    Units.val_one, one_smul]

/-- The characters `χ` with `χ(z) = z^k` on the unit circle, `k > 0`, do not occur there. -/
theorem eq_zero_of_mem_weightSpaces {σ : Representation ℂ Real.weilGroup V} {μ : ℝˣ →* ℂˣ}
    {χ : ℂˣ →* ℂˣ} (hχ : ∃ k : ℕ, 0 < k ∧ ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → χ z = z ^ k) {v : V}
    (hv : v ∈ realWeightSpace σ μ)
    (hv' : v ∈ complexWeightSpace (σ.comp Real.weilGroupOfComplex) χ) : v = 0 := by
  obtain ⟨k, hk, hχ⟩ := hχ
  have h1 : ((circlePoint (Real.pi / k) ^ k : ℂˣ) : ℂ) = -1 := by
    rw [circlePoint_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk.ne'), circlePoint_pi]
  have h2 := (apply_circlePoint hv (Real.pi / k)).symm.trans
    (mem_complexWeightSpace.1 hv' (circlePoint (Real.pi / k)))
  rw [hχ _ (norm_circlePoint _), h1, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- `L(s, σ) = L(s, μ)` for a quasi-character `μ` of `ℝ^×` as a representation `σ` of `W_ℝ`. -/
theorem realLFactor_eq_tateLFactor (σ : WeilRepresentation Real.weilGroup ℂ) (μ : ℝˣ →* ℂˣ)
    (h : ∀ (x : ℝˣ) (w : Real.weilGroup), (w : Real.weilGroupToGal.RelativeWeilGroup ⊤) =
      Real.weilReciprocity x → σ.toRepresentation w 1 = (μ x : ℂ)) (s : ℂ) :
    realLFactor σ s = Real.tateLFactor μ s := by
  have hz : ∀ w (z : ℂ), σ.toRepresentation w z = z * σ.toRepresentation w 1 := fun w z => by
    simpa using map_smul (σ.toRepresentation w) z (1 : ℂ)
  have hμ : realWeightSpace σ.toRepresentation μ = ⊤ := eq_top_iff.2 fun v _ =>
    mem_realWeightSpace.2 fun x w hw => by rw [hz, h x w hw, smul_eq_mul, mul_comm]
  have h1 : ∀ μ', μ' ≠ μ → realWeightSpace σ.toRepresentation μ' = ⊥ := fun μ' hμ' => by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hμ'
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (Real.weilReciprocity x)
    have h2 := mem_realWeightSpace.1 hv x w hw
    rw [mem_realWeightSpace.1 (hμ ▸ Submodule.mem_top : v ∈ realWeightSpace _ μ) x w hw,
      smul_eq_mul, smul_eq_mul] at h2
    exact by_contra fun hv0 => hx (Units.ext (mul_right_cancel₀ hv0 h2).symm)
  rw [realLFactor, finprod_eq_single _ μ fun μ' hμ' => by rw [h1 μ' hμ', finrank_bot, pow_zero], hμ,
    finrank_top, Module.finrank_self, pow_one, finprod_eq_one_of_forall_eq_one, mul_one]
  classical
  intro χ
  rw [finprod_eq_if]
  split_ifs with hχ
  · rw [(Submodule.eq_bot_iff _).2 fun v hv => eq_zero_of_mem_weightSpaces hχ
      (hμ ▸ Submodule.mem_top : v ∈ realWeightSpace _ μ) hv, finrank_bot, pow_zero]
  · rfl

/-- `L(s, σ) = L(s, χ)` for a character `χ` of `ℂ^×`. -/
theorem complexLFactor_ofChar (χ : ℂˣ →* ℂˣ) (hχ : Continuous fun z => (χ z : ℂ)) (s : ℂ) :
    complexLFactor (WeilRepresentation.ofChar χ hχ) s = Complex.tateLFactor χ s := by
  have h1 : complexWeightSpace (WeilRepresentation.ofChar χ hχ).toRepresentation χ = ⊤ :=
    eq_top_iff.2 fun v _ => mem_complexWeightSpace.2 fun z => ofChar_apply χ hχ z v
  have h2 : ∀ χ', χ' ≠ χ →
      complexWeightSpace (WeilRepresentation.ofChar χ hχ).toRepresentation χ' = ⊥ := fun χ' h =>
    (Submodule.eq_bot_iff _).2 fun v hv => by_contra fun hv0 => h <| MonoidHom.ext fun z =>
      Units.ext (mul_right_cancel₀ hv0 ((ofChar_apply χ hχ z v).symm.trans
        (mem_complexWeightSpace.1 hv z))).symm
  rw [complexLFactor, finprod_eq_single _ χ fun χ' h => by rw [h2 χ' h, finrank_bot, pow_zero], h1,
    finrank_top, Module.finrank_self, pow_one]

/-- The quaternion `a + bj`, `a, b ∈ ℂ`, as the matrix with rows `(a, b)` and `(-b̄, ā)`. -/
def quaternionAction : ℍ[ℝ] →* Module.End ℂ (ℂ × ℂ) where
  toFun q :=
    { toFun v := (⟨q.re, q.imI⟩ * v.1 + ⟨q.imJ, q.imK⟩ * v.2,
        -⟨q.imJ, -q.imK⟩ * v.1 + ⟨q.re, -q.imI⟩ * v.2)
      map_add' v w := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (by simp only [Prod.fst_add, Prod.snd_add]; ring)
      map_smul' c v := Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
        (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) }
  map_one' := LinearMap.ext fun v => by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  map_mul' q r := LinearMap.ext fun v => by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring

theorem isSemisimple_quaternionAction (q : ℍ[ℝ]) :
    Module.End.IsSemisimple (quaternionAction q) := by
  let p : ℍ[ℝ] := ⟨0, q.imI, q.imJ, q.imK⟩
  have hp : p.re = 0 ∧ p.imI = q.imI ∧ p.imJ = q.imJ ∧ p.imK = q.imK := ⟨rfl, rfl, rfl, rfl⟩
  let c : ℂ := ((q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 : ℝ) : ℂ)
  have h1 : quaternionAction q = Polynomial.aeval (quaternionAction p)
      (Polynomial.X + Polynomial.C (q.re : ℂ)) := LinearMap.ext fun v => by
    rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [quaternionAction, hp] <;> ring
  have h2 : quaternionAction p ^ 2 = algebraMap ℂ _ (-c) := LinearMap.ext fun v => by
    rw [sq, ← map_mul]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [quaternionAction, hp, c, -Complex.ofReal_pow] <;> ring
  rw [h1]
  refine Module.End.IsSemisimple.aeval ?_ _
  by_cases hc : c = 0
  · have h3 : q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 0 := Complex.ofReal_eq_zero.1 hc
    have h4 : q.imI = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have h5 : q.imJ = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have h6 : q.imK = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have h7 : quaternionAction p = 0 := LinearMap.ext fun v => by
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
        simp [quaternionAction, hp, h4, h5, h6]
    rw [h7]
    exact Module.End.isSemisimple_zero
  · refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (n := 2) (-c) two_ne_zero (neg_ne_zero.2 hc)).squarefree ?_
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, h2, sub_self]

/-- The two-dimensional representation of `W_ℝ ⊆ ℍ^×`, induced from the character `z ↦ z` of
`ℂ^×`. -/
def quaternionRep : WeilRepresentation Real.weilGroup (ℂ × ℂ) where
  toRepresentation := quaternionAction.comp ((Units.coeHom ℍ[ℝ]).comp Real.weilGroup.subtype)
  continuous_coeff v f := by
    refine (LinearMap.continuous_of_finiteDimensional f).comp ?_
    have h : Continuous fun w : Real.weilGroup => ((w : ℍ[ℝ]ˣ) : ℍ[ℝ]) :=
      Units.continuous_val.comp continuous_subtype_val
    have h1 := Quaternion.continuous_re.comp h
    have h2 := Quaternion.continuous_imI.comp h
    have h3 := Quaternion.continuous_imJ.comp h
    have h4 := Quaternion.continuous_imK.comp h
    have hc : ∀ {a b : Real.weilGroup → ℝ}, Continuous a → Continuous b →
        Continuous fun w => (⟨a w, b w⟩ : ℂ) := fun ha hb =>
      Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
    exact (((hc h1 h2).mul_const _).add ((hc h3 h4).mul_const _)).prodMk
      (((hc h3 h4.neg).neg.mul_const _).add ((hc h1 h2.neg).mul_const _))
  isSemisimple w := isSemisimple_quaternionAction _

/-- `z ∈ ℂ^× ⊆ W_ℝ` acts by `(z, z̄)`. -/
theorem quaternionRep_weilGroupOfComplex (z : ℂˣ) (v : ℂ × ℂ) :
    quaternionRep.toRepresentation (Real.weilGroupOfComplex z) v =
      (z * v.1, starRingEnd ℂ (z : ℂ) * v.2) := by
  change quaternionAction ((z : ℂ) : ℍ[ℝ]) v = _
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [quaternionAction]

/-- The `L`-factor of the representation induced from `z ↦ z` is `L(s, z ↦ z) = Γ_ℂ(s + 1)`. -/
theorem realLFactor_quaternionRep (s : ℂ) :
    realLFactor quaternionRep s = Complex.Gammaℂ (s + 1) := by
  classical
  have h0 : ∀ μ, realWeightSpace quaternionRep.toRepresentation μ = ⊥ := fun μ =>
    (Submodule.eq_bot_iff _).2 fun v hv => by
      have h := apply_circlePoint hv Real.pi
      rw [quaternionRep_weilGroupOfComplex, circlePoint_pi, map_neg, map_one] at h
      have h1 : -1 * v.1 = v.1 := congrArg Prod.fst h
      have h2 : -1 * v.2 = v.2 := congrArg Prod.snd h
      exact Prod.ext (by change v.1 = 0; linear_combination -h1 / 2)
        (by change v.2 = 0; linear_combination -h2 / 2)
  have h1 : complexWeightSpace (quaternionRep.toRepresentation.comp Real.weilGroupOfComplex)
      (MonoidHom.id ℂˣ) = LinearMap.range (LinearMap.inl ℂ ℂ ℂ) := by
    ext v
    rw [mem_complexWeightSpace, LinearMap.range_inl, LinearMap.mem_ker, LinearMap.snd_apply]
    refine ⟨fun h => ?_, fun h z => ?_⟩
    · have h2 := congrArg Prod.snd ((quaternionRep_weilGroupOfComplex _ v).symm.trans
        (h (Units.mk0 Complex.I Complex.I_ne_zero)))
      have h3 : starRingEnd ℂ Complex.I * v.2 = Complex.I * v.2 := h2
      rw [Complex.conj_I, neg_mul, neg_eq_iff_add_eq_zero, ← two_mul] at h3
      exact ((mul_eq_zero.1 h3).resolve_left two_ne_zero |> mul_eq_zero.1).resolve_left
        Complex.I_ne_zero
    · refine (quaternionRep_weilGroupOfComplex z v).trans (Prod.ext rfl ?_)
      change _ * v.2 = (z : ℂ) * v.2
      rw [h, mul_zero, mul_zero]
  have h2 : ∀ χ : ℂˣ →* ℂˣ, χ ≠ MonoidHom.id ℂˣ →
      (∃ k : ℕ, 0 < k ∧ ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → χ z = z ^ k) →
      complexWeightSpace (quaternionRep.toRepresentation.comp Real.weilGroupOfComplex) χ = ⊥ := by
    rintro χ hχ ⟨k, hk, hk'⟩
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have h3 : ∀ z : ℂˣ, (z * v.1, starRingEnd ℂ (z : ℂ) * v.2) =
        ((χ z : ℂ) * v.1, (χ z : ℂ) * v.2) :=
      fun z => (quaternionRep_weilGroupOfComplex z v).symm.trans (mem_complexWeightSpace.1 hv z)
    refine Prod.ext (by_contra fun hv1 => hχ ?_) (by_contra fun hv2 => ?_)
    · exact MonoidHom.ext fun z => Units.ext (mul_right_cancel₀ hv1 (congrArg Prod.fst (h3 z))).symm
    · have h4 : ∀ z : ℂˣ, starRingEnd ℂ (z : ℂ) = (χ z : ℂ) := fun z =>
        mul_right_cancel₀ hv2 (congrArg Prod.snd (h3 z))
      let z := circlePoint (Real.pi / (k + 1 : ℕ))
      have h5 : z ^ (k + 1) = 1 := by
        rw [pow_succ, ← hk' z (norm_circlePoint _), show χ z = z⁻¹ from
          Units.ext ((h4 z).symm.trans (congrArg Units.val (conj_circlePoint _))), inv_mul_cancel]
      rw [circlePoint_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 k.succ_ne_zero)] at h5
      exact absurd (circlePoint_pi.symm.trans (congrArg Units.val h5)) (by norm_num)
  rw [realLFactor, finprod_eq_one_of_forall_eq_one fun μ => by rw [h0, finrank_bot, pow_zero],
    one_mul, finprod_eq_single _ (MonoidHom.id ℂˣ) fun χ hχ => ?_, finprod_eq_if, if_pos, h1]
  · rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self, pow_one,
      Complex.tateLFactor_id]
  · exact ⟨1, one_pos, fun z _ => (pow_one z).symm⟩
  · rw [finprod_eq_if]
    split_ifs with h
    · rw [h2 χ hχ h, finrank_bot, pow_zero]
    · rfl

/-- The local factor of the trivial representation is `(1 - q^{-s})⁻¹`. -/
theorem lFactor_of_trivial {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ) [I.Normal]
    (Φ : Γ) (q : ℕ) (σ : WeilRepresentation Γ ℂ) (hσ : ∀ g, σ.toRepresentation g = 1) (s : ℂ) :
    σ.lFactor I Φ q s = (1 - (q : ℂ) ^ (-s))⁻¹ := by
  have hM : Representation.invariants (σ.toRepresentation.comp I.subtype) = ⊤ :=
    eq_top_iff.2 fun v _ => (Representation.mem_invariants _ _).2 fun i =>
      LinearMap.congr_fun (hσ i) v
  rw [WeilRepresentation.lFactor, det_eq_pow_of_forall (1 - (q : ℂ) ^ (-s)) _ fun x => ?_, hM,
    finrank_top, Module.finrank_self, pow_one]
  refine Subtype.ext ?_
  change (x : ℂ) - (q : ℂ) ^ (-s) • σ.toRepresentation Φ x = (1 - (q : ℂ) ^ (-s)) • (x : ℂ)
  rw [hσ, Module.End.one_apply, sub_smul, one_smul]

/-- The `L`-function of the trivial representation of the Weil group of `ℚ` is the completed zeta
function `π^{-s/2} Γ(s/2) ζ(s)`. -/
theorem artinLFunction_of_trivial {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (Γv : Nat.Primes → Type) [∀ p, Group (Γv p)] [∀ p, TopologicalSpace (Γv p)]
    (α : ∀ p, Γv p →* Γ) (hα : ∀ p, Continuous (α p)) (I : ∀ p, Subgroup (Γv p))
    [∀ p, (I p).Normal] (Φ : ∀ p, Γv p) (β : Unit → Real.weilGroup →ₜ* Γ)
    (γ : Empty → ℂˣ →ₜ* Γ) (σ : WeilRepresentation Γ ℂ) (hσ : ∀ g, σ.toRepresentation g = 1)
    (s : ℂ) (hs : 1 < s.re) :
    WeilRepresentation.artinLFunction Γv α hα I Φ (fun p => p) β γ σ s =
      completedRiemannZeta s := by
  have h1 : ∀ p, (σ.comap (α p) (hα p)).lFactor (I p) (Φ p) p s = (1 - (p : ℂ) ^ (-s))⁻¹ :=
    fun p => lFactor_of_trivial (I p) (Φ p) p _ (fun _ => hσ _) s
  have h2 : realLFactor (σ.comap (β ()).toMonoidHom (β ()).continuous) s = Complex.Gammaℝ s := by
    rw [realLFactor_eq_tateLFactor _ 1 fun _ w _ => LinearMap.congr_fun (hσ _) 1,
      Real.tateLFactor_one, Complex.Gammaℝ_def]
  have h3 : s ≠ 0 := fun h => by norm_num [h] at hs
  rw [WeilRepresentation.artinLFunction, Fintype.prod_unique, Fintype.prod_empty, mul_one, h2]
  simp only [h1]
  rw [riemannZeta_eulerProduct_tprod hs, riemannZeta_def_of_ne_zero h3, div_mul_cancel₀]
  exact Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)

end ComplementaryLemmas

end
