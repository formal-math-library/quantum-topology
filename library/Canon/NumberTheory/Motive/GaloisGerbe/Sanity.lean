import Canon.NumberTheory.Motive.GaloisGerbe

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

noncomputable section

namespace GaloisGerbe.Sanity

section Split

variable {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L]

/-- In `E_V`, conjugation by the canonical lift of `σ` acts on `GL(V)(L)` through the scalars:
it sends `1 ⊗ u` to `1 ⊗ σ(u)`.
Catalogue: nt-con-the-split-affine-extension-e-v-of-gl-v. -/
theorem splitGL_conj_inr (V : Type u) [AddCommGroup V] [Module F V] (σ : L ≃ₐ[F] L) (u : Lˣ) :
    @id (AffineExtension.splitGL L V).E (SemidirectProduct.inr σ) *
      (AffineExtension.splitGL L V).seq.inl (Units.map ((Algebra.TensorProduct.includeRight :
        L →ₐ[F] Module.End F V ⊗[F] L) : L →* Module.End F V ⊗[F] L) u) *
      (@id (AffineExtension.splitGL L V).E (SemidirectProduct.inr σ))⁻¹ =
    (AffineExtension.splitGL L V).seq.inl (Units.map ((Algebra.TensorProduct.includeRight :
        L →ₐ[F] Module.End F V ⊗[F] L) : L →* Module.End F V ⊗[F] L)
        (Units.map (σ : L →* L) u)) := by
  have h := (SemidirectProduct.inl_aut (φ := AlgebraicGroup.galoisAut L
    (AlgebraicGroup.generalLinear (F := F) V)) σ (Units.map ((Algebra.TensorProduct.includeRight :
      L →ₐ[F] Module.End F V ⊗[F] L) : L →* Module.End F V ⊗[F] L) u)).symm
  rw [map_inv] at h
  refine h.trans (congrArg SemidirectProduct.inl (Units.ext ?_))
  change Algebra.TensorProduct.map (AlgHom.id F (Module.End F V)) (σ : L →ₐ[F] L)
    ((1 : Module.End F V) ⊗ₜ (u : L)) = (1 : Module.End F V) ⊗ₜ σ (u : L)
  rw [Algebra.TensorProduct.map_tmul]
  rfl

/-- For `V = 0`, `GL(V)` is trivial, so `E_V → Γ` is injective (`E_0 ≅ Γ`).
Catalogue: nt-con-the-split-affine-extension-e-v-of-gl-v. -/
theorem splitGL_zero_rightHom_injective :
    Function.Injective (AffineExtension.splitGL (F := F) L PUnit.{u + 1}).seq.rightHom := by
  have hR : Subsingleton (Module.End F PUnit.{u + 1} ⊗[F] L) := by
    refine subsingleton_of_zero_eq_one ?_
    have h1 : (1 : Module.End F PUnit.{u + 1}) = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
    rw [Algebra.TensorProduct.one_def, h1, TensorProduct.zero_tmul]
  have hU : Subsingleton ((AlgebraicGroup.generalLinear (F := F) PUnit.{u + 1}).obj
      (.of F L)) := by
    change Subsingleton (Module.End F PUnit.{u + 1} ⊗[F] L)ˣ
    exact ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
  rw [← MonoidHom.ker_eq_bot_iff, ← GroupExtension.range_inl_eq_ker_rightHom, eq_bot_iff]
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t 1, map_one]
  exact Subgroup.one_mem _

end Split

section Affine

variable {F : Type u} [Field F] {L : Type u} [Field L] [Algebra F L]
  {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}

/-- If `L/F` is finite, every extension is affine (`K = L`, whose fixing subgroup is trivial).
Catalogue: nt-def-galois-gerbe-langlands-rapoport. -/
theorem isAffine_of_finiteDimensional [FiniteDimensional F L] (E : GaloisGroupExtension L G) :
    E.IsAffine := by
  refine ⟨⊤, IntermediateField.topEquiv.symm.toLinearEquiv.finiteDimensional, 1, fun σ => ?_⟩
  have hσ : (σ : L ≃ₐ[F] L) = 1 := AlgEquiv.ext fun x =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 σ.2 x IntermediateField.mem_top
  rw [MonoidHom.one_apply, map_one, hσ]

/-- The source's equivalent form: `E` is affine iff for `σ` in some `Gal(L/K)`, `K/F` finite,
there are lifts `e_σ ↦ σ` with `e_{στ} = e_σ e_τ`.
Catalogue: nt-def-galois-gerbe-langlands-rapoport. -/
theorem isAffine_iff_exists_lifts (E : GaloisGroupExtension L G) :
    E.IsAffine ↔ ∃ K : IntermediateField F L, FiniteDimensional F K ∧ ∃ e : (L ≃ₐ[F] L) → E.E,
      (∀ σ ∈ K.fixingSubgroup, E.seq.rightHom (e σ) = σ) ∧
      ∀ σ ∈ K.fixingSubgroup, ∀ τ ∈ K.fixingSubgroup, e (σ * τ) = e σ * e τ := by
  constructor
  · rintro ⟨K, hK, s, hs⟩
    classical
    refine ⟨K, hK, fun σ => if h : σ ∈ K.fixingSubgroup then s ⟨σ, h⟩ else 1,
      fun σ hσ => by dsimp only; rw [dif_pos hσ, hs], fun σ hσ τ hτ => ?_⟩
    dsimp only
    rw [dif_pos (K.fixingSubgroup.mul_mem hσ hτ), dif_pos hσ, dif_pos hτ, ← map_mul]
    rfl
  · rintro ⟨K, hK, e, he, hmul⟩
    exact ⟨K, hK, MonoidHom.mk' (fun σ => e σ) fun σ τ => hmul σ σ.2 τ τ.2, fun σ => he σ σ.2⟩

/-- An affine extension has, over some `Gal(L/K)` with `K/F` finite, a lift of each `σ` whose
order divides that of `σ` (false for non-split extensions, e.g. lifts of order `4` of an
involution).
Catalogue: nt-def-galois-gerbe-langlands-rapoport. -/
theorem isAffine_exists_lift_orderOf_dvd (E : GaloisGroupExtension L G) (h : E.IsAffine) :
    ∃ K : IntermediateField F L, FiniteDimensional F K ∧ ∀ σ ∈ K.fixingSubgroup,
      ∃ e, E.seq.rightHom e = σ ∧ orderOf e ∣ orderOf σ := by
  obtain ⟨K, hK, s, hs⟩ := h
  exact ⟨K, hK, fun σ hσ => ⟨s ⟨σ, hσ⟩, hs _, by
    simpa only [Subgroup.orderOf_mk] using orderOf_map_dvd s ⟨σ, hσ⟩⟩⟩

end Affine

section Hom

/-- The trivial algebraic group over `ℝ`. -/
def trivialGroup : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- A homomorphism of affine extensions lies over `Γ`: the constant map of `E_1 = Gal(ℂ/ℝ)` (the
split extension of the trivial group) to itself is not one.
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
theorem hom_not_constant :
    ¬ ∃ φ : (AffineExtension.split ℂ trivialGroup).Hom (AffineExtension.split ℂ trivialGroup),
      ∀ e, φ.toMonoidHom e = 1 := by
  rintro ⟨φ, hφ⟩
  have h := φ.comm_rightHom
    (@id (AffineExtension.split ℂ trivialGroup).E (SemidirectProduct.inr Complex.conjAe))
  rw [hφ, map_one] at h
  have h2 := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => (σ Complex.I).im)
    (h.trans (SemidirectProduct.rightHom_inr _))
  norm_num at h2

variable {F : Type u} [Field F] {L : Type u} [Field L] [Algebra F L]

/-- Conjugating a homomorphism `φ : E₁ → E₂` by `g ∈ G₂(L)` gives a homomorphism `ad(g) ∘ φ` (its
kernel part `ad(g) ∘ φ|` is defined over `L`, not over `F`), with a 2-cell `φ → ad(g) ∘ φ`.
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
theorem hom_conj_twoCell {G₁ G₂ : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    {E₁ : GaloisGroupExtension L G₁} {E₂ : GaloisGroupExtension L G₂} (φ : E₁.Hom E₂)
    (g : G₂.obj (.of F L)) :
    ∃ φ' : E₁.Hom E₂, Nonempty (φ.TwoCell φ') ∧
      ∀ e, φ'.toMonoidHom e = E₂.seq.inl g * φ.toMonoidHom e * (E₂.seq.inl g)⁻¹ := by
  refine ⟨{ toMonoidHom := (MulAut.conj (E₂.seq.inl g)).toMonoidHom.comp φ.toMonoidHom
            kerHom := fun R => (MulAut.conj ((G₂.map (CommAlgCat.ofHom
              ((Algebra.ofId L R).restrictScalars F))).hom g)).toMonoidHom.comp (φ.kerHom R)
            kerHom_natural := ?_
            comm_inl := ?_
            comm_rightHom := ?_ }, ⟨⟨g, fun _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩, fun _ => rfl⟩
  · intro R S _ _ _ _ _ _ _ _ f x
    have hc : CommAlgCat.ofHom ((Algebra.ofId L R).restrictScalars F) ≫
        CommAlgCat.ofHom (f.restrictScalars F) =
        CommAlgCat.ofHom ((Algebra.ofId L S).restrictScalars F) :=
      CommAlgCat.hom_ext (AlgHom.ext fun y => f.commutes y)
    have key : (G₂.map (CommAlgCat.ofHom (f.restrictScalars F))).hom
        ((G₂.map (CommAlgCat.ofHom ((Algebra.ofId L R).restrictScalars F))).hom g) =
        (G₂.map (CommAlgCat.ofHom ((Algebra.ofId L S).restrictScalars F))).hom g := by
      rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G₂.map_comp, hc]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      φ.kerHom_natural, map_mul, map_inv, key]
  · intro x
    have hid : CommAlgCat.ofHom ((Algebra.ofId L L).restrictScalars F) = 𝟙 (CommAlgCat.of F L) :=
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, φ.comm_inl,
      map_mul, map_inv, hid, G₂.map_id, GrpCat.hom_id, MonoidHom.id_apply]
  · intro e
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
      map_inv, GroupExtension.rightHom_inl, φ.comm_rightHom, one_mul, inv_one, mul_one]

end Hom

section Protorus

variable {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L]

/-- An affine extension with kernel `T` is an affine extension with protorus kernel for the
one-term presentation `T = lim T` (its push-out along `id` is itself).
Catalogue: nt-def-affine-extension-with-protorus-kernel. -/
theorem protorus_of_affine (T : CommAlgCat.{u} F ⥤ CommGrpCat.{u})
    (E : AffineExtension L (T ⋙ forget₂ CommGrpCat GrpCat)) :
    Nonempty (ProtorusAffineExtension L
      (Cone.mk T (𝟙 _) : Cone ((Functor.const (Discrete PUnit.{u + 1})).obj T))) :=
  ⟨{ toGaloisGroupExtension := E.toGaloisGroupExtension
     pushout_affine := fun _ => ⟨E, MonoidHom.id _, fun _ => rfl, fun _ => rfl⟩ }⟩

/-- Conversely, for the one-term presentation `T = lim T` every affine extension with protorus
kernel is affine: the map to the affine `Eⱼ` over `id_T` and `id_Γ` is an isomorphism (five
lemma), and `Eⱼ`'s section pulls back along it.
Catalogue: nt-def-affine-extension-with-protorus-kernel. -/
theorem affine_of_protorus_one_term (T : CommAlgCat.{u} F ⥤ CommGrpCat.{u})
    (E : ProtorusAffineExtension L
      (Cone.mk T (𝟙 _) : Cone ((Functor.const (Discrete PUnit.{u + 1})).obj T))) :
    E.toGaloisGroupExtension.IsAffine := by
  obtain ⟨Eⱼ, f, hinl', hright⟩ := E.pushout_affine ⟨PUnit.unit⟩
  have hinl : ∀ t, f (E.seq.inl t) = Eⱼ.seq.inl t := hinl'
  obtain ⟨K, hK, s, hs⟩ := Eⱼ.isAffine
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_one f).2 fun e he => ?_
    have h1 : e ∈ E.seq.rightHom.ker := by
      rw [MonoidHom.mem_ker, ← hright, he, map_one]
    rw [← E.seq.range_inl_eq_ker_rightHom] at h1
    obtain ⟨t, rfl⟩ := h1
    rw [hinl] at he
    have ht : t = 1 := Eⱼ.seq.inl_injective (he.trans (map_one _).symm)
    rw [ht, map_one]
  have hsurj : Function.Surjective f := by
    intro e'
    obtain ⟨e, he⟩ := E.seq.rightHom_surjective (Eⱼ.seq.rightHom e')
    have h1 : e' * (f e)⁻¹ ∈ Eⱼ.seq.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hright, he, mul_inv_cancel]
    rw [← Eⱼ.seq.range_inl_eq_ker_rightHom] at h1
    obtain ⟨t, ht⟩ := h1
    refine ⟨E.seq.inl t * e, ?_⟩
    rw [map_mul, hinl, ht, inv_mul_cancel_right]
  let eqv := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨K, hK, eqv.symm.toMonoidHom.comp s, fun σ => ?_⟩
  rw [← hright]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [show f (eqv.symm (s σ)) = s σ from eqv.apply_symm_apply (s σ), hs]

/-- A homomorphism out of an extension with protorus kernel: for the one-term presentation
`T = lim T`, the map `E → Eⱼ` given by the push-out condition is a homomorphism of extensions
`E → Eⱼ` whose kernel part is the identity of `T`.
Catalogue: nt-def-affine-extension-with-protorus-kernel. -/
theorem protorus_hom_one_term (T : CommAlgCat.{u} F ⥤ CommGrpCat.{u})
    (E : ProtorusAffineExtension L
      (Cone.mk T (𝟙 _) : Cone ((Functor.const (Discrete PUnit.{u + 1})).obj T))) :
    ∃ (Eⱼ : AffineExtension L (T ⋙ forget₂ CommGrpCat GrpCat))
      (φ : E.toGaloisGroupExtension.Hom Eⱼ.toGaloisGroupExtension),
      ∀ (R : Type u) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R],
        φ.kerHom R = MonoidHom.id _ := by
  obtain ⟨Eⱼ, f, hinl, hright⟩ := E.pushout_affine ⟨PUnit.unit⟩
  let φ : E.toGaloisGroupExtension.Hom Eⱼ.toGaloisGroupExtension :=
    { toMonoidHom := f
      kerHom := fun _ _ _ _ _ => MonoidHom.id _
      kerHom_natural := fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      comm_inl := hinl
      comm_rightHom := hright }
  exact ⟨Eⱼ, φ, fun _ _ _ _ _ => rfl⟩

/-- With commutative kernel `T`, every lift `e` of `σ` (not only a chosen one) acts on `T(L)` as
`σ`: `e t e⁻¹ = σ t`.
Catalogue: nt-def-affine-extension-with-protorus-kernel. -/
theorem conj_of_commutative (T : CommAlgCat.{u} F ⥤ CommGrpCat.{u})
    (E : GaloisGroupExtension L (T ⋙ forget₂ CommGrpCat GrpCat)) (e : E.E)
    (t : (T ⋙ forget₂ CommGrpCat GrpCat).obj (.of F L)) :
    e * E.seq.inl t * e⁻¹ =
      E.seq.inl (AlgebraicGroup.galoisAut L _ (E.seq.rightHom e) t) := by
  obtain ⟨e₀, he₀, hact⟩ := E.natural (E.seq.rightHom e)
  have hmem : e * e₀⁻¹ ∈ E.seq.rightHom.ker := by simp [MonoidHom.mem_ker, he₀]
  rw [← E.seq.range_inl_eq_ker_rightHom] at hmem
  obtain ⟨h, hh⟩ := hmem
  have he : e = E.seq.inl h * e₀ := by rw [hh]; group
  have hc : ∀ a b : (T ⋙ forget₂ CommGrpCat GrpCat).obj (.of F L), a * b = b * a :=
    fun a b => mul_comm (G := T.obj (.of F L)) a b
  rw [← hact t, he]
  have h3 : E.seq.inl h * e₀ * E.seq.inl t * (E.seq.inl h * e₀)⁻¹ =
      E.seq.inl h * (e₀ * E.seq.inl t * e₀⁻¹) * (E.seq.inl h)⁻¹ := by group
  rw [h3, hact t, ← map_inv, ← map_mul, ← map_mul, hc h, mul_inv_cancel_right]

end Protorus

section LocalForm

variable {F : Type u} [Field F] {L : Type u} [Field L] [Algebra F L] [Normal F L]
  (F' L' : Type u) [Field F'] [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L']
  [IsScalarTower F F' L'] [Algebra L L'] [IsScalarTower F L L']

/-- The map `Γ' → Γ` is restriction: `σ|_L` agrees with `σ` on `L ⊆ L'`.
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
theorem galoisRestrict_algebraMap (σ : L' ≃ₐ[F'] L') (x : L) :
    algebraMap L L' (GaloisGroupExtension.galoisRestrict (F := F) (L := L) F' L' σ x) =
      σ (algebraMap L L' x) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) L x

variable {T : CommAlgCat.{u} F ⥤ CommGrpCat.{u}}
  (E : GaloisGroupExtension L (T ⋙ forget₂ CommGrpCat GrpCat))

/-- The push-out square commutes: `ι_l(φ(a)) = [ι(a), 1]` in `E(l)` for `a ∈ T(L)`.
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
theorem localInl_localKerMap (a : (T ⋙ forget₂ CommGrpCat GrpCat).obj (.of F L)) :
    E.localInl F' L' (GaloisGroupExtension.localKerMap (L := L) (T := T) L' a) =
      E.localOfPullback F' L' ⟨(E.seq.inl a, 1), by
        show E.seq.rightHom (E.seq.inl a) = GaloisGroupExtension.galoisRestrict (L := L) F' L' 1
        rw [E.seq.rightHom_inl, map_one]⟩ := by
  rw [GaloisGroupExtension.localInl, GaloisGroupExtension.localOfPullback, MonoidHom.comp_apply,
    MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  apply Subgroup.subset_normalClosure
  exact ⟨a, by simp [show AlgEquiv.restrictScalars F (1 : L' ≃ₐ[F'] L') = 1 from
    AlgEquiv.ext fun _ => rfl], by simp⟩

/-- `E(l) → Γ'` is surjective (`E(l)` is an extension of the whole local group `Γ_l`).
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
theorem localProj_surjective : Function.Surjective (E.localProj F' L') := by
  intro σ
  obtain ⟨e, he⟩ :=
    E.seq.rightHom_surjective (GaloisGroupExtension.galoisRestrict (L := L) F' L' σ)
  exact ⟨E.localOfPullback F' L' ⟨(e, σ), he⟩, rfl⟩

/-- The push-out does not collapse the kernel: `T(L') → E(l)` is injective (the relations
`(φ(a)⁻¹, (ι(a), 1))` already form a normal subgroup meeting `T(L')` trivially).
Catalogue: nt-con-local-form-p-l-of-the-taniyama-affine-extension. -/
theorem localInl_injective : Function.Injective (E.localInl F' L') := by
  let ρ : (L' ≃ₐ[F'] L') →* MulAut ((T ⋙ forget₂ CommGrpCat GrpCat).obj (.of F L')) :=
    (AlgebraicGroup.galoisAut L' _).comp (AlgEquiv.restrictScalarsHom F)
  let φ := GaloisGroupExtension.localKerMap (L := L) (T := T) L'
  have hmul : ∀ x y : E.localSemidirect F' L',
      (x * y).left = x.left * ρ (x.right : E.E × (L' ≃ₐ[F'] L')).2 y.left := fun _ _ => rfl
  have hinv : ∀ x : E.localSemidirect F' L',
      x⁻¹.left = ρ ((x.right : E.E × (L' ≃ₐ[F'] L')).2)⁻¹ x.left⁻¹ := fun _ => rfl
  have hc : ∀ a b : (T ⋙ forget₂ CommGrpCat GrpCat).obj (.of F L'), a * b = b * a :=
    fun a b => mul_comm (G := T.obj (.of F L')) a b
  have hnat : ∀ (σ : L' ≃ₐ[F'] L') a, ρ σ (φ a) = φ (AlgebraicGroup.galoisAut L _
      (GaloisGroupExtension.galoisRestrict (L := L) F' L' σ) a) := by
    intro σ a
    change ((T ⋙ forget₂ CommGrpCat GrpCat).map
        (CommAlgCat.ofHom (σ.restrictScalars F).toAlgHom)).hom
        (((T ⋙ forget₂ CommGrpCat GrpCat).map
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom F L L'))).hom a) =
      ((T ⋙ forget₂ CommGrpCat GrpCat).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom F L L'))).hom
        (((T ⋙ forget₂ CommGrpCat GrpCat).map (CommAlgCat.ofHom
          (GaloisGroupExtension.galoisRestrict (L := L) F' L' σ).toAlgHom)).hom a)
    rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← Functor.map_comp, ← MonoidHom.comp_apply,
      ← GrpCat.hom_comp, ← Functor.map_comp]
    congr 3
    exact CommAlgCat.hom_ext (AlgHom.ext fun x =>
      (AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) L x).symm)
  let N : Subgroup (E.localSemidirect F' L') :=
    { carrier := {x | ∃ a, x.left = (φ a)⁻¹ ∧
        (x.right : E.E × (L' ≃ₐ[F'] L')) = (E.seq.inl a, 1)}
      one_mem' := ⟨1, by rw [map_one, inv_one]; rfl, by rw [map_one]; rfl⟩
      mul_mem' := by
        rintro x y ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
        refine ⟨a * b, ?_, ?_⟩
        · rw [hmul, ha, hb, ha', map_one, MulAut.one_apply, map_mul, mul_inv_rev, hc]
        · change (x.right : E.E × (L' ≃ₐ[F'] L')) * y.right = _
          rw [ha', hb', Prod.mk_mul_mk, map_mul, mul_one]
      inv_mem' := by
        rintro x ⟨a, ha, ha'⟩
        refine ⟨a⁻¹, ?_, ?_⟩
        · rw [hinv, ha, ha', inv_one, map_one, MulAut.one_apply, map_inv]
        · change ((x.right : E.E × (L' ≃ₐ[F'] L')))⁻¹ = _
          rw [ha', Prod.inv_mk, map_inv, inv_one] }
  have hN : N.Normal := by
    constructor
    rintro n ⟨a, ha, ha'⟩ g
    have hr : ((g * n).right : E.E × (L' ≃ₐ[F'] L')).2 =
        (g.right : E.E × (L' ≃ₐ[F'] L')).2 := by
      change ((g.right : E.E × (L' ≃ₐ[F'] L')) * n.right).2 = _
      rw [ha', Prod.snd_mul, mul_one]
    refine ⟨AlgebraicGroup.galoisAut L _ (GaloisGroupExtension.galoisRestrict (L := L) F' L'
      (g.right : E.E × (L' ≃ₐ[F'] L')).2) a, ?_, ?_⟩
    · rw [hmul, hmul, hinv, hr, ha, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        MulAut.one_apply, hc, ← mul_assoc, inv_mul_cancel, one_mul, map_inv, hnat]
    · change (g.right : E.E × (L' ≃ₐ[F'] L')) * n.right *
        (g.right : E.E × (L' ≃ₐ[F'] L'))⁻¹ = _
      rw [ha', Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_inv_cancel,
        conj_of_commutative L T E]
      have he : E.seq.rightHom (g.right : E.E × (L' ≃ₐ[F'] L')).1 =
          GaloisGroupExtension.galoisRestrict (L := L) F' L' (g.right : E.E × (L' ≃ₐ[F'] L')).2 :=
        g.right.2
      rw [he]
  have hle : Subgroup.normalClosure _ ≤ N := Subgroup.normalClosure_le_normal fun _ hx => hx
  refine (injective_iff_map_eq_one _).2 fun t ht => ?_
  rw [GaloisGroupExtension.localInl, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at ht
  obtain ⟨a, ha, ha'⟩ := hle ht
  have h1 : E.seq.inl a = 1 := (congrArg Prod.fst ha').symm
  rw [E.seq.inl_injective (h1.trans (map_one _).symm), map_one, inv_one] at ha
  exact ha

end LocalForm

end GaloisGerbe.Sanity

namespace GaloisGerbe.Sanity.Prep

section General

variable {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L]
  {G₁ G₂ : CommAlgCat.{u} F ⥤ GrpCat.{u}}

/-- A morphism `η : G₁ ⟶ G₂` of group functors commutes with the action of `Aut_F(L)`.
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
theorem galoisAut_natural (η : G₁ ⟶ G₂) (σ : L ≃ₐ[F] L) (g : G₁.obj (.of F L)) :
    (η.app _).hom (AlgebraicGroup.galoisAut L G₁ σ g) =
      AlgebraicGroup.galoisAut L G₂ σ ((η.app _).hom g) :=
  ConcreteCategory.congr_hom (η.naturality (CommAlgCat.isoMk σ).hom) g

/-- The homomorphism `E_{G₁} → E_{G₂}` of split affine extensions induced by `η : G₁ ⟶ G₂`.
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
def splitMap (η : G₁ ⟶ G₂) : (AffineExtension.split L G₁).toGaloisGroupExtension.Hom
    (AffineExtension.split L G₂).toGaloisGroupExtension where
  toMonoidHom := SemidirectProduct.map (η.app _).hom (MonoidHom.id _)
    (fun σ => MonoidHom.ext fun g => galoisAut_natural L η σ g)
  kerHom := fun R _ _ _ _ => (η.app (.of F R)).hom
  kerHom_natural := fun _ _ _ _ _ _ _ _ _ _ f g =>
    ConcreteCategory.congr_hom (η.naturality (CommAlgCat.ofHom (f.restrictScalars F))) g
  comm_inl g := SemidirectProduct.map_inl _ _ _ g
  comm_rightHom _ := rfl

variable {L}

/-- The conjugate `ad(g) ∘ φ` of a homomorphism of extensions by `g ∈ G₂(L)`.
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
def conjHom {E₁ : GaloisGroupExtension L G₁} {E₂ : GaloisGroupExtension L G₂} (φ : E₁.Hom E₂)
    (g : G₂.obj (.of F L)) : E₁.Hom E₂ where
  toMonoidHom := (MulAut.conj (E₂.seq.inl g)).toMonoidHom.comp φ.toMonoidHom
  kerHom := fun R _ _ _ _ => (MulAut.conj ((G₂.map (CommAlgCat.ofHom
    ((Algebra.ofId L R).restrictScalars F))).hom g)).toMonoidHom.comp (φ.kerHom R)
  kerHom_natural := by
    intro R S _ _ _ _ _ _ _ _ f x
    have hc : CommAlgCat.ofHom ((Algebra.ofId L R).restrictScalars F) ≫
        CommAlgCat.ofHom (f.restrictScalars F) =
        CommAlgCat.ofHom ((Algebra.ofId L S).restrictScalars F) :=
      CommAlgCat.hom_ext (AlgHom.ext fun y => f.commutes y)
    have key : (G₂.map (CommAlgCat.ofHom (f.restrictScalars F))).hom
        ((G₂.map (CommAlgCat.ofHom ((Algebra.ofId L R).restrictScalars F))).hom g) =
        (G₂.map (CommAlgCat.ofHom ((Algebra.ofId L S).restrictScalars F))).hom g := by
      rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G₂.map_comp, hc]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      φ.kerHom_natural, map_mul, map_inv, key]
  comm_inl := by
    intro x
    have hid : CommAlgCat.ofHom ((Algebra.ofId L L).restrictScalars F) = 𝟙 (CommAlgCat.of F L) :=
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, φ.comm_inl,
      map_mul, map_inv, hid, G₂.map_id, GrpCat.hom_id, MonoidHom.id_apply]
  comm_rightHom := by
    intro e
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
      map_inv, GroupExtension.rightHom_inl, φ.comm_rightHom, one_mul, inv_one, mul_one]

/-- The 2-cell `φ → ad(g) ∘ φ` given by `g`.
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
def conjTwoCell {E₁ : GaloisGroupExtension L G₁} {E₂ : GaloisGroupExtension L G₂}
    (φ : E₁.Hom E₂) (g : G₂.obj (.of F L)) : φ.TwoCell (conjHom φ g) :=
  ⟨g, fun _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end General

section Complex

/-- The Deligne torus `𝕊 = Res_{ℂ/ℝ} 𝔾_m`, `A ↦ (ℂ ⊗_ℝ A)ˣ`, as a group functor. -/
abbrev deligneTorus : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} :=
  AlgebraicTorus.weilRestrictionGm ℂ ⋙ forget₂ CommGrpCat GrpCat

/-- The regular representation `h : 𝕊 → GL(V)`, `V = ℂ` as a real plane: `z` acts on `V` by
multiplication, `(ℂ ⊗_ℝ A)ˣ → (End_ℝ ℂ ⊗_ℝ A)ˣ`.
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
def regularRep : deligneTorus ⟶ AlgebraicGroup.generalLinear (F := ℝ) ℂ where
  app A := GrpCat.ofHom (Units.map (Algebra.TensorProduct.map (Algebra.lmul ℝ ℂ)
    (AlgHom.id ℝ A) : ℂ ⊗[ℝ] A →* Module.End ℝ ℂ ⊗[ℝ] A))
  naturality A B f := by
    have h : (Algebra.TensorProduct.map (Algebra.lmul ℝ ℂ) (AlgHom.id ℝ B)).comp
        (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f.hom) =
        (Algebra.TensorProduct.map (AlgHom.id ℝ (Module.End ℝ ℂ)) f.hom).comp
          (Algebra.TensorProduct.map (Algebra.lmul ℝ ℂ) (AlgHom.id ℝ A)) := by
      rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
        AlgHom.id_comp, AlgHom.comp_id, AlgHom.id_comp]
    exact GrpCat.hom_ext (MonoidHom.ext fun x =>
      Units.ext (DFunLike.congr_fun h (Units.val (α := ℂ ⊗[ℝ] A) x)))

/-- Complex conjugation `c ⊗ 1 ∈ GL(V)(ℂ)`, `V = ℂ` as a real plane.
Catalogue: nt-con-the-split-affine-extension-e-v-of-gl-v. -/
def complexConjUnit : (AlgebraicGroup.generalLinear (F := ℝ) ℂ).obj (.of ℝ ℂ) :=
  Units.map (Algebra.TensorProduct.includeLeft :
      Module.End ℝ ℂ →ₐ[ℝ] Module.End ℝ ℂ ⊗[ℝ] ℂ).toMonoidHom
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ ℂ).symm Complex.conjAe.toLinearEquiv)

/-- The split affine extension `E_𝕊 = 𝕊(ℂ) ⋊ Gal(ℂ/ℝ)` of the Deligne torus, as an extension of
`Gal(ℂ/ℝ)` inducing the natural action (kernel `𝕊(ℂ) ≅ ℂˣ × ℂˣ`, quotient of order `2`).
Catalogue: nt-def-galois-gerbe-langlands-rapoport. -/
def deligneExt_prepWitness : GaloisGroupExtension ℂ deligneTorus :=
  (AffineExtension.split ℂ deligneTorus).toGaloisGroupExtension

/-- The split affine extension `E_V = GL(V)(ℂ) ⋊ Gal(ℂ/ℝ)`, `V = ℂ` as a real plane
(kernel `GL₂(ℂ)`).
Catalogue: nt-def-galois-gerbe-langlands-rapoport. -/
def splitGLPlane_prepWitness : AffineExtension ℂ (AlgebraicGroup.generalLinear (F := ℝ) ℂ) :=
  AffineExtension.splitGL ℂ ℂ

/-- The homomorphism `E_𝕊 → E_V` of affine extensions induced by the regular representation
`h : 𝕊 → GL(V)`, `V = ℂ`.
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
def regularRepHom_prepWitness :
    (AffineExtension.split ℂ deligneTorus).toGaloisGroupExtension.Hom
      (AffineExtension.splitGL ℂ ℂ).toGaloisGroupExtension :=
  splitMap ℂ regularRep

/-- The 2-cell `h → ad(c) ∘ h` between the homomorphism `E_𝕊 → E_V` of the regular representation
and its conjugate by complex conjugation `c ∈ GL(V)(ℂ)` (`c` does not commute with the image of
`h`, so the two homomorphisms differ).
Catalogue: nt-def-homomorphism-of-affine-extensions. -/
def regularRepTwoCell_prepWitness :
    regularRepHom_prepWitness.TwoCell (conjHom regularRepHom_prepWitness complexConjUnit) :=
  conjTwoCell regularRepHom_prepWitness complexConjUnit

end Complex

end GaloisGerbe.Sanity.Prep

