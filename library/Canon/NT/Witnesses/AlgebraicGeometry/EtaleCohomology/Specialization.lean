import Canon.AlgebraicGeometry.EtaleCohomology.Specialization
import Canon.AlgebraicGeometry.EtaleCohomology.Specialization.Sanity
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.Topology.LocallyConstant.Algebra

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.Specialization

section LocallyConstantSheaf

variable {X : Scheme.{u}} (M : AddCommGrpCat.{u})

/-- The presheaf `U ↦ LocallyConstant U M` on `X_ét`. -/
def lcPresheaf : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := .of (LocallyConstant U.unop.left M)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.left.base.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A section of `lcPresheaf M` over `V`, as a locally constant function. -/
abbrev toLC {V : X.Etale} (t : (lcPresheaf M ⋙ forget AddCommGrpCat).obj (op V)) :
    LocallyConstant V.left M :=
  t

variable {M}

/-- `f.left ≫ U.hom = V.hom` for an arrow `f : V ⟶ U` of `X_ét`. -/
theorem etale_w {U V : X.Etale} (f : V ⟶ U) : f.left ≫ U.hom = V.hom :=
  Over.w ((Etale.forget X).map f)

/-- A covering sieve of `X_ét` has, through every point of `U`, a member whose image contains
it (through the geometric point `Spec κ(u)^alg → U`). -/
theorem exists_of_mem_smallEtaleTopology {U : X.Etale} {R : Sieve U}
    (hR : R ∈ X.smallEtaleTopology U) (u : U.left) :
    ∃ (V : X.Etale) (g : V ⟶ U) (v : V.left), R g ∧ g.left v = u := by
  let Ω := AlgebraicClosure (U.left.residueField u)
  let s₀ : Spec (.of Ω) ⟶ U.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.left.residueField u) Ω)) ≫
      U.left.fromSpecResidueField u
  have hs (a : Spec (.of Ω)) : s₀ a = u := by
    simp only [s₀, Scheme.Hom.comp_apply]
    exact fromSpecResidueField_apply _ _
  let φ : (pointSmallEtale (s₀ ≫ U.hom)).fiber.obj U := Over.homMk s₀ rfl
  obtain ⟨V, g, hg, t, ht⟩ := (pointSmallEtale (s₀ ≫ U.hom)).jointly_surjective R hR φ
  let t' : Over.mk (s₀ ≫ U.hom) ⟶ (Etale.forget X).obj V := t
  refine ⟨V, g, t'.left (default : Spec (.of Ω)), hg, ?_⟩
  have := congrArg (fun m : Over.mk (s₀ ≫ U.hom) ⟶ (Etale.forget X).obj U =>
    m.left (default : Spec (.of Ω))) ht
  have h2 : (t' ≫ (Etale.forget X).map g).left (default : Spec (.of Ω)) =
      s₀ (default : Spec (.of Ω)) := this
  rw [Over.comp_left, Scheme.Hom.comp_apply] at h2
  exact h2.trans (hs _)

/-- Two arrows of `X_ét` into `U` with points over the same point: a compatible family takes
the same value at both. -/
theorem compatible_apply_eq {U : X.Etale} {R : Presieve U}
    {x : Presieve.FamilyOfElements (lcPresheaf M ⋙ forget AddCommGrpCat) R} (hx : x.Compatible)
    {Y₁ Y₂ : X.Etale} {f₁ : Y₁ ⟶ U} {f₂ : Y₂ ⟶ U} (h₁ : R f₁) (h₂ : R f₂) (y₁ : Y₁.left)
    (y₂ : Y₂.left) (h : f₁.left y₁ = f₂.left y₂) :
    toLC M (x f₁ h₁) y₁ = toLC M (x f₂ h₂) y₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback y₁ y₂ h
  let W : X.Etale := Etale.mk (pullback.fst f₁.left f₂.left ≫ Y₁.hom)
  let g₁ : W ⟶ Y₁ := (Etale.forget X).preimage (Over.homMk (pullback.fst f₁.left f₂.left) rfl)
  let g₂ : W ⟶ Y₂ := (Etale.forget X).preimage (Over.homMk (pullback.snd f₁.left f₂.left) (by
    change pullback.snd f₁.left f₂.left ≫ Y₂.hom = pullback.fst f₁.left f₂.left ≫ Y₁.hom
    rw [← etale_w f₁, ← etale_w f₂, pullback.condition_assoc]))
  have hg : g₁ ≫ f₁ = g₂ ≫ f₂ := (Etale.forget X).map_injective (Over.OverMorphism.ext (by
    simp only [Functor.map_comp, Functor.map_preimage, g₁, g₂, Over.comp_left]
    exact pullback.condition))
  have e₁ : g₁.left = pullback.fst f₁.left f₂.left := by
    change ((Etale.forget X).map g₁).left = _
    rw [Functor.map_preimage]
    rfl
  have e₂ : g₂.left = pullback.snd f₁.left f₂.left := by
    change ((Etale.forget X).map g₂).left = _
    rw [Functor.map_preimage]
    rfl
  have := congrArg (fun t : LocallyConstant W.left M => t z) (hx g₁ g₂ h₁ h₂ hg)
  change toLC M (x f₁ h₁) (g₁.left z) = toLC M (x f₂ h₂) (g₂.left z) at this
  rw [e₁, e₂] at this
  exact (congrArg (toLC M (x f₁ h₁)) hz₁).symm.trans (this.trans (congrArg _ hz₂))

theorem lcPresheaf_isSheaf : Presheaf.IsSheaf X.smallEtaleTopology (lcPresheaf M) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR x hx
  choose Y f y hf hy using exists_of_mem_smallEtaleTopology hR
  have key : ∀ {V : X.Etale} (g : V ⟶ U) (hg : R g) (v : V.left),
      toLC M (x g hg) v = toLC M (x (f (g.left v)) (hf _)) (y (g.left v)) :=
    fun g hg v => compatible_apply_eq hx hg (hf _) v _ (hy _).symm
  let s : U.left → M := fun u => toLC M (x (f u) (hf u)) (y u)
  have hs : IsLocallyConstant s := by
    intro T
    refine isOpen_iff_forall_mem_open.2 fun u hu => ?_
    refine ⟨(f u).left '' (toLC M (x (f u) (hf u)) ⁻¹' T), ?_,
      (f u).left.isOpenMap _ ((toLC M (x (f u) (hf u))).isLocallyConstant T),
      ⟨y u, hu, hy u⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    change s _ ∈ T
    rw [show s ((f u).left v) = _ from (key (f u) (hf u) v).symm]
    exact hv
  refine ⟨(⟨s, hs⟩ : LocallyConstant U.left M), fun V g hg => ?_, fun t ht => ?_⟩
  · refine LocallyConstant.ext fun v => ?_
    exact (key g hg v).symm
  · refine LocallyConstant.ext fun u => ?_
    have := congrArg (fun r : (lcPresheaf M ⋙ forget AddCommGrpCat).obj (op (Y u)) =>
      toLC M r (y u)) (ht (f u) (hf u))
    simp only at this
    change toLC M t u = s u
    rw [← hy u]
    exact this.trans (key (f u) (hf u) (y u))

/-- The map `M_X → N_X` of presheaves of locally constant functions induced by `φ : M → N`. -/
def lcPresheafMap {M N : AddCommGrpCat.{u}} (φ : M ⟶ N) :
    (lcPresheaf M : X.Etaleᵒᵖ ⥤ _) ⟶ lcPresheaf N where
  app _ := AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom φ.hom)
  naturality _ _ _ := rfl

variable (M) in
/-- The constant functions: the constant presheaf `M` into `U ↦ LocallyConstant U M`. -/
def constToLC : (Functor.const X.Etaleᵒᵖ).obj M ⟶ lcPresheaf M where
  app _ := AddCommGrpCat.ofHom LocallyConstant.constAddMonoidHom
  naturality _ _ _ := rfl

end LocallyConstantSheaf

section ZerothCohomology

variable (Y : Scheme.{u})

/-- The final object `𝟙 : Y → Y` of `Y_ét`. -/
abbrev top : Y.Etale := Etale.mk (𝟙 Y)

/-- The global-sections functor `F ↦ F(Y)` on abelian étale sheaves. -/
abbrev globalSections : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙
    (CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (op (top Y))

/-- `H⁰(Y_ét, F) ≅ F(Y)`: the zeroth étale cohomology, being the zeroth right derived functor of
`globalSections Y`, is isomorphic to the global sections functor itself. -/
def h0Iso : Y.etaleCohomology 0 ≅ globalSections Y :=
  Functor.rightDerivedZeroIsoSelf (globalSections Y)

/-- The constant sheaf `M` on `Y_ét`. -/
abbrev cst (M : AddCommGrpCat.{u}) : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj M

/-- The value at a point `y` of a global section of the constant sheaf `M`: the section is sent
to a locally constant function `Y → M` (the sheafification of the constants), evaluated at `y`. -/
def evalAt (y : Y) (M : AddCommGrpCat.{u}) : (globalSections Y).obj (cst Y M) ⟶ M :=
  (sheafifyLift Y.smallEtaleTopology (constToLC M) lcPresheaf_isSheaf).app (op (top Y)) ≫
    AddCommGrpCat.ofHom (LocallyConstant.evalAddMonoidHom y)

/-- The constant global section `m` of the constant sheaf `M`. -/
def constSection (M : AddCommGrpCat.{u}) : M ⟶ (globalSections Y).obj (cst Y M) :=
  (toSheafify Y.smallEtaleTopology ((Functor.const _).obj M)).app (op (top Y))

/-- The constant section `m` takes the value `m` at every point. -/
theorem constSection_evalAt (y : Y) (M : AddCommGrpCat.{u}) :
    constSection Y M ≫ evalAt Y y M = 𝟙 M := by
  have h := congrArg (fun η => η.app (op (top Y)))
    (toSheafify_sheafifyLift Y.smallEtaleTopology (constToLC M) lcPresheaf_isSheaf)
  simp only [NatTrans.comp_app] at h
  rw [constSection, evalAt]
  erw [← Category.assoc, h]
  rfl

theorem constSection_naturality {M N : AddCommGrpCat.{u}} (φ : M ⟶ N) :
    φ ≫ constSection Y N = constSection Y M ≫ (globalSections Y).map
      ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map φ) := by
  have h := congrArg (fun η => η.app (op (top Y)))
    (toSheafify_naturality Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).map φ))
  simp only [NatTrans.comp_app] at h
  exact h

theorem evalAt_naturality (y : Y) {M N : AddCommGrpCat.{u}} (φ : M ⟶ N) :
    (globalSections Y).map ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map φ) ≫
      evalAt Y y N = evalAt Y y M ≫ φ := by
  have h1 := sheafifyMap_sheafifyLift Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).map φ)
    (constToLC N) lcPresheaf_isSheaf
  have h2 : (Functor.const Y.Etaleᵒᵖ).map φ ≫ constToLC N = constToLC M ≫ lcPresheafMap φ := rfl
  rw [h2] at h1
  erw [sheafifyLift_comp Y.smallEtaleTopology (constToLC M) lcPresheaf_isSheaf (lcPresheafMap φ)
    lcPresheaf_isSheaf] at h1
  have h3 := congrArg (fun η => η.app (op (top Y))) h1
  simp only [NatTrans.comp_app] at h3
  rw [evalAt, evalAt]
  exact (reassoc_of% h3) (AddCommGrpCat.ofHom (LocallyConstant.evalAddMonoidHom y))

end ZerothCohomology

section Specialization

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The `ℤ_ℓ`-action on `Hⁱ_ét(X, Fₙ)` is the `ℕ`-action of the `ℤ/ℓⁿ⁺¹`-reduction. -/
theorem levelModule_smul {X : Scheme.{u}} (S : X.EllAdicSystem ℓ) (i n : ℕ) (c : ℤ_[ℓ])
    (x : (X.etaleCohomology i).obj (S.obj n)) :
    (letI := S.levelModule i n; c • x) = (PadicInt.toZModPow (p := ℓ) (n + 1) c).val • x := by
  let _ := AddCommGroup.zmodModule (S.pow_succ_nsmul_etaleCohomology i n)
  change (PadicInt.toZModPow (n + 1) c) • x = _
  conv_lhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (n + 1) c)]
  exact Nat.cast_smul_eq_nsmul _ _ _

/-- An additive map `Hⁱ_ét(X, Fₙ) → Hⁱ_ét(Y, Gₙ)` is `ℤ_ℓ`-linear. -/
def levelLinear {X Y : Scheme.{u}} (S : X.EllAdicSystem ℓ) (T : Y.EllAdicSystem ℓ) (i n : ℕ)
    (g : (X.etaleCohomology i).obj (S.obj n) ⟶ (Y.etaleCohomology i).obj (T.obj n)) :
    letI := S.levelModule i n
    letI := T.levelModule i n
    (X.etaleCohomology i).obj (S.obj n) →ₗ[ℤ_[ℓ]] (Y.etaleCohomology i).obj (T.obj n) :=
  letI := S.levelModule i n
  letI := T.levelModule i n
  { toFun := g
    map_add' := map_add g.hom
    map_smul' := fun c x => by
      rw [RingHom.id_apply, levelModule_smul, levelModule_smul]
      exact map_nsmul g.hom _ _ }

variable (ℓ) {Y : Scheme.{u}} (y : Y) (Z : Scheme.{u})

/-- `ℤ/ℓⁿ`, the coefficients at level `n`. -/
abbrev coeff (n : ℕ) : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n)))

/-- Evaluation at `y` on `Γ(Y, ℤ/ℓⁿ)`. -/
def evalLevel (n : ℕ) :
    (globalSections Y).obj ((Y.constantEllAdicSystem ℓ).obj n) ⟶ coeff ℓ n :=
  evalAt Y y _

/-- The constant sections `ℤ/ℓⁿ → Γ(Z, ℤ/ℓⁿ)`. -/
def constLevel (n : ℕ) :
    coeff ℓ n ⟶ (globalSections Z).obj ((Z.constantEllAdicSystem ℓ).obj n) :=
  constSection Z _

omit [Fact ℓ.Prime] in
theorem constLevel_evalLevel (n : ℕ) : constLevel ℓ Y n ≫ evalLevel ℓ y n = 𝟙 _ :=
  constSection_evalAt Y y _

/-- The level-`n` specialization `H⁰(Y, ℤ/ℓⁿ) → H⁰(Z, ℤ/ℓⁿ)`: evaluate at `y`, then take the
constant class. -/
def spLevel (n : ℕ) :
    (Y.etaleCohomology 0).obj ((Y.constantEllAdicSystem ℓ).obj n) ⟶
      (Z.etaleCohomology 0).obj ((Z.constantEllAdicSystem ℓ).obj n) :=
  (h0Iso Y).hom.app _ ≫ evalLevel ℓ y n ≫ constLevel ℓ Z n ≫ (h0Iso Z).inv.app _

omit [Fact ℓ.Prime] in
/-- The reduction `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ`, the transition map of the constant system. -/
def red (n : ℕ) : AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ (n + 1)))) ⟶
    AddCommGrpCat.of (ULift.{u} (ZMod (ℓ ^ n))) :=
  AddCommGrpCat.ofHom <| (AddEquiv.ulift.symm : ZMod (ℓ ^ n) ≃+ _).toAddMonoidHom.comp <|
    (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))).toAddMonoidHom.comp
      AddEquiv.ulift.toAddMonoidHom

omit [Fact ℓ.Prime] in
theorem constantEllAdicSystem_π (X : Scheme.{u}) (n : ℕ) :
    (X.constantEllAdicSystem ℓ).π n =
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (red ℓ n) :=
  rfl

omit [Fact ℓ.Prime] in
theorem spLevel_naturality (n : ℕ) :
    (Y.etaleCohomology 0).map ((Y.constantEllAdicSystem ℓ).π n) ≫ spLevel ℓ y Z n =
      spLevel ℓ y Z (n + 1) ≫ (Z.etaleCohomology 0).map ((Z.constantEllAdicSystem ℓ).π n) := by
  have e1 := (h0Iso Y).hom.naturality ((Y.constantEllAdicSystem ℓ).π n)
  have e2 := evalAt_naturality Y y (red ℓ n)
  have e3 := constSection_naturality Z (red ℓ n)
  have e4 := (h0Iso Z).inv.naturality ((Z.constantEllAdicSystem ℓ).π n)
  rw [constantEllAdicSystem_π] at e1 e4 ⊢
  simp only [spLevel, evalLevel, constLevel, Category.assoc]
  erw [reassoc_of% e1, reassoc_of% e2, reassoc_of% e3, e4]
  rfl

omit [Fact ℓ.Prime] in
/-- `sp` sends the constant class `m` of `H⁰(Y, ℤ/ℓⁿ)` to the constant class `m` of
`H⁰(Z, ℤ/ℓⁿ)`: in degree `0` it is the restriction isomorphism of connected fibres. -/
theorem spLevel_constClass (n : ℕ) :
    constLevel ℓ Y n ≫ (h0Iso Y).inv.app _ ≫ spLevel ℓ y Z n =
      constLevel ℓ Z n ≫ (h0Iso Z).inv.app _ := by
  simp only [spLevel, Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% (constLevel_evalLevel ℓ y n)]

omit [Fact ℓ.Prime] in
/-- Read at a point `z` of `Z`, the specialization of the constant class `m` is `m`. -/
theorem evalLevel_spLevel_constClass (z : Z) (n : ℕ) :
    constLevel ℓ Y n ≫ (h0Iso Y).inv.app _ ≫ spLevel ℓ y Z n ≫ (h0Iso Z).hom.app _ ≫
      evalLevel ℓ z n = 𝟙 _ := by
  rw [reassoc_of% (spLevel_constClass ℓ y Z n), Iso.inv_hom_id_app_assoc]
  exact constLevel_evalLevel ℓ z n

/-- The level-`n` specialization is not zero for `n ≥ 1` when `Z` has a point. -/
theorem spLevel_ne_zero (z : Z) {n : ℕ} (hn : 1 ≤ n) : spLevel ℓ y Z n ≠ 0 := by
  intro h
  have h1 := evalLevel_spLevel_constClass ℓ y Z z n
  have h2 := congrArg (fun g => (g.hom (ULift.up 1)).down) h1
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, h, AddCommGrpCat.hom_zero,
    AddMonoidHom.zero_apply, map_zero, AddCommGrpCat.hom_id, AddMonoidHom.id_apply] at h2
  have : Fact (1 < ℓ ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : ℓ.Prime).one_lt⟩
  exact zero_ne_one h2

/-- The specialization map `H⁰(Y, ℤ_ℓ) → H⁰(Z, ℤ_ℓ)` on the inverse limits. -/
def spIntegral :
    (Y.constantEllAdicSystem ℓ).cohomology 0 ⟶ (Z.constantEllAdicSystem ℓ).cohomology 0 :=
  limMap (NatTrans.ofOpSequence
    (fun n =>
      letI := (Y.constantEllAdicSystem ℓ).levelModule 0 n
      letI := (Z.constantEllAdicSystem ℓ).levelModule 0 n
      ModuleCat.ofHom (levelLinear _ _ 0 n (spLevel ℓ y Z n)))
    (fun n => by
      simp only [EllAdicSystem.cohomologyDiagram, Functor.ofOpSequence_map_homOfLE_succ]
      ext x
      exact congrArg (fun g => g.hom x) (spLevel_naturality ℓ y Z n)))

/-- The specialization map `H⁰(Y, ℚ_ℓ) → H⁰(Z, ℚ_ℓ)`: `ℚ_ℓ ⊗ spIntegral`. -/
def spRational :
    (Y.constantEllAdicSystem ℓ).rationalCohomology 0 →ₗ[ℚ_[ℓ]]
      (Z.constantEllAdicSystem ℓ).rationalCohomology 0 :=
  LinearMap.baseChange ℚ_[ℓ] (spIntegral ℓ y Z).hom

end Specialization

section NonZero

variable (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{0}} (y : Y) {Z : Scheme.{0}} (W : Scheme.{0})

/-- The constant class `1 ∈ H⁰(W, ℤ/ℓⁿ)`. -/
def clsLevel (n : ℕ) : (W.etaleCohomology 0).obj ((W.constantEllAdicSystem ℓ).obj n) :=
  (constLevel ℓ W n ≫ (h0Iso W).inv.app _).hom (ULift.up 1)

omit [Fact ℓ.Prime] in
theorem map_clsLevel (n : ℕ) :
    ((W.etaleCohomology 0).map ((W.constantEllAdicSystem ℓ).π n)).hom (clsLevel ℓ W (n + 1)) =
      clsLevel ℓ W n := by
  have e1 := (h0Iso W).inv.naturality ((W.constantEllAdicSystem ℓ).π n)
  have e2 := constSection_naturality W (red ℓ n)
  have hr : (red ℓ n).hom (ULift.up 1) = ULift.up 1 := by
    change ULift.up ((ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))) 1) = ULift.up 1
    rw [map_one]
  have key : constLevel ℓ W (n + 1) ≫ (h0Iso W).inv.app _ ≫
      (W.etaleCohomology 0).map ((W.constantEllAdicSystem ℓ).π n) =
      red ℓ n ≫ constLevel ℓ W n ≫ (h0Iso W).inv.app _ := by
    rw [← e1]
    exact ((reassoc_of% e2) ((h0Iso W).inv.app _)).symm
  have h := congrArg (fun g => g.hom (ULift.up 1)) key
  refine h.trans ?_
  change (constLevel ℓ W n ≫ (h0Iso W).inv.app _).hom ((red ℓ n).hom (ULift.up 1)) = _
  rw [hr]
  rfl

/-- The cone `c ↦ (c · 1)ₙ` over `n ↦ H⁰(W, ℤ/ℓⁿ)`. -/
def unitCone : Cone ((W.constantEllAdicSystem ℓ).cohomologyDiagram 0) where
  pt := ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]
  π := NatTrans.ofOpSequence
    (fun n =>
      letI := (W.constantEllAdicSystem ℓ).levelModule 0 n
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ_[ℓ] _ (clsLevel ℓ W n)))
    (fun n => by
      simp only [EllAdicSystem.cohomologyDiagram, Functor.ofOpSequence_map_homOfLE_succ,
        Functor.const_obj_map]
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change (letI := (W.constantEllAdicSystem ℓ).levelModule 0 n;
          (1 : ℤ_[ℓ]) • clsLevel ℓ W n) =
        (W.constantEllAdicSystem ℓ).levelMap 0 n
          (letI := (W.constantEllAdicSystem ℓ).levelModule 0 (n + 1);
            (1 : ℤ_[ℓ]) • clsLevel ℓ W (n + 1))
      rw [one_smul, one_smul]
      exact (map_clsLevel ℓ W n).symm)

/-- The `ℤ_ℓ`-line of constant classes `ℤ_ℓ → H⁰(W, ℤ_ℓ)`. -/
def unitClass : ModuleCat.of ℤ_[ℓ] ℤ_[ℓ] ⟶ (W.constantEllAdicSystem ℓ).cohomology 0 :=
  limit.lift _ (unitCone ℓ W)

theorem unitClass_π (j : ℕᵒᵖ) :
    unitClass ℓ W ≫ limit.π ((W.constantEllAdicSystem ℓ).cohomologyDiagram 0) j =
      (unitCone ℓ W).π.app j :=
  limit.lift_π _ _

/-- `sp` sends the constant class to the constant class in `H⁰(-, ℤ_ℓ)`. -/
theorem unitClass_spIntegral : unitClass ℓ Y ≫ spIntegral ℓ y Z = unitClass ℓ Z := by
  refine limit.hom_ext fun n => ?_
  rw [unitClass, unitClass, spIntegral]
  erw [Category.assoc, limMap_π, limit.lift_π_assoc, limit.lift_π]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (letI := (Z.constantEllAdicSystem ℓ).levelModule 0 n.unop;
    (spLevel ℓ y Z n.unop).hom
      (letI := (Y.constantEllAdicSystem ℓ).levelModule 0 n.unop; (1 : ℤ_[ℓ]) • clsLevel ℓ Y n.unop))
    = (letI := (Z.constantEllAdicSystem ℓ).levelModule 0 n.unop;
      (1 : ℤ_[ℓ]) • clsLevel ℓ Z n.unop)
  rw [one_smul, one_smul, clsLevel, clsLevel, ← AddCommGrpCat.comp_apply]
  exact congrArg (fun g => g.hom (ULift.up 1)) (spLevel_constClass ℓ y Z n.unop)

/-- The constant classes form a line: `unitClass` is injective when `W` has a point. -/
theorem unitClass_injective (w : W) : Function.Injective (unitClass ℓ W).hom := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have h1 : (limit.π ((W.constantEllAdicSystem ℓ).cohomologyDiagram 0) (op n)).hom
      ((unitClass ℓ W).hom c) = 0 := by
    rw [hc]
    exact map_zero _
  change ((unitClass ℓ W) ≫ limit.π _ (op n)).hom c = 0 at h1
  rw [unitClass_π] at h1
  change (letI := (W.constantEllAdicSystem ℓ).levelModule 0 n; c • clsLevel ℓ W n) = 0 at h1
  rw [levelModule_smul] at h1
  have h2 := congrArg ((h0Iso W).hom.app _ ≫ evalLevel ℓ w n).hom h1
  rw [map_zero, map_nsmul, clsLevel, ← AddCommGrpCat.comp_apply] at h2
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, constLevel_evalLevel,
    CategoryTheory.id_apply] at h2
  have h3 : (PadicInt.toZModPow (p := ℓ) (n + 1) c).val • (1 : ZMod (ℓ ^ n)) = 0 :=
    congrArg ULift.down h2
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_val, PadicInt.cast_toZModPow _ _ (by omega)] at h3
  rw [h3, map_zero]

/-- `ℚ_ℓ ⊗ -` keeps `unitClass` injective (`ℚ_ℓ` is flat over `ℤ_ℓ`). -/
theorem baseChange_unitClass_injective (w : W) :
    Function.Injective (LinearMap.baseChange ℚ_[ℓ] (unitClass ℓ W).hom) := by
  have : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  rw [LinearMap.baseChange_eq_ltensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (unitClass_injective ℓ W w)

/-- `sp : H⁰(Y, ℚ_ℓ) → H⁰(Z, ℚ_ℓ)` is not the zero map when `Z` has a point: it sends the
constant class `1 ⊗ 1` to the constant class, which is not zero. -/
theorem spRational_ne_zero (z : Z) : spRational ℓ y Z ≠ 0 := by
  intro h
  have h1 := congrArg (fun g => g ((1 : ℚ_[ℓ]) ⊗ₜ (unitClass ℓ Y).hom 1)) h
  simp only [spRational, LinearMap.baseChange_tmul, LinearMap.zero_apply] at h1
  rw [← ModuleCat.comp_apply, unitClass_spIntegral] at h1
  have h2 : (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (1 : ℤ_[ℓ]) = 0 := by
    apply baseChange_unitClass_injective ℓ Z z
    rw [LinearMap.baseChange_tmul, map_zero]
    exact h1
  have h3 := congrArg (TensorProduct.rid ℤ_[ℓ] ℚ_[ℓ]) h2
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at h3
  exact one_ne_zero h3

end NonZero

section Trait

/-- `ℤ_[p]` is a Henselian local ring (Hensel's lemma, from `𝔪`-adic completeness). -/
instance henselianLocalRing_padicInt (p : ℕ) [Fact p.Prime] : HenselianLocalRing ℤ_[p] :=
  { toIsLocalRing := inferInstance
    is_henselian := fun f hf a₀ h₁ h₂ => HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _) }

/-- The trait `S = Spec ℤ₃`. -/
abbrev trait : Scheme.{0} := Spec (.of ℤ_[3])

/-- The special fibre `X_s = X ×_S Spec 𝔽₃` of `X = S`. -/
abbrev specialFibre : Scheme.{0} :=
  pullback (𝟙 trait) (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[3])))

/-- The geometric generic fibre `X_η̄ = X ×_S Spec ℚ̄₃` of `X = S`. -/
abbrev geometricGenericFibre : Scheme.{0} :=
  pullback (𝟙 trait) (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[3] (AlgebraicClosure ℚ_[3]))))

/-- The closed point of `X_s`. -/
def closedPoint : specialFibre :=
  pullback.lift (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[3]))) (𝟙 _)
    (by simp only [Category.comp_id, Category.id_comp]) default

/-- A point of `X_η̄`. -/
def genericPoint : geometricGenericFibre :=
  pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[3] (AlgebraicClosure ℚ_[3])))) (𝟙 _)
    (by simp only [Category.comp_id, Category.id_comp]) default

end Trait

/-- The specialization data (4.2.1)–(4.2.2) of `X = S = Spec ℤ₃` over the Henselian trait `ℤ₃`,
`K = ℚ₃`, `K̄ = ℚ̄₃`, `ℓ = 2 ≠ 3`, in degree `i = 0`: `sp : H⁰(X_s, ℚ₂) → H⁰(X_η̄, ℚ₂)` is the
restriction isomorphism (a class is read at the closed point of `X_s` and sent to the constant
class of `X_η̄`, `spRational`), and the inertia group of `ℚ̄₃/ℚ₃` acts on `H⁰(X_η̄, ℚ₂) = ℚ₂`
trivially (transport of structure fixes constant classes). Deligne, Weil I, (4.2), in degree 0
for the constant family; `specializationDataPadic_sp_ne_zero`: `sp` is not the zero map. -/
def specializationDataPadic :
    Hom.SpecializationData (𝟙 (Spec (.of ℤ_[3]))) ℚ_[3] (AlgebraicClosure ℚ_[3]) 2 0 where
  sp := spRational 2 closedPoint geometricGenericFibre
  ρ := 1
  ρ_sp _ _ := rfl

/-- The specialization map of `specializationDataPadic` is not zero: it sends the constant
class of `H⁰(X_s, ℚ₂)` to the (non-zero) constant class of `H⁰(X_η̄, ℚ₂)`. -/
theorem specializationDataPadic_sp_ne_zero : specializationDataPadic.sp ≠ 0 :=
  spRational_ne_zero 2 closedPoint genericPoint

section LCIso

variable {X : Scheme.{u}} (M : AddCommGrpCat.{u})

/-- The open piece `W ↪ U` of an object `U` of `X_ét`, as an arrow of `X_ét`. -/
def openArrow {U : X.Etale} (W : U.left.Opens) : Etale.mk (W.ι ≫ U.hom) ⟶ U :=
  (Etale.forget X).preimage (Over.homMk W.ι rfl)

theorem openArrow_left {U : X.Etale} (W : U.left.Opens) : (openArrow W).left = W.ι := by
  change ((Etale.forget X).map (openArrow W)).left = _
  rw [openArrow, Functor.map_preimage]
  rfl

/-- An object of `X_ét` with no points is covered by the empty sieve. -/
theorem bot_mem_smallEtaleTopology {U : X.Etale} (hU : IsEmpty U.left) :
    (⊥ : Sieve U) ∈ X.smallEtaleTopology U := by
  have h := (ofArrows_mem_smallEtaleTopology_iff (Z := (fun i => i.elim : PEmpty.{u + 1} → X.Etale))
    (W := U) (fun i => i.elim)).2 (by
      ext u
      exact hU.elim u)
  refine X.smallEtaleTopology.superset_covering ?_ h
  rintro _ _ ⟨_, _, _, ⟨i⟩, _⟩
  exact i.elim

instance constToLC_isLocallyInjective :
    Presheaf.IsLocallyInjective X.smallEtaleTopology (constToLC M) where
  equalizerSieve_mem {U} x y h := by
    by_cases hxy : x = y
    · subst hxy
      rw [Presheaf.equalizerSieve_self_eq_top]
      exact X.smallEtaleTopology.top_mem _
    · refine X.smallEtaleTopology.superset_covering bot_le (bot_mem_smallEtaleTopology ?_)
      refine ⟨fun u => hxy ?_⟩
      exact congrArg (fun t : LocallyConstant U.unop.left M => t u) h

instance constToLC_isLocallySurjective :
    Presheaf.IsLocallySurjective X.smallEtaleTopology (constToLC M) where
  imageSieve_mem {U} s := by
    let s' : LocallyConstant U.left M := s
    let W : U.left → U.left.Opens := fun u => ⟨s' ⁻¹' {s' u}, s'.isLocallyConstant _⟩
    have h := (ofArrows_mem_smallEtaleTopology_iff (fun u => openArrow (W u))).2 (by
      refine Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 ⟨u, ?_⟩
      rw [openArrow_left]
      exact ⟨⟨u, rfl⟩, rfl⟩)
    refine X.smallEtaleTopology.superset_covering ?_ h
    rintro _ _ ⟨_, g, _, ⟨u⟩, rfl⟩
    refine Sieve.downward_closed _ ?_ g
    refine ⟨s' u, LocallyConstant.ext fun w => ?_⟩
    change s' u = s' ((openArrow (W u)).left w)
    rw [openArrow_left]
    exact w.2.symm

/-- The comparison `M_X → (U ↦ LocallyConstant U M)` of sheaves. -/
abbrev lcSheaf (X : Scheme.{u}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨lcPresheaf M, lcPresheaf_isSheaf⟩

def cstToLC (X : Scheme.{u}) : cst X M ⟶ lcSheaf M X :=
  ⟨sheafifyLift X.smallEtaleTopology (constToLC M) lcPresheaf_isSheaf⟩

instance (X : Scheme.{u}) : IsIso (cstToLC M X) := by
  refine (Sheaf.isLocallyBijective_iff_isIso (cstToLC M X)).1 ?_
  let g : sheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj M) ⟶ lcPresheaf M :=
    (cstToLC M X).hom
  have fac : toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj M) ≫ g =
      constToLC M :=
    toSheafify_sheafifyLift X.smallEtaleTopology (constToLC M) lcPresheaf_isSheaf
  have i2 : Presheaf.IsLocallySurjective X.smallEtaleTopology
      (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj M)) := inferInstance
  exact ⟨@Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fac inferInstance i2,
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac _ fac⟩

end LCIso

section Pull

variable (Y : Scheme.{u})

/-- `Γ(Y, M_Y) ≅ LocallyConstant Y M`. -/
def lcIso (M : AddCommGrpCat.{u}) :
    (globalSections Y).obj (cst Y M) ≅ AddCommGrpCat.of (LocallyConstant Y M) :=
  ((sheafToPresheaf _ _).mapIso (asIso (cstToLC M Y))).app (op (top Y))

theorem lcIso_hom_eval (y : Y) (M : AddCommGrpCat.{u}) :
    (lcIso Y M).hom ≫ AddCommGrpCat.ofHom (LocallyConstant.evalAddMonoidHom y) = evalAt Y y M :=
  rfl

theorem constSection_lcIso (M : AddCommGrpCat.{u}) :
    constSection Y M ≫ (lcIso Y M).hom = AddCommGrpCat.ofHom LocallyConstant.constAddMonoidHom := by
  have h := congrArg (fun η => η.app (op (top Y)))
    (toSheafify_sheafifyLift Y.smallEtaleTopology (constToLC M) lcPresheaf_isSheaf)
  simp only [NatTrans.comp_app] at h
  exact h

theorem lcIso_naturality {M N : AddCommGrpCat.{u}} (φ : M ⟶ N) :
    (globalSections Y).map ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map φ) ≫
      (lcIso Y N).hom =
      (lcIso Y M).hom ≫ AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom φ.hom) := by
  have h1 := sheafifyMap_sheafifyLift Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).map φ)
    (constToLC N) lcPresheaf_isSheaf
  have h2 : (Functor.const Y.Etaleᵒᵖ).map φ ≫ constToLC N = constToLC M ≫ lcPresheafMap φ := rfl
  rw [h2] at h1
  erw [sheafifyLift_comp Y.smallEtaleTopology (constToLC M) lcPresheaf_isSheaf (lcPresheafMap φ)
    lcPresheaf_isSheaf] at h1
  exact congrArg (fun η => η.app (op (top Y))) h1

/-- Pull-back of locally constant functions along `g : Y ⟶ Y`. -/
def comapLC (g : Y ⟶ Y) (M : AddCommGrpCat.{u}) :
    AddCommGrpCat.of (LocallyConstant Y M) ⟶ AddCommGrpCat.of (LocallyConstant Y M) :=
  AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom g.base.hom)

/-- Pull-back along `g : Y ⟶ Y` on `Γ(Y, M_Y)`, through `Γ(Y, M_Y) ≅ LocallyConstant Y M`. -/
def pullSections (g : Y ⟶ Y) (M : AddCommGrpCat.{u}) :
    (globalSections Y).obj (cst Y M) ⟶ (globalSections Y).obj (cst Y M) :=
  (lcIso Y M).hom ≫ comapLC Y g M ≫ (lcIso Y M).inv

theorem pullSections_id (M : AddCommGrpCat.{u}) : pullSections Y (𝟙 Y) M = 𝟙 _ := by
  have : comapLC Y (𝟙 Y) M = 𝟙 _ := rfl
  rw [pullSections, this, Category.id_comp, Iso.hom_inv_id]

theorem pullSections_comp (g h : Y ⟶ Y) (M : AddCommGrpCat.{u}) :
    pullSections Y (g ≫ h) M = pullSections Y h M ≫ pullSections Y g M := by
  have : comapLC Y (g ≫ h) M = comapLC Y h M ≫ comapLC Y g M := rfl
  simp only [pullSections, this, Category.assoc, Iso.inv_hom_id_assoc]

theorem constSection_pullSections (g : Y ⟶ Y) (M : AddCommGrpCat.{u}) :
    constSection Y M ≫ pullSections Y g M = constSection Y M := by
  rw [pullSections, reassoc_of% (constSection_lcIso Y M)]
  have : AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom : M →+ LocallyConstant Y M) ≫
      comapLC Y g M =
      AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom : M →+ LocallyConstant Y M) := rfl
  rw [reassoc_of% this, ← constSection_lcIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem pullSections_naturality (g : Y ⟶ Y) {M N : AddCommGrpCat.{u}} (φ : M ⟶ N) :
    (globalSections Y).map ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map φ) ≫
      pullSections Y g N =
      pullSections Y g M ≫
        (globalSections Y).map ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map φ) := by
  have e := lcIso_naturality Y φ
  have e' : (lcIso Y M).inv ≫
      (globalSections Y).map ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map φ) =
      AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom φ.hom) ≫ (lcIso Y N).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
    rfl
  have c : comapLC Y g M ≫ AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom φ.hom) =
      AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom φ.hom) ≫ comapLC Y g N := rfl
  simp only [pullSections, Category.assoc]
  rw [e', reassoc_of% c]
  have e2 := e =≫ (comapLC Y g N ≫ (lcIso Y N).inv)
  simpa only [Category.assoc] using e2

end Pull

section PullCohomology

variable (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{u})

/-- `H⁰(Y, ℤ/ℓⁿ) ≅ Γ(Y, ℤ/ℓⁿ)`. -/
abbrev h0Level (n : ℕ) :
    (Y.etaleCohomology 0).obj ((Y.constantEllAdicSystem ℓ).obj n) ≅
      (globalSections Y).obj (cst Y (coeff ℓ n)) :=
  (h0Iso Y).app _

/-- Pull-back along `g : Y ⟶ Y` on `H⁰(Y, ℤ/ℓⁿ)`. -/
def pullLevel (g : Y ⟶ Y) (n : ℕ) :
    (Y.etaleCohomology 0).obj ((Y.constantEllAdicSystem ℓ).obj n) ⟶
      (Y.etaleCohomology 0).obj ((Y.constantEllAdicSystem ℓ).obj n) :=
  (h0Level ℓ Y n).hom ≫ pullSections Y g (coeff ℓ n) ≫ (h0Level ℓ Y n).inv

omit [Fact ℓ.Prime] in
theorem pullLevel_naturality (g : Y ⟶ Y) (n : ℕ) :
    (Y.etaleCohomology 0).map ((Y.constantEllAdicSystem ℓ).π n) ≫ pullLevel ℓ Y g n =
      pullLevel ℓ Y g (n + 1) ≫ (Y.etaleCohomology 0).map ((Y.constantEllAdicSystem ℓ).π n) := by
  have e1 := (h0Iso Y).hom.naturality ((Y.constantEllAdicSystem ℓ).π n)
  have e2 := pullSections_naturality Y g (red ℓ n)
  have e4 := (h0Iso Y).inv.naturality ((Y.constantEllAdicSystem ℓ).π n)
  rw [constantEllAdicSystem_π] at e1 e4 ⊢
  simp only [pullLevel, Category.assoc]
  erw [reassoc_of% e1, reassoc_of% e2, e4]
  rfl

omit [Fact ℓ.Prime] in
theorem pullLevel_id (n : ℕ) : pullLevel ℓ Y (𝟙 Y) n = 𝟙 _ := by
  rw [pullLevel, pullSections_id, Category.id_comp, Iso.hom_inv_id]

omit [Fact ℓ.Prime] in
theorem pullLevel_comp (g h : Y ⟶ Y) (n : ℕ) :
    pullLevel ℓ Y (g ≫ h) n = pullLevel ℓ Y h n ≫ pullLevel ℓ Y g n := by
  simp only [pullLevel, pullSections_comp, Category.assoc, Iso.inv_hom_id_assoc]

omit [Fact ℓ.Prime] in
theorem spLevel_pullLevel {Z : Scheme.{u}} (z : Z) (g : Y ⟶ Y) (n : ℕ) :
    spLevel ℓ z Y n ≫ pullLevel ℓ Y g n = spLevel ℓ z Y n := by
  have e := constSection_pullSections Y g (coeff ℓ n) =≫ (h0Level ℓ Y n).inv
  rw [Category.assoc] at e
  have hsp : spLevel ℓ z Y n = (h0Iso Z).hom.app _ ≫ evalLevel ℓ z n ≫
      constSection Y (coeff ℓ n) ≫ (h0Level ℓ Y n).inv := rfl
  rw [hsp, pullLevel]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [e]

/-- Pull-back along `g : Y ⟶ Y` on `H⁰(Y, ℤ_ℓ)`. -/
def pullIntegral (g : Y ⟶ Y) :
    (Y.constantEllAdicSystem ℓ).cohomology 0 ⟶ (Y.constantEllAdicSystem ℓ).cohomology 0 :=
  limMap (NatTrans.ofOpSequence
    (fun n =>
      letI := (Y.constantEllAdicSystem ℓ).levelModule 0 n
      ModuleCat.ofHom (levelLinear _ _ 0 n (pullLevel ℓ Y g n)))
    (fun n => by
      simp only [EllAdicSystem.cohomologyDiagram, Functor.ofOpSequence_map_homOfLE_succ]
      ext x
      exact congrArg (fun g => g.hom x) (pullLevel_naturality ℓ Y g n)))

theorem pullIntegral_π (g : Y ⟶ Y) (j : ℕᵒᵖ) :
    pullIntegral ℓ Y g ≫ limit.π ((Y.constantEllAdicSystem ℓ).cohomologyDiagram 0) j =
      limit.π ((Y.constantEllAdicSystem ℓ).cohomologyDiagram 0) j ≫
        (letI := (Y.constantEllAdicSystem ℓ).levelModule 0 j.unop
        ModuleCat.ofHom (levelLinear _ _ 0 j.unop (pullLevel ℓ Y g j.unop))) :=
  limMap_π _ _

theorem pullIntegral_id : pullIntegral ℓ Y (𝟙 Y) = 𝟙 _ := by
  refine limit.hom_ext fun j => ?_
  erw [pullIntegral_π, Category.id_comp]
  conv_rhs => rw [← Category.comp_id (limit.π _ j)]
  congr 1
  rw [pullLevel_id]
  rfl

theorem pullIntegral_comp (g h : Y ⟶ Y) :
    pullIntegral ℓ Y (g ≫ h) = pullIntegral ℓ Y h ≫ pullIntegral ℓ Y g := by
  refine limit.hom_ext fun j => ?_
  erw [pullIntegral_π, Category.assoc, pullIntegral_π, ← Category.assoc, pullIntegral_π,
    Category.assoc]
  congr 1
  rw [pullLevel_comp]
  rfl

theorem spIntegral_pullIntegral {Z : Scheme.{u}} (z : Z) (g : Y ⟶ Y) :
    spIntegral ℓ z Y ≫ pullIntegral ℓ Y g = spIntegral ℓ z Y := by
  refine limit.hom_ext fun j => ?_
  erw [Category.assoc, pullIntegral_π, spIntegral]
  erw [limMap_π_assoc, limMap_π]
  congr 1
  ext x
  have := congrArg (fun k => k.hom x) (spLevel_pullLevel ℓ Y z g j.unop)
  exact this

/-- Pull-back along `g : Y ⟶ Y` on `H⁰(Y, ℚ_ℓ)`: `ℚ_ℓ ⊗ pullIntegral`. -/
def pullRational (g : Y ⟶ Y) :
    (Y.constantEllAdicSystem ℓ).rationalCohomology 0 →ₗ[ℚ_[ℓ]]
      (Y.constantEllAdicSystem ℓ).rationalCohomology 0 :=
  LinearMap.baseChange ℚ_[ℓ] (pullIntegral ℓ Y g).hom

theorem pullRational_spRational {Z : Scheme.{u}} (z : Z) (g : Y ⟶ Y) (x) :
    pullRational ℓ Y g (spRational ℓ z Y x) = spRational ℓ z Y x := by
  rw [pullRational, spRational, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    ← ModuleCat.hom_comp, spIntegral_pullIntegral]

end PullCohomology

section Transport

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (K Kbar : Type u)
  [Field K] [Field Kbar] [Algebra A K] [Algebra K Kbar] [Algebra A Kbar] [IsScalarTower A K Kbar]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- The action of `Gal(K̄/K)` on `H⁰(X_η̄, ℚ_ℓ)` by transport of structure: `σ` acts by
pull-back along `1 × Spec σ` (`Hom.geometricGenericFiberAction`), through
`H⁰(X_η̄, ℤ/ℓⁿ) ≅ LocallyConstant X_η̄ (ℤ/ℓⁿ)`. -/
def transportRep : Representation ℚ_[ℓ] Gal(Kbar/K)
    (((pullback f (Spec.map (CommRingCat.ofHom (algebraMap A Kbar)))).constantEllAdicSystem
      ℓ).rationalCohomology 0) where
  toFun σ := pullRational ℓ _ (f.geometricGenericFiberAction σ)
  map_one' := by
    rw [Hom.geometricGenericFiberAction_one, pullRational, pullIntegral_id]
    exact LinearMap.baseChange_id
  map_mul' σ τ := by
    rw [Hom.geometricGenericFiberAction_mul, pullRational, pullIntegral_comp, ModuleCat.hom_comp,
      LinearMap.baseChange_comp]
    rfl

end Transport

open Polynomial

/-- `3` is not a square in `ℚ₃`: `‖a²‖` is an even power of `3`, `‖3‖ = 3⁻¹`. -/
theorem sq_ne_three (a : ℚ_[3]) : a ^ 2 ≠ 3 := by
  intro h
  have ha : a ≠ 0 := by rintro rfl; norm_num at h
  have h1 := congrArg norm h
  rw [norm_pow, Padic.norm_eq_zpow_neg_valuation ha,
    show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p, ← zpow_natCast,
    ← zpow_mul, ← zpow_neg_one] at h1
  have h2 := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((3 : ℕ) : ℝ))
    (by norm_num : ((3 : ℕ) : ℝ) ≠ 1) h1
  omega

/-- `X² - 3` over `ℚ₃`. -/
abbrev polyQ : ℚ_[3][X] := X ^ 2 - C 3

instance : Fact (Irreducible polyQ) := ⟨by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun a ha => sq_ne_three a ?_
  · rw [natDegree_X_pow_sub_C]; decide
  · simpa [sub_eq_zero] using ha⟩

/-- The totally ramified quadratic extension `L = ℚ₃(√3)`. -/
abbrev L3 : Type := AdjoinRoot polyQ

/-- `√3 ∈ L`. -/
abbrev r3 : L3 := AdjoinRoot.root polyQ

theorem r3_sq : r3 ^ 2 = algebraMap ℚ_[3] L3 3 := by
  have h := AdjoinRoot.aeval_eq (f := polyQ) polyQ
  rw [AdjoinRoot.mk_self] at h
  simp only [map_sub, map_pow, aeval_X, aeval_C] at h
  exact sub_eq_zero.1 h

/-- `√3 ↦ -√3`. -/
def conjHom : L3 →ₐ[ℚ_[3]] L3 :=
  AdjoinRoot.liftAlgHom polyQ (Algebra.ofId ℚ_[3] L3) (-r3) (by
    simp [r3_sq])

theorem conjHom_r3 : conjHom r3 = -r3 := AdjoinRoot.liftAlgHom_root ..

theorem conjHom_conjHom : conjHom.comp conjHom = AlgHom.id ℚ_[3] L3 :=
  AdjoinRoot.algHom_ext (by simp [conjHom_r3])

/-- The non-trivial automorphism of `ℚ₃(√3)/ℚ₃`. -/
def conj3 : Gal(L3/ℚ_[3]) :=
  AlgEquiv.ofAlgHom conjHom conjHom conjHom_conjHom conjHom_conjHom

theorem conj3_r3 : conj3 r3 = -r3 := conjHom_r3

/-- Every element of `L` is `a + b√3`. -/
theorem exists_eq_add (x : L3) :
    ∃ a b : ℚ_[3], x = algebraMap ℚ_[3] L3 a + algebraMap ℚ_[3] L3 b * r3 := by
  induction x using AdjoinRoot.induction_on with
  | ih g =>
  have hm : polyQ.Monic := monic_X_pow_sub_C _ (by norm_num)
  have hd : (g %ₘ polyQ).natDegree ≤ 1 := by
    have h1 : polyQ ≠ 1 := fun h => by
      have := congrArg (eval 0) h
      norm_num at this
    have := natDegree_modByMonic_lt g hm h1
    rw [natDegree_X_pow_sub_C] at this
    omega
  refine ⟨(g %ₘ polyQ).coeff 0, (g %ₘ polyQ).coeff 1, ?_⟩
  have e1 : AdjoinRoot.mk polyQ g = AdjoinRoot.mk polyQ (g %ₘ polyQ) := by
    rw [AdjoinRoot.mk_eq_mk]
    have := modByMonic_add_div g polyQ
    exact ⟨g /ₘ polyQ, by linear_combination -this⟩
  rw [e1]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hd]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  ring

/-- `‖12b²‖ ≤ 1` forces `‖12b²‖ < 1` in `ℚ₃`: the norm is an odd power of `3`. -/
theorem norm_twelve_mul_sq_lt_one {b : ℚ_[3]} (h : ‖12 * b ^ 2‖ ≤ 1) : ‖12 * b ^ 2‖ < 1 := by
  by_cases hb : b = 0
  · simp [hb]
  have hc : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have e : ‖12 * b ^ 2‖ = ((3 : ℕ) : ℝ) ^ (-(2 * (2 * b).valuation + 1)) := by
    rw [show (12 : ℚ_[3]) * b ^ 2 = ((3 : ℕ) : ℚ_[3]) * (2 * b) ^ 2 by push_cast; ring,
      norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hc, ← zpow_natCast,
      ← zpow_mul, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
    congr 1
    push_cast
    ring
  rw [e] at h ⊢
  have h3 : (1 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  have := (zpow_le_one_iff_right₀ h3).1 h
  exact (zpow_lt_one_iff_right₀ h3).2 (by omega)

/-- The conjugation `√3 ↦ -√3` lies in the inertia group of `ℤ₃ ⊆ ℚ₃ ⊆ ℚ₃(√3)`: for `x` integral,
`(σx - x)² = 12b²` (`x = a + b√3`) is an integral element of `ℚ₃` of norm `< 1`. -/
theorem conj3_mem_inertia :
    conj3 ∈ HenselianLocalRing.extensionInertiaGroup ℤ_[3] ℚ_[3] L3 := by
  refine fun x => ⟨2, ?_⟩
  obtain ⟨a, b, hx⟩ := exists_eq_add (x : L3)
  set z := conj3 • x - x
  have hz : (z : L3) = algebraMap ℚ_[3] L3 (-2 * b) * r3 := by
    change conj3 (x : L3) - x = _
    rw [hx, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, conj3_r3, map_mul]
    simp only [map_neg, map_ofNat]
    ring
  have hz2 : ((z ^ 2 : integralClosure ℤ_[3] L3) : L3) = algebraMap ℚ_[3] L3 (12 * b ^ 2) := by
    rw [SubmonoidClass.coe_pow, hz, mul_pow, r3_sq, ← map_pow, ← map_mul]
    congr 1
    ring
  have hint : IsIntegral ℤ_[3] (12 * b ^ 2 : ℚ_[3]) := by
    have h1 : IsIntegral ℤ_[3] ((z ^ 2 : integralClosure ℤ_[3] L3) : L3) := (z ^ 2).2
    rw [hz2] at h1
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ_[3] ℚ_[3] L3)
      (algebraMap ℚ_[3] L3).injective).1 h1
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hnorm : ‖c‖ = ‖12 * b ^ 2‖ := by
    rw [← hc]
    rfl
  have hcn : ‖c‖ < 1 := hnorm ▸ norm_twelve_mul_sq_lt_one (hnorm ▸ c.norm_le_one)
  have hzc : z ^ 2 = algebraMap ℤ_[3] (integralClosure ℤ_[3] L3) c := by
    refine Subtype.ext ?_
    rw [hz2, ← hc, ← IsScalarTower.algebraMap_apply]
    rfl
  rw [hzc]
  exact Ideal.mem_map_of_mem _ (IsLocalRing.mem_maximalIdeal _ |>.2 (PadicInt.mem_nonunits.2 hcn))

open scoped TensorProduct

/-- `X² - 3` over `ℤ₃`. -/
abbrev polyZ : ℤ_[3][X] := X ^ 2 - C 3

/-- `B = ℤ₃[√3]`. -/
abbrev B3 : Type := AdjoinRoot polyZ

/-- `X = Spec ℤ₃[√3] → S = Spec ℤ₃`. -/
abbrev toTrait : Spec (.of B3) ⟶ Spec (.of ℤ_[3]) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ_[3] B3))

/-- `X_η̄ = X ×_S Spec ℚ₃(√3)`. -/
abbrev fibreL : Scheme.{0} := pullback toTrait (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[3] L3)))

/-- `B → L`, `√3 ↦ t` for a square root `t` of `3`. -/
def embed (t : L3) (ht : t ^ 2 = 3) : B3 →ₐ[ℤ_[3]] L3 :=
  AdjoinRoot.liftAlgHom polyZ (Algebra.ofId ℤ_[3] L3) t (by
    show eval₂ _ t (X ^ 2 - C 3) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, ht]
    exact sub_eq_zero.2 (map_ofNat _ 3).symm)

theorem embed_root (t : L3) (ht : t ^ 2 = 3) : embed t ht (AdjoinRoot.root polyZ) = t :=
  AdjoinRoot.liftAlgHom_root ..

theorem r3_sq' : r3 ^ 2 = 3 := by rw [r3_sq, map_ofNat]

theorem neg_r3_sq : (-r3) ^ 2 = 3 := by rw [neg_sq, r3_sq']

/-- The geometric point of `X_η̄` given by `√3 ↦ t`. -/
def pointOf (t : L3) (ht : t ^ 2 = 3) : Spec (.of L3) ⟶ fibreL :=
  pullback.lift (Spec.map (CommRingCat.ofHom (embed t ht).toRingHom)) (𝟙 _) (by
    rw [Category.id_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact (embed t ht).commutes x)

/-- The tensor description `B ⊗ L → L` of `pointOf t`. -/
def tensorMap (t : L3) (ht : t ^ 2 = 3) : B3 ⊗[ℤ_[3]] L3 →ₐ[ℤ_[3]] L3 :=
  Algebra.TensorProduct.productMap (embed t ht) (AlgHom.id ℤ_[3] L3)

theorem pointOf_eq (t : L3) (ht : t ^ 2 = 3) :
    pointOf t ht = Spec.map (CommRingCat.ofHom (tensorMap t ht).toRingHom) ≫
      (pullbackSpecIso ℤ_[3] B3 L3).inv := by
  refine pullback.hom_ext ?_ ?_
  · rw [pointOf, pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    congr 1
    ext x
    · simp [tensorMap]
    · simp [tensorMap, embed_root]
  · rw [pointOf, pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
    rw [← Spec.map_id]
    congr 1
    ext x
    · simp [tensorMap]
    · simp [tensorMap]

/-- The point `√3 ↦ t` of `X_η̄`. -/
def pt (t : L3) (ht : t ^ 2 = 3) : fibreL := pointOf t ht (default : Spec (.of L3))

theorem mem_asIdeal_pt (t : L3) (ht : t ^ 2 = 3) (τ : B3 ⊗[ℤ_[3]] L3) :
    τ ∈ ((pullbackSpecIso ℤ_[3] B3 L3).hom (pt t ht)).asIdeal ↔ tensorMap t ht τ = 0 := by
  rw [pt, ← Scheme.Hom.comp_apply, pointOf_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hb : ∀ p : Spec (.of L3), (p.asIdeal : Ideal L3) = ⊥ := fun p => by
    have := PrimeSpectrum.isPrime p
    exact Ideal.eq_bot_of_prime _
  change τ ∈ Ideal.comap (tensorMap t ht).toRingHom (default : Spec (.of L3)).asIdeal ↔ _
  rw [Ideal.mem_comap, hb, Ideal.mem_bot]
  rfl

theorem tensorMap_tmul (t : L3) (ht : t ^ 2 = 3) (b : B3) (y : L3) :
    tensorMap t ht (b ⊗ₜ y) = embed t ht b * y := by
  simp [tensorMap]

/-- The conjugation moves `pt √3` to `pt (-√3)`. -/
theorem action_pt :
    toTrait.geometricGenericFiberAction (K := ℚ_[3]) conj3 (pt r3 r3_sq') = pt (-r3) neg_r3_sq := by
  have h : pointOf r3 r3_sq' ≫ toTrait.geometricGenericFiberAction (K := ℚ_[3]) conj3 =
      Spec.map (CommRingCat.ofHom (conj3 : Gal(L3/ℚ_[3])).toRingHom) ≫ pointOf (-r3) neg_r3_sq := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Hom.geometricGenericFiberAction_fst, pointOf, pullback.lift_fst,
        Category.assoc, pointOf, pullback.lift_fst, ← Spec.map_comp]
      congr 1
      have : ((conj3.toAlgHom.restrictScalars ℤ_[3]).comp (embed (-r3) neg_r3_sq)) =
          embed r3 r3_sq' := AdjoinRoot.algHom_ext (by
        simp only [AlgHom.comp_apply, embed_root, AlgHom.restrictScalars_apply]
        change conj3 (-r3) = r3
        rw [map_neg, conj3_r3, neg_neg])
      rw [← this]
      rfl
    · rw [Category.assoc, Hom.geometricGenericFiberAction_snd, pointOf, pullback.lift_snd_assoc,
        Category.assoc, pointOf, pullback.lift_snd, Category.id_comp, Category.comp_id]
  rw [pt, ← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, pt]
  congr 1
  exact Subsingleton.elim _ _

/-- `√3 ⊗ 1 - 1 ⊗ √3` separates the two points. -/
theorem pt_ne : pt r3 r3_sq' ≠ pt (-r3) neg_r3_sq := by
  intro h
  have h1 := mem_asIdeal_pt r3 r3_sq' (AdjoinRoot.root polyZ ⊗ₜ 1 - 1 ⊗ₜ r3)
  rw [h, mem_asIdeal_pt] at h1
  simp only [map_sub, tensorMap_tmul, embed_root, mul_one, one_mul, map_one] at h1
  have h2 : (-r3 - r3 : L3) ≠ 0 := by
    intro h0
    have e : (-r3 - r3) ^ 2 = algebraMap ℚ_[3] L3 12 := by
      rw [show (-r3 - r3) ^ 2 = 4 * r3 ^ 2 by ring, r3_sq,
        show (4 : L3) = algebraMap ℚ_[3] L3 4 from (map_ofNat _ 4).symm, ← map_mul]
      norm_num
    rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap ℚ_[3] L3)] at e
    exact (by norm_num : (12 : ℚ_[3]) ≠ 0) ((algebraMap ℚ_[3] L3).injective e).symm
  exact h2 (h1.2 (sub_self r3))

instance : CharZero L3 := charZero_of_injective_algebraMap (algebraMap ℚ_[3] L3).injective

theorem r3_ne_zero : r3 ≠ 0 := fun h => by
  have := r3_sq'
  rw [h] at this
  norm_num at this

theorem s3_sq : (AdjoinRoot.root polyZ : B3) ^ 2 = algebraMap ℤ_[3] B3 3 := by
  have h := AdjoinRoot.aeval_eq (f := polyZ) polyZ
  rw [AdjoinRoot.mk_self] at h
  simp only [map_sub, map_pow, aeval_X, aeval_C] at h
  exact sub_eq_zero.1 h

/-- `u = √3 ⊗ √3⁻¹ ∈ B ⊗ L`, a square root of `1`. -/
abbrev uT : B3 ⊗[ℤ_[3]] L3 := AdjoinRoot.root polyZ ⊗ₜ r3⁻¹

/-- `1/2 ∈ B ⊗ L`. -/
abbrev halfT : B3 ⊗[ℤ_[3]] L3 := 1 ⊗ₜ (2⁻¹ : L3)

theorem uT_mul_uT : uT * uT = 1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← sq, s3_sq, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul, Algebra.TensorProduct.one_def, Algebra.smul_def, map_ofNat, ← sq,
    ← r3_sq', ← mul_pow, mul_inv_cancel₀ r3_ne_zero, one_pow]

theorem halfT_mul_two : halfT * 2 = 1 := by
  rw [show (2 : B3 ⊗[ℤ_[3]] L3) = 1 ⊗ₜ 2 from
      (map_ofNat (Algebra.TensorProduct.includeRight (R := ℤ_[3]) (A := B3) (B := L3)) 2).symm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ two_ne_zero,
    Algebra.TensorProduct.one_def]

/-- The clopen half of `X_η̄` containing `pt √3`: the basic open set of the idempotent
`(1 + u)/2` of `B ⊗ L`. -/
def halfSet : Set fibreL :=
  (pullbackSpecIso ℤ_[3] B3 L3).hom ⁻¹'
    (PrimeSpectrum.basicOpen (halfT * (1 + uT)) : Set (PrimeSpectrum (B3 ⊗[ℤ_[3]] L3)))

theorem isClopen_halfSet : IsClopen halfSet := by
  refine IsClopen.preimage (PrimeSpectrum.isClopen_basicOpen_of_mul_add _ (halfT * (1 - uT))
    ?_ ?_) (pullbackSpecIso ℤ_[3] B3 L3).hom.continuous
  · calc halfT * (1 + uT) * (halfT * (1 - uT)) = halfT * halfT * (1 - uT * uT) := by ring
      _ = 0 := by rw [uT_mul_uT, sub_self, mul_zero]
  · calc halfT * (1 + uT) + halfT * (1 - uT) = halfT * 2 := by ring
      _ = 1 := halfT_mul_two

theorem mem_halfSet (t : L3) (ht : t ^ 2 = 3) :
    pt t ht ∈ halfSet ↔ (2⁻¹ : L3) * (1 + t * r3⁻¹) ≠ 0 := by
  change ¬ (halfT * (1 + uT) ∈ ((pullbackSpecIso ℤ_[3] B3 L3).hom (pt t ht)).asIdeal) ↔ _
  rw [mem_asIdeal_pt]
  simp [tensorMap_tmul, embed_root]

theorem pt_mem_halfSet : pt r3 r3_sq' ∈ halfSet := by
  rw [mem_halfSet, mul_inv_cancel₀ r3_ne_zero]
  norm_num

theorem pt_neg_not_mem_halfSet : pt (-r3) neg_r3_sq ∉ halfSet := by
  rw [mem_halfSet, neg_mul, mul_inv_cancel₀ r3_ne_zero]
  simp

section Classes

variable (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{0}}

/-- `ℤ → ℤ/ℓⁿ`. -/
def castLevel (n : ℕ) : ℤ →+ coeff ℓ n :=
  (AddEquiv.ulift.symm : ZMod (ℓ ^ n) ≃+ _).toAddMonoidHom.comp (Int.castAddHom (ZMod (ℓ ^ n)))

/-- The class of a locally constant `χ : Y → ℤ` in `H⁰(Y, ℤ/ℓⁿ)`. -/
def lcLevel (χ : LocallyConstant Y ℤ) (n : ℕ) :
    (Y.etaleCohomology 0).obj ((Y.constantEllAdicSystem ℓ).obj n) :=
  ((lcIso Y (coeff ℓ n)).inv ≫ (h0Level ℓ Y n).inv).hom
    (LocallyConstant.mapAddMonoidHom (castLevel ℓ n) χ)

omit [Fact ℓ.Prime] in
theorem map_lcLevel (χ : LocallyConstant Y ℤ) (n : ℕ) :
    ((Y.etaleCohomology 0).map ((Y.constantEllAdicSystem ℓ).π n)).hom (lcLevel ℓ χ (n + 1)) =
      lcLevel ℓ χ n := by
  have e := lcIso_naturality Y (red.{0} ℓ n)
  have e' : (lcIso Y (coeff ℓ (n + 1))).inv ≫
      (globalSections Y).map
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).map (red.{0} ℓ n)) =
      AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom (red.{0} ℓ n).hom) ≫
        (lcIso Y (coeff ℓ n)).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
    rfl
  have e4 := (h0Iso Y).inv.naturality ((Y.constantEllAdicSystem ℓ).π n)
  rw [constantEllAdicSystem_π] at e4
  have hc : (red.{0} ℓ n).hom.comp (castLevel ℓ (n + 1)) = castLevel ℓ n := by
    refine AddMonoidHom.ext_int ?_
    change ULift.up ((ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n)))
      ((1 : ℤ) : ZMod (ℓ ^ (n + 1)))) = ULift.up ((1 : ℤ) : ZMod (ℓ ^ n))
    rw [Int.cast_one, Int.cast_one, map_one]
  have key : (lcIso Y (coeff ℓ (n + 1))).inv ≫ (h0Level ℓ Y (n + 1)).inv ≫
      (Y.etaleCohomology 0).map ((Y.constantEllAdicSystem ℓ).π n) =
      AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom (red.{0} ℓ n).hom) ≫
        (lcIso Y (coeff ℓ n)).inv ≫ (h0Level ℓ Y n).inv := by
    rw [constantEllAdicSystem_π]
    erw [← e4, reassoc_of% e']
    rfl
  have h := congrArg (fun k => k.hom (LocallyConstant.mapAddMonoidHom (castLevel ℓ (n + 1)) χ))
    key
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h
  rw [lcLevel, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  refine h.trans ?_
  rw [lcLevel, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
  congr 2
  ext y
  exact congrArg (fun k : ℤ →+ coeff ℓ n => (k (χ y)).down) hc

/-- The cone `c ↦ (c · [χ]ₙ)ₙ` over `n ↦ H⁰(Y, ℤ/ℓⁿ)`. -/
def lcCone (χ : LocallyConstant Y ℤ) : Cone ((Y.constantEllAdicSystem ℓ).cohomologyDiagram 0) where
  pt := ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]
  π := NatTrans.ofOpSequence
    (fun n =>
      letI := (Y.constantEllAdicSystem ℓ).levelModule 0 n
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ_[ℓ] _ (lcLevel ℓ χ n)))
    (fun n => by
      simp only [EllAdicSystem.cohomologyDiagram, Functor.ofOpSequence_map_homOfLE_succ,
        Functor.const_obj_map]
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change (letI := (Y.constantEllAdicSystem ℓ).levelModule 0 n;
          (1 : ℤ_[ℓ]) • lcLevel ℓ χ n) =
        (Y.constantEllAdicSystem ℓ).levelMap 0 n
          (letI := (Y.constantEllAdicSystem ℓ).levelModule 0 (n + 1);
            (1 : ℤ_[ℓ]) • lcLevel ℓ χ (n + 1))
      rw [one_smul, one_smul]
      exact (map_lcLevel ℓ χ n).symm)

/-- The class `[χ] ∈ H⁰(Y, ℤ_ℓ)` of a locally constant `χ : Y → ℤ`, as `ℤ_ℓ → H⁰(Y, ℤ_ℓ)`. -/
def lcClass (χ : LocallyConstant Y ℤ) :
    ModuleCat.of ℤ_[ℓ] ℤ_[ℓ] ⟶ (Y.constantEllAdicSystem ℓ).cohomology 0 :=
  limit.lift _ (lcCone ℓ χ)

theorem lcClass_π (χ : LocallyConstant Y ℤ) (j : ℕᵒᵖ) :
    lcClass ℓ χ ≫ limit.π ((Y.constantEllAdicSystem ℓ).cohomologyDiagram 0) j =
      (lcCone ℓ χ).π.app j :=
  limit.lift_π _ _

omit [Fact ℓ.Prime] in
theorem pullLevel_lcLevel (g : Y ⟶ Y) (χ : LocallyConstant Y ℤ) (n : ℕ) :
    (pullLevel ℓ Y g n).hom (lcLevel ℓ χ n) = lcLevel ℓ (χ.comap g.base.hom) n := by
  have h : ((lcIso Y (coeff ℓ n)).inv ≫ (h0Level ℓ Y n).inv) ≫ pullLevel ℓ Y g n =
      comapLC Y g (coeff ℓ n) ≫ (lcIso Y (coeff ℓ n)).inv ≫ (h0Level ℓ Y n).inv := by
    simp only [pullLevel, pullSections, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun k => k.hom (LocallyConstant.mapAddMonoidHom (castLevel ℓ n) χ)) h

theorem lcClass_pullIntegral (g : Y ⟶ Y) (χ : LocallyConstant Y ℤ) :
    lcClass ℓ χ ≫ pullIntegral ℓ Y g = lcClass ℓ (χ.comap g.base.hom) := by
  refine limit.hom_ext fun j => ?_
  erw [Category.assoc, pullIntegral_π, ← Category.assoc, lcClass_π, lcClass_π]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (pullLevel ℓ Y g j.unop).hom
      (letI := (Y.constantEllAdicSystem ℓ).levelModule 0 j.unop; (1 : ℤ_[ℓ]) • lcLevel ℓ χ j.unop) =
    (letI := (Y.constantEllAdicSystem ℓ).levelModule 0 j.unop;
      (1 : ℤ_[ℓ]) • lcLevel ℓ (χ.comap g.base.hom) j.unop)
  rw [one_smul, one_smul, pullLevel_lcLevel]

theorem lcClass_sub (χ₁ χ₂ : LocallyConstant Y ℤ) :
    lcClass ℓ (χ₁ - χ₂) = lcClass ℓ χ₁ - lcClass ℓ χ₂ := by
  refine limit.hom_ext fun j => ?_
  erw [Preadditive.sub_comp, lcClass_π, lcClass_π, lcClass_π]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change (letI := (Y.constantEllAdicSystem ℓ).levelModule 0 j.unop;
      (1 : ℤ_[ℓ]) • lcLevel ℓ (χ₁ - χ₂) j.unop) =
    (letI := (Y.constantEllAdicSystem ℓ).levelModule 0 j.unop;
      (1 : ℤ_[ℓ]) • lcLevel ℓ χ₁ j.unop - (1 : ℤ_[ℓ]) • lcLevel ℓ χ₂ j.unop)
  rw [one_smul, one_smul, one_smul, lcLevel, lcLevel, lcLevel, map_sub, map_sub]

omit [Fact ℓ.Prime] in
theorem evalLevel_lcLevel (χ : LocallyConstant Y ℤ) (w : Y) (n : ℕ) :
    ((h0Iso Y).hom.app _ ≫ evalLevel ℓ w n).hom (lcLevel ℓ χ n) = castLevel ℓ n (χ w) := by
  have e : (lcIso Y (coeff ℓ n)).inv ≫ (h0Level ℓ Y n).inv ≫ (h0Iso Y).hom.app _ ≫
      evalLevel ℓ w n = AddCommGrpCat.ofHom (LocallyConstant.evalAddMonoidHom w) := by
    change (lcIso Y _).inv ≫ (h0Level ℓ Y n).inv ≫ (h0Level ℓ Y n).hom ≫
      evalAt Y w (coeff ℓ n) = _
    rw [Iso.inv_hom_id_assoc, ← lcIso_hom_eval, Iso.inv_hom_id_assoc]
  exact congrArg (fun k => k.hom (LocallyConstant.mapAddMonoidHom (castLevel ℓ n) χ)) e

/-- The class of `χ` is a line when `χ` takes the value `1` somewhere. -/
theorem lcClass_injective (χ : LocallyConstant Y ℤ) (w : Y) (hw : χ w = 1) :
    Function.Injective (lcClass ℓ χ).hom := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have h1 : (limit.π ((Y.constantEllAdicSystem ℓ).cohomologyDiagram 0) (op n)).hom
      ((lcClass ℓ χ).hom c) = 0 := by
    rw [hc]
    exact map_zero _
  change ((lcClass ℓ χ) ≫ limit.π _ (op n)).hom c = 0 at h1
  rw [lcClass_π] at h1
  change (letI := (Y.constantEllAdicSystem ℓ).levelModule 0 n; c • lcLevel ℓ χ n) = 0 at h1
  rw [levelModule_smul] at h1
  have h2 := congrArg ((h0Iso Y).hom.app _ ≫ evalLevel ℓ w n).hom h1
  rw [map_zero, map_nsmul, evalLevel_lcLevel, hw] at h2
  have h3 : (PadicInt.toZModPow (p := ℓ) (n + 1) c).val • ((1 : ℤ) : ZMod (ℓ ^ n)) = 0 :=
    congrArg ULift.down h2
  rw [Int.cast_one] at h3
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_val, PadicInt.cast_toZModPow _ _ (by omega)] at h3
  rw [h3, map_zero]

/-- Pull-back along `g` moves the class of `χ` when `χ - χ ∘ g` takes the value `1`. -/
theorem pullRational_lcClass_ne (g : Y ⟶ Y) (χ : LocallyConstant Y ℤ) (w : Y)
    (hw : χ w - χ (g.base w) = 1) :
    pullRational ℓ Y g ((1 : ℚ_[ℓ]) ⊗ₜ (lcClass ℓ χ).hom 1) ≠
      (1 : ℚ_[ℓ]) ⊗ₜ (lcClass ℓ χ).hom 1 := by
  intro h
  rw [pullRational, LinearMap.baseChange_tmul, ← ModuleCat.comp_apply, lcClass_pullIntegral] at h
  have hδ : (χ - χ.comap g.base.hom) w = 1 := hw
  have hs : (lcClass ℓ (χ - χ.comap g.base.hom)).hom 1 =
      (lcClass ℓ χ).hom 1 - (lcClass ℓ (χ.comap g.base.hom)).hom 1 := by
    rw [lcClass_sub]
    rfl
  have : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  have hinj : Function.Injective
      (LinearMap.baseChange ℚ_[ℓ] (lcClass ℓ (χ - χ.comap g.base.hom)).hom) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (lcClass_injective ℓ _ w hδ)
  have h2 : (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (1 : ℤ_[ℓ]) = 0 := by
    apply hinj
    rw [LinearMap.baseChange_tmul, map_zero, hs, TensorProduct.tmul_sub, h, sub_self]
  have h3 := congrArg (TensorProduct.rid ℤ_[ℓ] ℚ_[ℓ]) h2
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at h3
  exact one_ne_zero h3

end Classes

theorem residue_three : IsLocalRing.residue ℤ_[3] 3 = 0 := by
  refine (IsLocalRing.residue_eq_zero_iff _).2 (PadicInt.mem_nonunits.2 ?_)
  have := PadicInt.norm_p (p := 3)
  rw [Nat.cast_ofNat] at this
  rw [this]
  norm_num

/-- `B → 𝔽₃`, `√3 ↦ 0`. -/
def toResidue : B3 →+* IsLocalRing.ResidueField ℤ_[3] :=
  AdjoinRoot.lift (IsLocalRing.residue ℤ_[3]) 0 (by
    show eval₂ _ 0 (X ^ 2 - C 3) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, residue_three]
    ring)

/-- The special fibre `X_s = X ×_S Spec 𝔽₃` of `X = Spec ℤ₃[√3]`. -/
abbrev specialFibreZ : Scheme.{0} :=
  pullback toTrait (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[3])))

/-- The closed point of the special fibre `X_s = Spec 𝔽₃[ε]/(ε²)` of `X = Spec ℤ₃[√3]`. -/
def closedPointZ : specialFibreZ :=
  pullback.lift (Spec.map (CommRingCat.ofHom toResidue)) (𝟙 _) (by
    rw [Category.id_comp, ← Spec.map_comp]
    congr 1
    ext x
    show toResidue (AdjoinRoot.of polyZ x) = IsLocalRing.residue ℤ_[3] x
    exact AdjoinRoot.lift_of _) default

/-- The specialization data (4.2.1)–(4.2.2) of `f : X = Spec ℤ₃[√3] → S = Spec ℤ₃` (the
relative-dimension-`0` ordinary quadratic singularity `x² = 3` of Weil I, (4.3), `n = 0`),
`K = ℚ₃`, `K̄ = L = ℚ₃(√3)` (over which `X_η̄` is already split), `ℓ = 2 ≠ 3`, in degree
`i = 0`. `sp : H⁰(X_s, ℚ₂) → H⁰(X_η̄, ℚ₂)` is the restriction through `H⁰(X) = ℚ₂` (the special
fibre is one point: a class is read there and sent to the constant class). `ρ` is the genuine
transport of structure: `σ` acts on `H⁰(X_η̄, ℤ/2ⁿ) ≅ LocallyConstant X_η̄ (ℤ/2ⁿ)` by pull-back
along `1 × Spec σ`. `X_η̄` has two points `√3 ↦ ±√3`, which the inertia element `√3 ↦ -√3` swaps,
so `ρ` is not trivial (`specializationDataRamified_ρ_ne_one`) and `sp ≠ 0`
(`specializationDataRamified_sp_ne_zero`). -/
def specializationDataRamified : Hom.SpecializationData toTrait ℚ_[3] L3 2 0 where
  sp := spRational 2 closedPointZ fibreL
  ρ := (transportRep toTrait ℚ_[3] L3 2).comp
    (HenselianLocalRing.extensionInertiaGroup ℤ_[3] ℚ_[3] L3).subtype
  ρ_sp _ x := pullRational_spRational 2 fibreL closedPointZ _ x

/-- The specialization map of `specializationDataRamified` is not zero. -/
theorem specializationDataRamified_sp_ne_zero : specializationDataRamified.sp ≠ 0 :=
  spRational_ne_zero 2 closedPointZ (pt r3 r3_sq')

/-- Inertia acts non-trivially on `H⁰(X_η̄, ℚ₂)`: `√3 ↦ -√3` moves the class of the
characteristic function of the clopen half of `X_η̄` through `pt √3`. -/
theorem specializationDataRamified_ρ_ne_one :
    specializationDataRamified.ρ ⟨conj3, conj3_mem_inertia⟩ ≠ 1 := by
  intro h
  let χ : LocallyConstant fibreL ℤ := LocallyConstant.charFn ℤ isClopen_halfSet
  have hw : χ (pt r3 r3_sq') -
      χ ((toTrait.geometricGenericFiberAction (K := ℚ_[3]) conj3).base (pt r3 r3_sq')) = 1 := by
    have e : (toTrait.geometricGenericFiberAction (K := ℚ_[3]) conj3).base (pt r3 r3_sq') =
        pt (-r3) neg_r3_sq := action_pt
    rw [e, (LocallyConstant.charFn_eq_one _ _ isClopen_halfSet).2 pt_mem_halfSet,
      (LocallyConstant.charFn_eq_zero _ _ isClopen_halfSet).2 pt_neg_not_mem_halfSet, sub_zero]
  exact pullRational_lcClass_ne 2 _ χ _ hw
    (LinearMap.congr_fun h ((1 : ℚ_[2]) ⊗ₜ (lcClass 2 χ).hom 1))

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.Specialization
