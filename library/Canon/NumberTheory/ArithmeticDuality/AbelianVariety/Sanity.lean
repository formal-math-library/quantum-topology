import Canon.NumberTheory.ArithmeticDuality.AbelianVariety
import Canon.AlgebraicGeometry.AbelianVariety.NeronModel.ComponentGroup.Sanity
import Canon.NumberTheory.ArithmeticDuality.ArtinVerdier.Sanity

universe w w' v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

noncomputable section
local notation "ℚ/ℤ" => ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}}

/-- `w + w'` depends only on `w` and `w'`, not on the proof that they share a fibre. -/
theorem partialLaw_add_congr {C : Type*} [Category C] [CartesianMonoidalCategory C] {G P Q W : C}
    [GrpObj Q] [GrpObj G] [RightActObj G W] {p : W ⟶ P} {q : W ⟶ Q}
    (L : Biextension.PartialLaw G p q) {T : C} {w₁ w₂ w₁' w₂' : T ⟶ W} (h₁ : w₁ ≫ p = w₁' ≫ p)
    (h₂ : w₂ ≫ p = w₂' ≫ p) (e : w₁ = w₂) (e' : w₁' = w₂') : L.add w₁ w₁' h₁ = L.add w₂ w₂' h₂ := by
  subst e e'
  rfl

/-- A point of a partial law's zero section is its own double, `e(y) + e(y) = e(y)`. -/
theorem partialLaw_zero_add_zero {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G P Q W : C} [GrpObj Q] [GrpObj G] [RightActObj G W] {p : W ⟶ P} {q : W ⟶ Q}
    (L : Biextension.PartialLaw G p q) {T : C} (y : T ⟶ P) (h) :
    L.add (y ≫ L.zero) (y ≫ L.zero) h = y ≫ L.zero := by
  have e : (y ≫ L.zero) ≫ p ≫ L.zero = y ≫ L.zero := by
    rw [Category.assoc, ← Category.assoc L.zero, L.zero_p, Category.id_comp]
  exact (partialLaw_add_congr L _ (by rw [e]) e.symm rfl).trans (L.zero_add _ _)

/-- Cancellation in a fibre group of a partial law, `x + x = x → x = e(p x)`. -/
theorem partialLaw_eq_zero_of_add_self {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G P Q W : C} [GrpObj Q] [GrpObj G] [RightActObj G W] {p : W ⟶ P} {q : W ⟶ Q}
    (L : Biextension.PartialLaw G p q) {T : C} (x : T ⟶ W) (h : x ≫ p = x ≫ p)
    (hx : L.add x x h = x) : x = x ≫ p ≫ L.zero := by
  obtain ⟨x', h', hx'⟩ := L.exists_add_eq_zero x
  have hz : (x ≫ p ≫ L.zero) ≫ p = x ≫ p := by
    rw [Category.assoc, Category.assoc, L.zero_p, Category.comp_id]
  have hxx : L.add x x h ≫ p = x' ≫ p := by rw [L.add_p, h']
  have hxx' : L.add x x' h' ≫ p = x ≫ p := L.add_p _ _ _
  calc x = L.add (x ≫ p ≫ L.zero) x hz := (L.zero_add x hz).symm
    _ = L.add x (x ≫ p ≫ L.zero) hz.symm := L.add_comm _ _ _
    _ = L.add x (L.add x x' h') hxx'.symm := partialLaw_add_congr L _ _ rfl hx'.symm
    _ = L.add (L.add x x h) x' hxx := (L.add_assoc _ _ _ _ _ _ _).symm
    _ = L.add x x' h' := partialLaw_add_congr L _ _ hx rfl
    _ = x ≫ p ≫ L.zero := hx'

/-- In a biextension the two units agree over `(0, 0)`, `e_A(0) = e_B(0)` (from (iii) on
four copies of `e_A(0)` and cancellation in the fibres of both laws). -/
theorem biextension_one_zero_lawA {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {cover : MorphismProperty C} {B A G : C} [GrpObj B] [IsCommMonObj B]
    [GrpObj A] [IsCommMonObj A] [GrpObj G] [IsCommMonObj G] (W : Biextension cover B A G)
    {T : C} : (1 : T ⟶ A) ≫ W.lawA.zero = (1 : T ⟶ B) ≫ W.lawB.zero := by
  generalize hu : (1 : T ⟶ A) ≫ W.lawA.zero = u
  have hA : W.lawA.add u u rfl = u := by
    subst hu
    exact partialLaw_zero_add_zero _ _ _
  have hsnd : u ≫ W.π ≫ snd _ _ = 1 := by
    rw [← hu, Category.assoc, W.lawA.zero_p, Category.comp_id]
  have hfst : u ≫ W.π ≫ fst _ _ = 1 := by
    rw [← hu, Category.assoc, W.lawA.zero_q, MonObj.comp_one]
  have hy := (W.add_add u u u u rfl rfl rfl rfl rfl rfl).trans (partialLaw_add_congr _ _ rfl hA hA)
  have hB : W.lawB.add u u rfl = u := by
    refine (partialLaw_eq_zero_of_add_self _ _ rfl hy).trans ?_
    rw [← Category.assoc, W.lawB.add_q, hsnd, _root_.mul_one, hu]
  refine (partialLaw_eq_zero_of_add_self _ u rfl hB).trans ?_
  rw [← Category.assoc, hfst]

/-- On `T`-points the map of `pointsArrow φ` is `σ ↦ φ ∘ σ` (not zero, not `φ⁻¹ ∘ σ`). -/
theorem pointsArrow_hom_app {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H]
    [IsCommMonObj H] (φ : G ⟶ H) [IsMonHom φ] (T : Over S) (σ : T ⟶ G) :
    ((pointsArrow φ).hom.hom.app (op T)).hom (Additive.ofMul σ) = Additive.ofMul (σ ≫ φ) :=
  rfl

variable [HasSheafify (Scheme.etaleTopology.over S) AddCommGrpCat.{u}]
  {n : ℕ} {ℬ 𝒜 : Over S} [GrpObj ℬ] [IsCommMonObj ℬ] [GrpObj 𝒜] [IsCommMonObj 𝒜]

/-- A `T`-point of `ℬ` lies in `ℬ^{nΦ'}` iff its class in `Φ'(T)` dies in `(Φ'/nΦ')(T)`, i.e. lies
in the sheaf image `nΦ'` (not merely in `n · Φ'(T)`). -/
theorem NeronComplexData.factors_bImage_iff (D : NeronComplexData n ℬ 𝒜) (T : Over S)
    (σ : T ⟶ ℬ) : (∃ τ, τ ≫ D.bImage.incl = σ) ↔
      ((cokernel.π (n • 𝟙 (componentGroup ℬ))).hom.app (op T)).hom
        (((toSheafify _ (componentPresheaf ℬ)).app (op T)).hom
          (QuotientAddGroup.mk (Additive.ofMul σ))) = 0 :=
  D.bImage.exists_lift_iff T σ

/-- A `T`-point of `𝒜` lies in `𝒜^{Φ_n}` iff its class in `Φ(T)` is killed by `n`. -/
theorem NeronComplexData.factors_aTorsion_iff (D : NeronComplexData n ℬ 𝒜) (T : Over S)
    (σ : T ⟶ 𝒜) : (∃ τ, τ ≫ D.aTorsion.incl = σ) ↔
      ((n • 𝟙 (componentGroup 𝒜)).hom.app (op T)).hom
        (((toSheafify _ (componentPresheaf 𝒜)).app (op T)).hom
          (QuotientAddGroup.mk (Additive.ofMul σ))) = 0 :=
  D.aTorsion.exists_lift_iff T σ

/-- The differential `B{n}^0 → B{n}^1` is the map of points of `n : ℬ → ℬ^{nΦ'}` (agreement with
`HomologicalComplex.double` in degrees `0, 1`). -/
theorem NeronComplexData.bComplex_d (D : NeronComplexData n ℬ 𝒜) :
    D.bComplex.d 0 1 = (HomologicalComplex.doubleXIso₀ (pointsArrow D.dB).hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).hom ≫ (pointsArrow D.dB).hom ≫
        (HomologicalComplex.doubleXIso₁ (pointsArrow D.dB).hom
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)).inv :=
  HomologicalComplex.double_d _ _ _

/-- `B{n}` is zero outside degrees `0, 1`. -/
theorem NeronComplexData.bComplex_isZero (D : NeronComplexData n ℬ 𝒜) (k : ℤ) (h₀ : k ≠ 0)
    (h₁ : k ≠ 1) : IsZero (D.bComplex.X k) :=
  HomologicalComplex.isZero_double_X _ _ k h₀ h₁

/-- The differential `A{n}^0 → A{n}^1` is the map of points of `n : 𝒜^{Φ_n} → 𝒜°` (agreement with
`HomologicalComplex.double` in degrees `0, 1`). -/
theorem NeronComplexData.aComplex_d (D : NeronComplexData n ℬ 𝒜) :
    D.aComplex.d 0 1 = (HomologicalComplex.doubleXIso₀ (pointsArrow D.dA).hom
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)).hom ≫ (pointsArrow D.dA).hom ≫
        (HomologicalComplex.doubleXIso₁ (pointsArrow D.dA).hom
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl) (by decide)).inv :=
  HomologicalComplex.double_d _ _ _

/-- `A{n}` is zero outside degrees `0, 1`. -/
theorem NeronComplexData.aComplex_isZero (D : NeronComplexData n ℬ 𝒜) (k : ℤ) (h₀ : k ≠ 0)
    (h₁ : k ≠ 1) : IsZero (D.aComplex.X k) :=
  HomologicalComplex.isZero_double_X _ _ k h₀ h₁

variable {K : Type u} [Field K] {j : Spec (.of K) ⟶ S}
  {B A : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B] [GrpObj A] [IsCommMonObj A]
  [EnoughInjectives (SheafOfModules.{u} (B ⊗ A).left.ringCatSheaf)] {L : (B ⊗ A).left.Modules}
  {D : NeronComplexData n ℬ 𝒜} {P : PoincareBiextension B A L}
  {eB : (Over.pullback j).obj ℬ ≅ B} {eA : (Over.pullback j).obj 𝒜 ≅ A}

/-- `corr` is compatible with acting twice: `corr((w g) g') = (corr(w) g) g'` (not `g⁻¹`). -/
theorem NeronComplexData.Pairing.corr_act_act (E : D.Pairing j P eB eA) {T : Over S}
    (w : T ⟶ E.ext₀.biext.W) (a : T ⟶ D.aTorsion.obj) (g g' : T ⟶ (mu S 0).X)
    (h : w ≫ E.ext₀.biext.π ≫ snd _ _ = a ≫ D.dA)
    (h₁ : (lift w g ≫ RightActObj.act) ≫ E.ext₀.biext.π ≫ snd _ _ = a ≫ D.dA) (h₂) :
    E.corr (lift (lift w g ≫ RightActObj.act) g' ≫ RightActObj.act) a h₂ =
      lift (lift (E.corr w a h) g ≫ RightActObj.act) g' ≫ RightActObj.act := by
  rw [E.corr_act _ a g' h₁ h₂, E.corr_act w a g h h₁]

/-- `corr` covers `n × 1`: the `ℬ^{nΦ'}`-coordinate of `corr w a` is `n` times that of `w`. -/
theorem NeronComplexData.Pairing.corr_fst (E : D.Pairing j P eB eA) {T : Over S}
    (w : T ⟶ E.ext₀.biext.W) (a : T ⟶ D.aTorsion.obj)
    (h : w ≫ E.ext₀.biext.π ≫ snd _ _ = a ≫ D.dA) :
    E.corr w a h ≫ E.ext₁.biext.π ≫ fst _ _ = w ≫ E.ext₀.biext.π ≫ fst _ _ ≫ D.dB := by
  rw [← Category.assoc, E.corr_π, lift_fst]

/-- `corr` is injective on each fibre: points `w, w'` of `E₀` over the same point with
`corr w a = corr w' a` are equal (`corr` is `G_m`-equivariant between torsors, so it is a morphism
of biextensions and not, say, constant on fibres). -/
theorem NeronComplexData.Pairing.corr_injective (E : D.Pairing j P eB eA) {T : Over S}
    (w w' : T ⟶ E.ext₀.biext.W) (a : T ⟶ D.aTorsion.obj)
    (h : w ≫ E.ext₀.biext.π ≫ snd _ _ = a ≫ D.dA) (h' : w' ≫ E.ext₀.biext.π ≫ snd _ _ = a ≫ D.dA)
    (hπ : w ≫ E.ext₀.biext.π = w' ≫ E.ext₀.biext.π) (he : E.corr w a h = E.corr w' a h') :
    w = w' := by
  obtain ⟨g, rfl, -⟩ := E.ext₀.biext.isTorsor.existsUnique w w' hπ
  rw [E.corr_act w a g h h'] at he
  rw [(E.ext₁.biext.isTorsor.existsUnique (E.corr w a h) (E.corr w a h) rfl).unique he.symm
    (RightActObj.act_one _), RightActObj.act_one]

/-- `corr` is surjective onto each fibre: every `v` over the point of `corr w a` is `corr w' a` for
some `w'` over the point of `w` (with `corr_injective`, `corr` is the isomorphism
`(1 × n)^*E₀ ≅ (n × 1)^*E₁`, not merely a map into it). -/
theorem NeronComplexData.Pairing.corr_surjective_fibre (E : D.Pairing j P eB eA) {T : Over S}
    (w : T ⟶ E.ext₀.biext.W) (a : T ⟶ D.aTorsion.obj)
    (h : w ≫ E.ext₀.biext.π ≫ snd _ _ = a ≫ D.dA) (v : T ⟶ E.ext₁.biext.W)
    (hv : v ≫ E.ext₁.biext.π = E.corr w a h ≫ E.ext₁.biext.π) :
    ∃ (w' : T ⟶ E.ext₀.biext.W) (h' : w' ≫ E.ext₀.biext.π ≫ snd _ _ = a ≫ D.dA),
      w' ≫ E.ext₀.biext.π = w ≫ E.ext₀.biext.π ∧ E.corr w' a h' = v := by
  obtain ⟨g, hg, -⟩ := E.ext₁.biext.isTorsor.existsUnique (E.corr w a h) v hv.symm
  have hπ : (lift w g ≫ RightActObj.act) ≫ E.ext₀.biext.π = w ≫ E.ext₀.biext.π := by
    rw [Category.assoc, E.ext₀.biext.isTorsor.act_comp, ← Category.assoc, lift_fst]
  refine ⟨lift w g ≫ RightActObj.act, ?_, hπ, ?_⟩
  · rw [← Category.assoc, hπ, Category.assoc, h]
  · rw [E.corr_act w a g h, hg]

/-- Degenerate case `a = 1`: `corr` sends the `+_B`-unit `e_B(b)` of `E₀` over `(b, 0)` to the
`+_B`-unit `e_B(n b)` of `E₁` over `(n b, 0)` (additivity for `+_B`, not just any point there). -/
theorem NeronComplexData.Pairing.corr_zero_one (E : D.Pairing j P eB eA) {T : Over S}
    (b : T ⟶ D.bAll.obj)
    (h : (b ≫ E.ext₀.biext.lawB.zero) ≫ E.ext₀.biext.π ≫ snd _ _ =
      (1 : T ⟶ D.aTorsion.obj) ≫ D.dA) :
    E.corr (b ≫ E.ext₀.biext.lawB.zero) 1 h = (b ≫ D.dB) ≫ E.ext₁.biext.lawB.zero := by
  have hc : ∀ (w : T ⟶ E.ext₀.biext.W) (a : T ⟶ D.aTorsion.obj) (h'),
      w = b ≫ E.ext₀.biext.lawB.zero → a = 1 → E.corr w a h' = E.corr _ 1 h := by
    rintro _ _ _ rfl rfl
    rfl
  have hx := E.corr_addB (b ≫ E.ext₀.biext.lawB.zero) (b ≫ E.ext₀.biext.lawB.zero) 1 1 rfl
    (by
      rw [E.ext₀.biext.lawB.add_q]
      simp only [Category.assoc, _root_.mul_one, MonObj.one_comp] at h ⊢
      rw [h, _root_.mul_one]) h h rfl
  rw [hc _ _ _ (partialLaw_zero_add_zero _ _ _) (_root_.mul_one 1)] at hx
  refine (partialLaw_eq_zero_of_add_self _ _ rfl hx.symm).trans ?_
  rw [← Category.assoc, ← Category.assoc, E.corr_π, lift_fst]
  simp only [Category.assoc, reassoc_of% E.ext₀.biext.lawB.zero_p]

/-- `⟨b, a⟩` is the unique `g` with `e_A(a) g = corr(e_B(b))` (not `e_A(a) = corr(e_B(b)) g`). -/
theorem NeronComplexData.Pairing.torsionPairing_spec (E : D.Pairing j P eB eA) {T : Over S}
    (b : T ⟶ D.bAll.obj) (a : T ⟶ D.aTorsion.obj) (hb : b ≫ D.dB = 1) (ha : a ≫ D.dA = 1) :
    (∃! g : T ⟶ (mu S 0).X, lift (a ≫ E.ext₁.biext.lawA.zero) g ≫ RightActObj.act =
      E.corr (b ≫ E.ext₀.biext.lawB.zero) a
        (by rw [Category.assoc, E.ext₀.biext.lawB.zero_q, MonObj.comp_one, ha])) ∧
    lift (a ≫ E.ext₁.biext.lawA.zero) (E.torsionPairing b a hb ha) ≫ RightActObj.act =
      E.corr (b ≫ E.ext₀.biext.lawB.zero) a
        (by rw [Category.assoc, E.ext₀.biext.lawB.zero_q, MonObj.comp_one, ha]) := by
  have H : (a ≫ E.ext₁.biext.lawA.zero) ≫ E.ext₁.biext.π = E.corr (b ≫ E.ext₀.biext.lawB.zero) a
      (by rw [Category.assoc, E.ext₀.biext.lawB.zero_q, MonObj.comp_one, ha]) ≫
        E.ext₁.biext.π := by
    rw [E.corr_π]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      rw [E.ext₁.biext.lawA.zero_q, MonObj.comp_one, ← Category.assoc E.ext₀.biext.π,
        ← Category.assoc E.ext₀.biext.lawB.zero, E.ext₀.biext.lawB.zero_p, Category.id_comp, hb]
    · simp only [Category.assoc, lift_snd]
      rw [E.ext₁.biext.lawA.zero_p, Category.comp_id]
  exact ⟨E.ext₁.biext.isTorsor.existsUnique _ _ H,
    (E.ext₁.biext.isTorsor.existsUnique _ _ H).exists.choose_spec⟩

/-- Naturality in `T`: `⟨b, a⟩ ∘ f = ⟨b ∘ f, a ∘ f⟩`, so that `torsionPairing` is a morphism
`B_n × A_n → G_m` by Yoneda (not a family of unrelated choices on each `T`). -/
theorem NeronComplexData.Pairing.comp_torsionPairing (E : D.Pairing j P eB eA) {T T' : Over S}
    (f : T' ⟶ T) (b : T ⟶ D.bAll.obj) (a : T ⟶ D.aTorsion.obj) (hb : b ≫ D.dB = 1)
    (ha : a ≫ D.dA = 1) (hb' : (f ≫ b) ≫ D.dB = 1) (ha' : (f ≫ a) ≫ D.dA = 1) :
    f ≫ E.torsionPairing b a hb ha = E.torsionPairing (f ≫ b) (f ≫ a) hb' ha' := by
  have h₂ := E.torsionPairing_spec (f ≫ b) (f ≫ a) hb' ha'
  refine h₂.1.unique ?_ h₂.2
  rw [Category.assoc, ← comp_lift, Category.assoc, (E.torsionPairing_spec b a hb ha).2,
    E.comp_corr]
  · simp only [Category.assoc]
  · rw [ha']
    simp only [Category.assoc, E.ext₀.biext.lawB.zero_q, MonObj.comp_one]

/-- Degenerate case: `⟨b, 1⟩ = 1` (the pairing is `G_m`-valued and `corr` is additive in `a`). -/
theorem NeronComplexData.Pairing.torsionPairing_one (E : D.Pairing j P eB eA) {T : Over S}
    (b : T ⟶ D.bAll.obj) (hb : b ≫ D.dB = 1) (h1 : (1 : T ⟶ D.aTorsion.obj) ≫ D.dA = 1) :
    E.torsionPairing b 1 hb h1 = 1 := by
  refine ((E.torsionPairing_spec b 1 hb h1).1.unique (E.torsionPairing_spec b 1 hb h1).2
    ?_).trans rfl
  rw [RightActObj.act_one, E.corr_zero_one, hb, biextension_one_zero_lawA E.ext₁.biext]

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.GroupScheme

section Empty

attribute [local instance] hasSheafify_etale_overEmpty

/-- Morphisms of schemes over `∅` agree (their sources are empty). -/
theorem overEmpty_hom_ext {X Y : Over (∅ : Scheme.{u})} (f g : X ⟶ Y) : f = g :=
  Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)

/-- Over `∅` every subgroup `Γ ⊆ Φ` has `𝒜_Γ = 𝒜` (every `T`-point is the unit). -/
noncomputable def componentSubschemeOverEmpty (𝒜 : Over (∅ : Scheme.{u})) [GrpObj 𝒜]
    [IsCommMonObj 𝒜] (Γ : ∀ T : Over (∅ : Scheme.{u}),
      AddSubgroup ((componentGroup 𝒜).obj.obj (op T))) : ComponentSubscheme 𝒜 Γ where
  obj := 𝒜
  incl := 𝟙 𝒜
  isOpenImmersion := by rw [Over.id_left]; infer_instance
  exists_lift_iff T σ := iff_of_true ⟨σ, Category.comp_id σ⟩ (by
    rw [overEmpty_hom_ext σ 1, ofMul_one, QuotientAddGroup.mk_zero]
    erw [map_zero]
    exact zero_mem _)

/-- Degenerate `NeronComplexData`: `n = 2`, `ℬ = 𝒜` the trivial group scheme over `S = ∅`;
all four subschemes are `𝒜` and both differentials are the identity. -/
noncomputable def neronComplexDataEmpty :
    NeronComplexData 2 (CommGrp.trivial (Over (∅ : Scheme.{0}))).X
      (CommGrp.trivial (Over (∅ : Scheme.{0}))).X where
  bAll := componentSubschemeOverEmpty _ _
  bImage := componentSubschemeOverEmpty _ _
  aTorsion := componentSubschemeOverEmpty _ _
  aNeutral := componentSubschemeOverEmpty _ _
  dB := 𝟙 _
  dB_incl := overEmpty_hom_ext _ _
  dA := 𝟙 _
  dA_incl := overEmpty_hom_ext _ _
  isMonHom_dB := { one_hom := overEmpty_hom_ext _ _, mul_hom := overEmpty_hom_ext _ _ }
  isMonHom_dA := { one_hom := overEmpty_hom_ext _ _, mul_hom := overEmpty_hom_ext _ _ }

end Empty

end AlgebraicGeometry.GroupScheme
