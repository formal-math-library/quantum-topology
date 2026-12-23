import Canon.AlgebraicGeometry.EtaleCohomology.LFunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Topology.LocallyConstant.Algebra

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.LFunction

section LocallyConstantSheaf

variable {X : Scheme.{u}} (A : Type u) [AddCommGroup A]

/-- The presheaf `U ↦ LocallyConstant U A` on `X_ét`. -/
def lcPresheaf : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := .of (LocallyConstant U.unop.left A)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom f.unop.left.base.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A section of `lcPresheaf A` over `V`, as a locally constant function. -/
abbrev toLC {V : X.Etale} (t : (lcPresheaf A ⋙ CategoryTheory.forget AddCommGrpCat).obj (op V)) :
    LocallyConstant V.left A :=
  t

variable {A}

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
    {x : Presieve.FamilyOfElements (lcPresheaf A ⋙ CategoryTheory.forget AddCommGrpCat) R}
    (hx : x.Compatible)
    {Y₁ Y₂ : X.Etale} {f₁ : Y₁ ⟶ U} {f₂ : Y₂ ⟶ U} (h₁ : R f₁) (h₂ : R f₂) (y₁ : Y₁.left)
    (y₂ : Y₂.left) (h : f₁.left y₁ = f₂.left y₂) :
    toLC A (x f₁ h₁) y₁ = toLC A (x f₂ h₂) y₂ := by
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
  have := congrArg (fun t : LocallyConstant W.left A => t z) (hx g₁ g₂ h₁ h₂ hg)
  change toLC A (x f₁ h₁) (g₁.left z) = toLC A (x f₂ h₂) (g₂.left z) at this
  rw [e₁, e₂] at this
  exact (congrArg (toLC A (x f₁ h₁)) hz₁).symm.trans (this.trans (congrArg _ hz₂))

theorem lcPresheaf_isSheaf : Presheaf.IsSheaf X.smallEtaleTopology (lcPresheaf A) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR x hx
  choose Y f y hf hy using exists_of_mem_smallEtaleTopology hR
  have key : ∀ {V : X.Etale} (g : V ⟶ U) (hg : R g) (v : V.left),
      toLC A (x g hg) v = toLC A (x (f (g.left v)) (hf _)) (y (g.left v)) :=
    fun g hg v => compatible_apply_eq hx hg (hf _) v _ (hy _).symm
  let s : U.left → A := fun u => toLC A (x (f u) (hf u)) (y u)
  have hs : IsLocallyConstant s := by
    intro T
    refine isOpen_iff_forall_mem_open.2 fun u hu => ?_
    refine ⟨(f u).left '' (toLC A (x (f u) (hf u)) ⁻¹' T), ?_,
      (f u).left.isOpenMap _ ((toLC A (x (f u) (hf u))).isLocallyConstant T),
      ⟨y u, hu, hy u⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    change s _ ∈ T
    rw [show s ((f u).left v) = _ from (key (f u) (hf u) v).symm]
    exact hv
  refine ⟨(⟨s, hs⟩ : LocallyConstant U.left A), fun V g hg => ?_, fun t ht => ?_⟩
  · refine LocallyConstant.ext fun v => ?_
    exact (key g hg v).symm
  · refine LocallyConstant.ext fun u => ?_
    have := congrArg (fun r : (lcPresheaf A ⋙ CategoryTheory.forget AddCommGrpCat).obj (op (Y u)) =>
      toLC A r (y u)) (ht (f u) (hf u))
    simp only at this
    change toLC A t u = s u
    rw [← hy u]
    exact this.trans (key (f u) (hf u) (y u))

variable (A)

/-- The sheaf `U ↦ LocallyConstant U A` on `X_ét` (the constant sheaf `A`). -/
def lcSheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨lcPresheaf A, lcPresheaf_isSheaf⟩

variable {A} {B : Type u} [AddCommGroup B]

/-- The map `A_X → B_X` induced by `φ : A →+ B`. -/
def lcSheafMap (φ : A →+ B) : (lcSheaf A : Sheaf X.smallEtaleTopology _) ⟶ lcSheaf B :=
  ObjectProperty.homMk
    { app := fun _ => AddCommGrpCat.ofHom (LocallyConstant.mapAddMonoidHom φ)
      naturality := fun _ _ _ => rfl }

/-- Maps out of `lcSheaf A` are determined by their values on sections, pointwise. -/
theorem lcSheaf_hom_ext {f g : (lcSheaf A : Sheaf X.smallEtaleTopology _) ⟶ lcSheaf B}
    (h : ∀ (U : X.Etale) (s : LocallyConstant U.left A) (v : U.left),
      (show LocallyConstant U.left B from f.hom.app (op U) s) v =
        (show LocallyConstant U.left B from g.hom.app (op U) s) v) : f = g := by
  apply (sheafToPresheaf _ _).map_injective
  ext U s
  exact LocallyConstant.ext fun v => h U.unop s v

end LocallyConstantSheaf

section Exactness

variable {X : Scheme.{u}}

/-- A short complex of abelian sheaves on `X_ét` that is exact on sections is exact. -/
theorem exact_of_sections (S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
    (h : ∀ (U : X.Etale) (y : S.X₂.obj.obj (op U)), S.g.hom.app (op U) y = 0 →
      ∃ x, S.f.hom.app (op U) x = y) : S.Exact := by
  rw [S.exact_iff_epi_kernel_lift]
  apply (sheafToPresheaf _ _).epi_of_epi_map
  suffices ∀ U, Epi (((sheafToPresheaf _ _).map (kernel.lift S.g S.f S.zero)).app U) from
    NatTrans.epi_of_epi_app _
  intro U
  rw [AddCommGrpCat.epi_iff_surjective]
  intro y
  have hι : Function.Injective ((kernel.ι S.g).hom.app U) := by
    rw [← AddCommGrpCat.mono_iff_injective]
    infer_instance
  obtain ⟨x, hx⟩ := h U.unop ((kernel.ι S.g).hom.app U y) (by
    have := congrArg (fun φ : kernel S.g ⟶ S.X₃ => φ.hom.app U y) (kernel.condition S.g)
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at this
    exact this.trans (by simp))
  refine ⟨x, hι ?_⟩
  have := congrArg (fun φ => φ.hom.app U x) (kernel.lift_ι S.g S.f S.zero)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at this
  rw [ConcreteCategory.comp_apply] at this
  exact this.trans hx

/-- A map of abelian sheaves on `X_ét` surjective on sections is an epimorphism. -/
theorem epi_of_sections {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (f : F ⟶ G)
    (h : ∀ U : X.Etale, Function.Surjective (f.hom.app (op U))) : Epi f := by
  apply (sheafToPresheaf _ _).epi_of_epi_map
  suffices ∀ U, Epi (((sheafToPresheaf _ _).map f).app U) from NatTrans.epi_of_epi_app _
  intro U
  rw [AddCommGrpCat.epi_iff_surjective]
  exact h U.unop

/-- `(k • 𝟙 F)` acts on sections as `k •`. -/
theorem zsmul_id_app (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (k : ℤ) (U : X.Etale)
    (x : F.obj.obj (op U)) : (k • 𝟙 F).hom.app (op U) x = k • x := by
  change ((sheafToPresheaf _ _).map (k • 𝟙 F)).app (op U) x = _
  rw [Functor.map_zsmul]
  simp

end Exactness

section Adic

variable {X : Scheme.{0}} (ℓ : ℕ)

/-- The reduction `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ`. -/
abbrev redHom (n : ℕ) : ZMod (ℓ ^ (n + 1)) →+* ZMod (ℓ ^ n) :=
  ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))

theorem zmod_pow_zsmul_eq_zero (n : ℕ) (a : ZMod (ℓ ^ n)) : ((ℓ : ℤ) ^ n) • a = 0 := by
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- The system `(ℤ/ℓⁿ)ₙ` on `X_ét` as an `AdicSystem` of sheaves: `Mₙ = U ↦ LocallyConstant U
(ℤ/ℓⁿ)`, the transition maps the reductions. -/
def lcAdicSystem : AdicSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) ℓ where
  obj n := lcSheaf (ZMod (ℓ ^ n))
  transition n := lcSheafMap (redHom ℓ n).toAddMonoidHom
  torsion n := by
    apply (sheafToPresheaf _ _).map_injective
    ext U s
    rw [Functor.map_zero]
    change ((ℓ ^ n : ℤ) • 𝟙 (lcSheaf (ZMod (ℓ ^ n)))).hom.app U s = 0
    rw [zsmul_id_app]
    refine LocallyConstant.ext fun v => ?_
    change ((ℓ : ℤ) ^ n) • (show LocallyConstant U.unop.left (ZMod (ℓ ^ n)) from s) v = 0
    exact zmod_pow_zsmul_eq_zero ℓ n _
  transition_w n := by
    apply (sheafToPresheaf _ _).map_injective
    ext U s
    rw [Functor.map_zero, Functor.map_comp]
    change (lcSheafMap (redHom ℓ n).toAddMonoidHom).hom.app U
      (((ℓ ^ n : ℤ) • 𝟙 (lcSheaf (ZMod (ℓ ^ (n + 1))))).hom.app U s) = 0
    rw [zsmul_id_app]
    refine LocallyConstant.ext fun v => ?_
    change redHom ℓ n (((ℓ : ℤ) ^ n) •
      (show LocallyConstant U.unop.left (ZMod (ℓ ^ (n + 1))) from s) v) = 0
    rw [map_zsmul, ← zmod_pow_zsmul_eq_zero ℓ n (redHom ℓ n _)]
  exact n := by
    refine exact_of_sections _ fun U y hy => ?_
    have hker : ∀ a : ZMod (ℓ ^ (n + 1)), redHom ℓ n a = 0 →
        ∃ b : ZMod (ℓ ^ (n + 1)), ((ℓ : ℤ) ^ n) • b = a := by
      intro a ha
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
      obtain ⟨q, rfl⟩ := ha
      exact ⟨q, by rw [zsmul_eq_mul]; push_cast; rfl⟩
    classical
    let q : ZMod (ℓ ^ (n + 1)) → ZMod (ℓ ^ (n + 1)) := fun a =>
      if h : ∃ b : ZMod (ℓ ^ (n + 1)), ((ℓ : ℤ) ^ n) • b = a then h.choose else 0
    let t : LocallyConstant U.left (ZMod (ℓ ^ (n + 1))) := y
    refine ⟨(t.map q : LocallyConstant U.left (ZMod (ℓ ^ (n + 1)))), ?_⟩
    change ((ℓ ^ n : ℤ) • 𝟙 (lcSheaf (ZMod (ℓ ^ (n + 1))))).hom.app (op U) _ = y
    erw [zsmul_id_app]
    refine LocallyConstant.ext fun v => ?_
    have hv : redHom ℓ n (t v) = 0 := by
      have := congrArg (fun r : LocallyConstant U.left (ZMod (ℓ ^ n)) => r v) hy
      exact this
    have h := hker (t v) hv
    change ((ℓ : ℤ) ^ n) • q (t v) = t v
    simp only [q, dif_pos h]
    exact h.choose_spec
  epi n := by
    refine epi_of_sections _ fun U t => ?_
    have hs : Function.Surjective (redHom ℓ n) := ZMod.ringHom_surjective _
    refine ⟨((show LocallyConstant U.left (ZMod (ℓ ^ n)) from t).map
      (Function.surjInv hs) : LocallyConstant U.left (ZMod (ℓ ^ (n + 1)))), ?_⟩
    refine LocallyConstant.ext fun v => ?_
    exact Function.surjInv_eq hs _

end Adic

section Constant

variable {X : Scheme.{u}} (A : Type u) [AddCommGroup A]

/-- The constant sections: `A → LocallyConstant U A`. -/
def constToLC : (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of A) ⟶ lcPresheaf A where
  app _ := AddCommGrpCat.ofHom LocallyConstant.constAddMonoidHom
  naturality _ _ _ := rfl

omit [AddCommGroup A] in
/-- The sieve of arrows on which a locally constant function is constant covers. -/
theorem constSieve_mem {U : X.Etale} (t : LocallyConstant U.left A) :
    (⟨fun _ f => ∃ c : A, ∀ v, t (f.left v) = c,
      fun {_ _ _} ⟨c, hc⟩ g => ⟨c, fun w => hc (g.left w)⟩⟩ : Sieve U) ∈
      X.smallEtaleTopology U := by
  let W : U.left → U.left.Opens := fun u => ⟨t ⁻¹' {t u}, t.isLocallyConstant _⟩
  let Z : U.left → X.Etale := fun u => Etale.mk ((W u).ι ≫ U.hom)
  let g : ∀ u, Z u ⟶ U := fun u => (Etale.forget _).preimage (Over.homMk (W u).ι rfl)
  have hg : ∀ u, (g u).left = (W u).ι := fun u => by
    change ((Etale.forget _).map (g u)).left = _
    rw [Functor.map_preimage]
    rfl
  refine GrothendieckTopology.superset_covering _ ?_
    ((ofArrows_mem_smallEtaleTopology_iff g).2 ?_)
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨u⟩
    refine ⟨t u, fun v => ?_⟩
    have hv : (g u).left v = (W u).ι v := by rw [hg u]; rfl
    rw [hv]
    exact v.2
  · refine Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 ⟨u, ?_⟩
    rw [hg u]
    exact ⟨⟨u, rfl⟩, rfl⟩

instance : Presheaf.IsLocallySurjective X.smallEtaleTopology (constToLC A) where
  imageSieve_mem {U} s := by
    refine GrothendieckTopology.superset_covering _ ?_ (constSieve_mem A (X := X) s)
    rintro V f ⟨c, hc⟩
    refine ⟨c, ?_⟩
    refine LocallyConstant.ext fun v => ?_
    exact (hc v).symm

instance : Presheaf.IsLocallyInjective X.smallEtaleTopology (constToLC A) where
  equalizerSieve_mem {U} x y h := by
    by_cases hU : Nonempty U.unop.left
    · obtain ⟨u⟩ := hU
      have : x = y := congrArg (fun r : LocallyConstant U.unop.left A => r u) h
      subst this
      rw [Presheaf.equalizerSieve_self_eq_top]
      exact GrothendieckTopology.top_mem _ _
    · refine GrothendieckTopology.superset_covering _ ?_
        ((ofArrows_mem_smallEtaleTopology_iff (X := X) (W := U.unop)
          (fun e : Empty => e.elim : ∀ e : Empty, (fun e : Empty => e.elim) e ⟶ U.unop)).2
          (Set.eq_univ_of_forall fun u => (hU ⟨u⟩).elim))
      rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro _ _ ⟨e⟩
      exact e.elim

/-- `U ↦ LocallyConstant U A` is the constant sheaf `A`: the constant sections induce an
isomorphism after sheafification (they are locally injective and locally surjective). -/
def lcSheafIsoConstant :
    lcSheaf A ≅ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of A) :=
  have hW : X.smallEtaleTopology.W (constToLC A) :=
    GrothendieckTopology.W_of_isLocallyBijective _ _
  have : IsIso ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (constToLC A)) :=
    (GrothendieckTopology.W_iff _ _).1 hW
  sheafificationIso (lcSheaf A) ≪≫
    (asIso ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (constToLC A))).symm

end Constant

section Constructible

variable {X : Scheme.{u}}

/-- Base change along `𝟙 Y` is the identity functor of `Y_et`. -/
def etaleBaseChangeIdIso (Y : Scheme.{u}) : Hom.etaleBaseChange (𝟙 Y) ≅ 𝟭 Y.Etale :=
  ((Etale.forgetFullyFaithful Y).whiskeringRight Y.Etale).preimageIso
    ((Iso.refl _ : Hom.etaleBaseChange (𝟙 Y) ⋙ Etale.forget Y ≅
        Etale.forget Y ⋙ CategoryTheory.Over.pullback (𝟙 Y)) ≪≫
      Functor.isoWhiskerLeft (Etale.forget Y) Over.pullbackId ≪≫ Functor.rightUnitor _ ≪≫
        (Functor.leftUnitor _).symm)

/-- Every presheaf on `Y_et` has a left Kan extension along base change by `𝟙 Y`. -/
theorem hasLeftKanExtension_etaleBaseChange_id (Y : Scheme.{u})
    (P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (Hom.etaleBaseChange (𝟙 Y)).op.HasLeftKanExtension P := by
  have : (Hom.etaleBaseChange (𝟙 Y)).op.IsEquivalence :=
    Functor.isEquivalence_of_iso (NatIso.op (etaleBaseChangeIdIso Y))
  have := isLeftAdjoint_iff_hasTerminal_costructuredArrow.1
    (inferInstance : (Hom.etaleBaseChange (𝟙 Y)).op.IsLeftAdjoint)
  have : (Hom.etaleBaseChange (𝟙 Y)).op.HasPointwiseLeftKanExtension P := fun _ ↦ inferInstance
  infer_instance

attribute [local instance] hasLeftKanExtension_etaleBaseChange_id

/-- The inverse image presheaf along `𝟙 Y` is the identity. -/
def etaleInverseImagePresheafIdIso (Y : Scheme.{u}) :
    Hom.etaleInverseImagePresheaf AddCommGrpCat.{u} (𝟙 Y) ≅ 𝟭 _ :=
  ((Hom.etaleBaseChange (𝟙 Y)).op.lanAdjunction AddCommGrpCat.{u}).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).mapIso
        (NatIso.op (etaleBaseChangeIdIso Y))))

/-- The inverse image sheaf along `𝟙 Y` is the identity. -/
def etaleInverseImageIdIso (Y : Scheme.{u}) :
    Hom.etaleInverseImage AddCommGrpCat.{u} (𝟙 Y) ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (etaleInverseImagePresheafIdIso Y) _ ≪≫
    Functor.leftUnitor _) ≪≫ asIso (sheafificationAdjunction _ _).counit

/-- The stalk of the constant sheaf `M` at a geometric point is `M`. -/
def sheafFiberConstantSheafIso (x : X.GeometricPoint) (M : AddCommGrpCat.{u}) :
    ((pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u})).obj
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj M) ≅ M :=
  let c : (CategoryOfElements.π (pointSmallEtale x.hom).fiber).op ⋙
      (Functor.const X.Etaleᵒᵖ).obj M ≅ (Functor.const _).obj M :=
    NatIso.ofComponents (fun _ ↦ Iso.refl M) (fun _ ↦ rfl)
  ((pointSmallEtale x.hom).presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}).app
    ((Functor.const _).obj M) ≪≫ HasColimit.isoOfNatIso c ≪≫
    colimit.isoColimitCocone ⟨_, isColimitConstCocone _ M⟩

variable (A : Type u) [AddCommGroup A]

/-- Restricting `U ↦ LocallyConstant U A` along an étale `j : W → X` gives the same sheaf on
`W_ét`. -/
def etaleComposeLCIso {Y : Scheme.{u}} (j : Y ⟶ X) [Etale j] :
    j.etaleCompose.op ⋙ (lcSheaf A : Sheaf X.smallEtaleTopology _).obj ≅ (lcSheaf A).obj :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- The sheaf `(ℤ/ℓⁿ)_X = U ↦ LocallyConstant U A` of a finite `A` is constructible: one stratum
`X` itself, on which it is constant. -/
theorem isStratifiedConstructibleEtale_lcSheaf [Finite A] :
    X.IsStratifiedConstructibleEtale (lcSheaf A) := by
  refine ⟨⟨Unit, inferInstance, fun _ => X, fun _ => 𝟙 X, fun _ => inferInstance,
    fun _ P => hasLeftKanExtension_etaleBaseChange_id X P,
    fun s t h => (h (Subsingleton.elim s t)).elim,
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(), x, rfl⟩,
    fun _ => ⟨⊤, GrothendieckTopology.top_mem _ _, fun W _ _ => ⟨AddCommGrpCat.of A, ⟨?_⟩⟩⟩⟩,
    fun x => ?_⟩
  · exact Functor.isoWhiskerLeft W.hom.etaleCompose.op
        ((sheafToPresheaf _ _).mapIso ((etaleInverseImageIdIso X).app (lcSheaf A))) ≪≫
      etaleComposeLCIso A W.hom ≪≫ (sheafToPresheaf _ _).mapIso (lcSheafIsoConstant A)
  · exact Finite.of_equiv A (((pointSmallEtale x.hom).sheafFiber.mapIso
      (lcSheafIsoConstant A) ≪≫
        sheafFiberConstantSheafIso x _).addCommGroupIsoToAddEquiv.toEquiv.symm)

end Constructible

section EllAdic

variable (ℓ : ℕ) [NeZero ℓ] (X : Scheme.{0})

/-- The `ℓ`-adic sheaf `ℤ_ℓ = (ℤ/ℓⁿ)ₙ` on `X_ét`, as `U ↦ LocallyConstant U (ℤ/ℓⁿ)` with the
reductions as transition maps. -/
def lcEllAdicSheaf : X.EllAdicSheaf ℓ where
  toAdicSystem := lcAdicSystem ℓ
  constructible n := by
    have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (NeZero.ne ℓ)⟩
    exact isStratifiedConstructibleEtale_lcSheaf (ZMod (ℓ ^ n))

/-- The constant `ℚ_ℓ`-sheaf `ℚ_ℓ` on `X_ét`. -/
def lcRatEllAdicSheaf : X.RatEllAdicSheaf ℓ := ⟨lcEllAdicSheaf ℓ X⟩

end EllAdic

section Setup

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type) [Field k]

/-- `ℙ¹_k = Proj k[T₀, T₁]`. -/
abbrev projLine : Scheme.{0} := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)

/-- `T₀` has degree `1`. -/
theorem X_zero_mem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈
    MvPolynomial.homogeneousSubmodule (Fin 2) k 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X k 0)

/-- `(k[T₀, T₁]_{T₀})₀ = k[T₁/T₀]` is not the zero ring. -/
theorem nontrivial_away : Nontrivial (HomogeneousLocalization.Away
    (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X 0)) := by
  have : Nontrivial (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) :=
    OreLocalization.nontrivial_of_nonZeroDivisors
      (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero 0))
  refine nontrivial_of_ne 0 1 fun h => zero_ne_one (α := Localization.Away
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) ?_
  have := congrArg HomogeneousLocalization.val h
  rwa [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one] at this

/-- If `T₀, T₁ ∈ I`, the irrelevant ideal `(T₀, T₁)` of `k[T₀, T₁]` lies in `I`. -/
theorem irrelevant_le_of_X_mem {I : Ideal (MvPolynomial (Fin 2) k)}
    (h₀ : MvPolynomial.X 0 ∈ I) (h₁ : MvPolynomial.X 1 ∈ I) :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) k)).toIdeal ≤ I := by
  intro a ha
  have h0 : MvPolynomial.coeff 0 a = 0 := by
    have ha' : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 2) k) a 0 :
        MvPolynomial (Fin 2) k) = 0 := ha
    rw [show (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 2) k) a 0 :
        MvPolynomial (Fin 2) k) = MvPolynomial.homogeneousComponent 0 a from
      MvPolynomial.decomposition.decompose'_apply a 0,
      MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_eq_zero] at ha'
    exact ha'
  have hspan : a ∈ Ideal.span (MvPolynomial.X '' Set.univ : Set (MvPolynomial (Fin 2) k)) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (MvPolynomial.mem_support_iff.1 hm) h0
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0
    exact ⟨i, Set.mem_univ _, hi⟩
  refine (Ideal.span_le.2 ?_) hspan
  rintro _ ⟨i, -, rfl⟩
  fin_cases i
  · exact h₀
  · exact h₁

/-- A homogeneous `f` of degree `n` lies in a prime `P ∋ T₀`, `T₁ ∉ P`, iff its `T₁ⁿ`-coefficient
vanishes. -/
theorem mem_iff_coeff_eq_zero {P : Ideal (MvPolynomial (Fin 2) k)} (hP : P.IsPrime)
    (h₀ : MvPolynomial.X 0 ∈ P) (h₁ : MvPolynomial.X 1 ∉ P) {n : ℕ}
    {f : MvPolynomial (Fin 2) k} (hf : f.IsHomogeneous n) :
    f ∈ P ↔ MvPolynomial.coeff (Finsupp.single 1 n) f = 0 := by
  set c := MvPolynomial.coeff (Finsupp.single 1 n) f
  have hsub : f - MvPolynomial.monomial (Finsupp.single 1 n) c ∈ P := by
    refine (Ideal.span_le.2 ?_) ((MvPolynomial.mem_ideal_span_X_image (s := {0})).2 ?_)
    · rintro _ ⟨i, hi, rfl⟩
      rw [Set.mem_singleton_iff.1 hi]
      exact h₀
    intro m hm
    refine ⟨0, rfl, fun hm0 => ?_⟩
    have hm' : m = Finsupp.single 1 (m 1) := by
      ext i
      fin_cases i
      · simpa using hm0
      · simp
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial] at hm
    have hmn : m = Finsupp.single 1 n := by
      by_cases hc : MvPolynomial.coeff m f = 0
      · rw [hc, zero_sub, neg_ne_zero] at hm
        by_contra hne
        exact hm (if_neg (Ne.symm hne))
      · have hdeg := hf hc
        rw [hm'] at hdeg ⊢
        congr 1
        simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hdeg
    subst hmn
    simp [c] at hm
  constructor
  · intro hfP
    by_contra hc
    have hmon : MvPolynomial.monomial (Finsupp.single 1 n) c ∈ P := by
      simpa using P.sub_mem hfP hsub
    rw [← MvPolynomial.C_mul_X_pow_eq_monomial] at hmon
    rcases hP.mem_or_mem hmon with hC | hX
    · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hC
        ((Ne.isUnit hc).map MvPolynomial.C))
    · exact h₁ (hP.mem_of_pow_mem _ hX)
  · intro hc
    simpa [hc] using hsub

/-- `V₊(T₀) ⊆ ℙ¹_k` has at most one point (it is `∞ = (T₀)`). -/
theorem subsingleton_compl_basicOpen :
    ((Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X 0) :
      Set (projLine k))ᶜ).Subsingleton := by
  intro x hx y hy
  rw [Set.mem_compl_iff, SetLike.mem_coe, Proj.mem_basicOpen, not_not] at hx hy
  have h₁ : ∀ z : projLine k, MvPolynomial.X 0 ∈ z.asHomogeneousIdeal →
      MvPolynomial.X 1 ∉ z.asHomogeneousIdeal := fun z h0 h1 =>
    z.not_irrelevant_le (irrelevant_le_of_X_mem k h0 h1)
  have key : x.asHomogeneousIdeal.toIdeal = y.asHomogeneousIdeal.toIdeal := by
    ext a
    rw [x.asHomogeneousIdeal.isHomogeneous.mem_iff, y.asHomogeneousIdeal.isHomogeneous.mem_iff]
    refine forall_congr' fun i => ?_
    have hi := (MvPolynomial.mem_homogeneousSubmodule _ _).1
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 2) k) a i).2
    rw [mem_iff_coeff_eq_zero k (P := x.asHomogeneousIdeal.toIdeal) x.isPrime hx (h₁ x hx) hi,
      mem_iff_coeff_eq_zero k (P := y.asHomogeneousIdeal.toIdeal) y.isPrime hy (h₁ y hy) hi]
  exact ProjectiveSpectrum.ext (HomogeneousIdeal.toIdeal_injective key)

/-- `𝔸¹_k = D₊(T₀) = Spec (k[T₀, T₁]_{T₀})₀ ⊆ ℙ¹_k`. -/
abbrev affineLine : Scheme.{0} :=
  Spec (.of (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.X 0)))

/-- The open immersion `𝔸¹_k ↪ ℙ¹_k` onto `D₊(T₀)`. -/
def affineLineι : affineLine k ⟶ projLine k :=
  Proj.awayι _ _ (X_zero_mem k) one_pos

instance : IsOpenImmersion (affineLineι k) := by
  unfold affineLineι
  infer_instance

instance : Nonempty (affineLine k) := by
  have := nontrivial_away k
  exact inferInstanceAs (Nonempty (PrimeSpectrum _))

/-- The structure map `f₀ : 𝔸¹_k → ℙ¹_k → Spec k`, through `Spec (k[T₀, T₁])₀`. -/
def affineLineToSpec : affineLine k ⟶ Spec (.of k) :=
  affineLineι k ≫ Proj.toSpecZero _ ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 2) k 0)))

/-- `X_{k̄}` has a closed point for a nonempty quasi-compact `k`-scheme `X`. -/
theorem exists_isClosed_geometricBaseChange {X : Scheme.{0}} [CompactSpace X] [Nonempty X]
    (f : X ⟶ Spec (.of k)) : ∃ u : Scheme.geometricBaseChange f, IsClosed ({u} : Set _) := by
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    (Nonempty.some inferInstance) (default : Spec (.of (AlgebraicClosure k)))
    (Subsingleton.elim _ _)
  have : CompactSpace (Scheme.geometricBaseChange f) := by
    unfold Scheme.geometricBaseChange
    infer_instance
  obtain ⟨u, -, hu⟩ := isClosed_univ.exists_closed_singleton ⟨z, trivial⟩
  exact ⟨u, hu⟩

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]

instance : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩

/-- The setup of §3 on `U₀ = 𝔸¹_k = ℙ¹_k ∖ {∞}`, `F₀ = ℚ_ℓ` the constant (hence lisse)
`ℚ_ℓ`-sheaf, and `u` a closed point of `𝔸¹_{k̄}`, for a prime `ℓ ≠ char k`. -/
def setupAffineLine (hℓ : (ℓ : k) ≠ 0) : FundamentalEstimateSetup k ℓ where
  natCast_ne_zero := hℓ
  removed := (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X 0) :
    Set (projLine k))ᶜ
  finite_removed := (subsingleton_compl_basicOpen k).finite
  isClosed_removed x hx := by
    rw [← (subsingleton_compl_basicOpen k).eq_singleton_of_mem hx]
    exact (Proj.basicOpen _ _).isOpen.isClosed_compl
  U₀ := affineLine k
  j := affineLineι k
  range_j := by
    rw [compl_compl, ← Scheme.Hom.coe_opensRange]
    exact congrArg SetLike.coe (Proj.opensRange_awayι _ _ (X_zero_mem k) one_pos)
  f₀ := affineLineToSpec k
  f₀_eq := rfl
  F₀ := lcRatEllAdicSheaf ℓ _
  lisse n := ⟨⊤, GrothendieckTopology.top_mem _ _, fun W _ _ => ⟨.of (ZMod (ℓ ^ n)),
    ⟨etaleComposeLCIso _ W.hom ≪≫ (sheafToPresheaf _ _).mapIso (lcSheafIsoConstant _)⟩⟩⟩
  u := (exists_isClosed_geometricBaseChange k (affineLineToSpec k)).choose
  isClosed_u := (exists_isClosed_geometricBaseChange k (affineLineToSpec k)).choose_spec

end Setup

/-- Deligne's setup (3.1) over `𝔽₂`, `ℓ = 3 ≠ 2`: `U₀ = 𝔸¹_{𝔽₂} = ℙ¹_{𝔽₂} ∖ {∞}`, `F₀ = ℚ₃`
the constant (lisse) `ℚ₃`-sheaf, `u` a closed point of `𝔸¹_{𝔽̄₂}`. -/
def setupAffineLineZModTwo : FundamentalEstimateSetup (ZMod 2) 3 :=
  setupAffineLine (ZMod 2) 3 (by decide)

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.LFunction
