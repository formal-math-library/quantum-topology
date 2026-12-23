import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Associativity
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleHom

/-!
# Elementary tensors in a sheafified tensor product

For a relative bimodule `T` along `f` the sheaf `T ⊗ M` receives the elementary tensors `t ⊗ m`. A
map of sheaves out of it is determined by its values on them, and so is a map out of an iterated
product. On them the associativity isomorphism is `t ⊗ (s ⊗ m) ↦ (t ⊗ s) ⊗ m`.

## Main results

* `LanglandsSatake.hom_ext_sheafTmul`, `LanglandsSatake.hom_ext_sheafTmul₂`
* `LanglandsSatake.compSheafTensorIso_hom_sheafTmul`
* `LanglandsSatake.sheafTensorIsoOfStalk_hom_sheafTmul`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite ClassicalLanglands

open ClassicalLanglands.RelativeBimodule (Nhds nhdsMap)

namespace SatakePackage.LanglandsSatake

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

section Presheaf

variable {M M' : PresheafOfModules.{u} R.obj}

/-- The elementary tensor `t ⊗ m` in the sheaf `T ⊗ M`. -/
def sheafTmul {U : Opens X} (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    (T.sheafTensor.obj M).val.obj (op U) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.app (T.tensor.obj M)).app (op U)
    (T.tmul V t m)

variable {U : Opens X} (V : Nhds f U)

/-- The map induced by a map of modules on elementary tensors. -/
theorem sheafTensor_map_sheafTmul (φ : M ⟶ M') (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    (T.sheafTensor.map φ).val.app (op U) (sheafTmul T V t m) =
      sheafTmul T V t (φ.app (op V.1) m) := by
  have h := congr($(((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.naturality
    (T.tensor.map φ))).app (op U) (T.tmul V t m))
  exact h.symm.trans (congrArg _ (T.tensorMapApp_tmul φ V t m))

/-- Maps out of `T ⊗ M` agreeing on elementary tensors are equal. -/
theorem hom_ext_sheafTmul {N : SheafOfModules.{u} S} {φ ψ : T.sheafTensor.obj M ⟶ N}
    (h : ∀ (U : Opens X) (V : Nhds f U) t (m : M.obj (op V.1)),
      φ.val.app (op U) (sheafTmul T V t m) = ψ.val.app (op U) (sheafTmul T V t m)) : φ = ψ :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).homEquiv _ _).injective <|
    (PresheafOfModules.toPresheaf S.obj).map_injective <| NatTrans.ext <| funext fun U =>
      AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => h U.unop V t m)

/-- A map of bimodules bijective on stalks sends `t ⊗ m` to `θ t ⊗ m`. -/
theorem sheafTensorIsoOfStalk_hom_sheafTmul {T' : RelativeBimodule f S.obj R.obj}
    (θ : T.carrier ⟶ T'.carrier) (hθ : RelativeBimodule.IsBimoduleMap T T' θ)
    (h : ∀ x, Function.Bijective (RelativeBimodule.rightStalkMap θ x))
    (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    ((RelativeBimodule.sheafTensorIsoOfStalk θ hθ h).hom.app M).val.app (op U)
        (sheafTmul T V t m) = sheafTmul T' V (θ.app (op U) t) m := by
  have e := congr($(((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.naturality
    ((RelativeBimodule.tensorMapBimodule θ hθ).app M))).app (op U) (T.tmul V t m))
  exact e.symm.trans (congrArg _ (RelativeBimodule.tensorMapBimoduleApp_tmul θ hθ M V t m))

end Presheaf

/-- The value of a composite of two maps of sheaves of modules, from theirs. -/
theorem comp_app_eq {A B C : SheafOfModules.{u} S} (a : A ⟶ B) (b : B ⟶ C) {U : Opens X}
    {x : A.val.obj (op U)} {y : B.val.obj (op U)} {z : C.val.obj (op U)}
    (h₁ : a.val.app (op U) x = y) (h₂ : b.val.app (op U) y = z) :
    (a ≫ b).val.app (op U) x = z :=
  (congrArg (b.val.app (op U)) h₁).trans h₂

/-- A map induced by `φ`, followed by `α`, on elementary tensors. -/
theorem map_comp_sheafTmul {M M' : SheafOfModules.{u} R} (φ : M ⟶ M') {N : SheafOfModules.{u} S}
    (α : T.sheafTensorOnSheaves.obj M' ⟶ N) {U : Opens X} (V : Nhds f U)
    (t : T.carrier.obj (op U)) (m : M.val.obj (op V.1)) :
    (T.sheafTensorOnSheaves.map φ ≫ α).val.app (op U) (sheafTmul T (M := M.val) V t m) =
      α.val.app (op U) (sheafTmul T (M := M'.val) V t (φ.val.app (op V.1) m)) :=
  congrArg (α.val.app (op U)) (sheafTensor_map_sheafTmul T V φ.val t m)

variable {Z : TopCat.{u}} {g : Y ⟶ Z} {Q : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (T' : RelativeBimodule g R.obj Q.obj)

/-- Maps out of an iterated product agreeing on iterated elementary tensors are equal. -/
theorem hom_ext_sheafTmul₂ {M : PresheafOfModules.{u} Q.obj} {N : SheafOfModules.{u} S}
    {φ ψ : T.sheafTensorOnSheaves.obj (T'.sheafTensor.obj M) ⟶ N}
    (h : ∀ (U : Opens X) (V : Nhds f U) (W : Nhds g V.1) t s (m : M.obj (op W.1)),
      φ.val.app (op U) (sheafTmul T V t (sheafTmul T' W s m)) =
        ψ.val.app (op U) (sheafTmul T V t (sheafTmul T' W s m))) : φ = ψ := by
  apply (T.sheafTensorAdjunction.homEquiv _ _).injective
  refine hom_ext_sheafTmul T' fun V W s m => T.homSections_ext fun U t => ?_
  exact h U.1 ⟨V, U.2⟩ W t s m

/-- The double adjunct of a map at an elementary tensor. -/
theorem joinApp_curryValue {M : PresheafOfModules.{u} Q.obj} {P : PresheafOfModules.{u} S.obj}
    (φ : T.tensorObj (T'.tensorObj M) ⟶ P) {U : Opens X} (V : Nhds f U) (W : Nhds g V.1)
    (hW : U ≤ (Opens.map (f ≫ g)).obj W.1) (t : T.carrier.obj (op U))
    (s : T'.carrier.obj (op V.1)) (m : M.obj (op W.1)) :
    T.joinApp T' (T'.curryValue (T.curry φ) W.1 m) ⟨U, hW⟩ (T.tmul V t s) =
      φ.app (op U) (T.tmul V t (T'.tmul W s m)) := by
  refine (T.joinApp_tmul T' _ ⟨U, hW⟩ V t s).trans ?_
  change φ.app (op U) _ = _
  exact congrArg (φ.app (op U)) ((congrArg (T.tmul (RelativeBimodule.nhdsOver hW V) t)
    (T'.restrict_tmul (homOfLE inf_le_left) W s m).symm).trans
      (T.tmul_map (M := T'.tensorObj M) V (V' := RelativeBimodule.nhdsOver hW V)
        (homOfLE inf_le_left) t (T'.tmul W s m)))

/-- The bijection of the adjunction of tensor products and homomorphisms. -/
private theorem tensorAdjunction_homEquiv {X Y : TopCat.{u}} {f : X ⟶ Y}
    {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (T : RelativeBimodule f S R)
    {M : PresheafOfModules.{u} R} {N : PresheafOfModules.{u} S} (φ : T.tensor.obj M ⟶ N) :
    T.tensorAdjunction.homEquiv M N φ = T.curry φ := by
  unfold RelativeBimodule.tensorAdjunction
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- Associativity of the presheaf products on elementary tensors. -/
theorem compTensorIso_hom_tmul {M : PresheafOfModules.{u} Q.obj} {U : Opens X} (V : Nhds f U)
    (W : Nhds g V.1) (t : T.carrier.obj (op U)) (s : T'.carrier.obj (op V.1))
    (m : M.obj (op W.1)) :
    ((T.compTensorIso T').hom.app M).app (op U) (T.tmul V t (T'.tmul W s m)) =
      (T.comp T').tmul ⟨W.1, V.2.trans ((Opens.map f).map (homOfLE W.2)).le⟩ (T.tmul V t s) m := by
  let adj₁ := (T'.tensorAdjunction.comp T.tensorAdjunction).ofNatIsoRight (T.homHomIso T')
  have e := adj₁.homEquiv_leftAdjointUniq_hom_app (T.comp T').tensorAdjunction M
  have hW : U ≤ (Opens.map (f ≫ g)).obj W.1 := V.2.trans ((Opens.map f).map (homOfLE W.2)).le
  have key : ∀ {P : PresheafOfModules.{u} S.obj} (φ : (T'.tensor ⋙ T.tensor).obj M ⟶ P),
      adj₁.homEquiv M P φ = T'.curry (T.curry φ) ≫ (T.homHomIso T').hom.app P := fun {P} φ => by
    refine (Adjunction.homEquiv_ofNatIsoRight_apply _ (T.homHomIso T') φ).trans
      (congrArg (· ≫ (T.homHomIso T').hom.app P) ?_)
    rw [Adjunction.comp_homEquiv]
    exact (congrArg (T'.tensorAdjunction.homEquiv _ _) (tensorAdjunction_homEquiv T φ)).trans
      (tensorAdjunction_homEquiv T' _)
  replace e := (key _).symm.trans e
  have e' := congrArg (fun a => (a.app (op W.1)) m) e
  have e'' : T.join T' ((T'.curryValue (T.curry ((T.compTensorIso T').hom.app M)) W.1 m)) =
      ((T.comp T').tensorAdjunction.unit.app M).app (op W.1) m := e'
  have hu : (T.comp T').tensorAdjunction.unit.app M = (T.comp T').curry (𝟙 _) :=
    ((T.comp T').tensorAdjunction.homEquiv_id M).symm.trans (tensorAdjunction_homEquiv _ _)
  rw [hu] at e''
  have e₃ := congrArg (fun z : (T.comp T').homSections _ W.1 =>
    z.1 ⟨U, hW⟩ (T.tmul V t s)) e''
  have e₄ : T.joinApp T' (T'.curryValue (T.curry ((T.compTensorIso T').hom.app M)) W.1 m)
      ⟨U, hW⟩ (T.tmul V t s) = (T.comp T').tmul ⟨W.1, hW⟩ (T.tmul V t s) m := e₃
  exact (joinApp_curryValue T T' ((T.compTensorIso T').hom.app M) V W hW t s m).symm.trans e₄

/-- The unit of `T ⊗ - ⊣ Hom(T, -)` on sheaves gives the elementary tensors. -/
private theorem sheafTensorAdjunction_unit_apply {M : SheafOfModules.{u} R} {U : Opens X}
    (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.val.obj (op V.1)) :
    (show T.homSections _ V.1 from
        (T.sheafTensorAdjunction.unit.app M).val.app (op V.1) m).1 ⟨U, V.2⟩ t =
      sheafTmul T V t m :=
  rfl

/-- The same from presheaves. -/
private theorem presheafSheafTensorAdjunction_unit_apply {M : PresheafOfModules.{u} R.obj}
    {U : Opens X} (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    (show T.homSections _ V.1 from
        (T.presheafSheafTensorAdjunction.unit.app M).app (op V.1) m).1 ⟨U, V.2⟩ t =
      sheafTmul T V t m :=
  rfl

/-- A map into `Hom(T, N)` followed by the map induced by `φ`, on sections. -/
private theorem comp_sheafHom_map_apply {M : PresheafOfModules.{u} R.obj}
    {N N' : SheafOfModules.{u} S} (a : M ⟶ (T.sheafHom.obj N).val) (φ : N ⟶ N') {U : Opens X}
    (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    (show T.homSections _ V.1 from
        (a ≫ (T.sheafHom ⋙ SheafOfModules.forget R).map φ).app (op V.1) m).1 ⟨U, V.2⟩ t =
      φ.val.app (op U) ((show T.homSections _ V.1 from a.app (op V.1) m).1 ⟨U, V.2⟩ t) :=
  rfl

/-- Tensoring sees only the associated sheaf, on elementary tensors. -/
theorem tensorSheafifyIso_hom_sheafTmul {M : PresheafOfModules.{u} R.obj} {U : Opens X}
    (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    (T.tensorSheafifyIso.hom.app M).val.app (op U)
        (sheafTmul T (M := ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M).val) V t
          (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app M).app (op V.1) m)) =
      sheafTmul T V t m := by
  obtain ⟨adj₁, hadj, q⟩ : ∃ adj₁ : PresheafOfModules.sheafification (𝟙 R.obj) ⋙
        T.sheafTensorOnSheaves ⊣ T.sheafHom ⋙ SheafOfModules.forget R,
      (show T.homSections _ V.1 from (adj₁.unit.app M).app (op V.1) m).1 ⟨U, V.2⟩ t =
        sheafTmul T (M := ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M).val) V t
          (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app M).app (op V.1) m) ∧
      T.tensorSheafifyIso = adj₁.leftAdjointUniq T.presheafSheafTensorAdjunction := by
    refine ⟨_, ?_, rfl⟩
    exact sheafTensorAdjunction_unit_apply T V t _
  have e := adj₁.unit_leftAdjointUniq_hom_app T.presheafSheafTensorAdjunction M
  rw [← q] at e
  have e' := congr(($e).app (op V.1) m |> fun z : T.homSections _ V.1 => z.1 ⟨U, V.2⟩ t)
  exact (congrArg ((T.tensorSheafifyIso.hom.app M).val.app (op U)) hadj.symm).trans
    (((comp_sheafHom_map_apply T (adj₁.unit.app M) (T.tensorSheafifyIso.hom.app M) V t m).symm.trans
      e').trans (presheafSheafTensorAdjunction_unit_apply T V t m))

/-- The components of a reassociated composite of whiskered isomorphisms. -/
private theorem whiskered_iso_hom_app {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ E) (K : B ⥤ D) (L : D ⥤ E)
    {J : A ⥤ D} (e : G ⋙ H ≅ K ⋙ L) (a : F ⋙ K ≅ J) (M : A) :
    (Functor.associator F G H ≪≫ Functor.isoWhiskerLeft F e ≪≫ (Functor.associator F K L).symm ≪≫
      Functor.isoWhiskerRight a L).hom.app M = e.hom.app (F.obj M) ≫ L.map (a.hom.app M) := by
  simp

/-- The associativity isomorphism is that of presheaves, sheafified. -/
private theorem compSheafTensorIso_hom_app (M : PresheafOfModules.{u} Q.obj) :
    (RelativeBimodule.compSheafTensorIso T T').hom.app M =
      T.tensorSheafifyIso.hom.app (T'.tensor.obj M) ≫
        (PresheafOfModules.sheafification (𝟙 S.obj)).map ((T.compTensorIso T').hom.app M) :=
  whiskered_iso_hom_app T'.tensor (PresheafOfModules.sheafification (𝟙 R.obj))
    T.sheafTensorOnSheaves T.tensor (PresheafOfModules.sheafification (𝟙 S.obj))
    T.tensorSheafifyIso (T.compTensorIso T') M

/-- **Associativity of the sheafified products on elementary tensors.** -/
theorem compSheafTensorIso_hom_sheafTmul {M : PresheafOfModules.{u} Q.obj} {U : Opens X}
    (V : Nhds f U) (W : Nhds g V.1) (t : T.carrier.obj (op U)) (s : T'.carrier.obj (op V.1))
    (m : M.obj (op W.1)) :
    ((RelativeBimodule.compSheafTensorIso T T').hom.app M).val.app (op U)
        (sheafTmul T V t (sheafTmul T' W s m)) =
      sheafTmul (T.comp T') ⟨W.1, V.2.trans ((Opens.map f).map (homOfLE W.2)).le⟩
        (T.tmul V t s) m := by
  have h₁ := tensorSheafifyIso_hom_sheafTmul T (M := T'.tensor.obj M) V t (T'.tmul W s m)
  have h₂ := congr($(((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.naturality
    ((T.compTensorIso T').hom.app M))).app (op U) (T.tmul V t (T'.tmul W s m)))
  rw [compSheafTensorIso_hom_app]
  exact comp_app_eq _ _ h₁ (h₂.symm.trans (congrArg _ (compTensorIso_hom_tmul T T' V W t s m)))

/-- Maps out of a product iterated three times agreeing on iterated elementary tensors are
equal. -/
theorem hom_ext_sheafTmul₃ {W₀ : TopCat.{u}} {e : Z ⟶ W₀}
    {P : Sheaf (Opens.grothendieckTopology W₀) RingCat.{u}}
    (T'' : RelativeBimodule e Q.obj P.obj) {M : PresheafOfModules.{u} P.obj}
    {N : SheafOfModules.{u} S}
    {φ ψ : T.sheafTensorOnSheaves.obj (T'.sheafTensorOnSheaves.obj (T''.sheafTensor.obj M)) ⟶ N}
    (h : ∀ (U : Opens X) (V : Nhds f U) (V' : Nhds g V.1) (V'' : Nhds e V'.1) t s r
      (m : M.obj (op V''.1)),
      φ.val.app (op U) (sheafTmul T V t (sheafTmul T' V' s (sheafTmul T'' V'' r m))) =
        ψ.val.app (op U) (sheafTmul T V t (sheafTmul T' V' s (sheafTmul T'' V'' r m)))) :
    φ = ψ := by
  apply (T.sheafTensorAdjunction.homEquiv _ _).injective
  refine hom_ext_sheafTmul₂ T' T'' fun V V' V'' s r m => T.homSections_ext fun U t => ?_
  exact h U.1 ⟨V, U.2⟩ V' V'' t s r m

section CompIso

variable (T₃ : RelativeBimodule (f ≫ g) S.obj Q.obj) (θ : (T.comp T').carrier ⟶ T₃.carrier)
  (hθ : RelativeBimodule.IsBimoduleMap (T.comp T') T₃ θ)
  (h : ∀ x, Function.Bijective (RelativeBimodule.rightStalkMap θ x))

/-- A map `T ⊗ T' ⟶ T₃` bijective on stalks makes the tensor product with `T₃` the composite of
those with `T'` and with `T`. -/
def sheafTensorCompIso :
    T'.sheafTensorOnSheaves ⋙ T.sheafTensorOnSheaves ≅ T₃.sheafTensorOnSheaves :=
  NatIso.ofComponents
    (fun M => (RelativeBimodule.compSheafTensorIso T T').app M.val ≪≫
      (RelativeBimodule.sheafTensorIsoOfStalk (T' := T₃) θ hθ h).app M.val)
    fun φ => (RelativeBimodule.compSheafTensorIso T T' ≪≫
      RelativeBimodule.sheafTensorIsoOfStalk (T' := T₃) θ hθ h).hom.naturality φ.val

/-- The composite sends `t ⊗ (s ⊗ m)` to `θ (t ⊗ s) ⊗ m`. -/
theorem sheafTensorCompIso_hom_sheafTmul {M : SheafOfModules.{u} Q} {U : Opens X}
    (V : Nhds f U) (W : Nhds g V.1) (t : T.carrier.obj (op U)) (s : T'.carrier.obj (op V.1))
    (m : M.val.obj (op W.1)) :
    ((sheafTensorCompIso T T' T₃ θ hθ h).hom.app M).val.app (op U)
        (sheafTmul T V t (sheafTmul T' W s m)) =
      sheafTmul T₃ (M := M.val) ⟨W.1, V.2.trans ((Opens.map f).map (homOfLE W.2)).le⟩
        (θ.app (op U) (T.tmul V t s)) m := by
  have e₁ := compSheafTensorIso_hom_sheafTmul T T' (M := M.val) V W t s m
  have e₂ := sheafTensorIsoOfStalk_hom_sheafTmul _
    ⟨W.1, V.2.trans ((Opens.map f).map (homOfLE W.2)).le⟩ θ hθ h (T.tmul V t s) m
  change (((RelativeBimodule.compSheafTensorIso T T').hom.app M.val ≫
    (RelativeBimodule.sheafTensorIsoOfStalk θ hθ h).hom.app M.val).val.app (op U))
      (sheafTmul T V t (sheafTmul T' W s m)) = _
  exact (congrArg (((RelativeBimodule.sheafTensorIsoOfStalk θ hθ h).hom.app M.val).val.app (op U))
    e₁).trans e₂

end CompIso

section Assoc

variable {W₀ : TopCat.{u}} {e : Z ⟶ W₀} {P : Sheaf (Opens.grothendieckTopology W₀) RingCat.{u}}
  (T'' : RelativeBimodule e Q.obj P.obj)
  (T₁₂ : RelativeBimodule (f ≫ g) S.obj Q.obj) (θ₁₂ : (T.comp T').carrier ⟶ T₁₂.carrier)
  (hθ₁₂ : RelativeBimodule.IsBimoduleMap (T.comp T') T₁₂ θ₁₂)
  (h₁₂ : ∀ x, Function.Bijective (RelativeBimodule.rightStalkMap θ₁₂ x))
  (T₂₃ : RelativeBimodule (g ≫ e) R.obj P.obj) (θ₂₃ : (T'.comp T'').carrier ⟶ T₂₃.carrier)
  (hθ₂₃ : RelativeBimodule.IsBimoduleMap (T'.comp T'') T₂₃ θ₂₃)
  (h₂₃ : ∀ x, Function.Bijective (RelativeBimodule.rightStalkMap θ₂₃ x))
  (T₄ : RelativeBimodule (f ≫ g ≫ e) S.obj P.obj)
  (θ : (T.comp T₂₃).carrier ⟶ T₄.carrier)
  (hθ : RelativeBimodule.IsBimoduleMap (T.comp T₂₃) T₄ θ)
  (h : ∀ x, Function.Bijective (RelativeBimodule.rightStalkMap θ x))
  (θ' : (T₁₂.comp T'').carrier ⟶ T₄.carrier)
  (hθ' : RelativeBimodule.IsBimoduleMap (T₁₂.comp T'') T₄ θ')
  (h' : ∀ x, Function.Bijective (RelativeBimodule.rightStalkMap θ' x))

set_option maxRecDepth 4000 in
/-- **Composites of tensor products are associative** when the bimodule maps are. -/
theorem sheafTensorCompIso_assoc
    (hassoc : ∀ (U : Opens X) (V : Nhds f U) (V' : Nhds g V.1) t s (r : T''.carrier.obj (op V'.1)),
      θ'.app (op U) (T₁₂.tmul (M := T''.carrier) ⟨V'.1, fun _ hx => V'.2 (V.2 hx)⟩
          (θ₁₂.app (op U) (T.tmul V t s)) r) =
        θ.app (op U) (T.tmul (M := T₂₃.carrier) V t (θ₂₃.app (op V.1) (T'.tmul V' s r))))
    (M : SheafOfModules.{u} P) :
    T.sheafTensorOnSheaves.map ((sheafTensorCompIso T' T'' T₂₃ θ₂₃ hθ₂₃ h₂₃).hom.app M) ≫
        (sheafTensorCompIso T T₂₃ T₄ θ hθ h).hom.app M =
      (sheafTensorCompIso T T' T₁₂ θ₁₂ hθ₁₂ h₁₂).hom.app (T''.sheafTensorOnSheaves.obj M) ≫
        (sheafTensorCompIso T₁₂ T'' T₄ θ' hθ' h').hom.app M := by
  refine hom_ext_sheafTmul₃ T T' T'' fun U V V' V'' t s r m => ?_
  have l₁ := sheafTensorCompIso_hom_sheafTmul T' T'' T₂₃ θ₂₃ hθ₂₃ h₂₃ (M := M) V' V'' s r m
  have l₂ := sheafTensorCompIso_hom_sheafTmul T T₂₃ T₄ θ hθ h (M := M) V
    ⟨V''.1, fun _ hx => V''.2 (V'.2 hx)⟩ t (θ₂₃.app (op V.1) (T'.tmul V' s r)) m
  have r₁ := sheafTensorCompIso_hom_sheafTmul T T' T₁₂ θ₁₂ hθ₁₂ h₁₂
    (M := T''.sheafTensorOnSheaves.obj M) V V' t s (sheafTmul T'' (M := M.val) V'' r m)
  have r₂ := sheafTensorCompIso_hom_sheafTmul T₁₂ T'' T₄ θ' hθ' h' (M := M)
    ⟨V'.1, fun _ hx => V'.2 (V.2 hx)⟩ V'' (θ₁₂.app (op U) (T.tmul V t s)) r m
  refine (map_comp_sheafTmul T _ _ V t _).trans ?_
  refine (congrArg (fun z => ((sheafTensorCompIso T T₂₃ T₄ θ hθ h).hom.app M).val.app (op U)
    (sheafTmul T (M := (T₂₃.sheafTensorOnSheaves.obj M).val) V t z)) l₁).trans (l₂.trans ?_)
  apply Eq.symm
  refine (comp_app_eq ((sheafTensorCompIso T T' T₁₂ θ₁₂ hθ₁₂ h₁₂).hom.app
    (T''.sheafTensorOnSheaves.obj M)) ((sheafTensorCompIso T₁₂ T'' T₄ θ' hθ' h').hom.app M)
      r₁ r₂).trans ?_
  exact congrArg (fun z => sheafTmul T₄ (M := M.val) ⟨V''.1, fun _ hx => V''.2 (V'.2 (V.2 hx))⟩
    z m) (hassoc U V V' t s r)

end Assoc

end SatakePackage.LanglandsSatake

end
