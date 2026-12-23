import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.DerivedHom
import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveTensor
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.BoxPairing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.ChartValue

/-!
# The Künneth map at a module extended from a chart

On products `P` of `X` and `Q` of `Y` with `Z` let `F = f × 1` and let
`θ : F^* (N ⊠ C) ⟶ f^* N ⊠ C` send `1 ⊗ (n ⊠ t)` to `(1 ⊗ n) ⊠ t`. Its mate sends
`h ⊠ t` to the homomorphism whose value on a product chart is `h(1) ⊠ t`, so for a module extended
from a chart it is invertible: over a field the kernels of the derivations along the fibres
commute with tensor products.

## Main results

* `LanglandsSatake.mate_pairing`
* `LanglandsSatake.isIso_mate_app_chartExtended`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Algebra

variable {k : Type u} [Field k] {M C G : Type u} [AddCommGroup M] [Module k M] [AddCommGroup C]
  [Module k C] [AddCommGroup G] [Module k G] {S S' : Type u} [Ring S] [Ring S'] [Module S M]
  [SMulCommClass k S M] {d : ℕ} {a : Fin d → S} {a' : Fin d → S'} {N : Type u} [AddCommGroup N]
  [Module S' N] {H : Type u}

/-- Over a field, a map out of `G ⊗ C` is bijective if it is, after an injection into an image of
`M ⊗ C` with image killed by the `a'`, the tensor of an injection of `G` onto the part of `M`
killed by the `a`. -/
theorem bijective_of_killed_tensor (χ : G →ₗ[k] M) (hχ : Function.Injective χ)
    (hker : ∀ g, KilledBelow a d (χ g)) (hrange : ∀ m, KilledBelow a d m → ∃ g, χ g = m)
    (Φ : M ⊗[k] C → N) (hΦ : Function.Bijective Φ) (hadd : ∀ x y, Φ (x + y) = Φ x + Φ y)
    (hsmul : ∀ l m t, Φ ((a l • m) ⊗ₜ t) = a' l • Φ (m ⊗ₜ t))
    (β : H → N) (hβ : Function.Injective β) (hβk : ∀ s, KilledBelow a' d (β s))
    (μ : G ⊗[k] C → H) (key : ∀ z, β (μ z) = Φ (χ.rTensor C z)) : Function.Bijective μ := by
  refine ⟨fun z z' h => Module.Flat.rTensor_preserves_injective_linearMap χ hχ
    (hΦ.1 ((key z).symm.trans ((congrArg β h).trans (key z')))), fun s => ?_⟩
  let ψ : M ⊗[k] C →+ N := AddMonoidHom.mk' Φ hadd
  obtain ⟨x, hx⟩ := hΦ.2 (β s)
  have hs : ∀ l y, ψ (a l • y) = a' l • ψ y := fun l y => by
    induction y using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add y y' hy hy' => rw [smul_add, map_add, map_add, hy, hy', smul_add]
    | tmul m t => exact hsmul l m t
  have hk : KilledBelow a d x := fun l hl => hΦ.1
    ((hs l x).trans ((congrArg (a' l • ·) hx).trans ((hβk s l hl).trans (map_zero ψ).symm)))
  let K : Submodule k M :=
    { carrier := {m | KilledBelow a d m}
      add_mem' := fun hm hm' l hl => by rw [smul_add, hm l hl, hm' l hl, add_zero]
      zero_mem' := fun l _ => smul_zero _
      smul_mem' := fun r m hm l hl => by rw [← smul_comm r, hm l hl, smul_zero] }
  obtain ⟨y, rfl⟩ := (killedBelow_tensorProduct_iff (a := a) K (fun _ => Iff.rfl) x).1 hk
  let χK : G →ₗ[k] K := χ.codRestrict K hker
  have hK : Function.Surjective χK := fun m =>
    (hrange m.1 m.2).imp fun g hg => Subtype.ext hg
  obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective C hK y
  refine ⟨z, hβ ((key z).trans (Eq.trans ?_ hx))⟩
  exact congrArg Φ (LinearMap.rTensor_comp_apply _ K.subtype χK z)

end Algebra

section Mate

variable {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂] [Category D₁] [Category D₂]
  {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  {G : C₁ ⥤ C₂} {H : D₁ ⥤ D₂} (θ : G ⋙ L₂ ⟶ L₁ ⋙ H)

/-- The mate at an object, with the counit inside the image. -/
theorem mateEquiv_app_eq (M : D₁) :
    (mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ θ)).natTrans.app M =
      adj₂.unit.app (G.obj (R₁.obj M)) ≫
        R₂.map (θ.app (R₁.obj M) ≫ H.map (adj₁.counit.app M)) := by
  simp [mateEquiv]

/-- The mate at an object is invertible if the adjunct of `θ` followed by the counit is. -/
theorem isIso_mateEquiv_app (M : D₁) (h : IsIso (adj₂.unit.app (G.obj (R₁.obj M)) ≫
      R₂.map (θ.app (R₁.obj M) ≫ H.map (adj₁.counit.app M)))) :
    IsIso ((mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ θ)).natTrans.app M) :=
  mateEquiv_app_eq adj₁ adj₂ θ M ▸ h

end Mate

section Generic

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

/-- The section `t ⊗ m` of the sheaf `T ⊗ A`. -/
def unitTmul (A : SheafOfModules.{u} R) {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (t : T.carrier.obj (op U)) (m : Sec A V) : Sec (T.sheafTensorOnSheaves.obj A) U :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).unit.app (T.tensor.obj A.val)).app (op U)
    (T.tmul ⟨V, h⟩ t m)

variable (N : SheafOfModules.{u} S)

/-- The value at `t` of a homomorphism. -/
def homAt {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (t : T.carrier.obj (op U))
    (φ : Sec (T.sheafHom.obj N) V) : Sec N U :=
  (show T.homSections N.val V from φ).1 ⟨U, h⟩ t

/-- The counit sends `t ⊗ φ` to the value of `φ` at `t`. -/
theorem counit_app_unitTmul {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (t : T.carrier.obj (op U)) (φ : Sec (T.sheafHom.obj N) V) :
    (T.sheafTensorAdjunction.counit.app N).val.app (op U) (unitTmul T (T.sheafHom.obj N) h t φ) =
      homAt T N h t φ :=
  congrArg (fun g : T.sheafHom.obj N ⟶ T.sheafHom.obj N => homAt T N h t (g.val.app (op V) φ))
    (T.sheafTensorAdjunction.right_triangle_components N)

variable {D : Opens X} (e : T.carrier.obj (op D))

/-- The value of the map adjoint to `g` is that of `g` on the tensors with `e`. -/
theorem homValue_unit (A : SheafOfModules.{u} R) (g : T.sheafTensorOnSheaves.obj A ⟶ N)
    (V : Opens Y) (s : Sec A V) :
    homValue T e N V
        ((T.sheafTensorAdjunction.unit.app A ≫ T.sheafHom.map g).val.app (op V) s) =
      g.val.app (op (D ⊓ (Opens.map f).obj V))
        (unitTmul T A inf_le_right (T.res (homOfLE inf_le_left) e) s) :=
  rfl

/-- The value on the part of `D` above `V` is the restriction of the value above `V`. -/
theorem homValue_eq (V : Opens Y) {t : T.carrier.obj (op ((Opens.map f).obj V))}
    (ht : T.res (homOfLE (inf_le_right : D ⊓ (Opens.map f).obj V ≤ _)) t =
      T.res (homOfLE inf_le_left) e) (φ : Sec (T.sheafHom.obj N) V) :
    homValue T e N V φ = resHom N inf_le_right (homAt T N le_rfl t φ) :=
  let φ' : T.homSections N.val V := φ
  (congrArg (φ'.1 ⟨D ⊓ (Opens.map f).obj V, inf_le_right⟩) ht.symm).trans
    (φ'.2 ⟨(Opens.map f).obj V, le_rfl⟩ ⟨D ⊓ (Opens.map f).obj V, inf_le_right⟩
      (homOfLE inf_le_right) t)

end Generic

attribute [local instance] sectionsAlgebra sectionsScalars

variable {k : Type u} [Field k] [CharZero k] {X Y Z P Q : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] {f : X ⟶ Y} {p : P ⟶ X} {q : P ⟶ Z}
  (H : IsPullback p.left q.left X.hom Z.hom) {pY : Q ⟶ Y} {qY : Q ⟶ Z}
  (HY : IsPullback pY.left qY.left Y.hom Z.hom) {F : P ⟶ Q} (hp : F ≫ pY = p ≫ f)
  (hq : F ≫ qY = q) {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {a : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {b : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf P)}
  (φY : ∀ N, DModulePairing pY qY N C (a.obj N))
  (φX : ∀ M, DModulePairing p q M C (b.obj M))
  (hnat : ∀ {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ M')
    (U : X.left.Opens) (V : Z.left.Opens) (m : DSections M U) (t : DSections C V),
    (b.map g).val.app (op _) ((φX M).app U V m t) = (φX M').app U V (g.val.app (op U) m) t)
  (θ : a ⋙ (transferBimodule F).sheafTensorOnSheaves ⟶
    (transferBimodule f).sheafTensorOnSheaves ⋙ b)
  (hθ : ∀ N, IsPairingPullback (a := f) (b := 𝟙 Z) F (φY N)
    (φX (transferPullback f N)) (fun _ => transferUnitOn f N le_rfl)
    (fun _ => AddMonoidHom.id _) (θ.app N))
  {d n : ℕ} (c : FibreChart f d) {W : Z.left.Opens} (hW : IsAffineOpen W)
  (e : CoordinateSystem k Γ(Z.left, W) (Fin n))
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] [Smooth Z.hom] in
include hnat hθ in
/-- The map induced by `θ` and a map `ε` out of the inverse image of `G`, on `1 ⊗ (h ⊠ t)`. -/
theorem mate_pairing {G : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (ε : transferPullback f G ⟶ M) {V : Y.left.Opens} {T : P.left.Opens}
    (hT : T ≤ F.left ⁻¹ᵁ prodOpen pY qY V W) (hT' : T ≤ prodOpen p q (f.left ⁻¹ᵁ V) W)
    (h : DSections G V) (t : DSections C W) :
    (θ.app G ≫ b.map ε).val.app (op T) (transferUnitOn F (a.obj G) hT ((φY G).app V W h t)) =
      resHom (b.obj M) hT'
        ((φX M).app (f.left ⁻¹ᵁ V) W (ε.val.app (op _) (transferUnitOn f G le_rfl h)) t) :=
  (congrArg ((b.map ε).val.app (op T)) (hθ G T V W h t hT hT')).trans
    ((PresheafOfModules.naturality_apply (b.map ε).val (homOfLE hT').op _).trans
      (congrArg (resHom (b.obj M) hT') (hnat ε _ W _ t)))

omit [CharZero k] in
/-- The part of the product chart above `V × W` is the product of that of the chart above `V`
with `W`. -/
theorem prodFibreChart_source_inf_preimage (V : Y.left.Opens) :
    (prodFibreChart H HY hp hq c hW e).source ⊓ F.left ⁻¹ᵁ prodOpen pY qY V W =
      prodOpen p q (c.source ⊓ f.left ⁻¹ᵁ V) W := by
  have h₁ : F.left ≫ pY.left = p.left ≫ f.left := by
    rw [← Over.comp_left, hp, Over.comp_left]
  have h₂ : F.left ≫ qY.left = q.left := by
    rw [← Over.comp_left, hq]
  change prodOpen p q c.source W ⊓ F.left ⁻¹ᵁ prodOpen pY qY V W = _
  rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h₁, h₂,
    Scheme.Hom.comp_preimage]
  simp only [prodOpen, Scheme.Hom.preimage_inf]
  ext x
  simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff]
  tauto

omit [CharZero k] [Smooth Z.hom] in
/-- The action of the constants commutes with every operator. -/
theorem smulCommClass_sectionsScalars (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (U : X.left.Opens) :
    SMulCommClass k ((differentialOperatorSheaf X).obj.obj (op U)) (M.val.obj (op U)) :=
  ⟨fun r P m => (smul_smul (constantOperator X (op U) r) P m).trans
    ((congrArg (· • m) (constantOperator_comm (op U) r P)).trans (mul_smul _ _ m))⟩

omit [CharZero k] in
include H HY hp hq hW e in
/-- Above a product with `W` the box of a module extended from a chart is extended from the
product chart. -/
theorem bijective_unit_prodFibreChart [IsSeparated X.hom]
    [IsIso ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)]
    (hqX : isQuasicoherentDModule P (b.obj M))
    (hbX : ∀ U V, IsAffineOpen U → IsAffineOpen V → Function.Bijective (pairingTensor (φX M) U V))
    (V : Y.left.Opens) (W' : P.left.Opens)
    (hW' : W' ≤ F.left ⁻¹ᵁ prodOpen pY qY V W) :
    Function.Bijective (((extendFromOpenUnit (prodFibreChart H HY hp hq c hW e).source
      (differentialOperatorSheaf P)).app (b.obj M)).val.app (op W')) := by
  have := isIso_extendFromOpenUnit_preimage_fst (φX M) H hqX hbX c.isAffineOpen_source
  let c' := prodFibreChart H HY hp hq c hW e
  have hle : p.left ⁻¹ᵁ c.source ⊓ W' ≤ c'.source ⊓ W' :=
    le_inf (le_inf inf_le_left (inf_le_right.trans (hW'.trans fun x hx => by
      have hx' : (F ≫ qY).left x ∈ W := hx.2
      rwa [hq] at hx'))) inf_le_right
  have hge : c'.source ⊓ W' ≤ p.left ⁻¹ᵁ c.source ⊓ W' :=
    inf_le_inf_right _ inf_le_left
  have h₁ := ConcreteCategory.bijective_of_isIso ((sectionsAt W').map ((extendFromOpenUnit
    (p.left ⁻¹ᵁ c.source) _).app (b.obj M)))
  have h₂ : Function.Bijective (resHom (b.obj M) hge) :=
    Function.bijective_iff_has_inverse.2 ⟨resHom (b.obj M) hle,
      fun z => (resHom_resHom _ _ _ z).trans (resHom_self _ _ z),
      fun z => (resHom_resHom _ _ _ z).trans (resHom_self _ _ z)⟩
  have e₃ : ⇑(resHom (b.obj M) (inf_le_right : c'.source ⊓ W' ≤ W')) =
      resHom (b.obj M) hge ∘ resHom (b.obj M) inf_le_right :=
    funext fun z => (resHom_resHom (b.obj M) hge inf_le_right z).symm
  exact (show Function.Bijective (resHom (b.obj M) (inf_le_right : c'.source ⊓ W' ≤ W')) from
    e₃ ▸ h₂.comp h₁)

omit [Smooth Z.hom] in
include hnat hθ in
/-- **The mate is bijective over a product of affine opens** if its source and target embed in the
sections on charts `c` of `f` and `c'` of `F`, with the killed sections as images, the operators of
`c'` act through those of `c`, and the mate is the map induced by `θ` and `ε`. -/
theorem bijective_mate_of_values {G : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {G' : SheafOfModules.{u} (differentialOperatorSheaf Q)} (ε : transferPullback f G ⟶ M)
    (μ : a.obj G ⟶ G') {V : Y.left.Opens} (χ₀ : Sec G V → Sec M ((Opens.map f.left.base).obj V))
    (hε : ∀ h, ε.val.app (op _)
      (unitTmul (transferBimodule f) G le_rfl (pullbackOperator f _) h) = χ₀ h)
    {U : X.left.Opens} (hUc : U ≤ c.source) (hUV : U ≤ f.left ⁻¹ᵁ V) (χ : Sec G V →+ Sec M U)
    (hχ₀ : ∀ h, χ h = resHom M hUV (χ₀ h))
    (hs : ∀ (b : Γ(Y.left, V)) (φ : Sec G V),
      χ (functionRingHom Y V b • φ) = functionRingHom X U (pullbackSections f hUV b) • χ φ)
    (hinj : Function.Injective χ) (hmem : ∀ φ, χ φ ∈ killedSections M c.ops hUc)
    (hex : ∀ s ∈ killedSections M c.ops hUc, ∃ φ, χ φ = s)
    (c' : FibreChart F d) {T : P.left.Opens} (hTc : T ≤ c'.source)
    (hTV : T ≤ F.left ⁻¹ᵁ prodOpen pY qY V W) (he : T = prodOpen p q U W)
    (hops : ∀ l (m : DSections M U) (t : DSections C W),
      (φX M).app _ W (operatorSMul M (restrictOperators X hUc (c.ops l)) m) t =
        operatorSMul (b.obj M) (restrictOperators P (he.ge.trans hTc) (c'.ops l))
          ((φX M).app _ W m t))
    (χ' : Sec G' (prodOpen pY qY V W) →+ Sec (b.obj M) T)
    (hμ : ∀ s, χ' (μ.val.app (op _) s) = (θ.app G ≫ b.map ε).val.app (op _)
      (unitTmul (transferBimodule F) (a.obj G) hTV ((transferBimodule F).res
        (homOfLE hTc) (pullbackOperator F c'.source)) s))
    (hinj' : Function.Injective χ') (hmem' : ∀ φ, χ' φ ∈ killedSections (b.obj M) c'.ops hTc)
    (hbX : Function.Bijective (pairingTensor (φX M) U W))
    (hbY : Function.Bijective (pairingTensor (φY G) V W)) :
    Function.Bijective (μ.val.app (op (prodOpen pY qY V W))) := by
  let χk : DSections G V →ₗ[k] M.val.obj (op U) :=
    { toFun := χ
      map_add' := map_add _
      map_smul' := fun r φ => (congrArg χ (functionSMul_algebraMap G r φ).symm).trans
        ((hs (algebraMap k Γ(Y.left, V) r) φ).trans
          ((congrArg (fun z => functionSMul M z (χ φ)) ((pullbackSections f _).commutes r)).trans
            (functionSMul_algebraMap M r (χ φ)))) }
  have hT : T ≤ prodOpen p q (f.left ⁻¹ᵁ V) W :=
    he.le.trans (inf_le_inf_right _ (p.left.preimage_mono hUV))
  have key : ∀ z, χ' (μ.val.app (op (prodOpen pY qY V W)) (pairingTensor (φY G) V W z)) =
      resHom (b.obj M) he.le (pairingTensor (φX M) _ W (χk.rTensor _ z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul h t =>
      have h₁ := mate_pairing φY φX hnat θ hθ ε hTV hT h t
      have h₂ : (φX M).app U W (χ h) t = resHom (b.obj M)
          (inf_le_inf_right _ (p.left.preimage_mono hUV)) ((φX M).app (f.left ⁻¹ᵁ V) W (χ₀ h) t) :=
        (congrArg (fun z => (φX M).app U W z t) (hχ₀ h)).trans
          ((congrArg ((φX M).app U W _) (resHom_self C le_rfl t)).symm.trans
            ((φX M).app_restrict hUV le_rfl (χ₀ h) t))
      refine (hμ _).trans (Eq.trans ?_ ((congrArg (resHom (b.obj M) he.le) h₂).trans
        (resHom_resHom (b.obj M) _ _ _)).symm)
      refine Eq.trans ?_ (h₁.trans (congrArg (fun z => resHom (b.obj M) hT
        ((φX M).app (f.left ⁻¹ᵁ V) W z t)) (hε h)))
      exact congrArg (fun r => (θ.app G ≫ b.map ε).val.app (op _)
        (unitTmul (transferBimodule F) (a.obj G) hTV r ((φY G).app V W h t)))
          (OperatorSetting.operators_ext fun _ _ => rfl)
  have := smulCommClass_sectionsScalars M U
  have hβ : Function.Injective fun s => resHom (b.obj M) he.ge (χ' s) := fun x y hxy => hinj' (by
    have := congrArg (resHom (b.obj M) he.le) hxy
    rwa [resHom_resHom, resHom_resHom, resHom_self, resHom_self] at this)
  have h := bijective_of_killed_tensor (a := resElts (differentialOperatorSheaf X) c.ops hUc)
    (a' := resElts (differentialOperatorSheaf P) c'.ops (he.ge.trans hTc)) χk hinj
    (fun g l _ => (mem_killedSections M _).1 (hmem g) l)
    (fun m hm => hex m ((mem_killedSections M _).2 fun l => hm l l.2))
    (pairingTensor (φX M) U W) hbX (map_add _) (fun l m t => hops l m t)
    (fun s => resHom (b.obj M) he.ge (χ' s)) hβ (fun s l _ => by
      refine Eq.trans ?_ ((congrArg (resHom (b.obj M) he.ge) ((mem_killedSections _ _).1
        (hmem' s) l)).trans (map_zero _))
      refine Eq.trans ?_ (resHom_smul (b.obj M) he.ge _ _).symm
      exact congrArg (· • resHom (b.obj M) he.ge (χ' s)) (resRing_resRing _ _ _ (c'.ops l)).symm)
    (fun z => μ.val.app (op (prodOpen pY qY V W)) (pairingTensor (φY G) V W z)) fun z =>
      (congrArg (resHom (b.obj M) he.ge) (key z)).trans
        ((resHom_resHom _ _ _ _).trans (resHom_self _ _ _))
  exact (Function.Bijective.of_comp_iff (μ.val.app (op (prodOpen pY qY V W))) hbY).1 h

variable [IsSeparated X.hom] [IsSeparated Y.hom] [IsSeparated Z.hom]

include hnat hθ H HY hp hq c in
/-- **The mate is invertible** at a quasi-coherent module extended from a chart. -/
theorem isIso_mate_app_chartExtended [Smooth Y.hom]
    [IsIso ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)]
    (hM : isQuasicoherentDModule X M) (hqX : isQuasicoherentDModule P (b.obj M))
    (hbX : ∀ U V, IsAffineOpen U → IsAffineOpen V → Function.Bijective (pairingTensor (φX M) U V))
    (hqY : ∀ N, isQuasicoherentDModule Y N → isQuasicoherentDModule Q (a.obj N))
    (hbY : ∀ N, isQuasicoherentDModule Y N → ∀ U V, IsAffineOpen U → IsAffineOpen V →
      Function.Bijective (pairingTensor (φY N) U V)) :
    IsIso ((mateEquiv (transferBimodule f).sheafTensorHomAdjunction
      (transferBimodule F).sheafTensorHomAdjunction
      (TwoSquare.mk _ _ _ _ θ)).natTrans.app M) := by
  have hG := isQuasicoherentDModule_sheafHom_chart c hM
  obtain ⟨hT, hP⟩ := exists_isPresentedBy_transferBimodule f
  refine isIso_mateEquiv_app (transferBimodule f).sheafTensorHomAdjunction
    (transferBimodule F).sheafTensorHomAdjunction θ M (isIso_of_isLocalizingOn
      (M := a.obj ((transferBimodule f).sheafHom.obj M)) _ fun y => ?_)
  obtain ⟨W, hyW, hW, n, ⟨e⟩⟩ := exists_isAffineOpen_coordinateSystem Z (qY.left y)
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show pY.left y ∈ (⊤ : Y.left.Opens) from trivial)
  have hQ := isAffineOpen_prodOpen HY hV hW
  have : ((forgetAction Q).obj
      (a.obj ((transferBimodule f).sheafHom.obj M))).IsQuasicoherent := hqY _ hG
  have : IsSeparated Q.hom := by
    rw [← Over.w qY]
    have : IsSeparated qY.left := MorphismProperty.of_isPullback HY ‹IsSeparated Y.hom›
    infer_instance
  obtain ⟨hT', hP'⟩ := exists_isPresentedBy_transferBimodule F
  have hc := bijective_unit_prodFibreChart H HY hp hq φX c hW e hqX hbX V
  have hM' : ∀ W' : X.left.Opens, W' ≤ f.left ⁻¹ᵁ V → Function.Bijective
      (((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M).val.app (op W')) :=
    fun W' _ => ConcreteCategory.bijective_of_isIso
      ((sectionsAt W').map ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M))
  exact ⟨prodOpen pY qY V W, hQ, ⟨hyV, hyW⟩, Scheme.Modules.isLocalizingOn_of_isAffineOpen hQ,
    isLocalizingOn_sheafHom_chart (prodFibreChart H HY hp hq c hW e) hc hQ hqX,
    bijective_mate_of_values φY φX hnat θ hθ c _ _
      (homAt (transferBimodule f) M le_rfl (pullbackOperator f _))
      (counit_app_unitTmul (transferBimodule f) M _ _) inf_le_left inf_le_right
      (homValue (transferBimodule f) (pullbackOperator f c.source) M V)
      (homValue_eq (transferBimodule f) M _ V (OperatorSetting.operators_ext fun _ _ => rfl))
      (homValue_smul_chart c M V) (injective_homValue (transferBimodule f) M hT (hP c) hM')
      (homValue_mem (transferBimodule f) M hT (hP c) V)
      (fun s hs => exists_homValue_eq (transferBimodule f) M hT (hP c) hM' hs)
      (prodFibreChart H HY hp hq c hW e) inf_le_left inf_le_right
      (prodFibreChart_source_inf_preimage H HY hp hq c hW e V)
      (fun l m t =>
        (ops_pairing_prodFibreChart_res H HY hp hq c hW e (φX M) inf_le_left l m t).symm)
      (homValue (transferBimodule F) (pullbackOperator F _) (b.obj M) _)
      (homValue_unit (transferBimodule F) (b.obj M) _ _ _ _)
      (injective_homValue (transferBimodule F) (b.obj M) hT' (hP' _) hc)
      (homValue_mem (transferBimodule F) (b.obj M) hT' (hP' _) _)
      (hbX _ _ (isAffineOpen_source_inf_preimage c hV) hW) (hbY _ hG V W hV hW)⟩

end SatakePackage.LanglandsSatake

end
