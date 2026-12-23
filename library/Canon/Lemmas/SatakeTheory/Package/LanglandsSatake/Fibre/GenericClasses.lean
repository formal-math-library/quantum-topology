import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericTransfer
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.HolonomicOperations

/-!
# Families of classes by codimension at the generic fibre

In the setting of a generic fibre, `π γ = ι h` with `π` smooth and `h` the projection from the
product with a connected smooth affine variety of dimension `d`, one family `b` of classes by
codimension serves all: on each part, following `π^* ι_* y` by a family of classes by codimension
into `γ_* h^* N` is, up to the sign of the degrees, `b` followed by `γ_* h^*` of `y` and an
endomorphism that serves all degrees.

## Main results

* `LanglandsSatake.comp_eq_of_restrict_eq`: an equation of classes on a part gives one after the
  projection to it.
* `LanglandsSatake.exists_codimensionTransfer_eq`
-/

universe w w' u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison ClassicalLanglands.SixOperations DerivedCategory
  CategoryTheory.Abelian

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt DerivedCategory.kInjectiveDerivedCommShift

section Abstract

universe v v' v'' w'' u₁ u₂ u₃

variable {C : Type u₁} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {D : Type u₂} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] (Res : C ⥤ D) [Res.Additive]
  [PreservesFiniteLimits Res] [PreservesFiniteColimits Res] (J : D ⥤ C) [J.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J] (η : 𝟭 C ⟶ Res ⋙ J) (s : Res ⋙ J ⟶ 𝟭 C)

variable {C₁ : Type u₃} [Category.{v''} C₁] [Abelian C₁] [EnoughInjectives C₁] [HasExt.{w''} C₁]
  (F : C₁ ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (FU : C₁ ⥤ D) [FU.Additive] [PreservesFiniteLimits FU] [PreservesFiniteColimits FU]
  (e : F ⋙ Res ≅ FU) {X : C₁} {A' : C} {n : ℕ} (b : Ext.{w'} (FU.obj X) (Res.obj A') n)

omit [EnoughInjectives C] [Res.Additive] [PreservesFiniteLimits Res]
  [PreservesFiniteColimits Res] [Abelian C₁] [EnoughInjectives C₁] [HasExt.{w''} C₁] [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [FU.Additive] [PreservesFiniteLimits FU]
  [PreservesFiniteColimits FU] in
/-- A class on a part, moved to the whole, is fixed by the projection. -/
theorem liftClass_comp_projection (hs : ∀ M, s.app M ≫ η.app M ≫ s.app M = s.app M) :
    ((Ext.mk₀ (η.app (F.obj X))).comp ((((Ext.mk₀ (e.hom.app X)).comp b
        (zero_add n)).mapExactFunctor J).comp (Ext.mk₀ (s.app A')) (add_zero n))
          (zero_add n)).comp (Ext.mk₀ (η.app A' ≫ s.app A')) (add_zero n) =
      (Ext.mk₀ (η.app (F.obj X))).comp ((((Ext.mk₀ (e.hom.app X)).comp b
        (zero_add n)).mapExactFunctor J).comp (Ext.mk₀ (s.app A')) (add_zero n)) (zero_add n) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  exact congrArg (fun f => (Ext.mk₀ _).comp (Ext.comp _ (Ext.mk₀ f) (add_zero n)) (zero_add n))
    (hs A')

/-- **An equation of classes on a part gives one after the projection to it.** -/
theorem comp_eq_of_restrict_eq {Y : C₁} {B : C} {m l : ℕ} (hl : m + n = l)
    (y : Ext.{w''} X Y m) (φ : Ext.{w} (F.obj Y) B n)
    (hφ : φ.comp (Ext.mk₀ (η.app B ≫ s.app B)) (add_zero n) = φ) (z : Ext.{w} A' B m)
    (h : (y.mapExactFunctor FU).comp
        ((Ext.mk₀ (e.inv.app Y)).comp (φ.mapExactFunctor Res) (zero_add n)) hl =
      b.comp (z.mapExactFunctor Res) (show n + m = l by omega)) :
    (y.mapExactFunctor F).comp φ hl =
      ((Ext.mk₀ (η.app (F.obj X))).comp ((((Ext.mk₀ (e.hom.app X)).comp b
        (zero_add n)).mapExactFunctor J).comp (Ext.mk₀ (s.app A')) (add_zero n))
          (zero_add n)).comp z (show n + m = l by omega) := by
  have : PreservesFiniteLimits (F ⋙ Res) := comp_preservesFiniteLimits F Res
  have : PreservesFiniteColimits (F ⋙ Res) := comp_preservesFiniteColimits F Res
  have : PreservesFiniteLimits (Res ⋙ J) := comp_preservesFiniteLimits Res J
  have : PreservesFiniteColimits (Res ⋙ J) := comp_preservesFiniteColimits Res J
  set x := (y.mapExactFunctor F).comp φ hl
  have hx : x.mapExactFunctor Res = ((Ext.mk₀ (e.hom.app X)).comp b (zero_add n)).comp
      (z.mapExactFunctor Res) (show n + m = l by omega) := by
    have hn := ExtExternal.mapExactFunctor_naturality e.hom y
    rw [ExtAction.mapExactFunctor_comp_functor] at hn
    dsimp only [Functor.comp_obj] at hn
    have hy : (y.mapExactFunctor F).mapExactFunctor Res = ((Ext.mk₀ (e.hom.app X)).comp
        (y.mapExactFunctor FU) (zero_add m)).comp (Ext.mk₀ (e.inv.app Y)) (add_zero m) := by
      rw [← hn, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app]
      exact (Ext.comp_mk₀_id _).symm
    rw [Ext.mapExactFunctor_comp, hy, Ext.comp_assoc_of_second_deg_zero,
      Ext.comp_assoc _ _ _ (zero_add m) hl (by omega), h,
      Ext.comp_assoc _ b _ (zero_add n) _ (by omega)]
  have hη := ExtExternal.mapExactFunctor_naturality η x
  have hsz := ExtExternal.mapExactFunctor_naturality s z
  rw [mapExactFunctor_id_of_enoughInjectives, ExtAction.mapExactFunctor_comp_functor] at hη
  rw [mapExactFunctor_id_of_enoughInjectives, ExtAction.mapExactFunctor_comp_functor] at hsz
  dsimp only [Functor.id_obj, Functor.comp_obj] at hη hsz ⊢
  have hxp : x = x.comp (Ext.mk₀ (η.app B ≫ s.app B)) (add_zero l) := by
    rw [Ext.comp_assoc_of_third_deg_zero]
    exact congrArg (fun t => (y.mapExactFunctor F).comp t hl) hφ.symm
  rw [hxp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hη, hx,
    Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc (((Ext.mk₀ (e.hom.app X)).comp b (zero_add n)).mapExactFunctor J) _ _
      (show n + m = l by omega) (add_zero m) (by omega), hsz,
    ← Ext.comp_assoc_of_second_deg_zero (((Ext.mk₀ (e.hom.app X)).comp b
      (zero_add n)).mapExactFunctor J), Ext.comp_assoc _ _ z (zero_add n) _ (by omega)]

end Abstract

section Codimension

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] {f : X ⟶ Y} {δ : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {x : ∀ n, Ext ((modulePullback f).obj M) L n}

/-- The fixed families, for the inverse image of modules. -/
theorem mem_codimensionClasses_iff_fixed :
    x ∈ codimensionClasses f δ M L ↔ ∀ n, (x n).comp (Ext.mk₀ ((clopenProjection
      (differentialOperatorSheaf X) (isClosed_codimensionLocus f δ n)).app L)) (add_zero n) =
        x n :=
  mem_codimensionClasses_iff_post (f := f) (δ := δ) (M := M) (N := L) (x := x)

/-- A single degree of a family by codimension is one. -/
theorem gradedSingle_mem_codimensionClasses (hx : x ∈ codimensionClasses f δ M L) (i : ℕ) :
    gradedSingle (x i) ∈ codimensionClasses f δ M L := by
  refine mem_codimensionClasses_iff_fixed.2 fun n => ?_
  by_cases hn : i = n
  · subst hn
    rw [gradedSingle_self]
    exact mem_codimensionClasses_iff_fixed.1 hx i
  · rw [gradedSingle, dif_neg hn, Ext.zero_comp]

end Codimension

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {S T S₀ T₀ : SmoothVariety k} (π : S ⟶ T) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T) (h : S₀ ⟶ T₀)
  (hcomm : γ ≫ π = h ≫ ι) [IsClosedImmersion (toSchemeHom γ)] [IsClosedImmersion (toSchemeHom ι)]
  [Smooth S.obj.hom] [Smooth T.obj.hom] [Smooth S₀.obj.hom] [Smooth T₀.obj.hom]
  [Smooth π.hom.left] {d : ℕ} [SmoothOfRelativeDimension d h.hom.left]
  [PreservesFiniteLimits (pushforwardDModule γ.hom)]
  [PreservesFiniteColimits (pushforwardDModule γ.hom)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [PreservesFiniteLimits (modulePullback π.hom)] [PreservesFiniteColimits (modulePullback π.hom)]
  [PreservesFiniteLimits (modulePullback h.hom)] [PreservesFiniteColimits (modulePullback h.hom)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : S₀.obj.left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback (toSchemeHom h) q T₀.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {O N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  (hO : IsHolonomicDModule O) (hN : IsHolonomicDModule N)

set_option maxHeartbeats 400000 in
include hcomm ε q hq hO hN in
/-- The transfer on one part: following `π^* ι_* y` by a class fixed by the projection to its
part is one such class followed by `γ_* h^*` of `y` and an endomorphism, up to the sign of the
degrees; the endomorphism serves all degrees of `y`. -/
theorem exists_partTransfer_eq (n : ℕ) :
    ∃ b : Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj O))
        ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj O)) n,
      b.comp (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf S.obj)
          (isClosed_codimensionLocus π.hom d n)).app _)) (add_zero n) = b ∧
      ∀ φ : Ext ((modulePullback π.hom).obj ((pushforwardDModule ι.hom).obj N))
          ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj N)) n,
        φ.comp (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf S.obj)
          (isClosed_codimensionLocus π.hom d n)).app _)) (add_zero n) = φ →
        ∃ g : N ⟶ N, ∀ (m : ℕ) (y : Ext O N m) (l : ℕ) (hl : m + n = l),
          ((y.mapExactFunctor (pushforwardDModule ι.hom)).mapExactFunctor
            (modulePullback π.hom)).comp φ hl =
          ((-1 : ℤ) ^ (n * m)) • b.comp (((y.comp (Ext.mk₀ g) (add_zero m)).mapExactFunctor
            (modulePullback h.hom)).mapExactFunctor (pushforwardDModule γ.hom))
              (show n + m = l by omega) := zeta% reduceProj% clean% by
  let : ∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun _ => HasDerivedCategory.standard _
  let P : HolonomicPreservation.{u + 1} k := holonomicPreservation
  have I := (nonempty_holonomicInputs P).some
  let V := codimensionLocus π.hom d n
  let U := restrictOpen S V
  let j : U ⟶ S := openInclusion S V
  have := S.property.1
  have := T.property.1
  have := U.property.1
  have : Smooth U.obj.hom := U.property.1
  have : IsOpenImmersion (toSchemeHom j) := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion V.ι)
  have hjV : j.hom.left.opensRange = V := V.opensRange_ι
  have hclosed : IsClosed (j.hom.left.opensRange : Set S.obj.left) := by
    rw [hjV]
    exact isClosed_codimensionLocus π.hom d n
  have : IsClosedImmersion (toSchemeHom j) := IsClosedImmersion.of_isPreimmersion _ hclosed
  have : SmoothOfRelativeDimension (n + d) (j ≫ π).hom.left := by
    have hV : ∀ W, W = relativeDimensionPart π.hom ((n + d : ℕ) : ℤ) →
        SmoothOfRelativeDimension (n + d) (W.ι ≫ π.hom.left) := by
      rintro _ rfl
      exact smoothOfRelativeDimension_relativeDimensionPart π.hom (n + d)
    exact hV V ((codimensionLocus_eq_relativeDimensionPart π.hom d n).trans
      (congrArg _ (by push_cast; ring)))
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf U.obj)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf S₀.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf S.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T₀.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf S₀.obj)
  let Res := restrictDModules j.hom
  let J := pushforwardDModules j.hom
  have : PreservesFiniteLimits J :=
    have : PreservesLimitsOfSize.{0, 0} J :=
      (restrictDModulesAdjunction j.hom).rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits _
  have : PreservesFiniteColimits J := preservesFiniteColimits_pushforwardDModules j.hom hclosed
  have := comp_preservesFiniteLimits (pushforwardDModule γ.hom) Res
  have := comp_preservesFiniteColimits (pushforwardDModule γ.hom) Res
  have := comp_preservesFiniteLimits (modulePullback π.hom) Res
  have := comp_preservesFiniteColimits (modulePullback π.hom) Res
  let e : modulePullback π.hom ⋙ Res ≅ modulePullback (j ≫ π).hom :=
    Functor.isoWhiskerLeft _ (sheafTensorTransferIso j.hom).symm ≪≫
      transferPullbackCompIso j.hom π.hom
  have := preservesFiniteLimits_of_natIso e
  have := preservesFiniteColimits_of_natIso e
  obtain ⟨eR⟩ := nonempty_extendFromOpen_opensRange_iso j.hom hclosed
  let η : 𝟭 _ ⟶ Res ⋙ J := extendFromOpenUnit _ _ ≫ eR.hom
  let s : Res ⋙ J ⟶ 𝟭 _ := eR.inv ≫
    { app := fun M => extendFromClopenSection (differentialOperatorSheaf S.obj) hclosed M
      naturality := fun _ _ g =>
        extendFromClopenSection_naturality (differentialOperatorSheaf S.obj) hclosed g }
  have hp : ∀ M, η.app M ≫ s.app M = (clopenProjection (differentialOperatorSheaf S.obj)
      (isClosed_codimensionLocus π.hom d n)).app M := fun M => by
    rw [← clopenProjection_congr hjV hclosed]
    simp only [η, s, NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
    rfl
  have hs : ∀ M, s.app M ≫ η.app M ≫ s.app M = s.app M := fun M => by
    have hu := extendFromClopenSection_unit (differentialOperatorSheaf S.obj) hclosed M
    simp only [η, s, NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [reassoc_of% hu]
  obtain ⟨b', hb'⟩ := exists_genericTransfer_eq I π γ ι h hcomm j (D := n + d) (n := n) rfl ε q hq
    hO hN
  refine ⟨(Ext.mk₀ (η.app _)).comp ((((Ext.mk₀ (e.hom.app _)).comp b'
      (zero_add n)).mapExactFunctor J).comp (Ext.mk₀ (s.app _)) (add_zero n)) (zero_add n),
    ?_, fun φ hφ => ?_⟩
  · rw [← hp]
    exact liftClass_comp_projection Res J η s (modulePullback π.hom) _ e b' hs
  rw [← hp] at hφ
  obtain ⟨g, hg⟩ := hb' ((Ext.mk₀ (e.inv.app _)).comp (φ.mapExactFunctor Res) (zero_add n))
  refine ⟨g, fun m y l hl => ?_⟩
  refine (comp_eq_of_restrict_eq Res J η s (modulePullback π.hom) _ e b' hl _ φ hφ
    (((-1 : ℤ) ^ (n * m)) • ((y.comp (Ext.mk₀ g) (add_zero m)).mapExactFunctor
      (modulePullback h.hom)).mapExactFunctor (pushforwardDModule γ.hom)) ?_).trans
        (map_zsmul (Ext.bilinearComp _ _ _ _ _ _ (show n + m = l by omega) _) _ _)
  rw [hg m y l hl, ExtAction.mapExactFunctor_comp_functor]
  exact ((congrArg _ (map_zsmul (Res.mapExtAddHom _ _ m) _ _)).trans
    (map_zsmul (Ext.bilinearComp _ _ _ _ _ _ (show n + m = l by omega) b') _ _)).symm

set_option maxHeartbeats 400000 in
include hcomm ε q hq hO hN in
/-- **Families by codimension moved at the generic fibre.** One family `b` by codimension serves
all, and one endomorphism of `N` for each part: following `π^* ι_* y` by a family by codimension
is, on the part of codimension `n`, `(-1) ^ (n m)` times `b` followed by `γ_* h^*` of `y` of degree
`m` and the endomorphism. -/
theorem exists_codimensionTransfer_eq :
    ∃ b ∈ codimensionClasses π.hom d ((pushforwardDModule ι.hom).obj O)
        ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj O)),
      ∀ φ ∈ codimensionClasses π.hom d ((pushforwardDModule ι.hom).obj N)
        ((pushforwardDModule γ.hom).obj ((modulePullback h.hom).obj N)),
      ∀ n : ℕ, ∃ g : N ⟶ N, ∀ (m : ℕ) (y : Ext O N m) (l : ℕ) (hl : m + n = l),
        ((y.mapExactFunctor (pushforwardDModule ι.hom)).mapExactFunctor
          (modulePullback π.hom)).comp (φ n) hl =
        ((-1 : ℤ) ^ (n * m)) • (b n).comp (((y.comp (Ext.mk₀ g) (add_zero m)).mapExactFunctor
          (modulePullback h.hom)).mapExactFunctor (pushforwardDModule γ.hom))
            (show n + m = l by omega) := by
  choose b hb hφ using fun n =>
    exists_partTransfer_eq π γ ι h hcomm (d := d) ε q hq hO hN n
  exact ⟨b, mem_codimensionClasses_iff_fixed.2 hb, fun φ h' n =>
    hφ n (φ n) (mem_codimensionClasses_iff_fixed.1 h' n)⟩

end SatakePackage.LanglandsSatake

end
