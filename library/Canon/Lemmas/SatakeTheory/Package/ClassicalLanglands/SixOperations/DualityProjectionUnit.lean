import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionLift
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.LiftHomology

/-!
# The pairing map at the free module of rank one

For a bimodule `T` along `f`, a map out of `T ⊗ R` is its family of values on the sections
`t ⊗ 1`. So the complex of homomorphisms out of `T ⊗ R` is the complex of homomorphisms out of
`T`, and the pairing map at the free module of rank one becomes the map of lifts defining the
pairing. The first is therefore a quasi-isomorphism when the second is one.

## Main results

* `ClassicalLanglands.RelativeBimodule.quasiIso_tensorDual_app_unitComplex`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement
  SheafOfModules

open ClassicalLanglands.SheafHomComplex

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands _root_.ClassicalLanglands.RelativeBimodule

open SatakePackage

section Adjunct

variable {𝒜 ℬ 𝒞 𝒟 ℰ : Type (u + 1)} [Category.{u} 𝒜] [Category.{u} ℬ] [Category.{u} 𝒞]
  [Category.{u} 𝒟] [Category.{u} ℰ] [Preadditive 𝒜] [Preadditive ℬ] [Preadditive 𝒞] [Preadditive 𝒟]
  [Preadditive ℰ] [CategoryWithHomology ℬ] [CategoryWithHomology 𝒟] {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜}
  {adj : F ⊣ G} {Λ : 𝒞 ⥤ 𝒟} {H : ℰ ⥤ 𝒟} {ρ : 𝒟 ⥤ ℬ} {σ : 𝒞 ⥤ 𝒜} [F.PreservesZeroMorphisms]
  [Λ.PreservesZeroMorphisms] [H.PreservesZeroMorphisms] [ρ.Additive]
  [ρ.PreservesHomology]

/-- A map of complexes given by adjuncts is a quasi-isomorphism if in each degree it is, up to
isomorphisms, the image of a quasi-isomorphism under an exact functor. -/
theorem quasiIso_complexAdjunct (l : Λ ⋙ ρ ≅ σ ⋙ F) {J : CochainComplex 𝒞 ℤ}
    {I : CochainComplex ℰ ℤ} (g : (onComplexes Λ).obj J ⟶ (onComplexes H).obj I) [QuasiIso g]
    {K : CochainComplex 𝒜 ℤ} {L : CochainComplex ℬ ℤ} (e : ∀ n, K.X n ≅ σ.obj (J.X n))
    (he : ∀ n m, n + 1 = m → (e n).hom ≫ σ.map (J.d n m) = K.d n m ≫ (e m).hom)
    (v : ∀ n, L.X n ⟶ ρ.obj (H.obj (I.X n))) (hv : ∀ n, IsIso (v n))
    (hv' : ∀ n m, n + 1 = m → v n ≫ ρ.map (H.map (I.d n m)) = L.d n m ≫ v m)
    {c : ∀ n, K.X n ⟶ G.obj (L.X n)} {hc}
    (h : ∀ n, c n ≫ G.map (v n) =
      (e n).hom ≫ adj.unit.app (σ.obj (J.X n)) ≫
        G.map (l.inv.app (J.X n) ≫ ρ.map (component g n))) :
    QuasiIso (complexAdjunct adj c hc) := by
  let v' : L ⟶ (onComplexes ρ).obj ((onComplexes H).obj I) := { f := v, comm' := hv' }
  have : ∀ n, IsIso (v'.f n) := hv
  have := HomologicalComplex.Hom.isIso_of_components v'
  let e' : (onComplexes F).obj K ≅ (onComplexes ρ).obj ((onComplexes Λ).obj J) :=
    HomologicalComplex.Hom.isoOfComponents (fun n => F.mapIso (e n) ≪≫ (l.app (J.X n)).symm)
      fun n m hnm => by
        have h₁ := congrArg F.map (he n m hnm)
        have h₂ := l.inv.naturality (J.d n m)
        rw [F.map_comp, F.map_comp] at h₁
        exact (Category.assoc _ _ _).trans ((congrArg (F.map (e n).hom ≫ ·) h₂.symm).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ l.inv.app (J.X m)) h₁)).trans
            (Category.assoc _ _ _)))
  have key : complexAdjunct adj c hc ≫ v' = e'.hom ≫ (onComplexes ρ).map g :=
    HomologicalComplex.hom_ext _ _ fun n => by
      refine (adj.homEquiv_naturality_right_symm (c n) (v n)).symm.trans
        ((adj.homEquiv _ _).symm_apply_eq.2 ((h n).trans ?_))
      refine Eq.trans ?_ ((adj.homEquiv_naturality_left (e n).hom
        (l.inv.app (J.X n) ≫ ρ.map (component g n))).symm.trans
          (congrArg (adj.homEquiv _ _) (Category.assoc _ _ _).symm))
      exact congrArg ((e n).hom ≫ ·) (adj.homEquiv_unit _ _ _).symm
  have := HomologicalComplex.quasiIso_map_of_preservesHomology g ρ
  have : QuasiIso (complexAdjunct adj c hc ≫ v') := key ▸ inferInstance
  exact quasiIso_of_comp_right _ v'

/-- A natural map given by adjuncts is given by them at each complex. -/
theorem quasiIso_dualAdjunct_app {P : Opposite.{u + 2} (CochainComplex 𝒜 ℤ) ⥤ CochainComplex 𝒜 ℤ}
    {P' : Opposite.{u + 2} (CochainComplex ℬ ℤ) ⥤ CochainComplex ℬ ℤ}
    {c : ∀ K n, (P.obj (op K)).X n ⟶ G.obj ((P'.obj (op ((onComplexes F).obj K))).X n)} {hc hn}
    {K : CochainComplex 𝒜 ℤ} (h : QuasiIso (complexAdjunct adj (c K) (hc K))) :
    QuasiIso ((dualAdjunct adj P P' c hc hn).app (op K)) :=
  h

end Adjunct

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f A.obj R.obj)

section Adjunct

variable {M N : SheafOfModules.{u} R} {P Q : SheafOfModules.{u} A}

/-- The map out of the tensor product adjunct to `c` takes `t ⊗ x` to the value of `c x` at
`t`. -/
theorem sheafUncurry_unitPair (c : M ⟶ T.sheafHom.obj P) {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) (t : T.carrier.obj (op U)) (x : M.val.obj (op V)) :
    (T.sheafUncurry c).val.app (op U) (T.unitPair h M t x) =
      (show T.homSections P.val V from c.val.app (op V) x).1 ⟨U, h⟩ t :=
  congrArg (fun φ : M ⟶ T.sheafHom.obj P =>
    (show T.homSections P.val V from φ.val.app (op V) x).1 ⟨U, h⟩ t)
      (((T.sheafTensorHomAdjunction.homEquiv_unit M P _).symm).trans
        ((T.sheafTensorHomAdjunction.homEquiv M P).apply_symm_apply c))

/-- Maps out of the tensor product are determined on the sections `t ⊗ x`. -/
theorem tensor_hom_ext {a b : T.sheafTensorOnSheaves.obj M ⟶ P}
    (h : ∀ {U : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V) (t : T.carrier.obj (op U))
      (x : M.val.obj (op V)),
      a.val.app (op U) (T.unitPair hU M t x) = b.val.app (op U) (T.unitPair hU M t x)) :
    a = b := by
  obtain ⟨c, rfl⟩ := (T.sheafTensorHomAdjunction.homEquiv M P).symm.surjective a
  obtain ⟨d, rfl⟩ := (T.sheafTensorHomAdjunction.homEquiv M P).symm.surjective b
  refine congrArg _ (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun x => T.homSections_ext fun U t => ?_)))
  exact ((T.sheafUncurry_unitPair c U.2 t x).symm.trans (h U.2 t x)).trans
    (T.sheafUncurry_unitPair d U.2 t x)

/-- Maps into the homomorphisms agree when their values do; on one side the values are given by a
map out of the tensor product. -/
theorem comp_map_eq_of_unitPair {c : M ⟶ T.sheafHom.obj P} {a : P ⟶ Q} {i : M ⟶ N}
    {b : T.sheafTensorOnSheaves.obj N ⟶ Q}
    (h : ∀ {U : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V) (t : T.carrier.obj (op U))
      (x : M.val.obj (op V)),
      a.val.app (op U) ((show T.homSections P.val V from c.val.app (op V) x).1 ⟨U, hU⟩ t) =
        b.val.app (op U) (T.unitPair hU N t (i.val.app (op V) x))) :
    c ≫ T.sheafHom.map a = i ≫ T.sheafTensorHomAdjunction.unit.app N ≫ T.sheafHom.map b :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext
    (LinearMap.ext fun x => T.homSections_ext fun U t => h U.2 t x))

end Adjunct

section One

omit T in
/-- Every open maps into the whole space. -/
theorem le_map_top (W : Opens X) : W ≤ (Opens.map f).obj ⊤ :=
  fun _ _ => trivial

variable (R)

/-- The section `1` of the free module of rank one in degree zero. -/
def unitOne (V : Opens Y) : ((unitComplex R).X 0).val.obj (op V) :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (SheafOfModules.unit R)).inv.val.app
    (op V) (1 : R.obj.obj (op V))

variable {R}

/-- It restricts to itself. -/
theorem unitOne_restrict {V V' : Opens Y} (h : V' ≤ V) :
    restrictSection ((unitComplex R).X 0) h (unitOne R V) = unitOne R V' :=
  (restrictSection_app
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (SheafOfModules.unit R)).inv h
      (1 : R.obj.obj (op V))).trans (congrArg _ (map_one (R.obj.map (homOfLE h).op).hom))

/-- It generates. -/
theorem exists_smul_unitOne {V : Opens Y} (x : ((unitComplex R).X 0).val.obj (op V)) :
    ∃ r : R.obj.obj (op V), r • unitOne R V = x := by
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (SheafOfModules.unit R)
  let r : R.obj.obj (op V) := e.hom.val.app (op V) x
  refine ⟨r, ((e.inv.val.app (op V)).hom.map_smul r (1 : R.obj.obj (op V))).symm.trans ?_⟩
  refine (congrArg (e.inv.val.app (op V)) (mul_one r)).trans ?_
  exact congrArg (fun φ => φ.val.app (op V) x) e.hom_inv_id

end One

section Value

variable {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {φ' ψ' : A ⟶ E'}
  {I : CochainComplex (SheafOfModules.{u} E') ℤ} {n : ℤ} {U W : Opens X}
  (z z' : Sections I ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)) n φ' U)
  (hW : W ≤ U) (t : T.carrier.obj (op W))

/-- The value at `t ⊗ 1` of a cochain out of `T ⊗ R`. -/
def unitValue : T.carrier.obj (op W) →+ (I.X n).val.obj (op W) :=
  AddMonoidHom.mk' (fun t => restrictSection (I.X n) (le_inf hW le_rfl : W ≤ U ⊓ W)
    ((z.v 0 n (zero_add n)).val.app (op W)
      (T.unitPair (le_map_top W) ((unitComplex R).X 0) t (unitOne R ⊤))))
    fun t t' => (congrArg (fun a => restrictSection (I.X n) (le_inf hW le_rfl : W ≤ U ⊓ W)
        ((z.v 0 n (zero_add n)).val.app (op W) a))
      (DFunLike.congr_fun (map_add (T.unitPair _ _) t t') (unitOne R ⊤))).trans
        ((congrArg (restrictSection (I.X n) _)
          (((z.v 0 n (zero_add n)).val.app (op W)).hom.map_add _ _)).trans
            (map_add (restrictSection (I.X n) _) _ _))

theorem unitValue_apply :
    T.unitValue z hW t = restrictSection (I.X n) (le_inf hW le_rfl : W ≤ U ⊓ W)
      ((z.v 0 n (zero_add n)).val.app (op W)
        (T.unitPair (le_map_top W) ((unitComplex R).X 0) t (unitOne R ⊤))) :=
  rfl

theorem unitValue_smul (s : A.obj.obj (op W)) :
    T.unitValue z hW (s • t) = φ'.hom.app (op W) s • T.unitValue z hW t := by
  rw [unitValue_apply, unitValue_apply]
  refine (congrArg (restrictSection (I.X n) _)
    ((congrArg ((z.v 0 n (zero_add n)).val.app (op W)) (T.unitPair_smul _ t _ s)).trans
      (((z.v 0 n (zero_add n)).val.app (op W)).hom.map_smul s _))).trans ?_
  refine (map_smul_action (I.X n) (le_inf hW le_rfl) _ _).trans ?_
  exact congrArg (fun r : A.obj.obj (op W) => φ'.hom.app (op W) r • restrictSection (I.X n) _
    ((z.v 0 n (zero_add n)).val.app (op W) (T.unitPair _ _ t (unitOne R ⊤))))
      ((map_map_operators _ _ s).trans (ConcreteCategory.congr_hom (A.obj.map_id (op W)) s))

theorem unitValue_res {W' : Opens X} (i : W' ⟶ W) :
    T.unitValue z (i.le.trans hW) (T.res i t) =
      restrictSection (I.X n) i.le (T.unitValue z hW t) := by
  rw [unitValue_apply, unitValue_apply]
  refine (congrArg (restrictSection (I.X n) _)
    ((congrArg ((z.v 0 n (zero_add n)).val.app (op W'))
      (T.unitPair_res (le_map_top W) t (unitOne R ⊤) i).symm).trans
        (PresheafOfModules.naturality_apply (z.v 0 n (zero_add n)).val i.op _))).trans ?_
  exact (restrictSection_restrictSection (I.X n) _ (inf_le_inf_left U i.le) _).trans
    (restrictSection_restrictSection (I.X n) _ _ _).symm

theorem unitValue_add :
    T.unitValue (z + z') hW t = T.unitValue z hW t + T.unitValue z' hW t := by
  rw [unitValue_apply, unitValue_apply, unitValue_apply, HomComplex.Cochain.add_v]
  exact map_add (restrictSection (I.X n) _) _ _

theorem unitValue_restrict {U' : Opens X} (hU : U ≤ U')
    (z : Sections I ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)) n φ' U') :
    T.unitValue (restrictCochain I _ n hU z) hW t = T.unitValue z (hW.trans hU) t := by
  rw [unitValue_apply, unitValue_apply, restrictCochain_v]
  exact restrictSection_restrictSection (I.X n) _ (inf_le_inf_right W hU) _

theorem unitValue_action
    (hcomm' : ∀ W r s, φ'.hom.app W r * ψ'.hom.app W s = ψ'.hom.app W s * φ'.hom.app W r)
    (s : A.obj.obj (op U)) :
    T.unitValue (z.comp (HomComplex.Cochain.ofHom (targetAction hcomm' I U s)) (add_zero n)) hW t =
      ψ'.hom.app (op W) (A.obj.map (homOfLE hW).op s) • T.unitValue z hW t := by
  rw [unitValue_apply, unitValue_apply, HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.ofHom_v]
  refine (map_smul_action (I.X n) (le_inf hW le_rfl) _ _).trans ?_
  exact congrArg (fun r : A.obj.obj (op W) => ψ'.hom.app (op W) r • restrictSection (I.X n) _
    ((z.v 0 n (zero_add n)).val.app (op W) (T.unitPair _ _ t (unitOne R ⊤))))
      (map_map_operators _ _ s)

theorem unitValue_δ : T.unitValue (HomComplex.δ n (n + 1) z) hW t =
    (I.d n (n + 1)).val.app (op W) (T.unitValue z hW t) := by
  have e : (HomComplex.δ n (n + 1) z).v 0 (n + 1) (zero_add _) =
      z.v 0 n (zero_add n) ≫ (target φ' I U).d n (n + 1) := by
    rw [HomComplex.δ_v n (n + 1) rfl z 0 _ (zero_add _) n 1 (by omega) rfl]
    have : ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)).d 0 1 = 0 :=
      (congrArg T.sheafTensorOnSheaves.map (HomologicalComplex.single_obj_d ..)).trans
        (T.sheafTensorOnSheaves.map_zero _ _)
    rw [this, zero_comp, smul_zero, add_zero]
  rw [unitValue_apply, unitValue_apply, e]
  exact restrictSection_app (I.d n (n + 1)) _ _

variable {z z'} in
/-- A cochain out of `T ⊗ R` vanishes when its values at the `t ⊗ 1` do. -/
theorem cochain_ext_of_unitValue
    (h : ∀ {W : Opens X} (hW : W ≤ U) (t : T.carrier.obj (op W)),
      T.unitValue z hW t = T.unitValue z' hW t) : z = z' := by
  refine HomComplex.Cochain.ext _ _ fun p q hpq => ?_
  by_cases hp : p = 0
  · subst hp
    obtain rfl : q = n := by omega
    refine T.tensor_hom_ext fun {W V} hW t x => ?_
    obtain ⟨r, rfl⟩ := exists_smul_unitOne x
    have ex : T.unitPair hW ((unitComplex R).X 0) t (r • unitOne R V) =
        T.unitPair (le_map_top W) ((unitComplex R).X 0) (T.act hW (MulOpposite.op r) t)
          (unitOne R ⊤) :=
      (T.unitPair_act hW t (unitOne R V) r).symm.trans
        ((congrArg (T.unitPair hW ((unitComplex R).X 0) (T.act hW (MulOpposite.op r) t))
          (unitOne_restrict (le_top : V ≤ ⊤)).symm).trans (T.unitPair_map _ _ le_top hW))
    refine (congrArg ((z.v 0 q hpq).val.app (op W)) ex).trans
      (Eq.trans ?_ (congrArg ((z'.v 0 q hpq).val.app (op W)) ex).symm)
    generalize T.act hW (MulOpposite.op r) t = t'
    have h' := congrArg (restrictSection (I.X q) (le_rfl : U ⊓ W ≤ U ⊓ W))
      (h (inf_le_left : U ⊓ W ≤ U) (T.res (homOfLE inf_le_right) t'))
    rw [unitValue_apply, unitValue_apply,
      ← T.unitPair_res (le_map_top W) t' (unitOne R ⊤) (homOfLE inf_le_right)] at h'
    have e (a : (T.sheafTensorOnSheaves.obj ((unitComplex R).X 0)) ⟶ (target φ' I U).X q) :
        restrictSection (I.X q) (le_rfl : U ⊓ W ≤ U ⊓ W)
          (restrictSection (I.X q) (le_inf inf_le_left le_rfl : U ⊓ W ≤ U ⊓ (U ⊓ W))
            (a.val.app (op (U ⊓ W)) ((T.sheafTensorOnSheaves.obj ((unitComplex R).X 0)).val.map
              (homOfLE (inf_le_right : U ⊓ W ≤ W)).op
              (T.unitPair (le_map_top W) _ t' (unitOne R ⊤))))) =
          a.val.app (op W) (T.unitPair (le_map_top W) _ t' (unitOne R ⊤)) := by
      refine (congrArg (fun v => restrictSection (I.X q) _ (restrictSection (I.X q) _ v))
        (PresheafOfModules.naturality_apply a.val (homOfLE (inf_le_right : U ⊓ W ≤ W)).op _)).trans
          ?_
      exact ((restrictSection_restrictSection (I.X q) _ _ _).trans
        (restrictSection_restrictSection (I.X q) _ (inf_le_inf_left U inf_le_right) _)).trans
          (restrictSection_self (I.X q) _)
    exact (e _).symm.trans (h'.trans (e _))
  · exact ((Functor.map_isZero T.sheafTensorOnSheaves
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)).eq_of_src _ _)

/-- A compatible family of maps `T(W) → I(W)` is the family of values of a cochain out of
`T ⊗ R`. -/
theorem exists_unitValue_eq (ξ : ∀ {W : Opens X}, W ≤ U → T.carrier.obj (op W) →+
      (I.X n).val.obj (op W))
    (hsmul : ∀ {W : Opens X} (hW : W ≤ U) (s : A.obj.obj (op W)) t,
      ξ hW (s • t) = φ'.hom.app (op W) s • ξ hW t)
    (hres : ∀ {W W' : Opens X} (hW : W ≤ U) (i : W' ⟶ W) t,
      ξ (i.le.trans hW) (T.res i t) = restrictSection (I.X n) i.le (ξ hW t)) :
    ∃ z : Sections I ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)) n φ' U,
      ∀ {W : Opens X} (hW : W ≤ U) (t : T.carrier.obj (op W)), T.unitValue z hW t = ξ hW t := by
  let fam (V : Opens Y) : T.homSections ((target φ' I U).X n).val V :=
    ⟨fun W =>
      { toFun := fun t => ξ (inf_le_left : U ⊓ W.1 ≤ U) (T.res (homOfLE inf_le_right) t)
        map_add' := fun t t' => (congrArg (ξ _) (map_add (T.res _) t t')).trans (map_add (ξ _) _ _)
        map_smul' := fun s t => (congrArg (ξ _) (T.res_smul _ s t)).trans (hsmul _ _ _) },
      fun W W' i t => by
        refine Eq.trans ?_ (hres (inf_le_left : U ⊓ W.1 ≤ U)
          (homOfLE (inf_le_inf_left U i.le)) (T.res (homOfLE inf_le_right) t))
        refine congrArg (ξ _) ?_
        rw [← T.res_comp, ← T.res_comp]
        rfl⟩
  let c : (unitComplex R).X 0 ⟶ T.sheafHom.obj ((target φ' I U).X n) :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (SheafOfModules.unit R)).hom ≫
      (T.sheafHom.obj ((target φ' I U).X n)).unitHomEquiv.symm
        ⟨fun V => fam V.unop, fun {V V'} j => rfl⟩
  let a : ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)).X 0 ⟶ (target φ' I U).X n :=
    T.sheafUncurry c
  refine ⟨HomComplex.Cochain.single a n, fun {W} hW t => ?_⟩
  have hc : (show T.homSections ((target φ' I U).X n).val ⊤ from
      c.val.app (op ⊤) (unitOne R ⊤)) = fam ⊤ := by
    refine (congrArg (((T.sheafHom.obj ((target φ' I U).X n)).unitHomEquiv.symm _).val.app (op ⊤))
      (congrArg (fun φ : SheafOfModules.unit R ⟶ SheafOfModules.unit R =>
        φ.val.app (op ⊤) (1 : R.obj.obj (op ⊤)))
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (SheafOfModules.unit R)).inv_hom_id)).trans ?_
    exact congrArg (fun s : (T.sheafHom.obj ((target φ' I U).X n)).sections => s.val (op ⊤))
      ((T.sheafHom.obj ((target φ' I U).X n)).unitHomEquiv.apply_symm_apply
        ⟨fun V => fam V.unop, fun {V V'} j => rfl⟩)
  rw [unitValue_apply, HomComplex.Cochain.single_v]
  refine (congrArg (restrictSection (I.X n) _) ((T.sheafUncurry_unitPair c _ t _).trans
    (congrArg (fun y : T.homSections ((target φ' I U).X n).val ⊤ =>
      y.1 ⟨W, le_map_top W⟩ t) hc))).trans ?_
  refine (hres (inf_le_left : U ⊓ W ≤ U) (homOfLE (le_inf hW le_rfl))
    (T.res (homOfLE inf_le_right) t)).symm.trans ?_
  rw [← T.res_comp]
  exact congrArg (ξ hW) (T.res_id t)

end Value

namespace TensorPairing

variable {T} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {φ ψ : R ⟶ E} {φ' ψ' : A ⟶ E'}
  {J : CochainComplex (SheafOfModules.{u} E) ℤ} {I : CochainComplex (SheafOfModules.{u} E') ℤ}
  (b : T.TensorPairing φ ψ φ' ψ' J I) {n : ℤ}

/-- At the free module of rank one the pairing map is the pairing. -/
theorem unitValue_pairCochain {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (z : Sections J (unitComplex R) n φ V) (t : T.carrier.obj (op U)) {W : Opens X} (hW : W ≤ U)
    (t' : T.carrier.obj (op W)) :
    T.unitValue (b.pairCochain h z t) hW t' =
      b.app n (hW.trans h) t' (T.res (homOfLE hW) t) (unitCochainEquiv J n V z) := by
  let y : (J.X n).val.obj (op (V ⊓ ⊤)) := (z.v 0 n (zero_add n)).val.app (op ⊤) (unitOne R ⊤)
  have hy : unitCochainEquiv J n V z =
      restrictSection (J.X n) (le_inf le_rfl le_top : V ≤ V ⊓ ⊤) y := by
    change restrictSection (J.X n) (le_inf le_rfl le_rfl : V ≤ V ⊓ V)
      ((z.v 0 n (zero_add n)).val.app (op V) (unitOne R V)) = _
    rw [← unitOne_restrict (le_top : V ≤ ⊤)]
    exact (congrArg (restrictSection (J.X n) _)
      (restrictSection_app (z.v 0 n (zero_add n)) _ _).symm).trans
        (restrictSection_restrictSection (J.X n) _ (inf_le_inf_left V le_top) y)
  rw [hy, b.app_map, T.unitValue_apply, b.pairCochain_v, b.pairHom_eq]
  refine (congrArg (restrictSection (I.X n) _) (T.sheafUncurry_unitPair
    (b.pairCurry h (z.v 0 n (zero_add n)) t) _ t' (unitOne R ⊤))).trans ?_
  refine (b.app_res n (homOfLE (le_inf hW le_rfl))
    (inter_le h ⟨W, (le_map_top (f := f) W)⟩) _ _ y).trans ?_
  rw [← T.res_comp, ← T.res_comp]
  exact congrArg₂ (fun v w => b.app n _ v w y) (T.res_id t') rfl

set_option maxHeartbeats 400000 in
-- the sections are found by unfolding the sheaf of cochains
/-- The adjunct of the pairing map takes `z` to the cochains `t ↦ t ⊗ z`. -/
theorem tensorDualCurry_apply
    (hcomm : ∀ W r s, φ.hom.app W r * ψ.hom.app W s = ψ.hom.app W s * φ.hom.app W r)
    (hcomm' : ∀ W r s, φ'.hom.app W r * ψ'.hom.app W s = ψ'.hom.app W s * φ'.hom.app W r)
    {K : CochainComplex (SheafOfModules.{u} R) ℤ} {V : Opens Y} (z : Sections J K n φ V)
    (U : Inside f V) (t : T.carrier.obj (op U.1)) :
    (show T.homSections (cochainSheaf hcomm' I ((onComplexes T.sheafTensorOnSheaves).obj K) n).val V
      from (b.tensorDualCurry hcomm hcomm' K n).val.app (op V) z).1 U t = b.pairCochain U.2 z t :=
  rfl

end TensorPairing

section Lift

variable {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  {hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf}
  (hc : (T.overInverseImage hT).HasConstants γ (α.pullback f))
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ ψ₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ ψ : R ⟶ E}
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ ψ₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hψ : ψ.hom = ψ₀ ≫ toE)
  {Q' : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀' ψ₀' : A.obj ⟶ Q'} {toE' : Q' ⟶ E'.obj} {φ' ψ' : A ⟶ E'}
  (h' : IsTensorPair γ.toRingHom γ.toRingHom φ₀' ψ₀')
  (hφ' : φ'.hom = φ₀' ≫ toE') (hψ' : ψ'.hom = ψ₀' ≫ toE')
  (hcomm : ∀ W r s, φ.hom.app W r * ψ.hom.app W s = ψ.hom.app W s * φ.hom.app W r)
  (hcomm' : ∀ W r s, φ'.hom.app W r * ψ'.hom.app W s = ψ'.hom.app W s * φ'.hom.app W r)
  (J : CochainComplex (SheafOfModules.{u} E) ℤ) (I : CochainComplex (SheafOfModules.{u} E') ℤ)

/-- The values at the `t ⊗ 1`, as a section of the lift. -/
def unitSection {n : ℤ} {U : Opens X}
    (z : Sections I ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)) n φ' U) :
    (T.overInverseImage hT).homSections
      ((SheafOfModules.restrictScalars φ').obj (I.X n)).val U :=
  ⟨fun W =>
    { toFun := fun t => T.unitValue z W.2 t
      map_add' := map_add (T.unitValue z W.2)
      map_smul' := fun s t => T.unitValue_smul z W.2 t s },
    fun W _ i t => T.unitValue_res z W.2 t i⟩

/-- A section of the lift is the family of its values. -/
theorem liftHom_ext {N : SheafOfModules.{u} E'} {U : Opens X}
    {ξ ξ' : ((T.liftHom @hc h' hφ' hψ').obj N).val.obj (op U)}
    (e : ∀ {W : Opens X} (i : W ⟶ U) (t : T.carrier.obj (op W)),
      T.liftEval @hc h' hφ' hψ' N (((T.liftHom @hc h' hφ' hψ').obj N).val.map i.op ξ) t =
        T.liftEval @hc h' hφ' hψ' N (((T.liftHom @hc h' hφ' hψ').obj N).val.map i.op ξ') t) :
    ξ = ξ' :=
  (T.overInverseImage hT).homSections_ext fun W t => e (homOfLE W.2) t

omit I in
/-- In one degree, the homomorphisms out of the free module of rank one are the target. -/
def unitDualIso (n : ℤ) : ((functor hcomm J).obj (op (unitComplex R))).X n ≅
    (SheafOfModules.restrictScalars ψ).obj (J.X n) :=
  unitCochainIso hcomm J n

/-- In one degree, the homomorphisms out of `T ⊗ R` map to those out of `T`. -/
def unitSectionX (n : ℤ) :
    ((functor hcomm' I).obj (op ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)))).X n ⟶
      (SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).obj
        ((T.liftHom @hc h' hφ' hψ').obj (I.X n)) :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun z : Sections I ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)) n φ'
          U.unop => T.unitSection I (hT := hT) z)
        fun z z' => (T.overInverseImage hT).homSections_ext fun W t =>
          T.unitValue_add z z' W.2 t)
      naturality := fun U _ i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun z : Sections I ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)) n φ' U.unop =>
          (T.overInverseImage hT).homSections_ext fun W t =>
            T.unitValue_restrict W.2 t i.unop.le z) }
    fun U s (z : Sections I ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)) n φ'
        U.unop) => T.liftHom_ext @hc h' hφ' hψ' fun {W} i t =>
      (T.unitValue_action z i.le t hcomm' s).trans (Eq.symm (by
        refine (congrArg (fun v => T.liftEval @hc h' hφ' hψ' (I.X n) v t)
          (((SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).obj
            ((T.liftHom @hc h' hφ' hψ').obj (I.X n))).val.map_smul i.op s
              (T.unitSection I (hT := hT) z))).trans ?_
        exact T.liftEval_first @hc h' hφ' hψ' (I.X n) _ t (A.obj.map i.op s)))⟩

/-- It is characterised by the values at the `t ⊗ 1`. -/
theorem unitSectionX_eq {n : ℤ} {U : Opens X}
    (z : Sections I ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)) n φ' U)
    (ξ : ((T.liftHom @hc h' hφ' hψ').obj (I.X n)).val.obj (op U))
    (e : ∀ {W : Opens X} (i : W ⟶ U) (t : T.carrier.obj (op W)), T.unitValue z i.le t =
      T.liftEval @hc h' hφ' hψ' (I.X n)
        (((T.liftHom @hc h' hφ' hψ').obj (I.X n)).val.map i.op ξ) t) :
    (T.unitSectionX @hc h' hφ' hψ' hcomm' I n).val.app (op U) z = ξ :=
  (T.overInverseImage hT).homSections_ext fun W t => e (homOfLE W.2) t

/-- It is bijective. -/
theorem isIso_unitSectionX (n : ℤ) : IsIso (T.unitSectionX @hc h' hφ' hψ' hcomm' I n) :=
  isIso_of_stalkAb _ fun x => isIso_stalkAb_map_of_bijective ⊤ _ (fun U _ => by
    refine ⟨fun z z' e => T.cochain_ext_of_unitValue fun {W} hW t =>
      congrArg (fun ξ : (T.overInverseImage hT).homSections
        ((SheafOfModules.restrictScalars φ').obj (I.X n)).val U => ξ.1 ⟨W, hW⟩ t) e,
      fun ξ => ?_⟩
    let η : (T.overInverseImage hT).homSections
      ((SheafOfModules.restrictScalars φ').obj (I.X n)).val U := ξ
    obtain ⟨z, hz⟩ := T.exists_unitValue_eq (φ' := φ') (I := I) (n := n)
      (fun {W} hW => (η.1 ⟨W, hW⟩).toAddMonoidHom)
      (fun {W} hW s t => (η.1 ⟨W, hW⟩).map_smul s t)
      (fun {W W'} hW i t => η.2 ⟨W, hW⟩ ⟨W', i.le.trans hW⟩ i t)
    exact ⟨z, (T.overInverseImage hT).homSections_ext fun W t => hz W.2 t⟩) trivial

/-- It commutes with the differentials. -/
theorem unitSectionX_comp_d (n m : ℤ) (hnm : n + 1 = m) :
    T.unitSectionX @hc h' hφ' hψ' hcomm' I n ≫
        (SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).map
          ((T.liftHom @hc h' hφ' hψ').map (I.d n m)) =
      ((functor hcomm' I).obj (op ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)))).d
          n m ≫ T.unitSectionX @hc h' hφ' hψ' hcomm' I m := by
  obtain rfl : n + 1 = m := hnm
  exact SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections I ((onComplexes T.sheafTensorOnSheaves).obj (unitComplex R)) n
      φ' U.unop => ((T.overInverseImage hT).homSections_ext fun W t => T.unitValue_δ z W.2 t).symm))

variable {J I}

/-- The values at the `t' ⊗ 1` of the pairing of `t` and `z`. -/
theorem unitSectionX_pairCochain (g : (onComplexes (T.liftTensor @hc h hφ hψ)).obj J ⟶
      (onComplexes (T.liftHom @hc h' hφ' hψ')).obj I) {n : ℤ} {U : Opens X} {V : Opens Y}
    (hU : U ≤ (Opens.map f).obj V) (t : T.carrier.obj (op U))
    (z : Sections J (unitComplex R) n φ V) :
    (T.unitSectionX @hc h' hφ' hψ' hcomm' I n).val.app (op U)
        ((T.pairingOfHom @hc h hφ hψ h' hφ' hψ' g).pairCochain hU z t) =
      (component g n).val.app (op U)
        (T.liftPair @hc h hφ hψ hU (J.X n) t (unitCochainEquiv J n V z)) := by
  refine T.unitSectionX_eq @hc h' hφ' hψ' hcomm' I
    ((T.pairingOfHom @hc h hφ hψ h' hφ' hψ' g).pairCochain hU z t) _ fun {W} i t' => ?_
  refine ((T.pairingOfHom @hc h hφ hψ h' hφ' hψ' g).unitValue_pairCochain hU z t i.le t').trans ?_
  refine (T.pairingApp_apply @hc h hφ hψ h' hφ' hψ' (component g n) (i.le.trans hU) t' _ _).trans ?_
  refine congrArg (fun v => T.liftEval @hc h' hφ' hψ' (I.X n) v t') ?_
  refine (congrArg (fun v => (component g n).val.app (op W) v)
    (T.liftPair_res @hc h hφ hψ hU (J.X n) i t (unitCochainEquiv J n V z)).symm).trans ?_
  exact PresheafOfModules.naturality_apply (component g n).val i.op _

omit J in
/-- The first lift takes `t ⊗ x` to `t ⊗ x`. -/
theorem liftTensorIso_inv_unitPair {N : SheafOfModules.{u} E} {U : Opens X} {V : Opens Y}
    (hU : U ≤ (Opens.map f).obj V) (t : T.carrier.obj (op U)) (x : N.val.obj (op V)) :
    ((T.liftTensorIso @hc h hφ hψ).inv.app N).val.app (op U)
        (T.unitPair hU ((SheafOfModules.restrictScalars ψ).obj N) t x) =
      T.liftPair @hc h hφ hψ hU N t x :=
  rfl

/-- The adjunct of the pairing map becomes that of the map of lifts. -/
theorem tensorDualCurry_comp_unitSectionX (g : (onComplexes (T.liftTensor @hc h hφ hψ)).obj J ⟶
      (onComplexes (T.liftHom @hc h' hφ' hψ')).obj I) (n : ℤ) :
    (T.pairingOfHom @hc h hφ hψ h' hφ' hψ' g).tensorDualCurry hcomm hcomm' (unitComplex R) n ≫
        T.sheafHom.map (T.unitSectionX @hc h' hφ' hψ' hcomm' I n) =
      (unitDualIso hcomm J n).hom ≫
        T.sheafTensorHomAdjunction.unit.app ((SheafOfModules.restrictScalars ψ).obj (J.X n)) ≫
        T.sheafHom.map ((T.liftTensorIso @hc h hφ hψ).inv.app (J.X n) ≫
          (SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).map (component g n)) :=
  T.comp_map_eq_of_unitPair (N := (SheafOfModules.restrictScalars ψ).obj (J.X n))
    fun {U V} hU t (z : Sections J (unitComplex R) n φ V) =>
    ((congrArg ((T.unitSectionX @hc h' hφ' hψ' hcomm' I n).val.app (op U))
      ((T.pairingOfHom @hc h hφ hψ h' hφ' hψ' g).tensorDualCurry_apply hcomm hcomm' z ⟨U, hU⟩
        t)).trans (T.unitSectionX_pairCochain @hc h hφ hψ h' hφ' hψ' hcomm' g hU t z)).trans
      (congrArg ((component g n).val.app (op U)) (T.liftTensorIso_inv_unitPair @hc h hφ hψ hU t
        (unitCochainEquiv J n V z)).symm)

omit I in
/-- The homomorphisms out of the free module of rank one form the target complex. -/
theorem unitDualIso_comp_d (n m : ℤ) (hnm : n + 1 = m) :
    (unitDualIso hcomm J n).hom ≫ (SheafOfModules.restrictScalars ψ).map (J.d n m) =
      ((functor hcomm J).obj (op (unitComplex R))).d n m ≫ (unitDualIso hcomm J m).hom := by
  obtain rfl : n + 1 = m := hnm
  exact SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections J (unitComplex R) n φ U.unop =>
      (unitCochainEquiv_δ J n U.unop z).symm))

/-- **The pairing map at the free module of rank one is a quasi-isomorphism** when the map of
lifts defining the pairing is one. -/
theorem quasiIso_tensorDual_app_unitComplex (g : (onComplexes (T.liftTensor @hc h hφ hψ)).obj J ⟶
      (onComplexes (T.liftHom @hc h' hφ' hψ')).obj I) [QuasiIso g] :
    QuasiIso (((T.pairingOfHom @hc h hφ hψ h' hφ' hψ' g).tensorDual hcomm hcomm').app
      (op (unitComplex R))) := by
  have := preservesHomology_restrictScalars (pairFirst γ (α.pullback f))
  exact quasiIso_dualAdjunct_app (quasiIso_complexAdjunct (T.liftTensorIso @hc h hφ hψ) g
    (unitDualIso hcomm J) (unitDualIso_comp_d hcomm) (T.unitSectionX @hc h' hφ' hψ' hcomm' I)
      (T.isIso_unitSectionX @hc h' hφ' hψ' hcomm' I) (T.unitSectionX_comp_d @hc h' hφ' hψ' hcomm' I)
      (T.tensorDualCurry_comp_unitSectionX @hc h hφ hψ h' hφ' hψ' hcomm hcomm' g))

end Lift

end SatakePackage.ClassicalLanglands.RelativeBimodule

end
