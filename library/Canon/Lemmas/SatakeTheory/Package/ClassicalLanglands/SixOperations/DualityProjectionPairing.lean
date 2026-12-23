import Canon.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.DerivedHom

/-!
# Tensor products into complexes of homomorphisms

Let `T` be a bimodule along `f : X ⟶ Y`, let `J` and `I` be complexes with two actions of the rings
of `Y` and `X`, and let a pairing `T × T × J → I` be linear for the first actions through the first
factor and for the second actions through the second. A section `t` of `T` and a cochain
`z : K → J` then give the cochain `t' ⊗ m ↦ ⟨t', t, z m⟩` from `T ⊗ K` to `I`: a natural map from
the tensor product of a complex of homomorphisms to the complex of homomorphisms out of the tensor
product, with no sign.

## Main results

* `ClassicalLanglands.RelativeBimodule.TensorPairing`: the pairings.
* `ClassicalLanglands.RelativeBimodule.TensorPairing.tensorDual`: the natural map.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement

open ClassicalLanglands.SheafHomComplex

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands _root_.ClassicalLanglands.RelativeBimodule

open SatakePackage

/-- A functor on complexes. -/
abbrev onComplexes {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A]
    [HasZeroMorphisms B] (F : A ⥤ B) [F.PreservesZeroMorphisms] :
    CochainComplex A ℤ ⥤ CochainComplex B ℤ :=
  F.mapHomologicalComplex _

section Adjuncts

variable {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] [HasZeroMorphisms A]
  [HasZeroMorphisms B] {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G) [F.PreservesZeroMorphisms]

/-- Adjuncts in each degree which commute with the differentials give a map of complexes. -/
def complexAdjunct {K : CochainComplex A ℤ} {L : CochainComplex B ℤ}
    (c : ∀ n, K.X n ⟶ G.obj (L.X n))
    (hc : ∀ n m, n + 1 = m → c n ≫ G.map (L.d n m) = K.d n m ≫ c m) :
    (onComplexes F).obj K ⟶ L where
  f n := (adj.homEquiv _ _).symm (c n)
  comm' n m h := (adj.homEquiv_naturality_right_symm _ _).symm.trans
    ((congrArg (adj.homEquiv _ _).symm (hc n m h)).trans (adj.homEquiv_naturality_left_symm _ _))

/-- Natural adjuncts in each degree give a natural map between contravariant functors of
complexes. -/
def dualAdjunct (P : Opposite.{u + 2} (CochainComplex A ℤ) ⥤ CochainComplex A ℤ)
    (P' : Opposite.{u + 2} (CochainComplex B ℤ) ⥤ CochainComplex B ℤ)
    (c : ∀ K n, (P.obj (op K)).X n ⟶ G.obj ((P'.obj (op ((onComplexes F).obj K))).X n))
    (hc : ∀ K n m, n + 1 = m → c K n ≫ G.map ((P'.obj (op ((onComplexes F).obj K))).d n m) =
      (P.obj (op K)).d n m ≫ c K m)
    (hn : ∀ (K L : CochainComplex A ℤ) (g : L ⟶ K) n, (P.map g.op).f n ≫ c L n =
      c K n ≫ G.map ((P'.map ((onComplexes F).map g).op).f n)) :
    P ⋙ onComplexes F ⟶ (onComplexes F).op ⋙ P' where
  app K := complexAdjunct adj (c K.unop) (hc K.unop)
  naturality K L g := HomologicalComplex.hom_ext _ _ fun n =>
    (adj.homEquiv_naturality_left_symm _ _).symm.trans
      ((congrArg (adj.homEquiv _ _).symm (hn K.unop L.unop g.unop n)).trans
        (adj.homEquiv_naturality_right_symm _ _))

end Adjuncts

variable {X Y : TopCat.{u}} {f : X ⟶ Y}
  {S E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

section Uncurry

variable (T : RelativeBimodule f S.obj R.obj) {M M' : SheafOfModules.{u} R}
  {N N' : SheafOfModules.{u} S}

instance preservesZeroMorphisms_sheafTensorOnSheaves :
    T.sheafTensorOnSheaves.PreservesZeroMorphisms :=
  inferInstance

/-- The map out of the tensor product given by a map into the homomorphisms. -/
def sheafUncurry (g : M ⟶ T.sheafHom.obj N) : T.sheafTensorOnSheaves.obj M ⟶ N :=
  (T.sheafTensorHomAdjunction.homEquiv M N).symm g

theorem sheafUncurry_comp_left (e : M' ⟶ M) (g : M ⟶ T.sheafHom.obj N) :
    T.sheafUncurry (e ≫ g) = T.sheafTensorOnSheaves.map e ≫ T.sheafUncurry g :=
  Adjunction.homEquiv_naturality_left_symm _ e g

theorem sheafUncurry_comp_right (g : M ⟶ T.sheafHom.obj N) (e : N ⟶ N') :
    T.sheafUncurry (g ≫ T.sheafHom.map e) = T.sheafUncurry g ≫ e :=
  Adjunction.homEquiv_naturality_right_symm _ g e

theorem sheafUncurry_add (g g' : M ⟶ T.sheafHom.obj N) :
    T.sheafUncurry (g + g') = T.sheafUncurry g + T.sheafUncurry g' := by
  simp only [sheafUncurry, Adjunction.homEquiv_counit, Functor.map_add, Preadditive.add_comp]

end Uncurry

/-- A pairing of two copies of a bimodule with a complex with two actions on `Y`, into one on
`X`: the first actions correspond through the first copy, the second through the second. -/
structure TensorPairing (T : RelativeBimodule f S.obj R.obj) (φ ψ : R ⟶ E) (φ' ψ' : S ⟶ E')
    (J : CochainComplex (SheafOfModules.{u} E) ℤ)
    (I : CochainComplex (SheafOfModules.{u} E') ℤ) where
  /-- The value on sections. -/
  app (q : ℤ) {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) :
    T.carrier.obj (op U) →+ T.carrier.obj (op U) →+
      (J.X q).val.obj (op V) →+ (I.X q).val.obj (op U)
  /-- The first copy carries the first action. -/
  app_smul_left (q : ℤ) {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (s : S.obj.obj (op U)) (t' t : T.carrier.obj (op U)) (x : (J.X q).val.obj (op V)) :
    app q h (s • t') t x = φ'.hom.app (op U) s • app q h t' t x
  /-- The second copy carries the second action. -/
  app_smul_right (q : ℤ) {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (s : S.obj.obj (op U)) (t' t : T.carrier.obj (op U)) (x : (J.X q).val.obj (op V)) :
    app q h t' (s • t) x = ψ'.hom.app (op U) s • app q h t' t x
  /-- The right action on the first copy is the first action. -/
  app_act_left (q : ℤ) {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (r : R.obj.obj (op V)) (t' t : T.carrier.obj (op U)) (x : (J.X q).val.obj (op V)) :
    app q h (T.act h (MulOpposite.op r) t') t x = app q h t' t (φ.hom.app (op V) r • x)
  /-- The right action on the second copy is the second action. -/
  app_act_right (q : ℤ) {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (r : R.obj.obj (op V)) (t' t : T.carrier.obj (op U)) (x : (J.X q).val.obj (op V)) :
    app q h t' (T.act h (MulOpposite.op r) t) x = app q h t' t (ψ.hom.app (op V) r • x)
  /-- The pairing commutes with restriction on `X`. -/
  app_res (q : ℤ) {U U' : Opens X} {V : Opens Y} (i : U' ⟶ U) (h : U ≤ (Opens.map f).obj V)
    (t' t : T.carrier.obj (op U)) (x : (J.X q).val.obj (op V)) :
    restrictSection (I.X q) i.le (app q h t' t x) =
      app q (i.le.trans h) (T.res i t') (T.res i t) x
  /-- The pairing only sees the restriction of a section on `Y`. -/
  app_map (q : ℤ) {U : Opens X} {V V' : Opens Y} (j : V' ≤ V) (h : U ≤ (Opens.map f).obj V')
    (t' t : T.carrier.obj (op U)) (x : (J.X q).val.obj (op V)) :
    app q h t' t (restrictSection (J.X q) j x) =
      app q (h.trans ((Opens.map f).map (homOfLE j)).le) t' t x
  /-- The pairing is a map of complexes. -/
  app_d (q q' : ℤ) {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (t' t : T.carrier.obj (op U)) (x : (J.X q).val.obj (op V)) :
    (I.d q q').val.app (op U) (app q h t' t x) =
      app q' h t' t ((J.d q q').val.app (op V) x)

namespace TensorPairing

variable {T : RelativeBimodule f S.obj R.obj} {φ ψ : R ⟶ E} {φ' ψ' : S ⟶ E'}
  {J : CochainComplex (SheafOfModules.{u} E) ℤ} {I : CochainComplex (SheafOfModules.{u} E') ℤ}
  (b : T.TensorPairing φ ψ φ' ψ' J I)

section Value

variable {q : ℤ} {U : Opens X} {V : Opens Y}

theorem inter_le (h : U ≤ (Opens.map f).obj V) {V' : Opens Y} (W : Inside f V') :
    U ⊓ W.1 ≤ (Opens.map f).obj (V ⊓ V') :=
  fun _ hx => ⟨h hx.1, W.2 hx.2⟩

variable {M M' : SheafOfModules.{u} R}

/-- The value of the pairing against a section on the intersection with an open. -/
def interValue (h : U ≤ (Opens.map f).obj V) (t : T.carrier.obj (op U)) {V' : Opens Y}
    (W : Inside f V') :
    T.carrier.obj (op W.1) →+ (J.X q).val.obj (op (V ⊓ V')) →+ (I.X q).val.obj (op (U ⊓ W.1)) :=
  ((b.app q (inter_le h W)).flip (T.res (homOfLE inf_le_left) t)).comp
    (T.res (homOfLE inf_le_right))

theorem interValue_apply (h : U ≤ (Opens.map f).obj V) (t : T.carrier.obj (op U)) {V' : Opens Y}
    (W : Inside f V') (t' : T.carrier.obj (op W.1)) (x : (J.X q).val.obj (op (V ⊓ V'))) :
    b.interValue h t W t' x = b.app q (inter_le h W) (T.res (homOfLE inf_le_right) t')
      (T.res (homOfLE inf_le_left) t) x :=
  rfl

theorem interValue_smul (h : U ≤ (Opens.map f).obj V) (t : T.carrier.obj (op U)) {V' : Opens Y}
    (W : Inside f V') (s : S.obj.obj (op W.1)) (t' : T.carrier.obj (op W.1))
    (x : (J.X q).val.obj (op (V ⊓ V'))) :
    b.interValue h t W (s • t') x =
      φ'.hom.app (op (U ⊓ W.1)) (S.obj.map (homOfLE (inf_le_right : U ⊓ W.1 ≤ W.1)).op s) •
        b.interValue h t W t' x := by
  rw [interValue_apply, interValue_apply, T.res_smul]
  exact b.app_smul_left q (inter_le h W) _ _ _ _

theorem interValue_res (h : U ≤ (Opens.map f).obj V) (t : T.carrier.obj (op U)) {V' : Opens Y}
    (W W' : Inside f V') (i : W'.1 ⟶ W.1) (t' : T.carrier.obj (op W.1))
    (x : (J.X q).val.obj (op (V ⊓ V'))) :
    b.interValue h t W' (T.res i t') x =
      restrictSection (I.X q) (inf_le_inf_left U i.le) (b.interValue h t W t' x) := by
  rw [interValue_apply, interValue_apply,
    b.app_res q (homOfLE (inf_le_inf_left U i.le)) (inter_le h W), ← T.res_comp, ← T.res_comp,
    ← T.res_comp]
  rfl

theorem interValue_add (h : U ≤ (Opens.map f).obj V) (t t₁ : T.carrier.obj (op U))
    {V' : Opens Y} (W : Inside f V') (t' : T.carrier.obj (op W.1))
    (x : (J.X q).val.obj (op (V ⊓ V'))) :
    b.interValue h (t + t₁) W t' x = b.interValue h t W t' x + b.interValue h t₁ W t' x := by
  simp only [interValue_apply, map_add, AddMonoidHom.add_apply]

/-- The value of the adjunct on an open inside that of the section. -/
def pairMap (h : U ≤ (Opens.map f).obj V) (g : M ⟶ (target φ J V).X q)
    (t : T.carrier.obj (op U)) {V' : Opens Y} (m : M.val.obj (op V')) (W : Inside f V') :
    T.carrier.obj (op W.1) →ₗ[S.obj.obj (op W.1)] ((target φ' I U).X q).val.obj (op W.1) where
  toFun t' := (b.interValue h t W t' (g.val.app (op V') m) : (I.X q).val.obj (op (U ⊓ W.1)))
  map_add' a a' := DFunLike.congr_fun (map_add (b.interValue h t W) a a') (g.val.app (op V') m)
  map_smul' s t' := b.interValue_smul h t W s t' _

/-- The adjunct at a section. -/
def pairValue (h : U ≤ (Opens.map f).obj V) (g : M ⟶ (target φ J V).X q)
    (t : T.carrier.obj (op U)) {V' : Opens Y} (m : M.val.obj (op V')) :
    T.homSections ((target φ' I U).X q).val V' :=
  ⟨b.pairMap h g t m, fun W W' i t' => b.interValue_res h t W W' i t' _⟩

/-- The adjunct. -/
def pairCurry (h : U ≤ (Opens.map f).obj V) (g : M ⟶ (target φ J V).X q)
    (t : T.carrier.obj (op U)) : M ⟶ T.sheafHom.obj ((target φ' I U).X q) :=
  ⟨PresheafOfModules.homMk
    { app := fun V' => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun m : M.val.obj (op V'.unop) => b.pairValue h g t m) fun m m' =>
          T.homSections_ext fun W t' => (congrArg (fun x => b.app q (inter_le h W)
            (T.res (homOfLE inf_le_right) t') (T.res (homOfLE inf_le_left) t) x)
              ((g.val.app (op V'.unop)).hom.map_add m m')).trans (map_add _ _ _))
      naturality := fun _ V'' j => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
        T.homSections_ext fun W t' => by
          refine (congrArg (fun x => b.app q (inter_le h W) (T.res (homOfLE inf_le_right) t')
            (T.res (homOfLE inf_le_left) t) x)
              (PresheafOfModules.naturality_apply g.val j m)).trans ?_
          exact b.app_map q (inf_le_inf_left V j.unop.le) (inter_le h W) _ _ _) }
    fun V' r m => T.homSections_ext fun W t' => by
      refine (congrArg (fun x => b.app q (inter_le h W) (T.res (homOfLE inf_le_right) t')
        (T.res (homOfLE inf_le_left) t) x) ((g.val.app (op V'.unop)).hom.map_smul r m)).trans ?_
      refine (b.app_act_left q (inter_le h W) _ _ _ _).symm.trans ?_
      refine congrArg (fun a => b.app q (inter_le h W) a (T.res (homOfLE inf_le_left) t)
        (g.val.app (op V'.unop) m)) ?_
      exact (T.act_map_right (homOfLE (inf_le_right : V ⊓ V'.unop ≤ V'.unop)) (inter_le h W) r
        _).trans (T.res_act (homOfLE inf_le_right) W.2 r t').symm⟩

theorem pairCurry_add_left (h : U ≤ (Opens.map f).obj V) (g g' : M ⟶ (target φ J V).X q)
    (t : T.carrier.obj (op U)) :
    b.pairCurry h (g + g') t = b.pairCurry h g t + b.pairCurry h g' t :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext
    (LinearMap.ext fun _ => T.homSections_ext fun W t' => (b.interValue h t W t').map_add _ _))

/-- The pairing against a section, as a map out of the tensor product. -/
def pairHom (h : U ≤ (Opens.map f).obj V) (g : M ⟶ (target φ J V).X q)
    (t : T.carrier.obj (op U)) : T.sheafTensorOnSheaves.obj M ⟶ (target φ' I U).X q :=
  T.sheafUncurry (b.pairCurry h g t)

theorem pairHom_eq (h : U ≤ (Opens.map f).obj V) (g : M ⟶ (target φ J V).X q)
    (t : T.carrier.obj (op U)) : b.pairHom h g t = T.sheafUncurry (b.pairCurry h g t) :=
  rfl

theorem pairHom_precomp (h : U ≤ (Opens.map f).obj V) (e : M' ⟶ M)
    (g : M ⟶ (target φ J V).X q) (t : T.carrier.obj (op U)) :
    b.pairHom h (e ≫ g) t = T.sheafTensorOnSheaves.map e ≫ b.pairHom h g t :=
  (T.sheafUncurry_comp_left e (b.pairCurry h g t)).trans
    (congrArg (T.sheafTensorOnSheaves.map e ≫ ·) (b.pairHom_eq h g t).symm)

theorem pairHom_add_left (h : U ≤ (Opens.map f).obj V) (g g' : M ⟶ (target φ J V).X q)
    (t : T.carrier.obj (op U)) :
    b.pairHom h (g + g') t = b.pairHom h g t + b.pairHom h g' t := by
  rw [pairHom_eq, pairHom_eq, pairHom_eq, pairCurry_add_left, sheafUncurry_add]

theorem pairHom_d (h : U ≤ (Opens.map f).obj V) (q' : ℤ) (g : M ⟶ (target φ J V).X q)
    (t : T.carrier.obj (op U)) :
    b.pairHom h g t ≫ (target φ' I U).d q q' = b.pairHom h (g ≫ (target φ J V).d q q') t := by
  rw [pairHom_eq, pairHom_eq, ← sheafUncurry_comp_right]
  refine congrArg T.sheafUncurry (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => T.homSections_ext fun W _ => ?_)))
  exact b.app_d q q' (inter_le h W) _ _ _

theorem pairHom_add_right (h : U ≤ (Opens.map f).obj V) (g : M ⟶ (target φ J V).X q)
    (t t₁ : T.carrier.obj (op U)) :
    b.pairHom h g (t + t₁) = b.pairHom h g t + b.pairHom h g t₁ := by
  have e : b.pairCurry h g (t + t₁) = b.pairCurry h g t + b.pairCurry h g t₁ :=
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V' => ModuleCat.hom_ext
      (LinearMap.ext fun m => T.homSections_ext fun W t' =>
        b.interValue_add h t t₁ W t' (g.val.app V' m)))
  rw [pairHom_eq, pairHom_eq, pairHom_eq, e, sheafUncurry_add]

theorem pairHom_res (h : U ≤ (Opens.map f).obj V) {U' : Opens X} (i : U' ⟶ U)
    (g : M ⟶ (target φ J V).X q) (t : T.carrier.obj (op U)) :
    b.pairHom (i.le.trans h) g (T.res i t) =
      b.pairHom h g t ≫ (targetRestrict φ' I i.le).f q := by
  rw [pairHom_eq, pairHom_eq, ← sheafUncurry_comp_right]
  refine congrArg T.sheafUncurry (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V' =>
    ModuleCat.hom_ext (LinearMap.ext fun m => T.homSections_ext fun W t' => ?_)))
  refine Eq.trans ?_ (b.app_res q (homOfLE (inf_le_inf_right W.1 i.le)) (inter_le h W) _ _
    (g.val.app (op V'.unop) m : (J.X q).val.obj (op (V ⊓ V'.unop)))).symm
  rw [← T.res_comp, ← T.res_comp]
  exact congrArg (fun a => b.app q (inter_le (i.le.trans h) W) (T.res (homOfLE inf_le_right) t')
    a (g.val.app V' m)) (T.res_comp i (homOfLE inf_le_left) t).symm

theorem pairHom_map {V' : Opens Y} (j : V' ≤ V) (h : U ≤ (Opens.map f).obj V')
    (g : M ⟶ (target φ J V).X q) (t : T.carrier.obj (op U)) :
    b.pairHom h (g ≫ (targetRestrict φ J j).f q) t =
      b.pairHom (h.trans ((Opens.map f).map (homOfLE j)).le) g t := by
  refine congrArg T.sheafUncurry
    (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V'' => ModuleCat.hom_ext
      (LinearMap.ext fun m => T.homSections_ext fun W t' => ?_)))
  exact b.app_map q (inf_le_inf_right V''.unop j) (inter_le h W) _ _ _

variable (hcomm : ∀ W r s, φ.hom.app W r * ψ.hom.app W s = ψ.hom.app W s * φ.hom.app W r)
  (hcomm' : ∀ W r s, φ'.hom.app W r * ψ'.hom.app W s = ψ'.hom.app W s * φ'.hom.app W r)

theorem pairHom_smul_right (h : U ≤ (Opens.map f).obj V) (s : S.obj.obj (op U))
    (g : M ⟶ (target φ J V).X q) (t : T.carrier.obj (op U)) :
    b.pairHom h g (s • t) = b.pairHom h g t ≫ (targetAction hcomm' I U s).f q := by
  rw [pairHom_eq, pairHom_eq, ← sheafUncurry_comp_right]
  refine congrArg T.sheafUncurry (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V' =>
    ModuleCat.hom_ext (LinearMap.ext fun m => T.homSections_ext fun W t' => ?_)))
  exact (congrArg (fun a => b.app q (inter_le h W) (T.res (homOfLE inf_le_right) t') a
    (g.val.app V' m)) (T.res_smul (homOfLE inf_le_left) s t)).trans
      (b.app_smul_right q (inter_le h W) _ _ _ _)

theorem pairHom_act_right (h : U ≤ (Opens.map f).obj V) (r : R.obj.obj (op V))
    (g : M ⟶ (target φ J V).X q) (t : T.carrier.obj (op U)) :
    b.pairHom h g (T.act h (MulOpposite.op r) t) =
      b.pairHom h (g ≫ (targetAction hcomm J V r).f q) t := by
  refine congrArg T.sheafUncurry
    (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V' => ModuleCat.hom_ext
      (LinearMap.ext fun m => T.homSections_ext fun W t' => ?_)))
  refine Eq.trans ?_ (b.app_act_right q (inter_le h W) _ _ _ _)
  refine congrArg (fun a => b.app q (inter_le h W) (T.res (homOfLE inf_le_right) t') a
    (g.val.app V' m)) ?_
  exact (T.res_act (homOfLE inf_le_left) h r t).trans
    (T.act_map_right (homOfLE (inf_le_left : V ⊓ V'.unop ≤ V)) (inter_le h W) r _).symm

end Value

section Complexes

variable (hcomm : ∀ W r s, φ.hom.app W r * ψ.hom.app W s = ψ.hom.app W s * φ.hom.app W r)
  (hcomm' : ∀ W r s, φ'.hom.app W r * ψ'.hom.app W s = ψ'.hom.app W s * φ'.hom.app W r)
  {K L : CochainComplex (SheafOfModules.{u} R) ℤ}

/-- The pairing against a section, as a map from maps out of `M` to maps out of `T ⊗ M`. -/
def pairHomAdd {q : ℤ} {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    {M : SheafOfModules.{u} R} (t : T.carrier.obj (op U)) :
    (M ⟶ (target φ J V).X q) →+ (T.sheafTensorOnSheaves.obj M ⟶ (target φ' I U).X q) :=
  AddMonoidHom.mk' (fun g => b.pairHom h g t) fun g g' => b.pairHom_add_left h g g' t

/-- A section of `T` and a cochain into `J` give a cochain into `I`. -/
def pairCochain {n : ℤ} {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (z : Sections J K n φ V) (t : T.carrier.obj (op U)) :
    Sections I ((onComplexes T.sheafTensorOnSheaves).obj K) n φ' U :=
  HomComplex.Cochain.mk fun p q hpq => b.pairHom h (z.v p q hpq) t

theorem pairCochain_v {n : ℤ} {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (z : Sections J K n φ V) (t : T.carrier.obj (op U)) (p q : ℤ) (hpq : p + n = q) :
    (b.pairCochain h z t).v p q hpq = b.pairHom h (z.v p q hpq) t :=
  HomComplex.Cochain.mk_v _ p q hpq

theorem pairCochain_add {n : ℤ} {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (z z' : Sections J K n φ V) (t : T.carrier.obj (op U)) :
    b.pairCochain h (z + z') t = b.pairCochain h z t + b.pairCochain h z' t :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [HomComplex.Cochain.add_v, pairCochain_v, pairCochain_v, pairCochain_v,
      HomComplex.Cochain.add_v]
    exact b.pairHom_add_left h _ _ t

theorem δ_pairCochain (n m : ℤ) (hnm : n + 1 = m) {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) (z : Sections J K n φ V) (t : T.carrier.obj (op U)) :
    HomComplex.δ n m (b.pairCochain h z t) = b.pairCochain h (HomComplex.δ n m z) t :=
  HomComplex.Cochain.ext _ _ fun p q' hpq => by
    rw [pairCochain_v, HomComplex.δ_v n m hnm _ p q' hpq (p + n) (p + 1) (by omega) rfl,
      HomComplex.δ_v n m hnm _ p q' hpq (p + n) (p + 1) (by omega) rfl, pairCochain_v,
      pairCochain_v]
    refine Eq.trans ?_ (map_add (b.pairHomAdd h t) _ _).symm
    refine congrArg₂ (· + ·) (b.pairHom_d h q' _ t) ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    exact congrArg _ (b.pairHom_precomp h _ _ t).symm

theorem pairCochain_precomp {n : ℤ} {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) (g : L ⟶ K) (z : Sections J K n φ V)
    (t : T.carrier.obj (op U)) :
    b.pairCochain h ((HomComplex.Cochain.ofHom g).comp z (zero_add n)) t =
      (HomComplex.Cochain.ofHom ((onComplexes T.sheafTensorOnSheaves).map g)).comp
        (b.pairCochain h z t) (zero_add n) :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [pairCochain_v, HomComplex.Cochain.zero_cochain_comp_v,
      HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
      HomComplex.Cochain.ofHom_v, pairCochain_v]
    exact b.pairHom_precomp h _ _ t

/-- A cochain into `J` as a linear map from the sections of `T` to cochains into `I`. -/
def cochainMap {n : ℤ} {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (z : Sections J K n φ V) :
    T.carrier.obj (op U) →ₗ[S.obj.obj (op U)]
      (cochainSheaf hcomm' I ((onComplexes T.sheafTensorOnSheaves).obj K) n).val.obj
        (op U) where
  toFun t := b.pairCochain h z t
  map_add' t t₁ := HomComplex.Cochain.ext _ _ fun p q hpq => by
    refine Eq.trans ?_ (HomComplex.Cochain.add_v (b.pairCochain h z t)
      (b.pairCochain h z t₁) p q hpq).symm
    rw [pairCochain_v, pairCochain_v, pairCochain_v]
    exact b.pairHom_add_right h _ t t₁
  map_smul' s t := HomComplex.Cochain.ext _ _ fun p q hpq => by
    refine Eq.trans ?_ (HomComplex.Cochain.comp_zero_cochain_v (b.pairCochain h z t) _ p q hpq).symm
    rw [pairCochain_v, HomComplex.Cochain.ofHom_v, pairCochain_v]
    exact b.pairHom_smul_right hcomm' h s _ t

set_option maxHeartbeats 400000 in
-- the cochains are found by unfolding the complex of maps
theorem cochainMap_apply {n : ℤ} {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (z : Sections J K n φ V) (t : T.carrier.obj (op U)) :
    b.cochainMap hcomm' h z t = b.pairCochain h z t :=
  rfl

theorem pairCochain_res {n : ℤ} {U U' : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (i : U' ⟶ U) (z : Sections J K n φ V) (t : T.carrier.obj (op U)) :
    b.pairCochain (i.le.trans h) z (T.res i t) =
      restrictCochain I _ n i.le (b.pairCochain h z t) :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [pairCochain_v, restrictCochain_v, pairCochain_v]
    exact b.pairHom_res h i _ t

theorem pairCochain_restrict {n : ℤ} {U : Opens X} {V V' : Opens Y} (j : V' ≤ V)
    (h : U ≤ (Opens.map f).obj V') (z : Sections J K n φ V) (t : T.carrier.obj (op U)) :
    b.pairCochain h (restrictCochain J K n j z) t =
      b.pairCochain (h.trans ((Opens.map f).map (homOfLE j)).le) z t :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [pairCochain_v, restrictCochain_v, pairCochain_v]
    exact b.pairHom_map j h _ t

theorem pairCochain_act {n : ℤ} {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (r : R.obj.obj (op V)) (z : Sections J K n φ V) (t : T.carrier.obj (op U)) :
    b.pairCochain h (z.comp (HomComplex.Cochain.ofHom (targetAction hcomm J V r)) (add_zero n)) t =
      b.pairCochain h z (T.act h (MulOpposite.op r) t) :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [pairCochain_v, pairCochain_v, HomComplex.Cochain.comp_zero_cochain_v,
      HomComplex.Cochain.ofHom_v]
    exact (b.pairHom_act_right hcomm h r _ t).symm

/-- A cochain into `J` as a family of maps out of `T`. -/
def cochainValue {n : ℤ} {V : Opens Y} (z : Sections J K n φ V) :
    T.homSections (cochainSheaf hcomm' I
      ((onComplexes T.sheafTensorOnSheaves).obj K) n).val V :=
  ⟨fun U => b.cochainMap hcomm' U.2 z, fun U U' i t => by
    change b.cochainMap hcomm' U'.2 z (T.res i t) = _
    rw [cochainMap_apply, b.pairCochain_res U.2 i z t]
    rfl⟩

set_option maxHeartbeats 400000 in
-- the cochains are found by unfolding the complex of maps
theorem cochainValue_apply {n : ℤ} {V : Opens Y} (z : Sections J K n φ V) (U : Inside f V)
    (t : T.carrier.obj (op U.1)) :
    (b.cochainValue hcomm' z).1 U t = b.pairCochain U.2 z t :=
  rfl

theorem cochainValue_add {n : ℤ} {V : Opens Y} (z z' : Sections J K n φ V) :
    b.cochainValue hcomm' (z + z') = b.cochainValue hcomm' z + b.cochainValue hcomm' z' :=
  T.homSections_ext fun U t => by
    rw [cochainValue_apply, pairCochain_add, AddSubgroup.coe_add, Pi.add_apply,
      LinearMap.add_apply, cochainValue_apply, cochainValue_apply]
    generalize b.pairCochain U.2 z t = a
    generalize b.pairCochain U.2 z' t = a'
    rfl

theorem cochainValue_restrict {n : ℤ} {V V' : Opens Y} (j : V' ⟶ V) (z : Sections J K n φ V) :
    b.cochainValue hcomm' (restrictCochain J K n j.le z) =
      T.homRestrict _ j (b.cochainValue hcomm' z) :=
  T.homSections_ext fun U t => by
    rw [cochainValue_apply, pairCochain_restrict]
    exact (b.cochainValue_apply hcomm' z ⟨U.1, U.2.trans ((Opens.map f).map j).le⟩ t).symm

theorem cochainValue_smul {n : ℤ} {V : Opens Y} (r : R.obj.obj (op V))
    (z : Sections J K n φ V) :
    b.cochainValue hcomm'
        (z.comp (HomComplex.Cochain.ofHom (targetAction hcomm J V r)) (add_zero n)) =
      r • b.cochainValue hcomm' z :=
  T.homSections_ext fun U t => by
    rw [cochainValue_apply, pairCochain_act, RelativeBimodule.smul_apply]
    exact (b.cochainValue_apply hcomm' z U (T.act U.2 (MulOpposite.op r) t)).symm

/-- A cochain into `J` as a family of maps out of `T`, for all cochains. -/
def cochainCurry (K : CochainComplex (SheafOfModules.{u} R) ℤ) (n : ℤ) :
    cochainSheaf hcomm J K n ⟶ T.sheafHom.obj
      (cochainSheaf hcomm' I ((onComplexes T.sheafTensorOnSheaves).obj K) n) :=
  ⟨PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun z : Sections J K n φ V.unop => b.cochainValue hcomm' z)
        (b.cochainValue_add hcomm'))
      naturality := fun _ _ j => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        (b.cochainValue_restrict hcomm' j.unop)) }
    fun _ r z => b.cochainValue_smul hcomm hcomm' r z⟩

/-- The adjunct of the map of complexes, in one degree. -/
def tensorDualCurry (K : CochainComplex (SheafOfModules.{u} R) ℤ) (n : ℤ) :
    ((functor hcomm J).obj (op K)).X n ⟶ T.sheafHom.obj
      (((functor hcomm' I).obj (op ((onComplexes T.sheafTensorOnSheaves).obj K))).X n) :=
  b.cochainCurry hcomm hcomm' K n

theorem tensorDualCurry_comp_d (K : CochainComplex (SheafOfModules.{u} R) ℤ) (n m : ℤ)
    (hnm : n + 1 = m) :
    b.tensorDualCurry hcomm hcomm' K n ≫ T.sheafHom.map
        (((functor hcomm' I).obj (op ((onComplexes T.sheafTensorOnSheaves).obj K))).d n m) =
      ((functor hcomm J).obj (op K)).d n m ≫ b.tensorDualCurry hcomm hcomm' K m :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections J K n φ V.unop => T.homSections_ext fun U t =>
      ((congrArg (HomComplex.δ n m) (b.cochainValue_apply hcomm' z U t)).trans
        (b.δ_pairCochain n m hnm U.2 z t)).trans
          (b.cochainValue_apply hcomm' (HomComplex.δ n m z) U t).symm))

/-- The adjuncts are natural. -/
theorem tensorDualCurry_naturality (g : L ⟶ K) (n : ℤ) :
    ((functor hcomm J).map g.op).f n ≫ b.tensorDualCurry hcomm hcomm' L n =
      b.tensorDualCurry hcomm hcomm' K n ≫ T.sheafHom.map
        (((functor hcomm' I).map ((onComplexes T.sheafTensorOnSheaves).map g).op).f n) :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections J K n φ V.unop => T.homSections_ext fun U t =>
      ((b.cochainValue_apply hcomm' ((HomComplex.Cochain.ofHom g).comp z (zero_add n))
        U t).trans (b.pairCochain_precomp U.2 g z t)).trans
        (congrArg (fun a => (HomComplex.Cochain.ofHom
          ((onComplexes T.sheafTensorOnSheaves).map g)).comp a
            (zero_add n)) (b.cochainValue_apply hcomm' z U t).symm)))

/-- **The tensor product of a complex of homomorphisms maps to the complex of homomorphisms out
of the tensor product**, naturally. -/
def tensorDual : functor hcomm J ⋙ onComplexes T.sheafTensorOnSheaves ⟶
    (onComplexes T.sheafTensorOnSheaves).op ⋙ functor hcomm' I :=
  dualAdjunct T.sheafTensorHomAdjunction (functor hcomm J) (functor hcomm' I)
    (b.tensorDualCurry hcomm hcomm') (b.tensorDualCurry_comp_d hcomm hcomm')
    fun _ _ => b.tensorDualCurry_naturality hcomm hcomm'

end Complexes

end TensorPairing

end SatakePackage.ClassicalLanglands.RelativeBimodule
