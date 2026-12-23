import Canon.AlgebraicTopology.Spectrum.SModule.Algebra
import Mathlib.Analysis.InnerProductSpace.PiL2

open CategoryTheory CategoryTheory.Limits CoordinateFree Opposite

open scoped Classical

noncomputable section

namespace Canon.Models.BasedSetSmash

/-- The zero inner-product space `ℝ⁰`. -/
abbrev R0 : Type := EuclideanSpace ℝ (Fin 0)

/-- `univ` in `ℝ⁰`: its one member is `0`. -/
abbrev univR0 : IndexingSet R0 := IndexingSet.univ

/-- `ℝ⁰` has one point. -/
scoped instance : Subsingleton R0 := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

/-- Any two subspaces of `ℝ⁰` agree. -/
theorem submodule_R0_eq (A B : Submodule ℝ R0) : A = B := by
  rw [(Submodule.eq_bot_of_subsingleton : A = ⊥), (Submodule.eq_bot_of_subsingleton : B = ⊥)]

/-- `univ` in `ℝ⁰` has one member. -/
scoped instance : Subsingleton univR0 := ⟨fun V W => Subtype.ext (submodule_R0_eq _ _)⟩

/-- The one-point compactification of a subspace of `ℝ⁰` is discrete. -/
scoped instance (V W : univR0) : DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- A subspace of `ℝ⁰` has one point. -/
scoped instance (V W : univR0) : Subsingleton ↥(W.1 ⊓ V.1ᗮ) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim (a : R0) b)⟩

/-- Over `univ` in `ℝ⁰` every prespectrum is a spectrum. -/
theorem isSpectrum_R0 (X : Prespectrum.{0, 0} univR0) : Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ
      ContinuousMap.BasedMap (OnePoint.infty : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- The member `0` of `univ` in `ℝ⁰`. -/
def V0 : univR0 := ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ R0) from inferInstance⟩

/-- Maps of spectra over `ℝ⁰` agree once their levels agree pointwise. -/
theorem specHom_ext {X Y : Spectrum.{0, 0} univR0} {f g : X ⟶ Y}
    (h : ∀ V x, f.hom.map V x = g.hom.map V x) : f = g :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext (h V)))

/-- `X` with every level made indiscrete. -/
def indPre (X : Prespectrum.{0, 0} univR0) : Prespectrum.{0, 0} univR0 where
  space := X.space
  topologicalSpace _ := ⊤
  base := X.base
  structureMap V W h := @ContinuousMap.mk _ _ (@instTopologicalSpaceProd _ _ ⊤ _) ⊤
    (fun p => X.structureMap V W h p) continuous_top
  structureMap_base V W h a := X.structureMap_base V W h a
  structureMap_infty V W h x := X.structureMap_infty V W h x
  structureMap_self V x := X.structureMap_self V x
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b

/-- The spectrum `X` with indiscrete levels. -/
def indSpec (X : Spectrum.{0, 0} univR0) : Spectrum.{0, 0} univR0 :=
  ⟨indPre X.obj, isSpectrum_R0 _⟩

/-- A map of spectra is a map of the indiscrete ones. -/
def indMap {X Y : Spectrum.{0, 0} univR0} (f : X ⟶ Y) : indSpec X ⟶ indSpec Y :=
  ObjectProperty.homMk
    { map := fun V => ⟨f.hom.map V, continuous_top⟩
      map_base := f.hom.map_base
      map_structureMap := fun V W h p => f.hom.map_structureMap V W h p }

/-- The identity of `X`, into the indiscrete `X`. -/
def indUnit (X : Spectrum.{0, 0} univR0) : X ⟶ indSpec X :=
  ObjectProperty.homMk
    { map := fun V => ⟨id, continuous_top⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }

/-- The identity of the doubly indiscrete `X`, into the indiscrete `X`. -/
def indJoin (X : Spectrum.{0, 0} univR0) : indSpec (indSpec X) ⟶ indSpec X :=
  ObjectProperty.homMk
    { map := fun V => ⟨id, continuous_top⟩
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }

/-- The idempotent monad `𝕃X = X` with indiscrete levels: its algebras are the based sets. -/
def indMonad : Monad (Spectrum.{0, 0} univR0) where
  obj := indSpec
  map := indMap
  map_id _ := specHom_ext fun _ _ => rfl
  map_comp _ _ := specHom_ext fun _ _ => rfl
  η := { app := indUnit, naturality := fun _ _ _ => specHom_ext fun _ _ => rfl }
  μ := { app := indJoin, naturality := fun _ _ _ => specHom_ext fun _ _ => rfl }
  assoc _ := specHom_ext fun _ _ => rfl
  left_unit _ := specHom_ext fun _ _ => rfl
  right_unit _ := specHom_ext fun _ _ => rfl

/-- The `𝕃`-spectra. -/
abbrev Alg : Type 1 := indMonad.Algebra

/-- The based set of an `𝕃`-spectrum: its level at `0`. -/
abbrev car (M : Alg) : Type := M.A.obj.space V0

/-- The base point. -/
abbrev pt (M : Alg) : car M := M.A.obj.base V0

/-- The based function of a map of `𝕃`-spectra. -/
def fn {M N : Alg} (f : M ⟶ N) : car M → car N := f.f.hom.map V0

/-- The based function of an identity is the identity. -/
@[simp] theorem fn_id (M : Alg) (x : car M) : fn (𝟙 M) x = x := rfl

/-- The based function of a composite is the composite. -/
@[simp] theorem fn_comp {M N P : Alg} (f : M ⟶ N) (g : N ⟶ P) (x : car M) :
    fn (f ≫ g) x = fn g (fn f x) := rfl

/-- A map of `𝕃`-spectra takes the base point to the base point. -/
@[simp] theorem fn_base {M N : Alg} (f : M ⟶ N) : fn f (pt M) = pt N := f.f.hom.map_base V0

/-- The structure map of an algebra is the identity. -/
theorem a_apply (M : Alg) (V : univR0) (x : M.A.obj.space V) : M.a.hom.map V x = x :=
  congrArg (fun f : M.A ⟶ M.A => f.hom.map V x) M.unit

/-- The levels of an `𝕃`-spectrum are indiscrete: every function into one is continuous. -/
theorem continuous_into (M : Alg) (V : univR0) {Y : Type} {t : TopologicalSpace Y}
    (g : Y → M.A.obj.space V) : Continuous g := by
  have hg : @Continuous Y (M.A.obj.space V) _ ⊤ g := continuous_top
  have : Continuous fun y => M.a.hom.map V (g y) := (M.a.hom.map V).continuous.comp hg
  simpa only [a_apply] using this

/-- Maps of `𝕃`-spectra agree once their based functions agree. -/
theorem hom_ext' {M N : Alg} {f g : M ⟶ N} (h : ∀ x, fn f x = fn g x) : f = g := by
  refine Monad.Algebra.Hom.ext (specHom_ext fun V x => ?_)
  obtain rfl : V = V0 := Subsingleton.elim _ _
  exact h x

/-- Transport from level `V` to level `0`. -/
def tr (M : Alg) (V : univR0) (x : M.A.obj.space V) : car M :=
  cast (congrArg M.A.obj.space (Subsingleton.elim V V0)) x

/-- Transport from level `0` to level `V`. -/
def tr' (M : Alg) (V : univR0) (x : car M) : M.A.obj.space V :=
  cast (congrArg M.A.obj.space (Subsingleton.elim V0 V)) x

/-- The constant prespectrum of a set, with indiscrete levels. -/
abbrev cPre (Z : Type) (z : Z) : Prespectrum.{0, 0} univR0 where
  space _ := Z
  topologicalSpace _ := ⊤
  base _ := z
  structureMap _ _ _ := @ContinuousMap.mk _ _ (@instTopologicalSpaceProd _ _ ⊤ _) ⊤
    (fun p => p.2.elim z fun _ => p.1) continuous_top
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The `𝕃`-spectrum of a based set `(Z, z)`. -/
abbrev mkAlg (Z : Type) (z : Z) : Alg where
  A := ⟨cPre Z z, isSpectrum_R0 _⟩
  a := ObjectProperty.homMk
    { map := fun _ => @ContinuousMap.mk Z Z ⊤ ⊤ id continuous_top
      map_base := fun _ => rfl
      map_structureMap := fun _ _ _ _ => rfl }
  unit := specHom_ext fun _ _ => rfl
  assoc := specHom_ext fun _ _ => rfl

/-- The map `M → (Z, z)` of a based function. -/
def toMk (M : Alg) {Z : Type} {z : Z} (φ : car M → Z) (hφ : φ (pt M) = z) :
    M ⟶ mkAlg Z z where
  f := ObjectProperty.homMk
    { map := fun V => @ContinuousMap.mk _ _ (M.A.obj.topologicalSpace V)
        ((mkAlg Z z).A.obj.topologicalSpace V) (fun x => φ (tr M V x)) continuous_top
      map_base := fun V => by
        obtain rfl : V = V0 := Subsingleton.elim _ _
        exact hφ
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        obtain rfl : V = V0 := Subsingleton.elim _ _
        obtain rfl : W = V0 := Subsingleton.elim _ _
        induction a using OnePoint.rec with
        | infty => exact (congrArg φ (M.A.obj.structureMap_infty _ _ _ x)).trans hφ
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact congrArg φ (M.A.obj.structureMap_self _ x) }
  h := specHom_ext fun V x => congrArg (fun y => φ (tr M V y)) (a_apply M V x).symm

/-- The map `(Z, z) → M` of a based function. -/
def ofMk (M : Alg) {Z : Type} {z : Z} (ψ : Z → car M) (hψ : ψ z = pt M) :
    mkAlg Z z ⟶ M where
  f := ObjectProperty.homMk
    { map := fun V => @ContinuousMap.mk _ _ ((mkAlg Z z).A.obj.topologicalSpace V)
        (M.A.obj.topologicalSpace V) (fun y => tr' M V (ψ y)) (continuous_into M V _)
      map_base := fun V => by
        obtain rfl : V = V0 := Subsingleton.elim _ _
        exact hψ
      map_structureMap := fun V W h p => by
        obtain ⟨y, a⟩ := p
        obtain rfl : V = V0 := Subsingleton.elim _ _
        obtain rfl : W = V0 := Subsingleton.elim _ _
        induction a using OnePoint.rec with
        | infty => exact hψ.trans (M.A.obj.structureMap_infty _ _ _ _).symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact (M.A.obj.structureMap_self _ _).symm }
  h := specHom_ext fun V y => by
    change M.a.hom.map V (tr' M V (ψ y)) = tr' M V (ψ y)
    rw [a_apply]

/-- The based function of `toMk M φ` is `φ`. -/
@[simp] theorem fn_toMk (M : Alg) {Z : Type} {z : Z} (φ : car M → Z) (hφ : φ (pt M) = z)
    (x : car M) : fn (toMk M φ hφ) x = φ x := rfl

/-- The based function of `ofMk M ψ` is `ψ`. -/
@[simp] theorem fn_ofMk (M : Alg) {Z : Type} {z : Z} (ψ : Z → car M) (hψ : ψ z = pt M)
    (y : Z) : fn (ofMk M ψ hψ) y = ψ y := rfl

/-- An isomorphism of based sets is one of `𝕃`-spectra. -/
def isoMk {Z Z' : Type} {z : Z} {z' : Z'} (e : Z ≃ Z') (he : e z = z') :
    mkAlg Z z ≅ mkAlg Z' z' where
  hom := toMk _ e he
  inv := toMk _ e.symm (by subst he; exact e.symm_apply_apply z)
  hom_inv_id := hom_ext' fun x => e.symm_apply_apply x
  inv_hom_id := hom_ext' fun x => e.apply_symm_apply x

/-- The non-base points of an `𝕃`-spectrum. -/
abbrev Pt (M : Alg) : Type := {m : car M // m ≠ pt M}

/-- A based function on non-base points (`none` for the base point). -/
def fo {M N : Alg} (f : M ⟶ N) (m : Pt M) : Option (Pt N) :=
  if h : fn f m.1 = pt N then none else some ⟨fn f m.1, h⟩

/-- The identity keeps every non-base point. -/
@[simp] theorem fo_id (M : Alg) (m : Pt M) : fo (𝟙 M) m = some m := by
  simp [fo, m.2]

/-- `fo` of a composite is the composite of `fo`s, in the `Option` monad. -/
@[simp] theorem fo_comp {M N P : Alg} (f : M ⟶ N) (g : N ⟶ P) (m : Pt M) :
    fo (f ≫ g) m = (fo f m).bind (fo g) := by
  unfold fo
  by_cases h : fn f m.1 = pt N
  · simp [h]
  · rw [dif_neg h, Option.bind_some]
    rfl

/-- The non-base point, or the base point. -/
def toCar {M : Alg} : Option (Pt M) → car M
  | none => pt M
  | some m => m.1

/-- A point, as a non-base point or `none`. -/
def ofCar {M : Alg} (m : car M) : Option (Pt M) :=
  if h : m = pt M then none else some ⟨m, h⟩

/-- `none` stands for the base point. -/
@[simp] theorem toCar_none (M : Alg) : toCar (none : Option (Pt M)) = pt M := rfl
/-- `some m` stands for the point `m`. -/
@[simp] theorem toCar_some {M : Alg} (m : Pt M) : toCar (some m) = m.1 := rfl
/-- The base point is `none`. -/
@[simp] theorem ofCar_pt (M : Alg) : ofCar (pt M) = none := by simp [ofCar]
/-- A non-base point `m` is `some m`. -/
@[simp] theorem ofCar_val {M : Alg} (m : Pt M) : ofCar m.1 = some m := by simp [ofCar, m.2]
/-- `toCar` undoes `ofCar`. -/
@[simp] theorem toCar_ofCar {M : Alg} (m : car M) : toCar (ofCar m) = m := by
  unfold ofCar; split_ifs with h <;> simp [h]

/-- `fo f m` is the image of `m` under `f`, `none` when it is the base point. -/
theorem fo_eq {M N : Alg} (f : M ⟶ N) (m : Pt M) : fo f m = ofCar (fn f m.1) := rfl

/-- The point of `fo f m` is `f m`. -/
@[simp] theorem toCar_fo {M N : Alg} (f : M ⟶ N) (m : Pt M) : toCar (fo f m) = fn f m.1 := by
  rw [fo_eq, toCar_ofCar]

/-- The pair of two optional non-base points. -/
def pair {α β : Type} (a : Option α) (b : Option β) : Option (α × β) :=
  a.bind fun a => b.map fun b => (a, b)

/-- A pair with the base point on the left is the base point. -/
@[simp] theorem pair_none_left {α β : Type} (b : Option β) : pair (none : Option α) b = none :=
  rfl
/-- A pair with the base point on the right is the base point. -/
@[simp] theorem pair_none_right {α β : Type} (a : Option α) : pair a (none : Option β) = none := by
  cases a <;> rfl
/-- A pair of two points is that pair. -/
@[simp] theorem pair_some {α β : Type} (a : α) (b : β) : pair (some a) (some b) = some (a, b) :=
  rfl

/-- `M ∧ N = (M ∖ *) × (N ∖ *) ⊔ {*}`. -/
abbrev smObj (M N : Alg) : Alg := mkAlg (Option (Pt M × Pt N)) none

/-- `f ∧ g`. -/
def smMap {M M' N N' : Alg} (f : M ⟶ M') (g : N ⟶ N') : smObj M N ⟶ smObj M' N' :=
  toMk _ (fun x => x.bind fun p => pair (fo f p.1) (fo g p.2)) rfl

/-- `f ∧ g` on a point `(a, b)` is `(f a, g b)`, the base point if either is. -/
@[simp] theorem fn_smMap {M M' N N' : Alg} (f : M ⟶ M') (g : N ⟶ N') (x) :
    fn (smMap f g) x = x.bind fun p => pair (fo f p.1) (fo g p.2) := rfl

/-- `1 ∧ 1 = 1`. -/
theorem smMap_id (M N : Alg) : smMap (𝟙 M) (𝟙 N) = 𝟙 _ :=
  hom_ext' fun x => by rcases x with _ | ⟨a, b⟩ <;> simp

/-- `(f' ∘ f) ∧ (g' ∘ g) = (f' ∧ g') ∘ (f ∧ g)`. -/
theorem smMap_comp {M M' M'' N N' N'' : Alg} (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N')
    (g' : N' ⟶ N'') : smMap (f ≫ f') (g ≫ g') = smMap f g ≫ smMap f' g' :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · simp only [fn_smMap, Option.bind_some, fo_comp, fn_comp]
      cases fo f a <;> cases fo g b <;> simp

/-- The smash product functor. -/
def smash : Alg ⥤ Alg ⥤ Alg where
  obj M :=
    { obj := smObj M
      map := fun g => smMap (𝟙 M) g
      map_id := fun N => smMap_id M N
      map_comp := fun g g' => by rw [← smMap_comp, Category.id_comp] }
  map f :=
    { app := fun N => smMap f (𝟙 N)
      naturality := fun _ _ g => by
        change smMap (𝟙 _) g ≫ smMap f (𝟙 _) = smMap f (𝟙 _) ≫ smMap (𝟙 _) g
        rw [← smMap_comp, ← smMap_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id M := NatTrans.ext (funext fun N => smMap_id M N)
  map_comp f f' := NatTrans.ext (funext fun N => by
    change smMap (f ≫ f') (𝟙 N) = smMap f (𝟙 N) ≫ smMap f' (𝟙 N)
    rw [← smMap_comp, Category.id_comp])

/-- The smash functor on objects is `smObj`. -/
@[simp] theorem smash_obj_obj (M N : Alg) : (smash.obj M).obj N = smObj M N := rfl
/-- The smash functor on maps in the second variable is `1 ∧ g`. -/
@[simp] theorem smash_obj_map (M : Alg) {N N' : Alg} (g : N ⟶ N') :
    (smash.obj M).map g = smMap (𝟙 M) g := rfl
/-- The smash functor on maps in the first variable is `f ∧ 1`. -/
@[simp] theorem smash_map_app {M M' : Alg} (f : M ⟶ M') (N : Alg) :
    (smash.map f).app N = smMap f (𝟙 N) := rfl

/-- In a based set `Option Z ⊔ *` the base point is `none`. -/
@[simp] theorem ofCar_mk_none {Z : Type} : ofCar (M := mkAlg (Option Z) none) none = none :=
  ofCar_pt _
/-- In a based set `Option Z` the point `some p` is a non-base point. -/
@[simp] theorem ofCar_mk_some {Z : Type} (p : Z) :
    ofCar (M := mkAlg (Option Z) none) (some p) = some ⟨some p, Option.some_ne_none _⟩ :=
  ofCar_val (M := mkAlg (Option Z) none) ⟨some p, Option.some_ne_none _⟩

/-- `ofCar (f m)` is `fo f` applied to `ofCar m`. -/
theorem ofCar_fn {M N : Alg} (f : M ⟶ N) (m : car M) : ofCar (fn f m) = (ofCar m).bind (fo f) := by
  by_cases h : m = pt M
  · subst h; simp
  · rw [show ofCar m = some ⟨m, h⟩ from dif_neg h, Option.bind_some]; rfl

/-- `α : (M ∧ N) ∧ P → M ∧ (N ∧ P)`. -/
def assocFun (M N P : Alg) : Option (Pt (smObj M N) × Pt P) → Option (Pt M × Pt (smObj N P))
  | none => none
  | some (⟨none, h⟩, _) => (h rfl).elim
  | some (⟨some (a, b), _⟩, c) => some (a, ⟨some (b, c), Option.some_ne_none _⟩)

/-- `α⁻¹`. -/
def assocInv (M N P : Alg) : Option (Pt M × Pt (smObj N P)) → Option (Pt (smObj M N) × Pt P)
  | none => none
  | some (_, ⟨none, h⟩) => (h rfl).elim
  | some (a, ⟨some (b, c), _⟩) => some (⟨some (a, b), Option.some_ne_none _⟩, c)

/-- `α` as an equivalence. -/
def assocEquiv (M N P : Alg) :
    Option (Pt (smObj M N) × Pt P) ≃ Option (Pt M × Pt (smObj N P)) where
  toFun := assocFun M N P
  invFun := assocInv M N P
  left_inv := by
    rintro (_ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩)
    · rfl
    · exact (h rfl).elim
    · rfl
  right_inv := by
    rintro (_ | ⟨a, ⟨_ | ⟨b, c⟩, h⟩⟩)
    · rfl
    · exact (h rfl).elim
    · rfl

/-- `α : (M ∧ N) ∧ P ≅ M ∧ (N ∧ P)`. -/
def assocIso (M N P : Alg) : smObj (smObj M N) P ≅ smObj M (smObj N P) :=
  isoMk (assocEquiv M N P) rfl

/-- `α` on points is `assocFun`. -/
@[simp] theorem fn_assocIso (M N P : Alg) (x) : fn (assocIso M N P).hom x = assocFun M N P x :=
  rfl

/-- `τ : M ∧ N ≅ N ∧ M`. -/
def braidIso (M N : Alg) : smObj M N ≅ smObj N M :=
  isoMk (Equiv.optionCongr (Equiv.prodComm _ _)) rfl

/-- `τ` on points swaps the two factors. -/
@[simp] theorem fn_braidIso (M N : Alg) (x) :
    fn (braidIso M N).hom x = x.map Prod.swap := rfl

/-- The sphere `S = S⁰ = {*, 1}`. -/
abbrev sphere : Alg := mkAlg (Option Unit) none

/-- `λ : S ∧ M → M`, `(1, m) ↦ m`. -/
def unitMapApp (M : Alg) : smObj sphere M ⟶ M :=
  ofMk M (fun x => toCar (x.map Prod.snd)) rfl

/-- `λ` on points forgets the sphere factor. -/
@[simp] theorem fn_unitMapApp (M : Alg) (x) : fn (unitMapApp M) x = toCar (x.map Prod.snd) := rfl

/-- `λ` as a natural transformation. -/
def unitMap : smash.obj sphere ⟶ 𝟭 Alg where
  app := unitMapApp
  naturality _ _ f := hom_ext' fun x => by
    rcases x with _ | ⟨s, m⟩
    · exact (fn_base f).symm
    · change toCar ((pair (fo (𝟙 sphere) s) (fo f m)).map Prod.snd) = fn f m.1
      rw [fo_id]
      cases h : fo f m
      · rw [pair_none_right, Option.map_none, toCar_none, ← toCar_fo, h, toCar_none]
      · rw [pair_some, Option.map_some, toCar_some, ← toCar_fo, h, toCar_some]

/-- `F(N, P)`: the based functions `N → P`. -/
abbrev fnObj (N P : Alg) : Alg :=
  mkAlg {φ : car N → car P // φ (pt N) = pt P} ⟨fun _ => pt P, rfl⟩

/-- `F(f, g) : F(N, P) → F(N', P')`, `φ ↦ g ∘ φ ∘ f`. -/
def fnMap {N N' P P' : Alg} (f : N' ⟶ N) (g : P ⟶ P') : fnObj N P ⟶ fnObj N' P' :=
  toMk _ (fun φ => ⟨fun n => fn g (φ.1 (fn f n)), by
      show fn g (φ.1 (fn f (pt N'))) = pt P'
      rw [fn_base, φ.2, fn_base]⟩)
    (Subtype.ext (funext fun _ => fn_base g))

/-- `F(f, g)` on a based function `φ` is `g ∘ φ ∘ f`. -/
@[simp] theorem fn_fnMap_apply {N N' P P' : Alg} (f : N' ⟶ N) (g : P ⟶ P') (φ) (n : car N') :
    (fn (fnMap f g) φ).1 n = fn g (φ.1 (fn f n)) := rfl

/-- The function-object functor `F`. -/
def function : Algᵒᵖ ⥤ Alg ⥤ Alg where
  obj N :=
    { obj := fnObj N.unop
      map := fun g => fnMap (𝟙 _) g
      map_id := fun _ => hom_ext' fun _ => rfl
      map_comp := fun _ _ => hom_ext' fun _ => rfl }
  map f :=
    { app := fun P => fnMap f.unop (𝟙 P)
      naturality := fun _ _ _ => hom_ext' fun _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => hom_ext' fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => hom_ext' fun _ => rfl)

/-- The unit `M → F(N, M ∧ N)`, `m ↦ (n ↦ m ∧ n)`. -/
def adjUnitApp (N M : Alg) : M ⟶ fnObj N (smObj M N) :=
  toMk M (fun m => ⟨fun n => pair (ofCar m) (ofCar n), by
      show pair (ofCar m) (ofCar (pt N)) = none
      rw [ofCar_pt, pair_none_right]⟩)
    (Subtype.ext (funext fun n => by
      show pair (ofCar (pt M)) (ofCar n) = none
      rw [ofCar_pt, pair_none_left]))

/-- The counit `F(N, P) ∧ N → P`, `(φ, n) ↦ φ(n)`. -/
def adjCounitApp (N P : Alg) : smObj (fnObj N P) N ⟶ P :=
  ofMk P (fun x => x.elim (pt P) fun p => p.1.1.1 p.2.1) rfl

/-- The unit of the adjunction on `m` is the based function `n ↦ (m, n)`. -/
@[simp] theorem fn_adjUnitApp_apply (N M : Alg) (m : car M) (n : car N) :
    (fn (adjUnitApp N M) m).1 n = pair (ofCar m) (ofCar n) := rfl

/-- The counit of the adjunction on `(φ, n)` is `φ n`. -/
@[simp] theorem fn_adjCounitApp (N P : Alg) (x) :
    fn (adjCounitApp N P) x = x.elim (pt P) fun p => p.1.1.1 p.2.1 := rfl

/-- A map into `F(N, P)` is determined by its adjoint: evaluation through the counit. -/
theorem counit_eval {X N P : Alg} (F : X ⟶ fnObj N P) (φ : Pt X) (n : Option (Pt N)) :
    (pair (fo F φ) n).elim (pt P) (fun p => p.1.1.1 p.2.1) = (fn F φ.1).1 (toCar n) := by
  unfold fo
  split_ifs with h
  · rw [pair_none_left, h]
    cases n <;> rfl
  · cases n with
    | none => exact ((fn F φ.1).2).symm
    | some n => rfl

/-- `(− ∧ N) ⊣ F(N, −)`. -/
def adj (N : Alg) : smash.flip.obj N ⊣ function.obj (op N) where
  unit :=
    { app := adjUnitApp N
      naturality := fun M M' f => hom_ext' fun m => Subtype.ext (funext fun n => by
        change pair (ofCar (fn f m)) (ofCar n) =
          (pair (ofCar m) (ofCar n)).bind fun p => pair (fo f p.1) (fo (𝟙 N) p.2)
        rw [ofCar_fn]
        cases ofCar m <;> cases ofCar n <;> simp) }
  counit :=
    { app := adjCounitApp N
      naturality := fun P P' g => hom_ext' fun x => by
        rcases x with _ | ⟨φ, n⟩
        · exact (fn_base g).symm
        · change (pair (fo (fnMap (𝟙 N) g) φ) (fo (𝟙 N) n)).elim (pt P')
              (fun p => p.1.1.1 p.2.1) = fn g (φ.1.1 n.1)
          rw [fo_id]
          exact counit_eval (fnMap (𝟙 N) g) φ (some n) }
  left_triangle_components M := hom_ext' fun x => by
    rcases x with _ | ⟨m, n⟩
    · rfl
    · change (pair (fo (adjUnitApp N M) m) (fo (𝟙 N) n)).elim _ (fun p => p.1.1.1 p.2.1) = _
      rw [fo_id]
      refine (counit_eval (adjUnitApp N M) m (some n)).trans ?_
      change pair (ofCar m.1) (ofCar n.1) = some (m, n)
      rw [ofCar_val, ofCar_val, pair_some]
  right_triangle_components P := hom_ext' fun φ => Subtype.ext (funext fun n => by
    change (pair (ofCar (M := fnObj N P) φ) (ofCar (M := N) n)).elim (pt P)
      (fun p => p.1.1.1 p.2.1) = φ.1 n
    by_cases hφ : φ = pt (fnObj N P)
    · subst hφ
      rw [ofCar_pt, pair_none_left]
      rfl
    · erw [show ofCar (M := fnObj N P) φ = some ⟨φ, hφ⟩ from dif_neg hφ]
      by_cases hn : n = pt N
      · subst hn
        rw [ofCar_pt, pair_none_right]
        exact φ.2.symm
      · rw [show ofCar n = some ⟨n, hn⟩ from dif_neg hn, pair_some]
        rfl)

/-- `F(f, 1)` is the conjugate of `− ∧ f` under the adjunctions. -/
theorem conjugate_flip_map {N N' : Alg} (f : N ⟶ N') :
    conjugateEquiv (adj N') (adj N) (smash.flip.map f) = function.map f.op := by
  refine NatTrans.ext (funext fun P => ?_)
  rw [conjugateEquiv_apply_app]
  refine hom_ext' fun φ => Subtype.ext (funext fun n => ?_)
  change ((pair (ofCar (M := fnObj N' P) φ) (ofCar (M := N) n)).bind fun p =>
      pair (fo (𝟙 (fnObj N' P)) p.1) (fo f p.2)).elim (pt P) (fun p => p.1.1.1 p.2.1) =
    φ.1 (fn f n)
  by_cases hφ : φ = pt (fnObj N' P)
  · subst hφ
    rw [ofCar_pt, pair_none_left]
    rfl
  · erw [show ofCar (M := fnObj N' P) φ = some ⟨φ, hφ⟩ from dif_neg hφ]
    by_cases hn : n = pt N
    · subst hn
      rw [ofCar_pt, pair_none_right, fn_base]
      exact φ.2.symm
    · rw [show ofCar n = some ⟨n, hn⟩ from dif_neg hn, pair_some, Option.bind_some, fo_id]
      have := counit_eval (𝟙 (fnObj N' P)) ⟨φ, hφ⟩ (fo f ⟨n, hn⟩)
      rw [fo_id, toCar_fo] at this
      exact this

/-- `Mʲ = (M ∖ *)ʲ ⊔ {*}`. -/
abbrev pwObj (j : ℕ) (M : Alg) : Alg := mkAlg (Option (Fin j → Pt M)) none

/-- A family is all-`some`. -/
def allSome {j : ℕ} {β : Type} (w : Fin j → Option β) : Option (Fin j → β) :=
  if h : ∀ i, (w i).isSome then some fun i => (w i).get (h i) else none

/-- `allSome` of a family of points is that family. -/
@[simp] theorem allSome_some {j : ℕ} {β : Type} (u : Fin j → β) :
    allSome (fun i => some (u i)) = some u :=
  dif_pos fun _ => rfl

/-- `allSome` is `none` when some member of the family is `none`. -/
theorem allSome_eq_none {j : ℕ} {β : Type} (w : Fin j → Option β) (i : Fin j)
    (h : w i = none) : allSome w = none :=
  dif_neg fun h' => by simpa [h] using h' i

/-- `allSome w` is either `none` with some member `none`, or `some u` with `w = some ∘ u`. -/
theorem allSome_cases {j : ℕ} {β : Type} (w : Fin j → Option β) :
    (∃ u : Fin j → β, w = fun i => some (u i)) ∨ ∃ i, w i = none := by
  by_cases hw : ∀ i, (w i).isSome
  · exact Or.inl ⟨fun i => (w i).get (hw i), funext fun i => (Option.some_get _).symm⟩
  · obtain ⟨i, hi⟩ := not_forall.1 hw
    exact Or.inr ⟨i, Option.not_isSome_iff_eq_none.1 hi⟩

/-- `allSome` commutes with binding each member. -/
theorem allSome_bind {j : ℕ} {β γ : Type} (w : Fin j → Option β) (G : β → Option γ) :
    allSome (fun i => (w i).bind G) = (allSome w).bind fun u => allSome fun i => G (u i) := by
  rcases allSome_cases w with ⟨u, rfl⟩ | ⟨i, hi⟩
  · simp
  · rw [allSome_eq_none (fun i => (w i).bind G) i (by simp [hi]), allSome_eq_none _ i hi]
    rfl

/-- `allSome` commutes with permuting the family. -/
theorem allSome_perm {j : ℕ} {β : Type} (w : Fin j → Option β) (σ : Equiv.Perm (Fin j)) :
    allSome (fun i => w (σ i)) = (allSome w).map fun u => u ∘ σ := by
  rcases allSome_cases w with ⟨u, rfl⟩ | ⟨i, hi⟩
  · simp only [allSome_some, Option.map_some]
    rfl
  · rw [allSome_eq_none _ (σ.symm i) (by simpa using hi), allSome_eq_none _ i hi]
    rfl

/-- `allSome` of a one-member family is that member. -/
theorem allSome_one {β : Type} (w : Fin 1 → Option β) :
    allSome w = (w 0).map fun b _ => b := by
  rcases allSome_cases w with ⟨u, rfl⟩ | ⟨i, hi⟩
  · simp only [allSome_some, Option.map_some]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [allSome_eq_none _ 0 hi, hi]
    rfl

/-- `fʲ : Mʲ → Nʲ`. -/
def pwMap (j : ℕ) {M N : Alg} (f : M ⟶ N) : pwObj j M ⟶ pwObj j N :=
  toMk _ (fun x => x.bind fun v => allSome fun i => fo f (v i)) rfl

/-- `Mʲ → Nʲ` on points applies `f` to every factor. -/
@[simp] theorem fn_pwMap (j : ℕ) {M N : Alg} (f : M ⟶ N) (x) :
    fn (pwMap j f) x = x.bind fun v => allSome fun i => fo f (v i) := rfl

/-- The power functor `M ↦ Mʲ`. -/
abbrev power (j : ℕ) : Alg ⥤ Alg where
  obj := pwObj j
  map := pwMap j
  map_id M := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · simp
  map_comp f g := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · simp only [fn_pwMap, Option.bind_some, fo_comp, fn_comp]
      exact allSome_bind _ _

/-- `σ ∈ Σⱼ` acting on `Mʲ` by `v ↦ v ∘ σ`. -/
def powerAct (j : ℕ) (σ : Equiv.Perm (Fin j)) : power j ⟶ power j where
  app M := toMk _ (fun x => x.map fun v => v ∘ σ) rfl
  naturality M N f := hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · change (allSome fun i => fo f (v i)).map (fun v => v ∘ σ) =
        allSome fun i => fo f (v (σ i))
      rw [allSome_perm (fun i => fo f (v i)) σ]

/-- `σ` acts on points of `Mʲ` by permuting the factors. -/
@[simp] theorem fn_powerAct (j : ℕ) (σ : Equiv.Perm (Fin j)) (M : Alg) (x) :
    fn ((powerAct j σ).app M) x = x.map fun v => v ∘ σ := rfl

/-- `(Fin 0 → α) ≃ Unit`. -/
def finZeroEquiv (α : Type) : (Fin 0 → α) ≃ Unit where
  toFun _ := ()
  invFun _ := fun i => i.elim0
  left_inv _ := funext fun i => i.elim0
  right_inv _ := rfl

/-- `M⁰ = S`. -/
def powerZero : power 0 ≅ (Functor.const Alg).obj sphere :=
  NatIso.ofComponents (fun M => isoMk (Equiv.optionCongr (finZeroEquiv (Pt M))) rfl)
    fun f => hom_ext' fun x => by
      rcases x with _ | v
      · rfl
      · change Option.map _ (allSome fun i => fo f (v i)) = Option.map _ (some v)
        rcases allSome_cases (fun i => fo f (v i)) with ⟨u, hu⟩ | ⟨i, _⟩
        · rw [hu, allSome_some]
          rfl
        · exact i.elim0

/-- `M¹ → M`. -/
def powerOneHom (M : Alg) : pwObj 1 M ⟶ M := ofMk M (fun x => toCar (x.map fun v => v 0)) rfl

/-- `M → M¹`. -/
def powerOneInv (M : Alg) : M ⟶ pwObj 1 M :=
  toMk M (fun m => (ofCar m).map fun a _ => a) (by rw [ofCar_pt]; rfl)

/-- `M¹ = M`. -/
def powerOne : power 1 ≅ 𝟭 Alg :=
  NatIso.ofComponents
    (fun M =>
      { hom := powerOneHom M
        inv := powerOneInv M
        hom_inv_id := hom_ext' fun x => by
          rcases x with _ | v
          · change Option.map _ (ofCar (pt M)) = none
            rw [ofCar_pt]
            rfl
          · change Option.map _ (ofCar (v 0).1) = some v
            rw [ofCar_val, Option.map_some]
            congr 1
            funext i
            rw [Subsingleton.elim i 0]
        inv_hom_id := hom_ext' fun m => by
          change toCar (Option.map _ (Option.map _ (ofCar m))) = m
          rw [Option.map_map]
          exact (congrArg toCar Option.map_id').trans (toCar_ofCar m) })
    fun {M N} f => hom_ext' fun x => by
      rcases x with _ | v
      · exact (fn_base f).symm
      · change toCar (Option.map _ (allSome fun i => fo f (v i))) = fn f (v 0).1
        rw [allSome_one, Option.map_map]
        exact (congrArg toCar Option.map_id').trans (toCar_fo f (v 0))

/-- `M^{j+2} → M^{j+1} ∧ M`, `v ↦ (init v, v last)`. -/
def succFun (j : ℕ) (M : Alg) : Option (Fin (j + 2) → Pt M) →
    Option (Pt (pwObj (j + 1) M) × Pt M) :=
  Option.map fun v => (⟨some (Fin.init v), Option.some_ne_none _⟩, v (Fin.last _))

/-- `M^{j+1} ∧ M → M^{j+2}`, `(w, m) ↦ snoc w m`. -/
def succInv (j : ℕ) (M : Alg) : Option (Pt (pwObj (j + 1) M) × Pt M) →
    Option (Fin (j + 2) → Pt M)
  | none => none
  | some (⟨none, h⟩, _) => (h rfl).elim
  | some (⟨some w, _⟩, m) => some (Fin.snoc (α := fun _ => Pt M) w m)

/-- `M^{j+2} ≅ M^{j+1} ∧ M`. -/
def powerSucc (j : ℕ) (M : Alg) : pwObj (j + 2) M ≅ smObj (pwObj (j + 1) M) M :=
  isoMk
    { toFun := succFun j M
      invFun := succInv j M
      left_inv := by
        rintro (_ | v)
        · rfl
        · exact congrArg some (Fin.snoc_init_self (α := fun _ => Pt M) v)
      right_inv := by
        rintro (_ | ⟨⟨_ | w, h⟩, m⟩)
        · rfl
        · exact (h rfl).elim
        · exact congrArg some (Prod.ext (Subtype.ext (congrArg some (Fin.init_snoc _ _)))
            (Fin.snoc_last (α := fun _ => Pt M) _ _)) }
    rfl

/-- The isomorphism `M^{j+2} ≅ M^{j+1} ∧ M` on points. -/
@[simp] theorem fn_powerSucc (j : ℕ) (M : Alg) (x) :
    fn (powerSucc j M).hom x = succFun j M x := rfl

/-- The isomorphism `M^{j+2} ≅ M^{j+1} ∧ M` is natural. -/
theorem powerSucc_nat (j : ℕ) {M N : Alg} (f : M ⟶ N) :
    pwMap (j + 2) f ≫ (powerSucc j N).hom =
      (powerSucc j M).hom ≫ smMap (pwMap (j + 1) f) (𝟙 M) ≫ smMap (𝟙 (pwObj (j + 1) N)) f := by
  rw [← smMap_comp, Category.comp_id, Category.id_comp]
  refine hom_ext' fun x => ?_
  rcases x with _ | v
  · rfl
  · change succFun j N (allSome fun i => fo f (v i)) =
      pair (ofCar (M := pwObj (j + 1) N) (allSome fun i : Fin (j + 1) => fo f (v i.castSucc)))
        (fo f (v (Fin.last (j + 1))))
    rcases allSome_cases (fun i => fo f (v i)) with ⟨u, hu⟩ | ⟨i, hi⟩
    · have h : ∀ i, fo f (v i) = some (u i) := fun i => congrFun hu i
      simp only [h, allSome_some, ofCar_mk_some, pair_some]
      rfl
    · rw [allSome_eq_none (fun i => fo f (v i)) i hi]
      induction i using Fin.lastCases with
      | last =>
        rw [hi, pair_none_right]
        rfl
      | cast i =>
        rw [allSome_eq_none (fun i : Fin (j + 1) => fo f (v i.castSucc)) i hi]
        change _ = pair (ofCar (pt (pwObj (j + 1) N))) _
        rw [ofCar_pt, pair_none_left]
        rfl

theorem fo_val {M N : Alg} (f : M ⟶ N) (m : Pt M) : fo f m = ofCar (fn f m.1) := rfl

/-- `α` is natural in the first variable. -/
theorem assoc_nat_left {M M' : Alg} (f : M ⟶ M') (N P : Alg) :
    smMap (smMap f (𝟙 N)) (𝟙 P) ≫ (assocIso M' N P).hom =
      (assocIso M N P).hom ≫ smMap f (𝟙 (smObj N P)) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · simp only [fn_comp, fn_smMap, fn_assocIso, Option.bind_some, fo_val, fn_id, ofCar_val,
        assocFun, pair_some]
      cases ofCar (fn f a.1) <;> simp [assocFun]

/-- `α` is natural in the second variable. -/
theorem assoc_nat_middle (M : Alg) {N N' : Alg} (g : N ⟶ N') (P : Alg) :
    smMap (smMap (𝟙 M) g) (𝟙 P) ≫ (assocIso M N' P).hom =
      (assocIso M N P).hom ≫ smMap (𝟙 M) (smMap g (𝟙 P)) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · simp only [fn_comp, fn_smMap, fn_assocIso, Option.bind_some, fo_val, fn_id, ofCar_val,
        assocFun, pair_some]
      cases ofCar (fn g b.1) <;> simp [assocFun]

/-- `α` is natural in the third variable. -/
theorem assoc_nat_right (M N : Alg) {P P' : Alg} (k : P ⟶ P') :
    smMap (𝟙 (smObj M N)) k ≫ (assocIso M N P').hom =
      (assocIso M N P).hom ≫ smMap (𝟙 M) (smMap (𝟙 N) k) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · simp only [fn_comp, fn_smMap, fn_assocIso, Option.bind_some, fo_val, fn_id, ofCar_val,
        assocFun, pair_some]
      cases ofCar (fn k c.1) <;> simp [assocFun]

/-- The pentagon for `α`. -/
theorem pentagon' (M N P Q : Alg) :
    smMap (assocIso M N P).hom (𝟙 Q) ≫ (assocIso M (smObj N P) Q).hom ≫
        smMap (𝟙 M) (assocIso N P Q).hom =
      (assocIso (smObj M N) P Q).hom ≫ (assocIso M N (smObj P Q)).hom :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨⟨_ | ⟨a, b⟩, h2⟩, c⟩, h3⟩, d⟩
    · rfl
    · exact absurd rfl h3
    · exact absurd rfl h2
    · simp [fo_val, assocFun]

/-- `τ` is natural in the first variable. -/
theorem braid_nat_left {M M' : Alg} (f : M ⟶ M') (N : Alg) :
    smMap f (𝟙 N) ≫ (braidIso M' N).hom = (braidIso M N).hom ≫ smMap (𝟙 N) f :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · simp only [fn_comp, fn_smMap, fn_braidIso, Option.bind_some, fo_val, fn_id, ofCar_val,
        Option.map_some, Prod.swap_prod_mk]
      cases ofCar (fn f a.1) <;> simp

/-- `τ` is natural in the second variable. -/
theorem braid_nat_right (M : Alg) {N N' : Alg} (g : N ⟶ N') :
    smMap (𝟙 M) g ≫ (braidIso M N').hom = (braidIso M N).hom ≫ smMap g (𝟙 M) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨a, b⟩
    · rfl
    · simp only [fn_comp, fn_smMap, fn_braidIso, Option.bind_some, fo_val, fn_id, ofCar_val,
        Option.map_some, Prod.swap_prod_mk]
      cases ofCar (fn g b.1) <;> simp

/-- The hexagon for `α` and `τ`. -/
theorem hexagon' (M N P : Alg) :
    (assocIso M N P).hom ≫ (braidIso M (smObj N P)).hom ≫ (assocIso N P M).hom =
      smMap (braidIso M N).hom (𝟙 P) ≫ (assocIso N M P).hom ≫ smMap (𝟙 N) (braidIso M P).hom :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · simp [fo_val, assocFun]

/-- `λ_{M∧N} ∘ α = λ_M ∧ 1`. -/
theorem unitMap_assoc' (M N : Alg) :
    (assocIso sphere M N).hom ≫ unitMapApp (smObj M N) = smMap (unitMapApp M) (𝟙 N) :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨s, m⟩, h⟩, n⟩
    · rfl
    · exact absurd rfl h
    · simp [fo_val, assocFun]

/-- `λ⁻¹ : M → S ∧ M`, `m ↦ (1, m)`. -/
def unitMapInv (M : Alg) : M ⟶ smObj sphere M :=
  toMk M (fun m => (ofCar m).map fun a => (⟨some (), Option.some_ne_none _⟩, a))
    (by rw [ofCar_pt]; rfl)

/-- `λ` is invertible: every based set is an S-module. -/
scoped instance isIso_unitMapApp (M : Alg) : IsIso (unitMapApp M) :=
  ⟨⟨unitMapInv M,
    hom_ext' fun x => by
      rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, m⟩
      · change (ofCar (pt M)).map _ = none
        rw [ofCar_pt]
        rfl
      · exact absurd rfl h
      · change (ofCar (toCar (some m))).map _ = _
        rw [toCar_some, ofCar_val]
        rfl,
    hom_ext' fun m => by
      change toCar (((ofCar m).map _).map Prod.snd) = m
      rw [Option.map_map]
      exact (congrArg toCar Option.map_id').trans (toCar_ofCar m)⟩⟩

/-- A permutation extended by fixing the last point acts on the first points as itself. -/
theorem castSucc_perm {j : ℕ} (σ : Equiv.Perm (Fin (j + 1))) (i : Fin (j + 1)) :
    (finSuccEquivLast.symm.permCongr σ.optionCongr) i.castSucc = (σ i).castSucc := by
  simp [Equiv.permCongr_apply]

/-- A permutation extended by fixing the last point fixes the last point. -/
theorem last_perm {j : ℕ} (σ : Equiv.Perm (Fin (j + 1))) :
    (finSuccEquivLast.symm.permCongr σ.optionCongr) (Fin.last _) = Fin.last _ := by
  simp [Equiv.permCongr_apply]

/-- `σ` fixing the last factor acts on `M^{j+2} ≅ M^{j+1} ∧ M` as `σ ∧ 1`. -/
theorem powerAct_castSucc' (j : ℕ) (σ : Equiv.Perm (Fin (j + 1))) (M : Alg) :
    (powerAct (j + 2) (finSuccEquivLast.symm.permCongr σ.optionCongr)).app M ≫
        (powerSucc j M).hom =
      (powerSucc j M).hom ≫ smMap ((powerAct (j + 1) σ).app M) (𝟙 M) :=
  hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · simp only [fn_comp, fn_powerAct, fn_powerSucc, fn_smMap, succFun, Option.map_some,
        Option.bind_some, fo_val, fn_id, ofCar_val, ofCar_mk_some, pair_some, Function.comp_apply,
        last_perm]
      congr 3
      exact congrArg some (funext fun i => by simp [Fin.init, castSucc_perm])

/-- The transposition of the last two points of `Fin (j + 3)` fixes the first `j + 1`. -/
theorem swap_castSucc_castSucc {j : ℕ} (i : Fin (j + 1)) :
    Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2)) i.castSucc.castSucc =
      i.castSucc.castSucc := by
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega

/-- The transposition of the last two factors acts on `M^{j+1} ∧ (M ∧ M)` as `1 ∧ τ`. -/
theorem powerAct_swap_succ' (j : ℕ) (M : Alg) :
    (powerAct (j + 3) (Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2)))).app M ≫
        (powerSucc (j + 1) M).hom ≫ smMap (powerSucc j M).hom (𝟙 M) ≫
          (assocIso (pwObj (j + 1) M) M M).hom =
      ((powerSucc (j + 1) M).hom ≫ smMap (powerSucc j M).hom (𝟙 M) ≫
          (assocIso (pwObj (j + 1) M) M M).hom) ≫
        smMap (𝟙 (pwObj (j + 1) M)) (braidIso M M).hom :=
  hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · simp only [fn_comp, fn_powerAct, fn_powerSucc, fn_smMap, succFun, Option.map_some,
        Option.bind_some, fo_val, fn_id, ofCar_val, ofCar_mk_some, pair_some, assocFun,
        fn_assocIso, fn_braidIso, Function.comp_apply, Prod.swap_prod_mk]
      congr 3
      all_goals first
        | exact congrArg some (funext fun i => by simp [Fin.init, swap_castSucc_castSucc])
        | simp [Fin.init]

/-- `(0 1)` acts on `M² ≅ M ∧ M` as `τ`. -/
theorem powerAct_swap_zero' (M : Alg) :
    (powerAct 2 (Equiv.swap 0 1)).app M ≫ (powerSucc 0 M).hom ≫ smMap (powerOneHom M) (𝟙 M) =
      ((powerSucc 0 M).hom ≫ smMap (powerOneHom M) (𝟙 M)) ≫ (braidIso M M).hom :=
  hom_ext' fun x => by
    rcases x with _ | v
    · rfl
    · show pair (ofCar (toCar (Option.map (fun w => w 0)
            (some (Fin.init (v ∘ ⇑(Equiv.swap (0 : Fin 2) 1))))))) (ofCar (v 0).1) =
          Option.map Prod.swap
            (pair (ofCar (toCar (Option.map (fun w => w 0) (some (Fin.init v))))) (ofCar (v 1).1))
      simp only [Option.map_some, toCar_some, ofCar_val, pair_some, Prod.swap_prod_mk]
      simp [Fin.init]

/-- The closed symmetric smash structure of based sets. -/
def pointedSmash : LSmashStructure indMonad where
  smash := smash
  assoc := assocIso
  assoc_naturality_left f N P := assoc_nat_left f N P
  assoc_naturality_middle M _ _ g P := assoc_nat_middle M g P
  assoc_naturality_right M N _ _ k := assoc_nat_right M N k
  pentagon := pentagon'
  braid := braidIso
  braid_naturality_left f N := braid_nat_left f N
  braid_naturality_right M _ _ g := braid_nat_right M g
  hexagon := hexagon'
  sphere := sphere
  unitMap := unitMap
  unitMap_assoc := unitMap_assoc'
  smash_sphere_nontrivial := ⟨V0, ⟨some (⟨some (), Option.some_ne_none _⟩,
    ⟨some (), Option.some_ne_none _⟩), none, Option.some_ne_none _⟩⟩
  function := function
  adj := adj
  conjugateEquiv_flip_map := conjugate_flip_map
  power := power
  powerAct := powerAct
  powerAct_one j := NatTrans.ext (funext fun _ => hom_ext' fun x => by cases x <;> rfl)
  powerAct_mul j _ _ := NatTrans.ext (funext fun _ => hom_ext' fun x => by cases x <;> rfl)
  powerZero := powerZero
  powerOne := powerOne
  powerSucc := powerSucc
  powerSucc_naturality := by
    intro j M N f
    first
      | exact powerSucc_nat j f
      | exact (powerSucc_nat j f).trans (congrArg ((powerSucc j M).hom ≫ ·)
          ((smash.map (pwMap (j + 1) f)).naturality f).symm)
  powerAct_castSucc := powerAct_castSucc'
  powerAct_swap_zero := powerAct_swap_zero'
  powerAct_swap_succ := powerAct_swap_succ'

/-- Every based set is an S-module. -/
theorem isSModule (M : Alg) : pointedSmash.IsSModule M := isIso_unitMapApp M

/-- The based set `(ℤ, 0)`. -/
abbrev intAlg : Alg := mkAlg ℤ 0

/-- A nonzero integer is a non-base point of `(ℤ, 0)`. -/
theorem ofCar_int (n : ℤ) (h : n ≠ 0) : ofCar (M := intAlg) n = some ⟨n, h⟩ := dif_neg h

/-- The unit `S⁰ → ℤ`, `1 ↦ 1`. -/
def intUnit : sphere ⟶ intAlg := toMk sphere (fun x => x.elim 0 fun _ => 1) rfl

/-- The product `ℤ ∧ ℤ → ℤ`, `(a, b) ↦ ab`. -/
def intMul : smObj intAlg intAlg ⟶ intAlg :=
  toMk _ (fun x => x.elim 0 fun p => p.1.1 * p.2.1) rfl

/-- The product of two non-base points of `(ℤ, 0)`. -/
@[simp] theorem fn_intMul_some (a b : Pt intAlg) : fn intMul (some (a, b)) = a.1 * b.1 := rfl
/-- The unit sends the non-base point of `S⁰` to `1`. -/
@[simp] theorem fn_intUnit_some (u : Unit) : fn intUnit (some u) = 1 := rfl

/-- The ring `ℤ` (based at `0`) as an S-algebra over based sets. -/
def intSAlgebra : pointedSmash.SAlgebra where
  carrier := ⟨intAlg, isSModule intAlg⟩
  unit := intUnit
  mul := intMul
  mul_assoc := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · change fn intMul (pair (ofCar (M := intAlg) (a.1 * b.1)) (ofCar (M := intAlg) c.1)) =
        fn intMul (pair (ofCar (M := intAlg) a.1) (ofCar (M := intAlg) (b.1 * c.1)))
      rw [ofCar_int _ (mul_ne_zero a.2 b.2), ofCar_int _ (mul_ne_zero b.2 c.2), ofCar_val,
        ofCar_val, pair_some, pair_some, fn_intMul_some, fn_intMul_some, _root_.mul_assoc]
  unit_mul := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, m⟩
    · rfl
    · exact absurd rfl h
    · change fn intMul (pair (ofCar (M := intAlg) 1) (ofCar (M := intAlg) m.1)) = m.1
      rw [ofCar_int 1 one_ne_zero, ofCar_val, pair_some, fn_intMul_some, one_mul]
  mul_unit := hom_ext' fun x => by
    rcases x with _ | ⟨m, ⟨_ | ⟨⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · change fn intMul (pair (ofCar (M := intAlg) m.1) (ofCar (M := intAlg) 1)) = m.1
      rw [ofCar_int 1 one_ne_zero, ofCar_val, pair_some, fn_intMul_some, mul_one]

/-- The based set `(ℚ, 0)`. -/
abbrev ratAlg : Alg := mkAlg ℚ 0

/-- A nonzero rational is a non-base point of `(ℚ, 0)`. -/
theorem ofCar_rat (q : ℚ) (h : q ≠ 0) : ofCar (M := ratAlg) q = some ⟨q, h⟩ := dif_neg h

/-- The unit `S⁰ → ℚ`, `1 ↦ 1`. -/
def ratUnit : sphere ⟶ ratAlg := toMk sphere (fun x => x.elim 0 fun _ => 1) rfl

/-- The product `ℚ ∧ ℚ → ℚ`, `(a, b) ↦ ab`. -/
def ratMul : smObj ratAlg ratAlg ⟶ ratAlg :=
  toMk _ (fun x => x.elim 0 fun p => p.1.1 * p.2.1) rfl

/-- The product of two non-base points of `(ℚ, 0)`. -/
@[simp] theorem fn_ratMul_some (a b : Pt ratAlg) : fn ratMul (some (a, b)) = a.1 * b.1 := rfl

/-- The field `ℚ` (based at `0`) as an S-algebra over based sets. -/
def ratSAlgebra : pointedSmash.SAlgebra where
  carrier := ⟨ratAlg, isSModule ratAlg⟩
  unit := ratUnit
  mul := ratMul
  mul_assoc := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · change fn ratMul (pair (ofCar (M := ratAlg) (a.1 * b.1)) (ofCar (M := ratAlg) c.1)) =
        fn ratMul (pair (ofCar (M := ratAlg) a.1) (ofCar (M := ratAlg) (b.1 * c.1)))
      rw [ofCar_rat _ (mul_ne_zero a.2 b.2), ofCar_rat _ (mul_ne_zero b.2 c.2), ofCar_val,
        ofCar_val, pair_some, pair_some, fn_ratMul_some, fn_ratMul_some, _root_.mul_assoc]
  unit_mul := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, m⟩
    · rfl
    · exact absurd rfl h
    · change fn ratMul (pair (ofCar (M := ratAlg) 1) (ofCar (M := ratAlg) m.1)) = m.1
      rw [ofCar_rat 1 one_ne_zero, ofCar_val, pair_some, fn_ratMul_some, one_mul]
  mul_unit := hom_ext' fun x => by
    rcases x with _ | ⟨m, ⟨_ | ⟨⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · change fn ratMul (pair (ofCar (M := ratAlg) m.1) (ofCar (M := ratAlg) 1)) = m.1
      rw [ofCar_rat 1 one_ne_zero, ofCar_val, pair_some, fn_ratMul_some, mul_one]

/-- The ring map `ℤ → ℚ`, `n ↦ n`, as a map of based sets. -/
def intCast : intAlg ⟶ ratAlg := toMk intAlg (fun n : ℤ => (n : ℚ)) Int.cast_zero

/-- `ℤ → ℚ` preserves the unit: `η_ℚ = c ∘ η_ℤ`. -/
theorem intCast_unit : intSAlgebra.unit ≫ intCast = ratSAlgebra.unit :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟩
    · exact Int.cast_zero
    · exact Int.cast_one

/-- `ℤ → ℚ` preserves the product: `c ∘ φ_ℤ = φ_ℚ ∘ (c ∧ c)`. -/
theorem intCast_mul : intSAlgebra.mul ≫ intCast =
    (pointedSmash.smash.map intCast).app intSAlgebra.carrier.obj ≫
      (pointedSmash.smash.obj ratSAlgebra.carrier.obj).map intCast ≫ ratSAlgebra.mul :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    · exact Int.cast_zero
    · generalize_proofs
      revert a b
      change ∀ (a : ℤ) (ha : a ≠ 0) (b : ℤ) (hb : b ≠ 0), _
      intro a ha b hb
      have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
      have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
      change ((a * b : ℤ) : ℚ) = fn ratMul ((pair
        (ofCar (M := ratAlg) (a : ℚ)) (fo (𝟙 intAlg) ⟨b, hb⟩)).bind
          fun p => pair (fo (𝟙 ratAlg) p.1) (fo intCast p.2))
      rw [ofCar_rat _ ha', fo_id, pair_some, Option.bind_some, fo_id, fo_val]
      change _ = fn ratMul (pair _ (ofCar (M := ratAlg) (b : ℚ)))
      rw [ofCar_rat _ hb', pair_some, fn_ratMul_some, Int.cast_mul]

/-- The product of `ℤ` commutes with the identity of `ℤ`: `1` is a map of S-algebras. -/
theorem intMul_id :
    intSAlgebra.mul ≫ 𝟙 intSAlgebra.carrier.obj =
      (pointedSmash.smash.map (𝟙 intSAlgebra.carrier.obj)).app _ ≫
        (pointedSmash.smash.obj intSAlgebra.carrier.obj).map (𝟙 intSAlgebra.carrier.obj) ≫
          intSAlgebra.mul := by
  simp

/-- The right action of `ℤ` on `ℚ` through `ℤ → ℚ`: `ρ(q, n) = q n`. -/
theorem fn_ratRightAct (q : Pt ratAlg) (n : Pt intAlg) :
    fn (smMap (𝟙 ratAlg) intCast ≫ ratMul) (some (q, n)) = q.1 * (n.1 : ℚ) := by
  change fn ratMul (pair (fo (𝟙 ratAlg) q) (ofCar (M := ratAlg) (n.1 : ℚ))) = _
  rw [ofCar_rat _ (Int.cast_ne_zero.2 n.2), fo_id, pair_some, fn_ratMul_some]

/-- The right action of `ℤ` on itself through `1 : ℤ → ℤ`: `ρ(m, n) = m n`. -/
theorem fn_intRightAct (m n : Pt intAlg) :
    fn ((pointedSmash.smash.obj intSAlgebra.carrier.obj).map (𝟙 intSAlgebra.carrier.obj) ≫
      intSAlgebra.mul) (some (m, n)) = m.1 * n.1 := by
  change fn intMul (pair (fo (𝟙 intAlg) m) (fo (𝟙 intAlg) n)) = _
  rw [fo_id, fo_id, pair_some, fn_intMul_some]

/-- The non-base point `2` of `(ℤ, 0)`. -/
def intTwo : Pt intAlg := ⟨(2 : ℤ), two_ne_zero⟩

/-- The non-base point `1/2` of `(ℚ, 0)`. -/
def ratHalf : Pt ratAlg := ⟨(1 / 2 : ℚ), by norm_num⟩

/-- In `ℚ`, `1/2 · 2 = 1`; in `ℤ`, no `m` has `m · 2 = 1`. -/
theorem half_two : ratHalf.1 * (intTwo.1 : ℚ) = 1 ∧ ∀ m : Pt intAlg, m.1 * intTwo.1 ≠ 1 := by
  refine ⟨by norm_num [ratHalf, intTwo], fun m h => ?_⟩
  have h2 : ∀ k : ℤ, k * 2 ≠ 1 := fun k => by omega
  exact h2 m.1 h

/-- The non-base point `1` of `(ℤ, 0)`. -/
def intOne : Pt intAlg := ⟨(1 : ℤ), one_ne_zero⟩

/-- The non-base point `1` of `(ℚ, 0)`. -/
def ratOne : Pt ratAlg := ⟨(1 : ℚ), one_ne_zero⟩

/-- A based map out of `ℚ ∧ ℤ` that coequalizes `ρ ∧ 1` and `(1 ∧ φ_ℤ) ∘ α` (`ρ(q, n) = q n`)
takes `(1/2, 2)` and `(1, 1)` to the same point: `(1/2 · 2) ⊗ 1 = 1/2 ⊗ (2 · 1)`. -/
theorem coeq_half_two {W : Alg} (k : smObj ratAlg intAlg ⟶ W)
    (hk : smMap (smMap (𝟙 ratAlg) intCast ≫ ratMul) (𝟙 intAlg) ≫ k =
      ((assocIso ratAlg intAlg intAlg).hom ≫ smMap (𝟙 ratAlg) intMul) ≫ k) :
    fn k (some (ratHalf, intTwo)) = fn k (some (ratOne, intOne)) := by
  have e1 : fn (smMap (smMap (𝟙 ratAlg) intCast ≫ ratMul) (𝟙 intAlg))
      (some (⟨some (ratHalf, intTwo), Option.some_ne_none _⟩, intOne)) =
        some (ratOne, intOne) := by
    change pair (ofCar (fn (smMap (𝟙 ratAlg) intCast ≫ ratMul) (some (ratHalf, intTwo))))
      (fo (𝟙 intAlg) intOne) = _
    rw [fn_ratRightAct, half_two.1, fo_id, ofCar_rat 1 one_ne_zero, pair_some]
    rfl
  have e2 : fn ((assocIso ratAlg intAlg intAlg).hom ≫ smMap (𝟙 ratAlg) intMul)
      (some (⟨some (ratHalf, intTwo), Option.some_ne_none _⟩, intOne)) =
        some (ratHalf, intTwo) := by
    change pair (fo (𝟙 ratAlg) ratHalf) (ofCar (fn intMul (some (intTwo, intOne)))) = _
    rw [fo_id, fn_intMul_some, ofCar_int _ (by norm_num [intTwo, intOne]), pair_some]
    congr 2
  have h : fn k (fn ((assocIso ratAlg intAlg intAlg).hom ≫ smMap (𝟙 ratAlg) intMul)
      (some (⟨some (ratHalf, intTwo), Option.some_ne_none _⟩, intOne))) =
      fn k (fn (smMap (smMap (𝟙 ratAlg) intCast ≫ ratMul) (𝟙 intAlg))
        (some (⟨some (ratHalf, intTwo), Option.some_ne_none _⟩, intOne))) :=
    (congrFun (congrArg fn hk) _).symm
  rwa [e1, e2] at h

/-- The relation `f x ~ g x`. -/
def coeqRel {X Y : Alg} (f g : X ⟶ Y) (y y' : car Y) : Prop := ∃ x, fn f x = y ∧ fn g x = y'

/-- The quotient `Y / (f x ~ g x)`, based at the class of the base point. -/
abbrev coeqObj {X Y : Alg} (f g : X ⟶ Y) : Alg := mkAlg (Quot (coeqRel f g)) (Quot.mk _ (pt Y))

/-- The coequalizing cofork. -/
def coeqCofork {X Y : Alg} (f g : X ⟶ Y) : Cofork f g :=
  Cofork.ofπ (toMk Y (Quot.mk (coeqRel f g)) rfl)
    (hom_ext' fun x => Quot.sound ⟨x, rfl, rfl⟩)

/-- The quotient is the coequalizer. -/
def coeqIsColimit {X Y : Alg} (f g : X ⟶ Y) : IsColimit (coeqCofork f g) :=
  Cofork.IsColimit.mk _
    (fun s => ofMk s.pt (Quot.lift (fn s.π) (by
        rintro _ _ ⟨x, rfl, rfl⟩
        exact congrArg (fun k => fn k x) s.condition)) (fn_base s.π))
    (fun _ => hom_ext' fun _ => rfl)
    (fun s m hm => hom_ext' fun q => by
      induction q using Quot.ind with
      | mk y => exact congrArg (fun k => fn k y) hm)

/-- Every parallel pair of based maps has a coequalizer. -/
scoped instance hasColimit_parallelPair {X Y : Alg} (f g : X ⟶ Y) :
    HasColimit (parallelPair f g) :=
  HasColimit.mk ⟨_, coeqIsColimit f g⟩

/-- Based sets have coequalizers. -/
scoped instance hasCoequalizers : HasCoequalizers Alg :=
  hasCoequalizers_of_hasColimit_parallelPair Alg

end Canon.Models.BasedSetSmash
