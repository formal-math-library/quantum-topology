/-
The functor from the category of open surfaces that a system of discs determines.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.CalabiYauModule
import Canon.Lemmas.ChainFactorization.OpenPresentation.Generation
import Canon.Lemmas.ChainFactorization.OpenPresentation.TheoryValue
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Values

/-!
# The functor of a system of discs

Every chain of open surfaces acts on the morphisms into sequences of intervals by composition with
one morphism. So a system of discs extends to a monoidal dg functor from the category of open
surfaces to the category of chains.

## Main definitions

* `StatementNotions.OpenModuli.Universal.DiscSystem.functor`: the functor.
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension TheoryCalabiYau

section Tensor

variable {R : Type*} [CommRing R] {B : Type*} [Category* B] [Preadditive B] [Linear R B]
  [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

theorem tensorHom_eq_comp {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom f g = tensorHom (𝟙 X) g ≫ tensorHom f (𝟙 Y') := by
  rw [Splitting.tensorHom_comp_zero _ _ (id_mem X), Category.id_comp, Category.comp_id]

theorem tensorHom_id_right {X X' : B} (f : X ⟶ X') (Z : B) :
    tensorHom f (𝟙 Z) = (braiding X Z).hom ≫ tensorHom (𝟙 Z) f ≫ (braiding Z X').hom := by
  have h : tensorHom f (𝟙 Z) ≫ (braiding X' Z).hom = (braiding X Z).hom ≫ tensorHom (𝟙 Z) f := by
    induction f using DirectSum.Decomposition.inductionOn (homDeg X X') with
    | zero => simp
    | homogeneous f =>
      rw [braiding_naturality f.2 (id_mem Z), mul_zero, Int.negOnePow_zero, one_smul]
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, Preadditive.add_comp,
        Preadditive.comp_add, hf, hg]
  rw [← Category.assoc, ← h, Category.assoc, symmetry, Category.comp_id]

end Tensor

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [Field K] [CharZero K] {d : ℤ}

/-- The object with the same boundary type. -/
def baseObj (X : Open K d L) : ChainCategory S K d := ⟨⟨X.obj.boundary, X.property⟩⟩

theorem exists_eq_openObject (X : Open K d L) : ∃ a, X = openObject a := by
  obtain ⟨⟨α⟩, hα⟩ := X
  have h : openBoundary (openIntervals α) = α :=
    OpenClosed.boundary_eq (fromIntervals hα) (fun _ => rfl) fun _ => rfl
  refine ⟨openIntervals α, ?_⟩
  simp only [openObject, h]

/-- **Induction on morphisms of open surfaces**: a property that is kept by sums, multiples and
composition and holds for permutations of intervals and for discs beside intervals holds for every
morphism. -/
theorem open_induction {P : ∀ {X Y : Open K d L}, (X ⟶ Y) → Prop}
    (zero : ∀ X Y : Open K d L, P (0 : X ⟶ Y))
    (add : ∀ {X Y : Open K d L} {φ ψ : X ⟶ Y}, P φ → P ψ → P (φ + ψ))
    (smul : ∀ {X Y : Open K d L} (r : K) {φ : X ⟶ Y}, P φ → P (r • φ))
    (comp : ∀ {X Y Z : Open K d L} {φ : X ⟶ Y} {ψ : Y ⟶ Z}, P φ → P ψ → P (φ ≫ ψ))
    (perm : ∀ {a b : List (L × L)} (σ : IntervalPerm a b), P (permHom σ))
    (disc : ∀ (g : Disc L) (a : List (L × L)), P (discHom g a)) {X Y : Open K d L} (φ : X ⟶ Y) :
    P φ := by
  obtain ⟨a, rfl⟩ := exists_eq_openObject X
  obtain ⟨b, rfl⟩ := exists_eq_openObject Y
  obtain ⟨c⟩ := φ
  refine openChains_induction (P := fun a b c => P (X := openObject a) (Y := openObject b)
    (ObjectProperty.homMk c)) ?_ ?_ ?_ ?_ ?_ ?_ c
  · exact fun a b => zero (openObject a) (openObject b)
  · exact fun {a b x y} hx hy => add (X := openObject a) (Y := openObject b) hx hy
  · exact fun {a b} r {x} hx => smul (X := openObject a) (Y := openObject b) r hx
  · intro a b c l r hl hr h h'
    have e : (ObjectProperty.homMk (chainClass K d l) :
          (openObject a : Open K d L) ⟶ openObject b) ≫
        (ObjectProperty.homMk (chainClass K d r) : (openObject b : Open K d L) ⟶ openObject c) =
          (ObjectProperty.homMk (l.glueSum K d r) : (openObject a : Open K d L) ⟶ openObject c) :=
      InducedCategory.hom_ext (glueChain_chainClass hl hr)
    exact e ▸ comp h h'
  · exact perm
  · exact fun a g => disc g a

/-- The intervals of an object, as a sequence. -/
def toIntervals (X : Open K d L) :
    (baseObj X : ChainCategory S K d) ⟶ sequence (openIntervals X.obj.boundary) :=
  strips (X := baseObj X) (Y := sequence _) (fromIntervals X.property).symm

/-- A sequence of the intervals of an object, as the object. -/
def ofIntervals (X : Open K d L) :
    sequence (openIntervals X.obj.boundary) ⟶ (baseObj X : ChainCategory S K d) :=
  strips (X := sequence _) (Y := baseObj X) (fromIntervals X.property)

theorem ofIntervals_toIntervals (X : Open K d L) :
    ofIntervals X ≫ toIntervals X = 𝟙 (sequence _ : ChainCategory S K d) :=
  (strips_comp (X := sequence _) (Y := baseObj X) (Z := sequence _) _ _).trans
    (congrArg _ (BoundaryIso.self_trans_symm _))

namespace DiscSystem

variable (D : DiscSystem S K d)

/-- The chain `φ` acts by composition with `f`. -/
def Represents {X Y : Open K d L} (φ : X ⟶ Y)
    (f : (sequence (openIntervals X.obj.boundary) : ChainCategory S K d) ⟶
      sequence (openIntervals Y.obj.boundary)) : Prop :=
  ∀ (Z : ChainCategory S K d) (x : (D.values Z).obj (openIntervals X.obj.boundary)),
    valueChains (D.values Z) X.property Y.property φ.hom x = post Z f x

variable {D}

theorem Represents.unique {X Y : Open K d L} {φ : X ⟶ Y}
    {f g : (sequence (openIntervals X.obj.boundary) : ChainCategory S K d) ⟶
      sequence (openIntervals Y.obj.boundary)} (hf : D.Represents φ f) (hg : D.Represents φ g) :
    f = g := by
  have h := (hf _ (𝟙 _, 0)).symm.trans (hg _ (𝟙 _, 0))
  exact (Category.id_comp f).symm.trans ((congrArg Prod.fst h).trans (Category.id_comp g))

theorem represents_zero {X Y : Open K d L} : D.Represents (0 : X ⟶ Y) 0 := fun Z x =>
  (congrArg (fun h => h x) (map_zero (valueChains (D.values Z) X.property Y.property))).trans
    (post_zero x).symm

theorem Represents.add {X Y : Open K d L} {φ ψ : X ⟶ Y}
    {f g : (sequence (openIntervals X.obj.boundary) : ChainCategory S K d) ⟶
      sequence (openIntervals Y.obj.boundary)} (hf : D.Represents φ f) (hg : D.Represents ψ g) :
    D.Represents (φ + ψ) (f + g) := fun Z x =>
  ((congrArg (fun h => h x) (map_add (valueChains (D.values Z) X.property Y.property) φ.hom
    ψ.hom)).trans (congrArg₂ (· + ·) (hf Z x) (hg Z x))).trans (post_add f g x).symm

theorem Represents.smul {X Y : Open K d L} {φ : X ⟶ Y}
    {f : (sequence (openIntervals X.obj.boundary) : ChainCategory S K d) ⟶
      sequence (openIntervals Y.obj.boundary)} (hf : D.Represents φ f) (r : K) :
    D.Represents (r • φ) (r • f) := fun Z x =>
  ((congrArg (fun h => h x) (map_smul (valueChains (D.values Z) X.property Y.property) r
    φ.hom)).trans (congrArg (r • ·) (hf Z x))).trans (post_smul r f x).symm

theorem Represents.comp {X Y Z : Open K d L} {φ : X ⟶ Y} {ψ : Y ⟶ Z}
    {f : (sequence (openIntervals X.obj.boundary) : ChainCategory S K d) ⟶
      sequence (openIntervals Y.obj.boundary)}
    {g : (sequence (openIntervals Y.obj.boundary) : ChainCategory S K d) ⟶
      sequence (openIntervals Z.obj.boundary)} (hf : D.Represents φ f) (hg : D.Represents ψ g) :
    D.Represents (φ ≫ ψ) (f ≫ g) := fun W x =>
  (valueChains_glueChain (D.values W) X.property Y.property Z.property φ.hom ψ.hom x).trans
    ((congrArg _ (hf W x)).trans ((hg W _).trans (post_post f g x)))

/-- The strips of an identification are represented by the strips. -/
theorem represents_relabelHom {X Y : Open K d L} (e : BoundaryIso X.obj.boundary Y.obj.boundary) :
    D.Represents (relabelHom e) (perm e.intervalPerm) := fun Z x =>
  valueChains_relabelling (D.values Z) X.property Y.property e x

/-- A disc beside intervals. -/
theorem represents_discHom (g : Disc L) (a : List (L × L)) :
    D.Represents (X := openObject (a ++ g.source)) (Y := openObject (a ++ g.target)) (discHom g a)
      (same (openIntervals_openBoundary _) ≫ ((g.weight : K) • beside a (D.disc g)) ≫
        same (openIntervals_openBoundary _).symm) := fun Z x => by
  have hx : (D.values Z).perm (IntervalPerm.ofEq (openIntervals_openBoundary _).symm)
      (post Z (same (openIntervals_openBoundary _)) x) = x :=
    (post_post _ _ x).trans ((congrArg (fun f => post Z f x) (same_same _ _)).trans (post_id x))
  have h := valueChains_cellBeside (D.values Z) g a
    (post Z (same (openIntervals_openBoundary _)) x)
  rw [hx] at h
  exact h.trans (post_comp_smul_comp g.weight _ _ _ x).symm

variable (D) in
/-- Every chain is represented by a morphism. -/
theorem exists_represents {X Y : Open K d L} (φ : X ⟶ Y) : ∃ f, D.Represents φ f := by
  induction φ using open_induction with
  | zero => exact ⟨0, represents_zero⟩
  | add hf hg => exact ⟨_, hf.choose_spec.add hg.choose_spec⟩
  | smul r hf => exact ⟨_, hf.choose_spec.smul r⟩
  | comp hf hg => exact ⟨_, hf.choose_spec.comp hg.choose_spec⟩
  | @perm a b σ =>
    exact ⟨_, represents_relabelHom (X := openObject a) (Y := openObject b) σ.boundaryIso⟩
  | disc g a => exact ⟨_, represents_discHom g a⟩

variable (D) in
/-- The morphism of a chain. -/
def value {X Y : Open K d L} (φ : X ⟶ Y) : (baseObj X : ChainCategory S K d) ⟶ baseObj Y :=
  toIntervals X ≫ (D.exists_represents φ).choose ≫ ofIntervals Y

theorem Represents.value_eq {X Y : Open K d L} {φ : X ⟶ Y}
    {f : (sequence (openIntervals X.obj.boundary) : ChainCategory S K d) ⟶
      sequence (openIntervals Y.obj.boundary)} (hf : D.Represents φ f) :
    D.value φ = toIntervals X ≫ f ≫ ofIntervals Y := by
  rw [value, (D.exists_represents φ).choose_spec.unique hf]

theorem value_add {X Y : Open K d L} (φ ψ : X ⟶ Y) : D.value (φ + ψ) = D.value φ + D.value ψ := by
  obtain ⟨f, hf⟩ := D.exists_represents φ
  obtain ⟨g, hg⟩ := D.exists_represents ψ
  rw [hf.value_eq, hg.value_eq, (hf.add hg).value_eq, Preadditive.add_comp, Preadditive.comp_add]

theorem value_smul {X Y : Open K d L} (r : K) (φ : X ⟶ Y) : D.value (r • φ) = r • D.value φ := by
  obtain ⟨f, hf⟩ := D.exists_represents φ
  rw [hf.value_eq, (hf.smul r).value_eq, Linear.smul_comp, Linear.comp_smul]

theorem value_zero {X Y : Open K d L} : D.value (0 : X ⟶ Y) = 0 := by
  rw [represents_zero.value_eq, Limits.zero_comp, Limits.comp_zero]

theorem value_comp {X Y Z : Open K d L} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    D.value (φ ≫ ψ) = D.value φ ≫ D.value ψ := by
  obtain ⟨f, hf⟩ := D.exists_represents φ
  obtain ⟨g, hg⟩ := D.exists_represents ψ
  rw [hf.value_eq, hg.value_eq, (hf.comp hg).value_eq]
  simp only [Category.assoc]
  rw [← Category.assoc (ofIntervals Y), ofIntervals_toIntervals, Category.id_comp]

theorem value_relabelHom {X Y : Open K d L} (e : BoundaryIso X.obj.boundary Y.obj.boundary) :
    D.value (relabelHom e) = strips (X := baseObj X) (Y := baseObj Y) e := by
  rw [(represents_relabelHom e).value_eq]
  refine (congrArg (toIntervals X ≫ ·) (strips_comp (X := sequence _) (Y := sequence _)
    (Z := baseObj Y) e.intervalPerm.boundaryIso (fromIntervals Y.property))).trans
      ((strips_comp (X := baseObj X) (Y := sequence _) (Z := baseObj Y)
        (fromIntervals X.property).symm _).trans (congrArg _ ?_))
  exact boundaryIso_ext X.property fun o => rfl

theorem Represents.mem {X Y : Open K d L} {φ : X ⟶ Y} {n : ℤ} (hφ : φ ∈ homDeg X Y n)
    {f : (sequence (openIntervals X.obj.boundary) : ChainCategory S K d) ⟶
      sequence (openIntervals Y.obj.boundary)} (hf : D.Represents φ f) : f ∈ homDeg _ _ n := by
  let Z : ChainCategory S K d := sequence (openIntervals X.obj.boundary)
  have h : valueChains (D.values Z) X.property Y.property φ.hom (𝟙 Z, 0) ∈
      (double (homFamily Z)).deg _ (0 + n) :=
    valueChains_mem (D.values Z) X.property Y.property hφ (p := 0) ⟨id_mem Z, zero_mem _⟩
  rw [hf Z (𝟙 Z, 0), zero_add] at h
  exact (Category.id_comp f) ▸ h.1

theorem Represents.differential {X Y : Open K d L} {φ : X ⟶ Y} {n : ℤ} (hφ : φ ∈ homDeg X Y n)
    {f : (sequence (openIntervals X.obj.boundary) : ChainCategory S K d) ⟶
      sequence (openIntervals Y.obj.boundary)} (hf : D.Represents φ f) :
    D.Represents (ChainDGCategory.d X Y φ) (ChainDGCategory.d _ _ f) := fun Z x => by
  have h := d_valueChains (D.values Z) X.property Y.property hφ x
  refine add_left_cancel (a := n.negOnePow • post Z f ((double (homFamily Z)).d _ x)) (Eq.trans ?_
    (d_post (hf.mem hφ) x))
  refine Eq.trans ?_ (h.symm.trans (congrArg ((double (homFamily Z)).d _) (hf Z x)))
  exact (add_comm _ _).trans (congrArg (fun y => valueChains (D.values Z) X.property Y.property
    (ChainDGCategory.d X Y φ).hom x + n.negOnePow • y) (hf Z _).symm)

theorem toIntervals_mem (X : Open K d L) : (toIntervals X : (baseObj X : ChainCategory S K d) ⟶ _) ∈
    homDeg _ _ 0 :=
  strips_mem (X := baseObj X) (Y := sequence _) _

theorem ofIntervals_mem (X : Open K d L) : (ofIntervals X : _ ⟶ (baseObj X : ChainCategory S K d)) ∈
    homDeg _ _ 0 :=
  strips_mem (X := sequence _) (Y := baseObj X) _

theorem value_mem {X Y : Open K d L} {φ : X ⟶ Y} {n : ℤ} (hφ : φ ∈ homDeg X Y n) :
    D.value φ ∈ homDeg _ _ n := by
  obtain ⟨f, hf⟩ := D.exists_represents φ
  rw [hf.value_eq]
  simpa using comp_mem (toIntervals_mem X) (comp_mem (hf.mem hφ) (ofIntervals_mem Y))

theorem value_d {X Y : Open K d L} (φ : X ⟶ Y) :
    D.value (ChainDGCategory.d X Y φ) = ChainDGCategory.d _ _ (D.value φ) := by
  have ht : ChainDGCategory.d _ _ (toIntervals X : (baseObj X : ChainCategory S K d) ⟶ _) = 0 :=
    d_strips (X := baseObj X) (Y := sequence _) _
  have ho : ChainDGCategory.d _ _ (ofIntervals Y : _ ⟶ (baseObj Y : ChainCategory S K d)) = 0 :=
    d_strips (X := sequence _) (Y := baseObj Y) _
  induction φ using DirectSum.Decomposition.inductionOn (homDeg X Y) with
  | zero => rw [map_zero, value_zero, map_zero]
  | homogeneous φ =>
    obtain ⟨f, hf⟩ := D.exists_represents φ.1
    rw [hf.value_eq, (hf.differential φ.2).value_eq, ← Category.assoc _ f,
      d_comp _ (ofIntervals_mem Y), ho, Limits.comp_zero, zero_add, Int.negOnePow_zero, one_smul,
      d_comp _ (hf.mem φ.2), ht, Limits.zero_comp, smul_zero, add_zero, Category.assoc]
  | add φ ψ hφ hψ => rw [map_add, value_add, hφ, hψ, value_add, map_add]

omit D in
theorem same_conj {a b a' b' : List (L × L)} {h : a = a'} {h' : b = b'}
    (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    same h ≫ (same h.symm ≫ f ≫ same h') ≫ same h'.symm = f := by
  subst h h'
  simp only [same_rfl, Category.id_comp, Category.comp_id]

theorem value_permHom {a b : List (L × L)} (σ : IntervalPerm a b) : D.value (permHom σ) = perm σ :=
  value_relabelHom (X := openObject a) (Y := openObject b) σ.boundaryIso

theorem value_appendHom (a b : List (L × L)) : D.value (appendHom a b) = join a b :=
  value_relabelHom (X := tensorObj (openObject a) (openObject b)) (Y := openObject (a ++ b))
    (appendIso a b)

theorem value_discHom (g : Disc L) (a : List (L × L)) :
    D.value (discHom g a) = (g.weight : K) • beside a (D.disc g) := by
  have ht : ∀ a : List (L × L), toIntervals (openObject a) =
      (same (openIntervals_openBoundary a).symm : (sequence a : ChainCategory S K d) ⟶ _) :=
    fun a => congrArg strips (boundaryIso_ext rfl fun o => rfl)
  have ho : ∀ a : List (L × L), ofIntervals (openObject a) =
      (same (openIntervals_openBoundary a) : _ ⟶ (sequence a : ChainCategory S K d)) := fun a =>
    congrArg strips (boundaryIso_ext rfl fun o => rfl)
  refine (represents_discHom g a).value_eq.trans ((congrArg₂ (fun p q => p ≫ (_ ≫ _ ≫ _) ≫ q)
    (ht _) (ho _)).trans (same_conj _))

omit D in
theorem tensorHom_smul_beside_join {a b c e : List (L × L)} (r : K)
    (f : (sequence a : ChainCategory S K d) ⟶ sequence b) :
    tensorHom (𝟙 (sequence c)) (r • beside e f) ≫ join c (e ++ b) =
      (join c (e ++ a) ≫ perm (IntervalPerm.ofEq (List.append_assoc c e a).symm)) ≫
        (r • beside (c ++ e) f) ≫ perm (IntervalPerm.ofEq (List.append_assoc c e b)) := by
  rw [map_smul, Linear.smul_comp, ← join_beside, beside_beside]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]

theorem value_tensorHom_id_discHom (c : List (L × L)) (g : Disc L) (a : List (L × L)) :
    D.value (tensorHom (𝟙 (openObject c)) (discHom g a)) =
      tensorHom (𝟙 (sequence c)) (D.value (discHom g a)) := by
  have h := congrArg D.value (tensorHom_discHom (K := K) (d := d) g c a)
  simp only [value_comp, value_permHom, value_appendHom, value_discHom] at h
  refine eq_of_comp_join (h.trans (Eq.trans ?_ (congrArg (fun f => tensorHom (𝟙 (sequence c)) f ≫
    join c (a ++ g.target)) (value_discHom g a)).symm))
  exact (tensorHom_smul_beside_join _ _).symm

theorem value_tensorHom_id {X Y : Open K d L} (Z : Open K d L) (φ : X ⟶ Y) :
    D.value (tensorHom (𝟙 Z) φ) = tensorHom (𝟙 (baseObj Z)) (D.value φ) := by
  obtain ⟨e, rfl⟩ := exists_eq_openObject Z
  induction φ using open_induction with
  | zero =>
    rw [map_zero, value_zero, value_zero, map_zero]
    rfl
  | add hf hg =>
    rw [map_add, value_add, value_add, map_add, hf, hg]
    rfl
  | smul r hf =>
    rw [map_smul, value_smul, value_smul, map_smul, hf]
    rfl
  | @comp X Y Z φ ψ hf hg =>
    have h : tensorHom (𝟙 (openObject e)) (φ ≫ ψ) =
        tensorHom (𝟙 (openObject e)) φ ≫ tensorHom (𝟙 (openObject e)) ψ := by
      rw [Splitting.tensorHom_comp_zero _ _ (id_mem _), Category.id_comp]
    rw [h, value_comp, value_comp, hf, hg]
    exact tensorHom_id_comp _ _
  | @perm a b σ =>
    refine (congrArg D.value ((congrArg (fun f => tensorHom f (permHom σ))
      (relabelHom_refl (openObject e)).symm).trans (tensorHom_relabelHom
        (X := openObject e) (X' := openObject e) (Y := openObject a) (Y' := openObject b)
          _ _))).trans ((value_relabelHom _).trans ?_)
    rw [value_permHom]
    exact (tensorHom_strips (X := sequence e) (X' := sequence e) (Y := sequence a)
      (Y' := sequence b) (BoundaryIso.refl _) σ.boundaryIso).symm
  | disc g a => exact value_tensorHom_id_discHom e g a

theorem value_braiding (X Y : Open K d L) :
    D.value (braiding X Y).hom = (braiding (baseObj X) (baseObj Y)).hom :=
  value_relabelHom (X := tensorObj X Y) (Y := tensorObj Y X)
    (BoundaryIso.swap X.obj.boundary Y.obj.boundary)

theorem value_associator (X Y Z : Open K d L) : D.value (associator X Y Z).hom =
    (associator (baseObj X) (baseObj Y) (baseObj Z)).hom :=
  value_relabelHom (X := tensorObj (tensorObj X Y) Z) (Y := tensorObj X (tensorObj Y Z))
    (BoundaryIso.assoc X.obj.boundary Y.obj.boundary Z.obj.boundary)

theorem value_id (X : Open K d L) : D.value (𝟙 X) = 𝟙 (baseObj X) :=
  (congrArg D.value (relabelHom_refl X).symm).trans (value_relabelHom _)

theorem value_tensorHom {X X' Y Y' : Open K d L} (φ : X ⟶ X') (ψ : Y ⟶ Y') :
    D.value (tensorHom φ ψ) = tensorHom (D.value φ) (D.value ψ) := by
  have h : D.value (tensorHom φ (𝟙 Y')) = tensorHom (D.value φ) (𝟙 (baseObj Y')) := by
    rw [tensorHom_id_right, value_comp, value_comp, value_braiding, value_braiding,
      value_tensorHom_id, tensorHom_id_right]
    rfl
  rw [tensorHom_eq_comp, value_comp, value_tensorHom_id, h]
  exact (tensorHom_eq_comp _ _).symm

variable (D) in
/-- **The functor of a system of discs.** -/
def functor : DGSymmetricMonoidalFunctor K (Open K d L) (ChainCategory S K d) where
  obj := baseObj
  map := D.value
  map_id := value_id
  map_comp := value_comp
  map_add := value_add
  map_smul := value_smul
  map_mem := value_mem
  map_d := value_d
  μ X Y := 𝟙 (tensorObj (baseObj X) (baseObj Y))
  μ_mem _ _ := (closedDegZero _).id_mem _
  μ_natural φ ψ := (Category.comp_id _).trans
    ((value_tensorHom φ ψ).symm.trans (Category.id_comp _).symm)
  associativity X Y Z := by
    let x : ChainCategory S K d := baseObj X
    let y : ChainCategory S K d := baseObj Y
    let z : ChainCategory S K d := baseObj Z
    refine (congrArg₂ (fun f g => f ≫ 𝟙 (tensorObj (tensorObj x y) z) ≫ g) (tensorHom_id _ z)
      (value_associator X Y Z)).trans (Eq.trans ?_ (congrArg (fun f => (associator x y z).hom ≫ f ≫
        𝟙 (tensorObj x (tensorObj y z))) (tensorHom_id x _)).symm)
    rw [Category.id_comp, Category.comp_id, Category.comp_id]
    exact Category.id_comp _
  symmetry X Y := (Category.comp_id _).trans
    ((value_braiding X Y).symm.trans (Category.id_comp _).symm)

variable (D) in
/-- The comparison maps are identities. -/
def splitting : Splitting D.functor where
  ν X Y := 𝟙 (tensorObj (baseObj X) (baseObj Y))
  ν_mem _ _ := (closedDegZero _).id_mem _
  μ_ν _ _ := Category.comp_id _
  ν_μ _ _ := Category.comp_id _

variable (D) in
theorem surjective_functor_obj : Function.Surjective D.functor.obj :=
  fun X => ⟨⟨⟨X.boundary.1⟩, X.boundary.2⟩, rfl⟩

theorem functor_map_discHom (g : Disc L) (a : List (L × L)) :
    D.functor.map (discHom g a) = (g.weight : K) • beside a (D.disc g) :=
  value_discHom g a

end DiscSystem

end StatementNotions.OpenModuli.Universal

end
