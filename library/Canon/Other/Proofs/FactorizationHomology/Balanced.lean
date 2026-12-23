import Canon.Other.Proofs.Category.BalancedBraided
import Canon.Other.Proofs.Category.PresentableLinearCategory
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Factorization homology with coefficients in a balanced braided category

A cocone on an oriented surface: for every family of embedded discs a functor of as many variables,
transported along isotopies, with splitting of a disc given by the tensor product. The associator,
the braiding and the twist are the motions of small discs.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] {E : Type uE} [Category.{vE} E] {M : Type uM} [TopologicalSpace M]

namespace DiscTuple

variable (A)

/-- The two first entries of a tuple replaced by their tensor product. -/
def merge (r : ℕ) : (Fin (r + 2) → A) ⥤ (Fin (r + 1) → A) where
  obj X := Fin.cons (X 0 ⊗ X 1) fun i => X i.succ.succ
  map {_ _} f := fun i => Fin.cases (f 0 ⊗ₘ f 1) (fun j => f j.succ.succ) i
  map_id X := by funext i; induction i using Fin.cases <;> simp <;> rfl
  map_comp f g := by
    funext i
    induction i using Fin.cases with
    | zero => exact (MonoidalCategory.tensorHom_comp_tensorHom (f 0) (f 1) (g 0) (g 1)).symm
    | succ i => rfl

/-- The unit put before a tuple. -/
def addUnit (r : ℕ) : (Fin r → A) ⥤ (Fin (r + 1) → A) where
  obj X := Fin.cons (𝟙_ A) X
  map {X Y} f := fun i => Fin.cases (𝟙 (𝟙_ A)) (fun j => f j) i
  map_id X := by funext i; induction i using Fin.cases <;> simp <;> rfl
  map_comp f g := by
    funext i
    induction i using Fin.cases with
    | zero => exact (Category.comp_id _).symm
    | succ i => rfl

/-- The entries renumbered. -/
abbrev relabel {r : ℕ} (τ : Equiv.Perm (Fin r)) : (Fin r → A) ⥤ (Fin r → A) :=
  Pi.comap (fun _ => A) τ

variable {A}

omit [BraidedCategory A] in
theorem merge_fixFirst {r : ℕ} (τ : Equiv.Perm (Fin r)) (X : Fin (r + 2) → A) :
    (merge A r).obj (X ∘ fixFirst (fixFirst τ)) = (merge A r).obj X ∘ fixFirst τ := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp [merge]

omit [BraidedCategory A] in
theorem addUnit_fixFirst {r : ℕ} (τ : Equiv.Perm (Fin r)) (X : Fin r → A) :
    (Fin.cons (𝟙_ A) (X ∘ τ) : Fin (r + 1) → A) = Fin.cons (𝟙_ A) X ∘ fixFirst τ := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp

section Exchange

variable {r : ℕ} (a b c d : A) (T : Fin r → A)

omit [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

theorem cons_swapFirst :
    (Fin.cons a (Fin.cons b T) : Fin (r + 2) → A) = Fin.cons b (Fin.cons a T) ∘ swapFirst r :=
  funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

theorem cons_swapOuter :
    (Fin.cons a (Fin.cons b (Fin.cons c T)) : Fin (r + 3) → A) =
      Fin.cons c (Fin.cons b (Fin.cons a T)) ∘ swapOuter r :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem cons_rotateThree :
    (Fin.cons a (Fin.cons b (Fin.cons c T)) : Fin (r + 3) → A) =
      Fin.cons b (Fin.cons c (Fin.cons a T)) ∘ rotateThree r :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem cons_reverseFour :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T))) : Fin (r + 4) → A) =
      Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T))) ∘ reverseFour r :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))

end Exchange

/-- An isomorphism of the first entry, as one of tuples. -/
def consIso {r : ℕ} {a b : A} (f : a ≅ b) (T : Fin r → A) :
    (Fin.cons a T : Fin (r + 1) → A) ≅ Fin.cons b T :=
  Pi.isoMk fun i => Fin.cases f (fun _ => Iso.refl _) i

open scoped Classical in
/-- The tuples which differ from a given one at one place only, as a functor of the entry there. -/
def update {r : ℕ} (X : Fin r → A) (i : Fin r) : A ⥤ (Fin r → A) where
  obj a := Function.update X i a
  map {a b} f := fun j =>
    if h : j = i then
      eqToHom (by rw [h, Function.update_self]) ≫ f ≫ eqToHom (by rw [h, Function.update_self])
    else eqToHom (by rw [Function.update_of_ne h, Function.update_of_ne h])
  map_id a := by
    funext j
    by_cases h : j = i <;> simp [h]
  map_comp f g := by
    funext j
    by_cases h : j = i <;> simp [h]

end DiscTuple

variable (A E) in
/-- A functor of `r` variables for all embeddings of `r` discs, functorial in their isotopies. -/
abbrev DiscValue (o : SurfaceOrientation M) :=
  ∀ r, FundamentalGroupoid (DiscEmbeddings o r) ⥤ (Fin r → A) ⥤ E

namespace DiscValue

variable {o : SurfaceOrientation M} {V : DiscValue A E o} {r : ℕ}

/-- The value at embedded discs and objects in them. -/
abbrev obj (V : DiscValue A E o) (e : DiscEmbeddings o r) (X : Fin r → A) : E :=
  ((V r).obj ⟨e⟩).obj X

/-- Values at equal discs and objects. -/
def cast (V : DiscValue A E o) {e e' : DiscEmbeddings o r} {X X' : Fin r → A} (he : e = e')
    (hX : X = X') : V.obj e X ≅ V.obj e' X' :=
  eqToIso (by rw [he, hX])

/-- Transport along an isotopy class. -/
def transport (V : DiscValue A E o) {e e' : DiscEmbeddings o r} (p : Path e e') (X : Fin r → A) :
    V.obj e X ≅ V.obj e' X :=
  ((V r).mapIso (asIso (X := FundamentalGroupoid.mk e) (Y := ⟨e'⟩)
    (Path.Homotopic.Quotient.mk p))).app X

/-- Isomorphic objects at the same discs. -/
def mapIso (V : DiscValue A E o) (e : DiscEmbeddings o r) {X X' : Fin r → A} (f : X ≅ X') :
    V.obj e X ≅ V.obj e X' :=
  ((V r).obj ⟨e⟩).mapIso f

/-- Renumbering at one family of discs. -/
def relabelAt {τ : Equiv.Perm (Fin r)}
    (R : FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ V r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ) ≅ V r)
    (e : DiscEmbeddings o r) (X : Fin r → A) :
    V.obj ((DiscConfiguration.relabel τ).precomp e) (X ∘ τ) ≅ V.obj e X :=
  (R.app ⟨e⟩).app X

/-- Splitting at one family of discs. -/
def fuseAt (S : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ V (r + 2) ≅
      V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r))
    (e : DiscEmbeddings o (r + 1)) (X : Fin (r + 2) → A) :
    V.obj ((DiscConfiguration.pair r).precomp e) X ≅ V.obj e ((DiscTuple.merge A r).obj X) :=
  ((S r).app ⟨e⟩).app X

/-- Forgetting at one family of discs. -/
def unitAt (U : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ V r ≅
      V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r))
    (e : DiscEmbeddings o (r + 1)) (X : Fin r → A) :
    V.obj ((DiscConfiguration.drop r).precomp e) X ≅ V.obj e (Fin.cons (𝟙_ A) X) :=
  ((U r).app ⟨e⟩).app X

/-- Transport along a motion of small discs between two given ends. -/
def transportMotion (V : DiscValue A E o) {s : ℕ} (m : DiscMotion s r) (e : DiscEmbeddings o r)
    {x y : DiscEmbeddings o s} (hx : (m.config 0).precomp e = x)
    (hy : (m.config 1).precomp e = y) (X : Fin s → A) : V.obj x X ≅ V.obj y X :=
  V.transport (m.path e hx hy) X

end DiscValue

section Laws

variable [BalancedBraided A] [Preadditive A] [Linear k A] [Preadditive E] [Linear k E]

variable (k A E) in
/-- A cocone on an oriented surface for coefficients in a balanced braided category `A`: functors of
`r` variables on the embeddings of `r` discs, functorial in isotopies, with isomorphisms for
renumbering the discs, splitting the first disc and forgetting it at the unit. The functors
are colimit preserving and linear in each variable, renumberings compose and commute with splitting
and forgetting, operations in two discs commute, and the motions of small discs act as the
structure of `A`: straightening three discs as the associator, growing a half disc as a unitor, an
anticlockwise half turn of two discs as the braiding and an anticlockwise full turn of one disc as
the twist.


-/
structure DiscCocone (o : SurfaceOrientation M) where
  /-- The functor of as many variables as there are discs, and its transport along isotopies. -/
  value : DiscValue A E o
  /-- The discs renumbered. -/
  relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)),
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ value r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ) ≅ value r
  /-- Two discs in the first one take the tensor product. -/
  fuse : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ value (r + 2) ≅
    value (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r)
  /-- An empty first disc takes the unit. -/
  unit : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ value r ≅
    value (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r)
  preservesColimits : ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) (i : Fin r),
    PreservesColimitsOfSize.{v, v} (DiscTuple.update X i ⋙ (value r).obj ⟨e⟩)
  additive : ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) (i : Fin r),
    (DiscTuple.update X i ⋙ (value r).obj ⟨e⟩).Additive
  linear : ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) (i : Fin r),
    haveI := additive e X i
    (DiscTuple.update X i ⋙ (value r).obj ⟨e⟩).Linear k
  relabel_one : ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A),
    DiscValue.relabelAt (relabel 1) e X =
      value.cast (DiscConfiguration.relabel_one_precomp e) rfl
  relabel_mul : ∀ {r : ℕ} (τ τ' : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) (X : Fin r → A),
    DiscValue.relabelAt (relabel (τ * τ')) e X =
      value.cast (DiscConfiguration.relabel_mul_precomp τ τ' e) rfl ≪≫
        DiscValue.relabelAt (relabel τ') _ (X ∘ τ) ≪≫ DiscValue.relabelAt (relabel τ) e X
  fuse_relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o (r + 1))
    (X : Fin (r + 2) → A),
    DiscValue.relabelAt (relabel (fixFirst (fixFirst τ))) _ X ≪≫ DiscValue.fuseAt fuse e X =
      value.cast (DiscConfiguration.pair_relabel τ e) rfl ≪≫
        DiscValue.fuseAt fuse _ _ ≪≫
        value.cast rfl (DiscTuple.merge_fixFirst τ X) ≪≫
        DiscValue.relabelAt (relabel (fixFirst τ)) e _
  unit_relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o (r + 1))
    (X : Fin r → A),
    DiscValue.relabelAt (relabel τ) _ X ≪≫ DiscValue.unitAt unit e X =
      value.cast (DiscConfiguration.drop_relabel τ e) rfl ≪≫
        DiscValue.unitAt unit _ _ ≪≫
        value.cast rfl (DiscTuple.addUnit_fixFirst τ X) ≪≫
        DiscValue.relabelAt (relabel (fixFirst τ)) e _
  fuse_fuse : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 2)) (a b c d : A) (T : Fin r → A),
    DiscValue.fuseAt fuse _ (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T)))) ≪≫
      value.cast rfl (X' := Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      DiscValue.relabelAt (relabel (swapOuter r)) _ _ ≪≫
      DiscValue.fuseAt fuse e (Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T))) =
      value.cast (DiscConfiguration.pair_pair e)
        (X' := Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T))) ∘ reverseFour r)
        (DiscTuple.cons_reverseFour _ _ _ _ _) ≪≫
      DiscValue.relabelAt (relabel (reverseFour r)) _ _ ≪≫
      DiscValue.fuseAt fuse _ _ ≪≫
      value.cast rfl (X' := Fin.cons a (Fin.cons b (Fin.cons (d ⊗ c) T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      DiscValue.relabelAt (relabel (swapOuter r)) _ _ ≪≫
      DiscValue.fuseAt fuse _ _ ≪≫
      value.cast rfl (X' := Fin.cons (d ⊗ c) (Fin.cons (a ⊗ b) T) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫
      DiscValue.relabelAt (relabel (swapFirst r)) e _
  unit_unit : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 2)) (T : Fin r → A),
    DiscValue.unitAt unit _ T ≪≫ DiscValue.unitAt unit e _ =
      value.cast (DiscConfiguration.drop_drop e) rfl ≪≫
        DiscValue.unitAt unit _ T ≪≫ DiscValue.unitAt unit _ _ ≪≫
        value.cast rfl
          (X' := Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (relabel (swapFirst r)) e _
  fuse_unit : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 2)) (a b : A) (T : Fin r → A),
    DiscValue.fuseAt fuse _ (Fin.cons a (Fin.cons b T)) ≪≫ DiscValue.unitAt unit _ _ ≪≫
        value.cast rfl
          (X' := Fin.cons (a ⊗ b) (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
            (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (relabel (swapFirst r)) e _ =
      value.cast (DiscConfiguration.pair_drop e)
          (X' := Fin.cons b (Fin.cons a T) ∘ swapFirst r) (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (relabel (swapFirst r)) _ _ ≪≫ DiscValue.unitAt unit _ _ ≪≫
        value.cast rfl
          (X' := Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T)) ∘ swapOuter r)
            (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
        DiscValue.relabelAt (relabel (swapOuter r)) _ _ ≪≫
        DiscValue.fuseAt fuse e (Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T)))
  fuse_assoc : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a b c : A) (T : Fin r → A),
    DiscValue.fuseAt fuse _ (Fin.cons a (Fin.cons b (Fin.cons c T))) ≪≫
        DiscValue.fuseAt fuse e (Fin.cons (a ⊗ b) (Fin.cons c T)) ≪≫
        value.mapIso e (DiscTuple.consIso (α_ a b c) T) =
      value.transportMotion (DiscMotion.assoc r) e (DiscMotion.assoc_zero e)
          (DiscMotion.assoc_one e) _ ≪≫
        value.cast rfl
          (X' := Fin.cons b (Fin.cons c (Fin.cons a T)) ∘ rotateThree r)
            (DiscTuple.cons_rotateThree _ _ _ _) ≪≫
        DiscValue.relabelAt (relabel (rotateThree r)) _ _ ≪≫
        DiscValue.fuseAt fuse _ _ ≪≫
        value.cast rfl (X' := Fin.cons a (Fin.cons (b ⊗ c) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (relabel (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt fuse e (Fin.cons a (Fin.cons (b ⊗ c) T))
  fuse_unit_left : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a : A) (T : Fin r → A),
    DiscValue.unitAt unit _ (Fin.cons a T) ≪≫
        DiscValue.fuseAt fuse e (Fin.cons (𝟙_ A) (Fin.cons a T)) ≪≫
        value.mapIso e (DiscTuple.consIso (λ_ a) T) =
      value.transportMotion (DiscMotion.grow r 1 norm_one) e
        (DiscMotion.grow_one_zero e) (DiscMotion.grow_one 1 norm_one e) _
  fuse_unit_right : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a : A) (T : Fin r → A),
    DiscValue.unitAt unit _ (Fin.cons a T) ≪≫
        value.cast rfl
          (X' := Fin.cons a (Fin.cons (𝟙_ A) T) ∘ swapFirst r) (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (relabel (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt fuse e (Fin.cons a (Fin.cons (𝟙_ A) T)) ≪≫
        value.mapIso e (DiscTuple.consIso (ρ_ a) T) =
      value.transportMotion (DiscMotion.grow r (-1) (by simp)) e
        (DiscMotion.grow_neg_one_zero e) (DiscMotion.grow_one (-1) (by simp) e) _
  fuse_braiding : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a b : A) (T : Fin r → A),
    DiscValue.fuseAt fuse e (Fin.cons a (Fin.cons b T)) ≪≫
        value.mapIso e (DiscTuple.consIso (β_ a b) T) =
      value.transportMotion (DiscMotion.halfTurn r) e (DiscMotion.halfTurn_zero e)
          (DiscMotion.halfTurn_one e) _ ≪≫
        value.cast rfl (X' := Fin.cons b (Fin.cons a T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (relabel (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt fuse e (Fin.cons b (Fin.cons a T))
  turn_twist : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a : A) (T : Fin r → A),
    value.transportMotion (DiscMotion.fullTurn r) e (DiscMotion.fullTurn_zero e)
        (DiscMotion.fullTurn_one e) (Fin.cons a T) =
      value.mapIso e (DiscTuple.consIso (BalancedBraided.twist a) T)

namespace DiscCocone

variable {o : SurfaceOrientation M}

/-- A morphism between two cocones with the same category of values, which is an invertible
modification: isomorphisms of the values, natural in isotopies, which commute with renumbering,
splitting and forgetting.


-/
@[ext]
structure Hom (σ σ' : DiscCocone k A E o) where
  /-- The isomorphisms of the values. -/
  iso : ∀ r, σ.value r ≅ σ'.value r
  relabel_comm : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)), (σ.relabel τ).hom ≫ (iso r).hom =
    Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp)
      (Functor.whiskerRight (iso r).hom
        ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ))) ≫ (σ'.relabel τ).hom
  fuse_comm : ∀ r, (σ.fuse r).hom ≫ Functor.whiskerRight (iso (r + 1)).hom
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r)) =
    Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.pair r).precomp)
      (iso (r + 2)).hom ≫ (σ'.fuse r).hom
  unit_comm : ∀ r, (σ.unit r).hom ≫ Functor.whiskerRight (iso (r + 1)).hom
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r)) =
    Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.drop r).precomp)
      (iso r).hom ≫ (σ'.unit r).hom

/-- The category of cocones on an oriented surface with given coefficients and values, with their
isomorphisms. -/
instance : Category (DiscCocone k A E o) where
  Hom := Hom
  id σ :=
    { iso := fun _ => Iso.refl _
      relabel_comm := fun τ => by simp
      fuse_comm := fun r => by simp
      unit_comm := fun r => by simp }
  comp f g :=
    { iso := fun r => f.iso r ≪≫ g.iso r
      relabel_comm := fun τ => by
        simp only [Iso.trans_hom, Functor.whiskerRight_comp, Functor.whiskerLeft_comp,
          Category.assoc]
        rw [← g.relabel_comm τ, ← Category.assoc, f.relabel_comm τ, Category.assoc]
      fuse_comm := fun r => by
        simp only [Iso.trans_hom, Functor.whiskerRight_comp, Functor.whiskerLeft_comp,
          Category.assoc]
        rw [← g.fuse_comm r, ← Category.assoc, f.fuse_comm r, Category.assoc]
      unit_comm := fun r => by
        simp only [Iso.trans_hom, Functor.whiskerRight_comp, Functor.whiskerLeft_comp,
          Category.assoc]
        rw [← g.unit_comm r, ← Category.assoc, f.unit_comm r, Category.assoc] }
  id_comp f := Hom.ext (funext fun r => Iso.refl_trans _)
  comp_id f := Hom.ext (funext fun r => Iso.trans_refl _)
  assoc f g h := Hom.ext (funext fun r => Iso.trans_assoc _ _ _)

universe vE' uE'

variable {E' : Type uE'} [Category.{vE'} E'] (Φ : E ⥤ E')

/-- The values of a cocone followed by a functor. -/
abbrev postcompValue (V : DiscValue A E o) : DiscValue A E' o :=
  fun r => V r ⋙ (Functor.whiskeringRight _ _ _).obj Φ

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
theorem postcompValue_cast (V : DiscValue A E o) {r : ℕ} {e e' : DiscEmbeddings o r}
    {X X' : Fin r → A} (he : e = e') (hX : X = X') :
    DiscValue.cast (postcompValue Φ V) he hX = Φ.mapIso (V.cast he hX) := by
  subst he hX
  exact Iso.ext (Φ.map_id _).symm

omit [Preadditive E] in
theorem trans_eq_mapIso {X Y Z : E} {f : X ≅ Y} {g : Y ≅ Z} {f' : Φ.obj X ≅ Φ.obj Y}
    {g' : Φ.obj Y ≅ Φ.obj Z} (hf : f' = Φ.mapIso f) (hg : g' = Φ.mapIso g) :
    f' ≪≫ g' = Φ.mapIso (f ≪≫ g) := by
  rw [hf, hg, Functor.mapIso_trans]

variable [Preadditive E'] [Linear k E'] [Φ.Additive] [Φ.Linear k]
  [PreservesColimitsOfSize.{v, v} Φ]

/-- A cocone followed by a colimit preserving linear functor. -/
def postcomp (σ : DiscCocone k A E o) : DiscCocone k A E' o where
  value := postcompValue Φ σ.value
  relabel τ := Functor.isoWhiskerRight (σ.relabel τ) ((Functor.whiskeringRight _ _ _).obj Φ)
  fuse r := Functor.isoWhiskerRight (σ.fuse r) ((Functor.whiskeringRight _ _ _).obj Φ)
  unit r := Functor.isoWhiskerRight (σ.unit r) ((Functor.whiskeringRight _ _ _).obj Φ)
  preservesColimits e X i :=
    haveI := σ.preservesColimits e X i
    comp_preservesColimits (DiscTuple.update X i ⋙ (σ.value _).obj ⟨e⟩) Φ
  additive e X i :=
    haveI := σ.additive e X i
    inferInstanceAs ((DiscTuple.update X i ⋙ (σ.value _).obj ⟨e⟩) ⋙ Φ).Additive
  linear e X i :=
    haveI := σ.additive e X i
    haveI := σ.linear e X i
    inferInstanceAs (((DiscTuple.update X i ⋙ (σ.value _).obj ⟨e⟩) ⋙ Φ).Linear k)
  relabel_one e X := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.relabel_one e X)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  relabel_mul τ τ' e X := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.relabel_mul τ τ' e X)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  fuse_relabel τ e X := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.fuse_relabel τ e X)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  unit_relabel τ e X := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.unit_relabel τ e X)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  fuse_fuse e a b c d T := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.fuse_fuse e a b c d T)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  unit_unit e T := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.unit_unit e T)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  fuse_unit e a b T := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.fuse_unit e a b T)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  fuse_assoc e a b c T := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.fuse_assoc e a b c T)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  fuse_unit_left e a T := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.fuse_unit_left e a T)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  fuse_unit_right e a T := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.fuse_unit_right e a T)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  fuse_braiding e a b T := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.fuse_braiding e a b T)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl
  turn_twist e a T := by
    refine Eq.trans ?_ ((congrArg Φ.mapIso (σ.turn_twist e a T)).trans (Eq.symm ?_))
    all_goals repeat' first
      | refine trans_eq_mapIso Φ ?_ ?_
      | exact postcompValue_cast Φ _ _ _
      | exact rfl

end DiscCocone

end Laws

section Universal

universe uD

variable [BalancedBraided A] [Preadditive A] [Linear k A] {o : SurfaceOrientation M}
  {D : PresentableLinearCategory.{w, v, uD} k}

/-- Composition of a cocone with the morphisms of presentable linear categories out of its
category of values. -/
def DiscCocone.postcompFunctor (σ : DiscCocone k A D o)
    (E : PresentableLinearCategory.{w, v, uD} k) : (D ⟶ E) ⥤ DiscCocone k A E o where
  obj Φ :=
    haveI := Φ.linear
    haveI := Φ.preservesColimits
    σ.postcomp Φ.functor
  map η :=
    { iso := fun r =>
        Functor.isoWhiskerLeft (σ.value r) ((Functor.whiskeringRight _ _ _).mapIso η.iso)
      relabel_comm := fun τ => by ext e X; exact η.iso.hom.naturality _
      fuse_comm := fun r => by ext e X; exact η.iso.hom.naturality _
      unit_comm := fun r => by ext e X; exact η.iso.hom.naturality _ }
  map_id Φ := DiscCocone.Hom.ext (funext fun r => by ext; rfl)
  map_comp η θ := DiscCocone.Hom.ext (funext fun r => by ext; rfl)

/-- A cocone on an oriented surface exhibits a presentable linear category as the factorization
homology of the surface with coefficients in the balanced braided category `A`: composition with it
is an equivalence from the colimit preserving linear functors out of that category to the cocones.


-/
def DiscCocone.IsFactorizationHomology (σ : DiscCocone k A D o) : Prop :=
  ∀ E : PresentableLinearCategory.{w, v, uD} k, (σ.postcompFunctor E).IsEquivalence

/-- The unique embedding of no discs. -/
def DiscEmbeddings.empty (o : SurfaceOrientation M) : DiscEmbeddings o 0 :=
  ⟨⟨fun p => p.1.elim0, continuous_iff_continuousAt.2 fun p => p.1.elim0⟩,
    .of_continuous_injective_isOpenMap (by fun_prop) (fun p => p.1.elim0) (fun _ _ => by
      convert isOpen_empty
      exact Set.eq_empty_of_forall_notMem fun _ h => h.elim fun p _ => p.1.elim0),
    fun i => i.elim0⟩

/-- The distinguished object of a cocone: the value at no discs.

-/
def DiscCocone.distinguished {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
    (σ : DiscCocone k A E o) : E :=
  σ.value.obj (DiscEmbeddings.empty o) Fin.elim0

end Universal

end Canon

end
