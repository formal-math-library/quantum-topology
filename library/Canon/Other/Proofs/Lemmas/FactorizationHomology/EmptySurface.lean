import Canon.Other.Proofs.FactorizationHomology.Balanced
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModule
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Copower
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors
import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Cocones on the empty surface

The empty surface has one family of discs, the empty one, so a cocone on it is an object. The
vector spaces, with the line as that object, are its factorization homology for every coefficient
category, as cocontinuous linear functors out of them are given by the image of the line.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon

universe v u uE vE uM

section Embeddings

variable {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}

instance : Unique (DiscEmbeddings o 0) where
  default := DiscEmbeddings.empty o
  uniq _ := Subtype.ext (ContinuousMap.ext fun p => p.1.elim0)

variable [IsEmpty M]

instance {r : ℕ} : IsEmpty (DiscEmbeddings o (r + 1)) :=
  ⟨fun e => isEmptyElim (e.1 (0, planeDiscCentre))⟩

instance {r : ℕ} (e e' : DiscEmbeddings o r) : Subsingleton (Path e e') :=
  ⟨fun p _ => Path.ext (funext fun t =>
    Subtype.ext (ContinuousMap.ext fun z => isEmptyElim ((p t).1 z)))⟩

end Embeddings

namespace DiscCocone

variable {k : Type v} [Field k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {M : Type uM}
  [TopologicalSpace M] [IsEmpty M] {o : SurfaceOrientation M}

/-- The cocone on the empty surface given by an object. -/
def ofObj {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E] (x : E) :
    DiscCocone k A E o where
  value r := (Functor.const _).obj ((Functor.const _).obj x)
  relabel τ := Iso.refl _
  fuse r := Iso.refl _
  unit r := Iso.refl _
  preservesColimits {r} e _ i := by
    cases r with
    | zero => exact i.elim0
    | succ r => exact isEmptyElim e
  additive {r} e _ i := by
    cases r with
    | zero => exact i.elim0
    | succ r => exact isEmptyElim e
  linear {r} e _ i := by
    cases r with
    | zero => exact i.elim0
    | succ r => exact isEmptyElim e
  relabel_one e X := Iso.ext (by
    simp [DiscValue.relabelAt, DiscValue.cast]; rfl)
  relabel_mul τ τ' e X := Iso.ext (by
    simp [DiscValue.relabelAt, DiscValue.cast]; exact (Category.comp_id _).symm)
  fuse_relabel _ e := isEmptyElim e
  unit_relabel _ e := isEmptyElim e
  fuse_fuse e := isEmptyElim e
  unit_unit e := isEmptyElim e
  fuse_unit e := isEmptyElim e
  fuse_assoc e := isEmptyElim e
  fuse_unit_left e := isEmptyElim e
  fuse_unit_right e := isEmptyElim e
  fuse_braiding e := isEmptyElim e
  turn_twist e := isEmptyElim e

section Universal

variable {E : PresentableLinearCategory.{v, v, v + 1} k}

omit [IsEmpty M] in
private theorem comp_value_zero (σ : DiscCocone k A E o)
    (e : DiscEmbeddings o 0) (X : Fin 0 → A) :
    σ.value.obj e X = σ.distinguished := by
  rw [Unique.eq_default e, Subsingleton.elim X Fin.elim0]
  rfl

private theorem eqToHom_conj {C : Type uE} [Category.{vE} C] {a b a' b' p q : C} (f : p ⟶ q)
    (h₁ : a = a') (h₂ : a' = p) (h₃ : q = b) (h₄ : a = p) (h₅ : q = b') (h₆ : b' = b) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ f ≫ eqToHom h₃ = (eqToHom h₄ ≫ f ≫ eqToHom h₅) ≫ eqToHom h₆ := by
  subst h₁ h₂ h₃ h₅; simp

/-- A cocone on the empty surface is isomorphic to that of any object isomorphic to its value
at no discs. -/
def isoOfDistinguished (σ σ' : DiscCocone k A E o) (f : σ.distinguished ≅ σ'.distinguished) :
    ∀ r, σ.value r ≅ σ'.value r
  | 0 => NatIso.ofComponents (fun e => NatIso.ofComponents
      (fun X => eqToIso (comp_value_zero σ e.as X) ≪≫ f ≪≫ eqToIso (comp_value_zero σ' e.as X).symm)
      (fun {X Y} g => by
        obtain rfl := Subsingleton.elim X Y
        obtain rfl : g = 𝟙 X := funext fun i => i.elim0
        simp))
      (fun {e e'} p => by
        obtain ⟨e⟩ := e; obtain ⟨e'⟩ := e'
        obtain rfl := Subsingleton.elim e e'
        obtain rfl : p = 𝟙 (FundamentalGroupoid.mk e) :=
          Quotient.inductionOn p fun a => congrArg _ (Subsingleton.elim a (Path.refl e))
        simp)
  | _ + 1 => NatIso.ofComponents (fun e => isEmptyElim e.as) (fun {e} _ => isEmptyElim e.as)

/-- The morphisms of cocones on the empty surface are the isomorphisms of their values at no
discs. -/
def homOfDistinguished (σ σ' : DiscCocone k A E o) (f : σ.distinguished ≅ σ'.distinguished) :
    σ ⟶ σ' where
  iso := isoOfDistinguished σ σ' f
  relabel_comm {r} τ := by
    cases r with
    | zero =>
      obtain rfl : τ = 1 := Subsingleton.elim _ _
      ext e X
      obtain ⟨e⟩ := e
      have h := congrArg Iso.hom (σ.relabel_one e X)
      have h' := congrArg Iso.hom (σ'.relabel_one e X)
      simp only [DiscValue.relabelAt, DiscValue.cast, Iso.app_hom, eqToIso.hom] at h h'
      simp [isoOfDistinguished, h, h']
      exact eqToHom_conj _ _ _ _ _ _ _
    | succ r => ext e; exact isEmptyElim e.as
  fuse_comm r := by ext e; exact isEmptyElim e.as
  unit_comm r := by ext e; exact isEmptyElim e.as

/-- Isomorphisms of cocones on the empty surface agree if they agree at no discs. -/
theorem hom_ext_distinguished {σ σ' : DiscCocone k A E o} {f g : σ ⟶ σ'}
    (h : ((f.iso 0).hom.app ⟨DiscEmbeddings.empty o⟩).app Fin.elim0 =
      ((g.iso 0).hom.app ⟨DiscEmbeddings.empty o⟩).app Fin.elim0) : f = g := by
  refine Hom.ext (funext fun r => Iso.ext ?_)
  cases r with
  | zero =>
    ext e X
    obtain ⟨e⟩ := e
    obtain rfl := Unique.eq_default e
    obtain rfl := Subsingleton.elim X Fin.elim0
    exact h
  | succ r => ext e; exact isEmptyElim e.as

/-- Cocones on the empty surface with isomorphic values at no discs are isomorphic. -/
def isoMkDistinguished (σ σ' : DiscCocone k A E o) (f : σ.distinguished ≅ σ'.distinguished) :
    σ ≅ σ' where
  hom := homOfDistinguished σ σ' f
  inv := homOfDistinguished σ' σ f.symm
  hom_inv_id := hom_ext_distinguished (by
    change (eqToHom rfl ≫ f.hom ≫ eqToHom rfl) ≫ (eqToHom rfl ≫ f.inv ≫ eqToHom rfl) = 𝟙 _
    simp)
  inv_hom_id := hom_ext_distinguished (by
    change (eqToHom rfl ≫ f.inv ≫ eqToHom rfl) ≫ (eqToHom rfl ≫ f.hom ≫ eqToHom rfl) = 𝟙 _
    simp)

/-- A morphism of presentable linear categories is a cocontinuous linear functor. -/
theorem isCocontinuousLinear_functor {D E : PresentableLinearCategory.{v, v, v + 1} k}
    (Φ : D ⟶ E) : IsCocontinuousLinear k Φ.functor :=
  ⟨Φ.additive, Φ.linear, Φ.preservesColimits⟩

variable (k A o) in
/-- The vector spaces, with the line at no discs, are the factorization homology of the empty
surface. -/
theorem isFactorizationHomology_ofObj_line :
    (ofObj (o := o) (A := A) (E := (PresentableLinearCategory.module k).carrier)
      (ModuleCat.of k k)).IsFactorizationHomology (D := PresentableLinearCategory.module k) := by
  intro E
  refine { faithful := ⟨fun {Φ Ψ} η θ h => ?_⟩, full := ⟨fun {Φ Ψ} τ => ?_⟩,
           essSurj := ⟨fun σ => ?_⟩ }
  · have h0 := congrArg (fun f => ((Hom.iso f 0).hom.app ⟨DiscEmbeddings.empty o⟩).app Fin.elim0) h
    exact PresentableLinearCategory.hom₂_ext fun X => congr_app
      (CocontinuousModule.natTrans_ext (isCocontinuousLinear_functor Φ) h0) X
  · have hΦ : IsCocontinuousLinear k Φ.functor := isCocontinuousLinear_functor Φ
    have hΨ : IsCocontinuousLinear k Ψ.functor := isCocontinuousLinear_functor Ψ
    exact ⟨⟨CocontinuousModule.extendIso hΦ hΨ
        (((τ.iso 0).app ⟨DiscEmbeddings.empty o⟩).app Fin.elim0)⟩,
      hom_ext_distinguished (CocontinuousModule.extend_app_line hΦ hΨ _)⟩
  · have := E.isLocallyPresentable
    have := hasColimitsOfSize_of_isLocallyPresentable E.carrier
    let F : ModuleCat.{v} k ⥤ E.carrier :=
      { obj := fun V => Copower.obj V σ.distinguished
        map := fun f => Copower.mapLeft f σ.distinguished
        map_id := fun V => Copower.hom_ext fun x => by simp
        map_comp := fun f g => Copower.hom_ext fun x => by simp }
    have hF : F.Additive := ⟨fun {V W f g} => Copower.hom_ext fun x => by simp [F]⟩
    have hlin : F.Linear k := ⟨fun {V W} f c => Copower.hom_ext fun x => by simp [F]⟩
    have adj : F ⊣ (linearCoyoneda k E.carrier).obj (op σ.distinguished) :=
      Adjunction.mkOfHomEquiv
        { homEquiv := fun V X => Copower.homEquiv.toEquiv.trans
            ⟨ModuleCat.ofHom, ModuleCat.Hom.hom, fun _ => rfl, fun _ => rfl⟩
          homEquiv_naturality_left_symm := fun f g => Copower.hom_ext fun x => by
            simp [F, Copower.homEquiv]
            rfl
          homEquiv_naturality_right := fun f g => by
            ext x
            simp [Copower.homEquiv]
            exact (Category.assoc _ _ _).symm }
    let Φ : PresentableLinearCategory.module k ⟶ E :=
      { functor := F, preservesColimits := adj.leftAdjoint_preservesColimits }
    let u : ((postcompFunctor (ofObj (o := o) (A := A) (ModuleCat.of k k)) E).obj Φ).distinguished ≅
        σ.distinguished := Copower.unitIso k σ.distinguished
    exact ⟨Φ, ⟨isoMkDistinguished _ _ u⟩⟩

end Universal

end DiscCocone

end Canon

end
