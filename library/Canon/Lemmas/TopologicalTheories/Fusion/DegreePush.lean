/-
Graded 2-vector spaces pushed along a map of degrees.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Scaled

/-!
# Pushing graded 2-vector spaces along a map of degrees

A map of degree sets gives a pseudofunctor of graded 2-vector spaces that keeps summands, bases
and matrices. It is linear, an equivalence on every category of 1-morphisms when the map is
injective, and reaches exactly the graded 2-vector spaces with degrees in its range.

## Main definitions

* `FarTopology.Fusion.degreePush`: the pseudofunctor.

## Main results

* `FarTopology.Fusion.isEquivalence_mapFunctor_degreePush`: local equivalence.
* `FarTopology.Fusion.exists_degreePush_obj_eq`: the image.
-/

universe u v v'

open CategoryTheory Bicategory HigherFusion GradedTwoVect
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

variable {k : Type u} [Field k] {G : Type v} {Γ : Type v'} (φ : G → Γ)
  {X Y Z : GradedTwoVect k G}

/-- A graded 2-vector space with the degrees moved along `φ`. -/
@[implicit_reducible]
def degObj (X : GradedTwoVect k G) : GradedTwoVect k Γ := ⟨X.ι, fun x => φ (X.deg x)⟩

/-- A graded functor with the degrees moved along `φ`. -/
@[implicit_reducible]
def degMap (f : X ⟶ Y) : degObj φ X ⟶ degObj φ Y :=
  ⟨f.basis, f.src, f.tgt, fun b => congrArg φ (f.deg_tgt b)⟩

/-- A matrix with the degrees moved along `φ`. -/
def degMap₂ {f g : X ⟶ Y} (η : f ⟶ g) : degMap φ f ⟶ degMap φ g := ⟨η.1, η.2⟩

/-- Moving the degrees keeps monomial matrices. -/
theorem degMap₂_monoHom {f g : X ⟶ Y} (e : f.basis ≃ g.basis) (c : f.basis → k) (hs ht) :
    degMap₂ φ (monoHom e c hs ht) = monoHom (f := degMap φ f) (g := degMap φ g) e c hs ht :=
  rfl

/-- The bijection of bases of a composite and its pushforward. -/
def degCompEquiv (f : X ⟶ Y) (g : Y ⟶ Z) :
    (degMap φ (f ≫ g)).basis ≃ (degMap φ f ≫ degMap φ g).basis where
  toFun p := Meet.mk p.fst p.snd p.meet
  invFun p := Meet.mk p.fst p.snd p.meet
  left_inv _ := rfl
  right_inv _ := rfl

omit [Field k] in
/-- The bijection of bases of a composite keeps sources. -/
theorem degCompEquiv_src (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ p, (degMap φ f ≫ degMap φ g).src (degCompEquiv φ f g p) = (degMap φ (f ≫ g)).src p :=
  fun _ => rfl

omit [Field k] in
/-- The bijection of bases of a composite keeps targets. -/
theorem degCompEquiv_tgt (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ p, (degMap φ f ≫ degMap φ g).tgt (degCompEquiv φ f g p) = (degMap φ (f ≫ g)).tgt p :=
  fun _ => rfl

/-- The bijection of bases of an identity and its pushforward. -/
def degIdEquiv (X : GradedTwoVect k G) :
    (degMap φ (𝟙 X)).basis ≃ (idHom (degObj φ X)).basis :=
  Equiv.refl _

omit [Field k] in
/-- The bijection of bases of an identity keeps sources. -/
theorem degIdEquiv_src (X : GradedTwoVect k G) :
    ∀ p, (idHom (degObj φ X)).src (degIdEquiv φ X p) = (degMap φ (𝟙 X)).src p :=
  fun _ => rfl

omit [Field k] in
/-- The bijection of bases of an identity keeps targets. -/
theorem degIdEquiv_tgt (X : GradedTwoVect k G) :
    ∀ p, (idHom (degObj φ X)).tgt (degIdEquiv φ X p) = (degMap φ (𝟙 X)).tgt p :=
  fun _ => rfl

/-- The pseudofunctor of graded 2-vector spaces along a map of degrees. -/
def degreePush : GradedTwoVect k G ⥤ᵖ GradedTwoVect k Γ where
  obj := degObj φ
  map := degMap φ
  map₂ := degMap₂ φ
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId X := relabel (degIdEquiv φ X) (degIdEquiv_src φ X) (degIdEquiv_tgt φ X)
  mapComp f g := relabel (degCompEquiv φ f g) (degCompEquiv_src φ f g) (degCompEquiv_tgt φ f g)
  map₂_whisker_left _ _ _ _ := by
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    ext p q
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one]
    rfl
  map₂_whisker_right _ _ := by
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    ext p q
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one]
    rfl
  map₂_associator f g h := by
    simp only [monoIso_hom, monoIso_inv, associator_eq, Units.val_one, inv_one, degMap₂_monoHom,
      whiskerLeft_monoHom, monoHom_whiskerRight, monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)
  map₂_left_unitor f := by
    simp only [monoIso_hom, leftUnitor_eq, Units.val_one, degMap₂_monoHom,
      monoHom_whiskerRight, monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)
  map₂_right_unitor f := by
    simp only [monoIso_hom, rightUnitor_eq, Units.val_one, degMap₂_monoHom,
      whiskerLeft_monoHom, monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

/-- The bijection of bases of the composition constraint. -/
def pushCompEquiv (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((degreePush φ).map (f ≫ g)).basis ≃ ((degreePush φ).map f ≫ (degreePush φ).map g).basis :=
  degCompEquiv φ f g

/-- The bijection of the composition constraint keeps sources. -/
theorem pushCompEquiv_src (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ p, ((degreePush φ).map f ≫ (degreePush φ).map g).src (pushCompEquiv φ f g p) =
      ((degreePush φ).map (f ≫ g)).src p :=
  fun _ => rfl

/-- The bijection of the composition constraint keeps targets. -/
theorem pushCompEquiv_tgt (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ p, ((degreePush φ).map f ≫ (degreePush φ).map g).tgt (pushCompEquiv φ f g p) =
      ((degreePush φ).map (f ≫ g)).tgt p :=
  fun _ => rfl

/-- The composition constraint relabels pairs of meeting vectors. -/
theorem degreePush_mapComp_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    (degreePush φ).mapComp f g =
      relabel (pushCompEquiv φ f g) (pushCompEquiv_src φ f g) (pushCompEquiv_tgt φ f g) :=
  rfl

/-- The bijection of bases of the unit constraint. -/
def pushIdEquiv (X : GradedTwoVect k G) :
    ((degreePush φ).map (𝟙 X)).basis ≃ (idHom ((degreePush φ).obj X)).basis :=
  degIdEquiv φ X

/-- The bijection of the unit constraint keeps sources. -/
theorem pushIdEquiv_src (X : GradedTwoVect k G) :
    ∀ p, (idHom ((degreePush φ).obj X)).src (pushIdEquiv φ X p) =
      ((degreePush φ).map (𝟙 X)).src p :=
  fun _ => rfl

/-- The bijection of the unit constraint keeps targets. -/
theorem pushIdEquiv_tgt (X : GradedTwoVect k G) :
    ∀ p, (idHom ((degreePush φ).obj X)).tgt (pushIdEquiv φ X p) =
      ((degreePush φ).map (𝟙 X)).tgt p :=
  fun _ => rfl

/-- The unit constraint relabels summands. -/
theorem degreePush_mapId_eq (X : GradedTwoVect k G) :
    (degreePush φ).mapId X =
      relabel (pushIdEquiv φ X) (pushIdEquiv_src φ X) (pushIdEquiv_tgt φ X) :=
  rfl

/-- The bijection of bases of a relabelling, pushed forward. -/
def pushEquiv {f g : X ⟶ Y} (e : f.basis ≃ g.basis) :
    ((degreePush (k := k) φ).map f).basis ≃ ((degreePush (k := k) φ).map g).basis :=
  e

/-- A relabelling which keeps sources still does after the pushforward. -/
theorem pushEquiv_src {f g : X ⟶ Y} (e : f.basis ≃ g.basis)
    (hs : ∀ b, g.src (e b) = f.src b) :
    ∀ b, ((degreePush (k := k) φ).map g).src (pushEquiv φ e b) =
      ((degreePush (k := k) φ).map f).src b :=
  hs

/-- A relabelling which keeps targets still does after the pushforward. -/
theorem pushEquiv_tgt {f g : X ⟶ Y} (e : f.basis ≃ g.basis)
    (ht : ∀ b, g.tgt (e b) = f.tgt b) :
    ∀ b, ((degreePush (k := k) φ).map g).tgt (pushEquiv φ e b) =
      ((degreePush (k := k) φ).map f).tgt b :=
  ht

/-- The pushforward keeps the coefficients of a monomial matrix. -/
theorem degreePush_map₂_monoHom {f g : X ⟶ Y} (e : f.basis ≃ g.basis) (c : f.basis → k) (hs ht) :
    (degreePush φ).map₂ (monoHom e c hs ht) =
      monoHom (pushEquiv φ e) c (pushEquiv_src φ e hs) (pushEquiv_tgt φ e ht) :=
  rfl

/-- The pushforward of degrees is linear. -/
instance isLinear_degreePush : (degreePush (k := k) φ).IsLinear k where
  additive _ _ := { map_add := rfl }
  linear _ _ := { map_smul := fun _ _ => rfl }

/-- Along an injective map of degrees the pushforward is an equivalence on every category of
1-morphisms. -/
theorem isEquivalence_mapFunctor_degreePush (hφ : Function.Injective φ)
    (X Y : GradedTwoVect k G) : ((degreePush φ).mapFunctor X Y).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg (fun z => z.1) h)⟩
  full := ⟨fun η => ⟨⟨η.1, η.2⟩, rfl⟩⟩
  essSurj := ⟨fun g => ⟨⟨g.basis, g.src, g.tgt, fun b => hφ (g.deg_tgt b)⟩, ⟨Iso.refl _⟩⟩⟩

/-- A graded 2-vector space with degrees in the range of `φ` is a pushforward. -/
theorem exists_degreePush_obj_eq (A : GradedTwoVect k Γ) (h : ∀ x, ∃ g, φ g = A.deg x) :
    ∃ X : GradedTwoVect k G, (degreePush φ).obj X = A := by
  choose d hd using h
  refine ⟨⟨A.ι, d⟩, ?_⟩
  obtain ⟨ι, deg⟩ := A
  change (⟨ι, fun x => φ (d x)⟩ : GradedTwoVect k Γ) = ⟨ι, deg⟩
  congr 1
  exact funext hd

instance isPlain_degMap₂ {f g : X ⟶ Y} (η : f ⟶ g) [h : IsPlain η] :
    IsPlain ((degreePush φ).map₂ η) := by
  obtain ⟨e, hs, ht, rfl⟩ := h
  exact ⟨e, hs, ht, rfl⟩

instance isPlain_degreePush_map₂Iso {f g : X ⟶ Y} (e : f ≅ g) [IsPlain e.hom] :
    IsPlain ((degreePush φ).map₂Iso e).hom :=
  isPlain_degMap₂ φ e.hom

instance isPlain_degreePush_mapId (X : GradedTwoVect k G) :
    IsPlain ((degreePush φ).mapId X).hom :=
  isPlain_monoIso _ _ _

instance isPlain_degreePush_mapComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPlain ((degreePush φ).mapComp f g).hom :=
  isPlain_monoIso _ _ _

/-- A pushforward scales by the same weight. -/
theorem scalesBy_degreePush_map₂ {f g : X ⟶ Y} {η : f ⟶ g} {w : X.ι → k} (h : ScalesBy η w) :
    ScalesBy ((degreePush φ).map₂ η) w := by
  obtain ⟨e, hs, ht, rfl⟩ := h
  exact ⟨e, hs, ht, rfl⟩

end FarTopology.Fusion

end
