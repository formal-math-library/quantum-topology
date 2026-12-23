import Canon.Lemmas.LanglandsSatake.Convolution.MemberFamilies
import Canon.Lemmas.LanglandsSatake.Fibre.PairingInterchange
import Canon.Lemmas.LanglandsSatake.Window.Monoidal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairingFamilies

/-!
# The families of the products of a closure are associative

Let the objects of the Satake category be lifted to windows whose products are given by universal
classes, and let the classes of a pairing be, from some gap between the levels on, the families of
the products of a closure.  Then they are associative for the monoidal structure of the closure,
in the form in which classes are moved along the windows.

## Main results

* `SatakeTheory.isAssociativeFamily_of_closure`
-/

noncomputable section

universe w v v' v'' u u' u'' u₀ v₀

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

open LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)

omit [∀ P, EnoughInjectives (M P)] in
/-- Associated classes may be written between equal modules. -/
private theorem associated_congr {P Q R U U' W : V} {μPQ : (E.tensor.obj P).obj Q ⟶ U}
    {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ U'}
    {μPU : (E.tensor.obj P).obj U' ⟶ W}
    (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPU = E.tmap μPQ (𝟙 R) ≫ μUR)
    {A A₁ : M P} {B B₁ : M Q} {D D₁ : M R} {MU MU₁ : M U} {MU' MU₁' : M U'}
    {MW MW₁ MW' MW₁' : M W}
    {x : ∀ n, Ext.{w} ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj A).obj B) n}
    {y : ∀ n, Ext.{w} ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj D) n}
    {x' : ∀ n, Ext.{w} ((Φ.pull μQR).obj MU') (((E.ext Q R).obj B).obj D) n}
    {y' : ∀ n, Ext.{w} ((Φ.pull μPU).obj MW') (((E.ext P U').obj A).obj MU') n}
    {α : MW ⟶ MW'}
    {x₁ : ∀ n, Ext.{w} ((Φ.pull μPQ).obj MU₁) (((E.ext P Q).obj A₁).obj B₁) n}
    {y₁ : ∀ n, Ext.{w} ((Φ.pull μUR).obj MW₁) (((E.ext U R).obj MU₁).obj D₁) n}
    {x₁' : ∀ n, Ext.{w} ((Φ.pull μQR).obj MU₁') (((E.ext Q R).obj B₁).obj D₁) n}
    {y₁' : ∀ n, Ext.{w} ((Φ.pull μPU).obj MW₁') (((E.ext P U').obj A₁).obj MU₁') n}
    {α₁ : MW₁ ⟶ MW₁'}
    (eA : A = A₁) (eB : B = B₁) (eD : D = D₁) (eU : MU = MU₁) (eU' : MU' = MU₁')
    (eW : MW = MW₁) (eW' : MW' = MW₁') (ex : x ≍ x₁) (ey : y ≍ y₁) (ex' : x' ≍ x₁')
    (ey' : y' ≍ y₁') (eα : α ≍ α₁)
    (h : gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW)
          (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y))
        (gradedPre (E.theta μPQ (𝟙 R) MU D) (E.extClasses x (gradedOf ((Φ.idMap R).app D)))) =
      gradedPre ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).map α ≫
          (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPU) _ hμ).app MW')
        (gradedPost (gradedMap (Φ.pull (N.assocV P Q R))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPU _ rfl).app MW')
            (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y'))
            (gradedPre (E.theta (𝟙 P) μQR A MU')
              (E.extClasses (gradedOf ((Φ.idMap P).app A)) x')))) (N.assocM A B D))) :
    gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW₁)
        (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y₁))
      (gradedPre (E.theta μPQ (𝟙 R) MU₁ D₁) (E.extClasses x₁ (gradedOf ((Φ.idMap R).app D₁)))) =
    gradedPre ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).map α₁ ≫
        (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPU) _ hμ).app MW₁')
      (gradedPost (gradedMap (Φ.pull (N.assocV P Q R))
        (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPU _ rfl).app MW₁')
          (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y₁'))
          (gradedPre (E.theta (𝟙 P) μQR A₁ MU₁')
            (E.extClasses (gradedOf ((Φ.idMap P).app A₁)) x₁')))) (N.assocM A₁ B₁ D₁)) := by
  subst eA eB eD eU eU' eW eW'
  cases ex
  cases ey
  cases ex'
  cases ey'
  cases eα
  exact h

section

variable {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))
  (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
  (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
  (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y')
  {U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal}
  {C : Type u₀} [Category.{v₀} C] {R : Window.Realisation U.product C}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h) (T : R.Closure)
  (hμ : PairingWindows.IsAssociativeMult N μ)
  (obj : C → ∀ a b, M (O a b)) (hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b)
  (hobj : ∀ {a b : ℕ} (h : a ≤ b) (A : C) (hA : R.lev A ≤ b - a),
    (L a b).obj ((L' h).obj ⟨A, hA⟩) = obj A a b)
  (hhom : ∀ {A B : C} (f : A ⟶ B), ∃ n, ∀ a b (h : a ≤ b) (hA : R.lev A ≤ b - a)
    (hB : R.lev B ≤ b - a), n ≤ b →
      (L a b).map ((L' h).map (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (ObjectProperty.homMk f)) ≍ hom f a b)

include hobj hhom in
set_option maxHeartbeats 1600000 in
/-- **The families of the products of a closure are associative.** -/
theorem isAssociativeFamily_of_closure :
    letI := T.monoidalCategory
    ∀ {psi : PairingWindows.PsiFamily μ obj},
      (∀ A B : C, ∃ n, ∀ a b c (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c),
        a + n ≤ b → b + n ≤ c →
          psi A B a b c ≍ N.memberFamily O L μ K hpent hpre hpost T η hB hA) →
      PairingWindows.IsAssociativeFamily hom hμ psi := by
  let := T.monoidalCategory
  intro psi hψ A B D
  obtain ⟨n₁, h₁⟩ := hψ A B
  obtain ⟨n₂, h₂⟩ := hψ (T.obj A B) D
  obtain ⟨n₃, h₃⟩ := hψ B D
  obtain ⟨n₄, h₄⟩ := hψ A (T.obj B D)
  obtain ⟨n₅, h₅⟩ := hhom (T.associator A B D).hom
  refine ⟨R.gap A + R.gap B + R.gap D + n₁ + n₂ + n₃ + n₄ + n₅, fun a b c e hab hbc hce => ?_⟩
  have hD : a + R.gap D ≤ b := by omega
  have hB : b + R.gap B ≤ c := by omega
  have hA : c + R.gap A ≤ e := by omega
  have h := N.gradedComp_memberFamily_eq O L μ K hpent hpre hpost T η hD hB hA (hμ a b c e)
  refine associated_congr N (hμ a b c e) (hobj _ _ _) (hobj _ _ _) (hobj _ _ _) (hobj _ _ _)
    (hobj _ _ _) (hobj _ _ _) (hobj _ _ _) (h₁ b c e hB hA (by omega) (by omega)).symm
    (h₂ a b e hD (T.gap_obj_le hB hA) (by omega) (by omega)).symm
    (h₃ a b c hD hB (by omega) (by omega)).symm
    (h₄ a c e (T.gap_obj_le hD hB) hA (by omega) (by omega)).symm
    (h₅ a e _ _ _ (by omega)) ?_
  refine N.hassoc_of_components (hμ a b c e) _ _ _ _ _ ?_
  simp only [ExternalSystem.emap, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  exact h

/-- The same for families written on spaces equal to those of the closure. The parts are compared,
as classes on two spellings of a space are dear to compare. -/
theorem isAssociativeFamily_of_closure_of_eq {space : ℕ → ℕ → V} (hspace : space = O)
    {mult : PairingWindows.MultFamily E space} (hmult : mult ≍ μ)
    (hass : PairingWindows.IsAssociativeMult N mult) (obj' : C → ∀ a b, M (space a b))
    (hom' : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj' A a b ⟶ obj' B a b)
    (hobj' : ∀ {a b : ℕ} (h : a ≤ b) (A : C) (hA : R.lev A ≤ b - a),
      (L a b).obj ((L' h).obj ⟨A, hA⟩) ≍ obj' A a b)
    (hhom' : ∀ {A B : C} (f : A ⟶ B), ∃ n, ∀ a b (h : a ≤ b) (hA : R.lev A ≤ b - a)
      (hB : R.lev B ≤ b - a), n ≤ b →
        (L a b).map ((L' h).map (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (ObjectProperty.homMk f)) ≍
          hom' f a b) :
    letI := T.monoidalCategory
    ∀ {psi : PairingWindows.PsiFamily mult obj'},
      (∀ A B : C, ∃ n, ∀ a b c (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c),
        a + n ≤ b → b + n ≤ c →
          psi A B a b c ≍ N.memberFamily O L μ K hpent hpre hpost T η hB hA) →
      PairingWindows.IsAssociativeFamily hom' hass psi := by
  subst hspace
  cases hmult
  exact isAssociativeFamily_of_closure N _ L _ K hpent hpre hpost η T hass obj' hom'
    (fun h A hA => eq_of_heq (hobj' h A hA)) hhom'

end

end SatakePackage.SatakeTheory

end
