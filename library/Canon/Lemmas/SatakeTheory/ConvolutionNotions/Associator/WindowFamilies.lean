import Canon.Lemmas.LanglandsSatake.Convolution.FamilyClasses
import Canon.Lemmas.LanglandsSatake.Window.PairingLift
import Canon.Lemmas.LanglandsSatake.Window.ProductLifts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairingOfClosure

/-!
# Families at the windows that lift the products of a monoidal structure

Let the windows have universal classes for an associative system.  Families of classes of the lifts
of the products of a monoidal structure that are natural, universal and associated at windows far
apart identify these lifts with the products of the lifts.

## Main definitions

* `LanglandsSatake.WindowFamily`, `LanglandsSatake.IsNaturalAt`, `LanglandsSatake.IsUniversalAt`
* `LanglandsSatake.liftFamily`

## Main results

* `LanglandsSatake.exists_productLifts`
* `LanglandsSatake.exists_productLifts_of_codimension`: for the families graded by codimension.
-/

noncomputable section

universe w v u v₁ u₂

open CategoryTheory CategoryTheory.Limits

open CategoryTheory.Abelian (Ext)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage Window

/-- Families of classes of images of modules are natural for maps of the modules. -/
def IsNaturalFor {S S₁ S₂ 𝒲 𝒜 ℬ 𝒞 : Type*} [Category* S] [Category* S₁] [Category* S₂] [Category* 𝒲]
    [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Abelian 𝒞] [HasExt.{w} 𝒞] (p : 𝒲 ⥤ 𝒞)
    (F : 𝒜 ⥤ ℬ ⥤ 𝒞) (L : S ⥤ 𝒲) (L₁ : S₁ ⥤ 𝒜) (L₂ : S₂ ⥤ ℬ) {X X' : S} {Y Y' : S₁} {Z Z' : S₂}
    (t : X ⟶ X') (s : Y ⟶ Y') (r : Z ⟶ Z')
    (x : ∀ n, Ext (p.obj (L.obj X)) ((F.obj (L₁.obj Y)).obj (L₂.obj Z)) n)
    (x' : ∀ n, Ext (p.obj (L.obj X')) ((F.obj (L₁.obj Y')).obj (L₂.obj Z')) n) : Prop :=
  gradedPre (p.map (L.map t)) x' =
    gradedPost x ((F.map (L₁.map s)).app _ ≫ (F.obj _).map (L₂.map r))

/-- Families that are natural for a map and two identities. -/
theorem isNaturalFor_iff_of_eq_id {S S₁ S₂ 𝒲 𝒜 ℬ 𝒞 : Type*} [Category* S] [Category* S₁]
    [Category* S₂] [Category* 𝒲] [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Abelian 𝒞]
    [HasExt.{w} 𝒞] {p : 𝒲 ⥤ 𝒞} {F : 𝒜 ⥤ ℬ ⥤ 𝒞} {L : S ⥤ 𝒲} {L₁ : S₁ ⥤ 𝒜} {L₂ : S₂ ⥤ ℬ}
    {X X' : S} {Y : S₁} {Z : S₂} {t : X ⟶ X'} {s : Y ⟶ Y} {r : Z ⟶ Z} (hs : s = 𝟙 Y) (hr : r = 𝟙 Z)
    {x : ∀ n, Ext (p.obj (L.obj X)) ((F.obj (L₁.obj Y)).obj (L₂.obj Z)) n}
    {x' : ∀ n, Ext (p.obj (L.obj X')) ((F.obj (L₁.obj Y)).obj (L₂.obj Z)) n} :
    IsNaturalFor p F L L₁ L₂ t s r x x' ↔ gradedPre (p.map (L.map t)) x' = x := by
  subst hs hr
  unfold IsNaturalFor
  rw [L₁.map_id, L₂.map_id, F.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.comp_id, gradedPost_id]

section System

variable {V : Type v} [Category.{v₁} V] {M : V → Type (u + 1)} [∀ P, Category.{u} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{u} (M P)] {Φ : PullbackSystem M} (E : ExternalSystem Φ)
  {S : ℕ → ℕ → Type (u + 1)} [∀ a b, Category.{u} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b)) (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)

section Families

variable {a b c : ℕ} {Z Z' : S a c} {X X' : S b c} {Y Y' : S a b}

variable (Z X Y) in
/-- The families of classes of lifted objects along the multiplication. -/
abbrev WindowFamily : Type u :=
  ∀ n, Ext.{u} ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
    (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n

/-- Families of classes of lifted objects are natural for maps of the objects. -/
def IsNaturalAt (t : Z ⟶ Z') (s : X ⟶ X') (r : Y ⟶ Y') (x : WindowFamily E O L μ Z X Y)
    (x' : WindowFamily E O L μ Z' X' Y') : Prop :=
  IsNaturalFor (Φ.pull (μ a b c)) (E.ext _ _) (L a c) (L b c) (L a b) t s r x x'

/-- A family of classes of lifted objects represents the families of a kind. -/
def IsUniversalAt (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (WindowFamily E O L μ Z X Y)) (x : WindowFamily E O L μ Z X Y) (T : S a c) : Prop :=
  IsUniversalFor (Φ.pull (μ a b c)) (L a c) x T (K T X Y)

end Families

variable {E} [∀ P, EnoughInjectives (M P)] [∀ a b, HasZeroMorphisms (S a b)]
  (N : AssociatorSystem E)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b), Set (WindowFamily E O L μ Z X Y))
  (hpent : N.IsPentagon) (hpre : AssociatorSystem.IsPreStable E O L μ K)
  (hpost : AssociatorSystem.IsPostStable E O L μ K)
  (U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal)
  {C : Type u₂} [Category.{w} C] {lev : C → ℕ}
  {L' : ∀ a b : ℕ, a ≤ b → (Below lev (b - a) ⥤ S a b)} {M₀ : MonoidalCategory C}

/-- Families at the windows that are natural, universal and associated far apart lift the products
of a monoidal structure: they come from the universal classes along the lifts. -/
theorem exists_productLifts
    (φ : ∀ (A B : C) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hA : lev A ≤ c - b)
      (hB : lev B ≤ b - a) (hT : lev (M₀.tensorObj A B) ≤ c - a),
      WindowFamily E O L μ (liftObj L' (hab.trans hbc) hT) (liftObj L' hbc hA) (liftObj L' hab hB))
    (heven : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b), ∀ x ∈ K Z X Y, IsEven x)
    (huniv : ∀ A B, ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hA : lev A ≤ c - b)
      (hB : lev B ≤ b - a) (hT : lev (M₀.tensorObj A B) ≤ c - a), a + n ≤ b → b + n ≤ c → ∀ Z,
        IsUniversalAt E O L μ K (φ A B hab hbc hA hB hT) Z)
    (hnat : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'), ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b)
      (hbc : b ≤ c) (hA : lev A ≤ c - b) (hA' : lev A' ≤ c - b) (hB : lev B ≤ b - a)
      (hB' : lev B' ≤ b - a) (hT : lev (M₀.tensorObj A B) ≤ c - a)
      (hT' : lev (M₀.tensorObj A' B') ≤ c - a), a + n ≤ b → b + n ≤ c →
        IsNaturalAt E O L μ (liftMap L' _ hT hT' (M₀.tensorHom f g)) (liftMap L' hbc hA hA' f)
          (liftMap L' hab hB hB' g) (φ A B hab hbc hA hB hT) (φ A' B' hab hbc hA' hB' hT'))
    (hassoc : ∀ A B D : C, ∃ n, ∀ {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
      (hA : lev A ≤ d - c) (hB : lev B ≤ c - b) (hD : lev D ≤ b - a)
      (hAB : lev (M₀.tensorObj A B) ≤ d - b) (hBD : lev (M₀.tensorObj B D) ≤ c - a)
      (hT : lev (M₀.tensorObj (M₀.tensorObj A B) D) ≤ d - a)
      (hT' : lev (M₀.tensorObj A (M₀.tensorObj B D)) ≤ d - a), a + n ≤ b → b + n ≤ c → c + n ≤ d →
        ∃ hμ, AreAssociated N (μ b c d) (μ a b d) (μ a b c) (μ a c d) hμ
          (φ A B hbc hcd hA hB hAB) (φ _ D hab (hbc.trans hcd) hAB hD hT)
          (φ B D hab hbc hB hD hBD) (φ A _ (hab.trans hbc) hcd hA hBD hT')
          ((L a d).map (liftMap L' _ hT hT' (M₀.associator A B D).hom))) :
    ∃ R : ProductLifts U.product L' M₀, ∀ A B, ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
      (hA : lev A ≤ c - b) (hB : lev B ≤ b - a) (hT : lev (M₀.tensorObj A B) ≤ c - a),
        a + n ≤ b → b + n ≤ c → N.classFamily O L μ K hpent hpre hpost
          ((N.classCategory O L μ K hpent hpre hpost).pairing.pre (R.hom A B hab hbc hA hB hT)
            (U.class' _ _)) = φ A B hab hbc hA hB hT := by
  have hK : ∀ A B, ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hA : lev A ≤ c - b)
      (hB : lev B ≤ b - a) (hT : lev (M₀.tensorObj A B) ≤ c - a), a + n ≤ b → b + n ≤ c →
        φ A B hab hbc hA hB hT ∈ K _ _ _ := fun A B => (huniv A B).imp
    fun n h a b c hab hbc hA hB hT h₁ h₂ => by
      have := Set.BijOn.mapsTo (h hab hbc hA hB hT h₁ h₂ _) (Set.mem_univ (𝟙 _))
      simpa [gradedPre_id] using this
  have key : ∀ (A B : C) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hA : lev A ≤ c - b)
      (hB : lev B ≤ b - a) (hT : lev (M₀.tensorObj A B) ≤ c - a),
      ∃ t : liftObj L' (hab.trans hbc) hT ⟶ U.product.prod (liftObj L' hbc hA) (liftObj L' hab hB),
        ∀ h : φ A B hab hbc hA hB hT ∈ K _ _ _,
          t = U.lift (N.familyClass O L μ K hpent hpre hpost (heven _ _ _ _ h) h) := by
    intro A B a b c hab hbc hA hB hT
    by_cases h : φ A B hab hbc hA hB hT ∈ K _ _ _
    · exact ⟨U.lift (N.familyClass O L μ K hpent hpre hpost (heven _ _ _ _ h) h), fun _ => rfl⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose t ht using @key
  refine ⟨⟨fun A B {a b c} => t A B, fun A B => ?_, fun {A A' B B'} f g => ?_, fun A B D => ?_⟩,
    fun A B => (hK A B).imp fun n h a b c hab hbc hA hB hT h₁ h₂ =>
      have hφ := h hab hbc hA hB hT h₁ h₂
      (congrArg (N.classFamily O L μ K hpent hpre hpost) ((congrArg
        (fun t => (N.classCategory O L μ K hpent hpre hpost).pairing.pre t (U.class' _ _))
          (ht A B hab hbc hA hB hT hφ)).trans (U.pre_lift _))).trans
            (N.classFamily_familyClass O L μ K hpent hpre hpost (heven _ _ _ _ hφ) hφ)⟩
  · obtain ⟨n, hn⟩ := huniv A B
    obtain ⟨m, hm⟩ := hK A B
    refine ⟨n + m, fun hab hbc hA hB hT h₁ h₂ => ?_⟩
    rw [ht A B hab hbc hA hB hT (hm hab hbc hA hB hT (by omega) (by omega))]
    exact U.isIso_lift fun Z => N.bijective_pre_familyClass O L μ K hpent hpre hpost _ _
      (heven _ _ _) (hn hab hbc hA hB hT (by omega) (by omega) Z)
  · obtain ⟨n, hn⟩ := hnat f g
    obtain ⟨m, hm⟩ := hK A B
    obtain ⟨m', hm'⟩ := hK A' B'
    refine ⟨n + m + m', fun hab hbc hA hA' hB hB' hT hT' h₁ h₂ => ?_⟩
    rw [ht A B hab hbc hA hB hT (hm hab hbc hA hB hT (by omega) (by omega)),
      ht A' B' hab hbc hA' hB' hT' (hm' hab hbc hA' hB' hT' (by omega) (by omega))]
    exact U.comp_lift (N.pre_familyClass_eq O L μ K hpent hpre hpost _ _ _ _
      (hn hab hbc hA hA' hB hB' hT hT' (by omega) (by omega)))
  · obtain ⟨n, hn⟩ := hassoc A B D
    obtain ⟨m₁, h₁⟩ := hK A B
    obtain ⟨m₂, h₂⟩ := hK (M₀.tensorObj A B) D
    obtain ⟨m₃, h₃⟩ := hK B D
    obtain ⟨m₄, h₄⟩ := hK A (M₀.tensorObj B D)
    refine ⟨n + m₁ + m₂ + m₃ + m₄, fun hab hbc hcd hA hB hD hAB hBD hT hT' _ _ _ => ?_⟩
    rw [ht A B hbc hcd hA hB hAB (h₁ hbc hcd hA hB hAB (by omega) (by omega)),
      ht _ D hab (hbc.trans hcd) hAB hD hT (h₂ hab (hbc.trans hcd) hAB hD hT (by omega) (by omega)),
      ht B D hab hbc hB hD hBD (h₃ hab hbc hB hD hBD (by omega) (by omega)),
      ht A _ (hab.trans hbc) hcd hA hBD hT'
        (h₄ (hab.trans hbc) hcd hA hBD hT' (by omega) (by omega))]
    obtain ⟨hμ, h⟩ := hn hab hbc hcd hA hB hD hAB hBD hT hT' (by omega) (by omega) (by omega)
    exact U.comp_lift_comp_wl
      (N.compL_familyClass_eq O L μ K hpent hpre hpost hμ _ _ _ _ _ _ _ _ _ h)

end System

attribute [local instance 10000] hasExt_modules hasSheafify_smooth wEqualsLocallyBijective_smooth

/-- If the parts of odd degree are empty, the families graded by codimension are even. -/
theorem isEven_of_mem_smoothCodimensionClasses {k : Type u} [Field k] [CharZero k]
    {P Q : SmoothSpace k} {f : P ⟶ Q} {δ : ℕ} {A : Q.Modules} {B : P.Modules}
    (h : ∀ n, ∀ z ∈ codimensionLocus f.map δ n, Even n) {x}
    (hx : x ∈ smoothCodimensionClasses f δ A B) : IsEven x :=
  isEven_of_mem_codimensionClasses h hx

variable {k : Type u} [Field k] [CharZero k]
  {S : ℕ → ℕ → Type (u + 1)} [∀ a b, Category.{u} (S a b)] [∀ a b, HasZeroMorphisms (S a b)]
  {O : ℕ → ℕ → SmoothSpace k} {L : ∀ a b, S a b ⥤ (O a b).Modules}
  {μ : ∀ a b c, ((smoothExternalSystem k).tensor.obj (O b c)).obj (O a b) ⟶ O a c} {d : ℕ → ℕ}
  {N : AssociatorSystem (smoothExternalSystem k)} {hpent : N.IsPentagon}
  (U : (codimensionClassCategory O L μ d N hpent).pairing.Universal)
  {C : Type u₂} [Category.{w} C] {lev : C → ℕ}
  {L' : ∀ a b : ℕ, a ≤ b → (Below lev (b - a) ⥤ S a b)} {M : MonoidalCategory C}

section Family

variable {a b c : ℕ} {Z Z' : S a c} {X : S b c} {Y : S a b}

/-- The family of classes of a map to a product of the windows. -/
def liftFamily (f : Z ⟶ U.product.prod X Y) : WindowFamily (smoothExternalSystem k) O L μ Z X Y :=
  N.classFamily O L μ (@codimensionKinds k _ _ S _ O L μ d) hpent
    (@gradedPre_mem_codimensionKinds k _ _ S _ O L μ d)
    (@gradedPost_mem_codimensionKinds k _ _ S _ O L μ d)
    ((codimensionClassCategory O L μ d N hpent).pairing.pre f (U.class' X Y))

omit [∀ a b, HasZeroMorphisms (S a b)] in
/-- A map to a product of the windows is known by its family of classes. -/
theorem liftFamily_injective {f g : Z ⟶ U.product.prod X Y} (h : liftFamily U f = liftFamily U g) :
    f = g :=
  (U.bijective X Y Z).1 (N.classFamily_injective O L μ (@codimensionKinds k _ _ S _ O L μ d) hpent
    (@gradedPre_mem_codimensionKinds k _ _ S _ O L μ d)
    (@gradedPost_mem_codimensionKinds k _ _ S _ O L μ d) h)

omit [∀ a b, HasZeroMorphisms (S a b)] in
/-- The family of classes of a composite. -/
theorem liftFamily_comp (t : Z' ⟶ Z) (f : Z ⟶ U.product.prod X Y) : liftFamily U (t ≫ f) =
    gradedPre (((smoothPullbackSystem k).pull (μ a b c)).map ((L a c).map t)) (liftFamily U f) :=
  (congrArg _ ((codimensionClassCategory O L μ d N hpent).pairing.pre_comp t f _)).trans
    (N.classFamily_pre O L μ (@codimensionKinds k _ _ S _ O L μ d) hpent
      (@gradedPre_mem_codimensionKinds k _ _ S _ O L μ d)
      (@gradedPost_mem_codimensionKinds k _ _ S _ O L μ d) _ t)

end Family

/-- Families graded by codimension that are natural, universal and associated at windows far apart
lift the products of a monoidal structure: they are the families of the lifts. -/
theorem exists_productLifts_of_codimension
    (φ : ∀ (A B : C) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hA : lev A ≤ c - b)
      (hB : lev B ≤ b - a) (hT : lev (M.tensorObj A B) ≤ c - a),
      WindowFamily (smoothExternalSystem k) O L μ (liftObj L' (hab.trans hbc) hT)
        (liftObj L' hbc hA) (liftObj L' hab hB))
    (heven : ∀ (a b c n : ℕ), ∀ z ∈ codimensionLocus (μ a b c).map (d b) n, Even n)
    (huniv : ∀ A B, ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hA : lev A ≤ c - b)
      (hB : lev B ≤ b - a) (hT : lev (M.tensorObj A B) ≤ c - a), a + n ≤ b → b + n ≤ c → ∀ Z,
        IsUniversalAt (smoothExternalSystem k) O L μ (codimensionKinds O L μ d)
          (φ A B hab hbc hA hB hT) Z)
    (hnat : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'), ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b)
      (hbc : b ≤ c) (hA : lev A ≤ c - b) (hA' : lev A' ≤ c - b) (hB : lev B ≤ b - a)
      (hB' : lev B' ≤ b - a) (hT : lev (M.tensorObj A B) ≤ c - a)
      (hT' : lev (M.tensorObj A' B') ≤ c - a), a + n ≤ b → b + n ≤ c →
        IsNaturalAt (smoothExternalSystem k) O L μ (liftMap L' _ hT hT' (M.tensorHom f g))
          (liftMap L' hbc hA hA' f) (liftMap L' hab hB hB' g) (φ A B hab hbc hA hB hT)
          (φ A' B' hab hbc hA' hB' hT'))
    (hassoc : ∀ A B D : C, ∃ n, ∀ {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
      (hA : lev A ≤ e - c) (hB : lev B ≤ c - b) (hD : lev D ≤ b - a)
      (hAB : lev (M.tensorObj A B) ≤ e - b) (hBD : lev (M.tensorObj B D) ≤ c - a)
      (hT : lev (M.tensorObj (M.tensorObj A B) D) ≤ e - a)
      (hT' : lev (M.tensorObj A (M.tensorObj B D)) ≤ e - a), a + n ≤ b → b + n ≤ c → c + n ≤ e →
        ∃ hμ, AreAssociated N (μ b c e) (μ a b e) (μ a b c) (μ a c e) hμ
          (φ A B hbc hce hA hB hAB) (φ _ D hab (hbc.trans hce) hAB hD hT)
          (φ B D hab hbc hB hD hBD) (φ A _ (hab.trans hbc) hce hA hBD hT')
          ((L a e).map (liftMap L' _ hT hT' (M.associator A B D).hom))) :
    ∃ R : ProductLifts U.product L' M, ∀ A B, ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
      (hA : lev A ≤ c - b) (hB : lev B ≤ b - a) (hT : lev (M.tensorObj A B) ≤ c - a),
        a + n ≤ b → b + n ≤ c →
          liftFamily U (R.hom A B hab hbc hA hB hT) = φ A B hab hbc hA hB hT :=
  exists_productLifts O L μ N (@codimensionKinds k _ _ S _ O L μ d) hpent
    (@gradedPre_mem_codimensionKinds k _ _ S _ O L μ d)
    (@gradedPost_mem_codimensionKinds k _ _ S _ O L μ d) U φ
    (fun {a b c} _ _ _ _ hx => isEven_of_mem_smoothCodimensionClasses (heven a b c) hx) huniv hnat
    hassoc

end SatakePackage.LanglandsSatake

end
