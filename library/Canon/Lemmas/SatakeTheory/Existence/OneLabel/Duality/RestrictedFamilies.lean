import Canon.Lemmas.LanglandsSatake.Fibre.PairingFamilies
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.RestrictedClasses

/-!
# Restrictions of families of classes to parts of the windows

Let a family of classes on windows be natural and associative, and let each window have a part such
that the multiplications of the windows restrict to the parts.  Then the restrictions of the classes
are natural and associative too.  For windows of stable systems this holds for all compatible
families of maps, not only for the chosen ones.

## Main definitions

* `LanglandsSatake.PairingWindows.restrictFamily`: the restrictions of a family of classes.

## Main results

* `LanglandsSatake.PairingWindows.exists_restrictFamily_natural_of_families`
* `LanglandsSatake.PairingWindows.exists_restrictFamily_associated_of_families`
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory Limits Abelian MonoidalCategory LanglandsSatake.PullbackSystem Filter

namespace LanglandsSatake.PairingWindows

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  {C : Type u''} [Category.{v''} C] [MonoidalCategory C] {space Y : ℕ → ℕ → V}
  {mult : MultFamily E space} {obj : C → ∀ a b, M (space a b)}
  {hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b} {ι : ∀ a b, Y a b ⟶ space a b}
  {μ : ∀ {a b c}, a ≤ b → b ≤ c → ((E.tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c)}
  (hι : ∀ {a b c} (hab : a ≤ b) (hbc : b ≤ c),
    μ hab hbc ≫ ι a c = E.tmap (ι b c) (ι a b) ≫ mult a b c) (psi : PsiFamily mult obj)

/-- The restrictions of a family of classes to parts of the windows. -/
def restrictFamily (A B : C) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) :
    Ext ((Φ.pull (μ hab hbc)).obj ((Φ.pull (ι a c)).obj (obj (A ⊗ B) a c)))
      (((E.ext _ _).obj ((Φ.pull (ι b c)).obj (obj A b c))).obj
        ((Φ.pull (ι a b)).obj (obj B a b))) n :=
  E.restrictClass (hι hab hbc) (psi A B a b c n)

variable {psi}

/-- **Restrictions of natural families are natural.** -/
theorem exists_restrictFamily_natural (hn : IsNaturalFamily hom psi) {A A' B B' : C} (f : A ⟶ A')
    (g : B ⟶ B') : ∃ n, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c) (i : ℕ),
      (Ext.mk₀ ((Φ.pull (μ (by omega) (by omega))).map ((Φ.pull (ι a c)).map
        (hom (f ⊗ₘ g) a c)))).comp (restrictFamily hι psi A' B' (by omega : a ≤ b)
          (by omega : b ≤ c) i) (zero_add i) =
        (restrictFamily hι psi A B _ _ i).comp (Ext.mk₀ (E.emap ((Φ.pull (ι b c)).map (hom f b c))
          ((Φ.pull (ι a b)).map (hom g a b)))) (add_zero i) := by
  obtain ⟨n, h⟩ := hn f g
  exact ⟨n, fun a b c hab hbc i => E.mk₀_comp_restrictClass _ (E.map_emap_comp_theta _ _)
    (congrFun (h a b c hab hbc) i)⟩

variable [∀ P, EnoughInjectives (M P)] {N : AssociatorSystem E} [∀ a b, Mono (ι a b)]

/-- **Restrictions of associative families are associative**, in the degrees where they live. -/
theorem exists_restrictFamily_associated (he : IsEvenFamily psi) {hm : IsAssociativeMult N mult}
    (ha : IsAssociativeFamily hom hm psi) {d : ℕ → ℕ → ℕ → ℕ} (hd : ∀ A B : C, ∃ n, ∀ a b c
      (hab : a + n ≤ b) (hbc : b + n ≤ c), ∀ i, i ≠ d a b c →
        restrictFamily hι psi A B (by omega : a ≤ b) (by omega : b ≤ c) i = 0)
    (hμ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
      N.assocV (Y c e) (Y b c) (Y a b) ≫ E.tmap (𝟙 _) (μ hab hbc) ≫ μ (hab.trans hbc) hce =
        E.tmap (μ hbc hce) (𝟙 _) ≫ μ hab (hbc.trans hce)) (A B D : C) :
    ∃ n, ∀ a b c e (hab : a + n ≤ b) (hbc : b + n ≤ c) (hce : c + n ≤ e) {l}
      (h : d a b e + d b c e = l) (h' : d a c e + d a b c = l),
      N.AreAssociated (hμ (by omega : a ≤ b) (by omega : b ≤ c) (by omega : c ≤ e))
        (AssociatorSystem.firstComp h (restrictFamily hι psi A B _ _ (d b c e))
          (restrictFamily hι psi (A ⊗ B) D _ _ (d a b e)))
        (AssociatorSystem.lastComp h' (restrictFamily hι psi B D _ _ (d a b c))
          ((Ext.mk₀ ((Φ.pull _).map ((Φ.pull (ι a e)).map (hom (α_ A B D).hom a e)))).comp
            (restrictFamily hι psi A (B ⊗ D) _ _ (d a c e)) (zero_add _))) := by
  obtain ⟨n, hn⟩ := ha A B D
  obtain ⟨n₁, h₁⟩ := hd A B
  obtain ⟨n₂, h₂⟩ := hd B D
  refine ⟨n + n₁ + n₂, fun a b c e hab hbc hce l h h' => ?_⟩
  have hab' : a ≤ b := by omega
  have hbc' : b ≤ c := by omega
  have hce' : c ≤ e := by omega
  have k := N.comp_eq_of_gradedComp_eq (hm a b c e) (he A B b c e) (he (A ⊗ B) D a b e)
    (he B D a b c) (he A (B ⊗ D) a c e) (hn a b c e (by omega) (by omega) (by omega))
  have := Φ.epi_restriction (f := ι a e) (Z := obj ((A ⊗ B) ⊗ D) a e) fun g => inferInstance
  have k' := N.comp_eq_of_epi (X := ⟨_, obj A c e⟩) (Y := ⟨_, obj B b c⟩) (Z := ⟨_, obj D a b⟩)
    (X₁ := ⟨_, (Φ.pull (ι c e)).obj (obj A c e)⟩) (Y₁ := ⟨_, (Φ.pull (ι b c)).obj (obj B b c)⟩)
    (Z₁ := ⟨_, (Φ.pull (ι a b)).obj (obj D a b)⟩) (S := ⟨_, obj ((A ⊗ B) ⊗ D) a e⟩)
    (S' := ⟨_, obj (A ⊗ (B ⊗ D)) a e⟩) (S₁ := ⟨_, (Φ.pull (ι a e)).obj (obj ((A ⊗ B) ⊗ D) a e)⟩)
    (S₁' := ⟨_, (Φ.pull (ι a e)).obj (obj (A ⊗ (B ⊗ D)) a e)⟩)
    (Φ.restriction_comp_moduleMap (f := ι a e) (hom (α_ A B D).hom a e))
    (E.restriction_comp_restrictClass (hι hbc' hce') (he A B b c e))
    (E.restriction_comp_restrictClass (hι hab' (hbc'.trans hce')) (he (A ⊗ B) D a b e))
    (E.restriction_comp_restrictClass (hι hab' hbc') (he B D a b c))
    (E.restriction_comp_restrictClass (hι (hab'.trans hbc') hce') (he A (B ⊗ D) a c e)) k
  exact N.areAssociated_of_comp_eq (hμ hab' hbc' hce') _ _ _ _ k'
    (h₁ b c e (by omega) (by omega)) (h₂ a b c (by omega) (by omega)) h h'

section StableSystems

open StableSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  {k : Type*} [Field k] {C : ℕ → Type*} [∀ n, Category (C n)] [∀ n, Preadditive (C n)]
  [∀ n, Linear k (C n)] {T : ∀ n, C n ⥤ C (n + 1)} [∀ n, (T n).Additive] [∀ n, (T n).Linear k]
  {O : ObjectProperty (StableSystemCat k T)} [MonoidalCategory O.FullSubcategory]
  {space Y : ℕ → ℕ → V} {L : ∀ a b, C b ⥤ M (space a b)} {mult : MultFamily E space}
  {hom : ∀ {A B : O.FullSubcategory}, (A ⟶ B) → ∀ a b, (L a b).obj (StableSystem.obj A.obj b) ⟶
    (L a b).obj (StableSystem.obj B.obj b)}
  (hrep : ∀ {A B : O.FullSubcategory} (f : A ⟶ B), ∃ fs : compatibleFamilies k A.obj B.obj,
    Hom.mk fs = f.hom ∧ ∀ a b, hom f a b = (L a b).map (fs.1 b))
  {ι : ∀ a b, Y a b ⟶ space a b}
  {μ : ∀ {a b c}, a ≤ b → b ≤ c → ((E.tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c)}
  (hι : ∀ {a b c} (hab : a ≤ b) (hbc : b ≤ c),
    μ hab hbc ≫ ι a c = E.tmap (ι b c) (ι a b) ≫ mult a b c)
  {psi : PsiFamily mult fun (A : O.FullSubcategory) a b => (L a b).obj (StableSystem.obj A.obj b)}

include hrep

omit [Category.{v'} V] [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)]
  [MonoidalCategory O.FullSubcategory] in
/-- The chosen maps are those of any family, at high levels. -/
theorem exists_hom_eq_map {A B : O.FullSubcategory} {f : A ⟶ B}
    {fs : compatibleFamilies k A.obj B.obj} (hf : Hom.mk fs = f.hom) :
    ∃ n, ∀ a b, n ≤ b → (L a b).map (fs.1 b) = hom f a b := by
  obtain ⟨gs, hg, h⟩ := hrep f
  obtain ⟨n, hn⟩ := Hom.mk_eq_mk.1 (hf.trans hg.symm)
  exact ⟨n, fun a b hb => by rw [h, hn b hb]⟩

/-- Restrictions are natural for all families of maps. -/
theorem exists_restrictFamily_natural_of_families (hn : IsNaturalFamily hom psi)
    (A A' B B' : O.FullSubcategory) (f : A ⟶ A') (g : B ⟶ B')
    (fs : compatibleFamilies k A.obj A'.obj) (gs : compatibleFamilies k B.obj B'.obj)
    (hs : compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj) (hf : Hom.mk fs = f.hom)
    (hg : Hom.mk gs = g.hom) (hfg : Hom.mk hs = (f ⊗ₘ g).hom) (d : ℕ → ℕ → ℕ → ℕ) :
    ∃ n, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
      (Ext.mk₀ ((Φ.pull _).map ((L a c ⋙ Φ.pull (ι a c)).map (hs.1 c)))).comp
          (restrictFamily hι psi A' B' (by omega : a ≤ b) (by omega : b ≤ c) (d a b c))
            (zero_add _) =
        (restrictFamily hι psi A B _ _ (d a b c)).comp (Ext.mk₀ (E.emap
          ((L b c ⋙ Φ.pull (ι b c)).map (fs.1 c)) ((L a b ⋙ Φ.pull (ι a b)).map (gs.1 b))))
            (add_zero _) := by
  obtain ⟨n, h⟩ := exists_restrictFamily_natural (psi := psi) hι hn f g
  obtain ⟨n₁, h₁⟩ := exists_hom_eq_map hrep hf
  obtain ⟨n₂, h₂⟩ := exists_hom_eq_map hrep hg
  obtain ⟨n₃, h₃⟩ := exists_hom_eq_map hrep hfg
  refine ⟨n + n₁ + n₂ + n₃, fun a b c hab hbc => ?_⟩
  dsimp only [Functor.comp_map]
  rw [h₁ b c (by omega), h₂ a b (by omega), h₃ a c (by omega)]
  exact h a b c (by omega) (by omega) _

variable [∀ P, EnoughInjectives (M P)] {N : AssociatorSystem E} [∀ a b, Mono (ι a b)]

/-- Restrictions are associative for all families of the constraint. -/
theorem exists_restrictFamily_associated_of_families (he : IsEvenFamily psi)
    {hm : IsAssociativeMult N mult} (ha : IsAssociativeFamily hom hm psi)
    {d : ℕ → ℕ → ℕ → ℕ} (hd : ∀ A B : O.FullSubcategory, ∃ n, ∀ a b c (hab : a + n ≤ b)
      (hbc : b + n ≤ c), ∀ i, i ≠ d a b c →
        restrictFamily hι psi A B (by omega : a ≤ b) (by omega : b ≤ c) i = 0)
    (hμ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
      N.assocV (Y c e) (Y b c) (Y a b) ≫ E.tmap (𝟙 _) (μ hab hbc) ≫ μ (hab.trans hbc) hce =
        E.tmap (μ hbc hce) (𝟙 _) ≫ μ hab (hbc.trans hce)) (A B D : O.FullSubcategory)
    (αs : compatibleFamilies k ((A ⊗ B) ⊗ D).obj (A ⊗ B ⊗ D).obj)
    (hαs : Hom.mk αs = (α_ A B D).hom.hom) :
    ∃ n, ∀ a b c e (hab : a + n ≤ b) (hbc : b + n ≤ c) (hce : c + n ≤ e) {l}
      (h : d a b e + d b c e = l) (h' : d a c e + d a b c = l),
      N.AreAssociated (hμ (by omega : a ≤ b) (by omega : b ≤ c) (by omega : c ≤ e))
        (AssociatorSystem.firstComp h (restrictFamily hι psi A B _ _ (d b c e))
          (restrictFamily hι psi (A ⊗ B) D _ _ (d a b e)))
        (AssociatorSystem.lastComp h' (restrictFamily hι psi B D _ _ (d a b c))
          ((Ext.mk₀ ((Φ.pull _).map ((L a e ⋙ Φ.pull (ι a e)).map (αs.1 e)))).comp
            (restrictFamily hι psi A (B ⊗ D) _ _ (d a c e)) (zero_add _))) := by
  obtain ⟨n, h⟩ := exists_restrictFamily_associated (psi := psi) hι he ha hd hμ A B D
  obtain ⟨n₁, h₁⟩ := exists_hom_eq_map hrep hαs
  refine ⟨n + n₁, fun a b c e hab hbc hce l h₂ h₃ => ?_⟩
  dsimp only [Functor.comp_map]
  rw [h₁ a e (by omega)]
  exact h a b c e (by omega) (by omega) (by omega) h₂ h₃

end StableSystems

end LanglandsSatake.PairingWindows
