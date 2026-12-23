import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSliceData

/-!
# Readings of the families of a pair

On windows of families a transport of the first object of a pair carries the pair when the
families of the pair are read at the first point as the pairing and at the second one as products
of classes of the two objects.  The map giving the products is a reading of the pair.  The data of
the family of the product, each given apart, yield a reading by a Künneth equivalence.

## Main definitions

* `SatakeTheory.IsPairReading`: the readings of a pair along a transport of its first object.

## Main results

* `SatakeTheory.exists_isPairReading`: a reading from the family of the product.
-/

noncomputable section

universe w v v' v'' u u' u'' t

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open SatakePackage

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k} {space : ℕ → ℕ → V} {obj : C → ∀ a b, M (space a b)}
  {mult : MultFamily E space} {psi : PsiFamily mult obj}
  {bottom : ∀ A b, F.obj A →ₗ[k] ∀ n,
    Ext.{w} ((Φ.pull (U.terminal.from (space 0 b))).obj U.O) (obj A 0 b) n}
  {hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (h : IsAssociativeMult N mult) (he : IsEvenFamily psi) (hn : IsNaturalFamily hom psi)
  (ha : IsAssociativeFamily hom h psi) {A B : C} {a b : ℕ}

variable (bottom) in
/-- A map to products of classes through which, along a transport of the first object, the
families of a pair are read at the second point, while they read as the pairing at the first. -/
def IsPairReading (R : FactorTransport.{t, w} k (F.obj A)
      (∀ n, Ext.{w} ((Φ.pull (U.terminal.from (space a b))).obj U.O) (obj A a b) n))
    (r : F.obj (A ⊗ B) → F.obj A ⊗[k] F.obj B) : Prop :=
  ∃ S : PairTransport R ((ofFamilies U mult hom h psi he hn ha).bottomBox k bottom A B a b)
      ((ofFamilies U mult hom h psi he hn ha).pair k A B 0 a b ∘ₗ bottom (A ⊗ B) b),
    (∀ x, S.res₀ (S.family x) =
      (ofFamilies U mult hom h psi he hn ha).pair k A B 0 a b (bottom (A ⊗ B) b x)) ∧
    ∀ x, S.res₁ (S.family x) = S.box₁ (R.source.rTensor (F.obj B) (r x))

variable
  -- the slices of the family of the first object
  {T T₁ : V} {X X' : M T} {X₁ X₁' : M T₁}
  (F₀ : FactorFibre.{t, w} k X X' ((Φ.pull (U.terminal.from (space a b))).obj U.O) (obj A a b))
  (F₁ : FactorFibre.{t, w} k X X' X₁ X₁')
  (h₁ : ∀ n, Function.Surjective fun x : Ext.{w} X X' n => x.comp F₁.cls (add_comm n 1))
  (source : F.obj A →ₗ[k] ∀ n, Ext.{w} X₁ X₁' n)
  {G₀ : M ((E.tensor.obj (space a b)).obj (space 0 a)) ⥤ M ((E.tensor.obj T).obj (space 0 a))}
  {G₁ : M ((E.tensor.obj T₁).obj (space 0 a)) ⥤ M ((E.tensor.obj T).obj (space 0 a))}
  {C₀ C₁ : M ((E.tensor.obj T).obj (space 0 a)) ⥤ M ((E.tensor.obj T).obj (space 0 a))}
  [(G₀ ⋙ C₀).Additive] [PreservesFiniteLimits (G₀ ⋙ C₀)] [PreservesFiniteColimits (G₀ ⋙ C₀)]
  [(G₁ ⋙ C₁).Additive] [PreservesFiniteLimits (G₁ ⋙ C₁)] [PreservesFiniteColimits (G₁ ⋙ C₁)]
  (c₀ : ∀ R, Ext.{w} R (C₀.obj R) 1) (c₁ : ∀ R, Ext.{w} R (C₁.obj R) 1)
  -- the family of the product
  {WS W₁ : V} {OL L : M WS} {ON N₁ : M W₁} (L₁ : FactorFibre.{t, w} k OL L ON N₁)
  (i : M (space 0 b) ⥤ M WS) [i.Additive] [i.Linear k] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i]
  (γ : Ext.{w} OL (i.obj ((Φ.pull (U.terminal.from (space 0 b))).obj U.O)) 1)
  (hγ : ∀ n, Function.Bijective (gysinClass i γ (N := obj (A ⊗ B) 0 b) (m := n) rfl))
  (g : (E.tensor.obj T).obj (space 0 a) ⟶ WS)
  (θ : i ⋙ Φ.pull g ⟶ Φ.pull (mult 0 a b) ⋙ G₀ ⋙ C₀)
  (Ψ : ∀ n, Ext.{w} ((Φ.pull g).obj L) (((E.ext T (space 0 a)).obj X').obj (obj B 0 a)) n)
  (kunneth : F.obj A ⊗[k] F.obj B ≃ₗ[k] ∀ n, Ext.{w} ON N₁ n)
  -- its relations
  (fibre₀ : HasCutFibre (G := G₀) F₀
    (Q := (Φ.pull (U.terminal.from (space 0 a))).obj U.O) (Q' := obj B 0 a) c₀)
  (fibre₁ : HasCutFibre (G := G₁) F₁
    (Q := (Φ.pull (U.terminal.from (space 0 a))).obj U.O) (Q' := obj B 0 a) c₁)
  (exchange : ∀ (r : ((E.ext T (space 0 a)).obj X).obj
        ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) ⟶
      G₀.obj (((E.ext (space a b) (space 0 a)).obj
        ((Φ.pull (U.terminal.from (space a b))).obj U.O)).obj
          ((Φ.pull (U.terminal.from (space 0 a))).obj U.O)))
    (v : ((E.ext (space a b) (space 0 a)).obj
        ((Φ.pull (U.terminal.from (space a b))).obj U.O)).obj
          ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) ⟶
      (Φ.pull (mult 0 a b)).obj ((Φ.pull (U.terminal.from (space 0 b))).obj U.O)),
    IsIso r → IsIso v →
    ∃ u : ((E.ext T (space 0 a)).obj X).obj
        ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) ⟶ (Φ.pull g).obj OL, IsIso u ∧
      ((Ext.mk₀ r).comp (c₀ _) (zero_add 1)).comp (Ext.mk₀ ((G₀ ⋙ C₀).map v)) (add_zero 1) =
        (Ext.mk₀ u).comp ((γ.mapExactFunctor (Φ.pull g)).comp (Ext.mk₀ (θ.app _))
          (add_zero 1)) (zero_add 1))
  (cls₀ : Ext.{w} L (i.obj (obj (A ⊗ B) 0 b)) 1)
  (special : ∀ r : C₀.obj (((E.ext T (space 0 a)).obj X').obj (obj B 0 a)) ⟶
      (G₀ ⋙ C₀).obj (((E.ext (space a b) (space 0 a)).obj (obj A a b)).obj (obj B 0 a)),
    IsIso r → ∃ cls, (∃ φ : obj (A ⊗ B) 0 b ⟶ obj (A ⊗ B) 0 b,
        cls = cls₀.comp (Ext.mk₀ (i.map φ)) (add_zero 1)) ∧
      (∀ n, (Ψ n).comp ((c₀ _).comp (Ext.mk₀ r) (add_zero 1)) (add_comm n 1) =
        ((cls.mapExactFunctor (Φ.pull g)).comp (Ext.mk₀ (θ.app _)) (add_zero 1)).comp
          ((psi A B 0 a b n).mapExactFunctor (G₀ ⋙ C₀)) rfl) ∧
      Function.Bijective (fibreRestrict k i hγ cls))
  (injective_moved : Function.Injective fun x : ∀ n, Ext.{w} OL L n =>
    gradedComp (gradedMap (Φ.pull g) x) Ψ)
  (bijective₁ : Function.Bijective L₁.restrict)
  (products : ∀ (u : ((E.ext T (space 0 a)).obj X).obj
        ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) ⟶ (Φ.pull g).obj OL)
    (r : ((E.ext T (space 0 a)).obj X).obj
        ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) ⟶
      G₁.obj (((E.ext T₁ (space 0 a)).obj X₁).obj
        ((Φ.pull (U.terminal.from (space 0 a))).obj U.O)))
    (r' : C₁.obj (((E.ext T (space 0 a)).obj X').obj (obj B 0 a)) ⟶
      (G₁ ⋙ C₁).obj (((E.ext T₁ (space 0 a)).obj X₁').obj (obj B 0 a))),
    IsIso u → IsIso r → IsIso r' →
    ∃ w : N₁ ⟶ N₁, ∀ ξ z,
      (∀ n, (gradedPre u (gradedComp (gradedMap (Φ.pull g) ξ) Ψ) n).comp
          ((c₁ _).comp (Ext.mk₀ r') (add_zero 1)) (add_comm n 1) =
        gysinClass (G₁ ⋙ C₁) ((Ext.mk₀ r).comp (c₁ _) (zero_add 1)) (m := n) rfl (z n)) →
      z = TensorProduct.lift ((productClasses k (E.ext T₁ (space 0 a)) X₁ X₁' _ _).compl₂
        (bottom B a)) (source.rTensor (F.obj B) (kunneth.symm (gradedPost (L₁.restrict ξ) w))))

include fibre₀ fibre₁ exchange special injective_moved bijective₁ products in
/-- **A reading of a pair** by the Künneth equivalence of its family at the second point after an
endomorphism, from the relations of the family of the product. -/
theorem exists_isPairReading
    (hiota : ∀ P Q, IsIso (U.iota P Q))
    (hcomp : ∀ {P Q R : V} (g : P ⟶ Q) (f : Q ⟶ R) (g' : P ⟶ R) (e : g ≫ f = g') (K : M R),
      IsIso ((Φ.compMap g f g' e).app K))
    (hB : Function.Bijective (bottom B a)) (hAB : Function.Bijective (bottom (A ⊗ B) b)) :
    ∃ (w : N₁ ⟶ N₁) (φ : obj (A ⊗ B) 0 b ⟶ obj (A ⊗ B) 0 b)
      (e : F.obj (A ⊗ B) ≃ₗ[k] ∀ n, Ext.{w} OL L n),
      (∀ x, fibreRestrict k i hγ (cls₀.comp (Ext.mk₀ (i.map φ)) (add_zero 1)) (e x) =
        bottom (A ⊗ B) b x) ∧
      IsPairReading bottom h he hn ha (factorTransport k F₀ F₁ h₁ source)
        fun x => kunneth.symm (gradedPost (L₁.restrict (e x)) w) := by
  let D : ObjectSlices (k := k) U F obj A a b :=
    { T := T, T₁ := T₁, unit := X, family := X', unit₁ := X₁, module₁ := X₁', fibre₀ := F₀,
      fibre₁ := F₁, surjective₁ := h₁, source := source, G₀ := G₀, G₁ := G₁, C₀ := C₀, C₁ := C₁,
      c₀ := c₀, c₁ := c₁ }
  let K : PairFamilySlices mult D B :=
    { space₀ := WS, space₁ := W₁, unit := OL, family := L, unit₁ := ON, module₁ := N₁,
      fibre₁ := L₁, push := i, γ := γ, gysin_bijective := hγ, map := g, θ := θ, moved := Ψ,
      kunneth := kunneth }
  have hK : IsPairFamily psi bottom K
      (fun φ => ∃ w : N₁ ⟶ N₁, ∀ z, φ z = kunneth.symm (gradedPost z w))
      (fun cls => ∃ φ : obj (A ⊗ B) 0 b ⟶ obj (A ⊗ B) 0 b,
        cls = cls₀.comp (Ext.mk₀ (i.map φ)) (add_zero 1)) :=
    { fibre₀ := fibre₀
      fibre₁ := fibre₁
      exchange := exchange
      special := special
      injective_moved := injective_moved
      bijective₁ := bijective₁
      products := fun u r r' hu hr hr' => by
        obtain ⟨w, hw⟩ := products u r r' hu hr hr'
        exact ⟨_, ⟨w, fun _ => rfl⟩, hw⟩ }
  obtain ⟨φ, ⟨w, hw⟩, _, ⟨φ', rfl⟩, e, hbe, S, hres, hgen⟩ :=
    hK.exists_pairTransport h he hn ha hiota hcomp hB hAB
  exact ⟨w, φ', e, hbe, S, hres, fun x => (hgen x).trans (by rw [hw]; rfl)⟩

end SatakePackage.SatakeTheory

end
