import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Readings

/-!
# Readings of a pair in any spelling of the categories

The relations of the family of a product may be known over categories of modules which are those of
a system of windows up to spelling.  When each category, functor, module and class is linked to that
of the system by an equation, the relations yield a reading of the pair as they are, so that no
class has to be compared by unfolding the system.

## Main definitions

* `SatakeTheory.LinearCategory`: a linear abelian category with its structure.

## Main results

* `SatakeTheory.exists_isPairReading_of_eq`
-/

noncomputable section

universe w v v' v'' u u' u'' t

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

set_option linter.checkUnivs false in
-- the objects and the maps of a category live in two universes
/-- A linear abelian category, so that one equation compares all its structure. -/
structure LinearCategory (k : Type t) [Field k] where
  /-- The objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]

/-- **The moved classes are read at a slice**, each after one endomorphism: whatever the isomorphisms
of the sources and of the targets are, moved classes whose cuts are Gysin images of classes of the
slice are read as these. -/
def MovedReads {𝓛 𝓛₁ 𝓟 𝓟₁ : Type u} [Category.{v} 𝓛] [Category.{v} 𝓛₁] [Category.{v} 𝓟]
    [Category.{v} 𝓟₁] [Abelian 𝓛] [Abelian 𝓟] [Abelian 𝓟₁] [HasExt.{w} 𝓛] [HasExt.{w} 𝓟]
    [HasExt.{w} 𝓟₁] (p : 𝓛 ⥤ 𝓟) (q : 𝓟₁ ⥤ 𝓟) (t : 𝓟 ⥤ 𝓟) [p.Additive] [PreservesFiniteLimits p]
    [PreservesFiniteColimits p] [(q ⋙ t).Additive] [PreservesFiniteLimits (q ⋙ t)]
    [PreservesFiniteColimits (q ⋙ t)] (d : ∀ R, Ext.{w} R (t.obj R) 1) {OL L : 𝓛} (O : 𝓟)
    {K : 𝓟} {R₁ K₁ : 𝓟₁} {N₁ : 𝓛₁} (Ψ : ∀ n, Ext.{w} (p.obj L) K n)
    (read : (∀ n, Ext.{w} OL L n) → (N₁ ⟶ N₁) → ∀ n, Ext.{w} R₁ K₁ n) : Prop :=
  ∀ (u : O ⟶ p.obj OL) (r : O ⟶ q.obj R₁) (r' : t.obj K ⟶ (q ⋙ t).obj K₁),
    IsIso u → IsIso r → IsIso r' → ∃ w : N₁ ⟶ N₁, ∀ ξ z,
      (∀ n, (gradedPre u (gradedComp (gradedMap p ξ) Ψ) n).comp
          ((d _).comp (Ext.mk₀ r') (add_zero 1)) (add_comm n 1) =
        gysinClass (q ⋙ t) ((Ext.mk₀ r).comp (d _) (zero_add 1)) (m := n) rfl (z n)) →
      z = read ξ w

section Gysin

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] {k : Type t} [Field k] [∀ P, Linear k (M P)]

/-- A fibre of the family of pairs by cuts gives a source with bijective Gysin maps, and following
by the cut and an isomorphism into the slice of the products is injective. -/
theorem exists_bijective_of_hasCutFibre {T T' Y : V} {X X' : M T} {Z Z' : M T'}
    {P : FactorFibre.{t, w} k X X' Z Z'} {Q Q' : M Y}
    {G : M ((E.tensor.obj T').obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
    {G' : M ((E.tensor.obj T).obj Y) ⥤ M ((E.tensor.obj T).obj Y)}
    [(G ⋙ G').Additive] [PreservesFiniteLimits (G ⋙ G')] [PreservesFiniteColimits (G ⋙ G')]
    {c : ∀ R, Ext.{w} R (G'.obj R) 1} (h : HasCutFibre (Q := Q) (Q' := Q') (G := G) P c) :
    (∃ r : ((E.ext T Y).obj X).obj Q ⟶ G.obj (((E.ext T' Y).obj Z).obj Q), IsIso r ∧
      ∀ n, Function.Bijective (gysinClass (G ⋙ G') ((Ext.mk₀ r).comp (c _) (zero_add 1))
        (N := ((E.ext T' Y).obj Z').obj Q') (m := n) rfl)) ∧
    ∀ b₀ : G'.obj (((E.ext T Y).obj X').obj Q') ⟶ (G ⋙ G').obj (((E.ext T' Y).obj Z').obj Q'),
      IsIso b₀ → ∀ n, Function.Injective
        fun x : Ext.{w} (((E.ext T Y).obj X).obj Q) (((E.ext T Y).obj X').obj Q') n =>
          x.comp ((c _).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1) := by
  obtain ⟨⟨F, ex, gy, cls, carry, sign⟩, hF, hinj, ⟨r, hr, hγ⟩, b, hb, hcls⟩ := h
  dsimp only at hF hγ hcls
  subst hF
  have hcls' := eq_of_heq hcls
  refine ⟨⟨r, hr, fun n => ?_⟩, fun b₀ hb₀ n x y hxy => hinj n ?_⟩
  · rw [← eq_of_heq hγ]
    exact gy n
  · have e : (Ext.mk₀ b₀).comp (Ext.mk₀ (inv b₀ ≫ b)) (add_zero 0) = Ext.mk₀ b := by
      rw [Ext.mk₀_comp_mk₀, IsIso.hom_inv_id_assoc]
    have := congrArg (fun z => z.comp (Ext.mk₀ (inv b₀ ≫ b)) (add_zero _)) hxy
    dsimp only
    rw [hcls']
    simpa only [Ext.comp_assoc_of_third_deg_zero, e] using this

end Gysin

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k} {space : ℕ → ℕ → V} {obj : C → ∀ a b, M (space a b)}

/-- The products of classes of an object on any space with the bottom classes of a second one. -/
def bottomProducts {T₁ : V} {X₁ X₁' : M T₁} {A B : C} {a : ℕ}
    (source : F.obj A →ₗ[k] ∀ n, Ext.{w} X₁ X₁' n)
    (bottom : F.obj B →ₗ[k] ∀ n,
      Ext.{w} ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) (obj B 0 a) n)
    (x : F.obj A ⊗[k] F.obj B) (n : ℕ) :
    Ext.{w} (((E.ext T₁ (space 0 a)).obj X₁).obj ((Φ.pull (U.terminal.from (space 0 a))).obj U.O))
      (((E.ext T₁ (space 0 a)).obj X₁').obj (obj B 0 a)) n :=
  TensorProduct.lift ((productClasses k (E.ext T₁ (space 0 a)) X₁ X₁'
    ((Φ.pull (U.terminal.from (space 0 a))).obj U.O) (obj B 0 a)).compl₂ bottom)
      (source.rTensor (F.obj B) x) n

variable {mult : MultFamily E space} {psi : PsiFamily mult obj}
  {bottom : ∀ A b, F.obj A →ₗ[k] ∀ n,
    Ext.{w} ((Φ.pull (U.terminal.from (space 0 b))).obj U.O) (obj A 0 b) n}
  {hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (h : IsAssociativeMult N mult) (he : IsEvenFamily psi) (hn : IsNaturalFamily hom psi)
  (ha : IsAssociativeFamily hom h psi) {A B : C} {a b : ℕ}
  -- the slices of the family of the first object
  {T T₁ : V} {X X' : M T} {X₁ X₁' : M T₁}
  (F₀ : FactorFibre.{t, w} k X X' ((Φ.pull (U.terminal.from (space a b))).obj U.O) (obj A a b))
  (F₁ : FactorFibre.{t, w} k X X' X₁ X₁')
  (h₁ : ∀ n, Function.Surjective fun x : Ext.{w} X X' n => x.comp F₁.cls (add_comm n 1))
  (source : F.obj A →ₗ[k] ∀ n, Ext.{w} X₁ X₁' n)
  {G₀ : M ((E.tensor.obj (space a b)).obj (space 0 a)) ⥤ M ((E.tensor.obj T).obj (space 0 a))}
  {G₁ : M ((E.tensor.obj T₁).obj (space 0 a)) ⥤ M ((E.tensor.obj T).obj (space 0 a))}
  {C₀ C₁ : M ((E.tensor.obj T).obj (space 0 a)) ⥤ M ((E.tensor.obj T).obj (space 0 a))}
  {c₀ : ∀ R, Ext.{w} R (C₀.obj R) 1} {c₁ : ∀ R, Ext.{w} R (C₁.obj R) 1}
  (fibre₀ : HasCutFibre (G := G₀) F₀
    (Q := (Φ.pull (U.terminal.from (space 0 a))).obj U.O) (Q' := obj B 0 a) c₀)
  (fibre₁ : HasCutFibre (G := G₁) F₁
    (Q := (Φ.pull (U.terminal.from (space 0 a))).obj U.O) (Q' := obj B 0 a) c₁)
  {WS W₁ : V} (g : (E.tensor.obj T).obj (space 0 a) ⟶ WS)
  -- the spellings of the categories
  {𝓛 𝓛₀ 𝓛₁ 𝓟 𝓟₀ 𝓟₁ : Type u} [Category.{v} 𝓛] [Category.{v} 𝓛₀] [Category.{v} 𝓛₁]
  [Category.{v} 𝓟] [Category.{v} 𝓟₀] [Category.{v} 𝓟₁] [Abelian 𝓛] [Abelian 𝓛₀] [Abelian 𝓛₁]
  [Abelian 𝓟] [Abelian 𝓟₀] [Abelian 𝓟₁] [Linear k 𝓛] [Linear k 𝓛₀] [Linear k 𝓛₁] [Linear k 𝓟]
  [Linear k 𝓟₀] [Linear k 𝓟₁] [HasExt.{w} 𝓛] [HasExt.{w} 𝓛₀] [HasExt.{w} 𝓛₁] [HasExt.{w} 𝓟]
  [HasExt.{w} 𝓟₀] [HasExt.{w} 𝓟₁]
  (eL : (⟨𝓛⟩ : LinearCategory k) = ⟨M WS⟩) (eL₀ : (⟨𝓛₀⟩ : LinearCategory k) = ⟨M (space 0 b)⟩)
  (eL₁ : (⟨𝓛₁⟩ : LinearCategory k) = ⟨M W₁⟩)
  (eP : (⟨𝓟⟩ : LinearCategory k) = ⟨M ((E.tensor.obj T).obj (space 0 a))⟩)
  (eP₀ : (⟨𝓟₀⟩ : LinearCategory k) = ⟨M ((E.tensor.obj (space a b)).obj (space 0 a))⟩)
  (eP₁ : (⟨𝓟₁⟩ : LinearCategory k) = ⟨M ((E.tensor.obj T₁).obj (space 0 a))⟩)
  -- the modules
  {OL L : 𝓛} {O₀ N₀ : 𝓛₀} {ON N₁ : 𝓛₁} {O K : 𝓟} {R₀ K₀ : 𝓟₀} {R₁ K₁ : 𝓟₁}
  (hO₀ : HEq O₀ ((Φ.pull (U.terminal.from (space 0 b))).obj U.O)) (hN₀ : HEq N₀ (obj (A ⊗ B) 0 b))
  (hO : HEq O (((E.ext T (space 0 a)).obj X).obj ((Φ.pull (U.terminal.from (space 0 a))).obj U.O)))
  (hK : HEq K (((E.ext T (space 0 a)).obj X').obj (obj B 0 a)))
  (hR₀ : HEq R₀ (((E.ext (space a b) (space 0 a)).obj
    ((Φ.pull (U.terminal.from (space a b))).obj U.O)).obj
      ((Φ.pull (U.terminal.from (space 0 a))).obj U.O)))
  (hK₀ : HEq K₀ (((E.ext (space a b) (space 0 a)).obj (obj A a b)).obj (obj B 0 a)))
  (hR₁ : HEq R₁ (((E.ext T₁ (space 0 a)).obj X₁).obj
    ((Φ.pull (U.terminal.from (space 0 a))).obj U.O)))
  (hK₁ : HEq K₁ (((E.ext T₁ (space 0 a)).obj X₁').obj (obj B 0 a)))
  -- the functors
  {p : 𝓛 ⥤ 𝓟} {m : 𝓛₀ ⥤ 𝓟₀} {q₀ : 𝓟₀ ⥤ 𝓟} {q₁ : 𝓟₁ ⥤ 𝓟} {t₀ t₁ : 𝓟 ⥤ 𝓟}
  [p.Additive] [PreservesFiniteLimits p] [PreservesFiniteColimits p]
  [(q₀ ⋙ t₀).Additive] [PreservesFiniteLimits (q₀ ⋙ t₀)] [PreservesFiniteColimits (q₀ ⋙ t₀)]
  [(q₁ ⋙ t₁).Additive] [PreservesFiniteLimits (q₁ ⋙ t₁)] [PreservesFiniteColimits (q₁ ⋙ t₁)]
  (hp : HEq p (Φ.pull g)) (hm : HEq m (Φ.pull (mult 0 a b)))
  (hq₀ : HEq q₀ G₀) (hq₁ : HEq q₁ G₁) (ht₀ : HEq t₀ C₀) (ht₁ : HEq t₁ C₁)
  -- the classes
  {d₀ : ∀ R, Ext.{w} R (t₀.obj R) 1} {d₁ : ∀ R, Ext.{w} R (t₁.obj R) 1}
  (hd₀ : HEq d₀ c₀) (hd₁ : HEq d₁ c₁) {ψ : ∀ n, Ext.{w} (m.obj N₀) K₀ n}
  (hψ : HEq ψ (psi A B 0 a b))
  {b₀ : F.obj (A ⊗ B) →ₗ[k] ∀ n, Ext.{w} O₀ N₀ n} (hb₀ : HEq b₀ (bottom (A ⊗ B) b))
  {box : F.obj A ⊗[k] F.obj B → ∀ n, Ext.{w} R₁ K₁ n}
  (hbox : HEq box (bottomProducts source (bottom B a)))
  -- the family of the product
  (L₁ : FactorFibre.{t, w} k OL L ON N₁) (i : 𝓛₀ ⥤ 𝓛) [i.Additive] [i.Linear k]
  [PreservesFiniteLimits i] [PreservesFiniteColimits i] (γ : Ext.{w} OL (i.obj O₀) 1)
  (hγ : ∀ n, Function.Bijective (gysinClass i γ (N := N₀) (m := n) rfl))
  (Ψ : ∀ n, Ext.{w} (p.obj L) K n)
  (κ : F.obj A ⊗[k] F.obj B ≃ₗ[k] ∀ n, Ext.{w} ON N₁ n) (cls₀ : Ext.{w} L (i.obj N₀) 1)
  (origin : ∀ a' : O ⟶ q₀.obj R₀, IsIso a' →
    (∀ n, Function.Bijective (gysinClass (q₀ ⋙ t₀) ((Ext.mk₀ a').comp (d₀ _) (zero_add 1))
      (N := K₀) (m := n) rfl)) →
    ∃ θ : i ⋙ p ⟶ m ⋙ q₀ ⋙ t₀,
      (∀ (r : O ⟶ q₀.obj R₀) (v : R₀ ⟶ m.obj O₀), IsIso r → IsIso v →
        ∃ u : O ⟶ p.obj OL, IsIso u ∧
          ((Ext.mk₀ r).comp (d₀ _) (zero_add 1)).comp (Ext.mk₀ ((q₀ ⋙ t₀).map v)) (add_zero 1) =
            (Ext.mk₀ u).comp ((γ.mapExactFunctor p).comp (Ext.mk₀ (θ.app _)) (add_zero 1))
              (zero_add 1)) ∧
      ∀ r : t₀.obj K ⟶ (q₀ ⋙ t₀).obj K₀,
        (∀ n, Function.Injective fun x : Ext.{w} O K n =>
          x.comp ((d₀ _).comp (Ext.mk₀ r) (add_zero 1)) (add_comm n 1)) →
        ∃ cls : Ext.{w} L (i.obj N₀) 1,
          (∀ n, (Ψ n).comp ((d₀ _).comp (Ext.mk₀ r) (add_zero 1)) (add_comm n 1) =
            ((cls.mapExactFunctor p).comp (Ext.mk₀ (θ.app _)) (add_zero 1)).comp
              ((ψ n).mapExactFunctor (q₀ ⋙ t₀)) rfl) ∧
          (∃ φ : N₀ ⟶ N₀, cls = cls₀.comp (Ext.mk₀ (i.map φ)) (add_zero 1)) ∧
          Function.Bijective (fibreRestrict k i hγ cls))
  (injective_moved : Function.Injective fun x : ∀ n, Ext.{w} OL L n =>
    gradedComp (gradedMap p x) Ψ)
  (bijective₁ : Function.Bijective L₁.restrict)
  (products : MovedReads p q₁ t₁ d₁ O Ψ fun ξ (w : N₁ ⟶ N₁) =>
    box (κ.symm (gradedPost (L₁.restrict ξ) w)))

include fibre₀ fibre₁ eL eL₀ eL₁ eP eP₀ eP₁ hO₀ hN₀ hO hK hR₀ hK₀ hR₁ hK₁ hp hm hq₀ hq₁ ht₀ ht₁
  hd₀ hd₁ hψ hb₀ hbox origin injective_moved bijective₁ products in
/-- **A reading of a pair** from the relations of the family of the product, in any spelling of the
categories of modules. -/
theorem exists_isPairReading_of_eq
    (hiota : ∀ P Q, IsIso (U.iota P Q))
    (hcomp : ∀ {P Q R : V} (g : P ⟶ Q) (f : Q ⟶ R) (g' : P ⟶ R) (e : g ≫ f = g') (K : M R),
      IsIso ((Φ.compMap g f g' e).app K))
    (hB : Function.Bijective (bottom B a)) (hAB : Function.Bijective (bottom (A ⊗ B) b)) :
    ∃ (w : N₁ ⟶ N₁) (φ : N₀ ⟶ N₀) (e : F.obj (A ⊗ B) ≃ₗ[k] ∀ n, Ext.{w} OL L n),
      (∀ x, fibreRestrict k i hγ (cls₀.comp (Ext.mk₀ (i.map φ)) (add_zero 1)) (e x) = b₀ x) ∧
      IsPairReading bottom h he hn ha (factorTransport k F₀ F₁ h₁ source)
        fun x => κ.symm (gradedPost (L₁.restrict (e x)) w) := by
  cases eL; cases eL₀; cases eL₁; cases eP; cases eP₀; cases eP₁
  cases hO₀; cases hN₀; cases hO; cases hK; cases hR₀; cases hK₀; cases hR₁; cases hK₁
  cases hp; cases hm; cases hq₀; cases hq₁; cases ht₀; cases ht₁
  cases hd₀; cases hd₁; cases hψ; cases hb₀; cases hbox
  obtain ⟨⟨a', ha', hg'⟩, hinj⟩ := exists_bijective_of_hasCutFibre fibre₀
  obtain ⟨θ, exchange, special⟩ := origin a' ha' hg'
  exact exists_isPairReading h he hn ha F₀ F₁ h₁ source _ _ L₁ i γ hγ g θ Ψ κ fibre₀ fibre₁ exchange
    cls₀ (fun r hr => (special r (hinj r hr)).imp fun _ hc => ⟨hc.2.1, hc.1, hc.2.2⟩)
    injective_moved bijective₁ products hiota hcomp hB hAB

end SatakePackage.SatakeTheory

end
