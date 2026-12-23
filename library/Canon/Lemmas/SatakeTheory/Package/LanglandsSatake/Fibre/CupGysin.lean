import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClass

/-!
# Cup products and Gysin maps

Cup product with classes `c_X` and `c_Y` commutes with the Gysin map of a class `γ` once the parts
of the classes do, which holds when `c_Y · γ = γ · g_* c_X` and both commute with the endomorphisms
of the structure module.

## Main results

* `LanglandsSatake.pointPushforwardCup_comp_totalGysinMap`
* `LanglandsSatake.classOfDim_comp_gysinClassPart`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Abstract

universe w w'

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {D : Type*} [Category* D] [Abelian D]
  [HasExt.{w'} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Parts of classes that commute commute, for retracts of central classes. -/
theorem comp_parts_eq {O O₀ : C} {P P₀ : D} {d : ℕ} (γ : Ext P (F.obj O) d) (c : Ext O O 2)
    (c' : Ext P P 2) (hc : ∀ a : O ⟶ O, c.comp (Ext.mk₀ a) (add_zero 2) =
      (Ext.mk₀ a).comp c (zero_add 2))
    (hc' : ∀ a : P ⟶ P, c'.comp (Ext.mk₀ a) (add_zero 2) = (Ext.mk₀ a).comp c' (zero_add 2))
    {ι' : P₀ ⟶ P} {r' : P ⟶ P₀} (hsec : ι' ≫ r' = 𝟙 _) {ι : O₀ ⟶ O} {r : O ⟶ O₀}
    (hsec' : ι ≫ r = 𝟙 _)
    (h : c'.comp γ (rfl : 2 + d = 2 + d) = γ.comp (c.mapExactFunctor F) (add_comm d 2)) :
    ((Ext.mk₀ ι').comp (c'.comp (Ext.mk₀ r') (add_zero 2)) (zero_add 2)).comp
        ((Ext.mk₀ ι').comp (γ.comp (Ext.mk₀ (F.map r)) (add_zero d)) (zero_add d))
          (rfl : 2 + d = 2 + d) =
      ((Ext.mk₀ ι').comp (γ.comp (Ext.mk₀ (F.map r)) (add_zero d)) (zero_add d)).comp
        (((Ext.mk₀ ι).comp (c.comp (Ext.mk₀ r) (add_zero 2)) (zero_add 2)).mapExactFunctor F)
          (add_comm d 2) := by
  have hl : ((Ext.mk₀ ι').comp (c'.comp (Ext.mk₀ r') (add_zero 2)) (zero_add 2)).comp
        ((Ext.mk₀ ι').comp (γ.comp (Ext.mk₀ (F.map r)) (add_zero d)) (zero_add d)) rfl =
      (Ext.mk₀ ι').comp ((c'.comp γ (rfl : 2 + d = 2 + d)).comp (Ext.mk₀ (F.map r))
        (add_zero _)) (zero_add _) := by
    rw [Ext.comp_assoc _ _ _ (zero_add 2) rfl (by omega),
      Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc,
      ← Ext.comp_assoc_of_second_deg_zero c' (Ext.mk₀ (r' ≫ ι')), hc',
      Ext.comp_assoc _ c' _ (zero_add 2) rfl (by omega), Ext.mk₀_comp_mk₀_assoc,
      ← Category.assoc, hsec, Category.id_comp, ← Ext.comp_assoc_of_third_deg_zero]
  rw [hl, h, Ext.comp_assoc _ _ _ (zero_add d) (add_comm d 2) (by omega),
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp,
    ← Ext.mapExactFunctor_mk₀ F (r ≫ ι), ← Ext.mapExactFunctor_comp,
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (r ≫ ι)), ← hc,
    Ext.comp_assoc_of_third_deg_zero c, Ext.mk₀_comp_mk₀, Category.assoc, hsec', Category.comp_id,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero γ]

/-- A class in the middle moves past a composite with an image. -/
theorem comp_map_comp_eq {O O₀ M : C} {P : D} {d a l t₁ t₂ t : ℕ} {π : Ext P (F.obj O) d}
    {π₀ : Ext P (F.obj O₀) d} {c : Ext O O₀ a} {c' : Ext P P a}
    (hπ : c'.comp π₀ (rfl : a + d = a + d) = π.comp (c.mapExactFunctor F) (add_comm d a))
    (y : Ext O₀ M l) (h₁ : a + l = t₁) (h₂ : d + t₁ = t) (h₃ : d + l = t₂) (h₄ : a + t₂ = t) :
    π.comp ((c.comp y h₁).mapExactFunctor F) h₂ =
      c'.comp (π₀.comp (y.mapExactFunctor F) h₃) h₄ := by
  rw [Ext.mapExactFunctor_comp, ← Ext.comp_assoc _ _ _ (add_comm d a) h₁ (by omega), ← hπ,
    Ext.comp_assoc _ _ _ rfl h₃ (by omega)]

/-- In every degree the class composed with an image of a cup product is the cup product of the
composite. -/
theorem comp_cup_eq {O M : C} {P : D} {d a m : ℕ} {π : Ext P (F.obj O) d} {c : Ext O O a}
    {c' : Ext P P a}
    (hπ : c'.comp π (rfl : a + d = a + d) = π.comp (c.mapExactFunctor F) (add_comm d a)) {i : ℤ}
    (hi : (m : ℤ) = i + a + d) (x : ∀ l : { l : ℕ // (l : ℤ) = i }, Ext O M l.1) :
    (if hd : d ≤ m then π.comp ((if ha : a ≤ m - d then
        c.comp (x ⟨m - d - a, by omega⟩) (Nat.add_sub_of_le ha) else 0).mapExactFunctor F)
        (Nat.add_sub_of_le hd) else 0) =
      if ha : a ≤ m then c'.comp (if hd : d ≤ m - a then
        π.comp ((x ⟨m - a - d, by omega⟩).mapExactFunctor F) (Nat.add_sub_of_le hd) else 0)
        (Nat.add_sub_of_le ha) else 0 := by
  have key : ∀ (l₁ l₂ : { l : ℕ // (l : ℤ) = i }) {t₁ t₂ : ℕ} (h₁ : a + l₁.1 = t₁)
      (h₂ : d + t₁ = m) (h₃ : d + l₂.1 = t₂) (h₄ : a + t₂ = m),
      π.comp ((c.comp (x l₁) h₁).mapExactFunctor F) h₂ =
        c'.comp (π.comp ((x l₂).mapExactFunctor F) h₃) h₄ := by
    intro l₁ l₂ t₁ t₂ h₁ h₂ h₃ h₄
    obtain rfl : l₁ = l₂ := Subtype.ext (by have := l₁.2; have := l₂.2; omega)
    exact comp_map_comp_eq F hπ _ _ _ _ _
  split_ifs <;> try (first | (simp; done) | omega)
  exact key _ _ _ _ _ _

/-- Maps out of a sum of functors agree when they agree on each summand. -/
theorem natTrans_integerSum_ext {k : Type u} [CommRing k] {C : Type*} [Category* C]
    {H : ℤ → C ⥤ ModuleCat.{u} k} {G : C ⥤ ModuleCat.{u} k} {α β : Functor.integerSum H ⟶ G}
    (h : ∀ (e : ℤ) (M : C) (y : (H e).obj M),
      (α.app M).hom (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) e y) =
        (β.app M).hom (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) e y)) :
    α = β :=
  NatTrans.ext (funext fun M => ModuleCat.hom_ext (DirectSum.linearMap_ext k fun e =>
    LinearMap.ext fun y => h e M y))

end Abstract

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] (g : X ⟶ Y) [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] {d : ℕ}
  (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d)
  (cX : Ext (structureModule X) (structureModule X) 2)
  (cY : Ext (structureModule Y) (structureModule Y) 2)

/-- The components of `gysinInDegree`. -/
theorem gysinInDegree_eq {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {O' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (π : Ext O' ((pushforwardDModule g).obj O) d) (i j : ℤ) (h : i + d = j)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (x : IntExt O M i) :
    gysinInDegree π i j h M x = fun m => if hm : d ≤ m.1 then
      π.comp ((x ⟨m.1 - d, by have := m.2; omega⟩).mapExactFunctor (pushforwardDModule g))
        (Nat.add_sub_of_le hm) else 0 := by
  funext m
  simp only [gysinInDegree, LinearMap.pi_apply]
  split_ifs <;> rfl

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The components of `cupInDegree`. -/
theorem cupInDegree_eq {a : ℕ} {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (c : Ext O O a) (i j : ℤ) (h : i + a = j)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (x : IntExt O M i) :
    cupInDegree X c i j h M x = fun m => if hm : a ≤ m.1 then
      c.comp (x ⟨m.1 - a, by have := m.2; omega⟩) (Nat.add_sub_of_le hm) else 0 := by
  funext m
  simp only [cupInDegree, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Composition with a class commutes with cup products when the classes do. -/
theorem gysinInDegree_cupInDegree {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {O' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {π : Ext O' ((pushforwardDModule g).obj O) d} {c : Ext O O 2} {c' : Ext O' O' 2}
    (hc : c'.comp π (rfl : 2 + d = 2 + d) =
      π.comp (c.mapExactFunctor (pushforwardDModule g)) (add_comm d 2))
    {i i' j j' : ℤ} (h₁ : i + (2 : ℕ) = i') (h₂ : i' + d = j') (h₃ : i + d = j)
    (h₄ : j + (2 : ℕ) = j') {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (x : IntExt O M i) :
    gysinInDegree π i' j' h₂ M (cupInDegree X c i i' h₁ M x) =
      cupInDegree Y c' j j' h₄ _ (gysinInDegree π i j h₃ M x) := by
  rw [gysinInDegree_eq g π i' j' h₂, gysinInDegree_eq g π i j h₃, cupInDegree_eq c i i' h₁,
    cupInDegree_eq c' j j' h₄]
  exact funext fun m => comp_cup_eq (pushforwardDModule g) hc (by have := m.2; omega) x

omit [Smooth Y.hom] in
/-- Cup product on a class of one degree. -/
theorem pointPushforwardCup_lof {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    (c : Ext (structureModule Z) (structureModule Z) 2) (e : ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) (y : (pointPushforward Z e).obj M) :
    ((pointPushforwardCup Z c).app M).hom
        (DirectSum.lof k ℤ (fun e => ((pointPushforward Z e).obj M : Type u)) e y) =
      DirectSum.lof k ℤ (fun e => ((pointPushforward Z e).obj M : Type u)) (e + ((2 : ℕ) : ℤ))
        (fun n => cupInDegree Z (classOfDim Z c n) _ _ (by omega) M (y n)) :=
  Functor.integerSumShiftApp_lof _ _ M e y

/-- The Gysin map on a class of one degree. -/
theorem totalGysinMap_lof (e : ℤ) (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (y : (pointPushforward X e).obj M) :
    ((totalGysinMap γ).app M).hom
        (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e y) =
      DirectSum.lof k ℤ
        (fun e => ((pointPushforward Y e).obj ((pushforwardDModule g).obj M) : Type u)) e
        (fun p => gysinPart γ e p M y) :=
  DirectSum.lmap_lof (fun e => ((gysinMap γ e).app M).hom) e y

/-- The components of the Gysin map. -/
private theorem gysinPart_eq (e : ℤ) (p : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    gysinPart γ e p M = if hp : d ≤ p then gysinInDegree (gysinClassPart γ p (p - d))
      (((p - d : ℕ) : ℤ) + e) ((p : ℤ) + e) (by omega) M ∘ₗ LinearMap.proj (p - d) else 0 :=
  rfl

/-- The component of the Gysin map commutes with cup products when the parts of the classes do. -/
private theorem gysinPart_cupInDegree {p : ℕ}
    (hkey : d ≤ p → (classOfDim Y cY p).comp (gysinClassPart γ p (p - d))
        (rfl : 2 + d = 2 + d) =
      (gysinClassPart γ p (p - d)).comp
        ((classOfDim X cX (p - d)).mapExactFunctor (pushforwardDModule g)) (add_comm d 2))
    (e : ℤ) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (y : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    gysinPart γ (e + ((2 : ℕ) : ℤ)) p M
        (fun n => cupInDegree X (classOfDim X cX n) _ _ (by omega) M (y n)) =
      cupInDegree Y (classOfDim Y cY p) ((p : ℤ) + e) ((p : ℤ) + (e + ((2 : ℕ) : ℤ))) (by omega) _
        (gysinPart γ e p M y) := by
  by_cases hp : d ≤ p
  · refine (LinearMap.congr_fun ((gysinPart_eq g γ _ p M).trans (dif_pos hp)) _).trans (Eq.trans ?_
      (congrArg (cupInDegree Y (classOfDim Y cY p) _ _ _ _)
        (LinearMap.congr_fun ((gysinPart_eq g γ e p M).trans (dif_pos hp)) y)).symm)
    exact gysinInDegree_cupInDegree g (hkey hp) (by omega) (by omega) (by omega) (by omega) _
  · exact (LinearMap.congr_fun ((gysinPart_eq g γ _ p M).trans (dif_neg hp)) _).trans
      ((congrArg (cupInDegree Y (classOfDim Y cY p) _ _ _ _)
        (LinearMap.congr_fun ((gysinPart_eq g γ e p M).trans (dif_neg hp)) y)).trans
            (map_zero _)).symm

/-- **Cup products commute with a Gysin map** when they commute with the parts of its class. -/
theorem pointPushforwardCup_comp_totalGysinMap
    (hkey : ∀ p, d ≤ p → (classOfDim Y cY p).comp (gysinClassPart γ p (p - d))
        (rfl : 2 + d = 2 + d) =
      (gysinClassPart γ p (p - d)).comp
        ((classOfDim X cX (p - d)).mapExactFunctor (pushforwardDModule g)) (add_comm d 2)) :
    pointPushforwardCup X cX ≫ totalGysinMap γ =
      totalGysinMap γ ≫ Functor.whiskerLeft (pushforwardDModule g) (pointPushforwardCup Y cY) := by
  refine natTrans_integerSum_ext (H := pointPushforward X) fun e M y => ?_
  refine ((congrArg ((totalGysinMap γ).app M).hom (pointPushforwardCup_lof cX e M y)).trans
    (totalGysinMap_lof g γ _ M _)).trans (Eq.trans ?_ ((congrArg
      ((pointPushforwardCup Y cY).app _).hom (totalGysinMap_lof g γ e M y)).trans
        (pointPushforwardCup_lof cY e _ _)).symm)
  exact congrArg _ (funext fun p => gysinPart_cupInDegree g γ cX cY (hkey p) e y)

/-- The parts commute when the classes do and are central among endomorphisms. -/
theorem classOfDim_comp_gysinClassPart
    (hX : ∀ a : structureModule X ⟶ structureModule X,
      cX.comp (Ext.mk₀ a) (add_zero 2) = (Ext.mk₀ a).comp cX (zero_add 2))
    (hY : ∀ a : structureModule Y ⟶ structureModule Y,
      cY.comp (Ext.mk₀ a) (add_zero 2) = (Ext.mk₀ a).comp cY (zero_add 2))
    (h : cY.comp γ (rfl : 2 + d = 2 + d) =
      γ.comp (cX.mapExactFunctor (pushforwardDModule g)) (add_comm d 2)) (p n : ℕ) :
    (classOfDim Y cY p).comp (gysinClassPart γ p n) (rfl : 2 + d = 2 + d) =
      (gysinClassPart γ p n).comp ((classOfDim X cX n).mapExactFunctor (pushforwardDModule g))
        (add_comm d 2) :=
  comp_parts_eq (pushforwardDModule g) γ cX cY hX hY 
    (sectionsSupportedInι_retraction_self p) (sectionsSupportedInι_retraction_self n) h

end SatakePackage.LanglandsSatake

end
