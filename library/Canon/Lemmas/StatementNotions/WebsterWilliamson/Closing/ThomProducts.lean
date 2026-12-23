import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ThomDegrees

/-!
# The Thom isomorphism and extensions of sheaves

The Thom isomorphism of a sum of line bundles is natural in the sheaf on the quotient stack, for
extensions as well as for morphisms of sheaves.

## Main definitions

* `WebsterWilliamson.QuotientStack.Classes.precomp`: the composition of classes with an extension.
* `WebsterWilliamson.QuotientStack.lineSum.zerosFunctor`: the restriction of inverse images to the
  zeros of some coordinates.
* `WebsterWilliamson.QuotientStack.lineSum.extZeros`: the restriction of extensions.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.thomAt_comp`: the Thom isomorphism respects extensions.
* `WebsterWilliamson.QuotientStack.lineSum.thomAt_mk₀_comp`: the Thom isomorphism respects
  morphisms of sheaves.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson.QuotientStack

/-- Two commutative squares of extensions and morphisms. -/
theorem comp_mk₀_comp {A : Type*} [Category* A] [Abelian A] [HasExt.{w} A] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : A}
    {m : ℕ} {x : Ext X₁ X₂ m} {y : Ext Y₁ Y₂ m} {z : Ext Z₁ Z₂ m} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    {g₁ : Y₁ ⟶ Z₁} {g₂ : Y₂ ⟶ Z₂}
    (h : x.comp (Ext.mk₀ f₂) (add_zero m) = (Ext.mk₀ f₁).comp y (zero_add m))
    (h' : y.comp (Ext.mk₀ g₂) (add_zero m) = (Ext.mk₀ g₁).comp z (zero_add m)) :
    x.comp (Ext.mk₀ (f₂ ≫ g₂)) (add_zero m) = (Ext.mk₀ (f₁ ≫ g₁)).comp z (zero_add m) := by
  rw [← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, h,
    Ext.comp_assoc_of_third_deg_zero, h']
  exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {S T : QuotientStack k}

section Precomp

variable [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {P Q P' Q' : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {m n n' : ℕ} {b : ℤ}

namespace Classes

/-- The composition of classes with an extension. -/
def precomp (x : Ext P Q m) : Classes Q →ₗ[ℤ_[ℓ]] Classes P :=
  .pi fun b ↦ .pi fun n ↦ if h : m ≤ n then x.precompOfLinear ℤ_[ℓ] (constantSheaf F ℓ ∅ b)
    (Nat.add_sub_cancel' h) ∘ₗ component b (n - m) else 0

theorem precomp_apply_of_lt (x : Ext P Q m) (hn : n < m) (y : Classes Q) : precomp x y b n = 0 :=
  congrArg (fun f : Classes Q →ₗ[ℤ_[ℓ]] Ext P (constantSheaf F ℓ ∅ b) n ↦ f y) (dif_neg hn.not_ge)

theorem precomp_apply (x : Ext P Q m) (hn : m + n = n') (y : Classes Q) :
    precomp x y b n' = x.comp (y b n) hn := by
  subst hn
  rw [precomp, LinearMap.pi_apply, LinearMap.pi_apply, dif_pos (Nat.le_add_right m n)]
  have h (n' : ℕ) (h : n' = n) (h' : m + n' = m + n) :
      x.comp (y b n') h' = x.comp (y b n) rfl := by
    subst h
    rfl
  exact h _ (Nat.add_sub_cancel_left m n) (Nat.add_sub_cancel' (Nat.le_add_right m n))

theorem eq_precomp (x : Ext P Q m) {y : Classes Q} {z : Classes P}
    (h₀ : ∀ b n, n < m → z b n = 0) (h : ∀ b n, z b (m + n) = x.comp (y b n) rfl) :
    z = precomp x y := by
  funext b n
  obtain hn | hn := lt_or_ge n m
  · rw [h₀ b n hn, precomp_apply_of_lt x hn]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [h, precomp_apply x rfl]

theorem comap_precomp {x : Ext P Q m} {x' : Ext P' Q' m} {f : P' ⟶ P} {g : Q' ⟶ Q}
    (h : x'.comp (Ext.mk₀ g) (add_zero m) = (Ext.mk₀ f).comp x (zero_add m)) (y : Classes Q) :
    comap f (precomp x y) = precomp x' (comap g y) := by
  refine eq_precomp x' (fun b n hn ↦ ?_) fun b n ↦ ?_
  · rw [comap_apply, precomp_apply_of_lt x hn, Ext.comp_zero]
  · rw [comap_apply, comap_apply, precomp_apply x rfl, ← Ext.comp_assoc_of_second_deg_zero, h]
    exact (Ext.comp_assoc _ _ _ _ _ (by omega)).symm

theorem pull_precomp {φ : Map S T} (hφ : φ.IsSmooth)
    {X Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (x : Ext X Y m) (y : Classes Y) :
    pull @hφ X (precomp x y) =
      precomp (x.mapExactFunctor (inverseImage hφ ℤ_[ℓ])) (pull @hφ Y y) := by
  refine eq_precomp _ (fun b n hn ↦ ?_) fun b n ↦ ?_
  · rw [pull_apply, precomp_apply_of_lt x hn, map_zero]
  · rw [pull_apply, pull_apply, precomp_apply x rfl, extMap_comp ℤ_[ℓ] _ (.refl _)]
    refine congrArg (Ext.comp · _ rfl) ?_
    simp [extMap_apply]

end Classes

theorem ChernClasses.precomp_mul (c : ChernClasses.{w} k F ℓ) (χ : Character S) (x : Ext P Q m)
    (y : Classes Q) : Classes.precomp x (c.mul χ y) = c.mul χ (Classes.precomp x y) := by
  refine c.eq_mul (fun b n hn ↦ ?_) fun {b b'} hb n ↦ ?_
  · obtain h | h := lt_or_ge n m
    · rw [Classes.precomp_apply_of_lt x h]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Classes.precomp_apply x rfl, c.mul_apply_of_lt χ (by omega), Ext.comp_zero]
  · obtain h | h := lt_or_ge n m
    · rw [Classes.precomp_apply_of_lt x h, Ext.zero_comp]
      obtain h' | h' := lt_or_ge (n + 2) m
      · exact Classes.precomp_apply_of_lt x h' _
      · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le h'
        rw [Classes.precomp_apply x hn'.symm, c.mul_apply_of_lt χ (by omega), Ext.comp_zero]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Classes.precomp_apply x rfl, Classes.precomp_apply x (n := n + 2) (by omega),
        c.mul_apply χ hb rfl, Ext.comp_assoc _ _ _ rfl rfl (by omega)]

theorem ChernClasses.precomp_eval [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ) {ι : Type}
    (χ : ι → Character S) (x : Ext P Q m) (p : MvPolynomial ι ℤ_[ℓ]) (y : Classes Q) :
    Classes.precomp x (c.eval χ p y) = c.eval χ p (Classes.precomp x y) := by
  induction p using MvPolynomial.induction_on generalizing y with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact map_smul _ r y
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, c.eval_X, c.eval_X, Module.End.mul_apply, Module.End.mul_apply, hp,
      c.precomp_mul]

end Precomp

namespace lineSum

variable {ι : Type} {χ : ι → Character S} (hπ : (projection χ).IsSmooth) (I : Finset ι)

section Functor

variable (F ℓ)

/-- The restrictions of inverse images to the zeros of some coordinates. -/
def zerosFunctor : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) ⥤
    Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]) :=
  inverseImage hπ ℤ_[ℓ] ⋙ (zeroParts F ℤ_[ℓ] (coordinate χ)).obj I

instance : (zerosFunctor F ℓ @hπ I).Additive :=
  inferInstanceAs (inverseImage hπ ℤ_[ℓ] ⋙ (zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).Additive

instance : PreservesFiniteLimits (zerosFunctor F ℓ @hπ I) :=
  comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (zerosFunctor F ℓ @hπ I) :=
  comp_preservesFiniteColimits _ _

/-- The restriction of inverse images to the zeros. -/
def zerosπ : inverseImage hπ ℤ_[ℓ] ⟶ zerosFunctor F ℓ @hπ I :=
  Functor.whiskerLeft (inverseImage hπ ℤ_[ℓ]) (closedPartπ _)

end Functor

variable {P Q : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}

/-- The map of the restrictions to the zeros of some coordinates for a morphism of sheaves. -/
abbrev zerosFunctorMap (f : P ⟶ Q) : zeros @hπ P I ⟶ zeros @hπ Q I :=
  closedPartHom le_rfl ((inverseImage hπ ℤ_[ℓ]).map f)

section Map

variable {χ' : ι → Character T} (hπ' : (projection χ').IsSmooth) {φ : Map S T} (hφ : φ.IsSmooth)
  {h : ∀ i, (χ' i).pullback φ = χ i} (hΦ : (map φ h).IsSmooth)
  {P' Q' : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}

theorem map_sheafHom (f : P ⟶ Q) (g : Q ⟶ (inverseImage hφ ℤ_[ℓ]).obj P') :
    (inverseImage hπ ℤ_[ℓ]).map f ≫ sheafHom @hπ @hπ' @hφ @hΦ g =
      sheafHom @hπ @hπ' @hφ @hΦ (f ≫ g) := by
  rw [sheafHom, sheafHom, squareMap, squareMap, Functor.map_comp_assoc]

theorem map_zerosHom (f : P ⟶ Q) (g : Q ⟶ (inverseImage hφ ℤ_[ℓ]).obj P') :
    zerosFunctorMap @hπ I f ≫ zerosHom @hπ @hπ' @hφ @hΦ g I =
      zerosHom @hπ @hπ' @hφ @hΦ (f ≫ g) I := by
  rw [← cancel_epi (toZeros @hπ P I), toZeros_zerosHom, ← map_sheafHom @hπ @hπ' @hφ @hΦ,
    toClosedPart_closedPartHom_assoc, toZeros_zerosHom, Category.assoc]

theorem sheafHom_map (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj P') (g : P' ⟶ Q') :
    sheafHom @hπ @hπ' @hφ @hΦ f ≫ (inverseImage hΦ ℤ_[ℓ]).map ((inverseImage hπ' ℤ_[ℓ]).map g) =
      sheafHom @hπ @hπ' @hφ @hΦ (f ≫ (inverseImage hφ ℤ_[ℓ]).map g) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ?_))
  rfl

theorem zerosHom_map (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj P') (g : P' ⟶ Q') :
    zerosHom @hπ @hπ' @hφ @hΦ f I ≫ (inverseImage hΦ ℤ_[ℓ]).map (zerosFunctorMap @hπ' I g) =
      zerosHom @hπ @hπ' @hφ @hΦ (f ≫ (inverseImage hφ ℤ_[ℓ]).map g) I := by
  rw [← cancel_epi (toZeros @hπ P I), toZeros_zerosHom, ← sheafHom_map @hπ @hπ' @hφ @hΦ,
    reassoc_of% toZeros_zerosHom @hπ @hπ' @hφ @hΦ f I, ← Functor.map_comp,
    toClosedPart_closedPartHom, Functor.map_comp, Category.assoc]

/-- The maps of the restrictions to the zeros for inverse images. -/
def zerosNatTrans : inverseImage hφ ℤ_[ℓ] ⋙ zerosFunctor F ℓ @hπ I ⟶
    zerosFunctor F ℓ @hπ' I ⋙ inverseImage hΦ ℤ_[ℓ] where
  app X := zerosHom @hπ @hπ' @hφ @hΦ (𝟙 ((inverseImage hφ ℤ_[ℓ]).obj X)) I
  naturality X Y f := by
    refine (map_zerosHom @hπ I @hπ' @hφ @hΦ _ _).trans
      (.trans ?_ (zerosHom_map @hπ I @hπ' @hφ @hΦ _ f).symm)
    rw [Category.comp_id, Category.id_comp]

end Map

section Classes

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {m : ℕ}

/-- The restriction of extensions to the zeros of some coordinates. -/
def extZeros (x : Ext P Q m) : Ext (zeros @hπ P I) (zeros @hπ Q I) m :=
  x.mapExactFunctor (zerosFunctor F ℓ @hπ I)

theorem mapExactFunctor_comp_toZeros (x : Ext P Q m) :
    (x.mapExactFunctor (inverseImage hπ ℤ_[ℓ])).comp (Ext.mk₀ (toZeros @hπ Q I)) (add_zero m) =
      (Ext.mk₀ (toZeros @hπ P I)).comp (extZeros @hπ I x) (zero_add m) :=
  mapExactFunctor_comp_mk₀_app (zerosπ F ℓ @hπ I) x

variable {χ' : ι → Character T} (hπ' : (projection χ').IsSmooth) {φ : Map S T} (hφ : φ.IsSmooth)
  {h : ∀ i, (χ' i).pullback φ = χ i} (hΦ : (map φ h).IsSmooth)
  {P' Q' : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}

theorem mapExactFunctor_comp_zerosHom {f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj P'}
    {g : Q ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q'} {x : Ext P Q m} {x' : Ext P' Q' m}
    (hx : x.comp (Ext.mk₀ g) (add_zero m) =
      (Ext.mk₀ f).comp (x'.mapExactFunctor (inverseImage hφ ℤ_[ℓ])) (zero_add m)) :
    (extZeros @hπ I x).comp (Ext.mk₀ (zerosHom @hπ @hπ' @hφ @hΦ g I)) (add_zero m) =
      (Ext.mk₀ (zerosHom @hπ @hπ' @hφ @hΦ f I)).comp
        ((extZeros @hπ' I x').mapExactFunctor (inverseImage hΦ ℤ_[ℓ])) (zero_add m) := by
  have := comp_preservesFiniteLimits (inverseImage hφ ℤ_[ℓ]) (zerosFunctor F ℓ @hπ I)
  have := comp_preservesFiniteColimits (inverseImage hφ ℤ_[ℓ]) (zerosFunctor F ℓ @hπ I)
  have := comp_preservesFiniteLimits (zerosFunctor F ℓ @hπ' I) (inverseImage hΦ ℤ_[ℓ])
  have := comp_preservesFiniteColimits (zerosFunctor F ℓ @hπ' I) (inverseImage hΦ ℤ_[ℓ])
  have h₁ := mapExactFunctor_comp_mk₀_app (zerosNatTrans @hπ I @hπ' @hφ @hΦ) x'
  rw [mapExactFunctor_functor_comp, mapExactFunctor_functor_comp] at h₁
  have h₂ := congrArg (Ext.mapExactFunctor (zerosFunctor F ℓ @hπ I)) hx
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀] at h₂
  rw [← Category.comp_id g, ← Category.comp_id f, ← map_zerosHom, ← map_zerosHom]
  exact comp_mk₀_comp h₂ h₁

variable [NeZero (ℓ : k)]

theorem pullZeros_precomp {f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj P'}
    {g : Q ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q'} {x : Ext P Q m} {x' : Ext P' Q' m}
    (hx : x.comp (Ext.mk₀ g) (add_zero m) =
      (Ext.mk₀ f).comp (x'.mapExactFunctor (inverseImage hφ ℤ_[ℓ])) (zero_add m))
    (z : Classes (zeros @hπ' Q' I)) : pullZeros @hπ @hπ' @hφ @hΦ f I
        (Classes.precomp (extZeros @hπ' I x') z) =
      Classes.precomp (extZeros @hπ I x)
        (pullZeros @hπ @hπ' @hφ @hΦ g I z) :=
  (congrArg _ (Classes.pull_precomp @hΦ _ z)).trans
    (Classes.comap_precomp (mapExactFunctor_comp_zerosHom @hπ I @hπ' @hφ @hΦ hx) _)

end Classes

section Thom

variable [NeZero (ℓ : k)] [IsAlgClosed F] [Finite ι]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {m : ℕ}
  (c : ChernClasses.{w} k F ℓ) (d : SmoothGerbe χ) (x : Ext P Q m)

theorem thomOfInjective_precomp (hP : ∀ i ∈ I, Function.Injective (c.mul (χ i) (P := P)))
    (hQ : ∀ i ∈ I, Function.Injective (c.mul (χ i) (P := Q))) (y : Classes Q) :
    thomOfInjective c @hπ hP (Classes.precomp x y) =
      Classes.precomp (extZeros @hπ I x) (thomOfInjective c @hπ hQ y) := by
  refine (eq_thomOfInjective c @hπ hP ?_).symm
  refine (Classes.comap_precomp (mapExactFunctor_comp_toZeros @hπ I x) _).trans ?_
  rw [comap_thomOfInjective, ← c.precomp_eval, Classes.pull_precomp]

theorem gerbeThom_precomp (y : Classes ((inverseImage d.proj ℤ_[ℓ]).obj Q)) :
    gerbeThom c I P d (Classes.precomp (x.mapExactFunctor (inverseImage d.proj ℤ_[ℓ])) y) =
      Classes.precomp (extZeros @d.proj' I (x.mapExactFunctor (inverseImage d.proj ℤ_[ℓ])))
        (gerbeThom c I Q d y) :=
  thomOfInjective_precomp @d.proj' I c _ _ _ y

/-- The Thom isomorphism is natural for extensions. -/
theorem thom_precomp (y : Classes Q) : thom c @hπ I P d (Classes.precomp x y) =
    Classes.precomp (extZeros @hπ I x) (thom c @hπ I Q d y) := by
  have h₁ : (x.mapExactFunctor (inverseImage d.self ℤ_[ℓ])).comp (Ext.mk₀
      ((Classes.compIso F ℓ @d.split @d.proj @d.self rfl).inv.app Q)) (add_zero m) =
        (Ext.mk₀ ((Classes.compIso F ℓ @d.split @d.proj @d.self rfl).inv.app P)).comp
          ((x.mapExactFunctor (inverseImage d.proj ℤ_[ℓ])).mapExactFunctor
            (inverseImage d.split ℤ_[ℓ])) (zero_add m) := by
    have := comp_preservesFiniteLimits (inverseImage (F := F) d.proj ℤ_[ℓ])
      (inverseImage d.split ℤ_[ℓ])
    have := comp_preservesFiniteColimits (inverseImage (F := F) d.proj ℤ_[ℓ])
      (inverseImage d.split ℤ_[ℓ])
    rw [mapExactFunctor_comp_mk₀_app, mapExactFunctor_functor_comp]
  have h₂ : (x.mapExactFunctor (inverseImage d.self ℤ_[ℓ])).comp (Ext.mk₀ (𝟙 _)) (add_zero m) =
      (Ext.mk₀ (𝟙 _)).comp (x.mapExactFunctor (inverseImage d.self ℤ_[ℓ])) (zero_add m) := by
    rw [Ext.comp_mk₀_id, Ext.mk₀_id_comp]
  refine (bijective_pullZeros_comp_splitting @hπ d).1 ((pullZeros_thom c @hπ d _).trans ?_)
  rw [pullZeros_precomp @hπ I @hπ @d.self @d.self' h₂, pullZeros_thom, Classes.pull_precomp,
    gerbeThom_precomp]
  exact pullZeros_precomp @hπ I @d.proj' @d.split @d.split' h₁ _

variable {b b' : ℤ} {n n' n₁ n₁' : ℕ}

/-- The Thom isomorphism of the extension groups is natural for extensions. -/
theorem thomAt_comp (hb : b + I.card = b') (hn : n + 2 * I.card = n') (h : m + n = n₁)
    (hn₁ : n₁ + 2 * I.card = n₁') (h' : m + n' = n₁') (y : Ext Q (constantSheaf F ℓ ∅ b) n) :
    thomAt c @hπ I P d hb hn₁ (x.comp y h) =
      (extZeros @hπ I x).comp (thomAt c @hπ I Q d hb hn y) h' := by
  obtain ⟨y, rfl⟩ := Classes.surjective_component Q b n y
  refine (congrArg _ (Classes.precomp_apply x h y).symm).trans ?_
  rw [thomAt_apply, thom_precomp, Classes.precomp_apply _ h', ← thomAt_apply c @hπ I d hb hn]
  rfl

/-- The Thom isomorphism of the extension groups is natural in the sheaf. -/
theorem thomAt_mk₀_comp (f : P ⟶ Q) (hb : b + I.card = b') (hn : n + 2 * I.card = n')
    (y : Ext Q (constantSheaf F ℓ ∅ b) n) :
    thomAt c @hπ I P d hb hn ((Ext.mk₀ f).comp y (zero_add n)) =
      (Ext.mk₀ (zerosFunctorMap @hπ I f)).comp (thomAt c @hπ I Q d hb hn y) (zero_add n') := by
  refine (thomAt_comp @hπ I c d (Ext.mk₀ f) hb hn (zero_add n) hn (zero_add n') y).trans ?_
  exact congrArg (Ext.comp · _ (zero_add n')) (Ext.mapExactFunctor_mk₀ (zerosFunctor F ℓ @hπ I) f)

end Thom

end lineSum

end WebsterWilliamson.QuotientStack
