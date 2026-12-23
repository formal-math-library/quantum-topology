import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Fibre.BoxKunneth
import Canon.Lemmas.LanglandsSatake.Semisimple.SupportPairing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DimensionRegrading
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.KunnethExternal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightDetection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.LevelWeights

/-!
# Detection of the weights of products on pairs of levels

A class of weight `l` is detected by its pairings with the classes out of its restriction to the
closure of the semi-infinite orbit of `l`, which vanish on the other weights. By the Künneth
formula the products of such tests detect the products of weights `l` and `m` among the classes of
an external product.

## Main results

* `LanglandsSatake.sectionsSupportedInι_comp_classesEquiv`: the components of classes.
* `LanglandsSatake.levelClasses`: the classes of a level as families.
* `LanglandsSatake.mem_iSup_weights_of_pairing_eq_zero`: the detection.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

open scoped TensorProduct DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

/-- A product of two maps into products vanishes when the products of their components do. -/
theorem map_pi_pi_eq_zero {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {ι κ : Type*} {V' : ι → Type*} [∀ i, AddCommGroup (V' i)]
    [∀ i, Module K (V' i)] {W' : κ → Type*} [∀ j, AddCommGroup (W' j)] [∀ j, Module K (W' j)]
    (f : ∀ i, V →ₗ[K] V' i) (g : ∀ j, W →ₗ[K] W' j) (z : V ⊗[K] W)
    (h : ∀ i j, TensorProduct.map (f i) (g j) z = 0) :
    TensorProduct.map (LinearMap.pi f) (LinearMap.pi g) z = 0 :=
  eq_zero_of_forall_map_proj _ fun i j => by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.proj_pi, LinearMap.proj_pi]
    exact h i j

/-- A product of two maps vanishes where it factors through one which does. -/
theorem map_eq_zero_of_factor {K : Type*} [Field K] {V W V₁ W₁ V₂ W₂ V₃ W₃ : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₂]
    [Module K W₂] [AddCommGroup V₃] [Module K V₃] [AddCommGroup W₃] [Module K W₃]
    (f : V →ₗ[K] V₃) (g : W →ₗ[K] W₃) {a : V →ₗ[K] V₁} {b : W →ₗ[K] W₁} {f' : V₁ →ₗ[K] V₂}
    {g' : W₁ →ₗ[K] W₂} (p : V₂ →ₗ[K] V₃) (q : W₂ →ₗ[K] W₃) (hf : ∀ x, f x = p (f' (a x)))
    (hg : ∀ y, g y = q (g' (b y))) {z : V ⊗[K] W}
    (h : TensorProduct.map f' g' (TensorProduct.map a b z) = 0) :
    TensorProduct.map f g z = 0 := by
  rw [show f = p ∘ₗ f' ∘ₗ a from LinearMap.ext hf, show g = q ∘ₗ g' ∘ₗ b from LinearMap.ext hg,
    TensorProduct.map_comp, TensorProduct.map_comp, LinearMap.comp_apply, LinearMap.comp_apply, h,
    map_zero]

section Tests

universe t w' v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w'} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w'} C₂] [EnoughInjectives C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D]
  [Linear k D] [HasExt.{w'} D] (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive]
  [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] {X₁ X X' X'' : C₁} {Y₁ Y Y' Y'' : C₂}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Products of two tests kill an element whose product of classes dies after their product, where
products of extensions are injective. -/
theorem map_tests_eq_zero (fA : V →ₗ[k] ∀ n, Ext.{w'} X X' n) (fB : W →ₗ[k] ∀ n, Ext.{w'} Y Y' n)
    (z : V ⊗[k] W) {i j r s n m : ℕ} (hn : i + r = n) (hm : j + s = m) (c : Ext.{w'} X' X'' r)
    (d : Ext.{w'} Y' Y'' s)
    (hK : ∀ N, Function.Injective (ExtExternal.product (k := k) B X'' Y Y'' X N))
    (h : (TensorProduct.lift (productClasses k B X X' Y Y') (TensorProduct.map fA fB z)
      (i + j)).comp (ExtExternal.pairing (k := k) B (rfl : r + s = r + s) c d) rfl = 0)
    (ι : X₁ ⟶ X) (κ : Y₁ ⟶ Y) (a : V →ₗ[k] Ext.{w'} X₁ X'' n) (b : W →ₗ[k] Ext.{w'} Y₁ Y'' m)
    (ha : ∀ x, a x = ((Ext.mk₀ ι).comp (fA x i) (zero_add i)).comp c hn)
    (hb : ∀ y, b y = ((Ext.mk₀ κ).comp (fB y j) (zero_add j)).comp d hm) :
    TensorProduct.map a b z = 0 := by
  refine map_eq_zero_of_factor a b
    ((Ext.mk₀ ι).precompOfLinear k X'' ((zero_add (i + r)).trans hn))
    ((Ext.mk₀ κ).precompOfLinear k Y'' ((zero_add (j + s)).trans hm)) (fun x => ?_) (fun y => ?_)
    (map_proj_eq_zero_of_productClasses_comp_eq_zero B (TensorProduct.map fA fB z) rfl rfl c d
      (hK _) h (i := i) (j := j) rfl)
  · exact (ha x).trans (Ext.comp_assoc _ _ c (zero_add i) rfl (by omega))
  · exact (hb y).trans (Ext.comp_assoc _ _ d (zero_add j) rfl (by omega))

/-- The classes of a family vanish after all classes out of a map. -/
private def IsKilled {S : ℕ → C₁} {A K : C₁} {e : ℤ} (r : A ⟶ K)
    (c : ∀ (n : ℕ) (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}), Ext.{w'} (S n) A i.1) : Prop :=
  ∀ (n : ℕ) (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}) (j : ℕ) (hij : i.1 + j = 2 * n)
    (ψ : Ext.{w'} K (S n) j), (c n i).comp ((Ext.mk₀ r).comp ψ (zero_add j)) hij = 0

/-- The pairings of a family of maps into classes with the classes out of a map. -/
private def killTest {S : ℕ → C₁} {A K : C₁} {e : ℤ} (r : A ⟶ K)
    (c : ∀ (n : ℕ) (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}), V →ₗ[k] Ext.{w'} (S n) A i.1)
    (t : Σ (n : ℕ) (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}) (j : {j // i.1 + j = 2 * n}),
      Ext.{w'} K (S n) j.1) : V →ₗ[k] Ext.{w'} (S t.1) (S t.1) (2 * t.1) :=
  ((Ext.mk₀ r).comp t.2.2.2 (zero_add t.2.2.1.1)).postcompOfLinear k _ t.2.2.1.2 ∘ₗ c t.1 t.2.1

omit [EnoughInjectives C₁] in
private theorem pi_killTest_eq_zero_iff {S : ℕ → C₁} {A K : C₁} {e : ℤ} (r : A ⟶ K)
    (c : ∀ (n : ℕ) (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}), V →ₗ[k] Ext.{w'} (S n) A i.1) (x : V) :
    LinearMap.pi (killTest r c) x = 0 ↔ IsKilled r fun n i => c n i x :=
  ⟨fun h n i j hij ψ => congrFun h ⟨n, i, ⟨j, hij⟩, ψ⟩, fun h => funext fun t =>
    h t.1 t.2.1 t.2.2.1.1 t.2.2.1.2 t.2.2.2⟩

/-- **Tests out of maps detect pieces of a tensor product** whose classes are known. -/
private theorem mem_iSup_of_isKilled {Λ : Type*} (d : Λ → ℤ) {S₁ : ℕ → C₁} {O₁ A₁ : C₁}
    {K₁ : Λ → C₁} (r₁ : ∀ l, A₁ ⟶ K₁ l) (ι₁ : ∀ n, S₁ n ⟶ O₁) {S₂ : ℕ → C₂} {O₂ A₂ : C₂}
    {K₂ : Λ → C₂} (r₂ : ∀ l, A₂ ⟶ K₂ l) (ι₂ : ∀ n, S₂ n ⟶ O₂)
    (f₁ : V →ₗ[k] ∀ p, Ext.{w'} O₁ A₁ p) (f₂ : W →ₗ[k] ∀ p, Ext.{w'} O₂ A₂ p)
    (c₁ : ∀ (n : ℕ) (e : ℤ) (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}), V →ₗ[k] Ext.{w'} (S₁ n) A₁ i.1)
    (c₂ : ∀ (n : ℕ) (e : ℤ) (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}), W →ₗ[k] Ext.{w'} (S₂ n) A₂ i.1)
    (hc₁ : ∀ x n e i, (Ext.mk₀ (ι₁ n)).comp (f₁ x i.1) (zero_add i.1) = c₁ n e i x)
    (hc₂ : ∀ x n e i, (Ext.mk₀ (ι₂ n)).comp (f₂ x i.1) (zero_add i.1) = c₂ n e i x)
    {V' : Λ → Submodule k V} {W' : Λ → Submodule k W} (hV : ⨆ l, V' l = ⊤) (hW : ⨆ m, W' m = ⊤)
    (h₁ : (∀ l, ∀ x ∈ V' l, IsKilled (r₁ l) (fun n i => c₁ n (d l) i x) → x = 0) ∧
      ∀ l l', l' ≠ l → ∀ x ∈ V' l', IsKilled (r₁ l) fun n i => c₁ n (d l) i x)
    (h₂ : (∀ l, ∀ x ∈ W' l, IsKilled (r₂ l) (fun n i => c₂ n (d l) i x) → x = 0) ∧
      ∀ l l', l' ≠ l → ∀ x ∈ W' l', IsKilled (r₂ l) fun n i => c₂ n (d l) i x)
    (hK : ∀ n₁ n₂ N, Function.Injective
      (ExtExternal.product (k := k) B (S₁ n₁) O₂ (S₂ n₂) O₁ N))
    (Q : Λ → Λ → Prop) (z : V ⊗[k] W)
    (h : ∀ l m, ¬ Q l m → ∀ (n₁ n₂ j₁ j₂ i : ℕ) (ψ₁ : Ext.{w'} (K₁ l) (S₁ n₁) j₁)
      (ψ₂ : Ext.{w'} (K₂ m) (S₂ n₂) j₂),
      (TensorProduct.lift (productClasses k B O₁ A₁ O₂ A₂) (TensorProduct.map f₁ f₂ z) i).comp
        (ExtExternal.pairing (k := k) B (rfl : j₁ + j₂ = j₁ + j₂)
          ((Ext.mk₀ (r₁ l)).comp ψ₁ (zero_add j₁)) ((Ext.mk₀ (r₂ m)).comp ψ₂ (zero_add j₂)))
        rfl = 0) :
    z ∈ ⨆ (l : Λ) (m : Λ) (_ : Q l m),
      Submodule.map₂ (TensorProduct.mk k V W) (V' l) (W' m) := by
  refine mem_iSup_map₂_of_detect hV hW
    (fun l => LinearMap.pi (killTest (r₁ l) fun n i => c₁ n (d l) i))
    (fun l x hx h => h₁.1 l x hx ((pi_killTest_eq_zero_iff _ _ x).1 h))
    (fun l l' hl x hx => (pi_killTest_eq_zero_iff _ _ x).2 (h₁.2 l l' hl x hx))
    (fun l => LinearMap.pi (killTest (r₂ l) fun n i => c₂ n (d l) i))
    (fun l x hx h => h₂.1 l x hx ((pi_killTest_eq_zero_iff _ _ x).1 h))
    (fun l l' hl x hx => (pi_killTest_eq_zero_iff _ _ x).2 (h₂.2 l l' hl x hx)) Q z
    fun l m hQ => map_pi_pi_eq_zero _ _ z fun t₁ t₂ =>
      map_tests_eq_zero B f₁ f₂ z t₁.2.2.1.2 t₂.2.2.1.2 _ _ (hK t₁.1 t₂.1)
        (h l m hQ t₁.1 t₂.1 t₁.2.2.1.1 t₂.2.2.1.1 _ t₁.2.2.2 t₂.2.2.2) (ι₁ t₁.1) (ι₂ t₂.1) _ _
        (fun x => congrArg (fun w => Ext.comp w _ t₁.2.2.1.2) (hc₁ x t₁.1 (d l) t₁.2.1).symm)
        fun y => congrArg (fun w => Ext.comp w _ t₂.2.2.1.2) (hc₂ y t₂.1 (d m) t₂.2.1).symm

end Tests

/-- A map known on the components of a decomposed module. -/
private theorem comp_component_comp_eq {R ι V T : Type*} {U : ι → Type*} {_ : Semiring R}
    {_ : AddCommMonoid V} {_ : Module R V} {_ : AddCommMonoid T} {_ : Module R T}
    {_ : ∀ i, AddCommMonoid (U i)} {_ : ∀ i, Module R (U i)} (f : V ≃ₗ[R] ⨁ i, U i) (i : ι)
    (s : U i →ₗ[R] T) (r : V →ₗ[R] T) (h : ∀ y, s (f y i) = r y) :
    s ∘ₗ DirectSum.component R ι U i ∘ₗ f.toLinearMap = r :=
  LinearMap.ext h

/-- **The pieces of a split sum of degrees**: an element of one piece vanishes when its own
restriction does, and the restrictions of the other pieces vanish. -/
private theorem pieces_of_split {k : Type*} {_ : Semiring k} {Λ : Type*} {d : Λ → ℤ}
    {V : ℤ → Type*} {_ : ∀ e, AddCommMonoid (V e)} {_ : ∀ e, Module k (V e)}
    {U : Λ → Type*} {_ : ∀ l, AddCommMonoid (U l)} {_ : ∀ l, Module k (U l)}
    {T : Λ → ℤ → Type*} {_ : ∀ l e, AddCommMonoid (T l e)} {_ : ∀ l e, Module k (T l e)}
    {N : Type*} {_ : AddCommMonoid N} {_ : Module k N} (r : ∀ l e, V e →ₗ[k] T l e)
    (f : ∀ e, V e ≃ₗ[k] ⨁ l : {l // d l = e}, U l) (s : ∀ l, U l →ₗ[k] T l (d l))
    (hs : ∀ l, Function.Injective (s l))
    (hf : ∀ l, s l ∘ₗ DirectSum.component k _ (fun l : {m // d m = d l} => U l) ⟨l, rfl⟩ ∘ₗ
      (f (d l)).toLinearMap = r l (d l))
    (o : ∀ e, V e →ₗ[k] N) {R : ∀ l, Submodule k (V (d l))} {W : Λ → Submodule k N}
    (hW : ∀ l, W l = (R l ⊓ ⨅ (m : Λ) (_ : m ≠ l) (_ : d m = d l),
      LinearMap.ker (r m (d l))).map (o (d l))) {K : Λ → N → Prop}
    (hK : ∀ l y, K l (o (d l) y) ↔ r l (d l) y = 0)
    (hK' : ∀ l e, e ≠ d l → ∀ y, K l (o e y)) :
    (∀ l, ∀ x ∈ W l, K l x → x = 0) ∧ ∀ l l', l' ≠ l → ∀ x ∈ W l', K l x := by
  have hsep : ∀ (m : Λ) (e : ℤ) (he : d m = e) (y : V e), r m e y = 0 → f e y ⟨m, he⟩ = 0 := by
    rintro m _ rfl y hy
    exact hs m ((LinearMap.congr_fun (hf m) y).trans (hy.trans (map_zero (s m)).symm))
  have hW' : ∀ l, ∀ x ∈ W l, ∃ y, o (d l) y = x ∧ ∀ m, m ≠ l → d m = d l → r m (d l) y = 0 := by
    intro l x hx
    rw [hW] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, rfl, fun m hm hd => ?_⟩
    have h := hy.2
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker] at h
    exact h m hm hd
  refine ⟨fun l x hx h => ?_, fun l l' hl x hx => ?_⟩
  · obtain ⟨y, rfl, hy⟩ := hW' l x hx
    have : y = 0 := (LinearEquiv.map_eq_zero_iff (f (d l))).1 (DFinsupp.ext fun m => by
      by_cases hm : m.1 = l
      · exact hsep m.1 (d l) m.2 y (by
          rw [hm]
          exact (hK l y).1 h)
      · exact hsep m.1 (d l) m.2 y (hy m.1 hm m.2))
    rw [this, map_zero]
  · obtain ⟨y, rfl, hy⟩ := hW' l' x hx
    by_cases hd : d l' = d l
    · have key : ∀ e, d l = e → ∀ y : V e, r l e y = 0 → K l (o e y) := by
        rintro _ rfl y hy
        exact (hK l y).2 hy
      exact key _ hd.symm y (hy l hl.symm hd.symm)
    · exact hK' l _ hd y

/-- The components of a map into a sum. -/
private def sumComponents {R N ι : Type*} {β : ι → Type*} {_ : Semiring R} {_ : AddCommMonoid N}
    {_ : Module R N} {_ : ∀ i, AddCommMonoid (β i)} {_ : ∀ i, Module R (β i)}
    (f : N →ₗ[R] ⨁ i, β i) : N →ₗ[R] ∀ i, β i :=
  LinearMap.pi fun i => DirectSum.component R ι β i ∘ₗ f

section Coordinates

variable {k : Type u} [Field k] {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]

/-- The total cohomology out of a family of objects. -/
private def familyTotal (k : Type u) [Field k] [Linear k C] (S : ℕ → C) : C ⥤ ModuleCat.{u} k :=
  Functor.integerSum fun e => moduleProduct fun n => IntExt.functor k (S n) ((n : ℤ) + e)

/-- The class of degree `l` out of the object of index `n`. -/
private def familyCoordinate (k : Type u) [Field k] [Linear k C] (S : ℕ → C) (M : C) (n : ℕ) (e : ℤ)
    (l : { l : ℕ // (l : ℤ) = n + e }) : ((familyTotal k S).obj M : Type u) →ₗ[k] Ext (S n) M l.1 :=
  LinearMap.proj (φ := fun l : { l : ℕ // (l : ℤ) = n + e } => Ext (S n) M l.1) l ∘ₗ
    LinearMap.proj (φ := fun n : ℕ => IntExt (S n) M (n + e)) n ∘ₗ
      DirectSum.component k ℤ (fun e => ∀ n : ℕ, IntExt (S n) M ((n : ℤ) + e)) e

/-- The element of degree `e` and index `n`. -/
private def familyOf (k : Type u) [Field k] [Linear k C] (S : ℕ → C) (M : C) (n : ℕ) (e : ℤ) :
    IntExt (S n) M ((n : ℤ) + e) →ₗ[k] ((familyTotal k S).obj M : Type u) :=
  DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (S n) M ((n : ℤ) + e)) e ∘ₗ
    LinearMap.single k (fun n : ℕ => IntExt (S n) M ((n : ℤ) + e)) n

variable [Linear k C]

private theorem familyCoordinate_lof (S : ℕ → C) (M : C) (n : ℕ) (e : ℤ)
    (l : { l : ℕ // (l : ℤ) = n + e }) (y : ∀ n : ℕ, IntExt (S n) M ((n : ℤ) + e)) :
    familyCoordinate k S M n e l
      (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (S n) M ((n : ℤ) + e)) e y) = y n l :=
  congrFun (congrFun (DirectSum.component.lof_self k (M := fun e => ∀ n : ℕ,
    IntExt (S n) M ((n : ℤ) + e)) e y) n) l

private theorem familyCoordinate_lof_of_ne (S : ℕ → C) (M : C) (n : ℕ) {e e' : ℤ} (h : e' ≠ e)
    (l : { l : ℕ // (l : ℤ) = n + e }) (y : ∀ n : ℕ, IntExt (S n) M ((n : ℤ) + e')) :
    familyCoordinate k S M n e l
      (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (S n) M ((n : ℤ) + e)) e' y) = 0 :=
  congrFun (congrFun (DFinsupp.single_eq_of_ne (β := fun e => ∀ n : ℕ,
    IntExt (S n) M ((n : ℤ) + e)) (b := y) (Ne.symm h)) n) l

private theorem familyCoordinate_comp_familyOf (S : ℕ → C) (M : C) (n : ℕ) (e : ℤ)
    (l : { l : ℕ // (l : ℤ) = n + e }) : familyCoordinate k S M n e l ∘ₗ familyOf k S M n e =
      LinearMap.proj (R := k) (φ := fun l : { l : ℕ // (l : ℤ) = n + e } => Ext (S n) M l.1) l :=
  LinearMap.ext fun x => (familyCoordinate_lof (k := k) S M n e l _).trans
    (congrFun (Pi.single_eq_same (M := fun n : ℕ => IntExt (S n) M ((n : ℤ) + e)) n x) l)

private theorem familyCoordinate_comp_familyOf_of_ne (S : ℕ → C) (M : C) {n m : ℕ} (e : ℤ)
    (l : { l : ℕ // (l : ℤ) = n + e }) (h : m ≠ n) :
    familyCoordinate k S M n e l ∘ₗ familyOf k S M m e = 0 :=
  LinearMap.ext fun x => (familyCoordinate_lof (k := k) S M n e l _).trans
    (congrFun (Pi.single_eq_of_ne (M := fun n : ℕ => IntExt (S n) M ((n : ℤ) + e)) h.symm x) l)

private theorem familyCoordinate_comp_familyOf_of_degree_ne (S : ℕ → C) (M : C) {n : ℕ} (m : ℕ)
    {e e' : ℤ} (l : { l : ℕ // (l : ℤ) = n + e }) (h : e' ≠ e) :
    familyCoordinate k S M n e l ∘ₗ familyOf k S M m e' = 0 :=
  LinearMap.ext fun _ => familyCoordinate_lof_of_ne (k := k) S M n h l _

/-- The class of degree `l` out of the object of index `n`, for a functor known to be the total
cohomology. -/
private def totalCoordinate {T : C ⥤ ModuleCat.{u} k} {S : ℕ → C} (hT : familyTotal k S = T) (M : C)
    (n : ℕ) (e : ℤ) (l : { l : ℕ // (l : ℤ) = n + e }) : (T.obj M : Type u) →ₗ[k] Ext (S n) M l.1 :=
  Eq.rec (motive := fun T _ => (T.obj M : Type u) →ₗ[k] Ext (S n) M l.1)
    (familyCoordinate k S M n e l) hT

private theorem totalCoordinate_lof {T : C ⥤ ModuleCat.{u} k} {S : ℕ → C}
    (hT : familyTotal k S = T) {M : C} {H : ℤ → C ⥤ ModuleCat.{u} k}
    (hH : (fun e => moduleProduct fun n => IntExt.functor k (S n) ((n : ℤ) + e)) = H) {e : ℤ}
    {y : (H e).obj M} {y' : ∀ n, IntExt (S n) M ((n : ℤ) + e)} (hy : HEq y y') {x : T.obj M}
    (hx : HEq x (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) e y)) (n : ℕ)
    (l : { l : ℕ // (l : ℤ) = n + e }) : totalCoordinate hT M n e l x = y' n l := by
  subst hT hH
  cases hy
  cases hx
  exact familyCoordinate_lof S M n e l _

private theorem totalCoordinate_lof_of_ne {T : C ⥤ ModuleCat.{u} k} {S : ℕ → C}
    (hT : familyTotal k S = T) {M : C} {H : ℤ → C ⥤ ModuleCat.{u} k}
    (hH : (fun e => moduleProduct fun n => IntExt.functor k (S n) ((n : ℤ) + e)) = H) {e e' : ℤ}
    (h : e' ≠ e) {y : (H e').obj M} {x : T.obj M}
    (hx : HEq x (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) e' y)) (n : ℕ)
    (l : { l : ℕ // (l : ℤ) = n + e }) : totalCoordinate hT M n e l x = 0 := by
  subst hT hH
  cases hx
  exact familyCoordinate_lof_of_ne S M n h l _

/-- **The components of a class on the parts of an object** which retracts to them. -/
private theorem comp_component_eq {S : ℕ → C} {O M : C} {i : ∀ n, S n ⟶ O} {q : ∀ n, O ⟶ S n}
    (hself : ∀ n, i n ≫ q n = 𝟙 _) (hne : ∀ {n m}, n ≠ m → i n ≫ q m = 0)
    {T : C ⥤ ModuleCat.{u} k} (hT : familyTotal k S = T)
    {o : ∀ (m : ℕ) (e : ℤ), IntExt (S m) M ((m : ℤ) + e) →ₗ[k] T.obj M}
    (ho : ∀ m e x, HEq (o m e x) (DirectSum.lof k ℤ
      (fun e => ∀ n : ℕ, IntExt (S n) M ((n : ℤ) + e)) e (Pi.single m x)))
    {E : T.obj M →ₗ[k] ⨁ p, Ext O M p}
    (hE : ∀ (m : ℕ) (e : ℤ) (p : ℕ) (hp : (p : ℤ) = m + e) x, E (o m e x) =
      DirectSum.lof k ℕ (fun p => Ext O M p) p
        ((Ext.mk₀ (q m)).comp (x ⟨p, hp⟩) (zero_add p)))
    (hext : ∀ {V : Type u} [AddCommGroup V] [Module k V] {f g : T.obj M →ₗ[k] V},
      (∀ (m : ℕ) (e : ℤ) (p : ℕ), (p : ℤ) = m + e → ∀ x, f (o m e x) = g (o m e x)) → f = g)
    (z : T.obj M) (n : ℕ) (e : ℤ) (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }) :
    (Ext.mk₀ (i n)).comp (DirectSum.component k ℕ (fun p => Ext O M p) l.1 (E z))
      (zero_add l.1) = totalCoordinate hT M n e l z := by
  subst hT
  have ho' : ∀ m e x, o m e x = familyOf k S M m e x := fun m e x => eq_of_heq (ho m e x)
  suffices h : (Ext.mk₀ (i n)).precompOfLinear k M (zero_add l.1) ∘ₗ
      DirectSum.component k ℕ (fun p => Ext O M p) l.1 ∘ₗ E = familyCoordinate k S M n e l from
    LinearMap.congr_fun h z
  refine hext fun m e' p hp x => ?_
  change (Ext.mk₀ (i n)).comp (DirectSum.component k ℕ (fun p => Ext O M p) l.1
    (E (o m e' x))) (zero_add l.1) = _
  rw [hE m e' p hp, ho', DirectSum.component.of]
  by_cases hpl : p = l.1
  · subst hpl
    rw [dif_pos rfl]
    change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp _ (zero_add l.1)) (zero_add l.1) = _
    rcases eq_or_ne m n with rfl | hmn
    · obtain rfl : e' = e := by have := l.2; omega
      rw [Ext.mk₀_comp_mk₀_assoc, hself, Ext.mk₀_id_comp]
      exact (LinearMap.congr_fun (familyCoordinate_comp_familyOf S M m e' l) x).symm
    · rw [Ext.mk₀_comp_mk₀_assoc, hne hmn.symm, Ext.mk₀_zero, Ext.zero_comp]
      exact (LinearMap.congr_fun (familyCoordinate_comp_familyOf_of_degree_ne S M m l
        fun h => hmn (by have := l.2; omega)) x).symm
  · rw [dif_neg hpl, Ext.comp_zero]
    rcases eq_or_ne e' e with rfl | he
    · exact (LinearMap.congr_fun (familyCoordinate_comp_familyOf_of_ne S M e' l
        fun h => hpl (by subst h; have := l.2; omega)) x).symm
    · exact (LinearMap.congr_fun (familyCoordinate_comp_familyOf_of_degree_ne S M m l he) x).symm

end Coordinates

section Components

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [QuasiCompact X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The component of degree `e` on the part of dimension `n`. -/
def componentPart (n : ℕ) (e : ℤ) (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }) :
    ((totalPointPushforward X).obj M : Type u) →ₗ[k] Ext (structureModuleOfDim X n) M l.1 :=
  totalCoordinate (T := totalPointPushforward X) (S := structureModuleOfDim X) rfl M n e l

omit [QuasiCompact X.hom] in
/-- The component of a class of one degree. -/
theorem componentPart_lof (n : ℕ) (e : ℤ) (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e })
    (y : (pointPushforward X e).obj M) :
    componentPart X n e l
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e y) = y n l :=
  totalCoordinate_lof (T := totalPointPushforward X) (S := structureModuleOfDim X) rfl
    (H := pointPushforward X) rfl (y := y) (y' := y) HEq.rfl HEq.rfl n l

omit [QuasiCompact X.hom] in
/-- The other components of a class of one degree vanish. -/
theorem componentPart_lof_of_ne (n : ℕ) {e e' : ℤ} (h : e' ≠ e)
    (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }) (y : (pointPushforward X e').obj M) :
    componentPart X n e l
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e' y) = 0 :=
  totalCoordinate_lof_of_ne (T := totalPointPushforward X) (S := structureModuleOfDim X) rfl
    (H := pointPushforward X) rfl h (y := y) HEq.rfl n l

set_option maxHeartbeats 800000 in
/-- **The component in the dimension `n` of a class**: the class out of that part. -/
theorem sectionsSupportedInι_comp_classesEquiv (z : (totalPointPushforward X).obj M) (n : ℕ)
    (e : ℤ) (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }) :
    (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp
        (DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) l.1 (classesEquiv X M z))
        (zero_add l.1) = componentPart X n e l z := by
  refine comp_component_eq (S := structureModuleOfDim X) (O := structureModule X)
    (i := fun n => sectionsSupportedInι (structureModule X) (dimensionLocus X n))
    (q := structureModuleRetraction X) ?_ ?_ (T := totalPointPushforward X) rfl (o := ofPart X M) ?_
    (E := (classesEquiv X M).toLinearMap) ?_ ?_ z n e l
  · exact sectionsSupportedInι_retraction_self
  · exact sectionsSupportedInι_retraction_of_ne
  · exact fun m e x => heq_of_eq (ofPart_apply X M m e x)
  · exact fun m e p hp x => classesEquiv_ofPart X M hp x
  · exact totalPointPushforward_linearMap_ext X

/-- The classes out of the functions, in each degree, of the total pushforward. -/
def levelClasses : (totalPointPushforward X).obj M →ₗ[k] ∀ p, Ext (structureModule X) M p :=
  sumComponents (classesEquiv X M).toLinearMap

/-- The components of the classes out of the functions. -/
private theorem exists_comp_levelClasses (n : ℕ) :
    ∃ ι : structureModuleOfDim X n ⟶ structureModule X, ∀ (z : (totalPointPushforward X).obj M) e
      (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }),
      (Ext.mk₀ ι).comp (levelClasses X z l.1) (zero_add l.1) = componentPart X n e l z :=
  ⟨_, fun z e l => sectionsSupportedInι_comp_classesEquiv X z n e l⟩

end Components

section Weights

variable {k : Type u} [Field k] {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt.{u} C]
  {X : Type*} [AddCommGroup X] {x₀ : X} {Y : Type*} {_ : TopologicalSpace Y} {S : ℕ → C}
  {H : ℤ → C ⥤ ModuleCat.{u} k} {W : (X →+ ℤ) → C ⥤ ModuleCat.{u} k}
  {D : ∀ {Z : Set Y}, IsLocallyClosed Z → ℤ → C ⥤ ModuleCat.{u} k}
  {E : ∀ {Z : Set Y}, IsLocallyClosed Z → C ⥤ C} {N N' : (X →+ ℤ) → Set Y}
  {hN : ∀ l, IsLocallyClosed (N l)} {hN' : ∀ l, IsClosed (N' l)}

/-- **The tests out of closed subsets detect the weights**, for functors of cohomology that split
along their restrictions to these subsets. -/
private theorem isKilled_of_split
    (η : ∀ l : X →+ ℤ, W l ⟶ D (hN' l).isLocallyClosed (l x₀))
    (θ : ∀ {Z : Set Y} (hZ : IsClosed Z) (e : ℤ), H e ⟶ D hZ.isLocallyClosed e)
    (r : ∀ (M : C) {Z : Set Y} (hZ : IsClosed Z), M ⟶ (E hZ.isLocallyClosed).obj M)
    (c : ∀ {M : C} (n : ℕ) (e : ℤ) (i : { i : ℕ // (i : ℤ) = (n : ℤ) + e }),
      ((Functor.integerSum H).obj M : Type u) →ₗ[k] Ext (S n) M i.1)
    (hc : ∀ {M : C} {Z : Set Y} (hZ : IsClosed Z) (e : ℤ) (y : (H e).obj M),
      IsKilled (r M hZ) (fun n i => c n e i
        (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) e y)) ↔ ((θ hZ e).app M).hom y = 0)
    (hc' : ∀ {M : C} {Z : Set Y} (hZ : IsClosed Z) {e e' : ℤ}, e' ≠ e → ∀ y : (H e').obj M,
      IsKilled (r M hZ) (fun n i => c n e i
        (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) e' y)))
    (V : (X →+ ℤ) → ∀ M : C, Submodule k ((Functor.integerSum H).obj M))
    (hV : ∀ l M, V l M = ((LinearMap.range ((η l).app M).hom).comap
        ((θ (hN' l) (l x₀)).app M).hom ⊓
      ⨅ (m : X →+ ℤ) (_ : m ≠ l) (_ : m x₀ = l x₀),
        LinearMap.ker ((θ (hN' m) (l x₀)).app M).hom).map
          (DirectSum.lof k ℤ (fun e => ((H e).obj M : Type u)) (l x₀)))
    {A : C} (h : (∀ (l : X →+ ℤ) (j : ℤ), j ≠ l x₀ → Subsingleton ((D (hN l) j).obj A)) ∧
      (∀ l : X →+ ℤ, Function.Bijective ((η l).app A).hom) ∧
        ∃ f : ∀ e : ℤ, ((H e).obj A) ≃ₗ[k] ⨁ l : {l : X →+ ℤ // l x₀ = e}, (W l.1).obj A,
          ∀ (l : X →+ ℤ) (a : (H (l x₀)).obj A), ((η l).app A).hom (f (l x₀) a ⟨l, rfl⟩) =
            ((θ (hN' l) (l x₀)).app A).hom a) :
    (∀ l, ∀ x ∈ V l A, IsKilled (r A (hN' l)) (fun n i => c n (l x₀) i x) → x = 0) ∧
      ∀ l l', l' ≠ l → ∀ x ∈ V l' A, IsKilled (r A (hN' l)) fun n i => c n (l x₀) i x := by
  obtain ⟨-, hbij, f, hf⟩ := h
  exact pieces_of_split (fun l e => ((θ (hN' l) e).app A).hom) f (fun l => ((η l).app A).hom)
    (fun l => (hbij l).1) (fun l => comp_component_comp_eq (f (l x₀)) ⟨l, rfl⟩ _ _ (hf l))
    (fun e => DirectSum.lof k ℤ (fun e => ((H e).obj A : Type u)) e) (hV · A)
    (fun l y => hc (hN' l) _ y) (fun l e he y => hc' (hN' l) he y)

end Weights

section Detection

variable {k : Type u} [Field k] {C₁ : Type*} [Category C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{u} C₁] [EnoughInjectives C₁] {C₂ : Type*} [Category C₂] [Abelian C₂] [Linear k C₂]
  [HasExt.{u} C₂] [EnoughInjectives C₂] {D : Type*} [Category D] [Abelian D] [Linear k D]
  [HasExt.{u} D] (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {X : Type*} [AddCommGroup X] {x₀ : X} {Y₁ Y₂ : Type*} {_ : TopologicalSpace Y₁}
  {_ : TopologicalSpace Y₂} {E₁ : ∀ {Z : Set Y₁}, IsLocallyClosed Z → C₁ ⥤ C₁}
  {E₂ : ∀ {Z : Set Y₂}, IsLocallyClosed Z → C₂ ⥤ C₂} {N₁ : (X →+ ℤ) → Set Y₁}
  {N₂ : (X →+ ℤ) → Set Y₂} {S₁ : ℕ → C₁} {S₂ : ℕ → C₂} {O₁ A₁ : C₁} {O₂ A₂ : C₂}
  {T₁ : C₁ ⥤ ModuleCat.{u} k} {T₂ : C₂ ⥤ ModuleCat.{u} k}

/-- **Tests out of closed subsets detect pieces of a tensor product** whose classes are known. -/
private theorem mem_iSup_of_isKilled_closed (hN₁ : ∀ l, IsClosed (N₁ l))
    (hN₂ : ∀ l, IsClosed (N₂ l))
    (r₁ : ∀ (M : C₁) {Z : Set Y₁} (hZ : IsClosed Z), M ⟶ (E₁ hZ.isLocallyClosed).obj M)
    (r₂ : ∀ (M : C₂) {Z : Set Y₂} (hZ : IsClosed Z), M ⟶ (E₂ hZ.isLocallyClosed).obj M)
    (f₁ : ∀ {M : C₁}, T₁.obj M →ₗ[k] ∀ p, Ext O₁ M p)
    (f₂ : ∀ {M : C₂}, T₂.obj M →ₗ[k] ∀ p, Ext O₂ M p)
    (c₁ : ∀ {M : C₁} (n : ℕ) (e : ℤ) (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}),
      (T₁.obj M : Type u) →ₗ[k] Ext (S₁ n) M i.1)
    (c₂ : ∀ {M : C₂} (n : ℕ) (e : ℤ) (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}),
      (T₂.obj M : Type u) →ₗ[k] Ext (S₂ n) M i.1)
    (hc₁ : ∀ n, ∃ ι : S₁ n ⟶ O₁, ∀ (x : T₁.obj A₁) e (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}),
      (Ext.mk₀ ι).comp (f₁ x i.1) (zero_add i.1) = c₁ n e i x)
    (hc₂ : ∀ n, ∃ ι : S₂ n ⟶ O₂, ∀ (x : T₂.obj A₂) e (i : {i : ℕ // (i : ℤ) = (n : ℤ) + e}),
      (Ext.mk₀ ι).comp (f₂ x i.1) (zero_add i.1) = c₂ n e i x)
    (V₁ : (X →+ ℤ) → ∀ M : C₁, Submodule k (T₁.obj M))
    (V₂ : (X →+ ℤ) → ∀ M : C₂, Submodule k (T₂.obj M))
    (hV₁ : ⨆ l, V₁ l A₁ = ⊤) (hV₂ : ⨆ l, V₂ l A₂ = ⊤)
    (h₁ : (∀ l, ∀ x ∈ V₁ l A₁, IsKilled (r₁ A₁ (hN₁ l)) (fun n i => c₁ n (l x₀) i x) → x = 0) ∧
      ∀ l l', l' ≠ l → ∀ x ∈ V₁ l' A₁, IsKilled (r₁ A₁ (hN₁ l)) fun n i => c₁ n (l x₀) i x)
    (h₂ : (∀ l, ∀ x ∈ V₂ l A₂, IsKilled (r₂ A₂ (hN₂ l)) (fun n i => c₂ n (l x₀) i x) → x = 0) ∧
      ∀ l l', l' ≠ l → ∀ x ∈ V₂ l' A₂, IsKilled (r₂ A₂ (hN₂ l)) fun n i => c₂ n (l x₀) i x)
    (hK : ∀ n₁ n₂ N, Function.Injective (ExtExternal.product (k := k) B (S₁ n₁) O₂ (S₂ n₂) O₁ N))
    (Q : (X →+ ℤ) → (X →+ ℤ) → Prop) (z : (T₁.obj A₁ : Type u) ⊗[k] (T₂.obj A₂ : Type u))
    (h : ∀ l m, ¬ Q l m → ∀ (n₁ n₂ j₁ j₂ i : ℕ)
      (ψ₁ : Ext ((E₁ (hN₁ l).isLocallyClosed).obj A₁) (S₁ n₁) j₁)
      (ψ₂ : Ext ((E₂ (hN₂ m).isLocallyClosed).obj A₂) (S₂ n₂) j₂),
      (TensorProduct.lift (productClasses k B O₁ A₁ O₂ A₂) (TensorProduct.map f₁ f₂ z) i).comp
        (ExtExternal.pairing (k := k) B (rfl : j₁ + j₂ = j₁ + j₂)
          ((Ext.mk₀ (r₁ A₁ (hN₁ l))).comp ψ₁ (zero_add j₁))
          ((Ext.mk₀ (r₂ A₂ (hN₂ m))).comp ψ₂ (zero_add j₂))) rfl = 0) :
    z ∈ ⨆ (l : X →+ ℤ) (m : X →+ ℤ) (_ : Q l m),
      Submodule.map₂ (TensorProduct.mk k _ _) (V₁ l A₁) (V₂ m A₂) := by
  classical
  choose ι₁ hι₁ using hc₁
  choose ι₂ hι₂ using hc₂
  exact mem_iSup_of_isKilled B (fun l : X →+ ℤ => l x₀) (fun l => r₁ A₁ (hN₁ l)) ι₁
    (fun l => r₂ A₂ (hN₂ l)) ι₂ f₁ f₂ c₁ c₂ (fun x n e i => hι₁ n x e i)
    (fun x n e i => hι₂ n x e i) hV₁ hV₂ h₁ h₂ hK Q z h

end Detection

section Restriction

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Z : Set X.left}
  (hZ : IsClosed Z)

/-- A class of degree `e` is killed by the tests out of a closed subset when it restricts to zero
there. -/
private theorem isKilled_componentPart_lof_iff (e : ℤ) (y : (pointPushforward X e).obj M) :
    IsKilled (restrictToClosed M hZ) (fun n i => componentPart X n e i
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e y)) ↔
      ((deRhamRestriction X hZ e).app M).hom y = 0 := by
  rw [show (fun n i => componentPart X n e i
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e y)) = fun n i => y n i
    from funext fun n => funext fun i => componentPart_lof X n e i y]
  exact ⟨fun h => funext fun n => Subtype.ext (ofExt_eq_zero_of_forall hZ (y n) (h n)),
    fun h n i j hij ψ => comp_eq_zero_of_ofExt_eq_zero (k := k) hZ (y n)
      (congrArg Subtype.val (congrFun h n)) i j hij ψ⟩

omit [IsProper X.hom] in
/-- Off its degree a class is killed by all tests. -/
private theorem isKilled_componentPart_lof_of_ne {e e' : ℤ} (h : e' ≠ e)
    (y : (pointPushforward X e').obj M) :
    IsKilled (restrictToClosed M hZ) (fun n i => componentPart X n e i
      (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e' y)) :=
  fun n i _ hij _ => (congrArg (fun w => Ext.comp w _ hij)
    (componentPart_lof_of_ne X n h i y)).trans (Ext.zero_comp _ _ _ _ _)

end Restriction

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : MatrixRealisation k H)
  (P : HopfAlgebra.BorelTorus k H X) (hG : HopfAlgebra.IsReductive k H) {a : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}

include hG in
/-- **The tests out of the closures detect the weights.** -/
private theorem isKilled_of_mem_closureWeightsTotal (hA : ρ.IsSatakeModule P a A) :
    (∀ l : X →+ ℤ, ∀ x ∈ ρ.closureWeightsTotal P a l A,
      IsKilled (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P a l))
        (fun n i => componentPart (ρ.latticeAmbient a k) n (l P.twoRho) i x) → x = 0) ∧
      ∀ l l' : X →+ ℤ, l' ≠ l → ∀ x ∈ ρ.closureWeightsTotal P a l' A,
        IsKilled (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P a l))
          (fun n i => componentPart (ρ.latticeAmbient a k) n (l P.twoRho) i x) :=
  isKilled_of_split (x₀ := P.twoRho) (S := structureModuleOfDim (ρ.latticeAmbient a k))
    (H := pointPushforward (ρ.latticeAmbient a k)) (W := ρ.weightFunctor P a)
    (D := @compactDeRham k _ (ρ.latticeAmbient a k) _ _ _)
    (E := @extendByZero _ (differentialOperatorSheaf (ρ.latticeAmbient a k)))
    (N := ρ.semiInfiniteCell P a) (N' := ρ.semiInfiniteClosure P a)
    (hN := ρ.isLocallyClosed_semiInfiniteCell P a) (hN' := ρ.isClosed_semiInfiniteClosure P a)
    (ρ.weightFunctorToClosure P a) (@deRhamRestriction k _ (ρ.latticeAmbient a k) _ _ _)
    restrictToClosed (@componentPart k _ _ (ρ.latticeAmbient a k) _)
    (fun hZ e y => isKilled_componentPart_lof_iff (ρ.latticeAmbient a k) hZ e y)
    (fun hZ _ _ he y => isKilled_componentPart_lof_of_ne (ρ.latticeAmbient a k) hZ he y)
    (ρ.closureWeightsTotal P a) (fun _ _ => rfl) (weightClauses hG ρ P a hA)

include hG in
set_option maxHeartbeats 1000000 in
-- the classes of the levels and of their products are compared at each component
/-- **Products of tests detect the products of weights**: an element of the tensor product of the
cohomologies of two levels whose product of classes dies after the products of the tests of `l`
and `m` whenever `¬ Q l m` lies in the products of the weights with `Q l m`. -/
theorem mem_iSup_weights_of_pairing_eq_zero {c : ℕ}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (hA : ρ.IsSatakeModule P a A) (hB : ρ.IsSatakeModule P c B)
    [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom]
    (Q : (X →+ ℤ) → (X →+ ℤ) → Prop)
    (z : (totalPointPushforward (ρ.latticeAmbient a k)).obj A ⊗[k]
      (totalPointPushforward (ρ.latticeAmbient c k)).obj B)
    (h : ∀ l m, ¬ Q l m → ∀ (n₁ n₂ j₁ j₂ i : ℕ)
      (ψ₁ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P a l).isLocallyClosed).obj A)
        (structureModuleOfDim (ρ.latticeAmbient a k) n₁) j₁)
      (ψ₂ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P c m).isLocallyClosed).obj B)
        (structureModuleOfDim (ρ.latticeAmbient c k) n₂) j₂),
      (TensorProduct.lift (productClasses k
          (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)) _ A _ B)
            (TensorProduct.map (levelClasses (k := k) (ρ.latticeAmbient a k))
            (levelClasses (k := k) (ρ.latticeAmbient c k)) z) i).comp
        (ExtExternal.pairing (k := k)
          (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)) (rfl : j₁ + j₂ = j₁ + j₂)
          ((Ext.mk₀ (restrictToClosed A (ρ.isClosed_semiInfiniteClosure P a l))).comp ψ₁
            (zero_add j₁))
          ((Ext.mk₀ (restrictToClosed B (ρ.isClosed_semiInfiniteClosure P c m))).comp ψ₂
            (zero_add j₂))) rfl = 0) :
    z ∈ ⨆ (l : X →+ ℤ) (m : X →+ ℤ) (_ : Q l m), Submodule.map₂ (TensorProduct.mk k _ _)
      (ρ.closureWeightsTotal P a l A) (ρ.closureWeightsTotal P c m B) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (ρ.latticeAmbient a k))
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (ρ.latticeAmbient c k))
  classical
  exact mem_iSup_of_isKilled_closed (x₀ := P.twoRho)
    (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
    (E₁ := @extendByZero _ (differentialOperatorSheaf (ρ.latticeAmbient a k)))
    (E₂ := @extendByZero _ (differentialOperatorSheaf (ρ.latticeAmbient c k)))
    (N₁ := ρ.semiInfiniteClosure P a) (N₂ := ρ.semiInfiniteClosure P c)
    (S₁ := structureModuleOfDim (ρ.latticeAmbient a k))
    (S₂ := structureModuleOfDim (ρ.latticeAmbient c k))
    (T₁ := totalPointPushforward (ρ.latticeAmbient a k))
    (T₂ := totalPointPushforward (ρ.latticeAmbient c k))
    (ρ.isClosed_semiInfiniteClosure P a) (ρ.isClosed_semiInfiniteClosure P c)
    restrictToClosed restrictToClosed
    (@levelClasses k _ _ (ρ.latticeAmbient a k) _ _)
    (@levelClasses k _ _ (ρ.latticeAmbient c k) _ _)
    (@componentPart k _ _ (ρ.latticeAmbient a k) _) (@componentPart k _ _ (ρ.latticeAmbient c k) _)
    (exists_comp_levelClasses (ρ.latticeAmbient a k))
    (exists_comp_levelClasses (ρ.latticeAmbient c k))
    (ρ.closureWeightsTotal P a) (ρ.closureWeightsTotal P c)
    (isInternal_closureWeightsTotal ρ P hG hA).submodule_iSup_eq_top
    (isInternal_closureWeightsTotal ρ P hG hB).submodule_iSup_eq_top
    (isKilled_of_mem_closureWeightsTotal ρ P hG hA) (isKilled_of_mem_closureWeightsTotal ρ P hG hB)
    (fun n₁ n₂ N => (bijective_product_externalProduct
      (isHolonomicDModule_structureModuleOfDim (X := ρ.latticeAmbient a k) n₁).isQuasicoherent
      (isHolonomicDModule_structureModuleOfDim (X := ρ.latticeAmbient c k) n₂).isQuasicoherent
      N).1) Q z h

end SatakePackage.LanglandsSatake

end
