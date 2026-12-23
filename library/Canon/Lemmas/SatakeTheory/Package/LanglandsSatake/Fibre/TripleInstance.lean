import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Fibre.BoxKunneth
import Canon.Lemmas.LanglandsSatake.Fibre.PairTransport
import Canon.Lemmas.LanglandsSatake.Fibre.TripleInjective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ClassesBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothPoint

/-!
# Cancellation and injectivity on triples at the windows

Let a class of modules be closed under external products and let the products of extensions out of
the unit be injective on its members.  If the objects lie in it on all wide windows, the products
of classes on two and three windows are independent there, so the class of the unit cancels and
the products on triples are injective.  On the windows of graphs the modules of the objects of the
Satake category are quasi-coherent, indeed holonomic.

## Main results

* `LanglandsSatake.PairingWindows.exists_injective_lift_box`, `.cancel_box_of_kunneth`,
  `.cancel_boxL_of_kunneth`, `.triple_injective_of_kunneth`
* `LanglandsSatake.PairingWindows.exists_bijective_lift_box`, `.exists_lift_of_kunneth`
* `LanglandsSatake.PairingWindows.exists_lifts_and_cancellation`
* `LanglandsSatake.exists_isHolonomicDModule_windowObj`,
  `LanglandsSatake.exists_bound_ext_pullPointModule`
-/

noncomputable section

universe t w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

namespace PairingWindows

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} {N : AssociatorSystem E} {U : PointProducts N}
  {C : Type u''} [Category.{v''} C] [MonoidalCategory C] (W : PairingWindows U C) {k : Type t}
  [Field k] [∀ P, Linear k (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  [∀ P Q, IsIso (U.iota P Q)]
  (good : ∀ P : V, ObjectProperty (M P))
  (hext : ∀ {P Q : V} {A : M P} {B : M Q}, good P A → good Q B →
    good ((E.tensor.obj P).obj Q) (((E.ext P Q).obj A).obj B))
  (hK : ∀ {P Q : V} {A : M P} {B : M Q}, good P A → good Q B → ∀ n,
    Function.Injective (ExtExternal.product (k := k) (E.ext P Q) A
      ((Φ.pull (U.terminal.from Q)).obj U.O) B ((Φ.pull (U.terminal.from P)).obj U.O) n))
  (hobj : ∀ A : C, ∃ n, ∀ a b, a + n ≤ b → good (W.space a b) (W.obj A a b))
  {F : C ⥤ ModuleCat.{t} k} (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b) (unit : F.obj (𝟙_ C))

omit [∀ P, EnoughInjectives (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)] in
include hK hobj in
/-- The products of classes on two windows are independent. -/
theorem exists_injective_lift_box (A B : C) : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    Function.Injective (TensorProduct.lift (W.box k A B 0 b c)) := by
  obtain ⟨n₁, h₁⟩ := hobj A
  obtain ⟨n₂, h₂⟩ := hobj B
  exact ⟨n₁ + n₂, fun b c hb hc =>
    E.injective_lift_pointBoxLinear _ (hK (h₁ b c (by omega)) (h₂ 0 b (by omega)))⟩

omit [∀ P, EnoughInjectives (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)] in
include hK hobj in
/-- The product with the bottom class of the unit cancels. -/
theorem cancel_box_of_kunneth (he : ∃ n, ∀ b, n ≤ b → bottom (𝟙_ C) b unit ≠ 0) (A : C) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => W.box k A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit) :=
  W.cancel_box_of_injective bottom unit he A (W.exists_injective_lift_box good hK hobj A _)

omit [∀ P, EnoughInjectives (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)] in
include hext hK hobj in
/-- The product of the classes of a pair with the bottom class of the unit cancels. -/
theorem cancel_boxL_of_kunneth (he : ∃ n, ∀ b, n ≤ b → bottom (𝟙_ C) b unit ≠ 0) (A B : C) :
    ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
      Function.Injective fun x => W.boxL k A B (𝟙_ C) 0 b c e x (bottom (𝟙_ C) b unit) := by
  obtain ⟨n₁, h₁⟩ := hobj A
  obtain ⟨n₂, h₂⟩ := hobj B
  obtain ⟨n₃, h₃⟩ := hobj (𝟙_ C)
  exact W.cancel_boxL_of_injective bottom unit he A B ⟨n₁ + n₂ + n₃, fun b c e hb hc hd =>
    E.injective_lift_pointBoxLinear _
      (hK (hext (h₁ c e (by omega)) (h₂ b c (by omega))) (h₃ 0 b (by omega)))⟩

omit [∀ P, EnoughInjectives (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)] in
include hK hobj in
/-- Products of lifts and bottom classes are independent where these are injective. -/
theorem exists_injective_lift_box_bottom (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c) (A B : C)
    (hlift : ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective (lift A b c))
    (hbottom : ∃ n, ∀ b, n ≤ b → Function.Injective (bottom B b)) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective
      (TensorProduct.lift ((W.box k A B 0 b c).compl₁₂ (lift A b c) (bottom B b))) := by
  obtain ⟨n₁, h₁⟩ := W.exists_injective_lift_box good hK hobj A B
  obtain ⟨n₂, h₂⟩ := hlift
  obtain ⟨n₃, h₃⟩ := hbottom
  exact ⟨n₁ + n₂ + n₃, fun b c hb hc => injective_lift_compl₁₂ (h₁ b c (by omega) (by omega))
    (h₂ b c (by omega) (by omega)) (h₃ b (by omega))⟩

include hext hK hobj in
/-- **Injectivity on triples.** -/
theorem triple_injective_of_kunneth (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c) (A B D : C)
    [∀ a b c e, IsIso (N.assocV (W.space c e) (W.space b c) (W.space a b))]
    [∀ a b c e, IsIso (N.assocM (W.obj A c e) (W.obj B b c) (W.obj D a b))]
    [∀ {Q P X : V} (g : Q ⟶ P) (f : P ⟶ X) (h : Q ⟶ X) (e : g ≫ f = h) (K : M X),
      IsIso ((Φ.compMap g f h e).app K)]
    (hlift : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective (lift A b c))
    (hbottom : ∃ n, ∀ b, n ≤ b → Function.Injective (bottom D b)) :
    ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
      Function.Injective (TensorProduct.lift ((W.boxR k A B D 0 b c e).compl₁₂ (lift A c e)
        (TensorProduct.lift ((W.box k B D 0 b c).compl₁₂ (lift B b c) (bottom D b))))) := by
  obtain ⟨n₁, h₁⟩ := hobj A
  obtain ⟨n₂, h₂⟩ := hobj B
  obtain ⟨n₃, h₃⟩ := hobj D
  exact W.triple_injective_of_injective bottom lift A B D (hlift A)
    (W.exists_injective_lift_box_bottom good hK hobj bottom lift B D (hlift B) hbottom)
    ⟨n₁ + n₂ + n₃, fun b c e hb hc hd => E.injective_lift_pointBoxLinear _
      (hK (h₁ c e (by omega)) (hext (h₂ b c (by omega)) (h₃ 0 b (by omega))))⟩

section Bounded

variable (hKb : ∀ {P Q : V} {A : M P} {B : M Q}, good P A → good Q B → ∀ n,
    Function.Bijective (ExtExternal.product (k := k) (E.ext P Q) A
      ((Φ.pull (U.terminal.from Q)).obj U.O) B ((Φ.pull (U.terminal.from P)).obj U.O) n))
  (hbound : ∀ {P : V} {A : M P}, good P A → ∃ d, ∀ n, d ≤ n →
    Subsingleton (Ext.{w} ((Φ.pull (U.terminal.from P)).obj U.O) A n))

omit [∀ P, EnoughInjectives (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)] in
include hext hKb hobj hbound in
/-- The products of classes on two windows are all the classes of the pair, when the classes of
each member vanish in large degrees. -/
theorem exists_bijective_lift_box (A B : C) : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    Function.Bijective (TensorProduct.lift (W.box k A B 0 b c)) := by
  obtain ⟨n₁, h₁⟩ := hobj A
  obtain ⟨n₂, h₂⟩ := hobj B
  refine ⟨n₁ + n₂, fun b c hb hc => ?_⟩
  have gA := h₁ b c (by omega)
  have gB := h₂ 0 b (by omega)
  obtain ⟨d₁, e₁⟩ := hbound gA
  obtain ⟨d₂, e₂⟩ := hbound gB
  obtain ⟨d₃, e₃⟩ := hbound (hext gA gB)
  exact E.bijective_lift_pointBoxLinear _ (hKb gA gB) (d₁ + d₂ + d₃) (fun n hn => e₁ n (by omega))
    (fun n hn => e₂ n (by omega)) fun n hn => e₃ n (by omega)

omit [∀ P, EnoughInjectives (M P)] in
include hext hKb hobj hbound in
/-- **Lifts exist** when the bottom classes of the unit span. -/
theorem exists_lift_of_kunneth (he : ∃ n, ∀ b, n ≤ b → bottom (𝟙_ C) b unit ≠ 0 ∧
      ∀ w, ∃ r : k, r • bottom (𝟙_ C) b unit = w) :
    ∃ lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c, ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit) :=
  W.exists_lift_of_bijective bottom unit he fun A =>
    W.exists_bijective_lift_box good hext hobj hKb hbound A _

variable [∀ A, FiniteDimensional k (F.obj A)]
  [∀ (A B D : C) a b c e, IsIso (N.assocM (W.obj A c e) (W.obj B b c) (W.obj D a b))]
  [∀ a b c e, IsIso (N.assocV (W.space c e) (W.space b c) (W.space a b))]
  [∀ {Q P X : V} (g : Q ⟶ P) (f : P ⟶ X) (h : Q ⟶ X) (e : g ≫ f = h) (K : M X),
      IsIso ((Φ.compMap g f h e).app K)]

include hext hKb hobj hbound in
/-- **The lifts and all cancellations**: when the bottom classes are injective and those of the
unit bijective, the transports of pairs give lifts with every cancellation the monoidal structure
on cohomology asks for. -/
theorem exists_lifts_and_cancellation (unit_bijective : Function.Bijective fun r : k => r • unit)
    (hbottom : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Injective (bottom A b))
    (hunit : ∃ n, ∀ b, n ≤ b → Function.Surjective (bottom (𝟙_ C) b))
    (transport : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∃ T : FactorTransport.{t, w} k (F.obj A) (W.cl k A b c),
        Nonempty (PairTransport T (W.bottomBox k bottom A B b c)
          (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) ∧
        Nonempty (PairTransport T (W.bottomBox k bottom A (𝟙_ C) b c)
          (W.pair k A (𝟙_ C) 0 b c ∘ₗ bottom (A ⊗ 𝟙_ C) c))) :
    ∃ lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c,
      (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
        W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
          W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit)) ∧
      (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
        Function.Injective fun x => W.box k A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit)) ∧
      (∀ A B, ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
        Function.Injective fun x => W.boxL k A B (𝟙_ C) 0 b c e x (bottom (𝟙_ C) b unit)) ∧
      (∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
        Function.Injective (W.bottomBox k bottom A B b c)) ∧
      ∀ A B D, ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
        Function.Injective (TensorProduct.lift ((W.boxR k A B D 0 b c e).compl₁₂ (lift A c e)
          (TensorProduct.lift ((W.box k B D 0 b c).compl₁₂ (lift B b c) (bottom D b))))) := by
  obtain ⟨n₁, h₁⟩ := hbottom (𝟙_ C)
  obtain ⟨n₂, h₂⟩ := hunit
  have hne : ∀ b, n₁ + n₂ ≤ b → bottom (𝟙_ C) b unit ≠ 0 := fun b hb h => one_ne_zero
    (unit_bijective.1 (a₁ := (1 : k)) (a₂ := 0)
      (h₁ b (by omega) (by simp [h])))
  have he : ∃ n, ∀ b, n ≤ b → bottom (𝟙_ C) b unit ≠ 0 ∧
      ∀ w, ∃ r : k, r • bottom (𝟙_ C) b unit = w := ⟨n₁ + n₂, fun b hb => ⟨hne b hb, fun w => by
    obtain ⟨x, rfl⟩ := h₂ b (by omega) w
    obtain ⟨r, rfl⟩ := unit_bijective.2 x
    exact ⟨r, (map_smul _ r unit).symm⟩⟩⟩
  have hK : ∀ {P Q : V} {A : M P} {B : M Q}, good P A → good Q B → ∀ n,
      Function.Injective (ExtExternal.product (k := k) (E.ext P Q) A
        ((Φ.pull (U.terminal.from Q)).obj U.O) B ((Φ.pull (U.terminal.from P)).obj U.O) n) :=
    fun gA gB n => (hKb gA gB n).1
  obtain ⟨lift, hlift⟩ := W.exists_lift_of_kunneth good hext hobj bottom unit hKb hbound he
  have hc := W.cancel_box_of_kunneth good hK hobj bottom unit ⟨_, hne⟩
  have hb : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.bottomBox k bottom A B b c) := fun A B =>
    W.bottomBox_injective bottom A B (hbottom B) (W.exists_injective_lift_box good hK hobj A B)
  have hdec := W.decomposition_of_transport bottom unit unit_bijective lift hlift hc hb transport
  have hinj : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective (lift A b c) := fun A =>
    W.injective_lift_of_pairing bottom unit lift A (hlift A)
      ((hdec A (𝟙_ C)).imp fun _ h b c hb hc => (h b c hb hc).1)
  exact ⟨lift, hlift, hc, W.cancel_boxL_of_kunneth good hext hK hobj bottom unit ⟨_, hne⟩, hb,
    fun A B D => W.triple_injective_of_kunneth good hext hK hobj bottom lift A B D hinj (hbottom D)⟩

end Bounded

end PairingWindows

section Point

open AlgebraicGeometry _root_.AlgebraicGeometry DerivedGeometry _root_.DerivedGeometry
  ClassicalLanglands _root_.ClassicalLanglands SmoothSpace

variable {k : Type u} [Field k] [CharZero k] {P : SmoothSpace k} [QuasiCompact P.toOver.hom]
  [IsSeparated P.toOver.hom] [HasExt.{w} P.Modules]

/-- **The classes out of the point of a quasi-coherent module vanish in large degrees.** -/
theorem exists_bound_ext_pullPointModule (p : P ⟶ point k) {A : P.Modules}
    (hA : isQuasicoherentDModule P.toOver A) :
    ∃ d, ∀ n, d ≤ n → Subsingleton
      (Ext.{w} (((smoothPullbackSystem k).pull p).obj (SmoothSpace.pointModule k)) A n) :=
  (exists_bound_ext_structureModule.{w} hA).imp fun d hd n hn => subsingleton_of_forall_eq 0
    fun x => by
      have h := congrArg (fun z => (Ext.mk₀ (pullPointModuleIso p).hom).comp z (zero_add n))
        (hd n hn ((Ext.mk₀ (pullPointModuleIso p).inv).comp x (zero_add n)))
      simpa using h

end Point

section Windows

open AlgebraicGeometry _root_.AlgebraicGeometry DerivedGeometry _root_.DerivedGeometry
  ClassicalLanglands _root_.ClassicalLanglands LanglandsStatement _root_.LanglandsStatement

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

/-- **An object is holonomic on all wide windows.** -/
theorem exists_isHolonomicDModule_windowObj (A : ρ.SatakeCategory P) :
    ∃ n, ∀ a b, a + n ≤ b →
      haveI := smooth_graphAmbient ρ a b
      IsHolonomicDModule (windowObj ρ P A a b) := by
  obtain ⟨N, -, hN⟩ := exists_hasSatakeLevel ρ P A
  exact ⟨N, fun a b hb => isHolonomicDModule_graphLift ρ (hN b (by omega)).1.1⟩

end Windows

end SatakePackage.LanglandsSatake
