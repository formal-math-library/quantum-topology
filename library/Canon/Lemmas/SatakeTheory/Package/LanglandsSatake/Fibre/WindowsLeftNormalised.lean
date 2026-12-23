import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Fibre.WindowsUnitRaise
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MonoidalInputs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TripleInstance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.CohomologyExact

/-!
# The normalisation of the left unit on the windows

When the modules of the objects lie, on all wide windows, in a class closed under external
products which obeys the Künneth formula out of the point, and cohomology is the classes on the
bottom windows with transports of pairs, the normalisation of the left unit follows, for every
choice of lifts, from classes of the changes of the left window which raise the bottom classes by
one nonzero class: all cancellations come from the Künneth formula.

## Main results

* `LanglandsSatake.PairingWindows.left_normalised_of_kunneth`
* `LanglandsSatake.PairingWindows.isLeftNormalised_of_kunneth`
-/

noncomputable section

universe t w v v' v'' u u₁ u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake.PairingWindows

open _root_.LanglandsSatake

open SatakePackage

/-- A product that is injective on tensors cancels a nonzero first factor, over a field. -/
private theorem injective_of_injective_lift {K : Type*} [Field K] {V W P : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup P] [Module K P]
    {b : V →ₗ[K] W →ₗ[K] P} (hb : Function.Injective (TensorProduct.lift b)) {e : V}
    (he : e ≠ 0) : Function.Injective (b e) := by
  refine injective_apply_of_injective_lift (b := b.flip) ?_ he
  rw [show TensorProduct.lift b.flip = TensorProduct.lift b ∘ₗ
    (TensorProduct.comm K W V).toLinearMap from TensorProduct.ext' fun _ _ => rfl]
  exact hb.comp (TensorProduct.comm K W V).injective

section Generic

variable {k : Type t} [Field k] {V : Type u'} [Category.{v'} V] {M : V → Type u}
  [∀ P, Category.{v} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)]
  [∀ P, EnoughInjectives (M P)] [∀ P, Linear k (M P)] {Φ : PullbackSystem M}
  {E : ExternalSystem Φ} {N : AssociatorSystem E}
  {U : PointProducts N} {C : Type u''} [Category.{v''} C] [MonoidalCategory C]
  (W : PairingWindows U C) [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  [∀ P Q, IsIso (U.iota P Q)] (good : ∀ P : V, ObjectProperty (M P))
  (hext : ∀ {P Q : V} {A : M P} {B : M Q}, good P A → good Q B →
    good ((E.tensor.obj P).obj Q) (((E.ext P Q).obj A).obj B))
  (hK : ∀ {P Q : V} {A : M P} {B : M Q}, good P A → good Q B → ∀ n,
    Function.Injective (ExtExternal.product (k := k) (E.ext P Q) A
      ((Φ.pull (U.terminal.from Q)).obj U.O) B ((Φ.pull (U.terminal.from P)).obj U.O) n))
  (hobj : ∀ A : C, ∃ n, ∀ a b, a + n ≤ b → good (W.space a b) (W.obj A a b))
  {F : C ⥤ ModuleCat.{t} k} (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b)
  (bottom_natural : ∀ {A B : C} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
    W.map k f 0 b (bottom A b x) = bottom B b ((F.map f).hom x))
  (bottom_injective : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Injective (bottom A b))
  (unit : F.obj (𝟙_ C)) (unit_bijective : Function.Bijective fun r : k => r • unit)
  (transport : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    ∃ T : FactorTransport.{t, w} k (F.obj A) (W.cl k A b c),
      Nonempty (PairTransport T (W.bottomBox k bottom A B b c)
        (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) ∧
      Nonempty (PairTransport T (W.bottomBox k bottom A (𝟙_ C) b c)
        (W.pair k A (𝟙_ C) 0 b c ∘ₗ bottom (A ⊗ 𝟙_ C) c)))
  [∀ A, FiniteDimensional k (F.obj A)]
  [∀ (A B D : C) a b c e, IsIso (N.assocM (W.obj A c e) (W.obj B b c) (W.obj D a b))]
  [∀ a b c e, IsIso (N.assocV (W.space c e) (W.space b c) (W.space a b))]
  [∀ {Q P X : V} (g : Q ⟶ P) (f : P ⟶ X) (h : Q ⟶ X) (e : g ≫ f = h) (K : M X),
    IsIso ((Φ.compMap g f h e).app K)]
  (left : ∀ (A : C) (b c n : ℕ), Ext.{w} ((Φ.pull (W.mult 0 b c)).obj (W.obj A 0 c))
    (((E.ext _ _).obj (W.obj (𝟙_ C) b c)).obj (W.obj A 0 b)) n)
  (hleft : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → left A b c =
    gradedPre ((Φ.pull (W.mult 0 b c)).map (W.hom (λ_ A).inv 0 c)) (W.psi (𝟙_ C) A 0 b c))
  (hleft_even : ∀ A b c, IsEven (left A b c))
  (q : ∀ b c n : ℕ, Ext.{w} ((Φ.pull (W.mult b c (c + 1))).obj (W.obj (𝟙_ C) b (c + 1)))
    (((E.ext _ _).obj (W.obj (𝟙_ C) c (c + 1))).obj (W.obj (𝟙_ C) b c)) n)
  (hq : ∀ b c, IsEven (q b c))
  (hassoc : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    gradedComp (gradedPre ((Φ.compMap (E.tmap (W.mult b c (c + 1)) (𝟙 (W.space 0 b)))
        (W.mult 0 b (c + 1)) _ rfl).app _)
        (gradedMap (Φ.pull (E.tmap (W.mult b c (c + 1)) (𝟙 (W.space 0 b))))
          (left A b (c + 1))))
      (gradedPre (E.theta (W.mult b c (c + 1)) (𝟙 (W.space 0 b)) _ _)
        (E.extClasses (q b c) (gradedOf ((Φ.idMap _).app _)))) =
    gradedPre ((Φ.compMap (N.assocV _ _ _)
        (E.tmap (𝟙 (W.space c (c + 1))) (W.mult 0 b c) ≫ W.mult 0 c (c + 1)) _
        (W.mult_assoc 0 b c (c + 1))).app _)
      (gradedPost (gradedMap (Φ.pull (N.assocV _ _ _))
        (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 (W.space c (c + 1))) (W.mult 0 b c))
            (W.mult 0 c (c + 1)) _ rfl).app _)
          (gradedMap (Φ.pull (E.tmap (𝟙 (W.space c (c + 1))) (W.mult 0 b c)))
            (left A c (c + 1))))
          (gradedPre (E.theta (𝟙 (W.space c (c + 1))) (W.mult 0 b c) _ _)
            (E.extClasses (gradedOf ((Φ.idMap _).app _)) (left A b c)))))
        (N.assocM _ _ _)))
  (D : ∀ c, M (W.space c (c + 1))) (hD : ∃ n, ∀ c, n ≤ c → good (W.space c (c + 1)) (D c))
  (hM : ∀ c {Q R : V} (B : M Q) (B' : M R), IsIso (N.assocM (D c) B B'))
  (κ : ∀ c n, Ext.{w} (W.obj (𝟙_ C) c (c + 1)) (D c) n) (hκ : ∀ c, IsEven (κ c))
  (w : ∀ c n, Ext.{w} ((Φ.pull (U.terminal.from (W.space c (c + 1)))).obj U.O) (D c) n)
  (hw : ∃ n, ∀ c, n ≤ c → w c ≠ 0)
  (hstep : ∀ A, ∃ n, ∀ c, n ≤ c → ∀ x,
    gradedComp (Φ.actClasses U.O (W.mult 0 c (c + 1)) _ _ (U.terminal.hom_ext _ _)
        (left A c (c + 1)) (bottom A (c + 1) x)) (E.extClasses (κ c) (gradedOf (𝟙 _))) =
      E.pointBox (U.iota _ _) (w c) (bottom A c x))

omit [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)] [∀ A, FiniteDimensional k (F.obj A)]
  [∀ (A B D : C) a b c e, IsIso (N.assocM (W.obj A c e) (W.obj B b c) (W.obj D a b))] in
include hext hK hobj hD hM hw in
/-- One nonzero class on the window `(c, c + 1)` is cancelled. -/
theorem injective_assocM_pointBox_of_kunneth (A : C) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun z : W.cl₂ k (𝟙_ C) A 0 b c =>
      Φ.actClasses U.O (N.assocV _ _ _) (U.terminal.from _) (U.terminal.from _)
        (U.terminal.hom_ext _ _) (gradedOf (N.assocM _ _ _))
        (E.pointBox (U.iota _ _) (w c) z) := by
  obtain ⟨n₁, h₁⟩ := hobj (𝟙_ C)
  obtain ⟨n₂, h₂⟩ := hobj A
  obtain ⟨n₃, h₃⟩ := hD
  obtain ⟨n₄, h₄⟩ := hw
  refine ⟨n₁ + n₂ + n₃ + n₄, fun b c hb hc => ?_⟩
  have := hM c (W.obj (𝟙_ C) b c) (W.obj A 0 b)
  have h := E.injective_lift_pointBoxLinear (U.iota _ _)
    (hK (h₃ c (by omega)) (hext (h₁ b c (by omega)) (h₂ 0 b (by omega))))
  exact (PullbackSystem.injective_actClasses U.O (N.assocV _ _ _) _ _ _ (N.assocM _ _ _)).comp
    (injective_of_injective_lift h (h₄ c (by omega)))

omit [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)] [∀ P, EnoughInjectives (M P)]
  [∀ A, FiniteDimensional k (F.obj A)]
  [∀ (A B D : C) a b c e, IsIso (N.assocM (W.obj A c e) (W.obj B b c) (W.obj D a b))]
  [∀ a b c e, IsIso (N.assocV (W.space c e) (W.space b c) (W.space a b))]
  [∀ {Q P X : V} (g : Q ⟶ P) (f : P ⟶ X) (h : Q ⟶ X) (e : g ≫ f = h) (K : M X),
    IsIso ((Φ.compMap g f h e).app K)] in
include hext hK hobj hD in
/-- The bottom class of the unit is cancelled next to one window. -/
theorem cancel_pointBox_of_kunneth (he : ∃ n, ∀ b, n ≤ b → bottom (𝟙_ C) b unit ≠ 0) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun t : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from _)).obj U.O)
          (((E.ext _ _).obj (D c)).obj (W.obj (𝟙_ C) b c)) n =>
        E.pointBox (U.iota _ _) t (bottom (𝟙_ C) b unit) := by
  obtain ⟨n₁, h₁⟩ := hobj (𝟙_ C)
  obtain ⟨n₂, h₂⟩ := hD
  obtain ⟨n₃, h₃⟩ := he
  refine ⟨n₁ + n₂ + n₃, fun b c hb hc => ?_⟩
  exact injective_apply_of_injective_lift (E.injective_lift_pointBoxLinear (U.iota _ _)
    (hK (hext (h₂ c (by omega)) (h₁ b c (by omega))) (h₁ 0 b (by omega)))) (h₃ b (by omega))

include hext hK hobj bottom_natural bottom_injective unit_bijective transport hleft hleft_even hq
  hassoc hD hM hκ hw hstep in
/-- **Normalisation of the left unit from the Künneth formula**, for any lifts. -/
theorem left_normalised_of_kunneth (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c)
    (lift_spec : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit)) :
    ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k (𝟙_ C) A 0 b c (bottom (𝟙_ C ⊗ A) c ((F.map (λ_ A).inv).hom x)) =
        W.box k (𝟙_ C) A 0 b c (lift (𝟙_ C) b c unit) (bottom A b x) := by
  have hunit : unit ≠ 0 := fun h => one_ne_zero
    (unit_bijective.1 (a₁ := (1 : k)) (a₂ := 0) (by simp [h]))
  have he : ∃ n, ∀ b, n ≤ b → bottom (𝟙_ C) b unit ≠ 0 :=
    (bottom_injective (𝟙_ C)).imp fun _ h b hb h' => hunit (h b hb (h'.trans (map_zero _).symm))
  have hc := W.cancel_box_of_kunneth good hK hobj bottom unit he
  have hb : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.bottomBox k bottom A B b c) := fun A B =>
    W.bottomBox_injective bottom A B (bottom_injective B)
      (W.exists_injective_lift_box good hK hobj A B)
  have hdec :=
    W.decomposition_of_transport bottom unit unit_bijective lift lift_spec hc hb transport
  have hinj : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective (lift A b c) := fun A =>
    W.injective_lift_of_pairing bottom unit lift A (lift_spec A)
      ((hdec A (𝟙_ C)).imp fun _ h b c hb hc => (h b c hb hc).1)
  exact W.left_normalised_of_raise bottom bottom_natural unit unit_bijective lift lift_spec hc
    (W.cancel_boxL_of_kunneth good hext hK hobj bottom unit he) hdec
    (fun A B D => W.triple_injective_of_kunneth good hext hK hobj bottom lift A B D hinj
      (bottom_injective D))
    left hleft hleft_even q hq hassoc D κ hκ w hstep
    (W.injective_assocM_pointBox_of_kunneth good hext hK hobj D hD hM w hw)
    (W.cancel_pointBox_of_kunneth good hext hK hobj bottom unit D hD he)

end Generic

section Satake

open AlgebraicGeometry _root_.AlgebraicGeometry DerivedGeometry _root_.DerivedGeometry
  ClassicalLanglands _root_.ClassicalLanglands LanglandsStatement _root_.LanglandsStatement
  LanglandsStatement.MatrixRealisation _root_.LanglandsStatement.MatrixRealisation

open CategoryTheory.FibreFunctor

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

variable [MonoidalCategory (ρ.SatakeCategory P)]

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N}
  [∀ Q R, IsIso (U.iota Q R)] [∀ {Q R S : V} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S) (e : g ≫ f = h)
      (K : M S), IsIso ((Φ.compMap g f h e).app K)]
  (W : PairingWindows U (ρ.SatakeCategory P))
  [∀ (A B D : ρ.SatakeCategory P) a b c e,
    IsIso (N.assocM (W.obj A c e) (W.obj B b c) (W.obj D a b))]
  [∀ a b c e, IsIso (N.assocV (W.space c e) (W.space b c) (W.space a b))]

variable (bottom : W.Bottom P ρ γ) (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))

include hG hγ in
/-- **The input `IsLeftNormalised`** of the monoidal structure on cohomology. -/
theorem isLeftNormalised_of_kunneth
    (good : ∀ Q : V, ObjectProperty (M Q))
    (hext : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B →
      good ((E.tensor.obj Q).obj R) (((E.ext Q R).obj A).obj B))
    (hKb : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B → ∀ n,
      Function.Bijective (ExtExternal.product (k := k) (E.ext Q R) A
        ((Φ.pull (U.terminal.from R)).obj U.O) B ((Φ.pull (U.terminal.from Q)).obj U.O) n))
    (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (W.space a b) (W.obj A a b))
    (bottom_natural : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
      W.map k f 0 b (bottom A b x) = bottom B b (((ρ.cohomology P γ).map f).hom x))
    (bottom_injective : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Injective (bottom A b))
    (unit_bijective : Function.Bijective fun r : k => r • unit)
    (transport : W.HasPairTransports P ρ γ bottom)
    (left : ∀ (A : ρ.SatakeCategory P) (b c n : ℕ),
      Abelian.Ext.{w} ((Φ.pull (W.mult 0 b c)).obj (W.obj A 0 c))
      (((E.ext _ _).obj (W.obj (𝟙_ _) b c)).obj (W.obj A 0 b)) n)
    (hleft : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → left A b c =
      gradedPre ((Φ.pull (W.mult 0 b c)).map (W.hom (λ_ A).inv 0 c))
        (W.psi (𝟙_ _) A 0 b c))
    (hleft_even : ∀ A b c, IsEven (left A b c))
    (q : ∀ b c n : ℕ,
      Abelian.Ext.{w} ((Φ.pull (W.mult b c (c + 1))).obj (W.obj (𝟙_ _) b (c + 1)))
      (((E.ext _ _).obj (W.obj (𝟙_ _) c (c + 1))).obj (W.obj (𝟙_ _) b c)) n)
    (hq : ∀ b c, IsEven (q b c))
    (hassoc : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      gradedComp (gradedPre ((Φ.compMap (E.tmap (W.mult b c (c + 1)) (𝟙 (W.space 0 b)))
          (W.mult 0 b (c + 1)) _ rfl).app _)
          (LanglandsSatake.gradedMap (Φ.pull (E.tmap (W.mult b c (c + 1)) (𝟙 (W.space 0 b))))
            (left A b (c + 1))))
        (gradedPre (E.theta (W.mult b c (c + 1)) (𝟙 (W.space 0 b)) _ _)
          (E.extClasses (q b c) (gradedOf ((Φ.idMap _).app _)))) =
      gradedPre ((Φ.compMap (N.assocV _ _ _)
          (E.tmap (𝟙 (W.space c (c + 1))) (W.mult 0 b c) ≫ W.mult 0 c (c + 1)) _
          (W.mult_assoc 0 b c (c + 1))).app _)
        (gradedPost (LanglandsSatake.gradedMap (Φ.pull (N.assocV _ _ _))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 (W.space c (c + 1))) (W.mult 0 b c))
              (W.mult 0 c (c + 1)) _ rfl).app _)
            (LanglandsSatake.gradedMap (Φ.pull (E.tmap (𝟙 (W.space c (c + 1))) (W.mult 0 b c)))
              (left A c (c + 1))))
            (gradedPre (E.theta (𝟙 (W.space c (c + 1))) (W.mult 0 b c) _ _)
              (E.extClasses (gradedOf ((Φ.idMap _).app _)) (left A b c)))))
          (N.assocM _ _ _)))
    (D : ∀ c, M (W.space c (c + 1))) (hD : ∃ n, ∀ c, n ≤ c → good (W.space c (c + 1)) (D c))
    (hM : ∀ c {Q R : V} (B : M Q) (B' : M R), IsIso (N.assocM (D c) B B'))
    (κ : ∀ c n, Abelian.Ext.{w} (W.obj (𝟙_ _) c (c + 1)) (D c) n)
    (hκ : ∀ c, IsEven (κ c))
    (w : ∀ c n, Abelian.Ext.{w} ((Φ.pull (U.terminal.from (W.space c (c + 1)))).obj U.O) (D c) n)
    (hw : ∃ n, ∀ c, n ≤ c → w c ≠ 0)
    (hstep : ∀ A, ∃ n, ∀ c, n ≤ c → ∀ x,
      gradedComp (Φ.actClasses U.O (W.mult 0 c (c + 1)) _ _ (U.terminal.hom_ext _ _)
          (left A c (c + 1)) (bottom A (c + 1) x)) (E.extClasses (κ c) (gradedOf (𝟙 _))) =
        E.pointBox (U.iota _ _) (w c) (bottom A c x)) :
    W.IsLeftNormalised P ρ γ bottom unit :=
  fun lift hlift =>
    haveI := finite_cohomology hG P ρ γ hγ
    W.left_normalised_of_kunneth good hext (fun gA gB n => (hKb gA gB n).1) hobj bottom
      bottom_natural bottom_injective unit unit_bijective transport left hleft hleft_even q hq
      hassoc D hD hM κ hκ w hw hstep lift hlift

end Satake

end SatakePackage.LanglandsSatake.PairingWindows

end
