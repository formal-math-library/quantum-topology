import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TripleInstance
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Exchange.LiftsExchange
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Readings

/-!
# The exchange lifts from readings

Let the transport of an object at two levels and a point other than zero read all its pairs at late
levels, and let some morphism `A ⊗ B ⟶ B ⊗ A` exchange the reading of `(A, B)` at `t` with that of
`(B, A)` at `-t`.  Then the exchange of the two factors lifts.

## Main results

* `SatakeTheory.familyLiftsExchange_of_readings`
-/

noncomputable section

universe w v v' v'' u u₁ u' u'' t

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open SatakePackage

section Readings

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''}
  [Category.{v''} C] [MonoidalCategory C] {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k} {space : ℕ → ℕ → V} {obj : C → ∀ a b, M (space a b)}
  {mult : MultFamily E space} {psi : PsiFamily mult obj}
  {bottom : ∀ A b, F.obj A →ₗ[k] ∀ n,
    Ext.{w} ((Φ.pull (U.terminal.from (space 0 b))).obj U.O) (obj A 0 b) n}
  {hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  {h : IsAssociativeMult N mult} {he : IsEvenFamily psi} {hn : IsNaturalFamily hom psi}
  {ha : IsAssociativeFamily hom h psi} {A B : C} {a b c : ℕ}
  {R : FactorTransport.{t, w} k (F.obj A)
    (∀ n, Ext.{w} ((Φ.pull (U.terminal.from (space a c))).obj U.O) (obj A a c) n)}
  {r : F.obj (A ⊗ B) → F.obj A ⊗[k] F.obj B}

/-- A reading of a pair is injective, and the pair has as many classes as there are tensors. -/
theorem IsPairReading.injective_and_finrank_le (hr : IsPairReading bottom h he hn ha R r) :
    Function.Injective r ∧ Module.finrank k (F.obj A ⊗[k] F.obj B) ≤
      Module.finrank k (F.obj (A ⊗ B)) := by
  obtain ⟨S, -, h₁⟩ := hr
  exact ⟨fun x y hxy => S.family_injective (S.res₁_injective ((h₁ x).trans
    ((congrArg (fun z => S.box₁ (R.source.rTensor (F.obj B) z)) hxy).trans (h₁ y).symm))),
    S.finrank_le⟩

/-- Transports are exchanged when a morphism of the pairs exchanges readings along them. -/
theorem IsPairReading.isExchanged (hr : IsPairReading bottom h he hn ha R r)
    {R' : FactorTransport.{t, w} k (F.obj B)
      (∀ n, Ext.{w} ((Φ.pull (U.terminal.from (space b c))).obj U.O) (obj B b c) n)}
    {r' : F.obj (B ⊗ A) → F.obj B ⊗[k] F.obj A} (hr' : IsPairReading bottom h he hn ha R' r')
    (f : A ⊗ B ⟶ B ⊗ A) (hf : ∀ x, r' ((F.map f).hom x) = TensorProduct.comm k _ _ (r x)) :
    (ofFamilies U mult hom h psi he hn ha).IsExchanged bottom R R' := by
  obtain ⟨S, h₀, h₁⟩ := hr
  obtain ⟨S', h₀', h₁'⟩ := hr'
  exact ⟨S, S', h₀, h₀', f, fun x => ⟨r x, h₁ x, (h₁' _).trans
    (congrArg (fun z => S'.box₁ (R'.source.rTensor (F.obj A) z)) (hf x))⟩⟩

end Readings

open AlgebraicGeometry _root_.AlgebraicGeometry DerivedGeometry _root_.DerivedGeometry
  ClassicalLanglands _root_.ClassicalLanglands LanglandsStatement _root_.LanglandsStatement
  LanglandsStatement.MatrixRealisation _root_.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)) (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {U : PointProducts N} [∀ Q R, IsIso (U.iota Q R)] {space : ℕ → ℕ → V}
  {mult : MultFamily E space}
  {obj : ρ.SatakeCategory P → ∀ a b, M (space a b)}
  {hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (h : IsAssociativeMult N mult) {psi : PsiFamily mult obj} (he : IsEvenFamily psi)
  (hn : IsNaturalFamily hom psi) (ha : IsAssociativeFamily hom h psi)
  (bottom : FamilyBottom P ρ γ U obj) (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))

include hG hγ in
/-- **The exchange lifts from readings** which morphisms of the pairs exchange. -/
theorem familyLiftsExchange_of_readings (good : ∀ Q : V, ObjectProperty (M Q))
    (hK : ∀ {Q R : V} {A : M Q} {B : M R}, good Q A → good R B → ∀ n,
      Function.Bijective (ExtExternal.product (k := k) (E.ext Q R) A
        ((Φ.pull (U.terminal.from R)).obj U.O) B ((Φ.pull (U.terminal.from Q)).obj U.O) n))
    (hobj : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (space a b) (obj A a b))
    (hbottom : ∃ n, ∀ b, n ≤ b → Function.Bijective (bottom (𝟙_ _) b))
    (hunit : Function.Bijective fun r : k => r • unit)
    (n : ρ.SatakeCategory P → ρ.SatakeCategory P → ℕ)
    (reads : ∀ A B : ρ.SatakeCategory P, ℕ → ℕ → k → ((ρ.cohomology P γ).obj (A ⊗ B) →
      (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B) → Prop)
    (hread : ∀ (A B₀ : ρ.SatakeCategory P) (a N : ℕ) (t : k), t ≠ 0 → n A B₀ ≤ a → n A B₀ ≤ N →
      ∃ T : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj A) (∀ m, Ext.{w}
          ((Φ.pull (U.terminal.from (space a (N + a)))).obj U.O) (obj A a (N + a)) m),
        ∀ B, n A B ≤ a → n A B ≤ N →
          ∃ r, IsPairReading (F := ρ.cohomology P γ) bottom h he hn ha (B := B) T r ∧
            reads A B a N t r)
    (hswap : ∀ (A B : ρ.SatakeCategory P) (a N : ℕ) (t : k), t ≠ 0 → n A B ≤ a → n A B ≤ N →
      n B A ≤ a → n B A ≤ N → ∀ r r', reads A B a N t r → reads B A N a (-t) r' →
        (Function.Injective r ∧
          _root_.Module.finrank k ((ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B) ≤
            _root_.Module.finrank k ((ρ.cohomology P γ).obj (A ⊗ B))) →
        (Function.Injective r' ∧
          _root_.Module.finrank k ((ρ.cohomology P γ).obj B ⊗[k] (ρ.cohomology P γ).obj A) ≤
            _root_.Module.finrank k ((ρ.cohomology P γ).obj (B ⊗ A))) →
        ∃ f : A ⊗ B ⟶ B ⊗ A, ∀ x, r' (((ρ.cohomology P γ).map f).hom x) =
          TensorProduct.comm k _ _ (r x)) :
    FamilyLiftsExchange P ρ γ h he hn ha bottom unit := by
  have hT : ∀ (A : ρ.SatakeCategory P) (a c : ℕ) (t : k),
      ∃ T : FactorTransport.{u, w} k ((ρ.cohomology P γ).obj A) (∀ m, Ext.{w}
          ((Φ.pull (U.terminal.from (space a c))).obj U.O) (obj A a c) m),
        ∀ N, N + a = c → t ≠ 0 → ∀ B, n A B ≤ a → n A B ≤ N →
          ∃ r, IsPairReading (F := ρ.cohomology P γ) bottom h he hn ha (B := B) T r ∧
            reads A B a N t r := by
    intro A a c t
    by_cases hc : ∃ N B₀, N + a = c ∧ t ≠ 0 ∧ n A B₀ ≤ a ∧ n A B₀ ≤ N
    · obtain ⟨N, B₀, rfl, ht, ha', hN⟩ := hc
      obtain ⟨T, hT⟩ := hread A B₀ a N t ht ha' hN
      refine ⟨T, fun N' hN' _ B h₁ h₂ => ?_⟩
      obtain rfl := Nat.add_right_cancel hN'
      exact hT B h₁ h₂
    · exact ⟨⟨ModuleCat.of k PUnit, ModuleCat.of k PUnit, 0, 0, fun _ => ⟨0, rfl⟩, 0⟩,
        fun N hN ht B h₁ h₂ => (hc ⟨N, B, hN, ht, h₁, h₂⟩).elim⟩
  choose T hT using hT
  have hne : ∃ n, ∀ b, n ≤ b → bottom (𝟙_ _) b unit ≠ 0 := hbottom.imp fun _ h b hb h₀ =>
    one_ne_zero (hunit.1 (a₁ := (1 : k)) (a₂ := 0) ((h b hb).1 (by simp [h₀])))
  have hcancel := (ofFamilies U mult hom h psi he hn ha).cancel_box_of_kunneth good
    (fun gA gB n => (hK gA gB n).1) hobj bottom unit hne
  refine Exchange.liftsExchange_of_transports hG P ρ γ hγ (ofFamilies U mult hom h psi he hn ha)
    bottom unit hunit hcancel T fun A B => ⟨n A B + n B A, fun b b' c hb hb' hc t ht => ?_⟩
  obtain ⟨r, hr, hR⟩ := hT A b c t b' (by omega) ht B (by omega) (by omega)
  obtain ⟨r', hr', hR'⟩ := hT B b' c (-t) b (by omega) (neg_ne_zero.2 ht) A (by omega) (by omega)
  obtain ⟨f, hf⟩ := hswap A B b b' t ht (by omega) (by omega) (by omega) (by omega) r r' hR hR'
    hr.injective_and_finrank_le hr'.injective_and_finrank_le
  exact hr.isExchanged hr' f hf

end SatakePackage.SatakeTheory

end
