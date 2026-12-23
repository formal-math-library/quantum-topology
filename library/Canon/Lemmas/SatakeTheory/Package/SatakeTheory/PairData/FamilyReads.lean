import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Readings

/-!
# Readings of all pairs with one first object

On windows of families one transport of an object at late levels should carry all the pairs of which
it is the first one, each with a reading of a given kind.  Transports of pairs, the weights of their
products and the exchange of the factors follow from this property, whatever the windows are.

## Main definitions

* `SatakeTheory.HasFamilyReads`
-/

noncomputable section

universe w v v' v'' u u' u'' z

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open SatakePackage

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''}
  [Category.{v''} C] [MonoidalCategory C] {k : Type z} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{z} k} {space : ℕ → ℕ → V} {obj : C → ∀ a b, M (space a b)}
  {mult : MultFamily E space} {psi : PsiFamily mult obj}
  (bottom : ∀ A b, F.obj A →ₗ[k] ∀ n,
    Ext.{w} ((Φ.pull (U.terminal.from (space 0 b))).obj U.O) (obj A 0 b) n)
  {hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b}
  (h : IsAssociativeMult N mult) (he : IsEvenFamily psi) (hn : IsNaturalFamily hom psi)
  (ha : IsAssociativeFamily hom h psi)

/-- **All pairs with one first object are read along one transport of it**, at the levels `a` and
`l` from `n A B` on and at each point `t` other than zero, by a reading of the given kind. -/
structure HasFamilyReads (n : C → C → ℕ)
    (reads : ∀ A B : C, ℕ → ℕ → k → (F.obj (A ⊗ B) → F.obj A ⊗[k] F.obj B) → Prop) : Prop where
  /-- One transport reads all pairs. -/
  exists_transport (A B₀ : C) (a l : ℕ) (t : k) : t ≠ 0 → n A B₀ ≤ a → n A B₀ ≤ l →
    ∃ T : FactorTransport.{z, w} k (F.obj A) (∀ m,
        Ext.{w} ((Φ.pull (U.terminal.from (space a (l + a)))).obj U.O) (obj A a (l + a)) m),
      ∀ B, n A B ≤ a → n A B ≤ l →
        ∃ r, IsPairReading bottom h he hn ha (B := B) T r ∧ reads A B a l t r

variable {bottom h he hn ha}

/-- The levels of readings can be enlarged. -/
theorem HasFamilyReads.mono {n n' : C → C → ℕ}
    {reads : ∀ A B : C, ℕ → ℕ → k → (F.obj (A ⊗ B) → F.obj A ⊗[k] F.obj B) → Prop}
    (H : HasFamilyReads bottom h he hn ha n reads) (hle : ∀ A B, n A B ≤ n' A B) :
    HasFamilyReads bottom h he hn ha n' reads :=
  ⟨fun A B₀ a l t ht h₁ h₂ => (H.exists_transport A B₀ a l t ht ((hle _ _).trans h₁)
    ((hle _ _).trans h₂)).imp fun _ hT B h₁ h₂ => hT B ((hle _ _).trans h₁) ((hle _ _).trans h₂)⟩

end SatakePackage.SatakeTheory

end
