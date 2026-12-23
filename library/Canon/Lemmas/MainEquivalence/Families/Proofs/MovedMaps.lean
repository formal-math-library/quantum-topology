import Canon.Lemmas.MainEquivalence.Families.Proofs.MovedIsomorphisms
import Canon.Lemmas.MainEquivalence.Families.Proofs.ThroughComparisons

/-!
# Moved morphisms

A morphism is moved to another one along a functor if the functor carries it there.  Composites with
moved isomorphisms are moved, and so are comparisons of readings that go through others.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsMovedMap`: one morphism is moved to another one.
* `SatakeTheory.MainEquivalence.IsMovedIso.isMovedMap_comp`: composites with moved isomorphisms.
* `SatakeTheory.MainEquivalence.Comparison.isMovedMap_through`: comparisons that go through others.
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

namespace SatakeTheory.MainEquivalence

section Moved

variable {S B B' E D D' P₁ P₂ : Type*} [Category* S] [Category* B] [Category* B'] [Category* E]
  [Category* D] [Category* D'] [Category* P₁] [Category* P₂]

/-- A morphism becomes another one along a functor. -/
def IsMovedMap (N : D ⥤ D') {x y : D} (f : x ⟶ y) {x' y' : D'} (f' : x' ⟶ y') : Prop :=
  N.map f ≍ f'

theorem IsMovedMap.congr {N : D ⥤ D'} {x y : D} {f g : x ⟶ y} {x' y' : D'} {f' g' : x' ⟶ y'}
    (h : IsMovedMap N f f') (e : f = g) (e' : f' = g') : IsMovedMap N g g' :=
  e ▸ e' ▸ h

variable {q₁ : P₁ ⥤ S} {q₂ : P₂ ⥤ S} {κ : B ⥤ S} {κ' : B' ⥤ S} {s : E ⥤ B} {s' : E ⥤ B'}
  {κs κs' : E ⥤ S} {hs₁ hs₂ : s ⋙ κ = κs} {hs₁' hs₂' : s' ⋙ κ' = κs'} {h : 𝟭 E ⋙ κs = κs'}
  {S₁ : BaseChange κ q₁ ⥤ D} {S₂ : BaseChange κ q₂ ⥤ D} {F : BaseChange κs q₂ ⥤ D}
  {S₁' : BaseChange κ' q₁ ⥤ D'} {S₂' : BaseChange κ' q₂ ⥤ D'} {F' : BaseChange κs' q₂ ⥤ D'}
  {e : E} {x₁ : P₁} {x₂ : P₂} {k₁ : q₁.obj x₁ = κs.obj e} {k₂ : q₂.obj x₂ = κs.obj e}
  {k₁' : q₁.obj x₁ = κs'.obj e} {k₂' : q₂.obj x₂ = κs'.obj e}
  {j₁ : q₁.obj x₁ = κ.obj (s.obj e)} {j₂ : q₂.obj x₂ = κ.obj (s.obj e)}
  {j₁' : q₁.obj x₁ = κ'.obj (s'.obj e)} {j₂' : q₂.obj x₂ = κ'.obj (s'.obj e)}
  {f : (moveBase q₁ s hs₁ ⋙ S₁).obj ⟨e, x₁, k₁⟩ ⟶ F.obj ⟨e, x₂, k₂⟩}
  {θ : F ≅ moveBase q₂ s hs₂ ⋙ S₂}
  {f' : (moveBase q₁ s' hs₁' ⋙ S₁').obj ⟨e, x₁, k₁'⟩ ⟶ F'.obj ⟨e, x₂, k₂'⟩}
  {θ' : F' ≅ moveBase q₂ s' hs₂' ⋙ S₂'} {N : D ⥤ D'}

/-- **Composites with moved isomorphisms** over moved bases. -/
theorem IsMovedIso.isMovedMap_comp (hθ : IsMovedIso (moveBase q₂ (𝟭 E) h) N θ θ')
    (hF : moveBase q₂ (𝟭 E) h ⋙ F ⋙ N = F')
    (h₁ : (moveBase q₁ s' hs₁' ⋙ S₁').obj ⟨e, x₁, k₁'⟩ =
      N.obj ((moveBase q₁ s hs₁ ⋙ S₁).obj ⟨e, x₁, k₁⟩))
    (h₂ : moveBase q₂ (𝟭 E) h ⋙ (moveBase q₂ s hs₂ ⋙ S₂) ⋙ N = moveBase q₂ s' hs₂' ⋙ S₂')
    (hf : IsMovedMap N f f') :
    IsMovedMap N
      (f ≫ θ.hom.app ⟨e, x₂, k₂⟩ : S₁.obj ⟨s.obj e, x₁, j₁⟩ ⟶ S₂.obj ⟨s.obj e, x₂, j₂⟩)
      (f' ≫ θ'.hom.app ⟨e, x₂, k₂'⟩ : S₁'.obj ⟨s'.obj e, x₁, j₁'⟩ ⟶
        S₂'.obj ⟨s'.obj e, x₂, j₂'⟩) :=
  (heq_of_eq (N.map_comp _ _)).trans (heq_comp h₁.symm (Functor.congr_obj hF ⟨e, x₂, k₂'⟩)
    (Functor.congr_obj h₂ ⟨e, x₂, k₂'⟩) hf (hθ ⟨e, x₂, k₂'⟩))

end Moved

section Through

variable {k : Type u} [CommRing k] {O E : Type (u + 1)} [Category.{0} O] [Category.{0} E]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ ℰ ℰ' : Type*} [Category* 𝒴₁] [Category* 𝒴₂] [Category* ℰ] [Category* ℰ'] {P₁ : 𝒴₁ ⥤ O}
  {P₂ : 𝒴₂ ⥤ O} {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ : 𝒴₁} {x₂ : 𝒴₂} {ρ : Operation π} (hρ : Z ρ)
  {T : E ⥤ RootTuple ρ}
  {N : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory ⥤ ℰ}
  {G₁ : BaseChange (T ⋙ RootTuple.operator ρ) P₁ ⥤ ℰ}
  {G₂ : BaseChange (T ⋙ RootTuple.operator ρ) P₂ ⥤ ℰ}
  (h₁ : moveBase P₁ T rfl ⋙ R₁.read ρ ⋙ N = G₁) (h₂ : moveBase P₂ T rfl ⋙ R₂.read ρ ⋙ N = G₂)

/-- **Comparisons that go through others** are moved if they are after another functor. -/
theorem Comparison.isMovedMap_through (c : Comparison R₁ R₂ Z x₁ x₂) (e : E) (k₁ k₂)
    {N' : ℰ ⥤ ℰ'} {K : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory ⥤ ℰ'}
    (hN : N ⋙ N' = K) {x' y' : ℰ'} {f' : x' ⟶ y'}
    (hf : K.map (c.app hρ (T.obj e) k₁ k₂) ≍ f') :
    IsMovedMap N' (c.through hρ h₁ h₂ e k₁ k₂) f' := by
  subst h₁ h₂ hN
  exact (heq_of_eq (congrArg N'.map ((Category.id_comp _).trans (Category.comp_id _)))).trans hf

end Through

end SatakeTheory.MainEquivalence
