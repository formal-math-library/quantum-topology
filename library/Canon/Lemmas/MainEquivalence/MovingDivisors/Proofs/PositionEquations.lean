import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedFunctions
import Canon.Lemmas.MainEquivalence.MovingDivisors.TriplePoints

/-!
# Equations for functions of the position of frames

Let `s` be a section of a line over a family `S` with finitely many zeros on the fibres, and let a
bundle `E` for `G` over an algebra over `S` be isomorphic, where `s` has no zeros, to the bundle
induced from a bundle `F` for `P`.  After which changes of the algebra a function on `G`, taken at
the position of frames, extends up to a power of `s`, is given by finitely many equations.

## Main result

* `MainEquivalence.SectionOfLine.HasDegree.exists_finset_positionFunction`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X P G : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj P] [IsAffineHom P.hom]
  [GrpObj G] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {A₀ S A : CommAlgCat.{u} k} {F : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A))} {s : SectionOfLine ℓ}
  {j : P ⟶ G} [IsMonHom j]
  {θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op) (E.pullback (s.partMap f))
    (inducedAlong j F)} {m : ℕ} (hs : s.HasDegree m)

include hs

/-- **Whether a function of the position extends** is given by finitely many equations. -/
theorem SectionOfLine.HasDegree.exists_finset_positionFunction (n : ℕ) (c : G ⟶ lineMonoid k) :
    ∃ t : Finset A, ∀ {A' : CommAlgCat.{u} k} {φ : A ⟶ A'} {f' : S ⟶ A'} (_ : f ≫ φ = f')
      {E' : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A'))}
      (e : MapOver (X ◁ (algSpec (.of k)).map φ.op) E' E)
      {θ' : MapOver (s.partMap f' ≫ X ◁ (algSpec (.of k)).map (g ≫ f').op)
        (E'.pullback (s.partMap f')) (inducedAlong j F)}
      (_ : ∀ {W : Over (Spec (CommRingCat.of k))} {x : W ⟶ E'.tot} {y : W ⟶ F.tot} {δ : W ⟶ G},
        IsFramePosition θ' x y δ → IsFramePosition θ (x ≫ e.hom) y δ),
      (∃ h, IsPositionFunction θ' n c h) ↔ ∀ a ∈ t, φ a = 0 := by
  have := s.mono_partMap f
  let T := tripleFrames F ℓ g f E
  have h₀ := (T.pullbackFst_proj (s.partMap f)).symm
  obtain ⟨u, hu⟩ := exists_triple_units h₀
  obtain ⟨δ, hδ⟩ := exists_triple_position θ h₀
  have : IsAffine (lineUnits k).left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine (P ⊗ lineUnits k).left :=
    inferInstanceAs (IsAffine (Limits.pullback P.hom (lineUnits k).hom))
  have : IsAffineHom (G ⊗ (P ⊗ lineUnits k)).hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.fst G.hom (P ⊗ lineUnits k).hom ≫ G.hom))
  refine (hs.exists_finset_extends f T ((u ≫ lineUnitsInclusion k) ^ n * δ ≫ c)).imp
    fun t ht A' φ f' hf E' e θ' hθ => Iff.trans ?_ (ht φ)
  let p := tripleMap (F := F) (ℓ := ℓ) (g := g) e hf
  have key {W : Over (Spec (CommRingCat.of k))} {x : W ⟶ (tripleFrames F ℓ g f' E').tot}
      {y : W ⟶ (T.pullback (s.partMap f)).tot} (h : x ≫ p.hom = y ≫ T.pullbackFst _)
      {u' : W ⟶ lineUnits k} {δ' : W ⟶ G}
      (hu' : x ≫ tripleLine F ℓ g f' E' ≫ s.toFun = u' ≫ lineUnitsInclusion k)
      (hδ' : IsFramePosition θ' (x ≫ tripleFst F ℓ g f' E') (x ≫ tripleSnd F ℓ g f' E') δ') :
      (u' ≫ lineUnitsInclusion k) ^ n * δ' ≫ c = y ≫ ((u ≫ lineUnitsInclusion k) ^ n * δ ≫ c) := by
    have h₁ := hθ hδ'
    rw [Category.assoc, ← tripleMap_fst e hf, ← tripleMap_snd e hf, reassoc_of% h,
      reassoc_of% h] at h₁
    rw [h₁.unique (hδ.comp y), ← hu', ← tripleMap_line_assoc e hf, reassoc_of% h, hu,
      MonObj.comp_mul, MonObj.comp_pow, Category.assoc]
  constructor
  · rintro ⟨h, hh⟩
    let i := p.isPullback.lift (T.pullbackFst (X ◁ (algSpec (.of k)).map φ.op)) _
      (T.pullbackFst_proj _)
    refine ⟨i ≫ h, fun {W} x y hxy => ?_⟩
    have hx : (x ≫ i) ≫ p.hom = y ≫ T.pullbackFst (s.partMap f) := by
      rw [Category.assoc, ← hxy]
      exact congrArg (x ≫ ·) (IsPullback.lift_fst ..)
    have hu' : (x ≫ i) ≫ tripleLine F ℓ g f' E' ≫ s.toFun = (y ≫ u) ≫ lineUnitsInclusion k := by
      rw [← tripleMap_line_assoc e hf, ← Category.assoc (x ≫ i), hx, Category.assoc, hu,
        Category.assoc]
    obtain ⟨a, ha⟩ := exists_triple_part hu'
    obtain ⟨δ', hδ'⟩ := exists_triple_position θ' ha
    exact (Category.assoc _ _ _).symm.trans ((hh hu' hδ').trans (key hx hu' hδ'))
  · rintro ⟨h', hh'⟩
    let i := (T.isPullback_pullbackFst (X ◁ (algSpec (.of k)).map φ.op)).lift p.hom _
      p.isPullback.w
    refine ⟨i ≫ h', fun {W x u' δ'} hu' hδ' => ?_⟩
    obtain ⟨a, ha⟩ := exists_triple_part (t := x ≫ p.hom) (u := u') (by
      rw [Category.assoc, tripleMap_line_assoc, hu'])
    let y := (T.isPullback_pullbackFst (s.partMap f)).lift (x ≫ p.hom) a ha.symm
    have hy : x ≫ p.hom = y ≫ T.pullbackFst _ := (IsPullback.lift_fst ..).symm
    rw [key hy hu' hδ', ← hh' (x ≫ i) y, Category.assoc]
    rw [Category.assoc, ← hy]
    exact congrArg (x ≫ ·) (IsPullback.lift_fst ..)

end MainEquivalence

end
