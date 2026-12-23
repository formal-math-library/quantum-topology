import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PositionFunctions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.StableZeros
import Canon.Lemmas.MainEquivalence.Zeros.ProperImages

/-!
# Degenerate points

The entries of finitely many representations at the position of frames may extend, up to powers of
the section.  The points of the base over which the first row of one of them has a common zero are
the zeros of finitely many functions, and they are compatible with changes of the base.

## Main results

* `MainEquivalence.SectionOfLine.HasDegree.isDegeneratePoint_comap`: changes of the base.
* `MainEquivalence.SectionOfLine.HasDegree.exists_finset_isDegeneratePoint`: their equations.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

section Functions

variable {k : Type u} [CommRing k] {Z Z' : Over (Spec (CommRingCat.of k))} {I : Type*}

/-- Common zeros of inverse images of functions. -/
theorem commonZeros_comp (a : Z' ⟶ Z) (h : I → (Z ⟶ lineMonoid k)) :
    commonZeros (fun q => a ≫ h q) = a.left ⁻¹' commonZeros h := by
  ext t
  refine forall_congr' fun q => not_congr ?_
  rw [coordinateOfMap_comp, ← Scheme.preimage_basicOpen_top]
  rfl

theorem isClosed_commonZeros (h : I → (Z ⟶ lineMonoid k)) : IsClosed (commonZeros h) := by
  have e : commonZeros h = ⋂ q, (Z.left.basicOpen (coordinateOfMap (h q)) : Set Z.left)ᶜ := by
    ext t
    simp [commonZeros]
  rw [e]
  exact isClosed_iInter fun q => (Z.left.basicOpen _).2.isClosed_compl

theorem isConstructible_commonZeros [Finite I] (h : I → (Z ⟶ lineMonoid k)) :
    Topology.IsConstructible (commonZeros h) := by
  have e : commonZeros h = ⋂ q, (Z.left.basicOpen (coordinateOfMap (h q)) : Set Z.left)ᶜ := by
    ext t
    simp [commonZeros]
  rw [e]
  exact .iInter fun q => ((isRetrocompact_basicOpen _).isConstructible
    (Z.left.basicOpen _).2).compl

end Functions

section Position

variable {k : Type u} [CommRing k] {X P G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj G]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {A₀ S A A' : CommAlgCat.{u} k} {F : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A))} {s : SectionOfLine ℓ}
  {j : P ⟶ G} [IsMonHom j]
  {θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op) (E.pullback (s.partMap f))
    (inducedAlong j F)} {φ : A ⟶ A'} {f' : S ⟶ A'} (hf : f ≫ φ = f')
  {E' : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A'))}
  (e : MapOver (X ◁ (algSpec (.of k)).map φ.op) E' E)
  {θ' : MapOver (s.partMap f' ≫ X ◁ (algSpec (.of k)).map (g ≫ f').op)
    (E'.pullback (s.partMap f')) (inducedAlong j F)}

/-- Functions of the position, after a change of the base. -/
theorem IsPositionFunction.comp_tripleMap (he : ∀ {W : Over (Spec (CommRingCat.of k))}
    {x : W ⟶ E'.tot} {y : W ⟶ F.tot} {δ : W ⟶ G},
      IsFramePosition θ' x y δ → IsFramePosition θ (x ≫ e.hom) y δ) {n : ℕ} {c : G ⟶ lineMonoid k}
    {h : (tripleFrames F ℓ g f E).tot ⟶ lineMonoid k} (hh : IsPositionFunction θ n c h) :
    IsPositionFunction θ' n c ((tripleMap e hf).hom ≫ h) := by
  intro W t u δ hu hδ
  rw [← Category.assoc]
  refine hh (t := t ≫ (tripleMap e hf).hom) ?_ ?_
  · rw [Category.assoc, tripleMap_line_assoc]
    exact hu
  · rw [Category.assoc, Category.assoc, tripleMap_fst, tripleMap_snd, ← Category.assoc]
    exact he hδ

end Position

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A₀ S A A' : CommAlgCat.{u} k}
  {F : SchemeTorsor P.borelGroup (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A))}
  {s : SectionOfLine ℓ}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op)
    (E.pullback (s.partMap f)) (inducedAlong P.borelInclusion F)}
  {r : ℕ} {d : Fin r → ℕ} {C : ∀ i, Fin (d i + 1) → Fin (d i + 1) → H} {n : Fin r → ℕ}
  {m : ℕ} (hs : s.HasDegree m)

include hs

/-- The degenerate points are the images of common zeros. -/
theorem SectionOfLine.HasDegree.isDegeneratePoint_iff
    {h : ∀ i, Fin (d i + 1) → ((tripleFrames F ℓ g f E).tot ⟶ lineMonoid k)}
    (hh : ∀ i q, IsPositionFunction θ (n i) (lineMonoidEquiv.symm (C i 0 q)) (h i q))
    (x : PrimeSpectrum A) : IsDegeneratePoint C n θ x ↔
      ∃ i, ∃ t ∈ commonZeros (h i), ((tripleFrames F ℓ g f E).proj ≫ snd X _).left t = x := by
  refine exists_congr fun i => exists_congr fun t => and_congr_left' ⟨fun h' q => h' q _ (hh i q),
    fun h' q h₁ hh₁ => ?_⟩
  rw [hs.positionFunction_unique hh₁ (hh i q)]
  exact h' q

/-- **Degenerate points after a change of the base.** -/
theorem SectionOfLine.HasDegree.isDegeneratePoint_comap (hθ : HasPositionFunctions C n θ)
    {φ : A ⟶ A'} {f' : S ⟶ A'} (hf : f ≫ φ = f')
    {E' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A'))}
    (e : MapOver (X ◁ (algSpec (.of k)).map φ.op) E' E)
    {θ' : MapOver (s.partMap f' ≫ X ◁ (algSpec (.of k)).map (g ≫ f').op)
      (E'.pullback (s.partMap f')) (inducedAlong P.borelInclusion F)}
    (he : ∀ {W : Over (Spec (CommRingCat.of k))} {x : W ⟶ E'.tot} {y : W ⟶ F.tot}
      {δ : W ⟶ hopfGroup k H}, IsFramePosition θ' x y δ → IsFramePosition θ (x ≫ e.hom) y δ)
    (x : PrimeSpectrum A') : IsDegeneratePoint C n θ' x ↔
      IsDegeneratePoint C n θ (x.comap φ.hom.toRingHom) := by
  choose h hh using fun i => hθ i 0
  have hp := ((tripleMap (F := F) (ℓ := ℓ) (g := g) e hf).isPullback.map
    (Over.forget _)).paste_vert (isPullback_whiskerLeft_left X ((algSpec (.of k)).map φ.op))
  rw [hs.isDegeneratePoint_iff hh,
    hs.isDegeneratePoint_iff fun i q => IsPositionFunction.comp_tripleMap hf e he (hh i q)]
  refine exists_congr fun i => ?_
  rw [commonZeros_comp]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ht, congrArg (fun a : (tripleFrames F ℓ g f' E').tot.left ⟶ _ => a t) hp.w⟩
  · rintro ⟨t, ht, htx⟩
    obtain ⟨t', ht', hx⟩ := Scheme.exists_preimage_of_isPullback hp t x htx
    exact ⟨t', show _ ∈ commonZeros (h i) from ht' ▸ ht, hx⟩

/-- **The degenerate points are the zeros of finitely many functions.** -/
theorem SectionOfLine.HasDegree.exists_finset_isDegeneratePoint {c : Contraction P.borelGroup}
    (hC : IsCellSystem P C n c) (hθ : HasPositionFunctions C n θ) :
    ∃ t : Finset A, ∀ x, IsDegeneratePoint C n θ x ↔ ∀ a ∈ t, a ∈ x.asIdeal := by
  choose h hh using fun i => hθ i 0
  have : IsAffineHom (lineUnits k).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsAffineHom (P.borelGroup ⊗ lineUnits k).hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.fst P.borelGroup.hom (lineUnits k).hom ≫ P.borelGroup.hom))
  have : IsAffineHom (hopfGroup k H ⊗ (P.borelGroup ⊗ lineUnits k)).hom := inferInstanceAs
    (IsAffineHom (Limits.pullback.fst (hopfGroup k H).hom (P.borelGroup ⊗ lineUnits k).hom ≫
      (hopfGroup k H).hom))
  obtain ⟨t, ht⟩ := exists_finset_image_eq_zeroLocus (tripleFrames F ℓ g f E)
    (Z := ⋃ i, commonZeros (h i)) (isClosed_iUnion_of_finite fun i => isClosed_commonZeros _)
    (.iUnion fun i => isConstructible_commonZeros _) (by
      rw [Set.preimage_iUnion, Set.preimage_iUnion]
      exact Set.iUnion_congr fun i => hs.act_preimage_commonZeros (hC.isComatrix i)
        (hC.mem_borel i) (hh i))
  refine ⟨t, fun x => ?_⟩
  rw [hs.isDegeneratePoint_iff hh]
  have hx : x ∈ PrimeSpectrum.zeroLocus (t : Set A) ↔ ∀ a ∈ t, a ∈ x.asIdeal := Iff.rfl
  rw [← hx, ← ht]
  constructor
  · rintro ⟨i, t, ht, hx⟩
    exact ⟨t, Set.mem_iUnion_of_mem i ht, hx⟩
  · rintro ⟨t, ht, hx⟩
    obtain ⟨i, ht⟩ := Set.mem_iUnion.1 ht
    exact ⟨i, t, ht, hx⟩

end MainEquivalence
