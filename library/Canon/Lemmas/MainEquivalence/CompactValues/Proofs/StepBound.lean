import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.ChartBounds

/-!
# Steps of truncations are bounded below

Let `U ≤ U'` be open parts of the square root gerbe of a line, and let the half-twisted crystals
that vanish on them be the upper halves of two t-structures.  The step between the two lower
truncations of a crystal vanishes on `U`.  Its homology on the charts in `U'` is zero as soon as
that of what the first truncation splits off is zero on charts that reach the rational points of
`U'` outside `U`.  For a quasi-compact part `U'` finitely many charts suffice, and the step is left
exact up to a shift.

## Main results

* `SatakeTheory.MainEquivalence.isZero_chartHomology_step`: the homology of a step.
* `SatakeTheory.MainEquivalence.exists_forall_isZero_step`: one step is left exact up to a shift.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {L : StackLine X} {U U' : ObjectProperty (squareRootGerbe L).obj}
  (hU : (squareRootGerbe L).IsOpenPart U)
  {t τ τ' : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
  (hτ : ∀ n F, τ.ge n F ↔ ZeroOver {a | U a} ((ofHalfTwisted L).obj F))
  (hX : ∀ (x : (squareRootGerbe L).obj) (p : PrimeSpectrum ((squareRootGerbe L).p.obj x)),
    ∃ (t b : (squareRootGerbe L).obj) (m : x ⟶ b) (_ : t ⟶ b),
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) ∧
          Algebra.Smooth k ((squareRootGerbe L).p.obj t) ∧
            (squareRootGerbe L).HasInfinitesimalLifting t)
  (hp : ∀ a b : Chart (squareRootGerbe L), HaveSmoothCoproduct a.1 b.1)
  (hU' : (squareRootGerbe L).IsOpenPart U') (hle : U ≤ U')
  (hτ' : ∀ n F, τ'.ge n F ↔ ZeroOver {a | U' a} ((ofHalfTwisted L).obj F))

include hU hτ hX hp hU' hle hτ'

/-- **The homology of the step between two truncations** is zero if that of what the first one
splits off is zero on charts that reach the new rational points. -/
theorem isZero_chartHomology_step {𝒞 : Set (Chart (squareRootGerbe L))} (h : ∀ c ∈ 𝒞, U' c.1)
    (h𝒞 : ∀ x, Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj x)) → U' x → ¬ U x →
      ∃ c ∈ 𝒞, Nonempty (c.1 ⟶ x))
    {R Q : StableHomotopy (isStableCategory_halfTwisted L)} {j : ℤ}
    (hR : ∀ c ∈ 𝒞, IsZero ((stepHomology τ c).obj (R⟦j⟧))) (hQ : τ.ge 0 Q)
    {s : (τ.truncLE 0).obj R ⟶ (τ'.truncLE 0).obj R} {g : (τ'.truncLE 0).obj R ⟶ Q}
    {δ : Q ⟶ ((τ.truncLE 0).obj R)⟦(1 : ℤ)⟧} (hT : Triangle.mk s g δ ∈ distTriang _)
    {w : Chart (squareRootGerbe L)} (hw : U' w.1) :
    IsZero ((ofHalfTwisted L ⋙ chartHomology w).obj (Q⟦j⟧)) := by
  have h₀ (n : ℤ) : τ.ge n = τ.ge 0 := by
    ext F
    exact (hτ n F).trans (hτ 0 F).symm
  have h₀' (n : ℤ) : τ'.ge n = τ'.ge 0 := by
    ext F
    exact (hτ' n F).trans (hτ' 0 F).symm
  have hQj : τ.ge 0 (Q⟦j⟧) :=
    have := isTriangulated_ge_zero h₀
    (τ.ge 0).le_shift j _ hQ
  refine isZero_chartHomology_of_forall_mem hX hp hU hU' h𝒞 ((hτ 0 _).1 hQj) (fun c hc => ?_) hw
  obtain ⟨i⟩ := nonempty_step_iso h₀
    (fun F hF => (hτ 0 F).2 fun y hy => (hτ' 0 F).1 hF y (hle _ hy)) h₀'
    (ofHalfTwisted L ⋙ chartHomology c)
    (fun F hF => isZero_chartHomology_of_zeroOver hU' ((hτ' 0 F).1 hF) (h c hc)) hQ hT j
  exact (hR c hc).of_iso i

/-- **One step is left exact up to a shift**, on all charts of a quasi-compact part. -/
theorem exists_forall_isZero_step (hU'' : (squareRootGerbe L).IsQuasiCompactPart U')
    (ht : IsReadOn t fun w => ofHalfTwisted L ⋙ chartHomology w)
    (hw : ∀ x w : (squareRootGerbe L).obj, Algebra.Smooth k ((squareRootGerbe L).p.obj w) →
      (squareRootGerbe L).HasInfinitesimalLifting w →
      ∃ (b : (squareRootGerbe L).obj) (m : x ⟶ b) (n : w ⟶ b),
        ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          ∀ {y : (squareRootGerbe L).obj} (f : x ⟶ y) (g : w ⟶ y),
            ∃! s : b ⟶ y, m ≫ s = f ∧ n ≫ s = g) :
    ∃ n : ℤ, ∀ b F Q, t.ge b F → τ.ge 0 Q →
      (∃ (s : (τ.truncLE 0).obj F ⟶ (τ'.truncLE 0).obj F) (g : _ ⟶ Q) (δ : _),
        Triangle.mk s g δ ∈ distTriang _) →
      ∀ w : Chart (squareRootGerbe L), U' w.1 → ∀ j < b - n,
        IsZero ((ofHalfTwisted L ⋙ chartHomology w).obj (Q⟦j⟧)) := by
  obtain ⟨m, a, ha, ha'⟩ := hU''
  let c (i : Fin m) : Chart (squareRootGerbe L) := ⟨a i, (ha i).1, (ha i).2.1⟩
  choose r hr using fun i => exists_forall_isZero_stepHomology hU hτ ht (c i) fun x =>
    hw x (a i) (ha i).1 (ha i).2.1
  refine ⟨(Finset.univ.sup r : ℕ), fun b F Q hF hQ ⟨s, g, δ, hT⟩ w hw j hj =>
    isZero_chartHomology_step hU hτ hX hp hU' hle hτ' (𝒞 := Set.range c) ?_ (fun x hx hx' _ => ?_)
      ?_ hQ hT hw⟩
  · rintro _ ⟨i, rfl⟩
    exact (ha i).2.2
  · obtain ⟨i, hi⟩ := ha' x hx hx'
    exact ⟨c i, ⟨i, rfl⟩, hi⟩
  · rintro _ ⟨i, rfl⟩
    have := Finset.le_sup (f := r) (Finset.mem_univ i)
    exact hr i b F hF j (by lia)

end SatakeTheory.MainEquivalence

end
