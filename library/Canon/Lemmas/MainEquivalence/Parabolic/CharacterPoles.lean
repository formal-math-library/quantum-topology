import Canon.Lemmas.MainEquivalence.Parabolic.OrderDifferences
import Canon.Lemmas.MainEquivalence.Parabolic.PointOrders

/-!
# Degrees of modifications along characters

Let a torsor and a modification along a tuple of points be given over an algebraically closed field.
If a character of the element by which sections of the two differ has poles of order at most `a i`
at the points, the degree of the character rises by at most the sum of the `a i`. If it rises by
this sum, the order of each pole is the largest possible.

## Main results

* `MainEquivalence.le_and_notMem_of_hasFibreDegree`: the bound, and the case of equality.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsSpectral ClassicalLanglands LanglandsStatement
  LanglandsTheory.BunPicard SatakeTheory.Tori PositiveGradedBialgebra

namespace MainEquivalence

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

/-- Sums of integers over finitely many points that are bounded at each point. -/
theorem finsum_le_and_eq {Y I : Type*} [Fintype I] [DecidableEq Y] {p : I → Y} {a : I → ℤ}
    {μ : Y → ℤ} (hμ : ∀ y, (∀ i, p i ≠ y) → μ y = 0)
    (hle : ∀ i, μ (p i) ≤ ∑ i' with p i' = p i, a i') : ∑ᶠ y, μ y ≤ ∑ i, a i ∧
      (∑ᶠ y, μ y = ∑ i, a i → ∀ i, μ (p i) = ∑ i' with p i' = p i, a i') := by
  have hU : ∑ᶠ y, μ y = ∑ y ∈ Finset.univ.image p, μ y :=
    finsum_eq_sum_of_support_subset μ fun y hy ↦ by
      by_contra h
      exact hy (hμ y fun i hi ↦ h (Finset.mem_coe.2
        (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)))
  have ha : ∑ i, a i = ∑ y ∈ Finset.univ.image p, ∑ i with p i = y, a i :=
    (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      a).symm
  have hle' : ∀ y ∈ Finset.univ.image p, μ y ≤ ∑ i with p i = y, a i := by
    rintro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact hle i
  rw [hU, ha]
  exact ⟨Finset.sum_le_sum hle', fun h i ↦ (Finset.sum_eq_sum_iff_of_le hle').1 h _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- The degree of a family of lines over a field. -/
theorem hasLineDegree_of_hasFibreDegree {B : Scheme.{u}} {X : Over B} {K : Type u} [Field K]
    {b : Spec (.of K) ⟶ B} {L : (X ⊗ Over.mk b).left.Modules} {d : ℤ} (h : HasFibreDegree L d) :
    L.HasLineDegree (snd X (Over.mk b)).left d := by
  refine (h K b (𝟙 _)).of_iso ?_
  exact (Scheme.Modules.pullbackCongr (by simp)).app L ≪≫ (Scheme.Modules.pullbackId _).app L

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {K : Type u} [Field K] [IsAlgClosed K]
  [Algebra k K] {R : Type u} [CommRing R] [Algebra k R] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] K}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N}

/-- **The degree along a character** rises by at most the orders of the poles. If it rises by their
sum, the character is a unit at the points, up to equations of the points. -/
theorem le_and_notMem_of_hasFibreDegree (χ : AddMonoidAlgebra k ℤ →ₐc[k] H) {q q' : ℤ}
    (hP : HasFibreDegree (characterTorsor χ P).characterLine q)
    (hN : HasFibreDegree (characterTorsor χ N).characterLine q')
    {e : AffineRestriction N (discι (paramTuple x f))} {φ} (hφ : IsAffineModel off e φ)
    {B C : Type u} [CommRing B] [Algebra k B]
    [Algebra (discRing (paramTuple x f)) B] [IsScalarTower k (discRing (paramTuple x f)) B]
    [Module.FaithfullyFlat (discRing (paramTuple x f)) B]
    [CommRing C] [Algebra k C] {j : B →ₐ[k] C} (hj : Function.Injective j)
    {u : (discTorsor x P f).A →ₐ[discRing (paramTuple x f)] B}
    {v : e.torsor.A →ₐ[discRing (paramTuple x f)] B}
    {y y' : (puncturedTorsor x P f).A →ₐ[k] C}
    (hu : y.comp (discToPunctured x P f).toAlgHom = j.comp (u.restrictScalars k))
    (hv : y'.comp φ.toAlgHom = j.comp (v.restrictScalars k)) {m : Points k H C}
    (hm : (puncturedTorsor x P f).act y m = y') {t : I → discRing (paramTuple x f)}
    (ht : ∀ i, pointDiscIdeal (paramTuple x f) i = Ideal.span {t i})
    (hjt : ∀ i, IsUnit (j (algebraMap _ B (t i)))) {a : I → ℤ} {m₀ l₀ : I → ℕ}
    (ha : ∀ i, (m₀ i : ℤ) = a i + l₀ i) {z : B}
    (hz : j (algebraMap _ B (∏ i, t i ^ l₀ i) * z) =
      j (algebraMap _ B (∏ i, t i ^ m₀ i)) * pointHom m (χ (AddMonoidAlgebra.single 1 1))) :
    q' ≤ q + ∑ i, a i ∧ (q' = q + ∑ i, a i → ∀ (p : PrimeSpectrum B) (i : I),
      overDisc (paramTuple x f) B p = (tuplePoint (paramTuple x f) i).1 → z ∉ p.asIdeal) := by
  classical
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec χ
  let s := (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left
  have : IsSmoothProjectiveCurve s := isSmoothProjectiveCurve_snd_field
  have := nonempty_graphsComplement (paramTuple x f)
  obtain ⟨μ, -, hμ, hsum, hloc⟩ := exists_orderDifferences s
    (j := (graphsComplementι (paramTuple x f)).left)
    (isGenerator_lineComparison χ (restrictPullback x f P)) (isGenerator_lineComparison χ off)
    (hasLineDegree_of_hasFibreDegree (hasFibreDegree_characterLine (inducedMapOver
      (algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H))
      (MapOver.ofPullback P (X ◁ algHomEquivSpec f))) hP)) (hasLineDegree_of_hasFibreDegree hN)
  let pt (i : I) := (tuplePoint (paramTuple x f) i).1
  have hT (i : I) (p : PrimeSpectrum B) (hp : overDisc (paramTuple x f) B p = pt i) :
      μ (pt i) ≤ ∑ i' with pt i' = pt i, a i' ∧
        (μ (pt i) = ∑ i' with pt i' = pt i, a i' → z ∉ p.asIdeal) := by
    obtain ⟨W, hW, l, s, ϖ, b, c, hl, hs, hbc, hϖ, h⟩ :=
      hloc _ (tuplePoint (paramTuple x f) i).2
    obtain ⟨h₂, h₃⟩ := le_and_notMem_of_comap_eq χ hφ hj hu hv hm p hp hW hl hs hϖ h
      (F := Finset.univ.filter fun i' ↦ pt i' = pt i) (fun i' ↦ by simp [pt]) ⟨i, by simp⟩ ht hjt
      (m₀ := m₀) (l₀ := l₀) (z := z) hz
    have h₄ : ∑ i' with pt i' = pt i, a i' = ((∑ i' with pt i' = pt i, m₀ i' : ℕ) : ℤ) -
        ((∑ i' with pt i' = pt i, l₀ i' : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [ha]
        ring
    change (c : ℤ) = μ (pt i) + b at hbc
    exact ⟨by omega, fun h ↦ h₃ (by omega)⟩
  obtain ⟨hle, heq⟩ := finsum_le_and_eq (p := pt) (a := a) (μ := μ)
    (fun y hy ↦ hμ y ((Scheme.Opens.opensRange_ι (graphsComplementOpens (paramTuple x f))).ge
      ((mem_graphsComplementOpens_iff_tuplePoint _ y).2 hy))) fun i ↦ by
    obtain ⟨r, hr⟩ := exists_discι_eq_tuplePoint (paramTuple x f) i
    obtain ⟨p, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := discRing (paramTuple x f)) (B := B) r
    exact (hT i p hr).1
  rw [hsum]
  exact ⟨by omega, fun h p i hp ↦ (hT i p hp).2 (heq (by omega) i)⟩

end MainEquivalence
