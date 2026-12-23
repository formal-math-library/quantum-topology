/-
The second map of the surgery triangle with absolute signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.ClassComplexes
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.SecondMap

/-!
# The surgery triangle with absolute signs

A character of classes that is a product of signs of the ends on the discs of two families changes
their complex by an isomorphism, and a character that is trivial on discs and triangles changes no
map.  So in a model of the surgery triangle for twisted absolute signs the second map for the
absolute signs themselves is bijective on homology where the first complex is exact, if the twist is
such a character.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsSurgeryModel.exists_bijective_absolute`: the second map.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Degeneration (Cls)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal Manifold

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Signs of the basis vectors keep a complex exact. -/
theorem exact_matrixMap_of_signs {G : Type*} [Finite G] (e : G → ℤˣ) {a a' : G → G → ℤ}
    (h : ∀ x y, a' x y = e x * e y * a x y) (ha : Function.Exact (matrixMap a) (matrixMap a)) :
    Function.Exact (matrixMap a') (matrixMap a') := by
  have key (s : G →₀ ℤ) : matrixMap a' s = signChange e (matrixMap a (signChange e s)) := by
    refine Finsupp.ext fun y => ?_
    rw [signChange_apply, matrixMap_apply, matrixMap_apply, mul_finsum]
    refine finsum_congr fun x => ?_
    rw [signChange_apply, h]
    ring
  intro s
  rw [key]
  constructor
  · intro h0
    obtain ⟨t, ht⟩ := (ha (signChange e s)).1 (by
      rw [← signChange_signChange (ε := e) (matrixMap a _), h0, map_zero])
    exact ⟨signChange e t, by rw [key, signChange_signChange, ht, signChange_signChange]⟩
  · rintro ⟨t, rfl⟩
    rw [key, signChange_signChange, (ha _).2 ⟨_, rfl⟩, map_zero]

section Twist

variable {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k} {i j l : Fin N}
  {χ : ClassCharacter D.Surface D.d}

/-- The twisted number of discs between generators whose discs have one sign. -/
theorem SignRule.twist_discs {P : D.PathOn} {x y : D.Generator i j} {u : ℤˣ}
    (h : ∀ φ : Cls (D.curve i) (D.curve j) x y, χ.disc φ = u) :
    (σ.twist χ).discs m P x y = u * σ.discs m P x y := by
  unfold SignRule.discs SignRule.discCount FloerTheory.SignedRectangles.levelCount
  rw [mul_finsum]
  exact finsum_congr fun t => congrArg (fun s : ℤˣ => (s : ℤ) * σ.disc t.1) (h _)

/-- The twisted number of triangles with trivial signs. -/
theorem SignRule.twist_triangles {K : D.FamilyOn} {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l}
    (h : ∀ ψ : D.TriClass x y v, χ.triangle (x := x) (y := y) (v := v) ψ = 1) :
    (σ.twist χ).triangles m K x y v = σ.triangles m K x y v :=
  finsum_congr fun t =>
    (congrArg (fun s : ℤˣ => (s : ℤ) * σ.triangle t.1) (h _)).trans (one_mul _)

end Twist

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {M : MultiDiagram 4} {m : Fin M.k} {Δ : MultiAnalyticData M}
  {J : Fin 4 → Fin 4 → M.PathOn} {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}
  {e : ℕ} {c : Fin e → Circle → M.Surface} {Q K : Set M.Surface} {circ : M.Surface → Fin M.d}
  {lo hi : M.Surface → ℝ} {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface} {O : Set M.PathOn}
  {χ : ClassCharacter M.Surface M.d}

/-- **The second map of the surgery triangle with absolute signs** is bijective on homology where
the first complex is exact. -/
theorem SignRule.IsSurgeryModel.exists_bijective_absolute
    (H : ((absoluteRule M.Surface M.d).twist χ).IsSurgeryModel m Δ J θ θ' g)
    (T : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g) (hk : M.k = 1) (hM : M.IsAdmissible)
    {u : M.Generator 0 1 → ℤˣ}
    (h₁ : ∀ x y, ∀ φ : Cls (M.curve 0) (M.curve 1) x y, χ.disc φ = u x * u y)
    (h₂ : ∀ x y, ∀ φ : Cls (M.curve 0) (M.curve 2) x y, χ.disc φ = 1)
    (h₃ : ∀ x y, ∀ φ : Cls (M.curve 0) (M.curve 3) x y, χ.disc φ = 1)
    (h : ∀ (x : M.Generator 0 2) (v : M.Generator 0 3) (ψ : M.TriClass x θ' v),
      χ.triangle (x := x) (y := θ') (v := v) ψ = 1)
    {S₁ : Set (M.Generator 0 1)} {S₂ : Set (M.Generator 0 2)} {S₃ : Set (M.Generator 0 3)}
    (h₁₂ : ∀ x v, Nonempty (M.TriClass x θ v) → (x ∈ S₁ ↔ v ∈ S₂))
    (h₂₃ : ∀ v y, Nonempty (M.TriClass v θ' y) → (v ∈ S₂ ↔ y ∈ S₃))
    (hS₁ : IsClassClosed (M.pair 0 1 (by decide)) S₁)
    (hS₂ : IsClassClosed (M.pair 0 2 (by decide)) S₂)
    (hS₃ : IsClassClosed (M.pair 0 3 (by decide)) S₃)
    (h0 : Function.Exact ((absoluteRule M.Surface M.d).differential m (J 0 1) S₁)
      ((absoluteRule M.Surface M.d).differential m (J 0 1) S₁)) :
    ∃ K, Δ.IsRegularFamily 3 J 0 2 3 K ∧
      let σ := absoluteRule M.Surface M.d
      let f := matrixMap fun (v : S₂) (y : S₃) => σ.triangles m K v.1 θ' y.1
      (∀ b, σ.differential m (J 0 2) S₂ b = 0 →
        f b ∈ LinearMap.range (σ.differential m (J 0 3) S₃) →
          b ∈ LinearMap.range (σ.differential m (J 0 2) S₂)) ∧
      ∀ c, σ.differential m (J 0 3) S₃ c = 0 →
        ∃ b, σ.differential m (J 0 2) S₂ b = 0 ∧ f b = c := by
  have : Finite (M.Generator 0 1) := (M.pair 0 1 (by decide)).finite_generator
  obtain ⟨K, hK, key⟩ := H.exists_bijective T hk hM h₁₂ h₂₃ hS₁ hS₂ hS₃
    (exact_matrixMap_of_signs (fun x => u x.1) (fun x y => by
      rw [SignRule.twist_discs (h₁ x.1 y.1), Units.val_mul]) h0)
  refine ⟨K, hK, ?_⟩
  have e₂ : ((absoluteRule M.Surface M.d).twist χ).differential m (J 0 2) S₂ =
      (absoluteRule M.Surface M.d).differential m (J 0 2) S₂ :=
    congrArg matrixMap (funext fun x => funext fun y => by
      rw [SignRule.twist_discs (h₂ x.1 y.1), Units.val_one, one_mul])
  have e₃ : ((absoluteRule M.Surface M.d).twist χ).differential m (J 0 3) S₃ =
      (absoluteRule M.Surface M.d).differential m (J 0 3) S₃ :=
    congrArg matrixMap (funext fun x => funext fun y => by
      rw [SignRule.twist_discs (h₃ x.1 y.1), Units.val_one, one_mul])
  simp only [e₂, e₃, SignRule.twist_triangles (h _ _)] at key
  exact key

end RefinedNotions.SignedNaturality
