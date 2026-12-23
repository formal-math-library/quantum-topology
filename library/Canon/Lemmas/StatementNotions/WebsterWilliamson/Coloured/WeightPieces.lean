import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.TwistedWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightedCohomology
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The pieces of the cohomology theories of one weight

The piece `p` of the theory that consists of the parts of weight `p` of the cohomology in the
degrees `p - l` is the part of weight `p` of the hypercohomology of the constant sheaf in the degree
`p - l`.

## Main results

* `WebsterWilliamson.QuotientStack.ChernClasses.nonempty_weightCohomology_equiv_piece`: the pieces.
-/

open CategoryTheory TensorProduct

universe w

noncomputable section

namespace WebsterWilliamson

section LinearAlgebra

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {φ : Module.End K V} {ψ : Module.End K W} {A : Set K}

/-- The generalised eigenspaces of the restriction of an endomorphism to a direct summand. -/
def eigenvaluePartEquivComap {i : V →ₗ[K] W} {r : W →ₗ[K] V} (hir : r ∘ₗ i = .id)
    (hi : ∀ x, i (φ x) = ψ (i x)) (hr : ∀ x, r (ψ x) = φ (r x)) :
    eigenvaluePart φ A ≃ₗ[K] (LinearMap.range i).comap (eigenvaluePart ψ A).subtype where
  toFun x := ⟨⟨i x, apply_mem_eigenvaluePart hi x.2⟩, x, rfl⟩
  map_add' x y := Subtype.ext (Subtype.ext (map_add i x.1 y.1))
  map_smul' a x := Subtype.ext (Subtype.ext (map_smul i a x.1))
  invFun y := ⟨r y.1, apply_mem_eigenvaluePart hr y.1.2⟩
  left_inv x := Subtype.ext congr($hir x.1)
  right_inv y := by
    obtain ⟨x, hx⟩ := y.2
    refine Subtype.ext (Subtype.ext ?_)
    exact .trans (congr(i (r $hx)).symm.trans congr(i ($hir x))) hx

theorem baseChange_range {L : Type*} [CommRing L] [Algebra K L] (f : V →ₗ[K] W) :
    (LinearMap.range f).baseChange L = LinearMap.range (f.baseChange L) := by
  have : f.baseChange L =
      (LinearMap.range f).subtype.baseChange L ∘ₗ f.rangeRestrict.baseChange L := by
    rw [← LinearMap.baseChange_comp]
    rfl
  rw [this, LinearMap.range_comp_of_range_eq_top]
  · rfl
  · exact LinearMap.range_eq_top.2 (LinearMap.lTensor_surjective L f.surjective_rangeRestrict)

end LinearAlgebra

section Degrees

open DirectSum

variable {R : Type*} [CommRing R] {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
  {g : ℕ → ℤ}

theorem range_lof (hg : g.Injective) (n : ℕ) :
    LinearMap.range (lof R ℕ E n) = degreePart R E g (g n) := by
  refine le_antisymm ?_ fun x hx ↦ ⟨x n, DFinsupp.ext fun m ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩ m hm
    exact of_eq_of_ne _ _ _ fun h ↦ hm (h ▸ rfl)
  · obtain rfl | h := eq_or_ne m n
    · exact of_eq_same ..
    · exact (of_eq_of_ne _ _ _ h).trans (hx m (hg.ne h)).symm

/-- The generalised eigenspaces of an endomorphism in one degree. -/
def eigenvaluePartEquivDegree (hg : g.Injective) (n : ℕ) (φ : ∀ n, Module.End R (E n)) (K : Type*)
    [CommRing K] [Algebra R K] (A : Set K) :
    eigenvaluePart ((φ n).baseChange K) A ≃ₗ[K] ((degreePart R E g (g n)).baseChange K).comap
      (eigenvaluePart ((lmap φ).baseChange K) A).subtype :=
  (eigenvaluePartEquivComap (i := (lof R ℕ E n).baseChange K)
    (r := (component R ℕ E n).baseChange K)
    (by rw [← LinearMap.baseChange_comp, component_comp_lof_same, LinearMap.baseChange_id])
    (fun x ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        ← LinearMap.baseChange_comp]
      exact congr(LinearMap.baseChange K $(LinearMap.ext fun x ↦ (lmap_lof φ n x).symm) x))
    fun x ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        ← LinearMap.baseChange_comp]
      rfl).trans (LinearEquiv.ofEq _ _ (by rw [← range_lof hg, baseChange_range]))

end Degrees

namespace QuotientStack.ChernClasses

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

variable (c : ChernClasses.{w} k F ℓ) (S : QuotientStack k) [S.IsAlgebraic]

variable (E) in
/-- The pieces of the part of weight zero are parts of the hypercohomology of the constant sheaf. -/
theorem nonempty_weightCohomology_equiv_weightPiece {b : ℤ} {ε : ℕ} (hε : ε ≤ 1) (n : ℕ) {a p : ℤ}
    (h : 2 * n + a = p) : Nonempty
      ((Weil.RationalComplex.weightCohomology S F E (2 * n + ε : ℕ) (2 * (b + n))).obj
        (Weil.rankOneSheaf S F 1) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          (c.weightGrading b hε (AlgebraicClosure ℚ_[ℓ]) 0 a).piece S p) := by
  subst h
  have h := nonempty_weightCohomology_equiv_eigenvaluePart S F E (b + n) 0 (2 * n + ε)
  rw [zero_add] at h
  obtain ⟨e⟩ := h
  exact ⟨e.trans (eigenvaluePartEquivDegree (E := Piece F ℓ S b ε) (g := fun n ↦ 2 * n + a)
    (fun m n h ↦ by simpa using h) n (fun _ ↦ frobeniusPiece) _ _)⟩

variable (E) in
/-- The piece `p` consists of the part of weight `p` of the hypercohomology of the constant sheaf in
the degree `p - l`. -/
theorem nonempty_weightCohomology_equiv_piece {l p : ℤ} {n : ℕ} (h : n + l = p) (hp : Even p) :
    Nonempty ((Weil.RationalComplex.weightCohomology S F E n p).obj (Weil.rankOneSheaf S F 1)
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]] (c.cohomologyGrading (AlgebraicClosure ℚ_[ℓ]) l).piece S p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + (l % 2).toNat := ⟨n / 2, by obtain ⟨r, rfl⟩ := hp; omega⟩
  have := c.nonempty_weightCohomology_equiv_weightPiece E S (b := (l + l % 2) / 2)
    (ε := (l % 2).toNat) (by omega) m (a := l + l % 2) (p := p) (by omega)
  rwa [show 2 * ((l + l % 2) / 2 + m) = p by omega] at this

end QuotientStack.ChernClasses

end WebsterWilliamson
