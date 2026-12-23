import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingPivots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.KoszulMoves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterSquareDown

/-!
# Direct images for the pivots of closed webs

The direct images for the pivots of webs respect the classes of the Koszul cycles on open webs in
which two edges are identified.

## Main results

* `WebsterWilliamson.QuotientStack.respectsImages_koszulClasses`
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open Soergel
open scoped DirectSum TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack Web

/-- The cohomology of an open web has all classes on the open substack where the diagonal entry of a
pivot is invertible. -/
theorem QuotientStack.FlagTheory.UnitClass.surjective_pull_inclusion {k R : Type} [Field k]
    [CommRing R] [IsDomain R] {T : FlagTheory.{w} k R} (u : T.UnitClass) {N : ℕ} {W : Web N}
    [Finite W.Vertex] [Finite W.Edge] (hW : W.IsOpen) (p : W.Pivot) :
    Function.Surjective (T.pull (p.entry k).openPart.isSmooth_inclusion) := by
  have := Fintype.ofFinite W.Edge
  have hp : p.web.IsOpen := ⟨hW.injective_right, hW.exists_lt⟩
  intro x
  obtain ⟨y, rfl⟩ := (T.bijective_pull (p.isAffineBundle_elimination k)).2 x
  obtain ⟨y, rfl⟩ := (u.ringEquiv hp).surjective y
  obtain ⟨f, rfl⟩ := Web.surjective_toRing y
  refine ⟨u.ringEquiv hW (W.toRing R ⟨f.1, f.2⟩), ?_⟩
  refine (u.pull_symmetricClass_eq p.toWeb (p.entry k).openPart.isSmooth_inclusion
    (p.isAffineBundle_elimination k).isSmooth (fun _ _ _ _ ↦ rfl) _).trans ?_
  exact congrArg (fun f ↦ T.pull (p.isAffineBundle_elimination k).isSmooth
    (u.ringEquiv hp (p.web.toRing R f))) (Subtype.ext (MvPolynomial.rename_id_apply f.1))

namespace QuotientStack

open Charts Web.Pivot

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {N : ℕ} {b₀ b : ℤ} {ε l : ℕ} (hl : 2 * b = 2 * b₀ + l + ε)
  (hε : ε ≤ 1) {K : Type} [Field K] [CharZero K] [Algebra ℤ_[ℓ] K]

variable (K) in
/-- The direct image for a pivot on the classes of one weight, for the coordinates of the pivot. -/
theorem weightPivotImage_push {V : Web N} {p : V.Pivot}
    (hp : Function.Injective (V.edge (V.left p.vertex))) {J : Finset (Fin N)} (hJ : J = p.rows)
    {ψ : Map (Weil.openSubstack (p.entry k).openPart) (p.web.stack k)} (hψ : ψ.IsSmooth)
    (h : p.elimination k = ψ) {v : ℤ} (y : (c.weightTheory b hε K v).H (p.web.stack k)) :
    (c.weightPivotImage b K hε v).push p hp y =
      weightPush c b hε (coordinates hp k hJ) K v ((c.weightTheory b hε K v).pull hψ y) := by
  subst hJ h
  let I := c.coordinateImage b hε
  have h : I.pivotPush hp rfl = I.push (coordinates hp k rfl) ∘ₗ (c.flagTheory b hε).pull hψ := rfl
  have h := congrArg (LinearMap.baseChange K) h
  rw [LinearMap.baseChange_comp] at h
  exact Subtype.ext (LinearMap.congr_fun h y.1)

/-- The direct images for pivots respect the classes of the Koszul cycles. -/
theorem respectsImages_koszulClasses {a : ℤ} (ha : a = l + ε) :
    (c.koszulClasses N hl (K := K) hε ha).RespectsImages
      (c.weightPivotImage b₀ K (Nat.zero_le 1) (-2 * b₀)) (c.weightPivotImage b K hε (-2 * b₀)) where
  push_mem {V W} _ _ f x₀ x₁ h hW p hp x y hx hxy := by
    let ψ : Map (Weil.openSubstack (p.entry k).openPart) (p.web.stack k) := p.elimination k
    have hψ : ψ.IsSmooth := (p.isAffineBundle_elimination k).isSmooth
    let ω : Map (Weil.openSubstack ((p.pullback f).entry k).openPart)
      ((p.pullback f).web.stack k) := (p.pullback f).elimination k
    have hω : ω.IsSmooth := ((p.pullback f).isAffineBundle_elimination k).isSmooth
    have h₀ := (h.map k).restrict (O := ((p.pullback f).entry k).openPart)
      (P := (p.entry k).openPart) (fun _ _ _ _ ↦ id) fun _ _ _ _ ↦ id
    have h₁ := (h.webMap p).map k
    have hxy₁ := pull_mem_closingClasses c hl h₀ hε h₁ hψ hω
      (elimination_comp_pullbackCell p k h.bijective_vertex.1).symm (fun _ _ _ _ _ ↦ rfl)
        (fun _ _ _ _ _ ↦ rfl) hxy
    have hs : Function.Surjective (pullSum F ℓ (p.entry k).openPart.isSmooth_inclusion b₀ 0) :=
      (c.unitClass b₀).surjective_pull_inclusion hW p
    have hxy₂ := push_mem_closingClasses c (coordinates hp k rfl) hε hl (h.map k) h₀ rfl
      (coordinates (p := p.pullback f) (injective_edge_pullback hp f) k
        (rows_pullback f p h.vertex_eq)) (isSmooth_edgesMap f k)
          (hw := fun i ↦ pullback_weight k hp _) (map_comp_column k hp) (fun _ ↦ rfl) hs hxy₁
    have h₂ := weightPivotImage_push c hε K (injective_edge_pullback hp f)
      (rows_pullback f p h.vertex_eq) hω rfl y
    have h₃ (B : Finset (Fin N)) :=
      weightPivotImage_push c (Nat.zero_le 1) K hp rfl hψ rfl (b := b₀) (v := -2 * b₀) (x B)
    exact (congrArg₂ (fun x y ↦ (x, y) ∈ closingClasses c hl K _ _ _ hε) (funext h₃) h₂).mpr hxy₂

end QuotientStack

end WebsterWilliamson
