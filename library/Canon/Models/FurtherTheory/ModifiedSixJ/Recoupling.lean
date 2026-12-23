/-
Modified 6j-symbols of six indices as recoupling coefficients.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.SplitVertex
import Canon.Models.FurtherTheory.ModifiedSixJ.BasicData

/-!
# The symbol of six indices as a recoupling coefficient

A rotation of the tetrahedron with the labels `i, j, k, l, m, n` has two vertices that are morphisms
`V m ⟶ V k ⊗ V l` and `V k ⟶ V i ⊗ V j` and two that are morphisms `V j ⊗ V l ⟶ V n` and
`V i ⊗ V n ⟶ V m`. This file has the vectors that a choice gives at these vertices.

## Main results

* `FurtherTheory.PublishedSixJ.BasicData.Choice.symbol_eq_recoupling`: the symbol of six indices is
  that of the tetrahedron of two splits and two joins.
* `FurtherTheory.PublishedSixJ.exists_recoupling_vectors`: its vectors.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB TetrahedralLabelling RelativeModular

namespace FurtherTheory.PublishedSixJ

universe w₁ w₂ w v u

variable {I : Type w₁} {C : Type u}

/-- The colours of the tetrahedron of two splits and two joins. -/
theorem coloured_recoupling (V : I → C) (i j k l m n : I) : coloured V (recoupling i j k l m n) =
    recoupling (V i) (V j) (V k) (V l) (V m) (V n) := by
  simp only [coloured, recoupling, TetrahedralLabelling.mk.injEq]
  funext a b h
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {star : I → I} {V : I → C} {D : BasicData star V} {𝕜 : Type w} [Field 𝕜] [Preadditive C]
  [Linear 𝕜 C]

/-- The vectors at the vertices of the tetrahedron of two splits and two joins. -/
theorem exists_recoupling_vectors (D : BasicData star V)
    {e : ∀ a b c : I, 𝟙_ C ⟶ V a ⊗ (V b ⊗ V c)} {i j k l m n : I}
    (he : (coloured V (recoupling i j k l m n)).IsSymmetrized
      (D.atVertices e (recoupling i j k l m n)))
    {s₀ : V m ⟶ V k ⊗ V l} {s₁ : V k ⟶ V i ⊗ V j} {g₂ : V i ⊗ V n ⟶ V m} {g₃ : V j ⊗ V l ⟶ V n}
    (h₀ : e k l (star m) ≫ (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (D.w (star m) m (D.involutive m)).hom)) =
      Pivotal.ofSplit ((V m)ᘁ : C) s₀)
    (h₁ : e i j (star k) ≫ (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (D.w (star k) k (D.involutive k)).hom)) =
      Pivotal.ofSplit ((V k)ᘁ : C) s₁)
    (h₂ : e m (star n) (star i) ≫ (𝟙 _ ⊗ₘ ((D.w (star n) n (D.involutive n)).hom ⊗ₘ
      (D.w (star i) i (D.involutive i)).hom)) = Pivotal.ofJoin ((V i)ᘁ : C) ((V n)ᘁ : C) g₂)
    (h₃ : e n (star l) (star j) ≫ (𝟙 _ ⊗ₘ ((D.w (star l) l (D.involutive l)).hom ⊗ₘ
      (D.w (star j) j (D.involutive j)).hom)) = Pivotal.ofJoin ((V j)ᘁ : C) ((V l)ᘁ : C) g₃) :
    ∃ x : ∀ τ, (recoupling (V i) (V j) (V k) (V l) (V m) (V n)).multiplicitySpace τ,
      IsSymmetrized _ x ∧ x (frame 0) = Pivotal.ofSplit ((V m)ᘁ : C) s₀ ∧
      x (frame 1) = Pivotal.ofSplit ((V k)ᘁ : C) s₁ ∧
      x (frame 2) = Pivotal.ofJoin ((V i)ᘁ : C) ((V n)ᘁ : C) g₂ ∧
      x (frame 3 * turn * turn) = Pivotal.ofJoin ((V j)ᘁ : C) ((V l)ᘁ : C) g₃ ∧
      ∀ (I₀ : ObjectProperty C) (d : C → 𝕜), modifiedSixJ _ 𝕜 I₀ d x =
        (coloured V (recoupling i j k l m n)).modifiedSixJ 𝕜 I₀ d
          (D.atVertices e (recoupling i j k l m n)) := by
  have key : ∀ {L L' : TetrahedralLabelling C} (_ : L = L') (x : ∀ τ, L.multiplicitySpace τ)
      (_ : L.IsSymmetrized x), ∃ x' : ∀ τ, L'.multiplicitySpace τ, (∀ τ, HEq (x' τ) (x τ)) ∧
        L'.IsSymmetrized x' ∧ ∀ (I₀ : ObjectProperty C) (d : C → 𝕜),
          L'.modifiedSixJ 𝕜 I₀ d x' = L.modifiedSixJ 𝕜 I₀ d x := by
    rintro L _ rfl x hx
    exact ⟨x, fun _ => HEq.rfl, hx, fun _ _ => rfl⟩
  obtain ⟨x, hx, hs, hv⟩ := key (coloured_recoupling V i j k l m n) _ he
  exact ⟨x, hs, (eq_of_heq (hx (frame 0))).trans h₀, (eq_of_heq (hx (frame 1))).trans h₁,
    (eq_of_heq (hx (frame 2))).trans h₂, (eq_of_heq (hx (frame 3 * turn * turn))).trans h₃, hv⟩

variable [MonoidalPreadditive C] [MonoidalLinear 𝕜 C] {G : Type w₂} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → 𝕜}

/-- The symbol of six indices is that of the tetrahedron of two splits and two joins. -/
theorem BasicData.Choice.symbol_eq_recoupling (x : D.Choice) (hC : IsAmbidextrousSpherical 𝕜 𝒞 X d)
    (hV : ∀ i, IsGenericSimple 𝕜 𝒞 X (V i)) (i j k l m n : I) :
    x.symbol 𝕜 (IsGenericSimple 𝕜 𝒞 X) d i j k l m n =
      (coloured V (recoupling i j k l m n)).modifiedSixJ 𝕜 (IsGenericSimple 𝕜 𝒞 X) d
        (D.atVertices x.vec (recoupling i j k l m n)) := by
  refine (D.modifiedSixJ_eq_of_endIndex (fun a b h => ?_) hC hV x.vec).trans
    (x.modifiedSixJ_relabel hC hV (recoupling i j k l m n) (frame 3))
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

end FurtherTheory.PublishedSixJ
