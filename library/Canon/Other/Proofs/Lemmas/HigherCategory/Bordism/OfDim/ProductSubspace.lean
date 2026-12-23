import Canon.Other.Proofs.HigherCategory.Bordism.Realisation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Kan
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The spaces of products with the box

The families of bordisms all of whose members are, in each part, the product of a given set of
positions with the box of their grid form a subspace, again a Kan complex. Thickenings by a given
embedding lie in that of its range, whatever their intervals.

## Main definitions

* `Canon.Bordism.productSubcomplex`: the subspace.

## Main results

* `Canon.Bordism.kanComplex_productSubcomplex`, `Canon.Bordism.IsThickening.mem_productSubcomplex`.
-/

open CategoryTheory Opposite Simplicial Set
open scoped Manifold ContDiff

namespace Canon.Bordism

variable {D n m l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

namespace BordismFamilyOfDim

/-- Each part of the family is the product of a set of positions with the box. -/
def IsProductOver (R : Fin m → Set (ℕ → ℝ)) (σ : BordismFamilyOfDim D n m k l) : Prop :=
  ∀ β, σ.part β = {p | timeParam p ∈ σ.intervals.box ∧ p.1.1 ∈ R β}

variable {R : Fin m → Set (ℕ → ℝ)}

/-- Reindexing keeps a family a product. -/
theorem IsProductOver.reindex {σ : BordismFamilyOfDim D n m k b.len} (h : σ.IsProductOver R)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (σ.reindex some g f).IsProductOver R := fun β ↦ Set.ext fun p ↦
  ⟨fun ⟨hb, γ, hγ, hp⟩ ↦ ⟨hb, by
      obtain rfl := Option.some_injective _ hγ
      exact ((h γ).le hp).2⟩,
    fun hp ↦ ⟨hp.1, β, rfl,
      (h β).ge ⟨σ.intervals.mapsTo_box_reindex g f (x := timeParam p) hp.1, hp.2⟩⟩⟩

/-- Where a reindexing of a family is a product, the family is. -/
theorem IsProductOver.mem_part_iff_of_reindex {k : Fin 1 → ℕ}
    {v : BordismFamilyOfDim D 1 1 k a.len} {k' : Fin 1 → ℕ}
    {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)} {A : Set (ℕ → ℝ)}
    (h : (v.reindex some g (𝟙 a)).IsProductOver fun _ ↦ A) {p : Point 1 a.len}
    (hp : p.1.2 0 ∈ Ioo ((v.intervals 0).lo (g 0 0) p.2)
      ((v.intervals 0).hi (g 0 (Fin.last (k' 0))) p.2)) :
    p ∈ v.part 0 ↔ p.1.1 ∈ A := by
  have hb : timeParam p ∈ (v.intervals.reindex g (𝟙 a)).box := fun i ↦ by
    rw [Subsingleton.elim i 0]
    simpa [IntervalGrid.reindex, IntervalFamily.reindex, timeParam] using hp
  refine ⟨fun hpv ↦ ((h 0).le (show p ∈ (v.reindex some g (𝟙 a)).part 0 from
    ⟨hb, 0, rfl, by simpa using hpv⟩)).2, fun hA ↦ ?_⟩
  obtain ⟨-, β, -, hpv⟩ := (h 0).ge ⟨hb, hA⟩
  rw [Subsingleton.elim β 0] at hpv
  simpa using hpv

/-- Being such a product is a property of the members. -/
theorem isProductOver_of_sameMember {σ : BordismFamilyOfDim D n m k l}
    (h : ∀ s, ∃ (l' : ℕ) (σ' : BordismFamilyOfDim D n m k l') (s' : TopologicalSimplex l'),
      σ.SameMember s σ' s' ∧ σ'.IsProductOver R) :
    σ.IsProductOver R := fun β ↦ Set.ext fun ⟨e, s⟩ ↦ by
  obtain ⟨l', σ', s', hs, hσ'⟩ := h s
  refine (hs.2 e β).trans (Eq.to_iff (congrArg (_ ∈ ·) (hσ' β)) |>.trans ?_)
  refine and_congr_left' (forall_congr' fun i ↦ ?_)
  show e.2 i ∈ Ioo ((σ'.intervals i).lo 0 s') ((σ'.intervals i).hi (Fin.last _) s') ↔
    e.2 i ∈ Ioo ((σ.intervals i).lo 0 s) ((σ.intervals i).hi (Fin.last _) s)
  rw [(hs.1 i 0).1, (hs.1 i (Fin.last _)).2]

end BordismFamilyOfDim

section

variable {D n : ℕ}

/-- The families whose parts are the products of given sets of positions with the box. -/
def productSubcomplex (D : ℕ) (A : SegalGamma × (MultiSimplex n)ᵒᵖ)
    (R : Fin A.1.card → Set (ℕ → ℝ)) : ((PBordOfDim D n).obj A).Subcomplex where
  obj _ := {σ | BordismFamilyOfDim.IsProductOver R σ}
  map f _ hσ := BordismFamilyOfDim.IsProductOver.reindex hσ (fun _ ↦ OrderHom.id) f.unop

/-- The subcomplex of products consists of the simplices which are products. -/
theorem mem_productSubcomplex {A : SegalGamma × (MultiSimplex n)ᵒᵖ}
    {R : Fin A.1.card → Set (ℕ → ℝ)} {L : SimplexCategoryᵒᵖ}
    (σ : ((PBordOfDim D n).obj A).obj L) :
    σ ∈ (productSubcomplex D A R).obj L ↔ BordismFamilyOfDim.IsProductOver R σ :=
  Iff.rfl

/-- The subspace of products is a Kan complex: a horn in it is filled by members of its faces. -/
theorem kanComplex_productSubcomplex (A : SegalGamma × (MultiSimplex n)ᵒᵖ)
    (R : Fin A.1.card → Set (ℕ → ℝ)) :
    SSet.KanComplex (productSubcomplex D A R).toSSet := by
  refine SSet.KanComplex.iff.2 fun l i f hf ↦ ?_
  obtain ⟨τ, hτ, hmem⟩ := exists_hornFiller_sameMember
    (f := fun j hj ↦ f j hj ≫ (productSubcomplex D A R).ι)
    (by
      cases l
      · trivial
      · exact fun j k hj hk hjk ↦ by
          rw [← Category.assoc, ← Category.assoc, hf.δ_pred_comp j k hj hk hjk])
  have h : SSet.yonedaEquiv τ ∈ (productSubcomplex D A R).obj (op ⦋l + 1⦌) :=
    BordismFamilyOfDim.isProductOver_of_sameMember fun s ↦ by
      obtain ⟨j, u, hs⟩ := hmem s
      exact ⟨l, _, u, hs, (SSet.yonedaEquiv (f j.1 j.2)).2⟩
  refine ⟨SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv τ, h⟩, fun j hj ↦ ?_⟩
  refine SSet.yonedaEquiv.injective (Subtype.ext ?_)
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (hτ j hj))
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg (fun z ↦ ((productSubcomplex D A R).toSSet.δ j z).1)
    ((SSet.yonedaEquiv (X := (productSubcomplex D A R).toSSet)).apply_symm_apply _)

end

variable {d : ℕ}

/-- A thickening lies in the subspace of the products with the range of its embedding. -/
theorem IsThickening.mem_productSubcomplex {A : MultiSimplex 1}
    {v : ((PBordOfDim (d + 1) 1).obj (SegalGamma.mk 1, op A)) _⦋0⦌} {M : ClosedManifold d}
    {e : M.carrier → ℕ → ℝ} (h : IsThickening v M e) :
    v ∈ (productSubcomplex (d + 1) (SegalGamma.mk 1, op A) fun _ ↦ range e).obj _ := fun β ↦ by
  obtain rfl : β = 0 := Fin.ext (Nat.lt_one_iff.1 β.isLt)
  exact h.2

/-- A vertex of the subspace of products with the range of an embedding is a thickening by it. -/
theorem isThickening_of_mem_productSubcomplex {A : MultiSimplex 1}
    {v : ((PBordOfDim (d + 1) 1).obj (SegalGamma.mk 1, op A)) _⦋0⦌} {M : ClosedManifold d}
    {e : M.carrier → ℕ → ℝ}
    (he : ∃ N : ℕ, (∀ x j, N ≤ j → e x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ fun x (j : Fin N) ↦ e x j)
    (h : v ∈ (productSubcomplex (d + 1) (SegalGamma.mk 1, op A) fun _ ↦ range e).obj _) :
    IsThickening v M e :=
  ⟨he, h 0⟩

end Canon.Bordism
