/-
Maps of free abelian groups given by signed counts: composition and products of counts.
-/
import Canon.InstantonFloer.Closed.Continuation

/-!
# Matrices of signed counts

The maps of the instanton complexes are given by matrices whose entries are signed counts.  Over
finitely many generators these matrices multiply, and a sum of products of two counts is a signed
count of pairs, as they appear as the ends of the moduli spaces of one dimension more.

## Main results

* `FarTopology.InstantonClosed.matrixMap_comp`: maps of matrices compose by multiplication.
* `FarTopology.InstantonClosed.signedSum_eq_finsum`: a count with unique signs is their sum.
* `FarTopology.InstantonClosed.finsum_signedSum_mul_eq`: a sum of products of counts is a sum over
  pairs.
-/

open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {α β γ X Y : Type*}

/-- The entries of the map of a matrix. -/
theorem matrixMap_single_apply [Finite β] (n : α → β → ℤ) (a : α) (r : ℤ) (b : β) :
    matrixMap n (Finsupp.single a r) b = r * n a b := by
  classical
  have := Fintype.ofFinite β
  simp [matrixMap, finsum_eq_sum_of_fintype, Finsupp.single_apply]

/-- A map of free abelian groups is that of a matrix if it has its entries. -/
theorem eq_matrixMap_of_apply [Finite β] {f : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} {n : α → β → ℤ}
    (h : ∀ a b, f (Finsupp.single a 1) b = n a b) : f = matrixMap n :=
  Finsupp.lhom_ext' fun a => LinearMap.ext_ring <| Finsupp.ext fun b => by
    simp [h, matrixMap_single_apply]

/-- **Maps of matrices compose by multiplication.** -/
theorem matrixMap_comp [Finite β] [Finite γ] (n : α → β → ℤ) (m : β → γ → ℤ) :
    matrixMap m ∘ₗ matrixMap n = matrixMap fun a c => ∑ᶠ b, n a b * m b c := by
  classical
  have := Fintype.ofFinite β
  refine eq_matrixMap_of_apply fun a c => ?_
  have hn : matrixMap n (Finsupp.single a 1) = ∑ b, Finsupp.single b (n a b) := by
    simp [matrixMap, finsum_eq_sum_of_fintype]
  rw [LinearMap.comp_apply, hn, map_sum, Finsupp.finsetSum_apply, finsum_eq_sum_of_fintype]
  simp [matrixMap_single_apply]

/-- Maps of matrices add entry by entry. -/
theorem matrixMap_add [Finite β] (n n' : α → β → ℤ) :
    matrixMap n + matrixMap n' = matrixMap fun a b => n a b + n' a b :=
  eq_matrixMap_of_apply fun a b => by simp [matrixMap_single_apply]

/-- Maps of matrices subtract entry by entry. -/
theorem matrixMap_sub [Finite β] (n n' : α → β → ℤ) :
    matrixMap n - matrixMap n' = matrixMap fun a b => n a b - n' a b :=
  eq_matrixMap_of_apply fun a b => by simp [matrixMap_single_apply]

/-- The identity is the map of the unit matrix. -/
theorem id_eq_matrixMap [Finite α] [DecidableEq α] :
    (LinearMap.id : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)) = matrixMap fun a b => if a = b then 1 else 0 :=
  eq_matrixMap_of_apply fun a b => by simp [Finsupp.single_apply]

/-- **A signed count with unique signs is the sum of the signs.** -/
theorem signedSum_eq_finsum {S : Set X} {R : X → ℤ → Prop} {s : X → ℤ}
    (h : ∀ x ∈ S, R x (s x) ∧ ∀ σ, R x σ → σ = s x) : signedSum S R = ∑ᶠ x ∈ S, s x := by
  refine finsum_mem_congr rfl fun x hx => ?_
  have hu : ∃! σ, R x σ := ⟨s x, (h x hx).1, fun σ hσ => (h x hx).2 σ hσ⟩
  rw [dif_pos hu]
  exact (h x hx).2 _ hu.choose_spec.1

/-- The pairs of an element of `S b` and an element of `T b` for some `b`. -/
def pairsOver (S : β → Set X) (T : β → Set Y) : Set (β × X × Y) :=
  {p | p.2.1 ∈ S p.1 ∧ p.2.2 ∈ T p.1}

/-- Finitely many generators and finite sets give finitely many pairs. -/
theorem finite_pairsOver [Finite β] {S : β → Set X} {T : β → Set Y} (hS : ∀ b, (S b).Finite)
    (hT : ∀ b, (T b).Finite) : (pairsOver S T).Finite :=
  ((finite_univ.prod ((finite_iUnion hS).prod (finite_iUnion hT)))).subset fun p hp =>
    ⟨mem_univ _, mem_iUnion.2 ⟨p.1, hp.1⟩, mem_iUnion.2 ⟨p.1, hp.2⟩⟩

/-- **A sum of products of two signed counts is a signed count of pairs.** -/
theorem finsum_signedSum_mul_eq [Finite β] {S : β → Set X} {T : β → Set Y}
    {R : β → X → ℤ → Prop} {R' : β → Y → ℤ → Prop} {s : β → X → ℤ} {t : β → Y → ℤ}
    (hS : ∀ b, (S b).Finite) (hT : ∀ b, (T b).Finite)
    (hs : ∀ b, ∀ x ∈ S b, R b x (s b x) ∧ ∀ σ, R b x σ → σ = s b x)
    (ht : ∀ b, ∀ y ∈ T b, R' b y (t b y) ∧ ∀ σ, R' b y σ → σ = t b y) :
    ∑ᶠ b, signedSum (S b) (R b) * signedSum (T b) (R' b) =
      ∑ p ∈ (finite_pairsOver hS hT).toFinset, s p.1 p.2.1 * t p.1 p.2.2 := by
  classical
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype]
  have hprod : ∀ b, signedSum (S b) (R b) * signedSum (T b) (R' b) =
      ∑ q ∈ (hS b).toFinset ×ˢ (hT b).toFinset, s b q.1 * t b q.2 := fun b => by
    rw [signedSum_eq_finsum (hs b), signedSum_eq_finsum (ht b),
      finsum_mem_eq_finite_toFinset_sum _ (hS b), finsum_mem_eq_finite_toFinset_sum _ (hT b),
      Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_congr rfl fun b _ => hprod b, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun q => (q.1, q.2.1, q.2.2)) (fun p => ⟨p.1, p.2.1, p.2.2⟩)
    ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp_all [pairsOver]

end FarTopology.InstantonClosed

end
