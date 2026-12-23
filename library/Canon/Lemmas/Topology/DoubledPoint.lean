/-
A space with one point doubled.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Doubling a point

`DoubledPoint T N` is the space obtained from two copies of the space `T` by identifying every
point other than `N` with its twin.  The two copies are open subsets homeomorphic to `T` that
cover it, so it is locally like `T` and compact when `T` is; but the two copies of `N` cannot be
separated when `N` is not isolated, so it is not Hausdorff.
-/

open Set Topology

/-- The equivalence relation on two copies of `T` that identifies each point other than `N` with
its twin. -/
def doubledPointSetoid (T : Type*) (N : T) : Setoid (T × Bool) where
  r p q := p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ≠ N)
  iseqv :=
    ⟨fun p => ⟨rfl, Or.inl rfl⟩,
      fun {p q} h => ⟨h.1.symm, h.2.imp Eq.symm fun hne => h.1 ▸ hne⟩,
      fun {p q r} h h' => ⟨h.1.trans h'.1, by
        rcases h.2 with h2 | h2
        · rcases h'.2 with h3 | h3
          · exact Or.inl (h2.trans h3)
          · exact Or.inr (h.1 ▸ h3)
        · exact Or.inr h2⟩⟩

/-- The space obtained from `T` by doubling the point `N`. -/
def DoubledPoint (T : Type*) (N : T) : Type _ :=
  Quotient (doubledPointSetoid T N)

namespace DoubledPoint

variable {T : Type*} [TopologicalSpace T] {N : T}

/-- The quotient topology on the space with a doubled point. -/
instance : TopologicalSpace (DoubledPoint T N) :=
  inferInstanceAs (TopologicalSpace (Quotient (doubledPointSetoid T N)))

/-- The copy of index `k` of `T` in the space with a doubled point. -/
def copy (N : T) (k : Bool) (x : T) : DoubledPoint T N :=
  Quotient.mk (doubledPointSetoid T N) (x, k)

omit [TopologicalSpace T] in
/-- Two points of the copies of `T` agree in the space with a doubled point exactly when they are
the same point of `T` and lie in the same copy or are not the doubled point. -/
theorem copy_eq_copy_iff {k l : Bool} {x y : T} :
    copy N k x = copy N l y ↔ x = y ∧ (k = l ∨ x ≠ N) :=
  Quotient.eq (r := doubledPointSetoid T N)

/-- Each copy of `T` is a continuous map into the space with a doubled point. -/
theorem continuous_copy (k : Bool) : Continuous (copy N k) :=
  continuous_quotient_mk'.comp (Continuous.prodMk_left k)

omit [TopologicalSpace T] in
/-- Each copy of `T` is an injective map into the space with a doubled point. -/
theorem copy_injective (k : Bool) : Function.Injective (copy N k) := fun _ _ h =>
  (copy_eq_copy_iff.mp h).1

omit [TopologicalSpace T] in
/-- Every point lies in one of the two copies. -/
theorem exists_copy_eq (p : DoubledPoint T N) : ∃ k x, copy N k x = p := by
  induction p using Quotient.inductionOn with
  | _ a => exact ⟨a.2, a.1, rfl⟩

/-- The two copies are open embeddings. -/
theorem isOpenEmbedding_copy [T1Space T] (k : Bool) : IsOpenEmbedding (copy N k) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_copy k)
    (copy_injective k) fun U hU => ?_
  change IsOpen (Quotient.mk (doubledPointSetoid T N) ⁻¹' (copy N k '' U))
  have h : Quotient.mk (doubledPointSetoid T N) ⁻¹' (copy N k '' U) =
      U ×ˢ {k} ∪ (U \ {N}) ×ˢ univ := by
    ext ⟨y, b⟩
    simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_sdiff,
      mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨rfl, h2⟩ := copy_eq_copy_iff.mp h
      rcases h2 with h2 | h2
      · exact Or.inl ⟨hx, h2.symm⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hy, rfl⟩ | ⟨hy, hne⟩)
      · exact ⟨y, hy, rfl⟩
      · exact ⟨y, hy, copy_eq_copy_iff.mpr ⟨rfl, Or.inr hne⟩⟩
  rw [h]
  exact (hU.prod (isOpen_discrete _)).union
    ((hU.sdiff isClosed_singleton).prod isOpen_univ)

/-- The space with a doubled point is compact when `T` is. -/
instance [CompactSpace T] : CompactSpace (DoubledPoint T N) :=
  Quotient.compactSpace

/-- The two copies of a point that is not isolated cannot be separated. -/
theorem not_t2Space [T1Space T] (hN : ¬ IsOpen ({N} : Set T)) :
    ¬ T2Space (DoubledPoint T N) := by
  intro h
  have hne : copy N false N ≠ copy N true N := fun h' => by
    have := (copy_eq_copy_iff.mp h').2
    simp at this
  obtain ⟨V₀, V₁, hV₀, hV₁, h0, h1, hd⟩ := t2_separation hne
  have hW : IsOpen (copy N false ⁻¹' V₀ ∩ copy N true ⁻¹' V₁) :=
    (hV₀.preimage (continuous_copy false)).inter (hV₁.preimage (continuous_copy true))
  apply hN
  have hsub : copy N false ⁻¹' V₀ ∩ copy N true ⁻¹' V₁ = {N} := by
    ext y
    constructor
    · rintro ⟨hy0, hy1⟩
      by_contra hyN
      have h2 : copy N false y = copy N true y := copy_eq_copy_iff.mpr ⟨rfl, Or.inr hyN⟩
      rw [mem_preimage, h2] at hy0
      exact disjoint_left.mp hd hy0 hy1
    · rintro rfl
      exact ⟨h0, h1⟩
  rw [← hsub]
  exact hW

/-- A space with a doubled point has the same local charts as the original space. -/
theorem exists_chart [T1Space T] {E : Type*} [TopologicalSpace E]
    (h : ∀ x : T, ∃ ψ : OpenPartialHomeomorph T E, x ∈ ψ.source) (p : DoubledPoint T N) :
    ∃ ψ : OpenPartialHomeomorph (DoubledPoint T N) E, p ∈ ψ.source := by
  obtain ⟨k, x, rfl⟩ := exists_copy_eq p
  obtain ⟨ψ, hψ⟩ := h x
  have : Nonempty T := ⟨x⟩
  refine ⟨((isOpenEmbedding_copy k).toOpenPartialHomeomorph (copy N k)).symm.trans ψ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by simp, ?_⟩
  rw [mem_preimage, (isOpenEmbedding_copy k).toOpenPartialHomeomorph_left_inv]
  exact hψ

end DoubledPoint
