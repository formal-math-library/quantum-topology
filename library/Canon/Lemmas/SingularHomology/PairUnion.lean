import Canon.Lemmas.LinearAlgebra.BasisUnion
import Canon.Lemmas.SingularHomology.PairExcision

/-!
# Relative homology of a union of two open sets

Let `A` and `B` be open subsets of a space and let `T` be a subset of `A ∩ B`.  The relative
homology groups of the pairs `(A ∩ B, T)`, `(A, T)`, `(B, T)` and `(A ∪ B, T)` are related by the
relative Mayer–Vietoris sequence.  This file proves the parts of it that do not name a connecting
map.

Route: the exact sequences of the triples `(B, A ∩ B, T)` and `(A ∪ B, A, T)` and the excision of
`A ∖ B` from the pair `(A ∪ B, A)`.

## Main results

* `AlgebraicTopology.relativeHomology.exists_map_eq_of_map_union_eq`: classes of `(A, T)` and of
  `(B, T)` with the same image in `(A ∪ B, T)` are the images of a class of `(A ∩ B, T)`.
* `AlgebraicTopology.relativeHomology.exists_eq_map_add_map`: if `H_n(A ∩ B, T)` vanishes, the
  classes of degree `n + 1` of `(A ∪ B, T)` are sums of classes of `(A, T)` and of `(B, T)`.
* `AlgebraicTopology.relativeHomology.linearIndependent_and_span_biUnion`: relative homology with a
  basis of classes of discs, for finite unions of the members of a family of open sets that is
  stable under intersections.
-/

open CategoryTheory Limits Set

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- Composition of maps on relative homology induced by inclusions of pairs, on elements. -/
theorem relativeHomology.map_id_map_id {A B A' B' A'' B'' : Set X} (h : B ⊆ A)
    (h' : B' ⊆ A') (h'' : B'' ⊆ A'') (hA : MapsTo (ContinuousMap.id X) A A')
    (hB : MapsTo (ContinuousMap.id X) B B') (hA' : MapsTo (ContinuousMap.id X) A' A'')
    (hB' : MapsTo (ContinuousMap.id X) B' B'') (hA'' : MapsTo (ContinuousMap.id X) A A'')
    (hB'' : MapsTo (ContinuousMap.id X) B B'') (n : ℕ) (x : relativeHomology R A B h n) :
    (relativeHomology.map R (ContinuousMap.id X) h' h'' hA' hB' n).hom
        ((relativeHomology.map R (ContinuousMap.id X) h h' hA hB n).hom x) =
      (relativeHomology.map R (ContinuousMap.id X) h h'' hA'' hB'' n).hom x :=
  congrArg (fun f => f.hom x)
    (relativeHomology.map_id_comp_map_id R h h' h'' hA hB hA' hB' hA'' hB'' n)

section Triple

variable {A B₁ B₂ : Set X} (h₁ : B₁ ⊆ A) (h₂ : B₂ ⊆ B₁)

/-- Exactness of the sequence of a triple `B₂ ⊆ B₁ ⊆ A` at `H_n(A, B₂)`. -/
theorem relativeHomology.exists_map_eq_of_map_eq_zero {n : ℕ}
    {x : relativeHomology R A B₂ (h₂.trans h₁) n}
    (hx : (relativeHomology.map R (ContinuousMap.id X) (h₂.trans h₁) h₁ (fun _ hx => hx)
      (fun _ hx => h₂ hx) n).hom x = 0) :
    ∃ y, (relativeHomology.map R (ContinuousMap.id X) h₂ (h₂.trans h₁) (fun _ hx => h₁ hx)
      (fun _ hx => hx) n).hom y = x :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((tripleShortComplex_shortExact R A B₁ B₂ h₁ h₂).homology_exact₂ n) x hx

/-- Exactness of the sequence of a triple `B₂ ⊆ B₁ ⊆ A` at `H_n(B₁, B₂)`. -/
theorem relativeHomology.exists_tripleBoundary_eq {n : ℕ} {y : relativeHomology R B₁ B₂ h₂ n}
    (hy : (relativeHomology.map R (ContinuousMap.id X) h₂ (h₂.trans h₁) (fun _ hx => h₁ hx)
      (fun _ hx => hx) n).hom y = 0) :
    ∃ z, (relativeHomology.tripleBoundary R A B₁ B₂ h₁ h₂ n).hom z = y :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((tripleShortComplex_shortExact R A B₁ B₂ h₁ h₂).homology_exact₁ (n + 1) n rfl) y hy

/-- Exactness of the sequence of a triple `B₂ ⊆ B₁ ⊆ A` at `H_{n+1}(A, B₁)`. -/
theorem relativeHomology.exists_map_eq_of_tripleBoundary_eq_zero {n : ℕ}
    {z : relativeHomology R A B₁ h₁ (n + 1)}
    (hz : (relativeHomology.tripleBoundary R A B₁ B₂ h₁ h₂ n).hom z = 0) :
    ∃ x, (relativeHomology.map R (ContinuousMap.id X) (h₂.trans h₁) h₁ (fun _ hx => hx)
      (fun _ hx => h₂ hx) (n + 1)).hom x = z :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((tripleShortComplex_shortExact R A B₁ B₂ h₁ h₂).homology_exact₃ (n + 1) n rfl) z hz

/-- The composite `H_{n+1}(A, B₁) → H_n(B₁, B₂) → H_n(A, B₂)` in the sequence of a triple is
zero. -/
theorem relativeHomology.map_tripleBoundary (n : ℕ) (z : relativeHomology R A B₁ h₁ (n + 1)) :
    (relativeHomology.map R (ContinuousMap.id X) h₂ (h₂.trans h₁) (fun _ hx => h₁ hx)
      (fun _ hx => hx) n).hom ((relativeHomology.tripleBoundary R A B₁ B₂ h₁ h₂ n).hom z) = 0 :=
  congrArg (fun f => f.hom z)
    ((tripleShortComplex_shortExact R A B₁ B₂ h₁ h₂).δ_comp (n + 1) n rfl)

/-- The composite `H_n(B₁, B₂) → H_n(A, B₂) → H_n(A, B₁)` in the sequence of a triple is zero. -/
theorem relativeHomology.map_map_eq_zero (n : ℕ) (y : relativeHomology R B₁ B₂ h₂ n) :
    (relativeHomology.map R (ContinuousMap.id X) (h₂.trans h₁) h₁ (fun _ hx => hx)
      (fun _ hx => h₂ hx) n).hom
        ((relativeHomology.map R (ContinuousMap.id X) h₂ (h₂.trans h₁) (fun _ hx => h₁ hx)
          (fun _ hx => hx) n).hom y) = 0 := by
  have e := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (tripleShortComplex R A B₁ B₂ h₁ h₂).zero
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_zero] at e
  exact congrArg (fun f => f.hom y) e

/-- The connecting map of the sequence of a triple is natural in continuous maps of triples. -/
theorem relativeHomology.tripleBoundary_naturality {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    {A' B₁' B₂' : Set Y} (h₁' : B₁' ⊆ A') (h₂' : B₂' ⊆ B₁') (hA : MapsTo f A A')
    (hB₁ : MapsTo f B₁ B₁') (hB₂ : MapsTo f B₂ B₂') (n : ℕ) :
    relativeHomology.tripleBoundary R A B₁ B₂ h₁ h₂ n ≫
        relativeHomology.map R f h₂ h₂' hB₁ hB₂ n =
      relativeHomology.map R f h₁ h₁' hA hB₁ (n + 1) ≫
        relativeHomology.tripleBoundary R A' B₁' B₂' h₁' h₂' n := by
  let φ : tripleShortComplex R A B₁ B₂ h₁ h₂ ⟶ tripleShortComplex R A' B₁' B₂' h₁' h₂' :=
    ShortComplex.homMk (relativeChainMap R f h₂ h₂' hB₁ hB₂)
      (relativeChainMap R f (h₂.trans h₁) (h₂'.trans h₁') hA hB₂)
      (relativeChainMap R f h₁ h₁' hA hB₁)
      ((relativeChainMap_comp R f (ContinuousMap.id Y) h₂ h₂' (h₂'.trans h₁') hB₁ hB₂
          (fun _ hx => h₁' hx) (fun _ hx => hx)).symm.trans
        (relativeChainMap_comp R (ContinuousMap.id X) f h₂ (h₂.trans h₁) (h₂'.trans h₁')
          (fun _ hx => h₁ hx) (fun _ hx => hx) hA hB₂))
      ((relativeChainMap_comp R f (ContinuousMap.id Y) (h₂.trans h₁) (h₂'.trans h₁') h₁' hA hB₂
          (fun _ hx => hx) (fun _ hx => h₂' hx)).symm.trans
        (relativeChainMap_comp R (ContinuousMap.id X) f (h₂.trans h₁) h₁ h₁' (fun _ hx => hx)
          (fun _ hx => h₂ hx) hA hB₁))
  exact HomologicalComplex.HomologySequence.δ_naturality φ
    (tripleShortComplex_shortExact R A B₁ B₂ h₁ h₂)
    (tripleShortComplex_shortExact R A' B₁' B₂' h₁' h₂') (n + 1) n rfl

end Triple

section Union

variable {A B T : Set X}

/-- **Excision for open sets.**  For open sets `A` and `B` the inclusion
`(B, A ∩ B) → (A ∪ B, A)` induces isomorphisms on relative homology. -/
theorem relativeHomology.isIso_map_inter_union (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id X) (inter_subset_right : A ∩ B ⊆ B)
      (subset_union_left : A ⊆ A ∪ B) (fun _ hx => Or.inr hx) (fun _ hx => hx.1) n) := by
  refine relativeHomology.isIso_map_excision' R (Z := A \ B) (O := A) subset_union_left
    inter_subset_right ?_ ?_ hA ?_ inter_subset_left _ _ n
  · ext x
    simp only [mem_sdiff, mem_union]
    tauto
  · ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  · rintro x ⟨hx, hxA | hxB⟩
    · exact hxA
    · obtain ⟨y, hyB, hy⟩ := mem_closure_iff.1 hx B hB hxB
      exact absurd hyB hy.2

/-- Classes of `(A, T)` and of `(B, T)` with the same image in the relative homology of
`(A ∪ B, T)`, for open sets `A` and `B`, are the images of one class of `(A ∩ B, T)`. -/
theorem relativeHomology.exists_map_eq_of_map_union_eq (hA : IsOpen A) (hB : IsOpen B)
    (hT : T ⊆ A ∩ B) {n : ℕ} {a : relativeHomology R A T (hT.trans inter_subset_left) n}
    {b : relativeHomology R B T (hT.trans inter_subset_right) n}
    (hab : (relativeHomology.map R (ContinuousMap.id X) (hT.trans inter_subset_left)
        (hT.trans (inter_subset_left.trans subset_union_left)) (fun _ hx => Or.inl hx)
        (fun _ hx => hx) n).hom a =
      (relativeHomology.map R (ContinuousMap.id X) (hT.trans inter_subset_right)
        (hT.trans (inter_subset_left.trans subset_union_left)) (fun _ hx => Or.inr hx)
        (fun _ hx => hx) n).hom b) :
    ∃ c : relativeHomology R (A ∩ B) T hT n,
      (relativeHomology.map R (ContinuousMap.id X) hT (hT.trans inter_subset_left)
        (fun _ hx => hx.1) (fun _ hx => hx) n).hom c = a ∧
      (relativeHomology.map R (ContinuousMap.id X) hT (hT.trans inter_subset_right)
        (fun _ hx => hx.2) (fun _ hx => hx) n).hom c = b := by
  have hTA := hT.trans inter_subset_left
  have hTB := hT.trans inter_subset_right
  have hAU : A ⊆ A ∪ B := subset_union_left
  have hIB : A ∩ B ⊆ B := inter_subset_right
  -- the image of `b` in `H_n(B, A ∩ B)` vanishes
  have hexc := fun k => relativeHomology.isIso_map_inter_union R hA hB k
  have hb : (relativeHomology.map R (ContinuousMap.id X) hTB hIB (fun _ hx => hx)
      (fun _ hx => hT hx) n).hom b = 0 := by
    refine (ConcreteCategory.bijective_of_isIso (relativeHomology.map R (ContinuousMap.id X) hIB
      hAU (fun _ hx => Or.inr hx) (fun _ hx => hx.1) n)).1 ?_
    have e1 := relativeHomology.map_id_map_id R hTB hIB hAU (fun _ hx => hx)
      (fun _ hx => hT hx) (fun _ hx => Or.inr hx) (fun _ hx => hx.1) (fun _ hx => Or.inr hx)
      (fun _ hx => hTA hx) n b
    have e2 := relativeHomology.map_id_map_id R hTB (hTA.trans hAU) hAU
      (fun _ hx => Or.inr hx) (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hTA hx)
      (fun _ hx => Or.inr hx) (fun _ hx => hTA hx) n b
    rw [e1, ← e2, ← hab, map_zero]
    exact relativeHomology.map_map_eq_zero R hAU hTA n a
  obtain ⟨c, rfl⟩ := relativeHomology.exists_map_eq_of_map_eq_zero R hIB hT hb
  -- the difference of `a` and the image of `c` comes from `H_{n+1}(A ∪ B, A)`
  have ha : (relativeHomology.map R (ContinuousMap.id X) hTA (hTA.trans hAU)
      (fun _ hx => Or.inl hx) (fun _ hx => hx) n).hom
        (a - (relativeHomology.map R (ContinuousMap.id X) hT hTA (fun _ hx => hx.1)
          (fun _ hx => hx) n).hom c) = 0 := by
    rw [map_sub, sub_eq_zero, hab]
    exact (relativeHomology.map_id_map_id R hT hTB (hTA.trans hAU) _ _ _ _
      (fun _ hx => Or.inl hx.1) (fun _ hx => hx) n c).trans
        (relativeHomology.map_id_map_id R hT hTA (hTA.trans hAU) _ _ _ _ _ _ n c).symm
  obtain ⟨z, hz⟩ := relativeHomology.exists_tripleBoundary_eq R hAU hTA ha
  obtain ⟨z', rfl⟩ := (ConcreteCategory.bijective_of_isIso (relativeHomology.map R
    (ContinuousMap.id X) hIB hAU (fun _ hx => Or.inr hx) (fun _ hx => hx.1) (n + 1))).2 z
  refine ⟨c + (relativeHomology.tripleBoundary R B (A ∩ B) T hIB hT n).hom z', ?_, ?_⟩
  · have e := congrArg (fun f => f.hom z') (relativeHomology.tripleBoundary_naturality R hIB hT
      (ContinuousMap.id X) hAU hTA (fun _ hx => Or.inr hx) (fun _ hx => hx.1) (fun _ hx => hx) n)
    rw [map_add]
    exact (congrArg _ (e.trans hz)).trans (add_sub_cancel _ _)
  · rw [map_add]
    exact (congrArg _ (relativeHomology.map_tripleBoundary R hIB hT n z')).trans (add_zero _)

/-- A class of `(A ∪ B, T)`, for open sets `A` and `B`, whose image in `H_n(A ∪ B, A)` comes from a
class of `(B, T)`, is the sum of a class of `(A, T)` and a class of `(B, T)`. -/
theorem relativeHomology.exists_eq_map_add_map (hA : IsOpen A) (hB : IsOpen B) (hT : T ⊆ A ∩ B)
    {n : ℕ}
    (hs : Function.Surjective (relativeHomology.map R (ContinuousMap.id X)
      (hT.trans inter_subset_right) (inter_subset_right : A ∩ B ⊆ B) (fun _ hx => hx)
      (fun _ hx => hT hx) n).hom)
    (x : relativeHomology R (A ∪ B) T (hT.trans (inter_subset_left.trans subset_union_left)) n) :
    ∃ (a : relativeHomology R A T (hT.trans inter_subset_left) n)
      (b : relativeHomology R B T (hT.trans inter_subset_right) n),
      x = (relativeHomology.map R (ContinuousMap.id X) (hT.trans inter_subset_left)
          (hT.trans (inter_subset_left.trans subset_union_left)) (fun _ hx => Or.inl hx)
          (fun _ hx => hx) n).hom a +
        (relativeHomology.map R (ContinuousMap.id X) (hT.trans inter_subset_right)
          (hT.trans (inter_subset_left.trans subset_union_left)) (fun _ hx => Or.inr hx)
          (fun _ hx => hx) n).hom b := by
  have hTA := hT.trans inter_subset_left
  have hTB := hT.trans inter_subset_right
  have hAU : A ⊆ A ∪ B := subset_union_left
  have hIB : A ∩ B ⊆ B := inter_subset_right
  have hexc := relativeHomology.isIso_map_inter_union R hA hB n
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (relativeHomology.map R
    (ContinuousMap.id X) hIB hAU (fun _ hx => Or.inr hx) (fun _ hx => hx.1) n)).2
      ((relativeHomology.map R (ContinuousMap.id X) (hTA.trans hAU) hAU (fun _ hx => hx)
        (fun _ hx => hTA hx) n).hom x)
  obtain ⟨b, rfl⟩ := hs z
  have hx : (relativeHomology.map R (ContinuousMap.id X) (hTA.trans hAU) hAU (fun _ hx => hx)
      (fun _ hx => hTA hx) n).hom (x - (relativeHomology.map R (ContinuousMap.id X) hTB
        (hTA.trans hAU) (fun _ hx => Or.inr hx) (fun _ hx => hx) n).hom b) = 0 := by
    rw [map_sub, sub_eq_zero, ← hz]
    exact (relativeHomology.map_id_map_id R hTB hIB hAU _ _ _ _ (fun _ hx => Or.inr hx)
      (fun _ hx => hTA hx) n b).trans
        (relativeHomology.map_id_map_id R hTB (hTA.trans hAU) hAU _ _ _ _ _ _ n b).symm
  obtain ⟨a, ha⟩ := relativeHomology.exists_map_eq_of_map_eq_zero R hAU hTA hx
  exact ⟨a, b, sub_eq_iff_eq_add.1 ha.symm⟩

/-- The map `H_{n+1}(A, B₂) → H_{n+1}(A, B₁)` of a triple `B₂ ⊆ B₁ ⊆ A` is onto when `H_n(B₁, B₂)`
vanishes. -/
theorem relativeHomology.surjective_map_of_subsingleton {B₁ B₂ : Set X} (h₁ : B₁ ⊆ A)
    (h₂ : B₂ ⊆ B₁) (n : ℕ) [Subsingleton (relativeHomology R B₁ B₂ h₂ n)] :
    Function.Surjective (relativeHomology.map R (ContinuousMap.id X) (h₂.trans h₁) h₁
      (fun _ hx => hx) (fun _ hx => h₂ hx) (n + 1)).hom := fun _ =>
  relativeHomology.exists_map_eq_of_tripleBoundary_eq_zero R h₁ h₂ (Subsingleton.elim _ _)

/-- The map `H_0(A, B₂) → H_0(A, B₁)` of a triple `B₂ ⊆ B₁ ⊆ A` is onto. -/
theorem relativeHomology.surjective_map_zero {B₁ B₂ : Set X} (h₁ : B₁ ⊆ A) (h₂ : B₂ ⊆ B₁) :
    Function.Surjective (relativeHomology.map R (ContinuousMap.id X) (h₂.trans h₁) h₁
      (fun _ hx => hx) (fun _ hx => h₂ hx) 0).hom :=
  (ModuleCat.epi_iff_surjective _).1
    (tripleShortComplex_shortExact R A B₁ B₂ h₁ h₂).epi_homologyMap_g_zero

/-- The relative homology of `(A ∪ B, T)`, for open sets `A` and `B`, vanishes in a degree in which
that of `(A, T)` and `(B, T)` vanishes, if that of `(A ∩ B, T)` vanishes one degree below. -/
theorem relativeHomology.subsingleton_union (hA : IsOpen A) (hB : IsOpen B) (hT : T ⊆ A ∩ B)
    {n : ℕ} [Subsingleton (relativeHomology R A T (hT.trans inter_subset_left) n)]
    [Subsingleton (relativeHomology R B T (hT.trans inter_subset_right) n)]
    (h : ∀ k, n = k + 1 → Subsingleton (relativeHomology R (A ∩ B) T hT k)) :
    Subsingleton (relativeHomology R (A ∪ B) T
      (hT.trans (inter_subset_left.trans subset_union_left)) n) := by
  have hs : Function.Surjective (relativeHomology.map R (ContinuousMap.id X)
      (hT.trans inter_subset_right) (inter_subset_right : A ∩ B ⊆ B) (fun _ hx => hx)
      (fun _ hx => hT hx) n).hom := by
    cases n with
    | zero => exact relativeHomology.surjective_map_zero R inter_subset_right hT
    | succ k =>
      have := h k rfl
      exact relativeHomology.surjective_map_of_subsingleton R inter_subset_right hT k
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨a, b, rfl⟩ := relativeHomology.exists_eq_map_add_map R hA hB hT hs x
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, map_zero, map_zero, add_zero]

variable {Y : Type u} [TopologicalSpace Y] {K L : Set Y} (hKL : L ⊆ K) {V : Type*}
  (d : V → C(Y, X))

/-- **Classes of discs and unions.**  Let `d_p` be maps of a pair `(K, L)` to pairs `(W, T)`, and
let `α` be a class of `(K, L)`.  If the classes `(d_p)_* α` of the maps which occur in open sets
`W₁`, `W₂` form bases of the relative homology of `(W₁, T)` and `(W₂, T)` and those which occur in
both span that of `(W₁ ∩ W₂, T)`, whose homology of one degree less vanishes, then the classes of
all of them form a basis of the relative homology of `(W₁ ∪ W₂, T)`. -/
theorem relativeHomology.linearIndependent_and_span_union {W₁ W₂ : Set X} (hW₁ : IsOpen W₁)
    (hW₂ : IsOpen W₂) (hT : T ⊆ W₁ ∩ W₂) (hd : ∀ p, MapsTo (d p) L T) {n : ℕ}
    (α : relativeHomology R K L hKL (n + 1)) {S₁ S₂ : Set V}
    (hS₁ : ∀ p ∈ S₁, MapsTo (d p) K W₁) (hS₂ : ∀ p ∈ S₂, MapsTo (d p) K W₂)
    (hS₀ : ∀ p ∈ S₁ ∩ S₂, MapsTo (d p) K (W₁ ∩ W₂))
    (hS : ∀ p ∈ S₁ ∪ S₂, MapsTo (d p) K (W₁ ∪ W₂))
    [Subsingleton (relativeHomology R (W₁ ∩ W₂) T hT n)]
    (s₀ : ⊤ ≤ Submodule.span R (range fun p : ↥(S₁ ∩ S₂) =>
      (relativeHomology.map R (d p) hKL hT (hS₀ p p.2) (hd p) (n + 1)).hom α))
    (i₁ : LinearIndependent R fun p : S₁ => (relativeHomology.map R (d p) hKL
      (hT.trans inter_subset_left) (hS₁ p p.2) (hd p) (n + 1)).hom α)
    (s₁ : ⊤ ≤ Submodule.span R (range fun p : S₁ => (relativeHomology.map R (d p) hKL
      (hT.trans inter_subset_left) (hS₁ p p.2) (hd p) (n + 1)).hom α))
    (i₂ : LinearIndependent R fun p : S₂ => (relativeHomology.map R (d p) hKL
      (hT.trans inter_subset_right) (hS₂ p p.2) (hd p) (n + 1)).hom α)
    (s₂ : ⊤ ≤ Submodule.span R (range fun p : S₂ => (relativeHomology.map R (d p) hKL
      (hT.trans inter_subset_right) (hS₂ p p.2) (hd p) (n + 1)).hom α)) :
    (LinearIndependent R fun p : ↥(S₁ ∪ S₂) => (relativeHomology.map R (d p) hKL
      (hT.trans (inter_subset_left.trans subset_union_left)) (hS p p.2) (hd p) (n + 1)).hom α) ∧
    ⊤ ≤ Submodule.span R (range fun p : ↥(S₁ ∪ S₂) => (relativeHomology.map R (d p) hKL
      (hT.trans (inter_subset_left.trans subset_union_left)) (hS p p.2) (hd p) (n + 1)).hom α) := by
  classical
  -- the classes, extended by zero to all indices
  let e : ∀ (W : Set X) (hW : T ⊆ W), V → relativeHomology R W T hW (n + 1) := fun W hW p =>
    if h : MapsTo (d p) K W then (relativeHomology.map R (d p) hKL hW h (hd p) (n + 1)).hom α else 0
  have he : ∀ (W : Set X) (hW : T ⊆ W) (S : Set V) (h : ∀ p ∈ S, MapsTo (d p) K W),
      (fun p : S => (relativeHomology.map R (d p) hKL hW (h p p.2) (hd p) (n + 1)).hom α) =
        fun p : S => e W hW p := by
    intro W hW S h
    funext p
    simp only [e, dif_pos (h p p.2)]
  have hmap : ∀ (W W' : Set X) (hW : T ⊆ W) (hW' : T ⊆ W') (hWW' : W ⊆ W') (p : V),
      MapsTo (d p) K W →
      (relativeHomology.map R (ContinuousMap.id X) hW hW' (fun _ hx => hWW' hx) (fun _ hx => hx)
        (n + 1)).hom (e W hW p) = e W' hW' p := by
    intro W W' hW hW' hWW' p hp
    have hp' : MapsTo (d p) K W' := fun x hx => hWW' (hp hx)
    simp only [e, dif_pos hp, dif_pos hp']
    exact congrArg (fun f => f.hom α) (relativeHomology.map_comp R (d p) (ContinuousMap.id X)
      hKL hW hW' hp (hd p) (fun _ hx => hWW' hx) (fun _ hx => hx) (n + 1)).symm
  rw [he] at i₁ i₂
  rw [he, ← image_eq_range] at s₀ s₁ s₂
  rw [he, ← image_eq_range]
  have hTU : T ⊆ W₁ ∪ W₂ := hT.trans (inter_subset_left.trans subset_union_left)
  exact ⟨linearIndepOn_union_of_exact
    (fun a b => relativeHomology.exists_map_eq_of_map_union_eq R hW₁ hW₂ hT)
    (fun p hp => hmap _ _ hT _ inter_subset_left p (hS₀ p hp))
    (fun p hp => hmap _ _ hT _ inter_subset_right p (hS₀ p hp))
    (fun p hp => hmap _ _ _ hTU subset_union_left p (hS₁ p hp))
    (fun p hp => hmap _ _ _ hTU subset_union_right p (hS₂ p hp)) s₀ i₁ i₂,
    top_le_span_union
      (fun m => relativeHomology.exists_eq_map_add_map R hW₁ hW₂ hT
        (relativeHomology.surjective_map_of_subsingleton R inter_subset_right hT n) m)
      (fun p hp => hmap _ _ _ hTU subset_union_left p (hS₁ p hp))
      (fun p hp => hmap _ _ _ hTU subset_union_right p (hS₂ p hp)) s₁ s₂⟩

/-- **Classes of discs and finite unions.**  Let `d_p`, for `p` in a set `V`, be maps of a pair
`(K, L)` to a space `X` which send `L` to `T`, and let `α` be a class of degree `n + 1` of
`(K, L)`.  Let `U` assign to the members of a family `𝒜` of subsets of `V` that is stable under
intersections open sets containing `T`, with `U (A ∩ B) = U A ∩ U B`, such that the relative
homology of `(U A, T)` vanishes up to degree `n` and has the classes `(d_p)_* α`, `p ∈ A`, as a
basis in degree `n + 1`.  Then the same holds for every nonempty finite union of the sets `U A`
and the union of the corresponding sets `A`. -/
theorem relativeHomology.linearIndependent_and_span_biUnion (hd : ∀ p, MapsTo (d p) L T) {n : ℕ}
    (α : relativeHomology R K L hKL (n + 1)) {𝒜 : Set (Set V)} {U : Set V → Set X}
    (h𝒜 : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∩ B ∈ 𝒜 ∧ U (A ∩ B) = U A ∩ U B) (hU : ∀ A ∈ 𝒜, IsOpen (U A))
    (hT : ∀ A ∈ 𝒜, T ⊆ U A) (hdU : ∀ A ∈ 𝒜, ∀ p ∈ A, MapsTo (d p) K (U A))
    (h₀ : ∀ (A : Set V) (hA : A ∈ 𝒜), ∀ i ≤ n,
      Subsingleton (relativeHomology R (U A) T (hT A hA) i))
    (h₁ : ∀ (A : Set V) (hA : A ∈ 𝒜), LinearIndependent R fun p : A =>
      (relativeHomology.map R (d p) hKL (hT A hA) (hdU A hA p p.2) (hd p) (n + 1)).hom α)
    (h₂ : ∀ (A : Set V) (hA : A ∈ 𝒜), ⊤ ≤ Submodule.span R (range fun p : A =>
      (relativeHomology.map R (d p) hKL (hT A hA) (hdU A hA p p.2) (hd p) (n + 1)).hom α))
    {ι : Type*} {t : Finset ι} (ht : t.Nonempty) {A : ι → Set V} (hA : ∀ j ∈ t, A j ∈ 𝒜)
    {W : Set X} (hW : W = ⋃ j ∈ t, U (A j)) {S : Set V} (hS : S = ⋃ j ∈ t, A j) (hTW : T ⊆ W)
    (hdW : ∀ p ∈ S, MapsTo (d p) K W) :
    (∀ i ≤ n, Subsingleton (relativeHomology R W T hTW i)) ∧
      (LinearIndependent R fun p : S =>
        (relativeHomology.map R (d p) hKL hTW (hdW p p.2) (hd p) (n + 1)).hom α) ∧
      ⊤ ≤ Submodule.span R (range fun p : S =>
        (relativeHomology.map R (d p) hKL hTW (hdW p p.2) (hd p) (n + 1)).hom α) := by
  classical
  induction ht using Finset.Nonempty.cons_induction generalizing A W S with
  | singleton a =>
    obtain rfl : W = U (A a) := by simpa using hW
    obtain rfl : S = A a := by simpa using hS
    have ha := hA a (Finset.mem_singleton_self a)
    exact ⟨h₀ _ ha, h₁ _ ha, h₂ _ ha⟩
  | cons a t hat ht ih =>
    have ha := hA a (Finset.mem_cons_self a t)
    have hA' : ∀ j ∈ t, A j ∈ 𝒜 := fun j hj => hA j (Finset.mem_cons_of_mem hj)
    obtain ⟨j₀, hj₀⟩ := ht
    set W₂ := ⋃ j ∈ t, U (A j) with hW₂
    set S₂ := ⋃ j ∈ t, A j with hS₂
    have hTW₂ : T ⊆ W₂ :=
      (hT _ (hA' j₀ hj₀)).trans (subset_biUnion_of_mem (u := fun j => U (A j)) hj₀)
    have hd₂ : ∀ p ∈ S₂, MapsTo (d p) K W₂ := by
      intro p hp x hx
      obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp
      exact mem_iUnion₂.2 ⟨j, hj, hdU _ (hA' j hj) p hpj hx⟩
    obtain ⟨v₂, i₂, s₂⟩ := ih hA' hW₂ hS₂ hTW₂ hd₂
    have hTI : T ⊆ U (A a) ∩ W₂ := subset_inter (hT _ ha) hTW₂
    have hdI : ∀ p ∈ A a ∩ S₂, MapsTo (d p) K (U (A a) ∩ W₂) :=
      fun p hp x hx => ⟨hdU _ ha p hp.1 hx, hd₂ p hp.2 hx⟩
    obtain ⟨v₀, -, s₀⟩ := ih (A := fun j => A a ∩ A j) (fun j hj => (h𝒜 _ ha _ (hA' j hj)).1)
      (W := U (A a) ∩ W₂) (S := A a ∩ S₂)
      (by
        rw [hW₂, inter_iUnion₂]
        exact iUnion₂_congr fun j hj => ((h𝒜 _ ha _ (hA' j hj)).2).symm)
      (by rw [hS₂, inter_iUnion₂]) hTI hdI
    have hW₂o : IsOpen W₂ := isOpen_biUnion fun j hj => hU _ (hA' j hj)
    obtain rfl : W = U (A a) ∪ W₂ := by rw [hW, Finset.cons_eq_insert, Finset.set_biUnion_insert]
    obtain rfl : S = A a ∪ S₂ := by rw [hS, Finset.cons_eq_insert, Finset.set_biUnion_insert]
    have hv₀ := v₀ n le_rfl
    refine ⟨fun i hi => ?_, relativeHomology.linearIndependent_and_span_union R hKL d (hU _ ha) hW₂o
      hTI hd α (hdU _ ha) hd₂ hdI hdW s₀ (h₁ _ ha) (h₂ _ ha) i₂ s₂⟩
    have := h₀ _ ha i hi
    have := v₂ i hi
    exact relativeHomology.subsingleton_union R (hU _ ha) hW₂o hTI
      fun k hk => v₀ k (by omega)

end Union

end AlgebraicTopology
