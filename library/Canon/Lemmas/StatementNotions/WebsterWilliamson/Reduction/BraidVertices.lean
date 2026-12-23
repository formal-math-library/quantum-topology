import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CubeReindex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.VertexFunctors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.GroupsCube
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.PureTerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.WeilNumbers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Families
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci

/-!
# The hypercohomology of the vertices of a braid word

The graded pieces of the Weil complex of a braid word are the vertices of a cube. The
hypercohomology of a vertex consists of the maps from the functions on the zeros of some of the
generators to the constant sheaf on the zeros of some of the inverse generators.

## Main results

* `WebsterWilliamson.exists_vertex_iso`
-/

universe w v' v u' u

open CategoryTheory Limits DerivedCategory Opposite StatementNotions.WebsterWilliamson.Edge

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

section Cube

variable {A : Type u} [Category.{v} A] [Abelian A] {ι : Type*} {B : ι → Type u'}
  [∀ c, Category.{v'} (B c)] {E R : ∀ c, B c ⥤ A} {L : ∀ c, A ⥤ B c} {adj : ∀ c, E c ⊣ L c}
  (adj' : ∀ c, L c ⊣ R c) [∀ c, Abelian (B c)] [∀ c, (E c).Additive] [∀ c, (L c).Additive]
  [∀ c, (R c).Additive] [∀ c Y, Mono ((adj c).counit.app Y)] [∀ c, IsIso (adj' c).counit]
  [HasDerivedCategory.{w} A] [EnoughInjectives A] {T : Type} [CommRing T] [Linear T A] {K : Type}
  [Field K] [Algebra T K] (Ω : Set K) (a : ℤ) {P Λ : Set ι ⥤ A} (t : P ⟶ P)
  {M : List (ι × Bool)}

/-- The groups of maps to the vertices, for another description of the vertices. -/
theorem nonempty_groupsCube_iso (hP : IsClosedFamily adj P) (hΛ : IsClosedFamily adj Λ)
    (hM : M.Pairwise fun x y ↦ x.2 = true → y.2 = true) {m : ℕ} {κ : Type} (s : Finset κ ⥤ Set ι)
    {i : Finset (Fin m) ⥤ (Finset κ)ᵒᵖ} {j : Finset (Fin m) ⥤ Finset κ}
    (ρ : Finset (Fin (M.map (crossingLetter (fun c ↦ supportMap (adj' c)) fun c ↦
      closedRestriction (adj c))).length) ⥤ Finset (Fin m))
    (hi : ∀ U, supportSet M U = s.obj (i.obj (ρ.obj U)).unop)
    (hj : ∀ U, restrictionSet M U = s.obj (j.obj (ρ.obj U))) :
    Nonempty ((vertex (M.map (crossingLetter (fun c ↦ supportMap (adj' c)) fun c ↦
        closedRestriction (adj c)))).flip.obj ((Plus.singleFunctor A 0).obj (Λ.obj ∅)) ⋙
          eigenGroups Ω T a Plus.ι (t.app ∅) ≅
      ρ ⋙ groupsCube (R := T) (Functor.whiskerLeft s t) ((s ⋙ Λ) ⋙ singleFunctor A 0) i j Ω a) := by
  obtain ⟨e⟩ := nonempty_closedCube_iso (T := T) adj' Ω a t hP hΛ hM
  have h : (crossingSupport M).prod' (crossingRestriction M) ≅ ρ ⋙ (i ⋙ s.op).prod' (j ⋙ s) :=
    NatIso.ofComponents (fun U ↦ eqToIso (Prod.ext (congrArg op (hi U)) (hj U))) fun f ↦
      Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact ⟨e ≪≫ Functor.isoWhiskerRight h _ ≪≫ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm⟩

end Cube

section Stack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)

theorem isClosedFamily_locallyConstantFunctor :
    IsClosedFamily (fun c : SemiInvariant S ↦ extensionByZeroAdjunction F R c.openPart)
      (locallyConstantFunctor F M θ) :=
  fun c Z ↦ ⟨isIso_cokernel_map M θ Z c, isIso_cokernel_π_app M θ c⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [Algebra ℤ_[ℓ] K] [CharZero K] (s v : ℤ)

/-- The hypercohomology consists of groups of maps. -/
theorem regularWeightCohomology_eq : regularWeightCohomology S F ℓ K s v =
    eigenGroups (weilNumbers K k v) ℤ_[ℓ] s Plus.ι
      ((valueEndFunctor (S := S) F _ (regularAut ℓ)).app ∅) :=
  rfl

end Stack

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

theorem mem_letterOrder (a : Fin w.length) : a ∈ letterOrder w := by
  cases h : (w.get a).2 <;> simp_all [letterOrder]

/-- The inverse generators come before the generators. -/
theorem pairwise_wordLetters (k : Type) [Field k] :
    (wordLetters w k).Pairwise fun x y ↦ x.2 = true → y.2 = true := by
  refine List.pairwise_map.2 (List.pairwise_reverse.2 (List.pairwise_append.2
    ⟨List.pairwise_filter.2 (List.pairwise_of_forall fun _ _ h _ _ ↦ h),
      List.pairwise_filter.2 (List.pairwise_of_forall fun _ _ _ h h' ↦ ?_),
        fun _ h _ _ _ ↦ (List.mem_filter.1 h).2⟩))
  exact absurd h' (by simpa using h)

variable {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The order of the letters in the cube. -/
def letterEquiv : Fin (wordEdges (k := k) w F ℓ).length ≃ Fin w.length :=
  (finCongr (by simp [wordEdges, wordLetters])).trans
    (List.Nodup.getEquivOfForallMemList _ (nodup_letterOrder w) (mem_letterOrder w))

theorem place_wordLetters (i : Fin (wordEdges (k := k) w F ℓ).length) :
    place (wordLetters w k) i =
      (braidStack.letter w k (letterEquiv w F ℓ i), (w.get (letterEquiv w F ℓ i)).2) :=
  (List.getElem_map _).trans rfl

/-- The generators outside a vertex. -/
theorem supportSet_wordLetters (U : Finset (Fin (wordEdges (k := k) w F ℓ).length)) :
    supportSet (wordLetters w k) U = (semiInvariantSets (braidStack.letter w k)).obj
      ((supportFunctor w).obj ((reindex (letterEquiv (k := k) w F ℓ)).obj U)).unop := by
  ext c
  constructor
  · rintro ⟨i, hi, h⟩
    rw [place_wordLetters w F ℓ i, Prod.mk.injEq] at h
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2, fun h' ↦
      hi ((Finset.mem_map' _).1 h')⟩, h.1⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := (letterEquiv (k := k) w F ℓ).surjective a
    obtain ⟨-, h, h'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    exact ⟨i, fun hi ↦ h' ((Finset.mem_map' _).2 hi), (place_wordLetters w F ℓ i).trans (by rw [h])⟩

/-- The inverse generators in a vertex. -/
theorem restrictionSet_wordLetters (U : Finset (Fin (wordEdges (k := k) w F ℓ).length)) :
    restrictionSet (wordLetters w k) U = (semiInvariantSets (braidStack.letter w k)).obj
      ((restrictionFunctor w).obj ((reindex (letterEquiv (k := k) w F ℓ)).obj U)) := by
  ext c
  constructor
  · rintro ⟨i, hi, h⟩
    rw [place_wordLetters w F ℓ i, Prod.mk.injEq] at h
    exact ⟨_, mem_restriction.2 ⟨by simpa using h.2, (Finset.mem_map' _).2 hi⟩, h.1⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := (letterEquiv (k := k) w F ℓ).surjective a
    obtain ⟨h, h'⟩ := mem_restriction.1 (Finset.mem_coe.1 ha)
    exact ⟨i, (Finset.mem_map' _).1 h', (place_wordLetters w F ℓ i).trans (by simpa using h)⟩

variable [NeZero (ℓ : k)] (K : Type) [Field K] [Algebra ℤ_[ℓ] K] [CharZero K]

/-- **The hypercohomology of the vertices of the cube of a braid word.** It consists of the maps
from the functions on the zeros of the generators outside the vertex to the constant sheaf on the
zeros of the inverse generators in the vertex. -/
theorem exists_vertex_iso (s v : ℤ) : ∃ σ : Fin (wordEdges (k := k) w F ℓ).length ≃ Fin w.length,
    Nonempty ((vertex (wordEdges w F ℓ)).flip.obj (constantComplex w F ℓ) ⋙
        regularWeightCohomology (braidStack w k) F ℓ K s v ≅
      reindex σ ⋙ groupsCube (R := ℤ_[ℓ]) (regularFrobenius F ℓ (braidStack.letter w k))
        (constantFunctor F ℓ (braidStack.letter w k) 0 ⋙ singleFunctor _ 0) (supportFunctor w)
        (restrictionFunctor w) (weilNumbers K k v) s) := by
  refine ⟨letterEquiv w F ℓ, ?_⟩
  rw [regularWeightCohomology_eq]
  exact nonempty_groupsCube_iso
    (fun c : SemiInvariant (braidStack w k) ↦ restrictionAdjunction F ℤ_[ℓ] c.openPart)
    (weilNumbers K k v) s
    (valueEndFunctor F _ (regularAut ℓ)) (isClosedFamily_locallyConstantFunctor _ _)
    (isClosedFamily_locallyConstantFunctor _ _) (pairwise_wordLetters w k)
    (semiInvariantSets (braidStack.letter w k)) (reindex (letterEquiv w F ℓ))
    (supportSet_wordLetters w F ℓ) (restrictionSet_wordLetters w F ℓ)

end WebsterWilliamson
