import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.PairTools
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Functoriality of relative singular homology

Lemmas on `AlgebraicTopology.relativeHomology`: the induced maps are functorial, and the maps of
the long exact sequence of a pair are natural with respect to continuous maps of pairs.  The last
section shows that the relative chains `S_n(A, B; R)` are free on the singular simplices of `A`
that do not lie in `B` (`AlgebraicTopology.relativeChainComplex.exists_basis`).
-/

open CategoryTheory Limits

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The chain map induced by the identity map is the identity. -/
theorem singularChainMap_id : singularChainMap R (ContinuousMap.id X) = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ _

/-- The chain map induced by a composite is the composite of the induced chain maps. -/
theorem singularChainMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    singularChainMap R (g.comp f) = singularChainMap R f ≫ singularChainMap R g :=
  CategoryTheory.Functor.map_comp _ _ _

/-- Restricting the identity map to a subset gives the identity of the subspace. -/
theorem restrictPair_id (A : Set X) (hA : Set.MapsTo (ContinuousMap.id X) A A) :
    restrictPair (ContinuousMap.id X) hA = ContinuousMap.id A := rfl

/-- Restriction of continuous maps to subsets is compatible with composition. -/
theorem restrictPair_comp (f : C(X, Y)) (g : C(Y, Z)) {A : Set X} {A' : Set Y} {A'' : Set Z}
    (hA : Set.MapsTo f A A') (hA' : Set.MapsTo g A' A'') :
    restrictPair (g.comp f) (hA'.comp hA) = (restrictPair g hA').comp (restrictPair f hA) := rfl

variable {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z}

/-- The inclusion chain maps commute with the chain maps of the restrictions of a map of
pairs. -/
@[reassoc]
theorem inclusionChainMap_naturality (f : C(X, Y)) (h : B ⊆ A) (h' : B' ⊆ A')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') :
    inclusionChainMap R A B h ≫ singularChainMap R (restrictPair f hA) =
      singularChainMap R (restrictPair f hB) ≫ inclusionChainMap R A' B' h' := by
  unfold inclusionChainMap
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The composite `S_*(B) → S_*(A) → S_*(A, B)` is zero. -/
@[reassoc]
theorem inclusionChainMap_toRelativeChainComplex (h : B ⊆ A) :
    inclusionChainMap R A B h ≫ toRelativeChainComplex R A B h = 0 :=
  cokernel.condition _

instance epi_toRelativeChainComplex (h : B ⊆ A) : Epi (toRelativeChainComplex R A B h) :=
  inferInstanceAs (Epi (cokernel.π (inclusionChainMap R A B h)))

/-- Two chain maps out of the relative chain complex agree when they agree after the quotient
map. -/
theorem relativeChainComplex_hom_ext {K : ChainComplex (ModuleCat.{max u v} R) ℕ} (h : B ⊆ A)
    {f g : relativeChainComplex R A B h ⟶ K}
    (w : toRelativeChainComplex R A B h ≫ f = toRelativeChainComplex R A B h ≫ g) : f = g :=
  (cancel_epi (toRelativeChainComplex R A B h)).1 w

/-- The quotient map onto relative chains intertwines the chain map of a map of pairs with the
chain map of its restriction. -/
@[reassoc]
theorem toRelativeChainComplex_relativeChainMap (f : C(X, Y)) (h : B ⊆ A) (h' : B' ⊆ A')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') :
    toRelativeChainComplex R A B h ≫ relativeChainMap R f h h' hA hB =
      singularChainMap R (restrictPair f hA) ≫ toRelativeChainComplex R A' B' h' :=
  cokernel.π_desc _ _ _

/-- The relative chain map of the identity is the identity. -/
theorem relativeChainMap_id (h : B ⊆ A) (hA : Set.MapsTo (ContinuousMap.id X) A A)
    (hB : Set.MapsTo (ContinuousMap.id X) B B) :
    relativeChainMap R (ContinuousMap.id X) h h hA hB = 𝟙 _ := by
  apply relativeChainComplex_hom_ext
  rw [toRelativeChainComplex_relativeChainMap, restrictPair_id, singularChainMap_id,
    Category.id_comp, Category.comp_id]

/-- The relative chain map of a composite is the composite of the relative chain maps. -/
theorem relativeChainMap_comp (f : C(X, Y)) (g : C(Y, Z)) (h : B ⊆ A) (h' : B' ⊆ A')
    (h'' : B'' ⊆ A'') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (hA' : Set.MapsTo g A' A'') (hB' : Set.MapsTo g B' B'') :
    relativeChainMap R (g.comp f) h h'' (hA'.comp hA) (hB'.comp hB) =
      relativeChainMap R f h h' hA hB ≫ relativeChainMap R g h' h'' hA' hB' := by
  apply relativeChainComplex_hom_ext
  rw [toRelativeChainComplex_relativeChainMap, toRelativeChainComplex_relativeChainMap_assoc,
    toRelativeChainComplex_relativeChainMap, restrictPair_comp, singularChainMap_comp,
    Category.assoc]

/-- The map induced on relative homology by the identity is the identity. -/
theorem relativeHomology.map_id (h : B ⊆ A) (hA : Set.MapsTo (ContinuousMap.id X) A A)
    (hB : Set.MapsTo (ContinuousMap.id X) B B) (n : ℕ) :
    relativeHomology.map R (ContinuousMap.id X) h h hA hB n = 𝟙 _ :=
  (congrArg (fun φ => HomologicalComplex.homologyMap φ n) (relativeChainMap_id R h hA hB)).trans
    (HomologicalComplex.homologyMap_id _ _)

/-- The map induced on relative homology by a composite is the composite of the induced
maps. -/
theorem relativeHomology.map_comp (f : C(X, Y)) (g : C(Y, Z)) (h : B ⊆ A) (h' : B' ⊆ A')
    (h'' : B'' ⊆ A'') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (hA' : Set.MapsTo g A' A'') (hB' : Set.MapsTo g B' B'') (n : ℕ) :
    relativeHomology.map R (g.comp f) h h'' (hA'.comp hA) (hB'.comp hB) n =
      relativeHomology.map R f h h' hA hB n ≫ relativeHomology.map R g h' h'' hA' hB' n :=
  (congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (relativeChainMap_comp R f g h h' h'' hA hB hA' hB')).trans
    (HomologicalComplex.homologyMap_comp _ _ _)

/-- Equal continuous maps induce equal maps on relative homology. -/
theorem relativeHomology.map_congr {f g : C(X, Y)} (hfg : f = g) (h : B ⊆ A) (h' : B' ⊆ A')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (hA' : Set.MapsTo g A A')
    (hB' : Set.MapsTo g B B') (n : ℕ) :
    relativeHomology.map R f h h' hA hB n = relativeHomology.map R g h h' hA' hB' n := by
  subst hfg
  rfl

/-- The map from absolute to relative homology is natural in maps of pairs. -/
@[reassoc]
theorem relativeHomology.fromAbsolute_naturality (f : C(X, Y)) (h : B ⊆ A) (h' : B' ⊆ A')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (n : ℕ) :
    relativeHomology.fromAbsolute R A B h n ≫ relativeHomology.map R f h h' hA hB n =
      HomologicalComplex.homologyMap (singularChainMap R (restrictPair f hA)) n ≫
        relativeHomology.fromAbsolute R A' B' h' n := by
  have key := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (toRelativeChainComplex_relativeChainMap R f h h' hA hB)
  simp only [HomologicalComplex.homologyMap_comp] at key
  exact key

/-- The morphism between the short exact sequences of chain complexes of two pairs that is
induced by a continuous map of pairs. -/
noncomputable def pairShortComplexMap (f : C(X, Y)) (h : B ⊆ A) (h' : B' ⊆ A')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') :
    pairShortComplex R A B h ⟶ pairShortComplex R A' B' h' where
  τ₁ := singularChainMap R (restrictPair f hB)
  τ₂ := singularChainMap R (restrictPair f hA)
  τ₃ := relativeChainMap R f h h' hA hB
  comm₁₂ := (inclusionChainMap_naturality R f h h' hA hB).symm
  comm₂₃ := (toRelativeChainComplex_relativeChainMap R f h h' hA hB).symm

/-- The connecting map of the long exact sequence of a pair is natural in maps of pairs. -/
@[reassoc]
theorem relativeHomology.boundary_naturality (f : C(X, Y)) (h : B ⊆ A) (h' : B' ⊆ A')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (n : ℕ) :
    relativeHomology.boundary R A B h n ≫
        HomologicalComplex.homologyMap (singularChainMap R (restrictPair f hB)) n =
      relativeHomology.map R f h h' hA hB (n + 1) ≫ relativeHomology.boundary R A' B' h' n :=
  HomologicalComplex.HomologySequence.δ_naturality (pairShortComplexMap R f h h' hA hB)
    (pairShortComplex_shortExact R A B h) (pairShortComplex_shortExact R A' B' h') (n + 1) n rfl

/-- The composite `H_{n+1}(A) → H_{n+1}(A, B) → H_n(B)` is zero. -/
@[reassoc]
theorem relativeHomology.fromAbsolute_comp_boundary (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    relativeHomology.fromAbsolute R A B h (n + 1) ≫ relativeHomology.boundary R A B h n = 0 :=
  (pairShortComplex_shortExact R A B h).comp_δ (n + 1) n rfl

/-- `H_n(A, B; R) = 0` when `A ⊆ B`, so that the two subsets are equal; in particular
`H_n(A, A; R) = 0`. -/
theorem relativeHomology.isZero_of_subset (h : B ⊆ A) (h' : A ⊆ B) (n : ℕ) :
    IsZero (relativeHomology R A B h n) := by
  obtain rfl : A = B := Set.Subset.antisymm h' h
  have h1 : inclusionChainMap R A A h = 𝟙 _ := singularChainMap_id R
  have : Epi (inclusionChainMap R A A h) := by rw [h1]; infer_instance
  exact HomologicalComplex.isZero_homology_cokernel_of_epi _ n

/-- `H_n(A, B; R)` has only one element when `A ⊆ B`. -/
theorem relativeHomology.subsingleton_of_subset (h : B ⊆ A) (h' : A ⊆ B) (n : ℕ) :
    Subsingleton (relativeHomology R A B h n) :=
  ModuleCat.isZero_iff_subsingleton.1 (relativeHomology.isZero_of_subset R h h' n)

/-- For `B` empty, the map `H_n(A; R) → H_n(A, B; R)` is an isomorphism. -/
theorem relativeHomology.isIso_fromAbsolute_of_isEmpty (h : B ⊆ A) [IsEmpty B] (n : ℕ) :
    IsIso (relativeHomology.fromAbsolute R A B h n) :=
  HomologicalComplex.isIso_homologyMap_cokernel_π_of_isZero_X _ (fun i =>
    isZero_singularChainComplexFunctor_X_of_isEmpty _ (TopCat.of B) i) n

/-- For `B` empty, the map `H_n(A; R) → H_n(A, B; R)` is bijective. -/
theorem relativeHomology.bijective_fromAbsolute_of_isEmpty (h : B ⊆ A) [IsEmpty B] (n : ℕ) :
    Function.Bijective (relativeHomology.fromAbsolute R A B h n).hom := by
  have := relativeHomology.isIso_fromAbsolute_of_isEmpty R h n
  exact ConcreteCategory.bijective_of_isIso (relativeHomology.fromAbsolute R A B h n)

section Basis

open Opposite Simplicial

/-- In every degree, the chains of `B` are exactly the chains of `A` that vanish in the relative
chains. -/
theorem range_inclusionChainMap_f (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    LinearMap.range ((inclusionChainMap R A B h).f n).hom =
      LinearMap.ker ((toRelativeChainComplex R A B h).f n).hom :=
  ((pairShortComplex_shortExact R A B h).map_of_exact
    (HomologicalComplex.eval _ _ n)).exact.moduleCat_range_eq_ker

/-- The chain of a singular simplex given as a continuous map is the chain of the corresponding
simplex of the singular simplicial set. -/
theorem singularChainComplexB.ofSimplex_eq_singularSimplexChain (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    singularChainComplexB.ofSimplex R n s =
      singularSimplexChain R ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm s) :=
  rfl

/-- The coefficient of a singular simplex `t` in a singular chain, as a linear functional. -/
noncomputable def singularChainComplexB.coeff (n : ℕ) (t : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (singularChainComplexB R X).X n →ₗ[R] R :=
  (Finsupp.lapply ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm t)) ∘ₗ
    (singularChainLinearEquivFinsupp R X n).toLinearMap

open Classical in
/-- The coefficient of `t` in the chain of a simplex `s` is `1` if `s = t` and `0` otherwise. -/
theorem singularChainComplexB.coeff_ofSimplex (n : ℕ) (t s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    singularChainComplexB.coeff R n t (singularChainComplexB.ofSimplex R n s) =
      if s = t then 1 else 0 := by
  rw [singularChainComplexB.ofSimplex_eq_singularSimplexChain]
  simp only [singularChainComplexB.coeff, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.lapply_apply]
  rw [singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.single_apply]
  simp

/-- Two linear maps on the singular `n`-chains which agree on the chain of every singular simplex
are equal. -/
theorem singularChainComplexB.linearMap_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {f g : (singularChainComplexB R X).X n →ₗ[R] M}
    (hfg : ∀ s : C(stdSimplex ℝ (Fin (n + 1)), X),
      f (singularChainComplexB.ofSimplex R n s) = g (singularChainComplexB.ofSimplex R n s)) :
    f = g := by
  refine singularChain_linearMap_ext R fun σ => ?_
  have := hfg (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ)
  rwa [singularChainComplexB.ofSimplex_eq_singularSimplexChain, Equiv.symm_apply_apply] at this

/-- The relative chains `S_n(A, B; R)` form a free `R`-module: the images of the singular
`n`-simplices of `A` whose image is not contained in `B` are a basis. -/
theorem relativeChainComplex.exists_basis (A B : Set X) (h : B ⊆ A) (n : ℕ) :
    ∃ b : Module.Basis {s : C(stdSimplex ℝ (Fin (n + 1)), A) // ¬ ∀ x, (s x : X) ∈ B} R
        ((relativeChainComplex R A B h).X n),
      ∀ s, b s =
        ((toRelativeChainComplex R A B h).f n).hom (singularChainComplexB.ofSimplex R n s.1) := by
  classical
  set π := ((toRelativeChainComplex R A B h).f n).hom with hπ
  set ι := ((inclusionChainMap R A B h).f n).hom with hι
  -- chains of simplices inside `B` are chains of `B`
  have hB : ∀ s : C(stdSimplex ℝ (Fin (n + 1)), A), (∀ x, (s x : X) ∈ B) →
      singularChainComplexB.ofSimplex R n s ∈ LinearMap.range ι := by
    intro s hs
    refine ⟨singularChainComplexB.ofSimplex R n
      ⟨fun x => ⟨(s x : X), hs x⟩, (continuous_subtype_val.comp s.continuous).subtype_mk hs⟩, ?_⟩
    exact singularChainComplexB.map_ofSimplex R _ _
  -- the coefficient functional of a simplex outside `B` kills the chains of `B`
  have hcoeff : ∀ t : C(stdSimplex ℝ (Fin (n + 1)), A), (¬ ∀ x, (t x : X) ∈ B) →
      (singularChainComplexB.coeff R n t) ∘ₗ ι = 0 := by
    intro t ht
    refine singularChainComplexB.linearMap_ext R fun s => ?_
    have h1 : ι (singularChainComplexB.ofSimplex R n s) = singularChainComplexB.ofSimplex R n
        ((restrictPair (ContinuousMap.id X) (fun _ hx => h hx)).comp s) :=
      singularChainComplexB.map_ofSimplex R _ _
    rw [LinearMap.comp_apply, h1, singularChainComplexB.coeff_ofSimplex, LinearMap.zero_apply,
      if_neg]
    rintro rfl
    exact ht fun x => (s x).2
  let v : {s : C(stdSimplex ℝ (Fin (n + 1)), A) // ¬ ∀ x, (s x : X) ∈ B} →
      (relativeChainComplex R A B h).X n :=
    fun s => π (singularChainComplexB.ofSimplex R n s.1)
  have hli : LinearIndependent R v := by
    rw [linearIndependent_iff]
    intro l hl
    have h1 : Finsupp.linearCombination R v l =
        π (Finsupp.linearCombination R (fun s : {s : C(stdSimplex ℝ (Fin (n + 1)), A) //
          ¬ ∀ x, (s x : X) ∈ B} => singularChainComplexB.ofSimplex R n s.1) l) :=
      LinearMap.map_finsupp_linearCombination π .. |>.symm
    rw [h1] at hl
    have h2 := (range_inclusionChainMap_f R A B h n).symm ▸ (LinearMap.mem_ker.2 hl)
    obtain ⟨d, hd⟩ := h2
    ext t
    have h3 := congrArg (singularChainComplexB.coeff R n t.1) hd
    have h4 : singularChainComplexB.coeff R n t.1 (ι d) = 0 :=
      congrArg (fun φ => φ d) (hcoeff t.1 t.2)
    have h5 : singularChainComplexB.coeff R n t.1 (Finsupp.linearCombination R
        (fun s : {s : C(stdSimplex ℝ (Fin (n + 1)), A) // ¬ ∀ x, (s x : X) ∈ B} =>
          singularChainComplexB.ofSimplex R n s.1) l) = l t := by
      rw [LinearMap.map_finsupp_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum,
        Finset.sum_eq_single t]
      · simp [singularChainComplexB.coeff_ofSimplex]
      · intro s _ hs
        have : s.1 ≠ t.1 := fun hst => hs (Subtype.ext hst)
        simp [singularChainComplexB.coeff_ofSimplex, this]
      · intro ht
        simp [Finsupp.notMem_support_iff.1 ht]
    rw [← h5, ← h3]
    exact h4
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro y _
    have hsurj : Function.Surjective π := (ModuleCat.epi_iff_surjective _).1 inferInstance
    obtain ⟨c, rfl⟩ := hsurj y
    have key : (Submodule.span R (Set.range v)).mkQ ∘ₗ π = 0 := by
      refine singularChainComplexB.linearMap_ext R fun s => ?_
      rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      by_cases hs : ∀ x, (s x : X) ∈ B
      · have : π (singularChainComplexB.ofSimplex R n s) = 0 :=
          LinearMap.mem_ker.1 ((range_inclusionChainMap_f R A B h n) ▸ hB s hs)
        rw [this]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    have := congrArg (fun φ => φ c) key
    simpa [Submodule.Quotient.mk_eq_zero] using this
  exact ⟨Module.Basis.mk hli hsp, fun s => Module.Basis.mk_apply hli hsp s⟩

end Basis

end AlgebraicTopology
