import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Homology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LowWeights

/-!
# The cube of the open part of the linear stack of a braid word

The functions that vanish on the loci have groups of maps at every vertex of the cube of a braid
word. Their parts of one weight form a cube of modules, whose cohomology is the triply graded
homology.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.spectralPart_openOperator_eq`: the parts of one weight are
  generalised eigenspaces.
* `StatementNotions.WebsterWilliamson.Edge.nonempty_cubeHomology_equiv_tripleHomology`: the cohomology
  of their cube.
-/

universe w' v u

open CategoryTheory DerivedCategory Limits MvPolynomial

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

namespace StatementNotions.WebsterWilliamson.Edge

open _root_.WebsterWilliamson (restrictionFunctor supportFunctor weilNumbers)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {K : Type}

/-- There are no chains of odd weight. -/
theorem chains_eq_bot [CommRing K] (T : Finset (Fin w.length)) (p : ℕ) {s : ℤ} (hs : ¬ Even s) :
    chains K w T p s = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ funext fun B ↦ ?_
  have h := Submodule.mem_pi.1 hf B (Set.mem_univ _)
  split_ifs at h
  · by_contra h'
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 h'
    have := h hd
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_mul] at this
    exact hs (Int.even_iff.2 (by omega))
  · exact h

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w'} A] {R : Type}
  [CommRing R] [Linear R A] [Field K] [Algebra R K] [Module.Flat R K] [CharZero K] {k : Type}
  [Field k] [Finite k] {P : Finset (Coordinate w) ⥤ A}
  {L : Finset (Fin w.length) ⥤ DerivedCategory A} {t : P ⟶ P}
  (hP : ∀ J (p : ℤ), 0 < p → ((lociComplex P).obj J).ExactAt p)
  (ht : ∀ J I a (x : Maps R K (P.obj J) (L.obj I) a),
    Maps.map (t.app J) (𝟙 _) a x = degreeScalar K (Nat.card k) a • x)
  (e : ∀ J I (a : ℤ), Maps R K (P.obj J) (L.obj I) a ≃ₗ[K]
    weightedHomogeneousSubmodule K (fun _ : Fin (w.length + 1) × Fin n => (2 : ℤ))
      (a - 2 * (J \ I.map .inr).card))
  (heP : ∀ {J J'} (h : J ≤ J') I a x, (e J I a (Maps.map (P.map (homOfLE h)) (𝟙 _) a x)).1 =
    (∏ j ∈ (J' \ J) \ I.map .inr, coordinateCharacter K j) * (e J' I a x).1)
  (heL : ∀ J {I I'} (h : I ≤ I') a x, (e J I' a (Maps.map (𝟙 _) (L.map (homOfLE h)) a x)).1 =
    (∏ i ∈ I' \ I with .inr i ∈ J, character K i) * (e J I a x).1)

include hP ht heP heL

/-- The part of one weight of the groups of the open part is a generalised eigenspace. -/
theorem spectralPart_openOperator_eq (s : ℤ) (p : ℕ) (T : Finset (Fin w.length)) :
    spectralPart (weilNumbers K k (s + p)) (openOperator R K L t s T) =
      (openOperator R K L t s T).maxGenEigenspace (degreeScalar K (Nat.card k) (s + p)) := by
  have hμ := degreeScalar_injective (K := K) (q := Nat.card k) Finite.one_lt_card
  obtain ⟨m, hm⟩ := (openTower hP hμ ht T).exists_aeval_eq_zero 0 s
  by_cases h : Even (s + p : ℤ)
  · exact spectralPart_weilNumbers_eq hm h
  · obtain ⟨z, hz, -⟩ := exists_openClasses hP hμ ht e heP heL s p
    have : Subsingleton (cycles K w T p (s + p)) := Submodule.subsingleton_iff_eq_bot.2
      (bot_unique (inf_le_left.trans (chains_eq_bot T p h).le))
    exact (spectralPart_weilNumbers_eq_bot hm (.inl h)).trans
      (Submodule.subsingleton_iff_eq_bot.1 (hz T).subsingleton).symm

/-- The cohomology of the cube of the parts of one weight. -/
theorem nonempty_cubeHomology_equiv_tripleHomology (s : ℤ) (p : ℕ)
    {G : Finset (Fin w.length) ⥤ ModuleCat K}
    (hG : G = groupsCube (R := R) (Functor.whiskerLeft
        (Monotone.functor (f := Finset.map .inr) fun _ _ h ↦ Finset.map_subset_map.2 h)
        (Functor.whiskerRight (lociComplexMap t) (HomologicalComplex.cyclesFunctor _ _ 0))) L
      (supportFunctor w) (restrictionFunctor w) (weilNumbers K k (s + p)) s) (c : ℤ) :
    Nonempty (CubeHomology (G := fun T ↦ G.obj T) (edgeMap G) c ≃ₗ[K]
      Soergel.tripleHomology (Soergel.rouquierEK K n w) p (s - p - 2 * w.countP (·.2))
        (c - w.countP (·.2))) := by
  obtain ⟨i, hi⟩ : ∃ i : ∀ T, G.obj T ≃ₗ[K] (openOperator R K L t s T).maxGenEigenspace
      (degreeScalar K (Nat.card k) (s + p)), ∀ T a ha x, (i T (edgeMap G T a ha x)).1 =
        openCross R K P L s T a (i _ x).1 := by
    subst hG
    exact ⟨fun T ↦ LinearEquiv.ofEq _ _ (spectralPart_openOperator_eq hP ht e heP heL s p T),
      fun _ _ _ _ ↦ rfl⟩
  obtain ⟨z, hz, hz', hD⟩ :=
    exists_openClasses hP (degreeScalar_injective Finite.one_lt_card) ht e heP heL s p
  have h := nonempty_tripleHomology_equiv p (s + p) (G := fun T ↦ G.obj T) (edgeMap G)
    (fun T ↦ (i T).symm.toLinearMap ∘ₗ z T) (fun T ↦ (i T).symm.surjective.comp (hz T))
    (fun T x ↦ ((i T).symm.map_eq_zero_iff).trans (hz' T x)) (fun T a ha x y h ↦
      (i T).injective (Subtype.ext ((hi T a ha _).trans (by simpa using hD T a ha x y h)))) c
  rwa [show s + p - 2 * p = s - p by ring] at h

end StatementNotions.WebsterWilliamson.Edge
