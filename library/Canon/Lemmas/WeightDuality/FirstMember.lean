import Canon.Lemmas.Supplements.WebsterWilliamson.NormalisedSystems
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.FlatReductions
import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex

/-!
# The first member of a constructible complex

A constructible complex of `ℓ`-adic sheaves is zero, if its first member is zero, that is, its
reduction modulo `ℓ`.

## Main result

* `WeightDuality.isZero_of_member_one`
-/

open CategoryTheory DerivedCategory Limits Supplements Supplements.ModuleSystem
  FurtherNotions.WebsterWilliamson WebsterWilliamson
open HomologicalComplex hiding homologyFunctor

noncomputable section

namespace WeightDuality

/-- A complex of flat modules over the ring modulo `c ^ (n + 1)` is acyclic, if its quotient by
`c ^ n` is, for a positive number `n`. -/
theorem acyclic_of_hasRoots {B : Type*} [Category* B] [Abelian B] {c n : ℕ} (hn : 0 < n)
    {K X : CochainComplex B ℤ} (h₀ : c ^ (1 + n) • 𝟙 K = 0) (hK : HasRoots c 1 n K) (p : K ⟶ X)
    [Epi p] {w : (c ^ n • 𝟙 K) ≫ p = 0} (hp : (ShortComplex.mk _ _ w).Exact) (hX : X.Acyclic) :
    K.Acyclic := fun i ↦ by
  obtain ⟨Y, s, b, a, w₁, w₂, h₁, h₂, h⟩ :=
    Towers.exists_shortExact_of_hasRoots (by rwa [add_comm]) hK p hp
  have : Mono (homologyMap b i) :=
    (h₁.homology_exact₂ i).mono_g ((hX i).isZero_homology.eq_of_src _ _)
  have : Mono (homologyMap a i) :=
    (h₂.homology_exact₁ (i - 1) i (by simp)).mono_g ((hX _).isZero_homology.eq_of_src _ _)
  have : Mono (homologyMap (c ^ n • 𝟙 K) i) := by
    rw [← h, homologyMap_comp]
    infer_instance
  have h' : (c ^ n • 𝟙 K) ≫ (c ^ n • 𝟙 K) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id, smul_smul, ← pow_add,
      show n + n = n - 1 + (1 + n) by lia, pow_add, mul_smul, h₀, smul_zero]
  have h'' : homologyMap (c ^ n • 𝟙 K) i = 0 := by
    rw [← cancel_mono (homologyMap (c ^ n • 𝟙 K) i), ← homologyMap_comp, h', homologyMap_zero,
      zero_comp]
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_mono (homologyMap (c ^ n • 𝟙 K) i), h'', comp_zero, comp_zero]

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

section

variable {P : CochainComplex (Adic.ModuleSystem S F E) ℤ}

/-- The members of a normalised complex of flat modules are acyclic, if the first one is. -/
theorem acyclic_member (hP : ∀ i, flatModule S F E (P.X i)) (hP' : IsNormalised P)
    (h : (((member S F E 1).mapHomologicalComplex _).obj P).Acyclic) (m : ℕ) :
    (((member S F E m).mapHomologicalComplex _).obj P).Acyclic := by
  induction m with
  | zero =>
    refine fun i ↦ .of_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
    have := (P.X i).property 0
    rwa [pow_zero, one_smul] at this
  | succ m ih =>
    obtain rfl | hm := m.eq_zero_or_pos
    · exact h
    let K := ((member S F E (m + 1)).mapHomologicalComplex (.up ℤ)).obj P
    have h₀ : ℓ ^ (1 + m) • 𝟙 K = 0 := by
      rw [add_comm 1 m]
      exact HomologicalComplex.hom_ext _ _ fun i ↦ (P.X i).property (m + 1)
    have hK : HasRoots ℓ 1 m K := by
      have h' (i : ℤ) := (hasRoots_iff_exact (V := K.X i) (i := 1) (j := m)
        congr(($h₀).f i)).1 (hP i m)
      exact (hasRoots_iff_exact h₀).2 ⟨HomologicalComplex.hom_ext _ _ fun i ↦ (h' i).choose,
        exact_of_degreewise_exact _ fun i ↦ (h' i).choose_spec⟩
    obtain ⟨w, hw⟩ := hP' m
    exact acyclic_of_hasRoots hm h₀ hK (cokernel.π (ℓ ^ m • 𝟙 K))
      (ShortComplex.exact_cokernel _) fun i ↦
        (exactAt_iff_of_quasiIsoAt (cokernel.desc _ _ w) i).2 (ih i)

/-- A normalised complex of flat modules is acyclic, if its first member is. -/
theorem acyclic_of_member_one (hP : ∀ i, flatModule S F E (P.X i)) (hP' : IsNormalised P)
    (h : (((member S F E 1).mapHomologicalComplex _).obj P).Acyclic) : P.Acyclic := fun i ↦ by
  have h₀ (m : ℕ) : IsZero ((member S F E m).obj (P.homology i)) :=
    (acyclic_member hP hP' h m i).isZero_homology.of_iso
      ((P.sc i).mapHomologyIso (member S F E m)).symm
  have : IsIso (0 : P.homology i ⟶ P.homology i) :=
    isIso_of_member _ fun m ↦ ⟨0, (h₀ m).eq_of_src _ _, (h₀ m).eq_of_src _ _⟩
  exact (exactAt_iff_isZero_homology _ _).2
    ((IsZero.iff_id_eq_zero _).2 (isIsoZeroSelfEquiv _ this))

end

/-- **The first member of a constructible complex** detects zero: a constructible complex is zero,
if its cohomology sheaves have zero as first members. -/
theorem isZero_of_member_one [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]
    {K : Plus (Adic.ModuleSystem S F E)} (hK : Adic.constructibleComplex S F E K)
    (h : ∀ i, IsZero ((member S F E 1).obj ((homologyFunctor _ i).obj K.obj))) : IsZero K := by
  obtain ⟨-, P, -, hP, hP', ⟨e⟩⟩ := triangEnvelope_iff.1 hK
  have e' : Q.obj P.obj ≅ K.obj := Plus.ι.mapIso e
  have h₁ (i : ℤ) : IsZero ((((member S F E 1).mapHomologicalComplex _).obj P.obj).homology i) :=
    (h i).of_iso ((P.obj.sc i).mapHomologyIso (member S F E 1) ≪≫ (member S F E 1).mapIso
      (((homologyFunctorFactors _ i).app P.obj).symm ≪≫ (homologyFunctor _ i).mapIso e'))
  exact .of_full_of_faithful_of_isZero Plus.ι K
    (((isZero_Q_obj_iff_exactAt P.obj).2 (acyclic_of_member_one hP hP' fun i ↦
      (exactAt_iff_isZero_homology _ _).2 (h₁ i))).of_iso e'.symm)

end WeightDuality
