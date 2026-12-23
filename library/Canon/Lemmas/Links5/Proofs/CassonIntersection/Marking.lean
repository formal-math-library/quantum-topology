/-
The words of a marking of a Heegaard splitting of a homology sphere.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Formula
import Canon.Bridge.Proofs.Casson.Heegaard.IndependenceMarkings

/-!
# The words of a marking

A marking of a Heegaard splitting, in the sense of Casson's conventions, consists of standard
generators of the surface and of free generators of the two handlebodies.  The inclusions of the
surface write the former as words in the latter.

## Main definitions

* `Links5.firstGenerator`, `Links5.secondGenerator`: the standard generators.
* `Links5.leftWord`, `Links5.rightWord`: their words in the two handlebodies.

## Main results

* `Links5.isSplittingPair_of_isMarking`: in a homology sphere the words form a splitting pair.
-/

noncomputable section

open Casson.IsCassonOrientation Casson.HeegaardSign Casson.HeegaardLift
open Canon.CassonHeegaard (IsSplittingPair exponentMatrix homologyMatrix_eq
  det_homologyMatrix_changeGenerators det_homologyMatrix_changeMarking isUnit_det_exponentMatrix)
open scoped Manifold ContDiff

namespace Links5

variable {M : Type} [TopologicalSpace M] {H₁ H₂ : Set M} {g : ℕ} {x₀ : M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ}

/-- The inclusion of the punctured surface in the surface, on fundamental groups. -/
def toSurface (H₁ H₂ : Set M) (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ) :
    FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩ →*
      FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hψ.1⟩ :=
  FundamentalGroup.map
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ ⟨x₀, hψ⟩

/-- The first members `aᵢ` of the pairs of standard generators of the surface. -/
def firstGenerator
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
    (i : Fin g) : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hψ.1⟩ :=
  toSurface H₁ H₂ ψ hψ (evenTerms c i)

/-- The second members `bᵢ` of the pairs of standard generators of the surface. -/
def secondGenerator
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
    (i : Fin g) : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hψ.1⟩ :=
  toSurface H₁ H₂ ψ hψ (oddTerms c i)

/-- The words of the standard generators in the first handlebody. -/
def leftWord
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
    (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hψ.1.1⟩)) :
    Fin g × Fin 2 → FreeGroup (Fin g) :=
  generatorWords (firstGenerator c) (secondGenerator c) x₁ (FundamentalGroup.map
    ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ ⟨x₀, hψ.1⟩)

/-- The words of the standard generators in the second handlebody. -/
def rightWord
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
    (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hψ.1.2⟩)) :
    Fin g × Fin 2 → FreeGroup (Fin g) :=
  generatorWords (firstGenerator c) (secondGenerator c) x₂ (FundamentalGroup.map
    ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩
    ⟨x₀, hψ.1⟩)

/-- The standard generators, indexed by the pair and the place in it. -/
theorem letters_eq
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
    (j : Fin g × Fin 2) : letters (firstGenerator c) (secondGenerator c) j =
      toSurface H₁ H₂ ψ hψ (c ((Bridge.pairIdx g).symm j)) := by
  obtain ⟨i, k⟩ := j
  fin_cases k
  · have : (Bridge.pairIdx g).symm (i, 0) = ⟨2 * i, by omega⟩ :=
      (Equiv.symm_apply_eq _).2 (Bridge.pairIdx_even i).symm
    simp [letters, firstGenerator, evenTerms, this]
  · have : (Bridge.pairIdx g).symm (i, 1) = ⟨2 * i + 1, by omega⟩ :=
      (Equiv.symm_apply_eq _).2 (Bridge.pairIdx_odd i).symm
    simp [letters, secondGenerator, oddTerms, this]

/-- The words in the first handlebody are those of the basis of the punctured surface. -/
theorem leftWord_apply
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
    (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hψ.1.1⟩)) (j : Fin g × Fin 2) :
    leftWord c x₁ j = x₁.repr (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩
      (c ((Bridge.pairIdx g).symm j))) := by
  rw [leftWord, generatorWords, letters_eq]
  let J : C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂)) :=
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
  let K : C(↥(H₁ ∩ H₂), ↥H₁) :=
    ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩
  exact (congrArg x₁.repr (Canon.fundamentalGroup_map_comp K J _)).symm

/-- The words in the second handlebody are those of the basis of the punctured surface. -/
theorem rightWord_apply
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
    (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hψ.1.2⟩)) (j : Fin g × Fin 2) :
    rightWord c x₂ j = x₂.repr (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩
      (c ((Bridge.pairIdx g).symm j))) := by
  rw [rightWord, generatorWords, letters_eq]
  let J : C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂)) :=
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
  let K : C(↥(H₁ ∩ H₂), ↥H₂) :=
    ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩
  exact (congrArg x₂.repr (Canon.fundamentalGroup_map_comp K J _)).symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hψ.1.1⟩)}
  {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hψ.1.2⟩)}

/-- The elements of the surface group given by a marking are standard generators. -/
theorem isStandardGenerators_of_isMarking (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hm : IsMarking o H₁ H₂ x₀ hψ.1 ψ hψ ℓ c x₁ x₂) :
    SU2Rep.IsStandardGenerators (firstGenerator c) (secondGenerator c) :=
  Bridge.isStandardGenerators_of_isMarking hs hm

omit [T2Space M] in
/-- The words of a marking have a homology matrix of positive determinant. -/
theorem det_pos_of_isMarking (hm : IsMarking o H₁ H₂ x₀ hψ.1 ψ hψ ℓ c x₁ x₂) :
    0 < (Canon.CassonHeegaard.homologyMatrix (leftWord c x₁) (rightWord c x₂)).det := by
  refine lt_of_lt_of_eq hm.2.2.2 (Bridge.det_homologyMatrix_eq _ x₁ x₂ _ _ _ _
    (fun s => ?_) fun s => ?_)
  · rw [leftWord_apply, Equiv.symm_apply_apply]
  · rw [rightWord_apply, Equiv.symm_apply_apply]

/-- The words `w`, in a free group with other generators, of the standard generators changed by an
automorphism `s` and a conjugation. -/
def IsWordChange (s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2))
    (w' w : Fin g × Fin 2 → FreeGroup (Fin g)) : Prop :=
  ∃ (γ : FreeGroup (Fin g) ≃* FreeGroup (Fin g)) (C : FreeGroup (Fin g)),
    ∀ j, w j = C * γ (FreeGroup.lift w' (s (FreeGroup.of j))) * C⁻¹

/-- A splitting pair read in other generators of the three groups, where those of the surface
differ by an automorphism that keeps the word of the surface, is a splitting pair. -/
theorem isSplittingPair_of_isWordChange {wU wV wU' wV' : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hp : IsSplittingPair wU' wV') {s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2)}
    (hs : s (Canon.SurfaceWord.orientableWord g) = Canon.SurfaceWord.orientableWord g)
    (hU : IsWordChange s wU' wU) (hV : IsWordChange s wV' wV) : IsSplittingPair wU wV := by
  obtain ⟨α, A, hU⟩ := hU
  obtain ⟨β, B, hV⟩ := hV
  have hl : ∀ {w w' : Fin g × Fin 2 → FreeGroup (Fin g)} {γ : FreeGroup (Fin g) ≃* _} {C},
      (∀ j, w j = C * γ (FreeGroup.lift w' (s (FreeGroup.of j))) * C⁻¹) →
      ∀ z, FreeGroup.lift w z = MulAut.conj C (γ (FreeGroup.lift w' (s z))) :=
    fun {w w' γ C} h => DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift w)
      (((MulAut.conj C).toMonoidHom.comp γ.toMonoidHom).comp
        ((FreeGroup.lift w').comp s.toMonoidHom)) fun j => by simp [h])
  have hsurj : ∀ {w w' : Fin g × Fin 2 → FreeGroup (Fin g)} {γ : FreeGroup (Fin g) ≃* _} {C},
      (∀ j, w j = C * γ (FreeGroup.lift w' (s (FreeGroup.of j))) * C⁻¹) →
      Function.Surjective (FreeGroup.lift w') → Function.Surjective (FreeGroup.lift w) :=
    fun {w w' γ C} h h' => by
      rw [show (FreeGroup.lift w : FreeGroup (Fin g × Fin 2) → FreeGroup (Fin g)) =
        (MulAut.conj C ∘ γ) ∘ (FreeGroup.lift w' ∘ s) from funext (hl h)]
      exact ((MulAut.conj C).surjective.comp γ.surjective).comp (h'.comp s.surjective)
  have hγ : ∀ (γ : FreeGroup (Fin g) ≃* FreeGroup (Fin g)) x,
      γ x = FreeGroup.lift (fun i => γ (FreeGroup.of i)) x := fun γ =>
    DFunLike.congr_fun (f := γ.toMonoidHom) (FreeGroup.ext_hom _ _ fun i => by simp)
  have hE : ∀ {w w' : Fin g × Fin 2 → FreeGroup (Fin g)} {γ : FreeGroup (Fin g) ≃* _} {C},
      (∀ j, w j = C * γ (FreeGroup.lift w' (s (FreeGroup.of j))) * C⁻¹) →
      exponentMatrix w = exponentMatrix fun j => FreeGroup.lift (fun i => γ (FreeGroup.of i))
        (FreeGroup.lift w' (s (FreeGroup.of j))) := fun {w w' γ C} h => by
    rw [show w = fun j => C * γ (FreeGroup.lift w' (s (FreeGroup.of j))) * C⁻¹ from funext h,
      Bridge.exponentMatrix_conj]
    simp only [hγ γ (FreeGroup.lift w' _)]
  refine ⟨?_, ?_, hsurj hU hp.surjective_left, hsurj hV hp.surjective_right, ?_⟩
  · rw [hl hU, hs, hp.relator_left, map_one, map_one]
  · rw [hl hV, hs, hp.relator_right, map_one, map_one]
  · rw [homologyMatrix_eq, hE hU, hE hV, ← homologyMatrix_eq, det_homologyMatrix_changeGenerators,
      det_homologyMatrix_changeMarking]
    exact ((isUnit_det_exponentMatrix α).mul (isUnit_det_exponentMatrix β)).mul
      (hp.isUnit_det.mul (isUnit_det_exponentMatrix s))

/-- The words of a marking of a splitting of a homology sphere form a splitting pair. -/
theorem isSplittingPair_of_isMarking (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hm : IsMarking o H₁ H₂ x₀ hψ.1 ψ hψ ℓ c x₁ x₂) :
    IsSplittingPair (leftWord c x₁) (rightWord c x₂) := by
  obtain ⟨ψ', hψ', ℓ', c', x₁', x₂', m, hm', hw⟩ :=
    Bridge.exists_isMarking_heegaardMarking hM hs o x₀ hψ.1
  have hp : IsSplittingPair (leftWord c' x₁') (rightWord c' x₂') := by
    rw [show leftWord c' x₁' = m.leftWord from funext fun j => (leftWord_apply ..).trans (hw j).1,
      show rightWord c' x₂' = m.rightWord from funext fun j => (rightWord_apply ..).trans (hw j).2]
    exact Canon.HeegaardMarking.isSplittingPair (M := Canon.OrientedHomologySphere.ofData M o hM) m
  obtain ⟨s, a, hsR, hj⟩ := Bridge.exists_relatorEquiv_of_isMarking hs hm' hm
  have key : ∀ {G : Type} [Group G] (x x' : FreeGroupBasis (Fin g) G)
      (I : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hψ.1⟩ →* G) (j : Fin g × Fin 2),
      generatorWords (firstGenerator c) (secondGenerator c) x I j =
        x.repr (I a) * (x'.repr.symm.trans x.repr) (FreeGroup.lift
          (generatorWords (firstGenerator c') (secondGenerator c') x' I) (s (FreeGroup.of j))) *
            (x.repr (I a))⁻¹ := by
    intro G _ x x' I j
    have h : ∀ z, FreeGroup.lift (generatorWords (firstGenerator c') (secondGenerator c') x' I) z =
        x'.repr (I (FreeGroup.lift (fun k =>
          toSurface H₁ H₂ ψ' hψ' (c' ((Bridge.pairIdx g).symm k))) z)) :=
      DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift _)
        ((x'.repr.toMonoidHom.comp I).comp (FreeGroup.lift _)) fun k => by
          simp [generatorWords, letters_eq])
    rw [generatorWords, letters_eq, h, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    refine (congrArg (fun t => x.repr (I t)) (hj j)).trans ?_
    simp only [map_mul, map_inv]
    rfl
  exact isSplittingPair_of_isWordChange hp hsR ⟨_, _, key x₁ x₁' _⟩ ⟨_, _, key x₂ x₂' _⟩

end Links5

end
