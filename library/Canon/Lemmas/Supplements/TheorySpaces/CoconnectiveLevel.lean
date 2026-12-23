import Canon.Lemmas.CobordismProgram.SpectrumMaps.HomotopyCategory
import Canon.Lemmas.EilenbergMacLane.Faces
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.RealizedOmegaSpectrum
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.Suspension
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Infinite loop spaces of coconnective spectra

The level zero of the stabilisation of a spectrum is its infinite loop space: its homotopy groups
are those of the spectrum in degrees at least zero. If these are trivial, the space is contractible.

## Main results

* `Supplements.TheorySpaces.isWeakEquivalence_toUnit_toSSet`: the singular complex of a weakly
  contractible space is contractible.
* `Supplements.TheorySpaces.isWeakEquivalence_toUnit_level`: infinite loop spaces.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram FoundationalLemmas.OmegaExamples FoundationalLemmas.OmegaReplacement
open stdSimplex (faceInclusion exists_common_face exists_glue_faces exists_extend_boundary)
open scoped Topology

noncomputable section

namespace Supplements.TheorySpaces

section Singular

variable {T : TopCat.{0}} {n : ℕ}

/-- The singular simplices on the faces of a boundary in a singular complex. -/
def singularFace (s : (∂Δ[n + 1] : SSet.{0}) ⟶ TopCat.toSSet.obj T) (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), T) :=
  T.toSSetObjEquiv (op ⦋n⦌) (SSet.yonedaEquiv (SSet.boundary.ι i ≫ s))

/-- They agree where two faces meet. -/
theorem singularFace_eq (s : (∂Δ[n + 1] : SSet.{0}) ⟶ TopCat.toSSet.obj T) {i j : Fin (n + 2)}
    {y y' : stdSimplex ℝ (Fin (n + 1))}
    (h : stdSimplex.map i.succAbove y = stdSimplex.map j.succAbove y') :
    singularFace s i y = singularFace s j y' := by
  rcases eq_or_ne i j with rfl | hij
  · rw [stdSimplex.map_injective_of_injective Fin.succAbove_right_injective h]
  rcases n with _ | m
  · exact absurd (stdSimplex.eq_of_map_succAbove_eq_zero h) hij
  obtain ⟨a, b, z, hfun, rfl, rfl⟩ := exists_common_face hij h
  have e : (SSet.stdSimplex.δ a ≫ SSet.boundary.ι i : (Δ[m] : SSet.{0}) ⟶ _) =
      SSet.stdSimplex.δ b ≫ SSet.boundary.ι j := by
    rw [← cancel_mono (∂Δ[m + 2] : (Δ[m + 2] : SSet.{0}).Subcomplex).ι, Category.assoc,
      Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
    have hδ : SimplexCategory.δ a ≫ SimplexCategory.δ i =
        SimplexCategory.δ b ≫ SimplexCategory.δ j :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ hfun)
    exact (SSet.stdSimplex.map_comp _ _).symm.trans
      ((congrArg SSet.stdSimplex.map hδ).trans (SSet.stdSimplex.map_comp _ _))
  have e' : (TopCat.toSSet.obj T).δ a (SSet.yonedaEquiv (SSet.boundary.ι i ≫ s)) =
      (TopCat.toSSet.obj T).δ b (SSet.yonedaEquiv (SSet.boundary.ι j ≫ s)) := by
    rw [← InfinityCat.yonedaEquiv_δ_comp, ← InfinityCat.yonedaEquiv_δ_comp, ← Category.assoc, e,
      Category.assoc]
  exact congrArg (fun σ => T.toSSetObjEquiv (op ⦋m⦌) σ z) e'

/-- **The singular complex of a weakly contractible space** is contractible. -/
theorem isWeakEquivalence_toUnit_toSSet [PathConnectedSpace T]
    (hπ : ∀ (y : T) (k : ℕ), 0 < k → Subsingleton (HomotopyGroup (Fin k) T y)) :
    IsWeakEquivalence (toUnit (TopCat.toSSet.obj T)) := by
  refine isWeakEquivalence_of_rlp_monomorphisms (?_ : SSet.trivialFibrations _)
  rw [SSet.trivialFibrations_toUnit_iff_boundary]
  intro n s
  rcases n with _ | n
  · exact ⟨SSet.yonedaEquiv.symm ((T.toSSetObjEquiv (op ⦋0⦌)).symm
      (.const _ (Classical.arbitrary T))), SSet.boundary.hom_ext₀⟩
  suffices h : ∃ g : C(stdSimplex ℝ (Fin (n + 2)), T), ∀ i y,
      g (stdSimplex.map (Fin.succAbove i) y) = singularFace s i y by
    obtain ⟨g, hg⟩ := h
    refine ⟨SSet.yonedaEquiv.symm ((T.toSSetObjEquiv (op ⦋n + 1⦌)).symm g),
      (InfinityCat.boundary_ι_comp_eq_iff _ _).2 fun i => ?_⟩
    rw [Equiv.apply_symm_apply]
    exact (T.toSSetObjEquiv (op ⦋n⦌)).injective (ContinuousMap.ext fun y => hg i y)
  rcases n with _ | m
  · let v : stdSimplex ℝ (Fin 1) := stdSimplex.vertex 0
    obtain ⟨γ⟩ := PathConnectedSpace.joined (singularFace s 1 v) (singularFace s 0 v)
    refine ⟨γ.toContinuousMap.comp
      ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩,
      fun i y => ?_⟩
    obtain rfl : y = v := Subsingleton.elim _ _
    rw [stdSimplex.map_vertex]
    fin_cases i
    exacts [γ.target, γ.source]
  · obtain ⟨f, hf⟩ := exists_glue_faces (singularFace s) fun i j y y' h => singularFace_eq s h
    obtain ⟨g, hg⟩ := exists_extend_boundary m.succ_pos (fun y => hπ y _ m.succ_pos) f
    exact ⟨g, fun i y => (hg ⟨faceInclusion i y, i,
      SingularKan.map_succAbove_apply_self i y⟩).trans (hf i y)⟩

end Singular

section Level

variable {X : SequentialSpectrum.{0}}

/-- A cube in a level of an Ω-spectrum is null-homotopic as soon as its suspension is. -/
theorem homotopic_of_suspendLoop {k m : ℕ} (hX : (toLoops X k).IsWeakHomotopyEquiv)
    {γ γ' : GenLoop (Fin m) (X.space k) (X.base k)}
    (h : GenLoop.Homotopic (X.suspendLoop k m γ) (X.suspendLoop k m γ')) :
    GenLoop.Homotopic γ γ' := by
  let T (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
      GenLoop (Fin m) (Path (X.base (k + 1)) (X.base (k + 1))) (Path.refl _) :=
    ⟨(toLoops X k).comp γ.1, fun y hy => (congrArg (toLoops X k) (γ.2 y hy)).trans
      (toLoops_base X k)⟩
  obtain ⟨H⟩ := homotopic_of_uncurryFirst (γ := T γ) (γ' := T γ') h
  exact Quotient.exact ((hX.2 m (X.base k)).1 (Quotient.sound ⟨H⟩))

/-- The homotopy groups of level zero of an Ω-spectrum are those of the spectrum. -/
theorem subsingleton_level (hX : ∀ k, (toLoops X k).IsWeakHomotopyEquiv) {m : ℕ}
    (h : Subsingleton (X.homotopyGroup m)) :
    Subsingleton (HomotopyGroup (Fin m) (X.space 0) (X.base 0)) := by
  have hinj (k m : ℕ) [Nonempty (Fin m)] : Function.Injective (X.suspensionHom k m) := by
    rintro ⟨p⟩ ⟨q⟩ hpq
    exact Quotient.sound (homotopic_of_suspendLoop (hX k) (Quotient.exact hpq))
  have hb (a b j : ℕ) : Function.Injective (X.bonding a b 0 j j.zero_le) := by
    induction j with
    | zero => exact fun x y hxy => by rwa [X.bonding_self, X.bonding_self] at hxy
    | succ j ih => exact fun x y hxy => ih (hinj _ _ ((X.bonding_succ a b j.zero_le x).symm.trans
        (hxy.trans (X.bonding_succ a b j.zero_le y))))
  have key (n : ℤ) (a b : ℕ) (ha : n.toNat = a) (hb' : (-n).toNat = b)
      (hn : Subsingleton (X.homotopyGroup n)) :
      Subsingleton (HomotopyGroup (Fin (a + 2)) (X.space (b + 2)) (X.base (b + 2))) := by
    subst ha hb'
    have h₁ (x : X.Stage n.toNat ((-n).toNat + 2) 0) : x = 1 := by
      obtain ⟨j, hj, hx⟩ := (X.homotopyGroupOf_eq_one_iff n 0 x).1 (Subsingleton.elim _ _)
      exact hb _ _ j (hx.trans (map_one _).symm)
    exact ⟨fun x y => (h₁ x).trans (h₁ y).symm⟩
  have h₂ := key m m 0 (by simp) (by simp) h
  have step (k m : ℕ) (h : Subsingleton (HomotopyGroup (Fin (m + 1)) (X.space (k + 1))
      (X.base (k + 1)))) : Subsingleton (HomotopyGroup (Fin m) (X.space k) (X.base k)) := by
    refine ⟨?_⟩
    rintro ⟨p⟩ ⟨q⟩
    exact Quotient.sound (homotopic_of_suspendLoop (hX k) (Quotient.exact (h.elim ⟦_⟧ ⟦_⟧)))
  exact step 0 m (step 1 (m + 1) h₂)

end Level

/-- The homotopy groups of the infinite loop space of a spectrum are those of the spectrum. -/
theorem subsingleton_realisation_level {W : SequentialSpectrum.{0}} {k : ℕ}
    (hW : Subsingleton (W.homotopyGroup k)) :
    Subsingleton (HomotopyGroup (Fin k)
      ((spectrumRealisation.obj (simplicialStabilisation.obj W)).space 0)
      ((spectrumRealisation.obj (simplicialStabilisation.obj W)).base 0)) := by
  let L := simplicialStabilisation.obj W
  have hΩ (m : ℕ) : IsIso (L.adjointStructureMap m) :=
    SimplicialStabilisation.isIso_adjointStructureMap (singularSpectrum.obj W) m
  have h : Subsingleton ((spectrumRealisation.obj (singularSpectrum.obj W)).homotopyGroup k) :=
    @Function.Injective.subsingleton _ _ _ (weakEquivalences_realisationCounit W k).1 hW
  exact subsingleton_level (isWeakHomotopyEquiv_toLoops L
    (coherentMapsSpace.kanComplex_simplicialStabilisation W) fun m => isWeakEquivalence_of_isIso _)
      (weakEquivalences_spectrumRealisation_map_unit (singularSpectrum.obj W)
        (fun m => TopCat.kanComplex_toSSet_obj _) k).2.subsingleton

/-- **The infinite loop space of a coconnective spectrum** is contractible. -/
theorem isWeakEquivalence_toUnit_level {W : SequentialSpectrum.{0}}
    (hW : ∀ k : ℕ, Subsingleton (W.homotopyGroup k)) :
    IsWeakEquivalence (toUnit ((simplicialStabilisation.obj W).X 0)) := by
  let R := spectrumRealisation.obj (simplicialStabilisation.obj W)
  have h₀ (m : ℕ) := subsingleton_realisation_level (hW m)
  have : PathConnectedSpace (R.space 0) := by
    rw [pathConnectedSpace_iff_zerothHomotopy]
    exact ⟨⟨ZerothHomotopy.mk (R.base 0)⟩,
      (HomotopyGroup.pi0EquivZerothHomotopy (x := R.base 0)).symm.subsingleton⟩
  have h := isWeakEquivalence_toUnit_toSSet (T := TopCat.of (R.space 0)) fun y k hk =>
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    HomotopyGroup.subsingleton_of_joined (PathConnectedSpace.joined (R.base 0) y) (h₀ k)
  exact (congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
    ((Realization.isWeakEquivalence_sSetTopAdj_unit _).comp h)

end Supplements.TheorySpaces
