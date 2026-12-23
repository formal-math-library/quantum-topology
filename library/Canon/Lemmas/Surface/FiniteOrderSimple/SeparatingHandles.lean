/-
The two handles at a separating curve of a closed surface of genus two.
-/
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSplit
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.KernelCovering
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# The two handles at a separating curve of genus two

An essential separating curve cuts a closed surface of genus two into two tori with a hole, whose
groups generate that of the surface.  In each the curve is a commutator of two generators, so a
homomorphism that kills the curve makes each group commutative.

## Main results

* `Surface.FiniteOrderSimple.exists_handles_of_annulus`
-/

open Set Topology FundamentalGroup CategoryTheory
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

namespace FiniteOrderSimple

/-- A subgroup on which homomorphisms are determined is the whole group. -/
theorem eq_top_of_forall_monoidHom_ext {G : Type} [Group G] (S : Subgroup G)
    (h : ∀ (H : Type) [Group H] (f f' : G →* H), (∀ g ∈ S, f g = f' g) → f = f') : S = ⊤ := by
  have : Epi (GrpCat.ofHom S.subtype) := ⟨fun {Z} f f' hff => by
    refine GrpCat.hom_ext (h Z f.hom f'.hom fun g hg => ?_)
    exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom hff) ⟨g, hg⟩⟩
  simpa using GrpCat.epi_iff_range_eq_top (GrpCat.ofHom S.subtype) |>.1 this

/-- A homomorphism of the free group on two letters that kills their commutator has commutative
range. -/
theorem commute_of_map_surfaceRelator_one {G : Type*} [Group G]
    (f : FreeGroup (Fin 1 ⊕ Fin 1) →* G) (hf : f (surfaceRelator 1) = 1)
    (u v : FreeGroup (Fin 1 ⊕ Fin 1)) : Commute (f u) (f v) := by
  have hab : Commute (f (.of (.inl 0))) (f (.of (.inr 0))) := by
    refine commutatorElement_eq_one_iff_mul_comm.1 ?_
    rw [← hf, commutatorElement_def]
    simp [surfaceRelator]
  have hgen : ∀ i j, Commute (f (.of i)) (f (.of j)) := by
    rintro (i | i) (j | j) <;> obtain rfl := Subsingleton.elim 0 i <;>
      obtain rfl := Subsingleton.elim 0 j
    exacts [Commute.refl _, hab, hab.symm, Commute.refl _]
  have hone : ∀ j w, Commute (f w) (f (.of j)) := fun j w => by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i => exact hgen i j
    | inv_of i h => simpa using h.inv_left
    | mul a b ha hb => simpa using ha.mul_left hb
  induction v using FreeGroup.induction_on with
  | C1 => simp
  | of j => exact hone j u
  | inv_of j h => simpa using h.inv_right
  | mul a b ha hb => simpa using ha.mul_right hb

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M]

/-- **The two handles.** The core of an annulus that separates a closed surface of genus two and
is not null-homotopic parts it into two closed path connected sets.  At every point of the core
their groups generate that of the surface, and a homomorphism that kills the loops of the core
makes the image of each commutative. -/
theorem exists_handles_of_annulus (o : Manifold.Orientation (𝓡∂ 2) M) (hM : IsOfType M 2 0 0)
    {U : TopologicalSpace.Opens M}
    (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U) (hsep : ¬ IsPreconnected (core Ψ)ᶜ)
    (hess : ¬ IsContractibleCurve (core Ψ)) :
    ∃ A B : Set M, IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = core Ψ ∧
      IsPathConnected A ∧ IsPathConnected B ∧
      ∀ (b : M) (hbA : b ∈ A) (hbB : b ∈ B),
        (mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) (x := ⟨b, hbA⟩) rfl).range ⊔
          (mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M)) (x := ⟨b, hbB⟩) rfl).range
            = ⊤ ∧
        ∀ (G : Type) [Group G] (ρ : FundamentalGroup M b →* G),
          (∀ q : Path b b, (∀ t, q t ∈ core Ψ) →
            ρ (fromPath (Path.Homotopic.Quotient.mk q)) = 1) →
          (∀ u v, Commute
              (ρ (mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M))
                (x := ⟨b, hbA⟩) rfl u))
              (ρ (mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M))
                (x := ⟨b, hbA⟩) rfl v))) ∧
          ∀ u v, Commute
              (ρ (mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M))
                (x := ⟨b, hbB⟩) rfl u))
              (ρ (mapOfEq (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M))
                (x := ⟨b, hbB⟩) rfl v)) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) M
  obtain ⟨h, k, A, B, hAcl, hBcl, hcov, hAB, hAU, hBU, hA, hB, hpA, hpB, htype⟩ :=
    exists_sides Ψ o hsep
  have hsum : 2 = h + k := hM.genus_eq_of_punctured htype rfl
  -- the core, read from any of its points
  have hcoreE : ∀ w : Circle, IsEmbedding fun z => annulusMap Ψ (z * w, 0) := fun w =>
    (isOpenEmbedding_annulusMap Ψ).isEmbedding.comp ((Continuous.isClosedEmbedding
      (f := fun z : Circle => ((z * w, 0) : Circle × ℝ)) (by fun_prop)
      fun z z' hz => by simpa using congrArg Prod.fst hz).isEmbedding)
  have hrange : ∀ w : Circle, range (fun z => annulusMap Ψ (z * w, 0)) = core Ψ := fun w => by
    rw [core_eq_range]
    refine Subset.antisymm (range_subset_iff.2 fun z => ⟨z * w, rfl⟩)
      (range_subset_iff.2 fun z => ⟨z * w⁻¹, by simp⟩)
  -- a side of genus zero would make the core contractible
  have hpos : ∀ {L : Set M} {g : ℕ}, IsOfType L g 1 0 → core Ψ ⊆ L → 0 < g := by
    intro L g hL hg
    by_contra h0
    obtain rfl : g = 0 := by omega
    refine hess ((isContractibleCurve_iff_forall_parametrisation _).2
      ⟨⟨_, hcoreE 1, hrange 1⟩, fun f _ hfr => ?_⟩)
    exact (circleLoop_homotopic_refl_iff f).1
      (hL.homotopic_refl (circleLoop f) fun t => hg (hfr ▸ mem_range_self _))
  have h1 : h = 1 ∧ k = 1 := by
    have := hpos hA (hAB.symm.subset.trans inter_subset_left)
    have := hpos hB (hAB.symm.subset.trans inter_subset_right)
    omega
  obtain ⟨rfl, rfl⟩ := h1
  have hAc := hA.connectedSpace
  have hBc := hB.connectedSpace
  refine ⟨A, B, hAcl, hBcl, hcov, hAB, ?_, ?_, fun b hbA hbB => ?_⟩
  · have := hA.locallyPathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.2
      (pathConnectedSpace_iff_connectedSpace.2 hAc)
  · have := hB.locallyPathConnectedSpace
    exact isPathConnected_iff_pathConnectedSpace.2
      (pathConnectedSpace_iff_connectedSpace.2 hBc)
  obtain ⟨w, rfl⟩ : ∃ w : Circle, annulusMap Ψ ((1 : Circle) * w, 0) = b := by
    have hb := hAB.subset ⟨hbA, hbB⟩
    rw [core_eq_range] at hb
    obtain ⟨w, hw⟩ := hb
    exact ⟨w, by rw [one_mul]; exact hw⟩
  have hmem : ∀ z, annulusMap Ψ (z * w, 0) ∈ A ∧ annulusMap Ψ (z * w, 0) ∈ B := fun z =>
    hAB.symm.subset (hrange w ▸ mem_range_self z)
  let γ : C(Circle, M) := ⟨fun z => annulusMap Ψ (z * w, 0), (hcoreE w).continuous⟩
  let γA : C(Circle, A) := ⟨fun z => ⟨γ z, (hmem z).1⟩, by fun_prop⟩
  let γB : C(Circle, B) := ⟨fun z => ⟨γ z, (hmem z).2⟩, by fun_prop⟩
  let mA : FundamentalGroup A (γA 1) →* FundamentalGroup M (γ 1) :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ rfl
  let mB : FundamentalGroup B (γB 1) →* FundamentalGroup M (γ 1) :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ rfl
  have hmA : mA (circleClass γA) = circleClass γ := (mapOfEq_rfl_apply _ _).trans rfl
  have hmB : mB (circleClass γB) = circleClass γ := (mapOfEq_rfl_apply _ _).trans rfl
  refine ⟨?_, fun G _ ρ hρ => ?_⟩
  · refine eq_top_of_forall_monoidHom_ext _ fun H _ f f' hff => ?_
    let φ : (U : Set M) ≃ₜ Circle × ℝ := Ψ.toHomeomorph.symm.trans
      ((Homeomorph.mulRight w⁻¹).prodCongr (Homeomorph.refl ℝ))
    have hφ : ∀ z, γ z = (φ.symm (z, 0) : M) := fun z => by
      simp [φ, γ, annulusMap, Homeomorph.mulRight]
    have hext := existsUnique_monoidHom_sides (U := (U : Set M)) U.2 φ hAcl hBcl
      (isConnected_iff_connectedSpace.2 hAc) (isConnected_iff_connectedSpace.2 hBc) hcov
      (by rw [hAB]; rintro _ ⟨p, -, rfl⟩; exact Subtype.coe_prop _)
      (fun u => by simpa [annulusMap, φ] using hAU (Ψ.symm u))
      (fun u => by simpa [annulusMap, φ] using hBU (Ψ.symm u))
      (γA := γA) (γB := γB) (b := γ 1) hφ rfl rfl (fun z => rfl)
      (f.comp mA) (f.comp mB)
      (by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hmA, hmB])
    refine hext.unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩
    · ext u
      exact (hff _ (Subgroup.mem_sup_left ⟨u, rfl⟩)).symm
    · ext u
      exact (hff _ (Subgroup.mem_sup_right ⟨u, rfl⟩)).symm
  · have hkill : ρ (circleClass γ) = 1 :=
      hρ (circleLoop γ) fun t => hrange w ▸ mem_range_self _
    have hside : ∀ (L : Set M), IsOfType L 1 1 0 →
        (∀ y : L, (y : M) ∈ core Ψ → ¬ IsPlanarAt y) →
        ∀ γL : C(Circle, L), (∀ z, (γL z : M) = γ z) →
        ∀ m : FundamentalGroup L (γL 1) →* FundamentalGroup M (γ 1),
          m (circleClass γL) = circleClass γ → ∀ u v, Commute (ρ (m u)) (ρ (m v)) := by
      intro L hL hp γL hγL m hm u v
      obtain ⟨e, y, hy, hey⟩ := exists_mulEquiv_boundary one_pos hL γL
        (fun z z' hz => (hcoreE w).injective (by
          simpa [γ] using (hγL z).symm.trans ((congrArg Subtype.val hz).trans (hγL z'))))
        (fun z => hp _ (hγL z ▸ hrange w ▸ mem_range_self z)) (γL 1)
      have h1 : (ρ.comp m).comp e.symm.toMonoidHom (surfaceRelator 1) = 1 := by
        simp only [MonoidHom.comp_apply, ← hey, MulEquiv.coe_toMonoidHom,
          MulEquiv.symm_apply_apply]
        have hc := (ρ.comp m).map_isConj ((representsLoop_circleClass γL).isConj hy)
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hm, hkill] at hc
        exact isConj_one_right.1 hc
      simpa using commute_of_map_surfaceRelator_one _ h1 (e u) (e v)
    exact ⟨hside A hA hpA γA (fun z => rfl) mA hmA, hside B hB hpB γB (fun z => rfl) mB hmB⟩

end FiniteOrderSimple

end Surface
