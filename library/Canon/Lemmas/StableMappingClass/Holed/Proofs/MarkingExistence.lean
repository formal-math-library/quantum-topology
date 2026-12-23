/-
Every surface with boundary circles has a marking.
-/
import Canon.Bridge.Proofs.Surface.CappedExtension
import Canon.Lemmas.StableMappingClass.Closing.Proofs.DiscComplement
import Canon.Lemmas.StableMappingClass.Holed.Marking
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece
import Canon.Lemmas.Surface.BoundaryCount

/-!
# Existence of markings

A surface of type `(h, p + 1, 0)` has parametrised boundary circles, and a free basis of its
fundamental group in which they are the loops of the holes; turning some circles round and
conjugating makes this a marking.

## Main results

* `StableMappingClass.HoledMarking.exists_circles`: the circles.
* `StableMappingClass.HoledMarking.exists_marking`: a marking with the first circle prescribed up
  to its direction.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace StableMappingClass.HoledMarking

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {h p : ℕ}

/-- The boundary circles of a surface of type `(h, n, 0)`. -/
theorem exists_circles (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ}
    (hS : Surface.IsOfType S h n 0) :
    ∃ γ : Fin n → C(Circle, S), (∀ j, Injective (γ j)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ j, range (γ j)) = (𝓡∂ 2).boundary S := by
  classical
  have := hS.compactSpace
  have := Closing.infinite_closedModel h
  let pts : Fin n → Canon.HandlebodyProfile.Surface h := fun i =>
    Infinite.natEmbedding _ (i : ℕ)
  obtain ⟨ι, e, hι, hιi, hιd, -, he, hpair, hrange, hbd⟩ :=
    QuantumRep.exists_capping_closedModel o hS pts
      ((Infinite.natEmbedding _).injective.comp Fin.val_injective) (fun _ => univ)
      fun i => ⟨isOpen_univ, mem_univ _⟩
  let κ : QuantumRep.Capping S (Canon.HandlebodyProfile.Surface h) n :=
    ⟨ι, e, hι, hιi, hιd, fun i => (he i).1, fun i => (he i).2.1, fun i => (he i).2.2.1, hpair,
      hrange, hbd⟩
  have hmem : ∀ z : Circle, Surface.circlePlane z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z => by simp [Surface.norm_circlePlane]
  let b : Fin n → Circle → S := fun i z => κ.circleLift i ⟨_, hmem z⟩
  have hb : ∀ i z, κ.map (b i z) = κ.disc i (Surface.circlePlane z) := fun i z =>
    κ.map_circleLift i ⟨_, hmem z⟩
  have hbc : ∀ i, Continuous (b i) := fun i => by
    rw [κ.isClosedEmbedding_map.isInducing.continuous_iff,
      show κ.map ∘ b i = κ.disc i ∘ Surface.circlePlane from funext (hb i)]
    exact (κ.contMDiff_disc i).continuous.comp Surface.continuous_circlePlane
  refine ⟨fun i => ⟨b i, hbc i⟩, fun i u v huv => Surface.injective_circlePlane
    (κ.injective_disc i ((hb i u).symm.trans ((congrArg κ.map huv).trans (hb i v)))),
    fun i j hij => Set.disjoint_left.2 ?_, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact Set.disjoint_left.1 (κ.disjoint hij) ⟨_, (hb i u).symm⟩
      ⟨_, (hb j v).symm.trans (congrArg κ.map hv)⟩
  · exact iUnion_subset fun i => range_subset_iff.2 fun z => κ.circleLift_mem i _
  · have h : κ.map y ∈ κ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hy
    rw [κ.image_boundary, mem_iUnion] at h
    obtain ⟨i, w, hw, hwy⟩ := h
    obtain ⟨z, rfl⟩ : w ∈ range Surface.circlePlane := by
      rw [Surface.range_circlePlane]
      simpa using hw
    exact mem_iUnion.2 ⟨i, z, κ.injective_map ((hb i z).trans hwy)⟩

/-- A representative of a free loop as a conjugate along a path class. -/
theorem exists_arc_eq {X : Type*} [TopologicalSpace X] {x₀ : X} {y : FundamentalGroup X x₀}
    {γ : C(Circle, X)} (hy : RepresentsLoop y γ) :
    ∃ A : Path.Homotopic.Quotient x₀ (γ 1),
      fromPath (A.trans ((toPath (circleClass γ)).trans A.symm)) = y := by
  obtain ⟨q, hq⟩ := hy
  refine ⟨Path.Homotopic.Quotient.mk q,
    (fundamentalGroupMulEquivOfPath q).injective (Eq.trans ?_ hq.symm)⟩
  rw [fundamentalGroupMulEquivOfPath_eq_comp]
  change (Path.Homotopic.Quotient.mk q).symm.trans
    (((Path.Homotopic.Quotient.mk q).trans ((toPath (circleClass γ)).trans
      (Path.Homotopic.Quotient.mk q).symm)).trans (Path.Homotopic.Quotient.mk q)) = _
  simp [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **Every surface with boundary circles has a marking**, whose circles are the given ones up to
their directions. -/
theorem exists_marking (hS : Surface.IsOfType S h (p + 1) 0) (γ : Fin (p + 1) → C(Circle, S))
    (hγi : ∀ j, Injective (γ j))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hγc : (⋃ j, range (γ j)) = (𝓡∂ 2).boundary S) :
    ∃ M : HoledMarking (𝓡∂ 2) S h p, ∀ j, range (M.circle j) = range (γ j) := by
  have hb : ∀ j z, ¬ Surface.IsPlanarAt (γ j z) := fun j z => by
    have hm : γ j z ∈ (𝓡∂ 2).boundary S := hγc ▸ mem_iUnion_of_mem j (mem_range_self z)
    exact Surface.not_isPlanarAt_of_isBoundaryPoint (I := 𝓡∂ 2) (by simp) hm
  obtain ⟨Ψ, hΨ⟩ := exists_mulEquiv_circles hS γ hγi hb hγd (γ 0 1)
  choose δ y hy hyw using hΨ
  -- turn the circles
  let γ' : Fin (p + 1) → C(Circle, S) := fun j =>
    if δ j = 1 then γ j else ⟨fun z => γ j z⁻¹, (γ j).continuous.comp continuous_inv⟩
  have hγ'1 : ∀ j, γ' j 1 = γ j 1 := fun j => by by_cases h1 : δ j = 1 <;> simp [γ', h1]
  have hrange : ∀ j, range (γ' j) = range (γ j) := fun j => by
    by_cases h1 : δ j = 1
    · simp [γ', h1]
    · simp only [γ', h1, if_false]
      exact inv_involutive.surjective.range_comp (γ j)
  have hinj : ∀ j, Injective (γ' j) := fun j => by
    by_cases h1 : δ j = 1
    · simp only [γ', h1, if_true]; exact hγi j
    · simp only [γ', h1, if_false]; exact (hγi j).comp inv_injective
  have hy' : ∀ j, ∃ z, RepresentsLoop z (γ' j) ∧ Ψ z = Closing.circle h p j := fun j => by
    rcases Int.units_eq_one_or (δ j) with h1 | h1
    · refine ⟨y j, by simp only [γ', h1, if_true]; exact hy j, ?_⟩
      rw [hyw j, h1, Units.val_one, zpow_one]
      rfl
    · refine ⟨(y j)⁻¹, ?_, ?_⟩
      · exact (hy j).inv fun z => by simp [γ', h1]
      · rw [map_inv, hyw j, h1, Units.val_neg, Units.val_one, zpow_neg, zpow_one, inv_inv]
        rfl
  choose z hz hzw using hy'
  -- the base point is the first circle
  let ε : FundamentalGroup S (γ' 0 1) ≃* FundamentalGroup S (γ 0 1) :=
    fundamentalGroupMulEquivOfPath ((Path.refl (γ 0 1)).cast (hγ'1 0) rfl)
  have hz0 : RepresentsLoop (ε.symm (z 0)) (γ' 0) :=
    (representsLoop_mulEquivOfPath_iff _).1 (by rw [MulEquiv.apply_symm_apply]; exact hz 0)
  obtain ⟨c, hc⟩ := isConj_iff.1 ((representsLoop_circleClass (γ' 0)).isConj hz0)
  let μ : FundamentalGroup S (γ' 0 1) ≃* Closing.holedGroup h p :=
    ((MulAut.conj c).trans ε).trans Ψ
  have hrep : ∀ j, RepresentsLoop (μ.symm (Closing.circle h p j)) (γ' j) := fun j => by
    have h1 : μ.symm (Closing.circle h p j) = c⁻¹ * ε.symm (z j) * c⁻¹⁻¹ := by
      rw [MulEquiv.symm_apply_eq]
      simp only [μ, MulEquiv.trans_apply, MulAut.conj_apply]
      rw [show c * (c⁻¹ * ε.symm (z j) * c⁻¹⁻¹) * c⁻¹ = ε.symm (z j) by group,
        MulEquiv.apply_symm_apply, hzw]
    rw [h1]
    exact ((representsLoop_mulEquivOfPath_iff _).1
      (by rw [MulEquiv.apply_symm_apply]; exact hz j)).conj _
  have h0 : μ.symm (Closing.circle h p 0) = circleClass (γ' 0) := by
    rw [MulEquiv.symm_apply_eq]
    simp only [μ, MulEquiv.trans_apply, MulAut.conj_apply, hc, MulEquiv.apply_symm_apply, hzw]
  choose A hA using fun j => exists_arc_eq (hrep j)
  let arc : ∀ j, Path.Homotopic.Quotient (γ' 0 1) (γ' j 1) :=
    Function.update A 0 (Path.Homotopic.Quotient.refl _)
  refine ⟨⟨γ', hinj, fun i j hij => ?_, ?_, arc, Function.update_self .., μ, fun j => ?_⟩, hrange⟩
  · show Disjoint (range (γ' i)) (range (γ' j))
    rw [hrange, hrange]
    exact hγd hij
  · simp only [hrange, hγc]
  · rw [← MulEquiv.eq_symm_apply]
    by_cases hj : j = 0
    · subst hj
      simp only [arc, Function.update_self, h0]
      rw [← Path.Homotopic.Quotient.mk_refl (γ' 0 1), ← Path.Homotopic.Quotient.mk_symm,
        Path.refl_symm, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.refl_trans]
    · simp only [arc, Function.update_of_ne hj, hA]

end StableMappingClass.HoledMarking
