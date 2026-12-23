/-
The Euler characteristic and the connectedness of a surface after surgery on curves.
-/
import Canon.Lemmas.FurtherTheory.CutSystem.CurveSurgery

/-!
# Surgery on a surface along curves

A surface is cut along the middle curves of disjoint annuli, and the two sides of each curve are
closed by discs.  The Euler characteristic grows by two for each curve.  A surface which is
connected off the curves stays connected.

## Main results

* `Surface.eulerCharacteristic_compl`: the Euler characteristic off a closed set which has disjoint
  neighbourhoods that are all alike.
* `Surface.eulerCharacteristic_surgery`: the Euler characteristic after the surgery.
* `Surface.preconnectedSpace_surgery`: the surface after the surgery is connected.
-/

open Set Topology AlgebraicTopology FurtherTheory.CurveSurgery

noncomputable section

namespace Surface

/-- **The Euler characteristic off a closed set** which has finitely many disjoint neighbourhoods
that are all alike. -/
theorem eulerCharacteristic_compl {X Y κ : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite κ] {d : κ → Y → X} (hd : ∀ k, IsOpenEmbedding (d k))
    (hdisj : Pairwise fun k l => Disjoint (range (d k)) (range (d l))) {C : Set X}
    (hC : IsClosed C) {C₀ : Set Y} (hC₀ : IsClosed C₀) (hdC : ∀ k y, d k y ∈ C ↔ y ∈ C₀)
    (hCd : C ⊆ ⋃ k, range (d k)) (hY : ∃ N, IsHomologyFinite Y N)
    (hY₀ : ∃ N, IsHomologyFinite ↥C₀ᶜ N)
    (h : (∃ N, IsHomologyFinite X N) ∨ ∃ N, IsHomologyFinite ↥Cᶜ N) :
    (∃ N, IsHomologyFinite X N) ∧ (∃ N, IsHomologyFinite ↥Cᶜ N) ∧
      eulerCharacteristic X = eulerCharacteristic ↥Cᶜ +
        Nat.card κ * (eulerCharacteristic Y - eulerCharacteristic ↥C₀ᶜ) := by
  obtain ⟨a, ha⟩ := hY
  obtain ⟨b, hb⟩ := hY₀
  obtain ⟨N₁, -, h1, h1χ⟩ := isHomologyFinite_iUnion_range hd hdisj ha
  obtain ⟨N₂, -, h2, h2χ⟩ := isHomologyFinite_iUnion_range
    (fun k => (hd k).comp hC₀.isOpen_compl.isOpenEmbedding_subtypeVal) (fun k l hkl =>
      (hdisj hkl).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)) hb
  have hI : Cᶜ ∩ (⋃ k, range (d k)) = ⋃ k, range (d k ∘ (Subtype.val : ↥C₀ᶜ → Y)) := by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hx, k, y, rfl⟩
      exact ⟨k, ⟨y, fun hy => hx ((hdC k y).2 hy)⟩, rfl⟩
    · rintro ⟨k, y, rfl⟩
      exact ⟨fun hy => y.2 ((hdC k y).1 hy), k, y, rfl⟩
  have hU : interior Cᶜ ∪ interior (⋃ k, range (d k)) = univ := by
    rw [hC.isOpen_compl.interior_eq, (isOpen_iUnion fun k => (hd k).isOpen_range).interior_eq]
    exact eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => hCd (not_not.1 hx)
  rw [← hI] at h2 h2χ
  have hW : ∃ N, IsHomologyFinite ↥Cᶜ N := h.elim (fun ⟨N, hN⟩ => ⟨max N N₂,
    .left_of_cover hU (hN.mono (le_max_left _ _)) (h2.mono (le_max_right _ _))⟩) id
  obtain ⟨N, hN⟩ := id hW
  obtain ⟨h3, h3χ⟩ := IsHomologyFinite.of_cover (N := max N (max N₁ N₂)) _ _ hU
    (hN.mono (by omega)) (h1.mono (by omega)) (h2.mono (by omega))
  refine ⟨⟨_, h3⟩, hW, ?_⟩
  rw [h3χ, h1χ, h2χ]
  ring

/-- The annulus off its middle curve has Euler characteristic zero. -/
theorem isHomologyFinite_annulus_compl :
    (∃ N, IsHomologyFinite ↥(univ ×ˢ {0} : Set (Circle × ℝ))ᶜ N) ∧
      eulerCharacteristic ↥(univ ×ˢ {0} : Set (Circle × ℝ))ᶜ = 0 := by
  have := (convex_Iio (0 : ℝ)).contractibleSpace ⟨-1, by norm_num⟩
  have := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
  have : IsEmpty ↥(Iio (0 : ℝ) ∩ Ioi 0) := ⟨fun x => lt_asymm (mem_Iio.1 x.2.1) x.2.2⟩
  have h1 := (IsHomologyFinite.union_of_isOpen (isOpen_Iio (a := (0 : ℝ))) (isOpen_Ioi (a := 0))
    isHomologyFinite_of_contractibleSpace isHomologyFinite_of_contractibleSpace
    (isHomologyFinite_of_isEmpty.mono zero_le_one)).1
  rw [Iio_union_Ioi] at h1
  obtain ⟨h2, h3⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero h1
  have e : (univ ×ˢ {0} : Set (Circle × ℝ))ᶜ = univ ×ˢ {0}ᶜ := by ext; simp
  let c : Circle × ↥({0}ᶜ : Set ℝ) ≃ₜ ↥(univ ×ˢ {0} : Set (Circle × ℝ))ᶜ :=
    ((Homeomorph.Set.univ Circle).symm.prodCongr (.refl _)).trans
      ((Homeomorph.Set.prod _ _).symm.trans (.setCongr e.symm))
  exact ⟨⟨_, h2.of_homeomorph c⟩, (eulerCharacteristic_eq_of_homeomorph c).symm.trans h3⟩

/-- **The Euler characteristic after surgery on curves.** -/
theorem eulerCharacteristic_surgery {S S' ι : Type} [TopologicalSpace S] [TopologicalSpace S']
    [T2Space S'] [Finite ι] {A : ι → Circle × ℝ → S} (hA : ∀ i, IsOpenEmbedding (A i))
    (hAd : Pairwise fun i k => Disjoint (range (A i)) (range (A k))) {C : Set S} (hC : IsClosed C)
    (hAC : ∀ i p, A i p ∈ C ↔ p.2 = 0) (hCA : C ⊆ ⋃ i, range (A i)) {d : ι × Bool → ℂ → S'}
    (hd : ∀ k, IsOpenEmbedding (d k))
    (hdd : Pairwise fun k l => Disjoint (range (d k)) (range (d l)))
    (h : ↥Cᶜ ≃ₜ ↥(range fun k => d k 0)ᶜ) (hS : ∃ N, IsHomologyFinite S N) :
    (∃ N, IsHomologyFinite S' N) ∧
      eulerCharacteristic S' = eulerCharacteristic S + 2 * Nat.card ι := by
  obtain ⟨hB, hB0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := ℝ))
  obtain ⟨-, ⟨N, hN⟩, h1⟩ := eulerCharacteristic_compl (C₀ := univ ×ˢ {0}) hA hAd hC
    (isClosed_univ.prod isClosed_singleton) (fun i p => by simp [hAC]) hCA ⟨_, hB⟩
    isHomologyFinite_annulus_compl.1 (.inl hS)
  obtain ⟨M, hM, hM0⟩ := isHomologyFinite_puncturedPlane
  have hP : ∀ k z, d k z ∈ (range fun k => d k 0) ↔ z ∈ ({0} : Set ℂ) := fun k z => by
    refine ⟨fun ⟨l, hl⟩ => ?_, fun hz => ⟨k, by rw [hz]⟩⟩
    obtain rfl : l = k := by_contra fun hne =>
      disjoint_left.1 (hdd hne) (mem_range_self 0) ⟨z, hl.symm⟩
    exact ((hd l).injective hl).symm
  obtain ⟨h2, -, h3⟩ := eulerCharacteristic_compl hd hdd (finite_range _).isClosed
    isClosed_singleton hP (range_subset_iff.2 fun k => mem_iUnion.2 ⟨k, mem_range_self _⟩)
    ⟨_, isHomologyFinite_of_contractibleSpace (X := ℂ)⟩ ⟨M, hM⟩ (.inr ⟨N, hN.of_homeomorph h⟩)
  refine ⟨h2, ?_⟩
  rw [h3, ← eulerCharacteristic_eq_of_homeomorph h, h1, hB0, isHomologyFinite_annulus_compl.2, hM0,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace ℂ, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  push_cast
  ring

/-- **A surface after surgery on curves is connected** if it is so off the curves. -/
theorem preconnectedSpace_surgery {S S' κ : Type*} [TopologicalSpace S] [TopologicalSpace S']
    {C : Set S} (hC : IsPreconnected Cᶜ) {d : κ → ℂ → S'} (hd : ∀ k, IsOpenEmbedding (d k))
    (hdd : Pairwise fun k l => Disjoint (range (d k)) (range (d l)))
    (h : ↥Cᶜ ≃ₜ ↥(range fun k => d k 0)ᶜ) : PreconnectedSpace S' := by
  have h1 : IsPreconnected (range fun k => d k 0)ᶜ := by
    have := isPreconnected_iff_preconnectedSpace.1 hC
    have h2 := isPreconnected_range (continuous_subtype_val.comp h.continuous)
    rwa [range_comp, h.surjective.range_eq, image_univ, Subtype.range_coe] at h2
  refine ⟨?_⟩
  convert h1.closure
  refine (eq_univ_of_forall fun y => ?_).symm
  by_cases hy : y ∈ range fun k => d k 0
  · obtain ⟨k, rfl⟩ := hy
    have h3 : (0 : ℂ) ∈ closure {0}ᶜ := by simp
    refine closure_mono ?_ (image_closure_subset_closure_image (hd k).continuous ⟨0, h3, rfl⟩)
    rintro _ ⟨z, hz, rfl⟩ ⟨l, hl⟩
    obtain rfl : l = k := by_contra fun hne =>
      disjoint_left.1 (hdd hne) (mem_range_self 0) ⟨z, hl.symm⟩
    exact hz ((hd l).injective hl).symm
  · exact subset_closure hy

end Surface
