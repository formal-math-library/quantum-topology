import Canon.Models.ImageFinite
import Canon.Models.ImageChase
import Canon.Models.MayerVietorisNatural
import Mathlib.Geometry.Manifold.Instances.Sphere

open CategoryTheory Limits Set Topology MayerVietorisExact MayerVietorisNatural Module

noncomputable section

namespace EulerCharModels

section Levels

variable {M : Type} [TopologicalSpace M]

def traceVal (Y S : Set M) : C(↥(trace Y S), ↥S) :=
  ⟨fun x => ⟨x.1.1, x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def traceInterVal (A B : Set M) : C(↥(trace (A ∪ B) A ∩ trace (A ∪ B) B), ↥(A ∩ B)) :=
  ⟨fun x => ⟨x.1.1, x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def interToTrace (A B : Set M) : C(↥(A ∩ B), ↥(trace (A ∪ B) A ∩ trace (A ∪ B) B)) :=
  ⟨fun y => ⟨⟨y.1, Or.inl y.2.1⟩, y.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

theorem toSpace_trace_inclH (k : ℕ) {Y S U : Set M} (hYU : Y ⊆ U) (hSU : S ⊆ U) :
    toSpace ℚ k (trace Y S) ≫ inclH ℚ k hYU =
      (FR ℚ k).map (TopCat.ofHom (traceVal Y S)) ≫ inclH ℚ k hSU := by
  have e : (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of ↥(trace Y S) ⟶ TopCat.of Y) ≫
        TopCat.ofHom ⟨inclusion hYU, continuous_inclusion hYU⟩ =
      TopCat.ofHom (traceVal Y S) ≫ TopCat.ofHom ⟨inclusion hSU, continuous_inclusion hSU⟩ := rfl
  exact ((FR ℚ k).map_comp _ _).symm.trans
    ((congrArg (FR ℚ k).map e).trans ((FR ℚ k).map_comp _ _))

theorem mapH_inter_eq (k : ℕ) {A B A' B' : Set M} (hA : A ⊆ A') (hB : B ⊆ B') :
    mapH ℚ k (unionIncl hA hB) ((mapsTo_trace hA hB hA).inter_inter (mapsTo_trace hA hB hB)) =
      (FR ℚ k).map (TopCat.ofHom (traceInterVal A B)) ≫ inclH ℚ k (inter_subset_inter hA hB) ≫
        (FR ℚ k).map (TopCat.ofHom (interToTrace A' B')) := by
  have e : restrictHom (unionIncl hA hB)
      ((mapsTo_trace hA hB hA).inter_inter (mapsTo_trace hA hB hB)) =
      TopCat.ofHom (traceInterVal A B) ≫ TopCat.ofHom ⟨inclusion (inter_subset_inter hA hB),
        continuous_inclusion _⟩ ≫ TopCat.ofHom (interToTrace A' B') := rfl
  exact (congrArg (FR ℚ k).map e).trans (((FR ℚ k).map_comp _ _).trans
    (congrArg (_ ≫ ·) ((FR ℚ k).map_comp _ _)))

theorem inclH_mvSum {Y₁ Y₂ U : Set M} (hU₁ : Y₁ ⊆ U) (hU₂ : Y₂ ⊆ U) (k : ℕ)
    (p : H ℚ k ↥(trace (Y₁ ∪ Y₂) Y₁) × H ℚ k ↥(trace (Y₁ ∪ Y₂) Y₂)) :
    (inclH ℚ k (union_subset hU₁ hU₂)).hom (mvSum ℚ (trace _ Y₁) (trace _ Y₂) k p) =
      (inclH ℚ k hU₁).hom (((FR ℚ k).map (TopCat.ofHom (traceVal _ Y₁))).hom p.1) +
        (inclH ℚ k hU₂).hom (((FR ℚ k).map (TopCat.ofHom (traceVal _ Y₂))).hom p.2) := by
  rw [mvSum, LinearMap.coprod_apply, map_add]
  exact congrArg₂ (· + ·)
    (congrArg (fun ψ => ModuleCat.Hom.hom ψ p.1) (toSpace_trace_inclH k _ hU₁))
    (congrArg (fun ψ => ModuleCat.Hom.hom ψ p.2) (toSpace_trace_inclH k _ hU₂))

theorem finiteDimensional_range_comp₃ {P Q S T : ModuleCat ℚ} (a : P ⟶ Q) (b : Q ⟶ S)
    (c : S ⟶ T) [FiniteDimensional ℚ (LinearMap.range b.hom)] :
    FiniteDimensional ℚ (LinearMap.range (a ≫ b ≫ c).hom) := by
  have : FiniteDimensional ℚ (LinearMap.range (b ≫ c).hom) := by
    rw [ModuleCat.hom_comp, LinearMap.range_comp]
    infer_instance
  rw [ModuleCat.hom_comp]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

theorem hasFiniteImage_union_of_levels {V₁ V₂ V'₁ V'₂ U : Set M} (hV₁ : IsOpen V₁)
    (hV₂ : IsOpen V₂) (hV'₁ : IsOpen V'₁) (hV'₂ : IsOpen V'₂) (h₁ : V₁ ⊆ V'₁) (h₂ : V₂ ⊆ V'₂)
    (hU₁ : V'₁ ⊆ U) (hU₂ : V'₂ ⊆ U) {n₁ n₂ n₁₂ : ℕ} (f₁ : HasFiniteImage hU₁ n₁)
    (f₂ : HasFiniteImage hU₂ n₂) (f₁₂ : HasFiniteImage (inter_subset_inter h₁ h₂) n₁₂) :
    HasFiniteImage ((union_subset_union h₁ h₂).trans (union_subset hU₁ hU₂))
      (max (max n₁ n₂) (n₁₂ + 1)) := by
  intro k
  have hcomp := (inclH_comp k (union_subset_union h₁ h₂) (union_subset hU₁ hU₂)).symm
  have hrange : LinearMap.range (inclH ℚ k ((union_subset_union h₁ h₂).trans
      (union_subset hU₁ hU₂))).hom = (LinearMap.range (inclH ℚ k
        (union_subset_union h₁ h₂)).hom).map (inclH ℚ k (union_subset hU₁ hU₂)).hom := by
    rw [hcomp, ModuleCat.hom_comp, LinearMap.range_comp]
  have := (f₁ k).1
  have := (f₂ k).1
  have hT : ∀ p, (inclH ℚ k (union_subset hU₁ hU₂)).hom
      (mvSum ℚ (trace (V'₁ ∪ V'₂) V'₁) (trace _ V'₂) k p) ∈
      LinearMap.range (inclH ℚ k hU₁).hom ⊔ LinearMap.range (inclH ℚ k hU₂).hom := fun p => by
    rw [inclH_mvSum hU₁ hU₂ k p]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  cases k with
  | zero =>
    refine ⟨?_, fun hk => absurd ((le_max_right _ _).trans hk) (Nat.not_succ_le_zero _)⟩
    rw [hrange]
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (inclH ℚ 0 hU₁).hom ⊔
      LinearMap.range (inclH ℚ 0 hU₂).hom) (fun y hy => ?_)
    obtain ⟨b, -, rfl⟩ := Submodule.mem_map.1 hy
    obtain ⟨p, rfl⟩ := mvSum_zero_surjective ℚ _ _ (isCover_union hV'₁ hV'₂) b
    exact hT p
  | succ j =>
    have hnat := mvδ_natural_incl ℚ j h₁ h₂ (isCover_union hV₁ hV₂) (isCover_union hV'₁ hV'₂)
    have hex := mv_exact_space ℚ _ _ (isCover_union hV'₁ hV'₂) j
    have := (f₁₂ j).1
    have hδ : ∀ x, mvδ ℚ _ _ (isCover_union hV'₁ hV'₂) j
        ((inclH ℚ (j + 1) (union_subset_union h₁ h₂)).hom x) =
        (mapH ℚ j (unionIncl h₁ h₂) _).hom (mvδ ℚ _ _ (isCover_union hV₁ hV₂) j x) :=
      fun x => (LinearMap.congr_fun hnat x).symm
    refine ⟨?_, fun hk => ?_⟩
    · rw [hrange]
      have : FiniteDimensional ℚ ((LinearMap.range (inclH ℚ (j + 1)
          (union_subset_union h₁ h₂)).hom).map (mvδ ℚ _ _ (isCover_union hV'₁ hV'₂) j)) := by
        rw [← LinearMap.range_comp]
        have := finiteDimensional_range_comp₃ ((FR ℚ j).map (TopCat.ofHom (traceInterVal V₁ V₂)))
          (inclH ℚ j (inter_subset_inter h₁ h₂))
          ((FR ℚ j).map (TopCat.ofHom (interToTrace V'₁ V'₂)))
        refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range
          ((FR ℚ j).map (TopCat.ofHom (traceInterVal V₁ V₂)) ≫ inclH ℚ j (inter_subset_inter h₁ h₂)
            ≫ (FR ℚ j).map (TopCat.ofHom (interToTrace V'₁ V'₂))).hom) (fun y hy => ?_)
        obtain ⟨x, rfl⟩ := hy
        rw [LinearMap.comp_apply, hδ, mapH_inter_eq]
        exact ⟨_, rfl⟩
      refine finiteDimensional_map_of_chase _ (mvδ ℚ _ _ (isCover_union hV'₁ hV'₂) j) _
        (LinearMap.range (inclH ℚ (j + 1) hU₁).hom ⊔ LinearMap.range (inclH ℚ (j + 1) hU₂).hom)
        (fun b _ hb0 => ?_)
      obtain ⟨p, rfl⟩ := (hex b).1 hb0
      exact hT p
    · have hn₁ : n₁ ≤ j + 1 := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
      have hn₂ : n₂ ≤ j + 1 := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
      have hn₁₂ : n₁₂ ≤ j := Nat.le_of_succ_le_succ ((le_max_right _ _).trans hk)
      have hzero : mapH ℚ j (unionIncl h₁ h₂)
          ((mapsTo_trace h₁ h₂ h₁).inter_inter (mapsTo_trace h₁ h₂ h₂)) = 0 := by
        rw [mapH_inter_eq, (f₁₂ j).2 hn₁₂, zero_comp, comp_zero]
      rw [hcomp]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
      obtain ⟨p, hp⟩ := (hex _).1 ((hδ x).trans (by rw [hzero, ModuleCat.hom_zero]; rfl))
      rw [← hp, inclH_mvSum hU₁ hU₂, (f₁ (j + 1)).2 hn₁, (f₂ (j + 1)).2 hn₂,
        ModuleCat.hom_zero, ModuleCat.hom_zero, LinearMap.zero_apply, LinearMap.zero_apply,
        add_zero]

end Levels

section Union

variable {M : Type} [TopologicalSpace M] [T2Space M]

theorem ImageFinite.union {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h₁ : ImageFinite K₁) (h₂ : ImageFinite K₂) (h₁₂ : ImageFinite (K₁ ∩ K₂)) :
    ImageFinite (K₁ ∪ K₂) := by
  intro U hU hKU
  obtain ⟨V'₁, hV'₁, hKV'₁, hU₁, n₁, f₁⟩ := h₁ U hU (subset_union_left.trans hKU)
  obtain ⟨V'₂, hV'₂, hKV'₂, hU₂, n₂, f₂⟩ := h₂ U hU (subset_union_right.trans hKU)
  obtain ⟨W, hW, hKW, hWV', n₁₂, f₁₂⟩ :=
    h₁₂ (V'₁ ∩ V'₂) (hV'₁.inter hV'₂) (inter_subset_inter hKV'₁ hKV'₂)
  obtain ⟨V₁, V₂, hV₁, hV₂, hKV₁, hKV₂, hV₁V'₁, hV₂V'₂, hV₁₂⟩ :=
    exists_shrink hK₁ hK₂ hV'₁ hV'₂ hW hKV'₁ hKV'₂ hKW
  exact ⟨V₁ ∪ V₂, hV₁.union hV₂, union_subset_union hKV₁ hKV₂, _, _,
    hasFiniteImage_union_of_levels hV₁ hV₂ hV'₁ hV'₂ hV₁V'₁ hV₂V'₂ hU₁ hU₂ f₁ f₂
      (f₁₂.comp_left hV₁₂)⟩

end Union

section Theorem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

theorem imageFinite_biUnion (I : ModelWithCorners ℝ E H) (K : M → Set M)
    (hK : ∀ x, IsCompact (K x)) (hKx : ∀ x, K x ⊆ (chartAt H x).source) (s : Finset M) :
    ImageFinite (⋃ x ∈ s, K x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (⋃ x ∈ (∅ : Finset M), K x) = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 hy
      exact Finset.notMem_empty x hx
    rw [he]
    exact imageFinite_empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    have hs : IsCompact (⋃ x ∈ s, K x) := s.isCompact_biUnion fun x _ => hK x
    exact ImageFinite.union (hK a) hs (chartStep I a (hK a) (hKx a)) ih
      (chartStep I a ((hK a).inter_right hs.isClosed) (inter_subset_left.trans (hKx a)))

theorem exists_hasFiniteHomology_of_compact (I : ModelWithCorners ℝ E H) [CompactSpace M] :
    ∃ n, HasFiniteHomology M n := by
  choose K hK hxK hKx using fun x : M =>
    exists_compact_subset (chartAt H x).open_source (mem_chart_source H x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun x => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, hxK x⟩
  have hcov : (⋃ x ∈ t, K x) = univ :=
    eq_univ_of_univ_subset (ht.trans (iUnion₂_mono fun x _ => interior_subset))
  refine hasFiniteHomology_of_imageFinite_univ ?_
  rw [← hcov]
  exact imageFinite_biUnion I K hK hKx t

end Theorem

section Closed

theorem exists_hasFiniteHomology_of_closed (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] [T2Space M] :
    ∃ m, HasFiniteHomology M m :=
  exists_hasFiniteHomology_of_compact (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))

end Closed

section Tests

theorem exists_hasFiniteHomology_unitInterval_of_compact :
    ∃ n, HasFiniteHomology unitInterval n :=
  exists_hasFiniteHomology_of_compact (modelWithCornersEuclideanHalfSpace 1)

theorem exists_hasFiniteHomology_circle : ∃ n, HasFiniteHomology Circle n :=
  exists_hasFiniteHomology_of_closed 1 Circle

theorem exists_hasFiniteHomology_square :
    ∃ n, HasFiniteHomology (unitInterval × unitInterval) n :=
  exists_hasFiniteHomology_of_compact
    ((modelWithCornersEuclideanHalfSpace 1).prod (modelWithCornersEuclideanHalfSpace 1))

theorem exists_hasFiniteHomology_sphere_two :
    ∃ n, HasFiniteHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) n :=
  exists_hasFiniteHomology_of_closed 2 _

end Tests

end EulerCharModels
