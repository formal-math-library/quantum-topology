import Canon.Lemmas.SingularHomology.TorusDegree
import Canon.Lemmas.SingularHomology.ZeroSetPairing

/-!
# The group ring valued pairing with a torus

Let a group `G` act on `Y`, let `c` be a chart on `Y` with closed zero set `Z` and let `h` map the
flat torus to `Y`.  If `h` meets the translates of `Z` at finitely many points `a i`, the `i`-th
in the translate by `g i`, with the signs `s i j` of the coordinates, then the pairing of the
image of the torus class with the translates of `Z` is `∑ i, (∏ j, s i j) g i`.

## Main definitions and results

* `AlgebraicTopology.ZeroSetChart.comap`: the pull back of a chart along a map.
* `AlgebraicTopology.ZeroSetChart.pairing_map_torusClass`: the pairing with a torus, for the
  functional that is one on the torus class seen at the origin.
-/

open CategoryTheory Set Topology

universe u v

namespace AlgebraicTopology.ZeroSetChart

section Comap

variable {X Y E : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] [Zero E]

/-- The pull back of a chart along a continuous map. -/
def comap (c : ZeroSetChart Y E) (h : C(X, Y)) : ZeroSetChart X E where
  nhd := h ⁻¹' c.nhd
  isOpen_nhd := c.isOpen_nhd.preimage h.continuous
  toMap := ⟨fun x => c.toMap ⟨h x, x.2⟩, by fun_prop⟩
  isClosed_zeroSet := by
    convert c.isClosed_zeroSet.preimage h.continuous using 1
    ext x
    constructor
    · rintro ⟨⟨x, hx⟩, h0, rfl⟩
      exact ⟨⟨h x, hx⟩, h0, rfl⟩
    · rintro ⟨⟨_, hy⟩, h0, rfl⟩
      exact ⟨⟨x, hy⟩, h0, rfl⟩

/-- The zero set of the pull back is the preimage of the zero set. -/
theorem zeroSet_comap (c : ZeroSetChart Y E) (h : C(X, Y)) :
    (c.comap h).zeroSet = h ⁻¹' c.zeroSet := by
  ext x
  constructor
  · rintro ⟨⟨x, hx⟩, h0, rfl⟩
    exact ⟨⟨h x, hx⟩, h0, rfl⟩
  · rintro ⟨⟨_, hy⟩, h0, rfl⟩
    exact ⟨⟨x, hy⟩, h0, rfl⟩

/-- The class of the pull back. -/
theorem localClass_comap (R : Type v) [CommRing R] (c : ZeroSetChart Y E) (h : C(X, Y)) (k : ℕ) :
    (c.comap h).localClass R k =
      HomologicalComplex.homologyMap (singularChainMap R h) k ≫ c.localClass R k :=
  (c.localClass_comp_map R (c.comap h) h (fun _ hx => hx) (fun _ => rfl)
    (fun x hx => (c.zeroSet_subset hx : h x ∈ c.nhd)) k).symm

end Comap

open Manifold.FlatTorus Manifold

/-- **The pairing with a torus.**  For the functional `ε` on the local homology of `ℝᵐ⁺¹` at zero
that is one on the torus class seen in the coordinates at the origin, the pairing of a chart with
the image of the torus class is the sum over the intersection points of their signs times the
translations at which they occur. -/
theorem pairing_map_torusClass {m : ℕ}
    {ε : relativeHomology ℤ (univ : Set (Fin (m + 1) → ℝ)) ({0}ᶜ : Set (Fin (m + 1) → ℝ))
        (subset_univ _) (m + 1) →ₗ[ℤ] ℤ}
    (hε : ε (((coordChart (param 0) (isOpenEmbedding_param 0)).localClass ℤ (m + 1)).hom
      (torusClass (m + 1))) = 1)
    {Y : Type} [TopologicalSpace Y] {G : Type} [Group G] [MulAction G Y]
    [ContinuousConstSMul G Y] (c : ZeroSetChart Y (Fin (m + 1) → ℝ))
    (hc : c.TranslatesLocallyFinite G) (h : C(FlatTorus (m + 1), Y)) {I : Type} [Fintype I]
    (a : I → FlatTorus (m + 1)) (g : I → G) (ha : Function.Injective a)
    (hnhd : ∀ i, (g i)⁻¹ • h (a i) ∈ c.nhd)
    (hZ : ∀ x (k : G), k⁻¹ • h x ∈ c.zeroSet → ∃ i, a i = x ∧ g i = k)
    (s : I → Fin (m + 1) → ℤˣ)
    (hs : ∀ i, ∀ᶠ y in 𝓝 (0 : Fin (m + 1) → ℝ),
      ∀ (hy : (g i)⁻¹ • h (param (a i) y) ∈ c.nhd) (j : Fin (m + 1)), y j ≠ 0 →
        0 < ((s i j : ℤ) : ℝ) * y j * c.toMap ⟨(g i)⁻¹ • h (param (a i) y), hy⟩ j) :
    c.pairing ℤ ε hc ((HomologicalComplex.homologyMap (singularChainMap ℤ h) (m + 1)).hom
        (torusClass (m + 1))) =
      ∑ i, MonoidAlgebra.single (g i) ((∏ j, s i j : ℤˣ) : ℤ) := by
  classical
  obtain ⟨ε₀, hε₀, rfl⟩ : ∃ ε₀ : relativeHomology ℤ (univ : Set (Fin (m + 1) → ℝ))
      ({0}ᶜ : Set (Fin (m + 1) → ℝ)) (subset_univ _) (m + 1) ≃ₗ[ℤ] ℤ,
      (∀ (c : ZeroSetChart (FlatTorus (m + 1)) (Fin (m + 1) → ℝ)) (I : Type) [Fintype I]
        [DecidableEq I] (a : I → FlatTorus (m + 1)), Function.Injective a → (∀ i, a i ∈ c.nhd) →
        (∀ x ∈ c.zeroSet, ∃ i, a i = x) → ∀ s : I → Fin (m + 1) → ℤˣ,
        (∀ i, ∀ᶠ y in 𝓝 (0 : Fin (m + 1) → ℝ), ∀ (hy : param (a i) y ∈ c.nhd) (j : Fin (m + 1)),
          y j ≠ 0 → 0 < ((s i j : ℤ) : ℝ) * y j * c.toMap ⟨param (a i) y, hy⟩ j) →
        ε₀ ((c.localClass ℤ (m + 1)).hom (torusClass (m + 1))) =
          ∑ i, ((∏ j, s i j : ℤˣ) : ℤ)) ∧ ε₀.toLinearMap = ε := by
    obtain ⟨ε₀, hε₀⟩ := exists_localClass_eq_sum_signs m
    have h1 := hε₀ (coordChart (param 0) (isOpenEmbedding_param 0)) Unit (fun _ => 0)
      (fun _ _ _ => rfl) (fun _ => ⟨0, param_zero _⟩)
      (fun x hx => ⟨(), by
        rw [zeroSet_coordChart, Set.mem_singleton_iff, param_zero] at hx
        exact hx.symm⟩) (fun _ _ => 1) (fun i => Filter.Eventually.of_forall fun y hy j hj => by
        rw [congrFun (coordChart_toMap_apply (param 0) (isOpenEmbedding_param 0) y hy) j]
        simpa using mul_self_pos.2 hj)
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_const_one,
      Units.val_one] at h1
    refine ⟨ε₀, hε₀, LinearMap.ext fun z => ?_⟩
    -- the torus class seen at the origin generates
    have hid : ε ∘ₗ ε₀.symm.toLinearMap = LinearMap.id := LinearMap.ext_ring (by
      rw [LinearMap.comp_apply]
      exact (congrArg ε (ε₀.symm_apply_eq.2 h1.symm)).trans hε)
    have := (LinearMap.congr_fun hid (ε₀ z)).symm
    simpa using this
  refine MonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  rw [coeff_pairing, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  let φ : C(FlatTorus (m + 1), Y) := (smulMap k⁻¹ : C(Y, Y)).comp h
  have hval : c.coeff ℤ ε₀.toLinearMap k
      ((HomologicalComplex.homologyMap (singularChainMap ℤ h) (m + 1)).hom (torusClass (m + 1))) =
      ε₀ (((c.comap φ).localClass ℤ (m + 1)).hom (torusClass (m + 1))) := by
    rw [localClass_comap, singularChainMap_comp, HomologicalComplex.homologyMap_comp,
      Category.assoc]
    rfl
  have hI : ∀ i : {i : I // g i = k}, a i ∈ (c.comap φ).nhd := fun ⟨i, hi⟩ => by
    show k⁻¹ • h (a i) ∈ c.nhd
    exact hi ▸ hnhd i
  rw [hval, hε₀ (c.comap φ) {i : I // g i = k} (fun i => a i)
    (fun i l hil => Subtype.ext (ha hil)) hI (fun x hx => ?_) (fun i => s i) (fun i => ?_)]
  · rw [← Finset.sum_subtype (Finset.univ.filter fun i => g i = k) (by simp)
      (fun i => (((∏ j, s i j : ℤˣ)) : ℤ)), Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  · rw [zeroSet_comap] at hx
    obtain ⟨i, hi, hik⟩ := hZ x k hx
    exact ⟨⟨i, hik⟩, hi⟩
  · obtain ⟨i, rfl⟩ := i
    exact hs i

end AlgebraicTopology.ZeroSetChart
