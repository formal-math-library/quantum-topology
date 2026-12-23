/-
Normal fields given by functions on several surfaces near holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphProper
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceField

/-!
# Fields given by functions on several surfaces

Let a section of the spinor line bundle be zero along disjoint surfaces that are graphs over
holomorphic curves. Its derivative along the normal discs turns a function with compact support on
these surfaces into a section of the line bundle over them, which extends to the whole space.

## Main result

* `SeibergWitten.VortexSurface.exists_isTestField_graphs`: the extension, constant on normal discs.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold
open MonopoleFloer Set SeibergWitten.LargeField Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

section Union

variable {M W : Type*} {n : ℕ} {C : Fin n → Parametrisation M} {f : (k : Fin n) → (C k).Domain → W}
  {F : (sumCurve (.refl _) C).Domain → ℂ}

/-- The support of a function on a union of curves. -/
private theorem tsupport_toSum (k : Fin n) : tsupport (fun z => F (toSum (.refl _) C k z)) =
    toSum (.refl _) C k ⁻¹' tsupport F :=
  (isOpenEmbedding_toSum.isOpenMap.preimage_closure_eq_closure_preimage
    isOpenEmbedding_toSum.continuous (Function.support F)).symm

private theorem forall_toSum {p : W → Prop} {q : W → Prop} {S : Set (sumCurve (.refl _) C).Domain}
    (h : ∀ z ∈ S, p (onSum (.refl _) f z) ∧ ∀ᶠ z' in 𝓝 z, q (onSum (.refl _) f z')) (k : Fin n) :
    ∀ z ∈ toSum (.refl _) C k ⁻¹' S, p (f k z) ∧ ∀ᶠ z' in 𝓝 z, q (f k z') :=
  fun _ hz => ⟨(h _ hz).1, isOpenEmbedding_toSum.continuous.continuousAt.eventually (h _ hz).2⟩

end Union

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)

include hu hu0 hv hv1 hσ hd

/-- The field of one surface. -/
private theorem exists_isTestField (C : NormalGraph α J (leftMul he v) E) {g : C.curve.Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.curve.interior) (hgs : tsupport g ⊆ C.curve.interior)
    (hgσ : ∀ z ∈ tsupport g, C.map z ∈ interior Ω ∧
      ∀ᶠ z' in 𝓝 z, σ (C.map z').1 (C.map z').2 = 0) :
    ∃ η : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧
      (∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y)) ∧
      (∀ z ∈ C.curve.interior, σ (C.map z).1 (C.map z).2 = 0 → η (C.map z).1 (C.map z).2 =
        discDeriv α J E C.curve C.frame σ C.function z (g z)) ∧
      ∀ t y, σ t y = 0 → (t, y) ∉ C.map '' tsupport g → η t y = 0 := by
  have := C.t2Space
  have := C.compactSpace
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  exact exists_isTestField_discDeriv hu hu0 hv hv1 hσ hd C.isFramedCurve C.contMDiffOn rfl hbox
    hcover (fun z hz => C.norm_function_lt hz) C.injOn hg hgs hgσ

variable {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)
  (hG : Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
    ((G j).map '' (G j).curve.interior))

include hG

/-- **Functions on the surfaces as normal fields.** -/
theorem exists_isTestField_graphs (hdc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖)) {Z : Set (ℝ × Y)}
    (hZΩ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ Z → p ∈ Ω) {g : (graphsCurve G).Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (graphsCurve G).interior)
    (hgs : tsupport g ⊆ (graphsCurve G).interior) (hgZ : ∀ z ∈ tsupport g,
      let W := onSum (.refl _) fun k => (G k).map
      W z ∈ Z ∩ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) :
    ∃ η : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧
      IsTestField (curveRegion σ d foot Z ∩ Ω) (spread σ d foot η) ∧
      (∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y)) ∧
      (∀ t y, σ t y = 0 → η t y ≠ 0 → (t, y) ∈
        (onSum (.refl _) fun k => (G k).map) '' tsupport g) ∧
      ∀ k, ∀ z ∈ (G k).curve.interior, σ ((G k).map z).1 ((G k).map z).2 = 0 →
        η ((G k).map z).1 ((G k).map z).2 =
          discDeriv α J E (G k).curve (G k).frame σ (G k).function z (g ⟨k, z⟩) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_discMap (v := fun _ => v) hdc
  -- the function on each surface
  obtain ⟨g', hg'⟩ : ∃ g' : (k : Fin n) → (G k).curve.Domain → ℂ, g' =
    fun k z => g (toSum (.refl _) (fun k => (G k).curve) k z) := ⟨_, rfl⟩
  have hts (k : Fin n) : tsupport (g' k) =
      toSum (.refl _) (fun k => (G k).curve) k ⁻¹' tsupport g :=
    hg' ▸ tsupport_toSum (C := fun k => (G k).curve) (F := g) k
  have hg's (k : Fin n) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g' k) (G k).curve.interior :=
    hg' ▸ contMDiffOn_sumCurve.1 hg k
  have hgi (k : Fin n) : tsupport (g' k) ⊆ (G k).curve.interior := fun z hz =>
    toSum_mem_interior.1 (hgs ((hts k).le hz))
  have hgσ (k : Fin n) : ∀ z ∈ tsupport (g' k), (G k).map z ∈ Z ∩ interior Ω ∧
      ∀ᶠ z' in 𝓝 z, σ ((G k).map z').1 ((G k).map z').2 = 0 := by
    rw [hts k]
    exact forall_toSum (p := (· ∈ Z ∩ interior Ω)) (q := fun p : ℝ × Y => σ p.1 p.2 = 0) hgZ k
  choose η hη hηv hηg hη0 using fun k => exists_isTestField hu hu0 hv hv1 hσ hd (G k) (hg's k)
    (hgi k) fun z hz => ⟨(hgσ k z hz).1.2, (hgσ k z hz).2⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ⋃ k, (G k).map '' tsupport (g' k) := ⟨_, rfl⟩
  have hNc : IsCompact N := hN ▸ isCompact_iUnion fun k =>
    have := (G k).compactSpace
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((G k).contMDiffOn_map.continuousOn.mono (hgi k))
  have hNp {q : ℝ × Y → Prop} (h : ∀ k, ∀ z ∈ tsupport (g' k), q ((G k).map z)) : ∀ p ∈ N, q p := by
    rw [hN]
    exact fun p hp => by
      obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hp
      exact h k z hz
  have hNZ : N ⊆ Z := hNp (q := (· ∈ Z)) fun k z hz => (hgσ k z hz).1.1
  have hηN (t : ℝ) (y : Y) (h0 : σ t y = 0) (h : ∑ k, η k t y ≠ 0) : (t, y) ∈ N := by
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [hN]
    exact mem_iUnion.2 ⟨k, by_contra fun h1 => hk (hη0 k t y h0 h1)⟩
  refine ⟨fun t y => ∑ k, η k t y, .sum hη, ?_, fun t y => ?_, fun t y h0 h => ?_,
    fun k z hz h0 => ?_⟩
  · exact isTestField_spread hσ.contMDiff hσ.imQ_mul hn hn1 (hv.comp contMDiff_snd) (fun _ => hv1)
      hd hD0 hD (IsTestField.sum hη).1 hNc (hNp fun k z hz => hσ.mem_regularSet hn1 (fun _ => hv1)
        (interior_subset (hgσ k z hz).1.2) (hgσ k z hz).2.self_of_nhds) hηN
          fun p hp h => ⟨fun _ => hNZ h, hZΩ p hp (hNZ h)⟩
  · rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hηv k t y
  · obtain ⟨k, z, hz, h1⟩ := mem_iUnion.1 (hN.le (hηN t y h0 h))
    exact ⟨toSum (.refl _) (fun k => (G k).curve) k z, (hts k).le hz, h1⟩
  · refine (Finset.sum_eq_single k (fun j _ hj => hη0 j _ _ h0 fun h => ?_)
      fun h => absurd (Finset.mem_univ k) h).trans ((hηg k z hz h0).trans (by rw [hg']; rfl))
    exact (hG hj).le_bot ⟨image_mono (hgi j) h, mem_image_of_mem _ hz⟩

end SeibergWitten.VortexSurface
