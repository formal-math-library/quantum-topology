/-
The part of a framed link in a clopen piece of a manifold, and the skein relations over it.
-/
import Canon.Lemmas.Skein.DisjointSum
import Canon.Lemmas.Skein.BandFamilyOpens

/-!
# Framed links over a clopen piece of a manifold

For an open and closed subset `U` of an oriented manifold `M`, a framed link of `M` has a part in
`U`, a framed link of the manifold `U`.  A skein triple or a union with a trivial framed knot
whose coordinate ball meets `U` is one of `U`.

## Main results

* `Skein.FramedLink.exists_coe_eq_preimage_val`: the part of a framed link in `U`.
* `Skein.FramedLink.exists_coe_eq_image_val`: a framed link of `U` as a framed link of `M`.
* `Skein.IsSkeinTriple.preimage_val`, `Skein.IsTrivialUnion.preimage_val`: the relations over
  a clopen piece.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {U : TopologicalSpace.Opens M}

/-- A framed link has a part in each clopen piece of the manifold. -/
theorem FramedLink.exists_coe_eq_preimage_val [T2Space M] (L : FramedLink I M)
    (hU : IsClosed (U : Set M)) :
    ∃ K : FramedLink I U, (K : Set U) = Subtype.val ⁻¹' (L : Set M) := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL : (L : Set M) = bandSet b := hL
  obtain ⟨k, e, he, hmem, hsurj⟩ :=
    exists_enumeration_of_isClopen (fun i => (hb.1 i).continuous) ⟨hU, U.isOpen⟩
  obtain ⟨K, hK⟩ := FramedLink.exists_of_forall_mem_opens (hb.reindex he) hmem
  refine ⟨K, Set.ext fun x => ?_⟩
  rw [← Subtype.val_injective.mem_set_image (s := (K : Set U)), hK, mem_preimage, hL]
  constructor
  · rintro ⟨a, s, t, ht, h⟩
    exact ⟨e a, s, t, ht, h⟩
  · rintro ⟨i, s, t, ht, h⟩
    obtain ⟨a, rfl⟩ := hsurj i (s, t) (show b i (s, t) ∈ (U : Set M) by rw [h]; exact x.2)
    exact ⟨a, s, t, ht, h⟩

/-- A framed link of an open subset is a framed link of the manifold. -/
theorem FramedLink.exists_coe_eq_image_val [T2Space M] (K : FramedLink I U) :
    ∃ L : FramedLink I M, (L : Set M) = Subtype.val '' (K : Set U) := by
  obtain ⟨n, b, hb, -, hK⟩ := K.exists_bands_subtype_val
  exact ⟨⟨bandSet b, n, b, hb, rfl⟩, hK.symm⟩

omit [IsManifold I ∞ M] in
/-- A nonempty clopen subset is a smooth retract of the manifold. -/
theorem exists_contMDiff_retraction (hU : IsClosed (U : Set M)) (u₀ : U) :
    ∃ r : M → U, ContMDiff I I ∞ r ∧ ∀ x : U, r x = x := by
  classical
  refine ⟨fun x => if h : x ∈ U then ⟨x, h⟩ else u₀, ?_, fun x => dif_pos x.2⟩
  refine (ContMDiff.subtypeVal_comp_iff U _).1 fun x => ?_
  by_cases hx : x ∈ U
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    simp [show y ∈ U from hy]
  · refine (contMDiffAt_const (c := (u₀ : M))).congr_of_eventuallyEq ?_
    filter_upwards [hU.isOpen_compl.mem_nhds (show x ∈ (U : Set M)ᶜ from hx)] with y hy
    simp [show y ∉ U from hy]

/-- An oriented coordinate ball which meets a clopen piece at its centre is an oriented
coordinate ball of this piece. -/
theorem IsOrientedBall.exists_eq_val_comp {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall o φ) (hU : IsClosed (U : Set M)) (h0 : φ 0 ∈ U) :
    ∃ φ₁ : EuclideanSpace ℝ (Fin 3) → U,
      IsOrientedBall (o.restrictOpens U) φ₁ ∧ φ = Subtype.val ∘ φ₁ := by
  have hall : ∀ x, φ x ∈ (U : Set M) :=
    forall_mem_of_isClopen hφ.1.continuous ⟨hU, U.isOpen⟩ (x₀ := 0) h0
  let φ₁ : EuclideanSpace ℝ (Fin 3) → U := fun x => ⟨φ x, hall x⟩
  have hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ₁ :=
    (ContMDiff.subtypeVal_comp_iff U φ₁).1 hφ.1
  refine ⟨φ₁, ⟨hs, fun x => ?_, fun x hx y hy hxy => hφ.2.2 hx hy (congrArg Subtype.val hxy)⟩,
    rfl⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left (o.restrictOpens_preserves U (φ₁ x))
    (hφ.2.1 x) ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
    (hs.mdifferentiable (by simp) _)

/-- A skein triple lies over the clopen pieces of the manifold that contain its coordinate ball:
there is a centre such that for every clopen piece containing it the parts form a skein triple
and the links agree outside the piece. -/
theorem IsSkeinTriple.preimage_val {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    ∃ p : M, ∀ U : TopologicalSpace.Opens M, IsClosed (U : Set M) → p ∈ U →
      (∀ Kp K0 Ki : FramedLink I U, (Kp : Set U) = Subtype.val ⁻¹' (Lp : Set M) →
        (K0 : Set U) = Subtype.val ⁻¹' (L0 : Set M) →
        (Ki : Set U) = Subtype.val ⁻¹' (Li : Set M) →
        IsSkeinTriple (o.restrictOpens U) Kp K0 Ki) ∧
      (L0 : Set M) \ U = (Lp : Set M) \ U ∧ (Li : Set M) \ U = (Lp : Set M) \ U := by
  obtain ⟨φ, hφ, hdata⟩ := h
  refine ⟨φ 0, fun U hU h0 => ?_⟩
  obtain ⟨φ₁, hφ₁, rfl⟩ := hφ.exists_eq_val_comp hU h0
  obtain ⟨r, hr, hrj⟩ := exists_contMDiff_retraction (I := I) hU (φ₁ 0)
  have hcl : IsClopen (range (Subtype.val : U → M)) := by
    rw [Subtype.range_coe]
    exact ⟨hU, U.isOpen⟩
  refine ⟨fun Kp K0 Ki hp h0 hi => ⟨φ₁, hφ₁, skeinTriple_data_preimage contMDiff_subtype_val hr
    hrj hcl (fun x hx => (isInteriorPoint_opens_iff x).2 hx) hp h0 hi hdata⟩, ?_⟩
  have key : ∀ {S T : Set M}, S \ (Subtype.val ∘ φ₁) '' standardBall =
      T \ (Subtype.val ∘ φ₁) '' standardBall → T \ (U : Set M) = S \ (U : Set M) := by
    intro S T hST
    have hsub : (Subtype.val ∘ φ₁) '' standardBall ⊆ (U : Set M) := by
      rintro _ ⟨y, -, rfl⟩
      exact (φ₁ y).2
    ext x
    refine ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩
    · exact ((Set.ext_iff.1 hST x).2 ⟨hx.1, fun hb => hx.2 (hsub hb)⟩).1
    · exact ((Set.ext_iff.1 hST x).1 ⟨hx.1, fun hb => hx.2 (hsub hb)⟩).1
  exact ⟨key hdata.2.2.2.2.1, key hdata.2.2.2.2.2⟩

/-- A union with a trivial framed knot lies over the clopen pieces of the manifold that contain
its coordinate ball. -/
theorem IsTrivialUnion.preimage_val {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    ∃ p : M, ∀ U : TopologicalSpace.Opens M, IsClosed (U : Set M) → p ∈ U →
      (∀ K K' : FramedLink I U, (K : Set U) = Subtype.val ⁻¹' (L : Set M) →
        (K' : Set U) = Subtype.val ⁻¹' (L' : Set M) → IsTrivialUnion (o.restrictOpens U) K K') ∧
      (L' : Set M) \ U = (L : Set M) \ U := by
  obtain ⟨φ, hφ, hd, hL'⟩ := h
  refine ⟨φ 0, fun U hU h0 => ?_⟩
  obtain ⟨φ₁, hφ₁, rfl⟩ := hφ.exists_eq_val_comp hU h0
  refine ⟨fun K K' hK hK' => isTrivialUnion_preimage Subtype.val_injective hφ₁ hK hK' hd hL', ?_⟩
  rw [hL', union_sdiff_distrib, sdiff_eq_empty.2 (show (Subtype.val ∘ φ₁) '' standardAnnulus ⊆
    (U : Set M) by rintro _ ⟨y, -, rfl⟩; exact (φ₁ y).2), union_empty]

end Skein
