/-
The Kauffman bracket skein module of a disjoint union of manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Skein.Functoriality
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The skein module of a disjoint union

For two oriented manifolds `M₁`, `M₂` with the same model, the Kauffman bracket skein module of
the disjoint union `M₁ ⊕ M₂`, oriented by `Manifold.Orientation.sum`, is the tensor product of
the skein modules of `M₁` and `M₂`: a framed link of `M₁ ⊕ M₂` is the union of a framed link of
`M₁` and a framed link of `M₂`, and its class corresponds to the tensor product of their
classes.  The point is that bands, isotopies of bands and coordinate balls are connected, so each
lies in one summand.

## Main definitions and results

* `Skein.FramedLink.inlPart`, `Skein.FramedLink.inrPart`: the parts of a framed link of
  `M₁ ⊕ M₂` in the two summands; `Skein.FramedLink.IsotopicB.inlPart`,
  `Skein.FramedLink.IsotopicB.inrPart`: isotopic links have isotopic parts.
* `Skein.IsOrientedBall.sum_cases`, `Skein.IsSkeinTriple.sum_cases`,
  `Skein.IsTrivialUnion.sum_cases`: a coordinate ball, a skein triple, a union with a trivial
  framed knot of `M₁ ⊕ M₂` lives in one of the summands.
* `Skein.SkeinModule.sumEquiv o₁ o₂ R A`: the linear equivalence between
  `SkeinModule o₁ R A ⊗[R] SkeinModule o₂ R A` and `SkeinModule (o₁.sum o₂) R A`, with its value
  `Skein.SkeinModule.sumEquiv_tmul_mk` on the tensor product of the classes of two framed links.
-/

open Set Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Skein

/-! ### Corestriction of bands to a clopen retract -/

section Retract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {j : M → N} {r : N → M}

/-- A continuous map of a connected space which takes one value in a clopen set takes all its
values in this set. -/
theorem forall_mem_of_isClopen {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → N}
    (hf : Continuous f) {S : Set N} (hS : IsClopen S) {x₀ : X} (h : f x₀ ∈ S) (x : X) :
    f x ∈ S := by
  rcases isClopen_iff.1 (hS.preimage hf) with h2 | h2
  · exact absurd (show x₀ ∈ f ⁻¹' S from h) (by rw [h2]; exact Set.notMem_empty _)
  · exact (h2 ▸ Set.mem_univ x : x ∈ f ⁻¹' S)

/-- Among finitely many continuous maps of a connected space, those which meet a given clopen set
lie in it, and they can be enumerated. -/
theorem exists_enumeration_of_isClopen {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {n : ℕ} {g : Fin n → X → N} (hg : ∀ i, Continuous (g i)) {S : Set N} (hS : IsClopen S) :
    ∃ (k : ℕ) (e : Fin k → Fin n), Injective e ∧ (∀ a x, g (e a) x ∈ S) ∧
      ∀ i x, g i x ∈ S → ∃ a, e a = i := by
  classical
  let T := {i : Fin n // ∃ x, g i x ∈ S}
  refine ⟨Fintype.card T, fun a => ((Fintype.equivFin T).symm a).1, fun a a' h => ?_,
    fun a x => ?_, fun i x hx => ⟨Fintype.equivFin T ⟨i, x, hx⟩, ?_⟩⟩
  · exact (Fintype.equivFin T).symm.injective (Subtype.ext h)
  · obtain ⟨x₀, hx₀⟩ := ((Fintype.equivFin T).symm a).2
    exact forall_mem_of_isClopen (hg _) hS hx₀ x
  · simp

/-- The bands of a family which lie in the range of a map `j` with a smooth one-sided inverse
`r` form a family of bands of the source of `j`. -/
theorem IsBandFamily.corestrict {n k : ℕ} {b : Fin n → ℝ × ℝ → N} (hb : IsBandFamily J b)
    (hj : ContMDiff I J ∞ j) (hr : ContMDiff J I ∞ r)
    (hint : ∀ x, J.IsInteriorPoint (j x) → I.IsInteriorPoint x) {e : Fin k → Fin n}
    (he : Injective e) (hjr : ∀ a p, j (r (b (e a) p)) = b (e a) p) :
    IsBandFamily I fun a => r ∘ b (e a) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  refine ⟨fun a => hr.comp (h1 (e a)), fun a s t => ?_, fun a s t ht => ?_,
    fun a a' s t s' t' ht ht' h => ?_, fun a s t ht => hint _ ?_⟩
  · simp only [comp_apply, h2]
  · have hcomp : b (e a) = j ∘ (r ∘ b (e a)) := by
      funext p
      exact (hjr a p).symm
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (r ∘ b (e a)) (s, t) :=
      ((hr.comp (h1 (e a))).mdifferentiable (by simp)) _
    have hdj : MDifferentiableAt I J j ((r ∘ b (e a)) (s, t)) := (hj.mdifferentiable (by simp)) _
    have h3' := h3 (e a) s t ht
    rw [hcomp, mfderiv_comp (s, t) hdj hd] at h3'
    exact Function.Injective.of_comp h3'
  · have h' : b (e a) (s, t) = b (e a') (s', t') := by
      rw [← hjr a (s, t), ← hjr a' (s', t')]
      exact congrArg j h
    obtain ⟨h6, h7, h8⟩ := h4 (e a) (e a') s t s' t' ht ht' h'
    exact ⟨he h6, h7, h8⟩
  · change J.IsInteriorPoint (j (r (b (e a) (s, t))))
    rw [hjr]
    exact h5 (e a) s t ht

omit [TopologicalSpace M] [TopologicalSpace N] in
/-- The set swept out by the bands of a family lying in the range of `j`, pulled back to the
source of `j`, is the preimage of the set swept out by the whole family. -/
theorem bandSet_corestrict {n k : ℕ} {b : Fin n → ℝ × ℝ → N} (hrj : ∀ x, r (j x) = x)
    {e : Fin k → Fin n} (hjr : ∀ a p, j (r (b (e a) p)) = b (e a) p)
    (hsurj : ∀ i p, b i p ∈ range j → ∃ a, e a = i) :
    bandSet (fun a => r ∘ b (e a)) = j ⁻¹' bandSet b := by
  ext x
  constructor
  · rintro ⟨a, s, t, ht, rfl⟩
    exact ⟨e a, s, t, ht, (hjr a (s, t)).symm⟩
  · rintro ⟨i, s, t, ht, h⟩
    obtain ⟨a, rfl⟩ := hsurj i (s, t) ⟨x, h.symm⟩
    refine ⟨a, s, t, ht, ?_⟩
    change r (b (e a) (s, t)) = x
    rw [h, hrj]

/-- The preimage of a framed link under a map `j` with clopen range and a smooth left inverse is
swept out by bands. -/
theorem FramedLink.exists_bands_preimage (L : FramedLink J N) (hj : ContMDiff I J ∞ j)
    (hr : ContMDiff J I ∞ r) (hrj : ∀ x, r (j x) = x) (hcl : IsClopen (range j))
    (hint : ∀ x, J.IsInteriorPoint (j x) → I.IsInteriorPoint x) :
    ∃ (k : ℕ) (b₁ : Fin k → ℝ × ℝ → M), IsBandFamily I b₁ ∧ j ⁻¹' (L : Set N) = bandSet b₁ := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL : (L : Set N) = bandSet b := hL
  obtain ⟨k, e, he, hmem, hsurj⟩ :=
    exists_enumeration_of_isClopen (fun i => (hb.1 i).continuous) hcl
  have hjr : ∀ a p, j (r (b (e a) p)) = b (e a) p := fun a p => by
    obtain ⟨x, hx⟩ := hmem a p
    rw [← hx, hrj]
  exact ⟨k, fun a => r ∘ b (e a), hb.corestrict hj hr hint he hjr,
    by rw [hL, bandSet_corestrict hrj hjr hsurj]⟩

/-- An isotopy of bands between two framed links restricts to an isotopy of bands between their
preimages under a map `j` with clopen range and a smooth left inverse. -/
theorem FramedLink.BandIsotopic.preimage {L L' : FramedLink J N} (h : L.BandIsotopic L')
    (hj : ContMDiff I J ∞ j) (hr : ContMDiff J I ∞ r) (hrj : ∀ x, r (j x) = x)
    (hcl : IsClopen (range j)) (hint : ∀ x, J.IsInteriorPoint (j x) → I.IsInteriorPoint x)
    {L₁ L₁' : FramedLink I M} (h₁ : (L₁ : Set M) = j ⁻¹' (L : Set N))
    (h₁' : (L₁' : Set M) = j ⁻¹' (L' : Set N)) : L₁.BandIsotopic L₁' := by
  obtain ⟨n, F, hF, hband, hL, hL'⟩ := h
  obtain ⟨k, e, he, hmem, hsurj⟩ := exists_enumeration_of_isClopen
    (g := fun (i : Fin n) (q : ℝ × ℝ × ℝ) => F q.1 i q.2) (fun i => (hF i).continuous) hcl
  have hjr : ∀ u a p, j (r (F u (e a) p)) = F u (e a) p := fun u a p => by
    obtain ⟨x, hx⟩ := hmem a (u, p)
    simp only at hx
    rw [← hx, hrj]
  refine ⟨k, fun u a => r ∘ F u (e a), fun a => hr.comp (hF (e a)),
    fun u hu => (hband u hu).corestrict hj hr hint he (hjr u), ?_, ?_⟩
  · rw [h₁, hL, bandSet_corestrict hrj (hjr 0) fun i p hp => hsurj i (0, p) hp]
  · rw [h₁', hL', bandSet_corestrict hrj (hjr 1) fun i p hp => hsurj i (1, p) hp]

end Retract

/-! ### Pulling back skein triples and trivial unions -/

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {j : M → N} {r : N → M}

omit [TopologicalSpace M] [TopologicalSpace N] in
/-- Two sets which agree outside a set `B` have the same preimage under a map whose range does
not meet `B`. -/
theorem preimage_eq_of_diff_eq {S T B : Set N} (h : S \ B = T \ B)
    (hB : Disjoint B (range j)) : j ⁻¹' S = j ⁻¹' T := by
  ext x
  have hx : j x ∉ B := fun hb => Set.disjoint_left.1 hB hb ⟨x, rfl⟩
  have h' := Set.ext_iff.1 h (j x)
  simp only [Set.mem_sdiff, hx, not_false_eq_true, and_true] at h'
  exact h'

/-- The data of a skein triple of `N` around a coordinate ball `j ∘ φ₁` in the range of `j` pull
back to the data of a skein triple of `M` around the ball `φ₁`: here `j` has clopen range and a
smooth left inverse `r`, and the three framed links of `M` are the preimages of the three framed
links of `N`. -/
theorem skeinTriple_data_preimage (hj : ContMDiff I J ∞ j) (hr : ContMDiff J I ∞ r)
    (hrj : ∀ x, r (j x) = x) (hcl : IsClopen (range j))
    (hint : ∀ x, J.IsInteriorPoint (j x) → I.IsInteriorPoint x)
    {φ₁ : EuclideanSpace ℝ (Fin 3) → M} {Lp L0 Li : FramedLink J N} {Lp₁ L0₁ Li₁ : FramedLink I M}
    (hp : (Lp₁ : Set M) = j ⁻¹' (Lp : Set N)) (h0 : (L0₁ : Set M) = j ⁻¹' (L0 : Set N))
    (hi : (Li₁ : Set M) = j ⁻¹' (Li : Set N))
    (h : (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → N), IsBandFamily J b ∧ (Lp : Set N) = bandSet b ∧
        IsCrossStrip b (j ∘ φ₁) overStrip ∧ IsCrossStrip b (j ∘ φ₁) underStrip) ∧
      (Lp : Set N) ∩ (j ∘ φ₁) '' standardBall = (j ∘ φ₁) '' (crossingTangle ∩ standardBall) ∧
      (L0 : Set N) ∩ (j ∘ φ₁) '' standardBall = (j ∘ φ₁) '' (zeroSmoothing ∩ standardBall) ∧
      (Li : Set N) ∩ (j ∘ φ₁) '' standardBall = (j ∘ φ₁) '' (inftySmoothing ∩ standardBall) ∧
      (Lp : Set N) \ (j ∘ φ₁) '' standardBall = (L0 : Set N) \ (j ∘ φ₁) '' standardBall ∧
      (Lp : Set N) \ (j ∘ φ₁) '' standardBall = (Li : Set N) \ (j ∘ φ₁) '' standardBall) :
    (∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (Lp₁ : Set M) = bandSet b ∧
        IsCrossStrip b φ₁ overStrip ∧ IsCrossStrip b φ₁ underStrip) ∧
      (Lp₁ : Set M) ∩ φ₁ '' standardBall = φ₁ '' (crossingTangle ∩ standardBall) ∧
      (L0₁ : Set M) ∩ φ₁ '' standardBall = φ₁ '' (zeroSmoothing ∩ standardBall) ∧
      (Li₁ : Set M) ∩ φ₁ '' standardBall = φ₁ '' (inftySmoothing ∩ standardBall) ∧
      (Lp₁ : Set M) \ φ₁ '' standardBall = (L0₁ : Set M) \ φ₁ '' standardBall ∧
      (Lp₁ : Set M) \ φ₁ '' standardBall = (Li₁ : Set M) \ φ₁ '' standardBall := by
  obtain ⟨⟨n, b, hb, hLb, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
  obtain ⟨k, e, he, hmem, hsurj⟩ :=
    exists_enumeration_of_isClopen (fun i => (hb.1 i).continuous) hcl
  have hjr : ∀ a p, j (r (b (e a) p)) = b (e a) p := fun a p => by
    obtain ⟨x, hx⟩ := hmem a p
    rw [← hx, hrj]
  have hjinj : Injective j := LeftInverse.injective hrj
  have himage : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), j ⁻¹' ((j ∘ φ₁) '' S) = φ₁ '' S :=
    fun S => by rw [Set.image_comp, Set.preimage_image_eq _ hjinj]
  have hcross : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsCrossStrip b (j ∘ φ₁) σ →
      IsCrossStrip (fun a => r ∘ b (e a)) φ₁ σ := by
    rintro σ ⟨i, t₀, c, ε, hc, hε, h⟩
    obtain ⟨a, rfl⟩ := hsurj i (t₀ + c * 0, ε * 0) ⟨φ₁ (σ (0, 0)),
      (h 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩).symm⟩
    refine ⟨a, t₀, c, ε, hc, hε, fun t ht s hs => ?_⟩
    change r (b (e a) (t₀ + c * t, ε * s)) = φ₁ (σ (t, s))
    rw [h t ht s hs]
    exact hrj _
  refine ⟨⟨k, fun a => r ∘ b (e a), hb.corestrict hj hr hint he hjr,
    by rw [hp, hLb, bandSet_corestrict hrj hjr hsurj], hcross _ hover, hcross _ hunder⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, ← himage standardBall, ← Set.preimage_inter, e1, himage]
  · rw [h0, ← himage standardBall, ← Set.preimage_inter, e2, himage]
  · rw [hi, ← himage standardBall, ← Set.preimage_inter, e3, himage]
  · rw [hp, h0, ← himage standardBall, ← Set.preimage_sdiff, ← Set.preimage_sdiff, e4]
  · rw [hp, hi, ← himage standardBall, ← Set.preimage_sdiff, ← Set.preimage_sdiff, e5]

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [TopologicalSpace N] [ChartedSpace H' N] in
/-- A union with a trivial framed knot in `N` whose coordinate ball `j ∘ φ₁` lies in the range
of an injective map `j` pulls back to a union with a trivial framed knot in `M`. -/
theorem isTrivialUnion_preimage (hjinj : Injective j) {φ₁ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ₁ : IsOrientedBall o φ₁) {S S' : Set N} {L₁ L₁' : FramedLink I M}
    (h₁ : (L₁ : Set M) = j ⁻¹' S) (h₁' : (L₁' : Set M) = j ⁻¹' S')
    (hd : Disjoint ((j ∘ φ₁) '' standardBall) S)
    (hS' : S' = S ∪ (j ∘ φ₁) '' standardAnnulus) : IsTrivialUnion o L₁ L₁' := by
  have himage : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), j ⁻¹' ((j ∘ φ₁) '' T) = φ₁ '' T :=
    fun T => by rw [Set.image_comp, Set.preimage_image_eq _ hjinj]
  refine ⟨φ₁, hφ₁, ?_, ?_⟩
  · rw [h₁, ← himage standardBall]
    exact hd.preimage j
  · rw [h₁', hS', Set.preimage_union, himage, h₁]

end Transfer

/-! ### Framed links in a disjoint union -/

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]

namespace FramedLink

/-- The part of a framed link of `M₁ ⊕ M₂` in the left summand is swept out by bands. -/
theorem exists_bands_preimage_inl (L : FramedLink I (M₁ ⊕ M₂)) :
    ∃ (k : ℕ) (b : Fin k → ℝ × ℝ → M₁), IsBandFamily I b ∧
      Sum.inl ⁻¹' (L : Set (M₁ ⊕ M₂)) = bandSet b := by
  rcases isEmpty_or_nonempty M₁ with hM | ⟨⟨x₀⟩⟩
  · obtain ⟨k, b, hb, hL⟩ := (∅ : FramedLink I M₁).exists_bands
    exact ⟨k, b, hb, Subsingleton.elim _ _⟩
  · exact L.exists_bands_preimage ContMDiff.inl
      (contMDiff_id.sumElim (contMDiff_const (c := x₀))) (fun _ => rfl) isClopen_range_inl
      fun _ hx => ModelWithCorners.isInteriorPoint_disjointUnion_left hx rfl

/-- The part of a framed link of `M₁ ⊕ M₂` in the right summand is swept out by bands. -/
theorem exists_bands_preimage_inr (L : FramedLink I (M₁ ⊕ M₂)) :
    ∃ (k : ℕ) (b : Fin k → ℝ × ℝ → M₂), IsBandFamily I b ∧
      Sum.inr ⁻¹' (L : Set (M₁ ⊕ M₂)) = bandSet b := by
  rcases isEmpty_or_nonempty M₂ with hM | ⟨⟨x₀⟩⟩
  · obtain ⟨k, b, hb, hL⟩ := (∅ : FramedLink I M₂).exists_bands
    exact ⟨k, b, hb, Subsingleton.elim _ _⟩
  · exact L.exists_bands_preimage ContMDiff.inr
      ((contMDiff_const (c := x₀)).sumElim contMDiff_id) (fun _ => rfl) isClopen_range_inr
      fun _ hx => ModelWithCorners.isInteriorPoint_disjointUnion_right hx rfl

/-- The part of a framed link of the disjoint union `M₁ ⊕ M₂` lying in `M₁`. -/
def inlPart [T2Space M₁] [IsManifold I ∞ M₁] (L : FramedLink I (M₁ ⊕ M₂)) : FramedLink I M₁ :=
  ⟨Sum.inl ⁻¹' (L : Set (M₁ ⊕ M₂)), L.exists_bands_preimage_inl⟩

/-- The part of a framed link of the disjoint union `M₁ ⊕ M₂` lying in `M₂`. -/
def inrPart [T2Space M₂] [IsManifold I ∞ M₂] (L : FramedLink I (M₁ ⊕ M₂)) : FramedLink I M₂ :=
  ⟨Sum.inr ⁻¹' (L : Set (M₁ ⊕ M₂)), L.exists_bands_preimage_inr⟩

/-- The underlying set of the part in `M₁` is the preimage of the link under the left inclusion. -/
@[simp]
theorem coe_inlPart [T2Space M₁] [IsManifold I ∞ M₁] (L : FramedLink I (M₁ ⊕ M₂)) :
    (L.inlPart : Set M₁) = Sum.inl ⁻¹' (L : Set (M₁ ⊕ M₂)) :=
  rfl

/-- The underlying set of the part in `M₂` is the preimage of the link under the right inclusion. -/
@[simp]
theorem coe_inrPart [T2Space M₂] [IsManifold I ∞ M₂] (L : FramedLink I (M₁ ⊕ M₂)) :
    (L.inrPart : Set M₂) = Sum.inr ⁻¹' (L : Set (M₁ ⊕ M₂)) :=
  rfl

/-- A framed link of a disjoint union is the union of its two parts. -/
theorem image_inlPart_union_image_inrPart [T2Space M₂] [T2Space M₁] [IsManifold I ∞ M₂]
    [IsManifold I ∞ M₁]
    (L : FramedLink I (M₁ ⊕ M₂)) :
    Sum.inl '' (L.inlPart : Set M₁) ∪ Sum.inr '' (L.inrPart : Set M₂) = (L : Set (M₁ ⊕ M₂)) :=
  Set.image_preimage_inl_union_image_preimage_inr _

/-- The left part of the union of a framed link of `M₁` and a framed link of `M₂`. -/
theorem inlPart_eq [T2Space M₁] [IsManifold I ∞ M₁] {L : FramedLink I (M₁ ⊕ M₂)}
    {L₁ : FramedLink I M₁}
    {L₂ : FramedLink I M₂}
    (h : (L : Set (M₁ ⊕ M₂)) = Sum.inl '' (L₁ : Set M₁) ∪ Sum.inr '' (L₂ : Set M₂)) :
    L.inlPart = L₁ := by
  refine FramedLink.ext ?_
  rw [coe_inlPart, h, Set.preimage_union, Set.preimage_image_eq _ Sum.inl_injective,
    Set.preimage_inl_image_inr, Set.union_empty]

/-- The right part of the union of a framed link of `M₁` and a framed link of `M₂`. -/
theorem inrPart_eq [T2Space M₂] [IsManifold I ∞ M₂] {L : FramedLink I (M₁ ⊕ M₂)}
    {L₁ : FramedLink I M₁}
    {L₂ : FramedLink I M₂}
    (h : (L : Set (M₁ ⊕ M₂)) = Sum.inl '' (L₁ : Set M₁) ∪ Sum.inr '' (L₂ : Set M₂)) :
    L.inrPart = L₂ := by
  refine FramedLink.ext ?_
  rw [coe_inrPart, h, Set.preimage_union, Set.preimage_image_eq _ Sum.inr_injective,
    Set.preimage_inr_image_inl, Set.empty_union]

/-- Isotopic framed links of a disjoint union have isotopic left parts. -/
theorem IsotopicB.inlPart [T2Space M₁] [IsManifold I ∞ M₁] {L L' : FramedLink I (M₁ ⊕ M₂)}
    (h : L.IsotopicB L') :
    L.inlPart.IsotopicB L'.inlPart := by
  rcases isEmpty_or_nonempty M₁ with hM | ⟨⟨x₀⟩⟩
  · have : L.inlPart = L'.inlPart := FramedLink.ext (Subsingleton.elim _ _)
    rw [this]
    exact Relation.EqvGen.refl _
  · induction h with
    | rel L L' h =>
      exact (h.preimage ContMDiff.inl (contMDiff_id.sumElim (contMDiff_const (c := x₀)))
        (fun _ => rfl) isClopen_range_inl
        (fun _ hx => ModelWithCorners.isInteriorPoint_disjointUnion_left hx rfl) rfl rfl).isotopic
    | refl L => exact Relation.EqvGen.refl _
    | symm L L' _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans L L' L'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- Isotopic framed links of a disjoint union have isotopic right parts. -/
theorem IsotopicB.inrPart [T2Space M₂] [IsManifold I ∞ M₂] {L L' : FramedLink I (M₁ ⊕ M₂)}
    (h : L.IsotopicB L') :
    L.inrPart.IsotopicB L'.inrPart := by
  rcases isEmpty_or_nonempty M₂ with hM | ⟨⟨x₀⟩⟩
  · have : L.inrPart = L'.inrPart := FramedLink.ext (Subsingleton.elim _ _)
    rw [this]
    exact Relation.EqvGen.refl _
  · induction h with
    | rel L L' h =>
      exact (h.preimage ContMDiff.inr ((contMDiff_const (c := x₀)).sumElim contMDiff_id)
        (fun _ => rfl) isClopen_range_inr
        (fun _ hx => ModelWithCorners.isInteriorPoint_disjointUnion_right hx rfl)
        rfl rfl).isotopic
    | refl L => exact Relation.EqvGen.refl _
    | symm L L' _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans L L' L'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

end FramedLink

end Sum

/-! ### Skein relations in a disjoint union -/

section SumRelations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₁] [IsManifold I ∞ M₂]
  {o₁ : Manifold.Orientation I M₁} {o₂ : Manifold.Orientation I M₂}

/-- An oriented coordinate ball of a disjoint union lies in one of the two summands, and is an
oriented coordinate ball of this summand. -/
theorem IsOrientedBall.sum_cases {φ : EuclideanSpace ℝ (Fin 3) → M₁ ⊕ M₂}
    (hφ : IsOrientedBall (o₁.sum o₂) φ) :
    (∃ φ₁ : EuclideanSpace ℝ (Fin 3) → M₁, IsOrientedBall o₁ φ₁ ∧ φ = Sum.inl ∘ φ₁) ∨
      ∃ φ₂ : EuclideanSpace ℝ (Fin 3) → M₂, IsOrientedBall o₂ φ₂ ∧ φ = Sum.inr ∘ φ₂ := by
  have hcont : Continuous φ := hφ.1.continuous
  rcases hφ0 : φ 0 with x₀ | x₀
  · left
    have hall : ∀ x, φ x ∈ range (Sum.inl : M₁ → M₁ ⊕ M₂) :=
      forall_mem_of_isClopen hcont isClopen_range_inl (x₀ := 0) ⟨x₀, hφ0.symm⟩
    obtain ⟨φ₁, rfl⟩ : ∃ φ₁ : EuclideanSpace ℝ (Fin 3) → M₁, φ = Sum.inl ∘ φ₁ := by
      choose φ₁ hφ₁ using hall
      exact ⟨φ₁, funext fun x => (hφ₁ x).symm⟩
    exact ⟨φ₁, ⟨contMDiff_of_contMDiff_inl hφ.1,
      (Manifold.Orientation.preserves_inl_comp_iff o₁ o₂ _ φ₁).1 hφ.2.1,
      fun x hx y hy hxy => hφ.2.2 hx hy (congrArg Sum.inl hxy)⟩, rfl⟩
  · right
    have hall : ∀ x, φ x ∈ range (Sum.inr : M₂ → M₁ ⊕ M₂) :=
      forall_mem_of_isClopen hcont isClopen_range_inr (x₀ := 0) ⟨x₀, hφ0.symm⟩
    obtain ⟨φ₂, rfl⟩ : ∃ φ₂ : EuclideanSpace ℝ (Fin 3) → M₂, φ = Sum.inr ∘ φ₂ := by
      choose φ₂ hφ₂ using hall
      exact ⟨φ₂, funext fun x => (hφ₂ x).symm⟩
    exact ⟨φ₂, ⟨contMDiff_of_contMDiff_inr hφ.1,
      (Manifold.Orientation.preserves_inr_comp_iff o₁ o₂ _ φ₂).1 hφ.2.1,
      fun x hx y hy hxy => hφ.2.2 hx hy (congrArg Sum.inr hxy)⟩, rfl⟩

/-- A skein triple of a disjoint union `M₁ ⊕ M₂` is a skein triple in one of the summands: the
parts of the three links in this summand form a skein triple, and their parts in the other
summand coincide. -/
theorem IsSkeinTriple.sum_cases [T2Space M₂] [T2Space M₁] {Lp L0 Li : FramedLink I (M₁ ⊕ M₂)}
    (h : IsSkeinTriple (o₁.sum o₂) Lp L0 Li) :
    (IsSkeinTriple o₁ Lp.inlPart L0.inlPart Li.inlPart ∧ L0.inrPart = Lp.inrPart ∧
        Li.inrPart = Lp.inrPart) ∨
      (IsSkeinTriple o₂ Lp.inrPart L0.inrPart Li.inrPart ∧ L0.inlPart = Lp.inlPart ∧
        Li.inlPart = Lp.inlPart) := by
  obtain ⟨φ, hφ, hdata⟩ := h
  rcases hφ.sum_cases with ⟨φ₁, hφ₁, rfl⟩ | ⟨φ₂, hφ₂, rfl⟩
  · left
    have hd : Disjoint ((Sum.inl ∘ φ₁) '' standardBall) (range (Sum.inr : M₂ → M₁ ⊕ M₂)) :=
      Set.isCompl_range_inl_range_inr.disjoint.mono_left
        (by rw [Set.image_comp]; exact Set.image_subset_range _ _)
    refine ⟨⟨φ₁, hφ₁, skeinTriple_data_preimage ContMDiff.inl
      (contMDiff_id.sumElim (contMDiff_const (c := φ₁ 0))) (fun _ => rfl) isClopen_range_inl
      (fun _ hx => ModelWithCorners.isInteriorPoint_disjointUnion_left hx rfl) rfl rfl rfl hdata⟩,
      FramedLink.ext (preimage_eq_of_diff_eq hdata.2.2.2.2.1 hd).symm,
      FramedLink.ext (preimage_eq_of_diff_eq hdata.2.2.2.2.2 hd).symm⟩
  · right
    have hd : Disjoint ((Sum.inr ∘ φ₂) '' standardBall) (range (Sum.inl : M₁ → M₁ ⊕ M₂)) :=
      Set.isCompl_range_inl_range_inr.disjoint.symm.mono_left
        (by rw [Set.image_comp]; exact Set.image_subset_range _ _)
    refine ⟨⟨φ₂, hφ₂, skeinTriple_data_preimage ContMDiff.inr
      ((contMDiff_const (c := φ₂ 0)).sumElim contMDiff_id) (fun _ => rfl) isClopen_range_inr
      (fun _ hx => ModelWithCorners.isInteriorPoint_disjointUnion_right hx rfl) rfl rfl rfl hdata⟩,
      FramedLink.ext (preimage_eq_of_diff_eq hdata.2.2.2.2.1 hd).symm,
      FramedLink.ext (preimage_eq_of_diff_eq hdata.2.2.2.2.2 hd).symm⟩

/-- A union with a trivial framed knot in a disjoint union `M₁ ⊕ M₂` is one in one of the
summands: the parts of the two links in this summand differ by a trivial framed knot, and their
parts in the other summand coincide. -/
theorem IsTrivialUnion.sum_cases [T2Space M₂] [T2Space M₁] {L L' : FramedLink I (M₁ ⊕ M₂)}
    (h : IsTrivialUnion (o₁.sum o₂) L L') :
    (IsTrivialUnion o₁ L.inlPart L'.inlPart ∧ L'.inrPart = L.inrPart) ∨
      (IsTrivialUnion o₂ L.inrPart L'.inrPart ∧ L'.inlPart = L.inlPart) := by
  obtain ⟨φ, hφ, hd, hL'⟩ := h
  rcases hφ.sum_cases with ⟨φ₁, hφ₁, rfl⟩ | ⟨φ₂, hφ₂, rfl⟩
  · left
    refine ⟨isTrivialUnion_preimage Sum.inl_injective hφ₁ rfl rfl hd hL', FramedLink.ext ?_⟩
    rw [FramedLink.coe_inrPart, hL', Set.preimage_union, Set.image_comp,
      Set.preimage_inr_image_inl, Set.union_empty, FramedLink.coe_inrPart]
  · right
    refine ⟨isTrivialUnion_preimage Sum.inr_injective hφ₂ rfl rfl hd hL', FramedLink.ext ?_⟩
    rw [FramedLink.coe_inlPart, hL', Set.preimage_union, Set.image_comp,
      Set.preimage_inl_image_inr, Set.union_empty, FramedLink.coe_inlPart]

end SumRelations

/-! ### The skein module of a disjoint union -/

namespace SkeinModule

section SumModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₁] [IsManifold I ∞ M₂]
  (o₁ : Manifold.Orientation I M₁) (o₂ : Manifold.Orientation I M₂) (R : Type*) [CommRing R]
  (A : Rˣ)

/-- The splitting map of the skein module of a disjoint union: the linear map sending the class
of a framed link `L` of `M₁ ⊕ M₂` to the tensor product of the classes of its parts in `M₁` and
in `M₂`. -/
def sumSplit [T2Space M₂] [T2Space M₁] :
    SkeinModule (o₁.sum o₂) R A →ₗ[R] SkeinModule o₁ R A ⊗[R] SkeinModule o₂ R A :=
  lift (o₁.sum o₂) R A (fun L => mk o₁ R A L.inlPart ⊗ₜ[R] mk o₂ R A L.inrPart)
    (fun L L' h => by
      rw [mk_eq_of_isotopic o₁ R A h.inlPart, mk_eq_of_isotopic o₂ R A h.inrPart])
    (fun Lp L0 Li h => by
      rcases h.sum_cases with ⟨h₁, e0, ei⟩ | ⟨h₂, e0, ei⟩
      · rw [e0, ei, mk_skeinTriple o₁ R A h₁, TensorProduct.add_tmul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul']
      · rw [e0, ei, mk_skeinTriple o₂ R A h₂, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          TensorProduct.tmul_smul])
    (fun L L' h => by
      rcases h.sum_cases with ⟨h₁, e⟩ | ⟨h₂, e⟩
      · rw [e, mk_trivialUnion o₁ R A h₁, TensorProduct.neg_tmul, TensorProduct.smul_tmul']
      · rw [e, mk_trivialUnion o₂ R A h₂, TensorProduct.tmul_neg, TensorProduct.tmul_smul])

/-- The splitting map sends the class of a framed link to the tensor product of the classes of
its two parts. -/
theorem sumSplit_mk [T2Space M₂] [T2Space M₁] (L : FramedLink I (M₁ ⊕ M₂)) :
    sumSplit o₁ o₂ R A (mk (o₁.sum o₂) R A L) = mk o₁ R A L.inlPart ⊗ₜ[R] mk o₂ R A L.inrPart :=
  lift_mk _ _ _ _ _ _ _ _

/-- There is a bilinear map of skein modules sending the classes of framed links `L₁` of `M₁` and
`L₂` of `M₂` to the class of their union in `M₁ ⊕ M₂`. -/
theorem exists_bilinear_sum [T2Space M₁] [T2Space M₂] :
    ∃ B : SkeinModule o₁ R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule (o₁.sum o₂) R A,
      ∀ (L₁ : FramedLink I M₁) (L₂ : FramedLink I M₂) (L : FramedLink I (M₁ ⊕ M₂)),
        (L : Set (M₁ ⊕ M₂)) = Sum.inl '' (L₁ : Set M₁) ∪ Sum.inr '' (L₂ : Set M₂) →
          B (mk o₁ R A L₁) (mk o₂ R A L₂) = mk (o₁.sum o₂) R A L :=
  exists_bilinear_union ContMDiff.inl Sum.inl_injective
    (Manifold.Orientation.preserves_inl o₁ o₂) ContMDiff.inr Sum.inr_injective
    (Manifold.Orientation.preserves_inr o₁ o₂) Set.isCompl_range_inl_range_inr.disjoint

/-- The union map of the skein module of a disjoint union: the linear map sending the tensor
product of the classes of framed links `L₁` of `M₁` and `L₂` of `M₂` to the class of their union
in `M₁ ⊕ M₂`. -/
def sumUnion [T2Space M₂] [T2Space M₁] :
    SkeinModule o₁ R A ⊗[R] SkeinModule o₂ R A →ₗ[R] SkeinModule (o₁.sum o₂) R A :=
  TensorProduct.lift (exists_bilinear_sum o₁ o₂ R A).choose

/-- The union map sends the tensor product of the classes of two framed links to the class of
their union. -/
theorem sumUnion_tmul_mk [T2Space M₂] [T2Space M₁] {L₁ : FramedLink I M₁} {L₂ : FramedLink I M₂}
    {L : FramedLink I (M₁ ⊕ M₂)}
    (h : (L : Set (M₁ ⊕ M₂)) = Sum.inl '' (L₁ : Set M₁) ∪ Sum.inr '' (L₂ : Set M₂)) :
    sumUnion o₁ o₂ R A (mk o₁ R A L₁ ⊗ₜ[R] mk o₂ R A L₂) = mk (o₁.sum o₂) R A L := by
  rw [sumUnion, TensorProduct.lift.tmul]
  exact (exists_bilinear_sum o₁ o₂ R A).choose_spec L₁ L₂ L h

/-- **The skein module of a disjoint union** is the tensor product of the skein modules of the
two manifolds: the class of a framed link of `M₁ ⊕ M₂` corresponds to the tensor product of the
classes of its parts in `M₁` and in `M₂`. -/
def sumEquiv [T2Space M₂] [T2Space M₁] :
    SkeinModule o₁ R A ⊗[R] SkeinModule o₂ R A ≃ₗ[R] SkeinModule (o₁.sum o₂) R A :=
  LinearEquiv.ofLinearMap (sumUnion o₁ o₂ R A) (sumSplit o₁ o₂ R A)
    (hom_ext (o₁.sum o₂) R A fun L => by
      rw [LinearMap.comp_apply, sumSplit_mk, LinearMap.id_apply]
      exact sumUnion_tmul_mk o₁ o₂ R A L.image_inlPart_union_image_inrPart.symm)
    (TensorProduct.ext (hom_ext o₁ R A fun L₁ => hom_ext o₂ R A fun L₂ => by
      obtain ⟨L, hL⟩ := FramedLink.exists_coe_eq_image_union_image
        (o := o₁) (o' := o₁.sum o₂) (o₂ := o₂) ContMDiff.inl Sum.inl_injective
        (Manifold.Orientation.preserves_inl o₁ o₂) ContMDiff.inr Sum.inr_injective
        (Manifold.Orientation.preserves_inr o₁ o₂) Set.isCompl_range_inl_range_inr.disjoint L₁ L₂
      change sumSplit o₁ o₂ R A (sumUnion o₁ o₂ R A (mk o₁ R A L₁ ⊗ₜ[R] mk o₂ R A L₂)) =
        mk o₁ R A L₁ ⊗ₜ[R] mk o₂ R A L₂
      rw [sumUnion_tmul_mk o₁ o₂ R A hL, sumSplit_mk, FramedLink.inlPart_eq hL,
        FramedLink.inrPart_eq hL]))

/-- The isomorphism of the skein module of a disjoint union with the tensor product sends the
tensor product of the classes of two framed links to the class of their union. -/
theorem sumEquiv_tmul_mk [T2Space M₂] [T2Space M₁] {L₁ : FramedLink I M₁} {L₂ : FramedLink I M₂}
    {L : FramedLink I (M₁ ⊕ M₂)}
    (h : (L : Set (M₁ ⊕ M₂)) = Sum.inl '' (L₁ : Set M₁) ∪ Sum.inr '' (L₂ : Set M₂)) :
    sumEquiv o₁ o₂ R A (mk o₁ R A L₁ ⊗ₜ[R] mk o₂ R A L₂) = mk (o₁.sum o₂) R A L :=
  sumUnion_tmul_mk o₁ o₂ R A h

end SumModule

end SkeinModule

end Skein
