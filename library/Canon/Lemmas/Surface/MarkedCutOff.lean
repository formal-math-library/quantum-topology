/-
Isotopies of the complement of the marked points, cut off near the marked points.
-/
import Canon.Lemmas.Manifold.FamilyFollow
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Surface.MappingClassGroup

/-!
# Isotopies of the complement of the marked points

Let `P` be a compact set of marked points in the interior of a manifold `S`.  A smooth isotopy of
the complement of `P` need not extend over `P`.  Its end is nevertheless the end of an isotopy of
`S`, up to a change near `P`.

Route: the isotopy is followed, between two compact neighbourhoods of `P`, by an isotopy of `S`
that fixes `P`.  What is left fixes the points between the neighbourhoods.  So it preserves the
smaller one, where it is replaced by the identity.

## Main result

* `Surface.exists_smoothIsotopicThrough_eqOn_compl`
-/

open Set Function Topology Manifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- A continuous family of homeomorphisms that starts at the identity and fixes the points outside
two disjoint open sets maps each of them onto itself. -/
theorem mem_iff_apply_mem_of_fixes {X : Type*} [TopologicalSpace X] {L : ℝ → X ≃ₜ X}
    (hL : Continuous fun q : ℝ × X => L q.1 q.2) (h0 : L 0 = 1) {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hd : Disjoint U V) (hfix : ∀ t, ∀ x, x ∉ U → x ∉ V → L t x = x) (t : ℝ)
    (x : X) : x ∈ U ↔ L t x ∈ U := by
  have key : ∀ {U V : Set X}, IsOpen U → IsOpen V → Disjoint U V →
      (∀ t, ∀ x, x ∉ U → x ∉ V → L t x = x) → x ∈ U → L t x ∈ U := by
    intro U V hU hV hd hfix hx
    have hr : range (fun s => L s x) ⊆ U ∪ V := by
      rintro _ ⟨s, rfl⟩
      by_contra h
      rw [mem_union, not_or] at h
      have h1 : L s x = x := (L s).injective (hfix s _ h.1 h.2)
      exact h.1 (h1.symm ▸ hx : L s x ∈ U)
    exact (isPreconnected_range (hL.comp (continuous_id.prodMk continuous_const)
      )).subset_left_of_subset_union hU hV hd hr ⟨x, ⟨0, by simp [h0]⟩, hx⟩ (mem_range_self t)
  refine ⟨key hU hV hd hfix, fun h => by_contra fun hx => ?_⟩
  by_cases hxV : x ∈ V
  · exact disjoint_left.1 hd h (key hV hU hd.symm (fun t x h h' => hfix t x h' h) hxV)
  · exact hx (hfix t x hx hxV ▸ h)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {M : Opens S}

open Classical in
/-- Diffeomorphisms of an open piece `M` that are the identity near the boundary of a set `U` and
preserve `U` are made the identity on `U`, and so extend over the points outside `M`. -/
theorem exists_glue {U D V : Set S} (hUD : U ⊆ D) (hD : IsClosed D) (hDV : D ⊆ V) (hV : IsOpen V)
    (hM : ∀ x ∉ U, x ∈ M) {L : ℝ → M ≃ₜ M}
    (hL : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => L q.1 q.2)
    (hL' : ∀ t, ContMDiff I I ∞ (L t).symm)
    (hLV : ∀ t, ∀ x : M, (x : S) ∈ V → (x : S) ∉ U → L t x = x)
    (hLU : ∀ t, ∀ x : M, (x : S) ∈ U ↔ (L t x : S) ∈ U) :
    ∃ J : ℝ → S ≃ₘ^∞⟮I, I⟯ S, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S => J q.1 q.2) ∧
      (∀ t, ∀ x ∈ U, J t x = x) ∧ ∀ t, ∀ x : M, (x : S) ∉ U → J t x = L t x := by
  let κ (g : ℝ → M ≃ₜ M) (q : ℝ × S) : S := if h : q.2 ∈ U then q.2 else g q.1 ⟨q.2, hM _ h⟩
  have hin : ∀ g t, ∀ x ∈ U, κ g (t, x) = x := fun g t x hx => dif_pos hx
  have hout : ∀ g t, ∀ x : M, (x : S) ∉ U → κ g (t, x) = g t x := fun g t x hx => dif_neg hx
  have hι : IsLocalDiffeomorph I I ∞ (Subtype.val : M → S) :=
    Manifold.isLocalDiffeomorph_subtype_val M
  have hs : ∀ g : ℝ → M ≃ₜ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => g q.1 q.2) →
      (∀ t, ∀ x : M, (x : S) ∈ V → (x : S) ∉ U → g t x = x) →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (κ g) := fun g hg hgV q => by
    by_cases hq : q.2 ∈ V
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hV.mem_nhds hq)] with p hp
      by_cases hpU : p.2 ∈ U
      · exact hin g p.1 p.2 hpU
      · exact (hout g p.1 ⟨p.2, hM _ hpU⟩ hpU).trans
          (congrArg Subtype.val (hgV p.1 ⟨p.2, hM _ hpU⟩ hp hpU))
    · have hqD : q.2 ∈ Dᶜ := fun h => hq (hDV h)
      have hqM : q.2 ∈ M := hM _ fun h => hqD (hUD h)
      have : Nonempty M := ⟨⟨q.2, hqM⟩⟩
      have h1 : ContMDiffAt I I ∞ (invFunOn (Subtype.val : M → S) univ) q.2 :=
        (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ Subtype.val_injective.injOn
          (mem_univ (⟨q.2, hqM⟩ : M)) (hι ⟨q.2, hqM⟩)).contMDiffAt
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
          (fun q : ℝ × S => (g q.1 (invFunOn (Subtype.val : M → S) univ q.2) : S)) q :=
        ContMDiffAt.comp q (hι.contMDiff _)
          (hg.contMDiffAt.comp q (contMDiffAt_fst.prodMk (h1.comp q contMDiffAt_snd)))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (hD.isOpen_compl.mem_nhds hqD)] with p hp
      have hpU : p.2 ∉ U := fun h => hp (hUD h)
      refine (hout g p.1 ⟨p.2, hM _ hpU⟩ hpU).trans (congrArg (fun y : M => (g p.1 y : S)) ?_)
      exact (Subtype.val_injective.injOn.leftInvOn_invFunOn
        (mem_univ (⟨p.2, hM _ hpU⟩ : M))).symm
  have hinv : ∀ (g g' : ℝ → M ≃ₜ M) (t t' : ℝ), (∀ x, g' t' (g t x) = x) →
      (∀ x : M, (x : S) ∈ U ↔ (g t x : S) ∈ U) → ∀ x, κ g' (t', κ g (t, x)) = x :=
    fun g g' t t' h hU x => by
      by_cases hx : x ∈ U
      · rw [hin g t x hx, hin g' t' x hx]
      · have h1 := hout g t ⟨x, hM x hx⟩ hx
        rw [show κ g (t, x) = g t ⟨x, hM x hx⟩ from h1,
          hout g' t' _ fun h' => hx ((hU ⟨x, hM x hx⟩).2 h'), h]
  have hLU' : ∀ t, ∀ x : M, (x : S) ∈ U ↔ ((L t).symm x : S) ∈ U := fun t x => by
    conv_lhs => rw [← (L t).apply_symm_apply x]
    exact (hLU t _).symm
  have hL'V : ∀ t, ∀ x : M, (x : S) ∈ V → (x : S) ∉ U → (L t).symm x = x := fun t x h h' => by
    rw [Homeomorph.symm_apply_eq, hLV t x h h']
  have hκ := hs L hL hLV
  exact ⟨fun t =>
    { toFun := fun x => κ L (t, x)
      invFun := fun x => κ (fun _ => (L t).symm) (0, x)
      left_inv := hinv L (fun _ => (L t).symm) t 0 (L t).symm_apply_apply (hLU t)
      right_inv := hinv (fun _ => (L t).symm) L 0 t (L t).apply_symm_apply (hLU' t)
      contMDiff_toFun := hκ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hs (fun _ => (L t).symm) ((hL' t).comp contMDiff_snd)
        fun _ => hL'V t).comp (contMDiff_const.prodMk contMDiff_id) }, hκ, hin L, hout L⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {P : Set S}

/-- The end of a smooth family of diffeomorphisms that starts at the identity and fixes the boundary
and the marked points is isotopic to the identity. -/
theorem smoothIsotopicThrough_one_of_family {J : ℝ → S ≃ₘ^∞⟮I, I⟯ S}
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × S => J q.1 q.2) (h0 : ∀ x, J 0 x = x)
    (hJP : ∀ t, ∀ x ∈ I.boundary S ∪ P, J t x = x) :
    SmoothIsotopicThrough I (diffeoGroup o P) (J 1).toHomeomorph 1 :=
  SmoothIsotopicThrough.symm ⟨fun t => (J t).toHomeomorph, fun t =>
    ⟨⟨⟨(J t).contMDiff, (J t).symm.contMDiff,
      o.preserves_of_diffeomorph_family J hJ (Diffeomorph.ext h0) t⟩,
      fun x hx => hJP t x (.inl hx)⟩,
      (image_congr fun p hp => hJP t p (.inr hp)).trans (image_id P)⟩, hJ, Homeomorph.ext h0, rfl⟩

/-- **Isotopies of the complement of the marked points.**  If a diffeomorphism of an open part of a
manifold that contains all points but marked ones is isotopic to the identity, then off a
neighbourhood of the marked points it agrees with a diffeomorphism of the manifold that is isotopic
to the identity and fixes the marked points. -/
theorem exists_smoothIsotopicThrough_eqOn_compl [T2Space S] [SigmaCompactSpace S] (hP : IsCompact P)
    (hPi : P ⊆ I.interior S) (hM : ∀ x ∉ P, x ∈ M) {k : M ≃ₜ M}
    (h : SmoothIsotopicThrough I (diffeoGroup (o.restrictOpens M) (Subtype.val ⁻¹' P : Set M)) k 1)
    {U : Set S} (hU : IsOpen U) (hPU : P ⊆ U) :
    ∃ u : S ≃ₜ S, SmoothIsotopicThrough I (diffeoGroup o P) u 1 ∧ (∀ p ∈ P, u p = p) ∧
      ∀ x : M, (x : S) ∉ U → u x = k x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := S) I
  obtain ⟨K, hK, hKs, hK0, hK1⟩ := h.symm
  have hι : IsLocalDiffeomorph I I ∞ (Subtype.val : M → S) :=
    Manifold.isLocalDiffeomorph_subtype_val M
  have hint : IsOpen (I.interior S) := I.isOpen_interior (n := ∞) (by simp)
  -- two compact neighbourhoods of the marked points
  obtain ⟨C₁, hC₁, hPC₁, hC₁U⟩ := exists_compact_between hP (hU.inter hint) (subset_inter hPU hPi)
  obtain ⟨C₂, hC₂, hC₁C₂, hC₂U⟩ := exists_compact_between hC₁ (hU.inter hint) hC₁U
  let B := interior C₁
  let O : Set S := I.interior S \ P
  have hO : IsOpen O := hint.sdiff hP.isClosed
  let A : Set M := Subtype.val ⁻¹' (C₂ \ B)
  have hA : IsCompact A := (IsInducing.subtypeVal.isCompact_preimage_iff
    fun x hx => ⟨⟨x, hM x fun h => hx.2 (hPC₁ h)⟩, rfl⟩).2 (hC₂.diff isOpen_interior)
  let κ (t : ℝ) : M ≃ₘ^∞⟮I, I⟯ M := ⟨(K t).toEquiv, contMDiff_of_mem_diffeoGroup (hK t),
    contMDiff_symm_of_mem_diffeoGroup (hK t)⟩
  have hd (t) (x : M) : IsLocalDiffeomorphAt I I ∞ (fun x : M => (K t x : S)) x :=
    IsLocalDiffeomorphAt.comp I S ((κ t).isLocalDiffeomorph x) (hι (K t x))
  have hKO : ∀ t, ∀ x : M, (x : S) ∈ O → (K t x : S) ∈ O := fun t x hx =>
    ⟨((hd t x).isInteriorPoint_iff (by simp)).1 (((hι x).isInteriorPoint_iff (by simp)).2 hx.1),
      fun h => hx.2 (by
        have h1 : K t '' (Subtype.val ⁻¹' P) = Subtype.val ⁻¹' P := (hK t).2
        exact (K t).injective.mem_set_image.1 (h1.symm ▸ h : K t x ∈ K t '' (Subtype.val ⁻¹' P)))⟩
  obtain ⟨θ, hθ, hθ', hθ0, ⟨C, hCO, -, hθC⟩, hθK⟩ :=
    Manifold.exists_supported_family_following (I := I) (J := I) (N := S)
      (F := fun t (x : M) => (K t x : S)) (U := {x : M | (x : S) ∈ O}) (O := O)
      (hO.preimage continuous_subtype_val)
      (fun x hx => ((hι x).isInteriorPoint_iff (by simp)).2 hx.1) hA
      (fun x hx => ⟨(hC₂U hx.1).2, fun h => hx.2 (hPC₁ h)⟩) (hι.contMDiff.comp hKs).contMDiffOn
      (fun t => (Subtype.val_injective.comp (K t).injective).injOn)
      (fun t x _ => ((hd t x).mfderivToContinuousLinearEquiv (by simp)).bijective) hO
      sdiff_subset hKO
  have hθP : ∀ t, ∀ x ∈ I.boundary S ∪ P, θ t x = x := fun t x hx => hθC t x fun h =>
    hx.elim ((I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hCO h).1) (hCO h).2
  -- what is left on the open part
  have hTM : ∀ t x, x ∈ M ↔ θ t x ∈ M := fun t x => by
    by_cases hx : x ∈ C
    · have h1 : θ t x ∈ C := by
        by_contra h
        have h2 : θ t x = x := (θ t).injective (hθC t _ h)
        exact h (h2.symm ▸ hx)
      exact iff_of_true (hM x (hCO hx).2) (hM _ (hCO h1).2)
    · rw [hθC t x hx]
  let T (t : ℝ) : M ≃ₜ M := (θ t).toHomeomorph.subtype (hTM t)
  let L (t : ℝ) : M ≃ₜ M := (T t)⁻¹ * K (Real.smoothTransition t)
  have hL1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => (L q.1 q.2 : S) :=
    hθ'.comp (contMDiff_fst.prodMk (hι.contMDiff.comp (hKs.comp
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))))
  have hLc : Continuous fun q : ℝ × M => L q.1 q.2 :=
    IsInducing.subtypeVal.continuous_iff.2 hL1.continuous
  have hL : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => L q.1 q.2 :=
    (hι.contMDiff_comp_iff_left hLc).1 hL1
  have hL' : ∀ t, ContMDiff I I ∞ (L t).symm := fun t =>
    (contMDiff_symm_of_mem_diffeoGroup (hK _)).comp
      ((hι.contMDiff_comp_iff_left (T t).continuous).1 ((θ t).contMDiff.comp hι.contMDiff))
  have hLT : ∀ t x, K (Real.smoothTransition t) x = T t x → L t x = x := fun t x =>
    (T t).symm_apply_eq.2
  have hLA : ∀ t, ∀ x ∈ A, L t x = x := fun t x hx => hLT t x (Subtype.ext (by
    have h1 : θ t (K 0 x) = K (Real.smoothTransition t) x := (hθK t x hx).self_of_nhds
    rw [hK0] at h1
    exact h1.symm))
  have hL0 : L 0 = 1 := Homeomorph.ext fun x => hLT 0 x (Subtype.ext (by
    rw [Real.smoothTransition.zero, hK0]
    exact (hθ0 x).symm))
  have hLU := mem_iff_apply_mem_of_fixes hLc hL0 (U := Subtype.val ⁻¹' B)
    (V := Subtype.val ⁻¹' C₂ᶜ) (isOpen_interior.preimage continuous_subtype_val)
    (hC₂.isClosed.isOpen_compl.preimage continuous_subtype_val)
    (disjoint_left.2 fun x hx hx' => hx' (interior_subset (hC₁C₂ (interior_subset hx))))
    fun t x hx hx' => hLA t x ⟨not_not.1 hx', hx⟩
  obtain ⟨J, hJ, hJB, hJL⟩ := exists_glue (U := B) interior_subset hC₁.isClosed hC₁C₂
    isOpen_interior (fun x hx => hM x fun h => hx (hPC₁ h)) hL hL'
    (fun t x h h' => hLA t x ⟨interior_subset h, h'⟩) hLU
  have hJ0 : ∀ x, J 0 x = x := fun x => by
    by_cases hx : x ∈ B
    · exact hJB 0 x hx
    · have h1 := hJL 0 ⟨x, hM x fun h => hx (hPC₁ h)⟩ hx
      rwa [hL0] at h1
  have hJP : ∀ t, ∀ x ∈ I.boundary S ∪ P, J t x = x := fun t x hx => by
    by_cases hxB : x ∈ B
    · exact hJB t x hxB
    have hxb : x ∈ I.boundary S := hx.resolve_right fun h => hxB (hPC₁ h)
    let y : M := ⟨x, hM x fun h => hxB (hPC₁ h)⟩
    exact (hJL t y hxB).trans (congrArg Subtype.val (hLT t y (((hK _).1.2 y
      (((hι y).isBoundaryPoint_iff (by simp)).2 hxb)).trans
        (Subtype.ext (hθP t x (.inl hxb)).symm))))
  refine ⟨(θ 1).toHomeomorph * (J 1).toHomeomorph, ?_, fun p hp => ?_, fun x hx => ?_⟩
  · have h1 := (smoothIsotopicThrough_one_of_family (o := o) hθ hθ0 hθP).mul
      (smoothIsotopicThrough_one_of_family hJ hJ0 hJP)
    rwa [one_mul] at h1
  · exact (congrArg (θ 1) (hJP 1 p (.inr hp))).trans (hθP 1 p (.inr hp))
  · show θ 1 (J 1 x) = k x
    rw [hJL 1 x fun h => hx (hC₁U (interior_subset h)).1]
    refine (congrArg Subtype.val ((T 1).apply_symm_apply (K (Real.smoothTransition 1) x))).trans ?_
    rw [Real.smoothTransition.one, hK1]

end Surface
