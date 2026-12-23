/-
Framed points with centres on the zero section: all arcs from one arc at a time.
-/
import Canon.Lemmas.Skein.Relative.Transport
import Canon.Lemmas.Skein.Relative.Rails.SubArc
import Canon.Surface.SmoothRelMulticurve

/-!
# Straightening the framed points one arc at a time

Let `ξ` be a system of framed points on the boundary of a manifold `W`, and let `S` be a subset
of the boundary (in the application the zero section of an `I`-bundle over the boundary of the
base surface).  Suppose that every single arc of every system whose centres are those of `ξ` can
be moved into `S` near its centre by an orientation-preserving diffeomorphism of `W` which fixes
the other arcs pointwise, and that for a given class of subsets `K` of `W` (the images of the
relative multicurves under the zero section) this diffeomorphism can be corrected on `K` by an
isotopy of `W` fixing the boundary pointwise.  Then all arcs can be moved into `S` at once, with
one correcting isotopy: the diffeomorphisms are composed, and the isotopies are conjugated and
composed.

## Main results

* `Skein.IsFramedPoints.image_diffeomorph`: the image of a system of framed points under a
  diffeomorphism.
* `Skein.exists_diffeomorph_forall_arc`: the induction over the arcs.
* `Skein.exists_diffeomorph_standard_of_forall_arc`: the conclusion for framings of the sets
  of the given class: the image of a framing under the composite diffeomorphism is joined by an
  isotopy of bands to a framing of the same set.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ}

/-- A diffeomorphism of `W` carries a system of framed points on the boundary of `W` to a
system of framed points. -/
theorem IsFramedPoints.image_diffeomorph {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ)
    (Θ : W ≃ₘ⟮I, I⟯ W) : IsFramedPoints I univ fun i t => Θ (ξ i t) := by
  obtain ⟨h1, h2, h3, h4⟩ := hξ
  refine ⟨fun i => Θ.contMDiff.comp_contMDiffOn (h1 i), fun i t ht h0 => h2 i t ht ?_,
    fun i j t ht t' ht' h => h3 i j t ht t' ht' (Θ.injective h),
    fun i t ht => (mem_regionBoundary_univ_diffeomorph_iff Θ _).2 (h4 i t ht)⟩
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht
  have hΘd : MDifferentiableAt I I Θ (ξ i t) := Θ.contMDiff.mdifferentiableAt (by simp)
  have hξd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) t :=
    (h1 i t ht).mdifferentiableWithinAt (by simp)
  have hcomp : mfderivWithin 𝓘(ℝ, ℝ) I (fun t => Θ (ξ i t)) (Icc (-1) 1) t =
      (mfderiv I I Θ (ξ i t)).comp (mfderivWithin 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) t) :=
    mfderiv_comp_mfderivWithin t hΘd hξd huniq
  have hinj : Function.Injective (mfderiv I I Θ (ξ i t)) :=
    injective_mfderiv_of_leftInverse hΘd (Θ.symm.contMDiff.mdifferentiableAt (by simp))
      Θ.symm_apply_apply
  rw [hcomp] at h0
  refine ContinuousLinearMap.ext fun v => hinj ?_
  rw [zero_apply, map_zero]
  exact DFunLike.congr_fun h0 v

/-- **Induction over the arcs.**  Let `ξ` be a system of framed points on the boundary of `W`,
`S` a subset of `W` and `𝒦` a class of subsets of `W`.  Suppose that for every system of framed
points `ξ'` with the centres of `ξ` and every index `i` there are `δ` in `(0, 1]` and an
orientation-preserving diffeomorphism `Θ` of `W` which fixes the arcs other than the `i`-th
pointwise, fixes the centre of the `i`-th arc and carries its piece over `[-δ, δ]` into `S`, and
such that for every `K` in `𝒦` a smooth family `Ξ u` of diffeomorphisms of `W`, starting at the
identity and fixing the boundary pointwise, ends with `Ξ 1 (Θ x) = x` on `K`.  Then the same
holds for all arcs at once: there are scales `δ i` in `(0, 1]` and one orientation-preserving
diffeomorphism `Θ` fixing all centres and carrying the piece over `[-δ i, δ i]` of every arc
into `S`, with a correcting family for every `K` in `𝒦`. -/
theorem exists_diffeomorph_forall_arc (o : Manifold.Orientation I W) {S : Set W}
    {𝒦 : Set (Set W)} {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ)
    (harc : ∀ ξ' : Fin k → ℝ → W, IsFramedPoints I univ ξ' → (∀ j, ξ' j 0 = ξ j 0) →
      ∀ i : Fin k, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ Θ : W ≃ₘ⟮I, I⟯ W, o.Preserves o Θ ∧
        (∀ j, j ≠ i → ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ' j t) = ξ' j t) ∧ Θ (ξ' i 0) = ξ' i 0 ∧
        (∀ t ∈ Icc (-δ) δ, Θ (ξ' i t) ∈ S) ∧
        ∀ K ∈ 𝒦, ∃ Ξ : ℝ → W ≃ₘ⟮I, I⟯ W,
          ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Ξ z.1 z.2) ∧ (∀ x, Ξ 0 x = x) ∧
          (∀ u, ∀ x ∈ I.boundary W, Ξ u x = x) ∧ ∀ x ∈ K, Ξ 1 (Θ x) = x) :
    ∃ (δ : Fin k → ℝ) (Θ : W ≃ₘ⟮I, I⟯ W), (∀ i, 0 < δ i ∧ δ i ≤ 1) ∧ o.Preserves o Θ ∧
      (∀ i, Θ (ξ i 0) = ξ i 0) ∧ (∀ i, ∀ t ∈ Icc (-(δ i)) (δ i), Θ (ξ i t) ∈ S) ∧
      ∀ K ∈ 𝒦, ∃ Ψ : ℝ → W ≃ₘ⟮I, I⟯ W,
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Ψ z.1 z.2) ∧ (∀ x, Ψ 0 x = x) ∧
        (∀ u, ∀ x ∈ I.boundary W, Ψ u x = x) ∧ ∀ x ∈ K, Ψ 1 (Θ x) = x := by
  -- the arcs with index below `m` are dealt with, the others are fixed pointwise
  have key : ∀ m : ℕ, m ≤ k → ∃ (δ : Fin k → ℝ) (Θ : W ≃ₘ⟮I, I⟯ W),
      (∀ i, 0 < δ i ∧ δ i ≤ 1) ∧ o.Preserves o Θ ∧ (∀ i, Θ (ξ i 0) = ξ i 0) ∧
      (∀ i : Fin k, (i : ℕ) < m → ∀ t ∈ Icc (-(δ i)) (δ i), Θ (ξ i t) ∈ S) ∧
      (∀ i : Fin k, m ≤ (i : ℕ) → ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ i t) ∧
      ∀ K ∈ 𝒦, ∃ Ψ : ℝ → W ≃ₘ⟮I, I⟯ W,
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Ψ z.1 z.2) ∧ (∀ x, Ψ 0 x = x) ∧
        (∀ u, ∀ x ∈ I.boundary W, Ψ u x = x) ∧ ∀ x ∈ K, Ψ 1 (Θ x) = x := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ => 1, Diffeomorph.refl I W ∞, fun _ => ⟨one_pos, le_rfl⟩,
        o.preserves_diffeomorph_refl, fun _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ _ _ => rfl, fun K _ => ⟨fun _ => Diffeomorph.refl I W ∞, contMDiff_snd,
          fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨δ, Θ, hδ, hΘ, hcen, hstd, hfix, hK⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨δ', hδ'0, hδ'1, Θ', hΘ', hfix', hcen', hstd', hK'⟩ :=
        harc _ (hξ.image_diffeomorph Θ) hcen ⟨m, hm⟩
      have hne : ∀ i : Fin k, i ≠ ⟨m, hm⟩ → (i : ℕ) ≠ m := fun i hi him => hi (Fin.ext him)
      refine ⟨Function.update δ ⟨m, hm⟩ δ', Θ.trans Θ', fun i => ?_,
        hΘ.diffeomorph_trans hΘ', fun i => ?_, fun i hi t ht => ?_, fun i hi t ht => ?_,
        fun K hKmem => ?_⟩
      · by_cases h : i = ⟨m, hm⟩
        · subst h
          rw [Function.update_self]
          exact ⟨hδ'0, hδ'1⟩
        · rw [Function.update_of_ne h]
          exact hδ i
      · rw [Diffeomorph.coe_trans, Function.comp_apply]
        by_cases h : i = ⟨m, hm⟩
        · subst h
          exact hcen'.trans (hcen _)
        · exact (hfix' i h 0 ⟨by norm_num, by norm_num⟩).trans (hcen i)
      · rw [Diffeomorph.coe_trans, Function.comp_apply]
        by_cases h : i = ⟨m, hm⟩
        · subst h
          rw [Function.update_self] at ht
          exact hstd' t ht
        · rw [Function.update_of_ne h] at ht
          have him : (i : ℕ) < m := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) (hne i h)
          have ht1 : t ∈ Icc (-1 : ℝ) 1 :=
            ⟨by linarith [ht.1, (hδ i).2], by linarith [ht.2, (hδ i).2]⟩
          rw [hfix' i h t ht1]
          exact hstd i him t ht
      · rw [Diffeomorph.coe_trans, Function.comp_apply]
        have h : i ≠ ⟨m, hm⟩ := fun h => by
          rw [h] at hi
          exact Nat.not_succ_le_self m hi
        rw [hfix' i h t ht]
        exact hfix i (Nat.le_of_succ_le hi) t ht
      · obtain ⟨Ψ, hΨ, hΨ0, hΨb, hΨK⟩ := hK K hKmem
        obtain ⟨Ξ, hΞ, hΞ0, hΞb, hΞK⟩ := hK' K hKmem
        refine ⟨fun u => ((Θ'.symm.trans (Ψ u)).trans Θ').trans (Ξ u), ?_, fun x => ?_,
          fun u x hx => ?_, fun x hx => ?_⟩
        · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
              (fun z : ℝ × W => Θ' (Ψ z.1 (Θ'.symm z.2))) :=
            Θ'.contMDiff.comp (hΨ.comp (contMDiff_fst.prodMk
              (Θ'.symm.contMDiff.comp contMDiff_snd)))
          exact hΞ.comp (contMDiff_fst.prodMk h1)
        · simp only [Diffeomorph.coe_trans, Function.comp_apply]
          rw [hΨ0, Θ'.apply_symm_apply, hΞ0]
        · simp only [Diffeomorph.coe_trans, Function.comp_apply]
          have hx' : Θ'.symm x ∈ I.boundary W :=
            (Set.ext_iff.1 (Θ'.symm.preimage_boundary (by simp)) x).2 hx
          rw [hΨb u _ hx', Θ'.apply_symm_apply, hΞb u x hx]
        · simp only [Diffeomorph.coe_trans, Function.comp_apply]
          rw [Θ'.symm_apply_apply, hΨK x hx, hΞK x hx]
  obtain ⟨δ, Θ, hδ, hΘ, hcen, hstd, -, hK⟩ := key k le_rfl
  exact ⟨δ, Θ, hδ, hΘ, hcen, fun i => hstd i i.2, hK⟩

/-- **Straightening all framed points, with the framings.**  Under the hypothesis of
`Skein.exists_diffeomorph_forall_arc` there are scales `δ i` in `(0, 1]` and an
orientation-preserving diffeomorphism `Θ` of `W`, fixing the centres of the framed points `ξ`,
such that the arcs `t ↦ Θ (ξ i (δ i * t))` are framed points lying in `S`, and such that for
every `K` in the class `𝒦` and every framing `L` of `K` for the shrunk framed points
`t ↦ ξ i (δ i * t)`, the image `Θ '' L` is joined by an isotopy of bands to a framing of the
same set `K` for the framed points `t ↦ Θ (ξ i (δ i * t))`. -/
theorem exists_diffeomorph_standard_of_forall_arc (o : Manifold.Orientation I W) {S : Set W}
    {𝒦 : Set (Set W)} {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ)
    (harc : ∀ ξ' : Fin k → ℝ → W, IsFramedPoints I univ ξ' → (∀ j, ξ' j 0 = ξ j 0) →
      ∀ i : Fin k, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ Θ : W ≃ₘ⟮I, I⟯ W, o.Preserves o Θ ∧
        (∀ j, j ≠ i → ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ' j t) = ξ' j t) ∧ Θ (ξ' i 0) = ξ' i 0 ∧
        (∀ t ∈ Icc (-δ) δ, Θ (ξ' i t) ∈ S) ∧
        ∀ K ∈ 𝒦, ∃ Ξ : ℝ → W ≃ₘ⟮I, I⟯ W,
          ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Ξ z.1 z.2) ∧ (∀ x, Ξ 0 x = x) ∧
          (∀ u, ∀ x ∈ I.boundary W, Ξ u x = x) ∧ ∀ x ∈ K, Ξ 1 (Θ x) = x) :
    ∃ (δ : Fin k → ℝ) (Θ : W ≃ₘ⟮I, I⟯ W), (∀ i, 0 < δ i ∧ δ i ≤ 1) ∧ o.Preserves o Θ ∧
      (∀ i, Θ (ξ i 0) = ξ i 0) ∧
      IsFramedPoints I univ (fun i t => Θ (ξ i (δ i * t))) ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i (δ i * t)) ∈ S) ∧
      ∀ K ∈ 𝒦, ∀ L : Set W, Directed.IsRelFramingOf I univ (fun i t => ξ i (δ i * t)) L K →
        ∃ L', Directed.IsRelFramingOf I univ (fun i t => Θ (ξ i (δ i * t))) L' K ∧
          Directed.RelBandIsotopic I univ (fun i t => Θ (ξ i (δ i * t))) (Θ '' L) L' := by
  obtain ⟨δ, Θ, hδ, hΘ, hcen, hstd, hK⟩ := exists_diffeomorph_forall_arc o hξ harc
  have hsub : IsFramedPoints I univ (fun i t => ξ i (δ i * t)) := by
    have h := hξ.comp_univ (φ := fun i t => 0 + δ i * t) fun i =>
      IsSubArcParam.affine (hδ i).1 (by linarith [(hδ i).2]) (by linarith [(hδ i).2])
    exact h.congr_univ fun j t _ => by simp
  have hfr := hsub.image_diffeomorph Θ
  refine ⟨δ, Θ, hδ, hΘ, hcen, hfr, fun i t ht => hstd i _ ?_, fun K hKmem L hL => ?_⟩
  · constructor <;> nlinarith [ht.1, ht.2, (hδ i).1]
  · obtain ⟨Ψ, hΨ, hΨ0, hΨb, hΨK⟩ := hK K hKmem
    have hL1 : Directed.IsRelFramingOf I univ (fun i t => Θ (ξ i (δ i * t))) (Θ '' L) (Θ '' K) :=
      hL.image_diffeomorph Θ fun _ _ _ => rfl
    have hfixpts : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        Ψ 1 (Θ (ξ i (δ i * t))) = Θ (ξ i (δ i * t)) := by
      intro i t ht
      refine hΨb 1 _ ?_
      have := hfr.2.2.2 i t ht
      rwa [regionBoundary_univ_eq_boundary] at this
    have hL2 := hL1.image_diffeomorph (Ψ 1) hfixpts
    have hKeq : Ψ 1 '' (Θ '' K) = K := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [hΨK y hy]
        exact hy
      · intro hx
        exact ⟨Θ x, ⟨x, hx, rfl⟩, hΨK x hx⟩
    rw [hKeq] at hL2
    refine ⟨Ψ 1 '' (Θ '' L), hL2, ?_⟩
    have hlink : Directed.IsRelLink I univ (fun i t => Θ (ξ i (δ i * t))) (Θ '' L) := by
      exact hL1.1
    have hiso := hlink.relBandIsotopic_image_diffeomorph Ψ hΨ
      (fun u _ => image_univ_of_surjective (Ψ u).surjective)
      (fun u _ x hx => hΨb u x (by rwa [regionBoundary_univ_eq_boundary] at hx))
    have h0 : Ψ 0 '' (Θ '' L) = Θ '' L := by
      have : (Ψ 0 : W → W) = id := funext hΨ0
      rw [this, image_id]
    rwa [h0] at hiso

end Skein
