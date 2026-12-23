/-
Relative framed links of a manifold under smooth maps which are embeddings along them.
-/
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.SlabBand
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Transport

/-!
# Pushing relative framed links of a manifold forward

Let `f : W → W'` be a smooth map of manifolds, `N` a region of `W` and `N'` a region of `W'`.
Suppose that along a relative framed link `L` of `N` the map `f` is injective with injective
differential, that it sends the points of `L` off the boundary of `N` into `N'` off its
boundary, the points of `L` on the boundary of `N` into `N'` on its boundary, and the framed
points of `N` to those of `N'`.  Then `f '' L` is a relative framed link of `N'`.  Nothing is
asked of `f` away from the link.  A smooth one-parameter family of such maps carries the link
through an isotopy of bands.

## Main results

* `Skein.relCoreSet_comp`: the centre lines of an image.
* `Skein.mem_diff_regionBoundary_iff`: the points of a region off its boundary.
* `Skein.IsRelLinkParam.comp_left`: the pushed parametrisation.
* `Skein.Directed.IsRelLink.relBandIsotopic_image_of_family`: the isotopy of a family of maps.
* `Skein.Directed.IsRelLink.relBandIsotopic_image_of_fixed`: the case of maps of one region which
  fix the points of the link on the boundary.
* `Skein.Directed.IsRelLink.relBandIsotopic_image_diffeomorph`: a smooth family of diffeomorphisms
  which carry the region onto itself and fix its boundary moves every relative framed link through
  an isotopy of bands.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

/-- Centre lines of the image of a parametrised relative link. -/
theorem relCoreSet_comp {X Y : Type*} (f : X → Y) {n m : ℕ} (b : Fin n → ℝ × ℝ → X)
    (a : Fin m → ℝ × ℝ → X) :
    relCoreSet (fun i p => f (b i p)) (fun j p => f (a j p)) = f '' relCoreSet b a := by
  ext y
  constructor
  · rintro (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, s, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, s, hs0, hs1, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, s, rfl⟩
    · exact Or.inr ⟨j, s, hs0, hs1, rfl⟩

/-- The centre lines of a parametrised relative link lie on its bands. -/
theorem relCoreSet_subset {X : Type*} {n m : ℕ} (b : Fin n → ℝ × ℝ → X)
    (a : Fin m → ℝ × ℝ → X) : relCoreSet b a ⊆ bandSet b ∪ arcSet a := by
  rintro _ (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
  · exact Or.inl ⟨i, s, 0, by simp, rfl⟩
  · exact Or.inr ⟨j, s, 0, hs0, hs1, by simp, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']

/-- The points of a region off its boundary are the points of its topological interior which
are interior points of the manifold. -/
theorem mem_diff_regionBoundary_iff {N : Set W} {x : W} :
    x ∈ N \ regionBoundary I N ↔ x ∈ interior N ∧ I.IsInteriorPoint x := by
  constructor
  · rintro ⟨hx, hb⟩
    refine ⟨by_contra fun hi => hb (Or.inl ⟨subset_closure hx, hi⟩), ?_⟩
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx' => hb (Or.inr ⟨hx, hx'⟩)
  · rintro ⟨hi, hx⟩
    exact ⟨interior_subset hi, fun hb => hb.elim (fun hf => hf.2 hi)
      fun hb' => (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx hb'.2⟩

variable [T2Space W] [IsManifold I ∞ W] [T2Space W'] [IsManifold I' ∞ W'] {N : Set W}
  {N' : Set W'} {k : ℕ} {ξ : Fin k → ℝ → W} {ξ' : Fin k → ℝ → W'}

/-- The bands of a parametrised relative framed link lie in its region. -/
theorem IsRelLinkParam.subset {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) : bandSet b ∪ arcSet a ⊆ N := by
  rintro x (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
  · exact interior_subset (h.2.1 i s t ht)
  · exact (h.2.2.2.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1

/-- A relative framed link lies in its region. -/
theorem Directed.IsRelLink.link_subset {L : Set W} (hL : Directed.IsRelLink I N ξ L) : L ⊆ N := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  exact hp.subset

/-- **Pushing a parametrisation forward.**  Let `f : W → W'` be a smooth map which is injective
on a relative framed link of the region `N` and has injective differential at its points.
Suppose that `f` sends the points of the link off the boundary of `N` into the region `N'` off
its boundary and the points of the link on the boundary of `N` into `N'` on its boundary, and
that it sends each framed point `ξ i t` on the link to `ξ' i t`.  Then `f` carries a
parametrisation of the link to a parametrisation of a relative framed link of `N'` with the
framed points `ξ'`. -/
theorem IsRelLinkParam.comp_left {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) {f : W → W'} (hf : ContMDiff I I' ∞ f)
    (hinj : InjOn f (bandSet b ∪ arcSet a))
    (hd : ∀ x ∈ bandSet b ∪ arcSet a, Function.Injective (mfderiv I I' f x))
    (hint : ∀ x ∈ bandSet b ∪ arcSet a, x ∉ regionBoundary I N →
      f x ∈ N' \ regionBoundary I' N')
    (hbd : ∀ x ∈ bandSet b ∪ arcSet a, x ∈ regionBoundary I N →
      f x ∈ N' ∩ regionBoundary I' N')
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ bandSet b ∪ arcSet a →
      ξ i t ∈ regionBoundary I N → f (ξ i t) = ξ' i t) :
    IsRelLinkParam I' N' ξ' (fun i p => f (b i p)) (fun j p => f (a j p)) := by
  obtain ⟨hb, hbN, hsm, hder, hemb, hba, haN, hend, hall⟩ := h
  have mb : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ bandSet b ∪ arcSet a := fun i s t ht =>
    Or.inl ⟨i, s, t, ht, rfl⟩
  have ma : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p ∈ bandSet b ∪ arcSet a :=
    fun j p hp => Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
  -- the points of the annuli go to points of `N'` off its boundary
  have hband : ∀ i s t, |t| ≤ 1 →
      f (b i (s, t)) ∈ interior N' ∧ I'.IsInteriorPoint (f (b i (s, t))) := fun i s t ht =>
    mem_diff_regionBoundary_iff.1 (hint _ (mb i s t ht)
      (mem_diff_regionBoundary_iff.2 ⟨hbN i s t ht, hb.2.2.2.2 i s t ht⟩).2)
  -- the two ends of a rectangle
  have m0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨left_mem_Icc.2 zero_le_one, ht⟩
  have m1 : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩
  have e0 : ∀ j i, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (-t) → f (a j (0, t)) = ξ' i (-t) := by
    intro j i t ht he
    have hb0 : a j (0, t) ∈ regionBoundary I N := (haN j _ (m0 t ht)).2.2 (Or.inl rfl)
    have hmem := ma j _ (m0 t ht)
    rw [he] at hb0 hmem ⊢
    exact hξ i (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩ hmem hb0
  have e1 : ∀ j i, ∀ t ∈ Icc (-1 : ℝ) 1, a j (1, t) = ξ i t → f (a j (1, t)) = ξ' i t := by
    intro j i t ht he
    have hb1 : a j (1, t) ∈ regionBoundary I N := (haN j _ (m1 t ht)).2.2 (Or.inr rfl)
    have hmem := ma j _ (m1 t ht)
    rw [he] at hb1 hmem ⊢
    exact hξ i t ht hmem hb1
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.le, zero_le_one⟩
  refine ⟨hb.comp_of_injOn hf (hinj.mono subset_union_left) (fun x hx => hd x (Or.inl hx)) ?_,
    fun i s t ht => (hband i s t ht).1, fun j => hf.comp_contMDiffOn (hsm j), fun j p hp => ?_,
    fun j j' p hp p' hp' he => hemb j j' p hp p' hp' (hinj (ma j p hp) (ma j' p' hp') he),
    fun i j s t ht p hp he => hba i j s t ht p hp (hinj (mb i s t ht) (ma j p hp) he),
    fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · rintro _ ⟨i, s, t, ht, rfl⟩
    exact (hband i s t ht).2
  · have hcomp : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' (f ∘ a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p =
        (mfderiv I I' f (a j p)).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
      mfderiv_comp_mfderivWithin p (hf.mdifferentiableAt (by simp))
        ((hsm j).mdifferentiableOn (by simp) p hp) (SlabBand.uniqueMDiffOn_rect p hp)
    change Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' (f ∘ a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p)
    rw [hcomp]
    exact (hd _ (ma j p hp)).comp (hder j p hp)
  · by_cases hp' : a j p ∈ regionBoundary I N
    · have h' := hbd _ (ma j p hp) hp'
      exact ⟨h'.1, iff_of_true h'.2 ((haN j p hp).2.1 hp')⟩
    · have h' := hint _ (ma j p hp) hp'
      exact ⟨h'.1, iff_of_false h'.2 fun he => hp' ((haN j p hp).2.2 he)⟩
  · obtain ⟨i, i', hi⟩ := hend j
    exact ⟨i, i', fun t ht => ⟨e0 j i t ht (hi t ht).1, e1 j i' t ht (hi t ht).2⟩⟩
  · obtain ⟨j, hj⟩ := hall i
    refine ⟨j, hj.imp (fun he => ?_) fun he => ?_⟩
    · have h' := e0 j i 0 h00 (by rw [he, neg_zero])
      rwa [neg_zero] at h'
    · exact e1 j i 0 h00 he

/-- **The isotopy of a family of maps.**  Let `F u : W → W'` be maps depending smoothly on the
real parameter `u` jointly with the point.  Suppose that for every `u` in `[0, 1]` the map `F u`
is injective on the relative framed link `L` of the region `N` with injective differential at
its points, sends the points of `L` off the boundary of `N` into the region `N'` off its
boundary and the points of `L` on the boundary of `N` into `N'` on its boundary, and sends each
framed point `ξ i t` on `L` to `ξ' i t`.  Then the images of `L` under `F 0` and `F 1` are
joined by an isotopy of relative framed links of `N'` with the framed points `ξ'`. -/
theorem Directed.IsRelLink.relBandIsotopic_image_of_family {L : Set W}
    (hL : Directed.IsRelLink I N ξ L)
    (F : ℝ → W → W') (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ fun z : ℝ × W => F z.1 z.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (F u) L)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, Function.Injective (mfderiv I I' (F u) x))
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, x ∉ regionBoundary I N →
      F u x ∈ N' \ regionBoundary I' N')
    (hbd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, x ∈ regionBoundary I N →
      F u x ∈ N' ∩ regionBoundary I' N')
    (hξ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ L →
      ξ i t ∈ regionBoundary I N → F u (ξ i t) = ξ' i t) :
    Directed.RelBandIsotopic I' N' ξ' (F 0 '' L) (F 1 '' L) := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  have hFu : ∀ u : ℝ, ContMDiff I I' ∞ (F u) := fun u =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨n, m, fun u i p => F u (b i p), fun u j p => F u (a j p), fun i => ?_, fun j => ?_,
    fun u hu => hp.comp_left (hFu u) (hinj u hu) (hd u hu) (hint u hu) (hbd u hu) (hξ u hu),
    ?_, ?_⟩
  · exact hF.comp (contDiff_fst.contMDiff.prodMk ((hp.1.1 i).comp contDiff_snd.contMDiff))
  · exact hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((hp.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))
  · rw [image_union, bandSet_comp, arcSet_map]
  · rw [image_union, bandSet_comp, arcSet_map]

/-- **The isotopy of a family of maps of one region.**  Let `F u : W → W` be maps depending
smoothly on the real parameter `u` jointly with the point.  Suppose that for every `u` in
`[0, 1]` the map `F u` is injective on the relative framed link `L` of the region `N` with
injective differential at its points, sends the points of `L` off the boundary of `N` into `N`
off its boundary and fixes the points of `L` on the boundary of `N`.  Then the images of `L`
under `F 0` and `F 1` are joined by an isotopy of relative framed links of `N`. -/
theorem Directed.IsRelLink.relBandIsotopic_image_of_fixed {L : Set W}
    (hL : Directed.IsRelLink I N ξ L)
    (F : ℝ → W → W) (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => F z.1 z.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (F u) L)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, Function.Injective (mfderiv I I (F u) x))
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, x ∉ regionBoundary I N →
      F u x ∈ N \ regionBoundary I N)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, x ∈ regionBoundary I N → F u x = x) :
    Directed.RelBandIsotopic I N ξ (F 0 '' L) (F 1 '' L) :=
  hL.relBandIsotopic_image_of_family F hF hinj hd hint
    (fun u hu x hx hx' => by
      rw [hfix u hu x hx hx']
      exact ⟨hL.link_subset hx, hx'⟩)
    fun u hu i t _ hx hx' => hfix u hu _ hx hx'

/-- **Ambient isotopies give isotopies of bands.**  A family of diffeomorphisms `Ξ u` of `W`,
depending smoothly on the real parameter `u` jointly with the point, which for `u` in `[0, 1]`
carry the region `N` onto itself and fix every point of the boundary of `N`, moves every
relative framed link `L` of `N` from `Ξ 0 '' L` to `Ξ 1 '' L` through an isotopy of bands. -/
theorem Directed.IsRelLink.relBandIsotopic_image_diffeomorph {L : Set W}
    (hL : Directed.IsRelLink I N ξ L)
    (Ξ : ℝ → W ≃ₘ⟮I, I⟯ W) (hΞ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => Ξ z.1 z.2)
    (hN : ∀ u ∈ Icc (0 : ℝ) 1, Ξ u '' N = N)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ regionBoundary I N, Ξ u x = x) :
    Directed.RelBandIsotopic I N ξ (Ξ 0 '' L) (Ξ 1 '' L) := by
  refine hL.relBandIsotopic_image_of_fixed (fun u => Ξ u) hΞ (fun u _ => (Ξ u).injective.injOn)
    (fun u _ x _ => injective_mfderiv_of_leftInverse
      ((Ξ u).contMDiff.mdifferentiableAt (by simp))
      ((Ξ u).symm.contMDiff.mdifferentiableAt (by simp)) (Ξ u).symm_apply_apply)
    (fun u hu x hx hx' => ⟨?_, fun hb => hx' ?_⟩) fun u hu x _ hx' => hfix u hu x hx'
  · rw [← hN u hu]
    exact mem_image_of_mem _ (hL.link_subset hx)
  · have he : Ξ u x = x := (Ξ u).injective (hfix u hu _ hb)
    rwa [he] at hb

end Skein
