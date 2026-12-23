import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap

/-!
# Cut systems differ by a word of twists along non-separating curves

Every map composed of twists along non-separating curves and of isotopies is the composite of a
word of positive bands with non-separating cores followed by one isotopy. Curves crossing once
are exchanged by such maps, so cut systems of equally many curves differ by one.

## Main results

* `SignedBand.exists_isPositive`: every twist is a twist along a positive band;
* `SignedBand.exists_isPositive_subset`: curves in open sets have positive bands there;
* `exists_word_image_eq`: cut systems of a connected surface differ by a word and an
  isotopy.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

namespace SignedBand

omit [T2Space F] in
/-- The image of a positive band under an orientation-preserving diffeomorphism is positive. -/
theorem IsPositive.map {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F']
    {o : ManifoldOrientation (𝓡 2) F}
    {o' : ManifoldOrientation (𝓡 2) F'} {b : SignedBand F} (hb : b.IsPositive o)
    {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F'} (hφ : IsOrientationPreserving o o' φ) :
    (b.map φ).IsPositive o' := fun p => by
  have h := (hb p).comp (hφ (b.band p))
  change PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (φ ∘ b.band) p).toLinearMap _ _
  rw [differential_comp (φ.mdifferentiable (by simp) _)
    (b.isAnnularBand.contMDiff.mdifferentiableAt (by simp))]
  exact h

omit [T2Space F] in
/-- The band with the other sign is as positive as the band. -/
theorem IsPositive.inverse {o : ManifoldOrientation (𝓡 2) F} {b : SignedBand F}
    (hb : b.IsPositive o) : b.inverse.IsPositive o := hb

omit [T2Space F] in
/-- An annular band, or the band run in the other sense across its core, is positive. -/
theorem isPositive_or_flip (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (ε : ℤˣ) :
    (⟨e, he, ε⟩ : SignedBand F).IsPositive o ∨
      (⟨fun q => e (q.1, -q.2), he.flip, ε⟩ : SignedBand F).IsPositive o := by
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  let oP := ManifoldOrientation.ofVectorSpace (prodOrientation realOrientation realOrientation)
  have hall : ∀ (o' : ManifoldOrientation (𝓡 2) F) (f : ℝ × ℝ → F), IsAnnularBand (𝓡 2) f →
      PreservesOrientationAt oP o' f 0 → ∀ p, PreservesOrientationAt oP o' f p :=
    fun o' f hf h p => h.of_isPreconnected isPreconnected_univ
      (fun y _ => hf.contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => hf.bijective_mfderiv y)
      (mem_univ _) (mem_univ p)
  rcases preservesOrientationAt_or_neg (o := oP) (o' := o) (he.bijective_mfderiv 0) with h | h
  · exact .inl (hall o e he h)
  · refine .inr fun p => ?_
    let r : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
    have hneg : PreservesOrientation (LinearEquiv.neg ℝ).toLinearMap realOrientation
        (-realOrientation) :=
      (preservesOrientation_or_neg (LinearEquiv.neg ℝ).bijective realOrientation
        realOrientation).resolve_left fun hn => by
        rw [preservesOrientation_self_iff_det_pos, LinearMap.det_ring] at hn
        norm_num at hn
    have hd := (preservesOrientation_id realOrientation).prodMap hneg
    rw [prodOrientation_neg_right] at hd
    have hh : PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (r p)).toLinearMap
        (-prodOrientation realOrientation realOrientation) (o.orient (e (r p))) := by
      have h' : PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (r p)).toLinearMap
          (prodOrientation realOrientation realOrientation) (-o.orient (e (r p))) :=
        hall (-o) e he h (r p)
      generalize o.orient (e (r p)) = a at h' ⊢
      have h2 := preservesOrientation_neg_iff.2 h'
      have e2 : - -a = a := neg_neg a
      convert h2 using 1
      exact e2.symm
    have hc := hd.comp hh
    change PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ r) p).toLinearMap _ _
    rw [differential_comp (he.contMDiff.mdifferentiableAt (by simp))
      r.differentiableAt.mdifferentiableAt,
      show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) r p = (r : ℝ × ℝ →L[ℝ] ℝ × ℝ) from
        mfderiv_eq_fderiv.trans r.fderiv]
    exact hc

/-- Every twist along a band in either sense is the twist along a positive band with the same
points and core; its sign is the sense exactly when the band preserves the orientation. -/
theorem exists_isPositive (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (ε : ℤˣ) :
    ∃ b : SignedBand F, b.IsPositive o ∧ range b.band = range e ∧
      b.core.range = range (fun x => e (x, 0)) ∧ (∀ p, b.twist p = Band.twist e ε p) ∧
      (b.sign = ε ↔ PreservesOrientationAt (ManifoldOrientation.ofVectorSpace
        (prodOrientation realOrientation realOrientation)) o e 0) := by
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  by_cases hpos : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace
    (prodOrientation realOrientation realOrientation)) o e 0
  · exact ⟨⟨e, he, ε⟩, fun p => hpos.of_isPreconnected isPreconnected_univ
      (fun y _ => he.contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => he.bijective_mfderiv y)
      (mem_univ _) (mem_univ p), rfl, rfl, fun p => rfl, iff_of_true rfl hpos⟩
  · have h := (isPositive_or_flip o he ε).resolve_left fun h => hpos (h 0)
    refine ⟨⟨fun q => e (q.1, -q.2), he.flip, -ε⟩, h, ?_, ?_, fun x => ?_,
      iff_of_false (neg_units_ne_self ε) hpos⟩
    · exact (Involutive.surjective fun q : ℝ × ℝ => by simp :
        Surjective fun q : ℝ × ℝ => (q.1, -q.2)).range_comp e
    · exact congrArg range (funext fun x => by simp [core])
    · change Band.twist (fun q => e (q.1, -q.2)) ((-ε : ℤˣ) : ℤ) x = _
      by_cases hx : x ∈ range e
      · obtain ⟨q, rfl⟩ := hx
        have h := Band.twist_apply he.flip ((-ε : ℤˣ) : ℤ) (q.1, -q.2)
        simp only [neg_neg] at h
        rw [h, Band.twist_apply he]
        simp only [Band.shear, Band.step_neg, Units.val_neg, neg_neg]
        rw [show q.1 + ((-(ε : ℤ) : ℤ) : ℝ) * (1 - Band.step q.2) =
            q.1 + ((ε : ℤ) : ℝ) * Band.step q.2 + ((-(ε : ℤ) : ℤ) : ℝ) by push_cast; ring,
          he.apply_add_int]
      · rw [Band.twist_of_notMem hx, Band.twist_of_notMem]
        rintro ⟨q, hq⟩
        exact hx ⟨_, hq⟩

/-- A curve in an open set is the core of a positive band of either sign inside the set. -/
theorem exists_isPositive_subset (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {γ : SimpleClosedCurve (𝓡 2) F} (hγ : γ.range ⊆ U) (ε : ℤˣ) :
    ∃ b : SignedBand F, b.IsPositive o ∧ b.sign = ε ∧ range b.band ⊆ U ∧
      b.core.range = γ.range := by
  obtain ⟨e, he, hec, heU⟩ := exists_annularBand_subset o hU hγ
  obtain ⟨b, hb, hr, hc, -, -⟩ := exists_isPositive o he 1
  have hc' : b.core.range = γ.range := hc.trans (hec ▸ rfl)
  rcases eq_or_ne b.sign ε with h | h
  · exact ⟨b, hb, h, hr.trans_subset heU, hc'⟩
  · exact ⟨b.inverse, hb.inverse, (Int.units_ne_iff_eq_neg.1 h.symm).symm, hr.trans_subset heU,
      hc'⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- A twist carries its core to itself. -/
theorem image_twist_range_core (b : SignedBand F) : b.twist '' b.core.range = b.core.range := by
  have key : ∀ t, b.twist (b.core t) = b.core (t + (b.sign : ℤ) * Band.step 0) := fun t =>
    Band.twist_apply b.isAnnularBand _ (t, 0)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, (key t).symm⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨_, ⟨t - (b.sign : ℤ) * Band.step 0, rfl⟩, (key _).trans ?_⟩
    rw [sub_add_cancel]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The core of the image of a band is the image of the core. -/
theorem range_core_map {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] (b : SignedBand F) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') :
    (b.map φ).core.range = φ '' b.core.range :=
  range_comp φ fun t => b.band (t, 0)

omit [IsManifold (𝓡 2) ∞ F] in
/-- A diffeomorphism carries the twist along a band to the twist along its image. -/
theorem twist_map_apply {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [T2Space F'] (b : SignedBand F)
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') (p : F) :
    (b.map φ).twist (φ p) = φ (b.twist p) :=
  (Band.comp_twist φ.bijective b.isAnnularBand (b.map φ).isAnnularBand _ p).symm

end SignedBand

namespace TwistWord

omit [IsManifold (𝓡 2) ∞ F] in
/-- A diffeomorphism carries the composite of a word to that of its image. -/
theorem toDiffeomorph_map {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [T2Space F'] (w : List (SignedBand F))
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') (p : F) :
    toDiffeomorph (w.map fun b => b.map φ) (φ p) = φ (toDiffeomorph w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    change toDiffeomorph _ ((b.map φ).twist (φ p)) = _
    rw [b.twist_map_apply]
    exact ih _

omit [IsManifold (𝓡 2) ∞ F] in
/-- The composite of a word is composed of twists. -/
theorem isTwistGenerated_toDiffeomorph (w : List (SignedBand F)) :
    IsTwistGenerated (𝓡 2) (toDiffeomorph w) := by
  induction w with
  | nil => exact .id
  | cons b w ih => exact ih.comp (.twist (b.sign : ℤ) b.isAnnularBand)

end TwistWord

/-- The map is the composite of a word of positive bands with non-separating cores, followed by
an isotopy. -/
private def IsWordMap (o : ManifoldOrientation (𝓡 2) F) (T : F → F) : Prop :=
  ∃ (w : List (SignedBand F)) (h : F → F),
    (∀ b ∈ w, b.IsPositive o ∧ IsPreconnected b.core.rangeᶜ) ∧
      IsCompactlyIsotopicToId (𝓡 2) h ∧ T = h ∘ TwistWord.toDiffeomorph w

private lemma IsWordMap.isTwistGenerated {o : ManifoldOrientation (𝓡 2) F} {T : F → F}
    (hT : IsWordMap o T) : IsTwistGenerated (𝓡 2) T := by
  obtain ⟨w, h, -, hh, rfl⟩ := hT
  exact (IsTwistGenerated.of_isotopy hh).comp (TwistWord.isTwistGenerated_toDiffeomorph w)

private lemma IsWordMap.of_isotopy (o : ManifoldOrientation (𝓡 2) F) {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) : IsWordMap o h :=
  ⟨[], h, by simp, hh, rfl⟩

private lemma IsWordMap.comp {o : ManifoldOrientation (𝓡 2) F} {g h : F → F}
    (hg : IsWordMap o g) (hh : IsWordMap o h) : IsWordMap o (g ∘ h) := by
  obtain ⟨u, k, hu, hk, rfl⟩ := hg
  obtain ⟨v, l, hv, hl, rfl⟩ := hh
  obtain ⟨l', hl', hll, -⟩ := hl.isIsotopicToIdIn_univ.exists_inverse
  obtain ⟨φ, hφ⟩ := hl'.exists_diffeomorph
  have hop : IsOrientationPreserving o o φ :=
    hφ ▸ hl'.isCompactlyIsotopicToId.isOrientationPreserving
  refine ⟨v ++ u.map fun b => b.map φ, k ∘ l, ?_,
    (hk.isIsotopicToIdIn_univ.comp hl.isIsotopicToIdIn_univ).isCompactlyIsotopicToId,
    funext fun p => ?_⟩
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hv b hb
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      refine ⟨(hu a ha).1.map hop, ?_⟩
      rw [a.range_core_map, ← image_compl_eq (f := ⇑φ) φ.bijective]
      exact (hu a ha).2.image φ φ.contMDiff.continuous.continuousOn
  · have hlφ : ∀ y, φ (l y) = y := fun y => by rw [hφ]; exact hll y
    have hφl : ∀ y, l (φ y) = y := fun y => φ.injective (hlφ (φ y))
    simp only [comp_apply]
    have h := TwistWord.toDiffeomorph_map u φ (l (TwistWord.toDiffeomorph v p))
    rw [hlφ] at h
    rw [TwistWord.toDiffeomorph_append, h, hφl]

private lemma IsWordMap.twist (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (hns : IsPreconnected (range fun x => e (x, 0))ᶜ) (n : ℤ) :
    IsWordMap o (Band.twist e n) := by
  have hunit : ∀ ε : ℤˣ, IsWordMap o (Band.twist e ε) := fun ε => by
    obtain ⟨b, hb, -, hc, ht, -⟩ := SignedBand.exists_isPositive o he ε
    exact ⟨[b], id, by simp [hb, hc, hns],
      (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId, funext fun p => (ht p).symm⟩
  induction n with
  | zero =>
    rw [show Band.twist e 0 = id from funext (Band.twist_zero he)]
    exact .of_isotopy o (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId
  | succ k ih =>
    rw [show Band.twist e ((k : ℤ) + 1) = Band.twist e k ∘ Band.twist e 1 from
      funext (Band.twist_add he _ _)]
    exact ih.comp (hunit 1)
  | pred k ih =>
    rw [show Band.twist e (-(k : ℤ) - 1) = Band.twist e (-k) ∘ Band.twist e (-1) from
      funext fun p => by rw [sub_eq_add_neg]; exact Band.twist_add he _ _ p]
    exact ih.comp (hunit (-1))

private lemma exists_isWordMap_of_chain [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    {U : Set F} (hU : IsOpen U) {γ δ : SimpleClosedCurve (𝓡 2) F}
    (h : IsCrossingChainIn U γ δ) :
    ∃ T S, IsWordMap o T ∧ IsWordMap o S ∧ EqOn T id Uᶜ ∧ LeftInverse S T ∧ RightInverse S T ∧
      T '' γ.range = δ.range := by
  induction h with
  | rel a b h =>
    rcases h with ⟨g, hg, him⟩ | ⟨ha, hb, ht, h1⟩
    · obtain ⟨g', hg', hl, hr⟩ := hg.exists_inverse
      exact ⟨g, g', .of_isotopy o hg.isCompactlyIsotopicToId,
        .of_isotopy o hg'.isCompactlyIsotopicToId, fun _ hx => hg.apply_of_notMem hx, hl, hr, him⟩
    · have hns : ∀ c d : SimpleClosedCurve (𝓡 2) F, c.IsTransverse d →
          (c.range ∩ d.range).ncard = 1 → IsPreconnected c.rangeᶜ := fun c d ht h1 => by
        rw [compl_eq_univ_sdiff]
        exact isPreconnected_diff_of_odd o isOpen_univ isPreconnected_univ (subset_univ _)
          (subset_univ d.range) ht (h1 ▸ odd_one)
      obtain ⟨T, ⟨hT, hfix, S, hS, hl, hr⟩, him⟩ :=
        exists_image_eq_of_ncard_eq_one o hU ha hb ht h1
          (fun T => IsWordMap o T ∧ EqOn T id Uᶜ ∧
            ∃ S, IsWordMap o S ∧ LeftInverse S T ∧ RightInverse S T)
          (fun g hg => by
            obtain ⟨g', hg', hl, hr⟩ := hg.exists_inverse
            exact ⟨.of_isotopy o hg.isCompactlyIsotopicToId,
              fun _ hx => hg.apply_of_notMem hx, g', .of_isotopy o hg'.isCompactlyIsotopicToId,
              hl, hr⟩)
          (fun n e he heU hcore => by
            have hn : IsPreconnected (range fun x => e (x, 0))ᶜ := by
              rcases hcore with hcore | hcore <;> rw [hcore]
              · exact hns a b ht h1
              · exact hns b a ht.symm (by rwa [inter_comm])
            refine ⟨.twist o he hn n,
              fun x hx => Band.twist_of_notMem (fun h => hx (heU h)) n, _, .twist o he hn (-n),
              fun x => ?_, fun x => ?_⟩ <;>
            simp [← Band.twist_add he, Band.twist_zero he])
          fun g k ⟨hg, hgf, g', hg', hgl, hgr⟩ ⟨hk, hkf, k', hk', hkl, hkr⟩ =>
            ⟨hg.comp hk, fun x hx => (congrArg g (hkf hx)).trans (hgf hx), k' ∘ g', hk'.comp hg',
              hgl.comp hkl, hgr.comp hkr⟩
      exact ⟨T, S, hT, hS, hfix, hl, hr, him⟩
  | refl a =>
    exact ⟨id, id, .of_isotopy o (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId,
      .of_isotopy o (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId, fun _ _ => rfl,
      fun _ => rfl, fun _ => rfl, image_id _⟩
  | symm a b _ ih =>
    obtain ⟨T, S, hT, hS, hfix, hl, hr, him⟩ := ih
    refine ⟨S, T, hS, hT, fun x hx => ?_, hr, hl, by rw [← him, hl.image_image]⟩
    conv_lhs => rw [show x = T x from (hfix hx).symm]
    exact hl x
  | trans a b c _ _ ih ih' =>
    obtain ⟨T, S, hT, hS, hfix, hl, hr, him⟩ := ih
    obtain ⟨T', S', hT', hS', hfix', hl', hr', him'⟩ := ih'
    exact ⟨T' ∘ T, S ∘ S', hT'.comp hT, hS.comp hS',
      fun x hx => (congrArg T' (hfix hx)).trans (hfix' hx), hl'.comp hl, hr'.comp hr,
      by rw [image_comp, him, him']⟩

/-- Cut systems of equally many curves of a connected oriented surface differ by a word of
positive bands with non-separating cores, followed by an isotopy. -/
theorem exists_word_image_eq [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F) {n : ℕ}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) F} (hx : IsCutSystem x) (hy : IsCutSystem y) :
    ∃ (w : List (SignedBand F)) (h : F → F),
      (∀ b ∈ w, b.IsPositive o ∧ IsPreconnected b.core.rangeᶜ) ∧
        IsCompactlyIsotopicToId (𝓡 2) h ∧
        ∀ i, h '' (TwistWord.toDiffeomorph w '' (x i).range) = (y i).range := by
  obtain ⟨T, ⟨w, h, hw, hh, rfl⟩, him⟩ := exists_mem_image_eq_of_step (IsWordMap o)
    (.of_isotopy o (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId)
    (fun _ hT => hT.isTwistGenerated) (fun _ _ hg hh => hg.comp hh)
    (fun U γ δ hU hc hγ hδ hnγ hnδ => by
      obtain ⟨T, -, hT, -, hfix, -, -, him⟩ := exists_isWordMap_of_chain o hU
        (isCrossingChainIn_of_isPreconnected_diff o hU hc hγ hδ hnγ hnδ)
      exact ⟨T, hT, hfix, him⟩) hy hx
  exact ⟨w, h, hw, hh, fun i => by rw [← image_comp, him]⟩

end Canon
