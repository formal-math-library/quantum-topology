import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Topology.HomeomorphPaste
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UnitInterval

/-!
# Pasting isotopies relative to a set

An isotopy relative to a set is carried by a homeomorphism, is extended by the identity from a
closed part, and is put together from isotopies of finitely many clopen parts. A homeomorphism of
a closed ball that fixes the sphere is isotopic to the identity relative to it, by the Alexander
trick.

## Main results

* `Canon.IsIsotopicToIdRel.conj`
* `Canon.isIsotopicToIdRel_of_eqOn`: the identity off a closed part.
* `Canon.isIsotopicToIdRel_of_clopens`
* `Canon.isIsotopicToIdRel_closedBall`
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}

/-- An isotopy relative to a set is carried over by a homeomorphism. -/
theorem IsIsotopicToIdRel.conj {f : X ≃ₜ X} (hf : IsIsotopicToIdRel A f) (e : X ≃ₜ Y) :
    IsIsotopicToIdRel (e '' A) (e.symm.trans (f.trans e)) := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := hf
  let E := (Homeomorph.refl I).prodCongr e
  refine ⟨E.symm.trans (F.trans E), fun p => hF _, fun y => ?_, fun y => ?_, ?_⟩
  · simp [E, hF0]
  · simp [E, hF1]
  · rintro s _ ⟨x, hx, rfl⟩
    simp [E, hFA s x hx]

/-- A homeomorphism that is the identity on `B` and, on the closed part `C` that makes up the space
with `B`, is isotopic to the identity relative to `B`, is so on the whole space. -/
theorem isIsotopicToIdRel_of_eqOn [CompactSpace X] [T2Space X] {C B : Set X} (hC : IsClosed C)
    (hB : IsClosed B) (hu : C ∪ B = univ) {f : X ≃ₜ X} (hfB : EqOn f id B) (g : C ≃ₜ C)
    (hg : ∀ x : C, f x = g x) (h : IsIsotopicToIdRel {x : C | (x : X) ∈ B} g) :
    IsIsotopicToIdRel B f := by
  obtain ⟨G, hG, hG0, hG1, hGB⟩ := h
  let C' : Set (I × X) := univ ×ˢ C
  let B' : Set (I × X) := univ ×ˢ B
  have hu' : C' ∪ B' = univ := by rw [← prod_union, hu, univ_prod_univ]
  let e : C' ≃ₜ I × C := (Homeomorph.Set.prod univ C).trans
    ((Homeomorph.Set.univ I).prodCongr (Homeomorph.refl C))
  have he : ∀ q : C', e q = (q.1.1, ⟨q.1.2, q.2.2⟩) := fun q => rfl
  have hes : ∀ q : I × C, ((e.symm q : C') : I × X) = (q.1, (q.2 : X)) := fun q => rfl
  have hmem : ∀ q : I × C, ((G q).2 : X) ∈ B → (q.2 : X) ∈ B := fun q hq => by
    have h' := hGB (G q).1 (G q).2 hq
    rw [show ((G q).1, (G q).2) = G q from rfl] at h'
    rw [show q = G q from G.injective h'.symm]
    exact hq
  obtain ⟨H, hH, hH'⟩ := exists_homeomorph_paste (A := C') (B := B') (A' := C') (B' := B')
    (isClosed_univ.prod hC) (isClosed_univ.prod hB) hu' hu' ((e.trans G).trans e.symm)
    (Homeomorph.refl B') (fun q hqC hqB => by
      rw [Homeomorph.trans_apply, Homeomorph.trans_apply, he, hGB _ _ hqB.2, hes]
      rfl)
    (fun q hq => ⟨mem_univ _, hmem (e q) (by
      rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hes] at hq
      exact hq.2)⟩)
  have hHC : ∀ (s : I) (x : C), H (s, x) = ((G (s, x)).1, ((G (s, x)).2 : X)) := fun s x =>
    (hH ⟨(s, x), mem_univ s, x.2⟩).trans (hes _)
  have hHB : ∀ (s : I) (x : X), x ∈ B → H (s, x) = (s, x) := fun s x hx =>
    hH' ⟨(s, x), mem_univ s, hx⟩
  have hcases : ∀ x, x ∈ C ∨ x ∈ B := fun x => hu.ge (mem_univ x)
  refine ⟨H, fun p => ?_, fun x => ?_, fun x => ?_, hHB⟩
  · obtain ⟨s, x⟩ := p
    rcases hcases x with hx | hx
    · rw [hHC s ⟨x, hx⟩]
      exact hG _
    · rw [hHB s x hx]
  · rcases hcases x with hx | hx
    · rw [hHC 0 ⟨x, hx⟩, hG0]
    · exact hHB 0 x hx
  · rcases hcases x with hx | hx
    · rw [hHC 1 ⟨x, hx⟩, hG1, hg ⟨x, hx⟩]
    · rw [hHB 1 x hx, hfB hx]
      rfl

/-- A homeomorphism that keeps each of finitely many disjoint clopen parts making up the space, and
on each is isotopic to the identity relative to `A`, is so on the whole space. -/
theorem isIsotopicToIdRel_of_clopens {ι : Type*} (C : ι → Set X) (hC : ∀ i, IsOpen (C i))
    (hdisj : Pairwise (Disjoint on C)) (hu : ⋃ i, C i = univ) {f : X ≃ₜ X}
    (g : ∀ i, C i ≃ₜ C i) (hg : ∀ i (x : C i), f x = g i x)
    (h : ∀ i, IsIsotopicToIdRel {x : C i | (x : X) ∈ A} (g i)) : IsIsotopicToIdRel A f := by
  choose G hG hG0 hG1 hGA using h
  have hmem : ∀ x, ∃ i, x ∈ C i := fun x => mem_iUnion.1 (hu.ge (mem_univ x))
  choose idx hidx using hmem
  have huniq : ∀ {x i}, x ∈ C i → idx x = i := fun {x i} hx => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hidx x) hx
  -- the maps of the cylinder, piece by piece
  let Φ : (∀ i, I × C i ≃ₜ I × C i) → I × X → I × X := fun K p =>
    ((K (idx p.2) (p.1, ⟨p.2, hidx p.2⟩)).1, ((K (idx p.2) (p.1, ⟨p.2, hidx p.2⟩)).2 : X))
  have hΦ : ∀ K s i (x : C i), Φ K (s, x) = ((K i (s, x)).1, ((K i (s, x)).2 : X)) := by
    rintro K s i ⟨x, hx⟩
    obtain rfl := huniq hx
    rfl
  have hcont : ∀ K, Continuous (Φ K) := fun K => by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, x⟩
    obtain ⟨i, hx⟩ : ∃ i, x ∈ C i := ⟨_, hidx x⟩
    have hj : IsOpenEmbedding (Prod.map id Subtype.val : I × C i → I × X) :=
      IsOpenEmbedding.id.prodMap (hC i).isOpenEmbedding_subtypeVal
    refine (hj.continuousAt_iff (x := (s, ⟨x, hx⟩))).1 ?_
    rw [show Φ K ∘ (Prod.map id Subtype.val) = fun q : I × C i =>
      ((K i q).1, ((K i q).2 : X)) from funext fun q => hΦ K q.1 i q.2]
    fun_prop
  have hinv : ∀ K, LeftInverse (Φ fun i => (K i).symm) (Φ K) := fun K ⟨s, x⟩ => by
    have h1 := hΦ K s (idx x) ⟨x, hidx x⟩
    rw [show Φ K (s, x) = _ from h1]
    refine (hΦ (fun i => (K i).symm) _ (idx x) _).trans ?_
    simp
  let H : I × X ≃ₜ I × X :=
    { toFun := Φ G
      invFun := Φ fun i => (G i).symm
      left_inv := hinv G
      right_inv := fun p => by simpa using hinv (fun i => (G i).symm) p
      continuous_toFun := hcont G
      continuous_invFun := hcont fun i => (G i).symm }
  refine ⟨H, fun p => hG _ _, fun x => ?_, fun x => ?_, fun s x hx => ?_⟩
  · show Φ G (0, ((⟨x, hidx x⟩ : C (idx x)) : X)) = _
    rw [hΦ, hG0]
  · show Φ G (1, ((⟨x, hidx x⟩ : C (idx x)) : X)) = _
    rw [hΦ, hG1]
    exact Prod.ext rfl (hg (idx x) ⟨x, hidx x⟩).symm
  · show Φ G (s, ((⟨x, hidx x⟩ : C (idx x)) : X)) = _
    rw [hΦ, hGA (idx x) s ⟨x, hidx x⟩ hx]

/-- The Alexander trick: a homeomorphism of a closed ball that fixes the sphere is isotopic to the
identity relative to the sphere. -/
theorem isIsotopicToIdRel_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hf : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x) :
    IsIsotopicToIdRel {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1} f := by
  classical
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- the map of space
  let G : E → E := fun y => if hy : y ∈ closedBall (0 : E) 1 then f ⟨y, hy⟩ else y
  have hGball : ∀ y : closedBall (0 : E) 1, G y = f y := fun y => dif_pos y.2
  have hGout : ∀ y, 1 ≤ ‖y‖ → G y = y := fun y hy => by
    by_cases h : y ∈ closedBall (0 : E) 1
    · rw [show G y = (f ⟨y, h⟩ : E) from dif_pos h,
        hf ⟨y, h⟩ (le_antisymm (mem_closedBall_zero_iff.1 h) hy)]
    · exact dif_neg h
  have hGc : Continuous G := by
    rw [← continuousOn_univ, show (univ : Set E) = closedBall 0 1 ∪ {y | 1 ≤ ‖y‖} from
      (eq_univ_of_forall fun y => (le_total ‖y‖ 1).imp mem_closedBall_zero_iff.2 id).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hGout) isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp f.continuous).congr fun y => (hGball y).symm
  have hGb : ∀ y, ‖G y - y‖ ≤ 2 := fun y => by
    rcases le_total ‖y‖ 1 with hy | hy
    · have hfy := mem_closedBall_zero_iff.1 (f ⟨y, mem_closedBall_zero_iff.2 hy⟩).2
      rw [show G y = (f ⟨y, mem_closedBall_zero_iff.2 hy⟩ : E) from hGball ⟨y, _⟩]
      exact (norm_sub_le _ _).trans (by linarith)
    · simp [hGout y hy]
  -- the isotopy
  let h : ℝ → E → E := fun t x => x + t • (G (t⁻¹ • x) - t⁻¹ • x)
  have hc : Continuous (uncurry h) := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · have hsmall : Filter.Tendsto (fun z : ℝ × E => z.1 • (G (z.1⁻¹ • z.2) - z.1⁻¹ • z.2))
          (𝓝 (0, x)) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun z : ℝ × E => ‖z.1‖ * 2) (fun z => ?_)
          (Continuous.tendsto' (by fun_prop) _ _ (by simp))
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)
      simpa [ContinuousAt, uncurry_def, h] using (continuous_snd.tendsto ((0 : ℝ), x)).add hsmall
    · exact continuousAt_snd.add (continuousAt_fst.smul ((hGc.continuousAt.comp
        ((continuousAt_fst.inv₀ ht).smul continuousAt_snd)).sub
          ((continuousAt_fst.inv₀ ht).smul continuousAt_snd)))
  have hz : ∀ x, h 0 x = x := fun x => by simp [h]
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, t ≤ ‖x‖ → h t x = x := fun t ht x hx => by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hz x
    · simp [h, hGout (t⁻¹ • x) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.1)]
        calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht0.ne').symm
          _ ≤ t⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 ht.1))]
  have hscale : ∀ t, t ≠ 0 → ∀ x, h t x = t • G (t⁻¹ • x) := fun t ht x => by
    simp [h, smul_sub, smul_inv_smul₀ ht]
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ t → ‖h t x‖ ≤ t := fun t ht x hx => by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rwa [hz]
    · have hy : t⁻¹ • x ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.1)]
        calc t⁻¹ * ‖x‖ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 ht.1)
          _ = 1 := inv_mul_cancel₀ ht0.ne'
      rw [hscale t ht0.ne', norm_smul, Real.norm_of_nonneg ht.1, hGball ⟨_, hy⟩]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (f ⟨_, hy⟩).2) ht.1).trans_eq
        (mul_one t)
  let F : I × closedBall (0 : E) 1 → I × closedBall (0 : E) 1 := fun p =>
    (p.1, ⟨h p.1 p.2, mem_closedBall_zero_iff.2 <| by
      rcases le_total ‖(p.2 : E)‖ (p.1 : ℝ) with hle | hle
      · exact (hball _ p.1.2 _ hle).trans p.1.2.2
      · rw [hfix _ p.1.2 _ hle]
        exact mem_closedBall_zero_iff.1 p.2.2⟩)
  have hFc : Continuous F := continuous_fst.prodMk <| Continuous.subtype_mk
    (hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _
  have hFb : Bijective F := by
    have hinj : ∀ t : I, Injective (h t) := fun t => by
      rcases eq_or_ne (t : ℝ) 0 with ht | ht
      · intro x y hxy
        simpa [ht, hz] using hxy
      · intro x y hxy
        rw [hscale _ ht, hscale _ ht] at hxy
        have hG : Injective G := by
          intro a b hab
          rcases le_total ‖a‖ 1 with ha | ha <;> rcases le_total ‖b‖ 1 with hb | hb
          · rw [hGball ⟨a, mem_closedBall_zero_iff.2 ha⟩,
              hGball ⟨b, mem_closedBall_zero_iff.2 hb⟩] at hab
            exact congrArg Subtype.val (f.injective (Subtype.ext hab))
          · rw [hGball ⟨a, mem_closedBall_zero_iff.2 ha⟩, hGout b hb] at hab
            have hb1 : ‖b‖ = 1 := le_antisymm
              (hab ▸ mem_closedBall_zero_iff.1 (f ⟨a, _⟩).2) hb
            have := f.injective (show f ⟨a, mem_closedBall_zero_iff.2 ha⟩ =
              f ⟨b, mem_closedBall_zero_iff.2 hb1.le⟩ by
                rw [hf ⟨b, _⟩ hb1]
                exact Subtype.ext hab)
            exact congrArg Subtype.val this
          · rw [hGball ⟨b, mem_closedBall_zero_iff.2 hb⟩, hGout a ha] at hab
            have ha1 : ‖a‖ = 1 := le_antisymm
              (hab ▸ mem_closedBall_zero_iff.1 (f ⟨b, _⟩).2) ha
            have := f.injective (show f ⟨a, mem_closedBall_zero_iff.2 ha1.le⟩ =
              f ⟨b, mem_closedBall_zero_iff.2 hb⟩ by
                rw [hf ⟨a, _⟩ ha1]
                exact Subtype.ext hab)
            exact congrArg Subtype.val this
          · rwa [hGout a ha, hGout b hb] at hab
        exact smul_right_injective E (inv_ne_zero ht) (hG (smul_right_injective E ht hxy))
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · obtain ⟨s, x⟩ := p
      obtain ⟨s', x'⟩ := q
      obtain rfl : s = s' := congrArg Prod.fst hpq
      exact Prod.ext rfl (Subtype.ext (hinj s (congrArg Subtype.val (congrArg Prod.snd hpq))))
    · obtain ⟨s, y⟩ := q
      rcases eq_or_ne (s : ℝ) 0 with hs | hs
      · exact ⟨(s, y), Prod.ext rfl (Subtype.ext (by simp [F, hs, hz]))⟩
      · rcases le_total ‖(y : E)‖ (s : ℝ) with hle | hle
        · have hy : (s : ℝ)⁻¹ • (y : E) ∈ closedBall (0 : E) 1 := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 s.2.1)]
            exact (inv_mul_le_one₀ (lt_of_le_of_ne s.2.1 hs.symm)).2 hle
          have hw : (s : ℝ) • (f.symm ⟨_, hy⟩ : E) ∈ closedBall (0 : E) 1 := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
            exact mul_le_one₀ s.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 (f.symm _).2)
          refine ⟨(s, ⟨_, hw⟩), Prod.ext rfl (Subtype.ext ?_)⟩
          show h s _ = (y : E)
          rw [hscale _ hs, inv_smul_smul₀ hs, hGball, f.apply_symm_apply, smul_inv_smul₀ hs]
        · exact ⟨(s, y), Prod.ext rfl (Subtype.ext (hfix _ s.2 _ hle))⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb) hFc, fun p => rfl,
    fun x => Prod.ext rfl (Subtype.ext (hz _)), fun x => Prod.ext rfl (Subtype.ext ?_),
    fun s x hx => Prod.ext rfl (Subtype.ext (hfix _ s.2 _ (s.2.2.trans_eq hx.symm)))⟩
  show h 1 x = f x
  simp [h, hGball]

end Canon

end
