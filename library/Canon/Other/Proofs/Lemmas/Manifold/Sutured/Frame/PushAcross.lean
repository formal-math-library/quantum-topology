import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs
import Canon.Other.Proofs.Lemmas.Topology.ComponentsPartition

/-!
# A mouth pushed across a suture

Where the mouth of a core lies in a chart of the edge beside a suture and all squares at it run
straight across, a translation along the chart, cut off inside it, carries the mouth across the
suture and keeps the sides. Each of these ends then has one crossing less.

## Main definitions

* `Canon.Sutured.pushBox`, `Canon.Sutured.Frame.HasPushBox`

## Main results

* `Canon.Sutured.Frame.collarIndex_eq_of_hasPushBox`, `Canon.Sutured.Frame.exists_push`
* `Canon.Sutured.Frame.exists_frame_of_push`, `Canon.Sutured.Frame.exists_pushAcross`
* `Canon.Sutured.Frame.collarIndex_eq_ncard`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The box of a push: `|re| ≤ 2`, `|im| ≤ 1`, `|height| ≤ 1`. -/
def pushBox : Set (ℂ × ℝ) := {p | |p.1.re| ≤ 2 ∧ |p.1.im| ≤ 1 ∧ |p.2| ≤ 1}

/-- The box of a push is compact. -/
theorem isCompact_pushBox : IsCompact pushBox := by
  have : pushBox = (fun w : ℝ × ℝ × ℝ => ((Complex.equivRealProdCLM.symm (w.1, w.2.1)), w.2.2)) ''
      (Icc (-2 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := Set.ext fun p =>
    ⟨fun hp => ⟨(p.1.re, p.1.im, p.2), ⟨abs_le.1 hp.1, abs_le.1 hp.2.1, abs_le.1 hp.2.2⟩, rfl⟩, by
      rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      simpa [pushBox, abs_le] using And.intro h1 ⟨h2, h3⟩⟩
  rw [this]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (by fun_prop)

/-- A translation along the real axis, cut off inside the box, takes the part of the axis strip
right of `-3/2` to the right of `0`. -/
private theorem exists_boxShift : ∃ (g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (C : Set (ℂ × ℝ)),
    IsCompact C ∧ C ⊆ pushBox ∧ (∀ p ∉ C, g p = p) ∧ (∀ p, (g p).2 = p.2) ∧
      ∀ p : ℂ × ℝ, p.2 = 0 → |p.1.im| ≤ 1 / 2 → -(3 / 2) ≤ p.1.re → 0 < (g p).1.re := by
  set ι : ℝ × ℝ → ℂ × ℝ := fun q => ((q.1 : ℂ) + q.2 * Complex.I, 0)
  have hι : Continuous ι := by fun_prop
  set L := ι '' Icc (-(3 / 2) : ℝ) (1 / 4) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)
  set B := {p : ℂ × ℝ | |p.1.re| < 2 ∧ |p.1.im| < 1 ∧ |p.2| < 1}
  have hB : IsOpen B :=
    (isOpen_lt (Complex.continuous_re.comp (continuous_fst (Y := ℝ))).abs continuous_const).inter <|
      (isOpen_lt (Complex.continuous_im.comp (continuous_fst (Y := ℝ))).abs continuous_const).inter
        (isOpen_lt (continuous_snd (X := ℂ) (Y := ℝ)).abs continuous_const)
  have hL : IsCompact L := (isCompact_Icc.prod isCompact_Icc).image hι
  have hLB : L ⊆ B := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [ι] <;> simp [abs_lt] <;>
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ := exists_contDiff_bump hL hB hLB
  let v : ℂ × ℝ := (1, 0)
  let V : ℂ × ℝ → ℂ × ℝ := fun p => χ p • v
  obtain ⟨g, hgs, hg0, -, hgd, hgfix, hguniq⟩ :=
    exists_fieldFlow (hχ.smul contDiff_const) (hχc.smul_right : HasCompactSupport V)
  have hfix : ∀ t, ∀ p ∉ tsupport χ, g t p = p := fun t p hp =>
    hgfix t p fun h => hp (tsupport_smul_subset_left χ _ h)
  have hconst : ∀ (f : ℂ × ℝ →L[ℝ] ℝ), f v = 0 → ∀ t p, f (g t p) = f p := fun f hf t p => by
    have hd : ∀ s, HasDerivAt (fun u => f (g u p)) 0 s := fun s =>
      (f.hasFDerivAt.comp_hasDerivAt s (hgd p s)).congr_deriv (by simp [hf])
    simpa [hg0] using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
  have h2 : ∀ t p, (g t p).2 = p.2 := hconst (ContinuousLinearMap.snd ℝ ℂ ℝ) rfl
  have him : ∀ t p, (g t p).1.im = p.1.im :=
    hconst (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (by simp [v])
  refine ⟨g (7 / 4), tsupport χ, hχc.isCompact, hχs.trans fun p hp => ⟨hp.1.le, hp.2.1.le,
    hp.2.2.le⟩, hfix _, h2 _, fun p hp0 hpim hpre => ?_⟩
  set y := p.1.im
  set f : ℝ → ℝ := fun x => (g (7 / 4) (ι (x, y))).1.re
  have hfc : Continuous f := Complex.continuous_re.comp (continuous_fst.comp
    ((g (7 / 4)).continuous.comp (hι.comp (by fun_prop : Continuous fun x : ℝ => (x, y)))))
  have hfinj : Injective f := fun a b hab => by
    have h := (g (7 / 4)).injective (a₁ := ι (a, y)) (a₂ := ι (b, y))
      (Prod.ext (Complex.ext hab (by simp [him, ι])) (by simp [h2, ι]))
    simpa [ι, Complex.ext_iff] using h
  have hleft : f (-(3 / 2)) = 1 / 4 := by
    have h := hguniq (fun s => ι (-(3 / 2) + s, y)) (7 / 4) (by norm_num) fun s hs => by
      have hmem : ι (-(3 / 2) + s, y) ∈ L :=
        mem_image_of_mem ι ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, abs_le.1 hpim⟩
      have h1 : HasDerivAt (fun s : ℝ => ι (-(3 / 2) + s, y)) v s :=
        ((((hasDerivAt_id' s).const_add (-(3 / 2) : ℝ)).ofReal_comp).add_const
          ((y : ℂ) * Complex.I)).prodMk (hasDerivAt_const s (0 : ℝ))
      exact h1.congr_deriv (by simp [hχ1.self_of_nhdsSet _ hmem])
    simp only [add_zero] at h
    simp only [f, h, ι]
    norm_num
  have hright : f 3 = 3 := by
    have : g (7 / 4) (ι (3, y)) = ι (3, y) := hfix _ _ fun h => by
      have := (hχs h).1
      simp [ι] at this
      norm_num at this
    simp only [f, this]
    simp [ι]
  have hmono : StrictMono f := (hfc.strictMono_of_inj hfinj).resolve_right fun h => by
    have := h (show (-(3 / 2) : ℝ) < 3 by norm_num)
    rw [hleft, hright] at this
    norm_num at this
  have hle := hmono.monotone hpre
  rw [hleft] at hle
  have hp : ι (p.1.re, y) = p := Prod.ext (by simp [ι, y]) (by simp [ι, hp0])
  simp only [f, hp] at hle
  linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- On the edge, in the box, the only suture is `re = 0`, the mouth of the core `i` is left of
`re = -1/2`, and right of it the discs are squares on the lines `im = c j`. -/
structure Frame.HasPushBox (F : Frame O P) (i : Fin F.card) {n : ℕ} (c : Fin n → ℝ)
    (e : OpenPartialHomeomorph (ℂ × ℝ) N) : Prop where
  isLevelChart : IsLevelChart P.height e
  box_subset : pushBox ⊆ e.source
  suture_iff : ∀ p ∈ pushBox, p.2 = 0 → (P.sign (e p) = 0 ↔ p.1.re = 0)
  mouth_subset : ∀ x, P.height x = 0 → 0 ≤ F.core i x → x ∈ e '' pushBox
  mouth_left : ∀ j, ∀ p ∈ pushBox, p.2 = 0 → 0 ≤ F.core j (e p) →
    j = i ∧ |p.1.im| < 1 / 2 ∧ p.1.re ∈ Ioo (-(3 / 2) : ℝ) (-(1 / 2))
  rim_narrow : ∀ p ∈ pushBox, p.2 = 0 → e p ∈ discSet P F.core F.disc →
    |p.1.im| < 1 / 2 ∧ -(3 / 2) < p.1.re ∧
      connectedComponentIn (discSet P F.core F.disc) (e p) ∈ F.squares
  injective : Injective c
  abs_lt : ∀ j, |c j| < 1 / 2
  rim_iff : ∀ p ∈ pushBox, p.2 = 0 → -(1 / 2) ≤ p.1.re →
    (e p ∈ discSet P F.core F.disc ↔ p.1.im ∈ range c)

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] in
/-- The discs cross the sutures finitely often. -/
theorem Frame.finite_discSet_inter_sutures [T2Space N] (F : Frame O P) :
    (discSet P F.core F.disc ∩ P.sutures).Finite := by
  have hc : IsCompact (discSet P F.core F.disc ∩ P.sutures) :=
    F.isCompact_discSet.inter_right P.isCompact_sutures.isClosed
  refine hc.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_iff_isOpen_singleton.2
    fun ⟨p, hp, hps⟩ => ?_))
  obtain ⟨e, hpe, he⟩ := Canon.exists_submersionChart
    (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space
      (Complex.imCLM.contMDiff.comp F.contMDiff)))
    (F.transverse_sutures p hp hps.1 hps.2) (k := 0) (by simp)
  rw [show ({⟨p, hp, hps⟩} : Set ↥(discSet P F.core F.disc ∩ P.sutures)) =
    Subtype.val ⁻¹' e.source from ?_]
  · exact e.open_source.preimage continuous_subtype_val
  refine Subset.antisymm (fun x hx => ?_) fun ⟨x, hxd, hxs⟩ hx => Subtype.ext ?_
  · rw [mem_singleton_iff.1 hx]; exact hpe
  · refine e.injOn hx hpe (Prod.ext ?_ (Subsingleton.elim _ _))
    rw [he x hx, he p hpe]
    simp [show P.height x = 0 from hxs.1, show P.height p = 0 from hps.1,
      show P.sign x = 0 from hxs.2, show P.sign p = 0 from hps.2,
      show F.disc x = 1 from hxd.2, show F.disc p = 1 from hp.2]

/-- The points of `A` on the squares, counted square by square. -/
theorem Frame.finsum_squares_ncard_inter (F : Frame O P) {A : Set N} (hA : A ⊆ P.sutures) :
    ∑ᶠ D ∈ F.squares, (D ∩ A).ncard = (⋃₀ F.squares ∩ A).ncard := by
  have hsq : F.squares ⊆ F.discs := sep_subset _ _
  set S := ⋃₀ F.squares ∩ A
  have hSd : S ⊆ discSet P F.core F.disc := fun x ⟨⟨D, hD, hxD⟩, _⟩ =>
    F.subset_discSet (hsq hD) hxD
  have hS : S.Finite := F.finite_discSet_inter_sutures.subset fun x hx => ⟨hSd hx, hA hx.2⟩
  rw [← finsum_ncard_connectedComponentIn_inter (C := discSet P F.core F.disc)
    F.finite_discs hS hSd]
  have hDS : ∀ D ∈ F.squares, D ∩ A = D ∩ S := fun D hD =>
    ext fun x => ⟨fun h => ⟨h.1, ⟨D, hD, h.1⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [finsum_mem_congr rfl fun D hD => congrArg Set.ncard (hDS D hD)]
  refine finsum_mem_inter_support_eq _ _ _ (ext fun D => ⟨fun h => ⟨hsq h.1, h.2⟩, fun h => ?_⟩)
  refine ⟨?_, h.2⟩
  obtain ⟨x, hxD, ⟨D', hD', hxD'⟩, -⟩ := nonempty_of_ncard_ne_zero h.2
  rwa [← F.eq_of_mem_discs h.1 hxD, F.eq_of_mem_discs (hsq hD') hxD']

/-- The crossings of the squares, counted together. -/
theorem Frame.collarIndex_eq_ncard (F : Frame O P) :
    F.collarIndex = (⋃₀ F.squares ∩ P.sutures).ncard :=
  F.finsum_squares_ncard_inter subset_rfl

namespace Frame

variable {F : Frame O P} {ι : Type} [Fintype ι] {i : ι → Fin F.card} {n : ι → ℕ}
  {c : ∀ a, Fin (n a) → ℝ} {e : ι → OpenPartialHomeomorph (ℂ × ℝ) N}
  (h : ∀ a, F.HasPushBox (i a) (c a) (e a))
include h

/-- The crossings of the squares are those off the boxes and one at each line. -/
theorem collarIndex_eq_of_hasPushBox
    (hd : Pairwise fun a b => Disjoint (e a '' pushBox) (e b '' pushBox)) : F.collarIndex =
    (∑ᶠ D ∈ F.squares, ((D ∩ P.sutures) \ ⋃ a, e a '' pushBox).ncard) + ∑ a, n a := by
  set S := discSet P F.core F.disc ∩ P.sutures ∩ ⋃ a, e a '' pushBox
  have hfin : S.Finite := F.finite_discSet_inter_sutures.subset inter_subset_left
  have hD : ∀ D ∈ F.discs, D ∩ P.sutures ∩ (⋃ a, e a '' pushBox) = D ∩ S := fun D hD => by
    rw [← inter_assoc, ← inter_assoc,
      inter_eq_left.2 (F.subset_discSet hD : D ⊆ discSet P F.core F.disc)]
  have hfree : ∀ D ∈ F.discs, D ∉ F.squares → D ∩ S = ∅ := fun D hD hns => by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨hxD, ⟨-, hxs⟩, hxB⟩
    obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hxB
    have hp0 : p.2 = 0 := ((h a).isLevelChart.eq_zero_iff p ((h a).box_subset hp)).1 hxs.1
    have := ((h a).rim_narrow p hp hp0 (F.subset_discSet hD hxD)).2.2
    rw [F.eq_of_mem_discs hD hxD] at this
    exact hns this
  have hbox : ∀ a j, ((c a j : ℂ) * Complex.I, (0 : ℝ)) ∈ pushBox := fun a j =>
    ⟨by simp, by simpa using ((h a).abs_lt j).le.trans (by norm_num), by simp⟩
  have hS : S = range fun q : Σ a, Fin (n a) =>
      e q.1 ((c q.1 q.2 : ℂ) * Complex.I, (0 : ℝ)) := by
    ext x
    constructor
    · rintro ⟨⟨hxd, hxs⟩, hxB⟩
      obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hxB
      have hp0 : p.2 = 0 := ((h a).isLevelChart.eq_zero_iff p ((h a).box_subset hp)).1 hxs.1
      have hre : p.1.re = 0 := ((h a).suture_iff p hp hp0).1 hxs.2
      obtain ⟨j, hj⟩ := ((h a).rim_iff p hp hp0 (by rw [hre]; norm_num)).1 hxd
      exact ⟨⟨a, j⟩, congrArg (e a)
        (Prod.ext (Complex.ext (by simp [hre]) (by simp [hj])) hp0.symm)⟩
    · rintro ⟨⟨a, j⟩, rfl⟩
      exact ⟨⟨((h a).rim_iff _ (hbox a j) rfl (by simp)).2 ⟨j, by simp⟩,
        ((h a).isLevelChart.eq_zero_iff _ ((h a).box_subset (hbox a j))).2 rfl,
        ((h a).suture_iff _ (hbox a j) rfl).2 (by simp)⟩,
        mem_iUnion.2 ⟨a, _, hbox a j, rfl⟩⟩
  have hcard : S.ncard = ∑ a, n a := by
    rw [hS, ← image_univ, InjOn.ncard_image, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    · simp
    rintro ⟨a, j⟩ - ⟨b, k⟩ - hab
    obtain rfl : a = b := by_contra fun hne => disjoint_left.1 (hd hne)
      (mem_image_of_mem _ (hbox a j)) ⟨_, hbox b k, hab.symm⟩
    have hjk := congrArg Prod.fst
      ((e a).injOn ((h a).box_subset (hbox a j)) ((h a).box_subset (hbox a k)) hab)
    obtain rfl : j = k := (h a).injective (by simpa using hjk)
    rfl
  have hsq : F.squares ⊆ F.discs := sep_subset _ _
  have hsum : ∑ᶠ D ∈ F.squares, (D ∩ S).ncard = S.ncard := by
    rw [← finsum_ncard_connectedComponentIn_inter (C := discSet P F.core F.disc) F.finite_discs
      hfin fun x hx => hx.1.1]
    refine finsum_mem_inter_support_eq _ _ _ (ext fun D => ⟨fun hD' => ⟨hsq hD'.1, hD'.2⟩,
      fun hD' => ⟨by_contra fun hns => hD'.2 ?_, hD'.2⟩⟩)
    show (D ∩ S).ncard = 0
    rw [hfree D hD'.1 hns, ncard_empty]
  rw [collarIndex, ← hcard, ← hsum, ← finsum_mem_add_distrib (F.finite_discs.subset hsq)]
  refine finsum_mem_congr rfl fun D hD' => ?_
  rw [← hD D (hsq hD'), add_comm, ncard_inter_add_ncard_sdiff_eq_ncard _ _
    (F.finite_discSet_inter_sutures.subset
      (inter_subset_inter_left _ (F.subset_discSet (hsq hD'))))]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The pushes at once: they keep the sides, carry the mouths and the crossings in the boxes off
the sutures and move nothing else on the edge that the discs meet. -/
theorem exists_push (hd : Pairwise fun a b => Disjoint (e a '' pushBox) (e b '' pushBox)) :
    ∃ G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
    (∀ x, (0 < P.height (G x) ↔ 0 < P.height x) ∧ (P.height (G x) = 0 ↔ P.height x = 0)) ∧
    (∀ j x, P.height x = 0 → 0 ≤ F.core j x → P.sign (G x) ≠ 0) ∧
    (∀ x ∈ discSet P F.core F.disc, P.height x = 0 → P.sign (G x) = 0 → G =ᶠ[𝓝 x] id) ∧
    (∀ D ∈ F.squares, D ∩ G ⁻¹' P.sutures = (D ∩ P.sutures) \ ⋃ a, e a '' pushBox) ∧
    ∀ D ∈ F.discs, D ∉ F.squares → D ∩ G ⁻¹' P.sutures = D ∩ P.sutures := by
  classical
  obtain ⟨g, C, hC, hCbox, hfix, hg2, hright⟩ := exists_boxShift
  have hsgn : ∀ a, ∀ p ∈ (e a).source,
      (0 < P.height (e a p) ↔ 0 < p.2) ∧ (P.height (e a p) = 0 ↔ p.2 = 0) := fun a p hp =>
    ⟨(h a).isLevelChart.pos_iff p hp, (h a).isLevelChart.eq_zero_iff p hp⟩
  obtain ⟨G, hG, hGe, hGfix⟩ := exists_diffeomorph_keeping_sides_boxes (L := Prod.snd) e
    (fun a => (h a).isLevelChart.contMDiffOn) (fun a => (h a).isLevelChart.contMDiffOn_symm) hsgn
    (fun _ => g) (fun _ => hC) (fun _ => hCbox) (fun a => (h a).box_subset) (fun _ => hfix)
    (fun _ p _ => by rw [hg2]; exact ⟨Iff.rfl, Iff.rfl⟩) hd
  -- a point of a box carried right of the suture
  have hoff : ∀ a, ∀ p ∈ pushBox, p.2 = 0 → |p.1.im| < 1 / 2 → -(3 / 2) < p.1.re →
      P.sign (G (e a p)) ≠ 0 := fun a p hp hp0 him hre hs => by
    rw [(hGe a p hp).2] at hs
    exact (hright p hp0 him.le hre.le).ne'
      (((h a).suture_iff _ (hGe a p hp).1 ((hg2 p).trans hp0)).1 hs)
  have hrim : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → x ∈ (⋃ a, e a '' pushBox) →
      P.sign (G x) ≠ 0 := by
    intro x hx hx0 hxB
    obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hxB
    have hp0 := (hsgn a p ((h a).box_subset hp)).2.1 hx0
    obtain ⟨h1, h2, -⟩ := (h a).rim_narrow p hp hp0 hx
    exact hoff a p hp hp0 h1 h2
  have hid : ∀ x ∉ (⋃ a, e a '' pushBox), G x = x := fun x hx =>
    hGfix x fun a h' => hx (mem_iUnion.2 ⟨a, image_mono hCbox h'⟩)
  refine ⟨G, hG, fun j x hx0 hxk => ?_, fun x hx hx0 hxs => ?_, fun D hD => ?_, fun D hD hns => ?_⟩
  · by_cases hx : x ∈ ⋃ a, e a '' pushBox
    · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hx
      have hp0 := (hsgn a p ((h a).box_subset hp)).2.1 hx0
      obtain ⟨-, h1, h2, -⟩ := (h a).mouth_left j p hp hp0 hxk
      exact hoff a p hp hp0 h1 h2
    · rw [hid x hx]
      exact F.mouth_off_sutures j x hx0 hxk
  · have hxC : x ∉ ⋃ a, e a '' C := fun h' =>
      hrim x hx hx0 (iUnion_mono (fun a => image_mono hCbox) h') hxs
    have hcl : IsClosed (⋃ a, e a '' C) := isClosed_iUnion_of_finite fun a =>
      (hC.image_of_continuousOn
        ((e a).continuousOn.mono (hCbox.trans (h a).box_subset))).isClosed
    exact eventually_of_mem (hcl.isOpen_compl.mem_nhds hxC) fun y hy =>
      hGfix y fun a h' => hy (mem_iUnion.2 ⟨a, h'⟩)
  · have hDs : D ⊆ discSet P F.core F.disc := F.subset_discSet hD.1
    ext x
    refine ⟨fun ⟨hxD, hxs⟩ => ?_, fun ⟨⟨hxD, hxs⟩, hxB⟩ => ⟨hxD, ?_⟩⟩
    · have hxB : x ∉ ⋃ a, e a '' pushBox := fun h' =>
        hrim x (hDs hxD) ((hG x).2.1 hxs.1) h' hxs.2
      rw [mem_preimage, hid x hxB] at hxs
      exact ⟨⟨hxD, hxs⟩, hxB⟩
    · rwa [mem_preimage, hid x hxB]
  · have hDs : D ⊆ discSet P F.core F.disc := F.subset_discSet hD
    have hno : ∀ x ∈ D, P.height x = 0 → x ∉ ⋃ a, e a '' pushBox := by
      intro x hxD hx0 hxB
      obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hxB
      have := ((h a).rim_narrow p hp ((hsgn a p ((h a).box_subset hp)).2.1 hx0) (hDs hxD)).2.2
      rw [F.eq_of_mem_discs hD hxD] at this
      exact hns this
    ext x
    refine ⟨fun ⟨hxD, hxs⟩ => ⟨hxD, ?_⟩, fun ⟨hxD, hxs⟩ => ⟨hxD, ?_⟩⟩
    · rwa [mem_preimage, hid x (hno x hxD ((hG x).2.1 hxs.1))] at hxs
    · rwa [mem_preimage, hid x (hno x hxD hxs.1)]

omit h [Fintype ι] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- **A frame carried by a push.** A diffeomorphism that keeps the sides, moves the mouths off the
sutures, is the identity near the points of the discs that it leaves on the sutures and keeps the
crossings of the free discs gives a frame with the same labels, total, positive discs and regions
beside them; its crossings are those of the squares with the pulled back sutures. -/
theorem exists_frame_of_push (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hG : ∀ x, (0 < P.height (G x) ↔ 0 < P.height x) ∧ (P.height (G x) = 0 ↔ P.height x = 0))
    (hmouth : ∀ j x, P.height x = 0 → 0 ≤ F.core j x → P.sign (G x) ≠ 0)
    (hid : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → P.sign (G x) = 0 → G =ᶠ[𝓝 x] id)
    (hfree : ∀ D ∈ F.discs, D ∉ F.squares → D ∩ G ⁻¹' P.sutures = D ∩ P.sutures) :
    ∃ F' : Frame O P, Finset.univ.val.map F'.label = Finset.univ.val.map F.label ∧
      F'.collarIndex = ∑ᶠ D ∈ F.squares, (D ∩ G ⁻¹' P.sutures).ncard ∧ F'.total = F.total ∧
      F'.posDiscs.ncard = F.posDiscs.ncard ∧ F'.posRegions.ncard = F.posRegions.ncard := by
  have hinv : ∀ x, G (G.symm x) = x := G.apply_symm_apply
  have he : KeepsHeight P P G.symm := fun x =>
    ⟨by simpa only [hinv] using (hG (G.symm x)).1.symm,
      by simpa only [hinv] using (hG (G.symm x)).2.symm⟩
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have htr : ∀ x, G.symm x ∈ discSet P F.core F.disc → P.height x = 0 → P.sign x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (F.disc (G.symm y)).im)) x) := fun x hx hx0 hxs => by
    have h0 := (he x).2.2 hx0
    have hev := hid _ hx h0 (by rwa [hinv])
    have hfix : G.symm x = x := by simpa [hinv] using hev.self_of_nhds.symm
    rw [hfix] at hx hev
    have hev' : ∀ᶠ y in 𝓝 x, G.symm y = y := by
      filter_upwards [hev] with y hy
      exact G.injective ((hinv y).trans hy.symm)
    rw [EventuallyEq.mfderiv_eq (hev'.mono fun y hy => by simp only [hy] :
      (fun y => (P.height y, P.sign y, (F.disc (G.symm y)).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, P.sign y, (F.disc y).im))]
    exact F.transverse_sutures x hx hx0 hxs
  have hcard : ∀ D : Set N,
      (G.symm ⁻¹' D ∩ P.sutures).ncard = (D ∩ G ⁻¹' P.sutures).ncard := fun D => by
    rw [show D ∩ G ⁻¹' P.sutures = G ⁻¹' (G.symm ⁻¹' D ∩ P.sutures) by
      ext x; simp only [mem_inter_iff, mem_preimage, G.symm_apply_apply]]
    exact (ncard_preimage_of_injective_subset_range (f := ⇑G) (fun a b hab => G.injective hab)
      fun y _ => ⟨G.symm y, hinv y⟩).symm
  have hfc : ∀ D ∈ F.freeDiscs, (G.symm ⁻¹' D ∩ P.sutures).ncard = (D ∩ P.sutures).ncard :=
    fun D hD => by rw [hcard, hfree D hD.1 hD.2]
  have htwo : ∀ D ∈ F.freeDiscs, 2 ≤ (G.symm ⁻¹' D ∩ P.sutures).ncard := fun D hD => by
    rw [hfc D hD]
    obtain ⟨⟨x, hx, rfl⟩, hns⟩ := hD
    exact F.two_le_crossings x hx fun j => disjoint_left.2 fun y hy hy0 =>
      hns ⟨mem_image_of_mem _ hx, j, y, hy, hy0⟩
  have hmouth' : ∀ j x, P.height x = 0 → 0 ≤ F.core j (G.symm x) → P.sign x ≠ 0 :=
    fun j x hx0 hk => hinv x ▸ hmouth j _ ((he x).2.2 hx0) hk
  set F' := F.pullback P G.symm he hmouth' htr htwo
  have hinj : Injective fun S : Set N => G.symm ⁻¹' S := G.symm.surjective.preimage_injective
  have hpos : F'.posDiscs = (fun D => G.symm ⁻¹' D) '' F.posDiscs := by
    rw [posDiscs, freeDiscs_pullback]
    refine Set.ext fun D => ⟨?_, ?_⟩
    · rintro ⟨⟨E, hE, rfl⟩, hlt⟩
      exact ⟨E, ⟨hE, hfc E hE ▸ hlt⟩, rfl⟩
    · rintro ⟨E, ⟨hE, hlt⟩, rfl⟩
      exact ⟨⟨E, hE, rfl⟩, (hfc E hE).symm ▸ hlt⟩
  have hnb : ∀ R D : Set N, (closure (G.symm ⁻¹' R) ∩ G.symm ⁻¹' D).Nonempty ↔
      (closure R ∩ D).Nonempty := fun R D => by
    rw [← G.symm.coe_toHomeomorph, ← G.symm.toHomeomorph.preimage_closure, ← preimage_inter]
    exact ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun h => h.preimage G.symm.toHomeomorph.surjective⟩
  have hposR : F'.posRegions = (fun R => G.symm ⁻¹' R) '' F.posRegions := by
    rw [posRegions, regions_pullback, hpos]
    refine Set.ext fun R => ⟨?_, ?_⟩
    · rintro ⟨⟨E, hE, rfl⟩, _, ⟨D, hD, rfl⟩, hne⟩
      exact ⟨E, ⟨hE, D, hD, (hnb _ _).1 hne⟩, rfl⟩
    · rintro ⟨E, ⟨hE, D, hD, hne⟩, rfl⟩
      exact ⟨⟨E, hE, rfl⟩, _, ⟨D, hD, rfl⟩, (hnb _ _).2 hne⟩
  refine ⟨F', rfl, ?_, ?_, by rw [hpos, ncard_image_of_injective _ hinj],
    by rw [hposR, ncard_image_of_injective _ hinj]⟩
  · rw [collarIndex_pullback]
    exact finsum_mem_congr rfl fun D _ => hcard D
  · rw [total_pullback]
    exact finsum_mem_congr rfl fun D hD => by rw [hfc D hD]

/-- **Mouths pushed across sutures.** A frame with push boxes at disjoint places has a frame with
one crossing less at each line and the same labels, total, positive discs and regions beside
them. -/
theorem exists_pushAcross (hd : Pairwise fun a b => Disjoint (e a '' pushBox) (e b '' pushBox)) :
    ∃ F' : Frame O P, Finset.univ.val.map F'.label = Finset.univ.val.map F.label ∧
      F'.collarIndex + ∑ a, n a = F.collarIndex ∧ F'.total = F.total ∧
      F'.posDiscs.ncard = F.posDiscs.ncard ∧ F'.posRegions.ncard = F.posRegions.ncard := by
  obtain ⟨G, hG, hmouth, hid, hsq, hfree⟩ := exists_push h hd
  obtain ⟨F', hl, hc, hrest⟩ := exists_frame_of_push G hG hmouth hid hfree
  refine ⟨F', hl, ?_, hrest⟩
  rw [hc, collarIndex_eq_of_hasPushBox h hd]
  exact congrArg (· + _) (finsum_mem_congr rfl fun D hD => by rw [hsq D hD])

end Frame

end Canon.Sutured

end
