import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShiftSetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutTailHalves
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.CurveSubcomplex

/-!
# Regions of the shifted singular field round a cut

Shifted cores that make up a subcomplex are cut along the halves of their edges at the tails. The
singular field, shifted to a field of a stage next to them, is homotopic without zeros to the
singular field off thin regions round segments that hold these halves.

## Main results

* `Canon.ShiftedTube.exists_regions_cut`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon.ShiftedTube

open EulerSpider.CircleCut SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)] {m : ℕ} {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

omit [T2Space M] [CompactSpace M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)] in
/-- The barycentre of a face is in its open simplex. -/
private theorem extend_barycentre_mem {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) :
    T.extend (simplexBarycentre s) ∈ T.openSimplexImage s := by
  have hn := (T.complex.isRelLowerSet_faces hs).1
  have hb := simplexBarycentre_mem_closedSimplex hn
  refine ⟨⟨_, mem_iUnion₂.2 ⟨s, hs, hb⟩⟩, ⟨hb, fun v hv => ?_⟩, (T.extend_apply _).symm⟩
  simp [simplexBarycentre, hv, hn.card_pos]

omit [CompactSpace M] in
/-- The halves at the tails of circles against the signs lie on the half edges. -/
private theorem tailHalves_subset (hT : T.IsBarycentricCellStructure)
    (C : Finset (Fin T.numVertices)) (S : Fin m → ShiftedTube M)
    (hinj : ∀ i j p q, (S i).tube p = (S j).tube q → i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    {sg : Fin m → ℝ} (hsg : ∀ i, |sg i| = 1) (h : M ≃ₜ M)
    (hC : T.simplex C = ⋃ i, h '' range fun t => (S i).tube (t, 0))
    {v : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2} → Fin T.numVertices}
    (hvsurj : ∀ w ∈ C, ∃ e, v e = w)
    (hvtime : ∀ e, ∃ (i : Fin m) (l u : ℝ), 0 < sg i * (u - l) ∧ |u - l| < 1 ∧
      h ((S i).tube (u, 0)) = T.extend (Pi.single (v e) 1) ∧
      T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1) =
        (fun t => h ((S i).tube (t, 0))) '' uIcc l u)
    {δ : Fin m → C(Circle, M)}
    (hδ : ∀ i (t : ℝ), δ i (Circle.exp (2 * π * t)) = h ((S i).tube (-sg i * t, 0)))
    {x : M} {sp : EulerSpider M x} (K : sp.CircleCut δ) :
    K.tailHalves ⊆ ⋃ e : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2},
      T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1) := by
  classical
  refine iUnion_subset fun e => ?_
  obtain ⟨k, a, b, hab, hb1, himg, ha, -⟩ := K.exists_times e
  obtain ⟨hglue, -⟩ := K.isGlued_tail e
  set f : ℝ → M := fun t => δ k (Circle.exp (2 * π * t))
  have hsq : sg k * sg k = 1 := by rw [← abs_mul_abs_self, hsg, one_mul]
  have hfinj : InjOn f (Ioo a b) := fun t ht t' ht' he => by
    simp only [f, hδ] at he
    obtain ⟨-, -, j, hj⟩ := hinj _ _ _ _ (h.injective he)
    simp only at hj
    have hd : t - t' = sg k * j := by linear_combination sg k * hj - (t - t') * hsq
    have hlt : |t - t'| < 1 :=
      abs_lt.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
    rw [hd, abs_mul, hsg, one_mul, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
      Int.abs_lt_one_iff] at hlt
    rw [hlt, Int.cast_zero, mul_zero] at hd
    linarith
  obtain ⟨n, hn, hcentre, hrange, -⟩ := T.exists_tailHalf hT (e := K.coreEdge e)
    (u := -K.direction e) (δ k |>.continuous.comp (by fun_prop)) hab hfinj himg
    (ha.trans hglue.symm)
  obtain ⟨⟨cell, hcell⟩, hbary⟩ := id hT
  -- the tail is a vertex in the subcomplex
  obtain ⟨w, hwC, hwa⟩ : ∃ w ∈ C, f a = T.extend (Pi.single w 1) := by
    have hmem : f a ∈ T.simplex C := by
      rw [hC]
      exact mem_iUnion.2 ⟨k, _, mem_range_self (-sg k * a), (hδ k a).symm⟩
    have hcell0 : f a ∈ RelCWComplex.openCell (C := (univ : Set M)) 0
        (K.complex.order 0 ((K.split 0).symm (.inl (K.tail e)))) := by
      rw [openCell_zero_eq]
      exact ha
    obtain ⟨hcard, hopen⟩ := hcell ⟨0, K.complex.order 0 ((K.split 0).symm (.inl (K.tail e)))⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard
    rw [hopen, hw] at hcell0
    obtain ⟨z, hz, hzf⟩ := hcell0
    have hzw : z.1 = Pi.single w 1 := funext fun i => by
      rcases eq_or_ne i w with rfl | hi
      · rw [Pi.single_eq_same, ← hz.1.1.2,
          Finset.sum_eq_single i (fun j _ hj => hz.1.2 j (by simpa using hj)) (by simp)]
      · rw [Pi.single_eq_of_ne hi, hz.1.2 i (by simpa using hi)]
    refine ⟨w, by_contra fun hwC => ?_, by rw [← hzf, ← hzw, T.extend_apply]⟩
    obtain ⟨y, hy, hyf⟩ := hmem
    obtain rfl : y = z := T.homeo.injective (hyf.trans hzf.symm)
    exact (hz.2 w (Finset.mem_singleton_self w)).ne' (hy.2 w hwC)
  obtain ⟨E, hE⟩ := hvsurj w hwC
  obtain ⟨i, l, u, hdir, -, hu, hseg⟩ := hvtime E
  obtain ⟨hik, -, j, hj⟩ := hinj i k (u, 0) (-sg k * a, 0)
    (h.injective (hu.trans (by rw [hE, ← hwa]; exact hδ k a)))
  subst hik
  simp only at hj
  -- the half edge at that vertex is an arc from it
  set d := sg i * (u - l)
  have hper : Periodic (fun t => h ((S i).tube (t, 0))) 1 := fun t =>
    congrArg h ((S i).tube_periodic t 0)
  have hval : ∀ r : ℝ, f (-(sg i * j) - sg i * r) = h ((S i).tube (r, 0)) := fun r => by
    simp only [f, hδ]
    have he : -sg i * (-(sg i * j) - sg i * r) = r + (j : ℝ) * 1 := by
      linear_combination (r + j) * hsq
    rw [he]
    exact (hper.int_mul j) r
  have hau : -(sg i * j) - sg i * u = a := by linear_combination sg i * hj + a * hsq
  have hmaps : T.extend '' segment ℝ (simplexBarycentre E.1) (Pi.single (v E) 1) =
      f '' Icc a (a + d) := by
    rw [hseg]
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨-(sg i * j) - sg i * r, ?_, hval r⟩
      rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases (abs_eq zero_le_one).1 (hsg i) with hs | hs <;>
        simp only [d, hs] at hdir hau ⊢ <;> constructor <;> linarith
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      refine ⟨-j - sg i * t, ?_, ?_⟩
      · rcases (abs_eq zero_le_one).1 (hsg i) with hs | hs <;>
          simp only [d, hs] at hdir hau h2 ⊢ <;> rw [mem_uIcc] <;>
          first
            | exact Or.inl ⟨by linarith, by linarith⟩
            | exact Or.inr ⟨by linarith, by linarith⟩
      · change h ((S i).tube (-j - sg i * t, 0)) = f t
        rw [← hval]
        exact congrArg f (by linear_combination t * hsq)
  rw [hrange]
  refine subset_trans ?_ (subset_iUnion (fun e : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2} =>
    T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1)) E)
  refine hmaps ▸ image_mono (Icc_subset_Icc_right (le_of_not_gt fun hlt => ?_))
  -- otherwise its middle is inside the edge of the tail, and so the middle of that edge
  obtain ⟨t, ⟨hat, hta⟩, ht⟩ : T.extend (simplexBarycentre E.1) ∈ f '' Icc a (a + d) :=
    hmaps ▸ mem_image_of_mem _ (left_mem_segment ℝ _ _)
  rcases hat.eq_or_lt with rfl | hat
  · have heq := ht.symm.trans hwa
    have hmemE := extend_barycentre_mem (T := T) E.2.1
    have hsingle : T.extend (simplexBarycentre {w}) ∈ T.openSimplexImage {w} :=
      extend_barycentre_mem (T.complex.singleton_mem w)
    rw [show simplexBarycentre {w} = Pi.single w 1 from funext fun i => by
      rcases eq_or_ne i w with rfl | hi <;> simp [simplexBarycentre, *]] at hsingle
    have hEw := Triangulation.eq_of_mem_openSimplexImage_of_mem _ (heq ▸ hmemE) hsingle
    simpa [hEw] using E.2.2.2
  have htb : t ∈ Ioo a b := ⟨hat, by linarith [hn.2]⟩
  obtain ⟨-, hopen⟩ := hcell ⟨1, K.coreEdge e⟩
  have hin : ∀ r ∈ Ioo a b, f r ∈ T.openSimplexImage (cell ⟨1, K.coreEdge e⟩).1 := fun r hr =>
    hopen ▸ (himg ▸ mem_image_of_mem f hr)
  have h1 := Triangulation.eq_of_mem_openSimplexImage_of_mem _ (hin t htb)
    (ht.symm ▸ extend_barycentre_mem (T := T) E.2.1)
  obtain ⟨z, ⟨s', hs', hz⟩, hzn⟩ := hbary ⟨1, K.coreEdge e⟩
  have hzn' : T.extend (simplexBarycentre s') = f n := by
    rw [← hz, T.extend_apply, hzn]
    exact hcentre.symm
  have h2 := Triangulation.eq_of_mem_openSimplexImage_of_mem _ (hin n hn)
    (hzn' ▸ extend_barycentre_mem (T := T) hs')
  have : t = n := hfinj htb hn (ht.trans (by rw [← hzn', ← h2, h1]))
  linarith

/-- For circles running against the signs, segments hold the halves at the tails; the shifted
field of a stage vanishes only at the barycentres off the subcomplex, is the singular field near
them, and is homotopic to it off thin regions round the segments. -/
theorem exists_regions_cut (hT : T.IsBarycentricCellStructure) (hF : T.IsFlagSubdivision T' F)
    (C : Finset (Fin T.numVertices)) (S : Fin m → ShiftedTube M)
    (hinj : ∀ i j p q, (S i).tube p = (S j).tube q → i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hslope : ∀ i t σ, HasStrictDerivAt (S i).curve σ t →
      Tendsto (fun x : ℝ × ℝ => deriv (fun t => (S i).family (x.1, t)) x.2)
        (𝓝[{x | 0 < x.1}] (0, t)) (𝓝 σ))
    {sg : Fin m → ℝ} (hsg : ∀ i, |sg i| = 1) (h : M ≃ₜ M)
    (hh : ∀ i x, h ((S i).tube x) = (S i).tube ((S i).shift x))
    (hC : T.simplex C = ⋃ i, h '' range fun t => (S i).tube (t, 0)) :
    let D := Finset.univ.filter fun w => ¬F w ⊆ C
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {δ : Fin m → C(Circle, M)},
      (∀ i (t : ℝ), δ i (Circle.exp (2 * π * t)) = h ((S i).tube (-sg i * t, 0))) →
      ∀ {x : M} {sp : EulerSpider M x} (K : sp.CircleCut δ),
      ∃ (ι : Type) (_ : Finite ι) (seg : ι → ℝ → M),
      (∀ j, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 (seg j) (Icc 0 1)) ∧
      K.tailHalves ⊆ ⋃ j, seg j '' Icc 0 1 ∧
      ∀ (e : ℝ) (b R bH : ∀ q : M, TangentSpace (𝓡 3) q), 0 < e → 4 * e ≤ ε₀ →
        (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (b ((S i).tube ((S i).shift x)) :
            (EuclideanSpace ℝ (Fin 3))) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x) ((sg i * collarCutoff ‖x.2‖) •
            ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1))) →
        (∀ i, ∀ p ∈ logDomain, ∃ β : ℝ, β ≠ 0 ∧ b ((S i).logTube p) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((β, 0, 0) : ℝ × ℝ × ℝ)) →
        (∀ i, ∀ p ∈ logDomain, ∃ γ : ℝ, 0 < γ ∧ R ((S i).logTube p) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((0, 0, γ) : ℝ × ℝ × ℝ)) →
        (∀ A : Set M, (∀ i t, (S i).tube (t, (S i).curve t) ∈ A →
            ∃ σ, HasStrictDerivAt (S i).curve σ t ∧
              Tendsto (fun x : ℝ × ℝ => deriv (fun t => (S i).family (x.1, t)) x.2)
                (𝓝[{x | 0 < x.1}] (0, t)) (𝓝 σ)) →
          Continuous fun q : A => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) →
        ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
          {q | 0 < T'.offWeight D q} →
        (∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ r ∈ Icc (0 : ℝ) 1,
          (1 - r) • b q + r • R q ≠ 0 ∧ (1 - r) • R q + r • T'.pushField (scaleOff D) q ≠ 0) →
        (Continuous fun q => (⟨q, bH q⟩ : TangentBundle (𝓡 3) M)) →
        (∀ q, e ≤ T'.offWeight D q → bH q = b q) →
        (∀ q, T'.offWeight D q < e → bH q ≠ 0) →
        (∀ q, b q ≠ 0 → ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • b q + r • bH q ≠ 0) →
        (∀ q, T'.coreShift D e bH R T.stiefelField q = 0 ↔
          ∃ f ∈ T.complex.faces, ¬f ⊆ C ∧ q = T.extend (simplexBarycentre f)) ∧
        (∀ f ∈ T.complex.faces, ¬f ⊆ C → ∀ᶠ q in 𝓝 (T.extend (simplexBarycentre f)),
          T'.coreShift D e bH R T.stiefelField q = T.stiefelField q) ∧
        ∀ B : Set M, IsClosed B → Disjoint B (⋃ j, seg j '' Icc 0 1) →
          ∃ (κ : Type) (_ : Finite κ) (U W : κ → Set M),
            (∀ j, IsPuncturedRegion (U j) (W j) ∧ Disjoint (U j) B) ∧
            Pairwise (fun i j => Disjoint (U i) (U j)) ∧
            (⋃ j, seg j '' Icc 0 1) ⊆ ⋃ j, W j ∧
            AreHomotopicOn (⋃ j, W j)ᶜ T.stiefelField
              (T'.coreShift D e bH R T.stiefelField) := by
  intro D
  classical
  obtain ⟨v, ε₀, -, hvmem, hvsurj, hvtime, hε₀, hreg⟩ := exists_regions_stageField hF C S hinj
    hslope (fun i => abs_pos.1 (by rw [hsg]; exact one_pos)) h hh hC
  refine ⟨ε₀, hε₀, fun {δ} hδ {x sp} K => ?_⟩
  let seg : {e // e ∈ T.complex.faces ∧ e ⊆ C ∧ e.card = 2} ⊕
      {f // f ∈ T.complex.faces ∧ ¬f ⊆ C} → ℝ → M :=
    Sum.elim (fun e r => T.extend ((1 - r) • simplexBarycentre e.1 + r • Pi.single (v e) 1))
      fun f _ => T.extend (simplexBarycentre f.1)
  have himage : ∀ e, seg (Sum.inl e) '' Icc 0 1 =
      T.extend '' segment ℝ (simplexBarycentre e.1) (Pi.single (v e) 1) := fun e => by
    rw [segment_eq_image, image_image]
    rfl
  refine ⟨_, inferInstance, seg, ?_, ?_, fun e b R bH he he₀ hb hlb hlR hbc hRc hpair hbHc heq hne
    hsegne => ?_⟩
  · rintro (e | f)
    · have hb' := simplexBarycentre_mem_closedSimplex (T.complex.isRelLowerSet_faces e.2.1).1
      have hv : (Pi.single (v e) 1 : Fin T.numVertices → ℝ) ∈ closedSimplex e.1 :=
        ⟨single_mem_stdSimplex _ _, fun i hi => by
          simp [show i ≠ v e from fun he => hi (he ▸ hvmem e)]⟩
      have haff : ContDiff ℝ 1 fun r : ℝ =>
          (1 - r) • simplexBarycentre e.1 + r • (Pi.single (v e) 1 : Fin T.numVertices → ℝ) := by
        fun_prop
      exact (T.contMDiffOn e.1 e.2.1).comp haff.contMDiff.contMDiffOn fun r hr =>
        ⟨convex_stdSimplex ℝ _ hb'.1 hv.1 (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r),
          fun i hi => by simp [hb'.2 i hi, hv.2 i hi]⟩
    · exact contMDiffOn_const
  · refine (tailHalves_subset hT C S hinj hsg h hC hvsurj hvtime hδ K).trans
      (iUnion_subset fun e => (himage e).symm.subset.trans ?_)
    exact subset_iUnion (fun j => seg j '' Icc 0 1) (Sum.inl e)
  obtain ⟨hzero, hev, hregions⟩ :=
    hreg e b R bH he he₀ hb hlb hlR hbc hRc hpair hbHc heq hne hsegne
  refine ⟨hzero, hev, fun B hB hBd => ?_⟩
  obtain ⟨U, W, hUW, hU, hinl, hinr, hhom⟩ := hregions B hB
    (fun e => himage e ▸ hBd.mono_right (subset_iUnion (fun j => seg j '' Icc 0 1) (Sum.inl e)))
    fun f hf hfC hm => Set.disjoint_left.1 hBd hm
      (mem_iUnion.2 ⟨Sum.inr ⟨f, hf, hfC⟩, 0, left_mem_Icc.2 zero_le_one, rfl⟩)
  refine ⟨_, inferInstance, U, W, hUW, hU, iUnion_subset ?_, hhom⟩
  rintro (e | f)
  · exact (himage e).subset.trans ((hinl e).trans (subset_iUnion W _))
  · rintro _ ⟨r, -, rfl⟩
    exact mem_iUnion.2 ⟨_, hinr f⟩

end Canon.ShiftedTube

end
