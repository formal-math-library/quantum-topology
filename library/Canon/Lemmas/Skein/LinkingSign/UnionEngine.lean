/-
Multiplicativity of a sign of framed links on disjoint null-homologous links.
-/
import Canon.Lemmas.Skein.LinkingSign.Split
import Canon.Lemmas.Skein.LinkingSign.Spectator
import Canon.Lemmas.Skein.LinkingSign.Bridge
import Canon.Lemmas.Skein.LinkingSign.Engine
import Canon.Lemmas.Skein.CoreComplement.Connected
import Canon.Lemmas.Skein.LinkingSign
import Canon.Lemmas.Skein.PunctureIsotopy

/-!
# A sign of framed links on the union of two disjoint null-homologous links

Let `Q` be a sign of the framed links of a connected oriented three-manifold `M` which, on the
links that are null-homologous modulo two, is invariant under isotopy, changes on passing from a
link with a crossing to either of its smoothings, and does not change when a trivial framed knot
is added.  This file reduces the multiplicativity of `Q` on disjoint null-homologous links,
`Q (L ∪ L') = Q L * Q L'`, to one geometric fact: adding a small meridian circle of a component
does not change `Q`.

Fix a family of bands `c` sweeping out `L'` and let `U` be the complement of its cores, a
connected open subset of `M`.  A framed link `X` of `U` *splits from the thin bands* of `c`
(`Skein.SplitsThin`) when the sign of the union of its image with the bands of `c` made thin
enough is the product of the signs.  This property is shared by isotopic links of `U`, by the
three links of a skein triple of `U`, and by a link of `U` and its union with a trivial framed
knot of `U`: the thin bands are spectators of the pictures of `U`
(`Skein.FramedLink.IsotopicB.exists_pos_union_thinBand` and its companions), and the changes of
`Q` on the link and on its union with the spectators cancel.  So it depends only on the class
of `X` in the first homology of `U` modulo two
(`Skein.FramedLink.splitsThin_iff_of_modTwoClass_eq`).

If the image of `X` is null-homologous in `M`, this class is a sum of classes of meridians of
the cores of `c`.  Adding to `X` a small meridian circle of one core removes that class from
the sum and, by hypothesis, changes neither side of the splitting; by induction on the number of
meridians `X` splits, the empty link being the base case.

## Main results

* `Skein.FramedLink.splitsThin_iff_of_modTwoClass_eq`: splitting from thin bands depends only on
  the class modulo two in the complement of the cores.
* `Skein.FramedLink.apply_union_eq_mul_of_meridians`: the multiplicativity of `Q`, from the
  description of the classes of null-homologous links in the complement by meridians and the
  invariance of `Q` under adding a meridian circle.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

attribute [local instance 10] CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot

/-- A property of the positive reals holds for all small enough ones exactly when it holds
eventually on the right of `0`. -/
theorem eventually_nhdsGT_zero_iff {p : ℝ → Prop} :
    (∀ᶠ w in 𝓝[>] (0 : ℝ), p w) ↔ ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → p w := by
  constructor
  · intro h
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
    exact ⟨u, hu, fun w hw hwu => hsub ⟨hw, hwu⟩⟩
  · rintro ⟨w₀, hw₀, h⟩
    exact Filter.mem_of_superset (Ioc_mem_nhdsGT hw₀) fun w hw => h w hw.1 hw.2

namespace FramedLink

variable [IsManifold I ∞ M] [T2Space M] {U : Opens M}

/-- Core curves of a framed link of an open subset are core curves of its image in the
manifold. -/
theorem HasCores.map_subtype_val {X : FramedLink I U} {k : ℕ} {d : Fin k → C(Circle, U)}
    (h : X.HasCores d) :
    (X.map Subtype.val : FramedLink I M).HasCores fun i =>
      (ContinuousMap.mk Subtype.val continuous_subtype_val : C(U, M)).comp (d i) := by
  obtain ⟨b, hb, hX, hd⟩ := h
  refine ⟨fun i p => (b i p : M), hb.subtype_val, ?_, fun i s => congrArg Subtype.val (hd i s)⟩
  rw [FramedLink.coe_map_subtype_val, hX, bandSet_comp]

/-- The union of two disjoint framed links of an open subset. -/
theorem exists_coe_eq_union {X Y : FramedLink I U} (hd : Disjoint (X : Set U) Y) :
    ∃ Z : FramedLink I U, (Z : Set U) = (X : Set U) ∪ Y := by
  obtain ⟨n, b, hb, hX⟩ := X.exists_bands
  obtain ⟨m, c, hc, hY⟩ := Y.exists_bands
  have hX' : (X : Set U) = bandSet b := hX
  have hY' : (Y : Set U) = bandSet c := hY
  exact ⟨⟨bandSet (Fin.append b c), n + m, Fin.append b c,
    hb.append hc (by rw [← hX', ← hY']; exact hd), rfl⟩, by
      change bandSet (Fin.append b c) = (X : Set U) ∪ Y
      rw [hX', hY', bandSet_append]⟩


/-- The image of a framed link of an open subset off the cores of a band family misses the
thin bands of the family, and its union with them is a framed link. -/
theorem eventually_exists_union_thinBand {m : ℕ} {c : Fin m → ℝ × ℝ → M}
    (hc : IsBandFamily I c) (hcU : ∀ i s, c i (s, 0) ∉ U) (X : FramedLink I U) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w ∧ w ≤ 1 ∧
      Disjoint (Subtype.val '' (X : Set U)) (bandSet (thinBand w c)) ∧
      ∃ K : FramedLink I M,
        (K : Set M) = Subtype.val '' (X : Set U) ∪ bandSet (thinBand w c) := by
  obtain ⟨w₀, hw₀, hw₀1, hdisj⟩ := exists_pos_forall_disjoint_thinBand hc
    (X.isCompact_coe.image continuous_subtype_val).isClosed (fun i s => by
      rintro ⟨y, -, hy⟩
      exact hcU i s (hy ▸ y.2))
  refine eventually_nhdsGT_zero_iff.2 ⟨w₀, hw₀, fun w hw hww => ?_⟩
  have hw1 := hww.trans hw₀1
  obtain ⟨n, b, hb, -, hXb⟩ := X.exists_bands_subtype_val
  refine ⟨hw, hw1, hdisj w hw hww, ⟨bandSet (Fin.append b (thinBand w c)), n + m,
    Fin.append b (thinBand w c), hb.append (hc.thinBand hw hw1) (hXb ▸ hdisj w hw hww), rfl⟩,
    ?_⟩
  change bandSet (Fin.append b (thinBand w c)) = _
  rw [hXb, bandSet_append]

end FramedLink

section Engine

variable [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M] {U : Opens M} {m : ℕ} {c : Fin m → ℝ × ℝ → M}
  {Q : FramedLink I M → ℤˣ} {x : M}

/-- The thin bands of a family of class `1` modulo two have the class `1`. -/
theorem modTwoClass_thinBand_eq_one (hc : IsBandFamily I c)
    (hcnull : ∀ T : FramedLink I M, (T : Set M) = bandSet c → T.modTwoClass x = 1) {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) {T : FramedLink I M}
    (hT : (T : Set M) = bandSet (thinBand w c)) : T.modTwoClass x = 1 := by
  let L' : FramedLink I M := ⟨bandSet c, m, c, hc, rfl⟩
  have hL' : (L' : Set M) = bandSet c := rfl
  rw [← FramedLink.modTwoClass_eq_of_isotopic
    (FramedLink.bandIsotopic_thinBand hc hw hw1 hL' hT).isotopic x]
  exact hcnull L' hL'

/-- **Splitting from thin bands passes along a relation with a sign.**  Let `X` and `Y` be
framed links of an open subset `U` off the cores of the family `c` of class `1`, and `ε` a
sign such that the sign `Q` of the image of `Y` is `ε` times that of the image of `X`, and
likewise for the unions of these images with the thin bands of `c`, whenever the link on the
side of `X` has the class `1` modulo two.  If `X` splits from the thin bands of `c`, so does
`Y`. -/
theorem SplitsThin.of_forall_eq_mul (hc : IsBandFamily I c) (hcU : ∀ i s, c i (s, 0) ∉ U)
    (hcnull : ∀ T : FramedLink I M, (T : Set M) = bandSet c → T.modTwoClass x = 1)
    {X Y : FramedLink I U} (ε : ℤˣ)
    (h₁ : ∀ X₁ Y₁ : FramedLink I M, (X₁ : Set M) = Subtype.val '' (X : Set U) →
      (Y₁ : Set M) = Subtype.val '' (Y : Set U) → X₁.modTwoClass x = 1 →
      Y₁.modTwoClass x = 1 ∧ Q Y₁ = ε * Q X₁)
    (h₂ : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ X₂ Y₂ : FramedLink I M,
      (X₂ : Set M) = Subtype.val '' (X : Set U) ∪ bandSet (thinBand w c) →
      (Y₂ : Set M) = Subtype.val '' (Y : Set U) ∪ bandSet (thinBand w c) →
      X₂.modTwoClass x = 1 → Q Y₂ = ε * Q X₂)
    (hX : SplitsThin Q x c X) : SplitsThin Q x c Y := by
  have hX' := eventually_nhdsGT_zero_iff.2 hX
  refine eventually_nhdsGT_zero_iff.1 ?_
  filter_upwards [hX', h₂, FramedLink.eventually_exists_union_thinBand hc hcU X] with
    w hXw h₂w ⟨hw, hw1, hdisj, X₂, hX₂⟩
  intro Y₁ Y₂ T hY₁ hT hY₂
  obtain ⟨hX₁, hQX⟩ := hXw (X.map Subtype.val) X₂ T (FramedLink.coe_map_subtype_val X) hT hX₂
  obtain ⟨hY₁', hQY⟩ := h₁ _ Y₁ (FramedLink.coe_map_subtype_val X) hY₁ hX₁
  have hX₂null : X₂.modTwoClass x = 1 := by
    rw [FramedLink.modTwoClass_union (L := X.map Subtype.val) (L' := T)
      (by rw [FramedLink.coe_map_subtype_val, hT]; exact hdisj)
      (by rw [hX₂, FramedLink.coe_map_subtype_val, hT]) x, hX₁,
      modTwoClass_thinBand_eq_one hc hcnull hw hw1 hT, one_mul]
  refine ⟨hY₁', ?_⟩
  rw [h₂w X₂ Y₂ hX₂ hY₂ hX₂null, hQX, hQY, mul_assoc]

/-- Splitting from the thin bands of a family of class `1` is shared by isotopic framed links
of an open subset off the cores of the family, for a sign invariant under isotopies of links
of class `1`. -/
theorem SplitsThin.of_isotopicB (o : Manifold.Orientation I M)
    (hQ_iso : ∀ L L' : FramedLink I M, L.IsotopicB L' → L.modTwoClass x = 1 → Q L = Q L')
    (hc : IsBandFamily I c) (hcU : ∀ i s, c i (s, 0) ∉ U)
    (hcnull : ∀ T : FramedLink I M, (T : Set M) = bandSet c → T.modTwoClass x = 1)
    {X Y : FramedLink I U} (h : X.IsotopicB Y) (hX : SplitsThin Q x c X) :
    SplitsThin Q x c Y := by
  refine SplitsThin.of_forall_eq_mul hc hcU hcnull 1 (fun X₁ Y₁ hX₁ hY₁ hnull => ?_) ?_ hX
  · have hiso : X₁.IsotopicB Y₁ := by
      have := FramedLink.IsotopicB.map contMDiff_subtype_val Subtype.val_injective
        (o.restrictOpens_preserves U) h
      rwa [CoreComplement.map_subtype_val_eq hX₁.symm,
        CoreComplement.map_subtype_val_eq hY₁.symm] at this
    refine ⟨?_, ?_⟩
    · rw [← FramedLink.modTwoClass_eq_of_isotopic hiso x]
      exact hnull
    · rw [one_mul, hQ_iso _ _ hiso hnull]
  · obtain ⟨w₀, hw₀, -, hw⟩ := FramedLink.IsotopicB.exists_pos_union_thinBand hc hcU h
    refine eventually_nhdsGT_zero_iff.2 ⟨w₀, hw₀, fun w hw0 hww X₂ Y₂ hX₂ hY₂ hnull => ?_⟩
    rw [one_mul, hQ_iso _ _ (hw w hw0 hww X₂ Y₂ hX₂ hY₂) hnull]

/-- Splitting from the thin bands of a family of class `1` is shared by the three links of a
skein triple of an open subset off the cores of the family, for a sign which changes on passing
from a link of class `1` with a crossing to either smoothing. -/
theorem IsSkeinTriple.splitsThin_iff (o : Manifold.Orientation I M)
    (hQ_flip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li → Lp.modTwoClass x = 1 →
      Q L0 = -Q Lp ∧ Q Li = -Q Lp)
    (hc : IsBandFamily I c) (hcU : ∀ i s, c i (s, 0) ∉ U)
    (hcnull : ∀ T : FramedLink I M, (T : Set M) = bandSet c → T.modTwoClass x = 1)
    {Xp X0 Xi : FramedLink I U} (h : IsSkeinTriple (o.restrictOpens U) Xp X0 Xi) :
    (SplitsThin Q x c Xp ↔ SplitsThin Q x c X0) ∧
      (SplitsThin Q x c Xp ↔ SplitsThin Q x c Xi) := by
  -- the relations between the three links of a skein triple of `M`
  have key : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      (Lp.modTwoClass x = 1 → (L0.modTwoClass x = 1 ∧ Q L0 = -1 * Q Lp) ∧
        (Li.modTwoClass x = 1 ∧ Q Li = -1 * Q Lp)) ∧
      (L0.modTwoClass x = 1 → Lp.modTwoClass x = 1 ∧ Q Lp = -1 * Q L0) ∧
      (Li.modTwoClass x = 1 → Lp.modTwoClass x = 1 ∧ Q Lp = -1 * Q Li) := by
    intro Lp L0 Li ht
    obtain ⟨e0, ei⟩ := FramedLink.modTwoClass_skeinTriple ht x
    refine ⟨fun hp => ?_, fun h0 => ?_, fun hi => ?_⟩
    · obtain ⟨q0, qi⟩ := hQ_flip Lp L0 Li ht hp
      exact ⟨⟨e0.trans hp, by rw [q0, neg_one_mul]⟩, ⟨ei.trans hp, by rw [qi, neg_one_mul]⟩⟩
    · have hp := e0.symm.trans h0
      exact ⟨hp, by rw [(hQ_flip Lp L0 Li ht hp).1, neg_one_mul, neg_neg]⟩
    · have hp := ei.symm.trans hi
      exact ⟨hp, by rw [(hQ_flip Lp L0 Li ht hp).2, neg_one_mul, neg_neg]⟩
  -- the images of the three links
  have him : ∀ Lp L0 Li : FramedLink I M, (Lp : Set M) = Subtype.val '' (Xp : Set U) →
      (L0 : Set M) = Subtype.val '' (X0 : Set U) → (Li : Set M) = Subtype.val '' (Xi : Set U) →
      IsSkeinTriple o Lp L0 Li := by
    intro Lp L0 Li hp h0 hi
    have := h.map contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves U)
    rwa [CoreComplement.map_subtype_val_eq hp.symm, CoreComplement.map_subtype_val_eq h0.symm,
      CoreComplement.map_subtype_val_eq hi.symm] at this
  have hcoe : ∀ X : FramedLink I U,
      ((X.map Subtype.val : FramedLink I M) : Set M) = Subtype.val '' (X : Set U) :=
    FramedLink.coe_map_subtype_val
  -- the unions with the thin bands
  obtain ⟨w₀, hw₀, -, hw⟩ := IsSkeinTriple.exists_pos_union_thinBand o hc hcU h
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), (∀ Lp L0 Li : FramedLink I M,
      (Lp : Set M) = Subtype.val '' (Xp : Set U) ∪ bandSet (thinBand w c) →
      (L0 : Set M) = Subtype.val '' (X0 : Set U) ∪ bandSet (thinBand w c) →
      (Li : Set M) = Subtype.val '' (Xi : Set U) ∪ bandSet (thinBand w c) →
      IsSkeinTriple o Lp L0 Li) ∧
      (∃ K : FramedLink I M,
        (K : Set M) = Subtype.val '' (Xp : Set U) ∪ bandSet (thinBand w c)) ∧
      (∃ K : FramedLink I M,
        (K : Set M) = Subtype.val '' (X0 : Set U) ∪ bandSet (thinBand w c)) ∧
      ∃ K : FramedLink I M,
        (K : Set M) = Subtype.val '' (Xi : Set U) ∪ bandSet (thinBand w c) := by
    filter_upwards [eventually_nhdsGT_zero_iff.2 ⟨w₀, hw₀, hw⟩,
      FramedLink.eventually_exists_union_thinBand hc hcU Xp,
      FramedLink.eventually_exists_union_thinBand hc hcU X0,
      FramedLink.eventually_exists_union_thinBand hc hcU Xi] with w h1 hp h0 hi
    exact ⟨h1, hp.2.2.2, h0.2.2.2, hi.2.2.2⟩
  refine ⟨⟨fun hX => ?_, fun hX => ?_⟩, ⟨fun hX => ?_, fun hX => ?_⟩⟩
  · refine SplitsThin.of_forall_eq_mul hc hcU hcnull (-1) (fun X₁ Y₁ hX₁ hY₁ hnull => ?_) ?_ hX
    · exact ((key _ _ _ (him X₁ Y₁ _ hX₁ hY₁ (hcoe Xi))).1 hnull).1
    · filter_upwards [hev] with w ⟨h1, _, _, Ki, hKi⟩ X₂ Y₂ hX₂ hY₂ hnull
      exact ((key _ _ _ (h1 X₂ Y₂ Ki hX₂ hY₂ hKi)).1 hnull).1.2
  · refine SplitsThin.of_forall_eq_mul hc hcU hcnull (-1) (fun X₁ Y₁ hX₁ hY₁ hnull => ?_) ?_ hX
    · exact (key _ _ _ (him Y₁ X₁ _ hY₁ hX₁ (hcoe Xi))).2.1 hnull
    · filter_upwards [hev] with w ⟨h1, _, _, Ki, hKi⟩ X₂ Y₂ hX₂ hY₂ hnull
      exact ((key _ _ _ (h1 Y₂ X₂ Ki hY₂ hX₂ hKi)).2.1 hnull).2
  · refine SplitsThin.of_forall_eq_mul hc hcU hcnull (-1) (fun X₁ Y₁ hX₁ hY₁ hnull => ?_) ?_ hX
    · exact ((key _ _ _ (him X₁ _ Y₁ hX₁ (hcoe X0) hY₁)).1 hnull).2
    · filter_upwards [hev] with w ⟨h1, _, ⟨K0, hK0⟩, _⟩ X₂ Y₂ hX₂ hY₂ hnull
      exact ((key _ _ _ (h1 X₂ K0 Y₂ hX₂ hK0 hY₂)).1 hnull).2.2
  · refine SplitsThin.of_forall_eq_mul hc hcU hcnull (-1) (fun X₁ Y₁ hX₁ hY₁ hnull => ?_) ?_ hX
    · exact (key _ _ _ (him Y₁ _ X₁ hY₁ (hcoe X0) hX₁)).2.2 hnull
    · filter_upwards [hev] with w ⟨h1, _, ⟨K0, hK0⟩, _⟩ X₂ Y₂ hX₂ hY₂ hnull
      exact ((key _ _ _ (h1 Y₂ K0 X₂ hY₂ hK0 hX₂)).2.2 hnull).2

/-- Splitting from the thin bands of a family of class `1` is shared by a framed link of an open
subset off the cores of the family and its union with a trivial framed knot, for a sign which
does not change when a trivial framed knot is added to a link of class `1`. -/
theorem IsTrivialUnion.splitsThin_iff (o : Manifold.Orientation I M)
    (hQ_triv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → L.modTwoClass x = 1 →
      Q L' = Q L)
    (hc : IsBandFamily I c) (hcU : ∀ i s, c i (s, 0) ∉ U)
    (hcnull : ∀ T : FramedLink I M, (T : Set M) = bandSet c → T.modTwoClass x = 1)
    {X X' : FramedLink I U} (h : IsTrivialUnion (o.restrictOpens U) X X') :
    SplitsThin Q x c X ↔ SplitsThin Q x c X' := by
  have key : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      (L.modTwoClass x = 1 → L'.modTwoClass x = 1 ∧ Q L' = 1 * Q L) ∧
      (L'.modTwoClass x = 1 → L.modTwoClass x = 1 ∧ Q L = 1 * Q L') := by
    intro L L' ht
    have e := FramedLink.modTwoClass_trivialUnion ht x
    refine ⟨fun hL => ⟨e.trans hL, by rw [one_mul, hQ_triv L L' ht hL]⟩, fun hL' => ?_⟩
    have hL := e.symm.trans hL'
    exact ⟨hL, by rw [one_mul, hQ_triv L L' ht hL]⟩
  have him : ∀ L L' : FramedLink I M, (L : Set M) = Subtype.val '' (X : Set U) →
      (L' : Set M) = Subtype.val '' (X' : Set U) → IsTrivialUnion o L L' := by
    intro L L' hL hL'
    have := h.map contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves U)
    rwa [CoreComplement.map_subtype_val_eq hL.symm,
      CoreComplement.map_subtype_val_eq hL'.symm] at this
  obtain ⟨w₀, hw₀, -, hw⟩ := IsTrivialUnion.exists_pos_union_thinBand o hc hcU h
  have hev := eventually_nhdsGT_zero_iff.2 ⟨w₀, hw₀, hw⟩
  refine ⟨fun hX => ?_, fun hX => ?_⟩
  · refine SplitsThin.of_forall_eq_mul hc hcU hcnull 1 (fun X₁ Y₁ hX₁ hY₁ hnull => ?_) ?_ hX
    · exact (key _ _ (him X₁ Y₁ hX₁ hY₁)).1 hnull
    · filter_upwards [hev] with w h1 X₂ Y₂ hX₂ hY₂ hnull
      exact ((key _ _ (h1 X₂ Y₂ hX₂ hY₂)).1 hnull).2
  · refine SplitsThin.of_forall_eq_mul hc hcU hcnull 1 (fun X₁ Y₁ hX₁ hY₁ hnull => ?_) ?_ hX
    · exact (key _ _ (him Y₁ X₁ hY₁ hX₁)).2 hnull
    · filter_upwards [hev] with w h1 X₂ Y₂ hX₂ hY₂ hnull
      exact ((key _ _ (h1 Y₂ X₂ hY₂ hX₂)).2 hnull).2

/-- **Splitting from thin bands depends only on the class modulo two in the complement.**  Let
`Q` be a sign of the framed links of a connected oriented three-manifold `M` which, on links of
class `1` modulo two, is invariant under isotopy, changes on passing from a link with a crossing
to either smoothing and does not change when a trivial framed knot is added.  Let `c` be a
family of bands of class `1` and `U` a connected open subset of `M` off the cores of `c`.  Two
framed links of `U` with the same class modulo two in `U` both split from the thin bands of `c`
or both do not. -/
theorem FramedLink.splitsThin_iff_of_modTwoClass_eq (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3)
    (hQ_iso : ∀ L L' : FramedLink I M, L.IsotopicB L' → L.modTwoClass x = 1 → Q L = Q L')
    (hQ_flip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li → Lp.modTwoClass x = 1 →
      Q L0 = -Q Lp ∧ Q Li = -Q Lp)
    (hQ_triv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → L.modTwoClass x = 1 →
      Q L' = Q L)
    (hc : IsBandFamily I c) (hcU : ∀ i s, c i (s, 0) ∉ U)
    (hcnull : ∀ T : FramedLink I M, (T : Set M) = bandSet c → T.modTwoClass x = 1)
    [ConnectedSpace U] (y : U) {K K' : FramedLink I U}
    (h : K.modTwoClass y = K'.modTwoClass y) : SplitsThin Q x c K ↔ SplitsThin Q x c K' := by
  obtain ⟨n, d, γ, hd, hγ⟩ := K.exists_hasCores_forall_representsLoop y
  obtain ⟨n', d', γ', hd', hγ'⟩ := K'.exists_hasCores_forall_representsLoop y
  refine FramedLink.iff_of_forall_monoidHom_units (o.restrictOpens U) hE y (SplitsThin Q x c)
    (fun L L' hL => ⟨SplitsThin.of_isotopicB o hQ_iso hc hcU hcnull hL,
      SplitsThin.of_isotopicB o hQ_iso hc hcU hcnull (Relation.EqvGen.symm _ _ hL)⟩)
    (fun Lp L0 Li ht => IsSkeinTriple.splitsThin_iff o hQ_flip hc hcU hcnull ht)
    (fun L L' ht => IsTrivialUnion.splitsThin_iff o hQ_triv hc hcU hcnull ht)
    (hd.hasCoreClasses hγ) (hd'.hasCoreClasses hγ') fun α => ?_
  have e := FramedLink.modTwoClass_eq_iff.1 h α
  rw [hd.characterValue_eq hγ α, hd'.characterValue_eq hγ' α] at e
  rw [Multiset.map_map, Multiset.map_map]
  exact e

end Engine

section Union

variable [T2Space M] [ConnectedSpace M] [IsManifold I ∞ M]

/-- **A sign of framed links is multiplicative on disjoint links which are null-homologous
modulo two**, if adding a small meridian circle of a component does not change it.  Let `Q` be a
sign of the framed links of a connected oriented three-manifold `M` with the value `1` on the
empty link which, on links that are null-homologous modulo two, is invariant under isotopy,
changes on passing from a link with a crossing to either smoothing and does not change when a
trivial framed knot is added.  Let `c` be a family of bands sweeping out the framed link `L'`,
and assume:

* for loops `g i` in the complement of the cores of `c` over which every transport of `M` with
  values in the signs has the product `1`, there is a set `S` of cores such that the product
  over the `g i` of every transport `τ` of the complement is `(-1) ^ k`, with `k` the number of
  cores in `S` over which `τ` does not extend;
* for every core `j` of `c` and every framed link `Y` off the cores which is null-homologous
  modulo two there is a band `μ` off `Y` and off the cores, a meridian circle of the core `j`,
  such that adding it to `Y` is adding a trivial framed knot, a transport of the complement of
  the cores has the value `-1` on its centre line exactly when it does not extend over the core
  `j`, and adding it to the union of `Y` with the bands of `c` made thin enough does not change
  `Q`, when this union is null-homologous modulo two.

Then `Q (L ∪ L') = Q L * Q L'` for every framed link `L` disjoint from `L'`, if `L` and `L'` are
null-homologous modulo two. -/
theorem FramedLink.apply_union_eq_mul_of_meridians (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (Q : FramedLink I M → ℤˣ) (hempty : Q ∅ = 1)
    (hQ_iso : ∀ L L' : FramedLink I M, L.IsotopicB L' → L.IsNull → Q L = Q L')
    (hQ_flip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li → Lp.IsNull →
      Q L0 = -Q Lp ∧ Q Li = -Q Lp)
    (hQ_triv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → L.IsNull → Q L' = Q L)
    {m : ℕ} {c : Fin m → ℝ × ℝ → M} (hc : IsBandFamily I c)
    (hgen : ∀ (k : ℕ) (y : Fin k → ↥(coreSet c)ᶜ) (g : ∀ i, Path (y i) (y i)),
      (∀ ρ : PathTransport M ℤˣ, ∏ i, ρ.toFun ((g i).map continuous_subtype_val) = 1) →
      ∃ S : Finset (Fin m), ∀ (τ : PathTransport ↥(coreSet c)ᶜ ℤˣ) (ε : Fin m → ℤˣ),
        (∀ j, ε j = -1 ↔ ¬∃ ρ : PathTransport ↥(coreSetOff c j)ᶜ ℤˣ,
          ρ.comap (coreComplInclusion c j) = τ) →
        ∏ i, τ.toFun (g i) = ∏ j ∈ S, ε j)
    (hmer : ∀ (j : Fin m) (Y : FramedLink I M), Disjoint (Y : Set M) (coreSet c) → Y.IsNull →
      ∃ μ : ℝ × ℝ → M, IsBandFamily I (fun _ : Fin 1 => μ) ∧
        Disjoint (bandSet fun _ : Fin 1 => μ) (Y : Set M) ∧
        Disjoint (bandSet fun _ : Fin 1 => μ) (coreSet c) ∧
        (∀ Y₁ : FramedLink I M, (Y₁ : Set M) = (Y : Set M) ∪ bandSet (fun _ : Fin 1 => μ) →
          IsTrivialUnion o Y Y₁) ∧
        (∀ (τ : PathTransport ↥(coreSet c)ᶜ ℤˣ) (y : ↥(coreSet c)ᶜ) (g : Path y y),
          (∀ s : unitInterval, (g s : M) = μ (s, 0)) →
          (τ.toFun g = -1 ↔ ¬∃ ρ : PathTransport ↥(coreSetOff c j)ᶜ ℤˣ,
            ρ.comap (coreComplInclusion c j) = τ)) ∧
        ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ Z Z₁ : FramedLink I M,
          Disjoint (Y : Set M) (bandSet (thinBand w c)) →
          (Z : Set M) = (Y : Set M) ∪ bandSet (thinBand w c) →
          (Z₁ : Set M) = (Z : Set M) ∪ bandSet (fun _ : Fin 1 => μ) → Z.IsNull → Q Z₁ = Q Z)
    {L L' L'' : FramedLink I M} (hL'c : (L' : Set M) = bandSet c)
    (hd : Disjoint (L : Set M) L') (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M))
    (hL : L.IsNull) (hL' : L'.IsNull) : Q L'' = Q L * Q L' := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  -- the hypotheses in terms of classes
  have hQ_iso' : ∀ L L' : FramedLink I M, L.IsotopicB L' → L.modTwoClass x = 1 → Q L = Q L' :=
    fun L L' h hL => hQ_iso L L' h ((FramedLink.modTwoClass_eq_one_iff_isNull x L).1 hL)
  have hQ_flip' : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      Lp.modTwoClass x = 1 → Q L0 = -Q Lp ∧ Q Li = -Q Lp :=
    fun Lp L0 Li h hL => hQ_flip Lp L0 Li h ((FramedLink.modTwoClass_eq_one_iff_isNull x Lp).1 hL)
  have hQ_triv' : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → L.modTwoClass x = 1 →
      Q L' = Q L :=
    fun L L' h hL => hQ_triv L L' h ((FramedLink.modTwoClass_eq_one_iff_isNull x L).1 hL)
  have hcnull : ∀ T : FramedLink I M, (T : Set M) = bandSet c → T.modTwoClass x = 1 := by
    intro T hT
    obtain rfl : T = L' := FramedLink.ext (hT.trans hL'c.symm)
    exact (FramedLink.modTwoClass_eq_one_iff_isNull x T).2 hL'
  -- the complement of the cores
  let U : Opens M := ⟨(coreSet c)ᶜ, hc.isClosed_coreSet.isOpen_compl⟩
  have hcU : ∀ i s, c i (s, 0) ∉ U := fun i s h => h ⟨i, s, rfl⟩
  have : ConnectedSpace U := by
    have h := hc.isConnected_compl_cores o hE
    have e : (⋃ i, range fun s : ℝ => c i (s, 0))ᶜ = (U : Set M) := by
      ext z
      simp [U, coreSet]
    rw [e] at h
    exact isConnected_iff_connectedSpace.1 h
  have : PathConnectedSpace U := ChartedSpace.pathConnectedSpace_of_modelWithCorners I U
  obtain ⟨y⟩ := (inferInstance : Nonempty U)
  -- links of the complement whose class is a product of meridian classes split
  have claim : ∀ (S : Finset (Fin m)) (X : FramedLink I U),
      (X.map Subtype.val : FramedLink I M).modTwoClass x = 1 →
      (∀ (τ : PathTransport U ℤˣ) (ε : Fin m → ℤˣ),
        (∀ j, ε j = -1 ↔ ¬∃ ρ : PathTransport ↥(coreSetOff c j)ᶜ ℤˣ,
          ρ.comap (coreComplInclusion c j) = τ) →
        X.characterValue y (τ.holonomyHom y) = ∏ j ∈ S, ε j) →
      SplitsThin Q x c X := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro X _ hX
      have hcl : X.modTwoClass y = (∅ : FramedLink I U).modTwoClass y := by
        rw [FramedLink.modTwoClass_empty]
        refine FramedLink.modTwoClass_eq_one_iff.2 fun α => ?_
        obtain ⟨τ, rfl⟩ := PathTransport.exists_holonomyHom_eq_units y α
        have h1 := hX τ (fun j => if ∃ ρ : PathTransport ↥(coreSetOff c j)ᶜ ℤˣ,
          ρ.comap (coreComplInclusion c j) = τ then 1 else -1) (fun j => by
            by_cases hj : ∃ ρ : PathTransport ↥(coreSetOff c j)ᶜ ℤˣ,
              ρ.comap (coreComplInclusion c j) = τ
            · simp [hj]
            · simp [hj])
        rw [h1, Finset.prod_empty]
      exact (FramedLink.splitsThin_iff_of_modTwoClass_eq o hE hQ_iso' hQ_flip' hQ_triv' hc hcU
        hcnull y hcl).2 (splitsThin_empty hempty x c U)
    | insert j S hj ih =>
      intro X hXnull hX
      -- the meridian circle off `X`
      have hcoe : ∀ X : FramedLink I U,
          ((X.map Subtype.val : FramedLink I M) : Set M) = Subtype.val '' (X : Set U) :=
        FramedLink.coe_map_subtype_val
      have hKd : Disjoint ((X.map Subtype.val : FramedLink I M) : Set M) (coreSet c) := by
        rw [hcoe, Set.disjoint_left]
        rintro _ ⟨z, -, rfl⟩ hz
        exact z.2 hz
      obtain ⟨μ, hμ, hμK, hμc, htrivU, hmerid, w₀, hw₀, hadd⟩ := hmer j _ hKd
        ((FramedLink.modTwoClass_eq_one_iff_isNull x _).1 hXnull)
      rw [hcoe] at hμK
      obtain ⟨μ', hμ', hμμ'⟩ := hμ.exists_opens (U := U) fun i s t ht hmem =>
        Set.disjoint_left.1 hμc ⟨i, s, t, ht, rfl⟩ hmem
      let O : FramedLink I U := ⟨bandSet μ', 1, μ', hμ', rfl⟩
      have hO : Subtype.val '' (O : Set U) = bandSet (fun _ : Fin 1 => μ) :=
        image_val_bandSet hμμ'
      have hdXO : Disjoint (X : Set U) (O : Set U) := by
        rw [Set.disjoint_left]
        intro z hzX hzO
        exact Set.disjoint_left.1 hμK (hO ▸ mem_image_of_mem _ hzO) (mem_image_of_mem _ hzX)
      obtain ⟨X', hX'⟩ := FramedLink.exists_coe_eq_union hdXO
      have hX'im : Subtype.val '' (X' : Set U) =
          Subtype.val '' (X : Set U) ∪ bandSet (fun _ : Fin 1 => μ) := by
        rw [hX', image_union, hO]
      -- its class in the complement
      have hOval : ∀ (τ : PathTransport U ℤˣ) (ε : Fin m → ℤˣ),
          (∀ j, ε j = -1 ↔ ¬∃ ρ : PathTransport ↥(coreSetOff c j)ᶜ ℤˣ,
            ρ.comap (coreComplInclusion c j) = τ) →
          O.characterValue y (τ.holonomyHom y) = ε j := by
        intro τ ε hε
        have hcO : O.HasCores fun i => hμ'.coreLoop i := FramedLink.hasCores_coreLoop hμ' rfl
        rw [hcO.characterValue_holonomyHom y τ, Fin.prod_univ_one]
        have h1 := (hmerid τ _ (FundamentalGroup.circleLoop (hμ'.coreLoop 0)) (fun s => by
          change ((hμ'.coreLoop 0) (Circle.exp (2 * Real.pi * s)) : M) = _
          rw [hμ'.coreLoop_exp 0 s, hμμ' 0 s 0 (by simp)])).trans (hε j).symm
        rcases Int.units_eq_one_or (τ.toFun (FundamentalGroup.circleLoop (hμ'.coreLoop 0)))
          with h | h <;> rcases Int.units_eq_one_or (ε j) with h' | h'
        · rw [h, h']
        · exact absurd (h1.2 h') (by rw [h]; decide)
        · exact absurd (h1.1 h) (by rw [h']; decide)
        · rw [h, h']
      -- the union with the meridian circle splits, by induction
      have htu : IsTrivialUnion o (X.map Subtype.val) (X'.map Subtype.val) :=
        htrivU _ (by rw [hcoe, hcoe, hX'im])
      have hsplit : SplitsThin Q x c X' := by
        refine ih X' ((FramedLink.modTwoClass_trivialUnion htu x).trans hXnull) fun τ ε hε => ?_
        rw [FramedLink.characterValue_union hdXO hX' y, hX τ ε hε, hOval τ ε hε,
          Finset.prod_insert hj, mul_comm (ε j), mul_assoc, Int.units_mul_self, mul_one]
      -- back to `X`
      refine SplitsThin.of_forall_eq_mul hc hcU hcnull 1 (fun X₁ Y₁ hX₁ hY₁ hnull => ?_) ?_
        hsplit
      · obtain rfl : Y₁ = X.map Subtype.val := FramedLink.ext (hY₁.trans (hcoe X).symm)
        have ht : IsTrivialUnion o (X.map Subtype.val) X₁ := htrivU X₁ (by rw [hX₁, hX'im, hcoe])
        exact ⟨hXnull, by rw [one_mul, hQ_triv' _ X₁ ht hXnull]⟩
      · filter_upwards [eventually_nhdsGT_zero_iff.2 ⟨w₀, hw₀, hadd⟩,
          FramedLink.eventually_exists_union_thinBand hc hcU X] with w hw hw'
        obtain ⟨hw0, hw1, hdisj, -⟩ := hw'
        intro X₂ Y₂ hX₂ hY₂ _
        let T : FramedLink I M :=
          ⟨bandSet (thinBand w c), m, thinBand w c, hc.thinBand hw0 hw1, rfl⟩
        have hT : (T : Set M) = bandSet (thinBand w c) := rfl
        have hY₂null : Y₂.modTwoClass x = 1 := by
          rw [FramedLink.modTwoClass_union (L := X.map Subtype.val) (L' := T)
            (by rw [hcoe, hT]; exact hdisj) (by rw [hY₂, hcoe, hT]) x, hXnull,
            modTwoClass_thinBand_eq_one hc hcnull hw0 hw1 hT, one_mul]
        rw [one_mul]
        exact (hw Y₂ X₂ (by rw [hcoe]; exact hdisj) (by rw [hY₂, hcoe])
          (by rw [hX₂, hY₂, hX'im, Set.union_right_comm])
          ((FramedLink.modTwoClass_eq_one_iff_isNull x Y₂).1 hY₂null)).symm
  -- the link `L` as a framed link of the complement
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb' : (L : Set M) = bandSet b := hLb
  obtain ⟨b', hb', hbb'⟩ := hb.exists_opens (U := U) fun i s t ht hmem => by
    obtain ⟨i', s', h'⟩ := hmem
    have h1 : b i (s, t) ∈ (L : Set M) := by
      rw [hLb']
      exact ⟨i, s, t, ht, rfl⟩
    have h2 : b i (s, t) ∈ (L' : Set M) := by
      rw [hL'c]
      exact ⟨i', s', 0, by simp, h'⟩
    exact Set.disjoint_left.1 hd h1 h2
  let X : FramedLink I U := ⟨bandSet b', n, b', hb', rfl⟩
  have hX : Subtype.val '' (X : Set U) = (L : Set M) := (image_val_bandSet hbb').trans hLb'.symm
  have hXmap : (X.map Subtype.val : FramedLink I M) = L := CoreComplement.map_subtype_val_eq hX
  have hcX : X.HasCores fun i => hb'.coreLoop i := FramedLink.hasCores_coreLoop hb' rfl
  have hLcl : L.modTwoClass x = 1 := (FramedLink.modTwoClass_eq_one_iff_isNull x L).2 hL
  obtain ⟨S, hS⟩ := hgen n _ (fun i => FundamentalGroup.circleLoop (hb'.coreLoop i)) (fun ρ => by
    have hcX' := FramedLink.HasCores.map_subtype_val hcX
    have h1 := (hcX'.modTwoClass_eq_one_iff_forall_pathTransport x).1
      (by rw [hXmap]; exact hLcl) ρ
    rw [← h1]
    exact Finset.prod_congr rfl fun i _ => ρ.toFun_congr _ _ fun t => rfl)
  have hsplit : SplitsThin Q x c X := claim S X (by rw [hXmap]; exact hLcl) fun τ ε hε => by
    rw [hcX.characterValue_holonomyHom y τ]
    exact hS τ ε hε
  exact hsplit.eq_mul hQ_iso' hc hcnull hX.symm hL'c hd hu

end Union

end Skein
