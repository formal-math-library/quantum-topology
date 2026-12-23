/-
A connected second countable Hausdorff space that is covered by open arcs is a line or a circle.
-/
import Canon.Lemmas.Topology.OpenArcUnion
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Lines and circles

A connected, second countable Hausdorff space in which every point lies in an open arc, the range
of an open embedding of the real line, is homeomorphic to the line or to the circle.  This is the
classification of the connected curves without end points, with no bound on the number of arcs.

Unless the space is a circle, finitely many arcs that meet lie in one arc, so countably many arcs
lead to an increasing sequence of arcs that covers the space.  An increasing sequence of arcs has
coordinates on bounded intervals of the line each of which extends the preceding one, and these
together are a coordinate on the union.

## Main result

* `OpenArc.nonempty_homeomorph_real_or_circle`
-/

open Set Topology

namespace OpenArc

variable {X : Type*} [TopologicalSpace X]

/-- An increasing function of an interval onto a subinterval of `(-1, 1)` extends to an increasing
function of a bounded interval onto `(-1, 1)`. -/
private theorem exists_extension {a b c d : ℝ} (hab : a < b) {j : ℝ → ℝ}
    (hj : StrictMonoOn j (Ioo a b)) (him : j '' Ioo a b = Ioo c d) (hc : -1 ≤ c) (hd : d ≤ 1) :
    ∃ (a' b' : ℝ) (σ : ℝ → ℝ), a' ≤ a ∧ b ≤ b' ∧ StrictMonoOn σ (Ioo a' b') ∧
      σ '' Ioo a' b' = Ioo (-1 : ℝ) 1 ∧ EqOn σ j (Ioo a b) := by
  classical
  obtain ⟨m, hm⟩ := exists_between hab
  have hjm : j m ∈ Ioo c d := him.subset (mem_image_of_mem j hm)
  have hcd : c < d := hjm.1.trans hjm.2
  let σ : ℝ → ℝ := fun t => if t ≤ a then t - a + c else if b ≤ t then t - b + d else j t
  have hl : ∀ t, t ≤ a → σ t = t - a + c := fun t ht => if_pos ht
  have hr : ∀ t, b ≤ t → σ t = t - b + d := fun t ht => by
    simp only [σ, if_neg (not_le.2 (hab.trans_le ht)), if_pos ht]
  have hmid : EqOn σ j (Ioo a b) := fun t ht => by
    simp only [σ, if_neg (not_le.2 ht.1), if_neg (not_le.2 ht.2)]
  have hjI : ∀ t ∈ Ioo a b, j t ∈ Ioo c d := fun t ht => him.subset (mem_image_of_mem j ht)
  have hσ : StrictMono σ := by
    intro s t hst
    rcases le_or_gt s a with hs | hs
    · rw [hl s hs]
      rcases le_or_gt t a with ht | ht
      · rw [hl t ht]
        linarith
      rcases lt_or_ge t b with ht' | ht'
      · rw [hmid ⟨ht, ht'⟩]
        linarith [(hjI t ⟨ht, ht'⟩).1]
      · rw [hr t ht']
        linarith
    rcases lt_or_ge s b with hs' | hs'
    · rw [hmid ⟨hs, hs'⟩]
      rcases lt_or_ge t b with ht' | ht'
      · rw [hmid ⟨hs.trans hst, ht'⟩]
        exact hj ⟨hs, hs'⟩ ⟨hs.trans hst, ht'⟩ hst
      · rw [hr t ht']
        linarith [(hjI s ⟨hs, hs'⟩).2]
    · rw [hr s hs', hr t (hs'.trans hst.le)]
      linarith
  refine ⟨a - (c + 1), b + (1 - d), σ, by linarith, by linarith, hσ.strictMonoOn _, ?_, hmid⟩
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · refine lt_of_eq_of_lt ?_ (hσ ht.1)
      rw [hl _ (by linarith)]
      ring
    · refine lt_of_lt_of_eq (hσ ht.2) ?_
      rw [hr _ (by linarith)]
      ring
  rcases le_or_gt y c with hyc | hyc
  · exact ⟨y - c + a, ⟨by linarith [hy.1], by linarith⟩,
      (hl _ (by linarith)).trans (by ring)⟩
  rcases lt_or_ge y d with hyd | hyd
  · obtain ⟨t, ht, rfl⟩ := him.symm.subset (show y ∈ Ioo c d from ⟨hyc, hyd⟩)
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hmid ht⟩
  · exact ⟨y - d + b, ⟨by linarith, by linarith [hy.2]⟩,
      (hr _ (by linarith)).trans (by ring)⟩

/-- A non-empty bounded open interval of the line, given as an open preconnected set. -/
private theorem exists_eq_Ioo {S : Set ℝ} (ho : IsOpen S) (hp : IsPreconnected S)
    (hne : S.Nonempty) (hS : S ⊆ Ioo (-1 : ℝ) 1) :
    ∃ c d : ℝ, -1 ≤ c ∧ d ≤ 1 ∧ S = Ioo c d := by
  have hb : BddBelow S := ⟨-1, fun x hx => (hS hx).1.le⟩
  have ha : BddAbove S := ⟨1, fun x hx => (hS hx).2.le⟩
  refine ⟨sInf S, sSup S, le_csInf hne fun x hx => (hS hx).1.le,
    csSup_le hne fun x hx => (hS hx).2.le, Subset.antisymm (fun x hx => ⟨?_, ?_⟩)
      (IsConnected.Ioo_csInf_csSup_subset ⟨hne, hp⟩ hb ha)⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho x hx
    have : x - ε / 2 ∈ S := hball (by rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    linarith [csInf_le hb this]
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho x hx
    have : x + ε / 2 ∈ S := hball (by rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    linarith [le_csSup ha this]

/-- An open connected set of the line is homeomorphic to the line. -/
theorem nonempty_homeomorph_of_isOpen_isConnected {J : Set ℝ} (ho : IsOpen J)
    (hc : IsConnected J) : Nonempty (J ≃ₜ ℝ) := by
  let κ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hκ : IsOpenEmbedding fun t => (κ t : ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp κ.isOpenEmbedding
  obtain ⟨c, d, -, -, hS⟩ := exists_eq_Ioo (hκ.isOpenMap _ ho)
    (hc.isPreconnected.image _ hκ.continuous.continuousOn) (hc.nonempty.image _)
    (image_subset_iff.2 fun t _ => (κ t).2)
  have hcd : c < d := by
    obtain ⟨t, ht⟩ := hc.nonempty
    obtain ⟨h1, h2⟩ := hS.subset (mem_image_of_mem _ ht)
    exact h1.trans h2
  let e : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall ((c + d) / 2) ((d - c) / 2)
  have ht : e.target = Ioo c d := by
    rw [OpenPartialHomeomorph.univBall_target _ (by linarith), Real.ball_eq_Ioo]
    congr 1 <;> ring
  exact ⟨((hκ.isEmbedding.homeomorphImage J).trans (Homeomorph.setCongr (hS.trans ht.symm))).trans
    (e.toHomeomorphSourceTarget.symm.trans ((Homeomorph.setCongr
      (OpenPartialHomeomorph.univBall_source _ _)).trans (Homeomorph.Set.univ ℝ)))⟩

/-- A coordinate of an open arc `A` on a bounded interval `(a, b)`: a map of the line that is an
open embedding on the interval, with image `A`. -/
private def IsCoordinate (A : Set X) (a b : ℝ) (e : ℝ → X) : Prop :=
  a < b ∧ IsOpenEmbedding ((Ioo a b).domRestrict e) ∧ e '' Ioo a b = A

/-- An open arc has a coordinate on `(-1, 1)`. -/
private theorem exists_isCoordinate {G : ℝ → X} (hG : IsOpenEmbedding G) :
    ∃ e : ℝ → X, IsCoordinate (range G) (-1) 1 e := by
  let φ : Ioo (-1 : ℝ) 1 ≃ₜ ℝ := (orderIsoIooNegOneOne ℝ).symm.toHomeomorph
  classical
  refine ⟨fun t => if ht : t ∈ Ioo (-1 : ℝ) 1 then G (φ ⟨t, ht⟩) else G 0, by norm_num, ?_, ?_⟩
  · have : (Ioo (-1 : ℝ) 1).domRestrict
        (fun t => if ht : t ∈ Ioo (-1 : ℝ) 1 then G (φ ⟨t, ht⟩) else G 0) = G ∘ φ := by
      funext t
      exact dif_pos t.2
    rw [this]
    exact hG.comp φ.isOpenEmbedding
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      simp only [dif_pos ht]
      exact mem_range_self _
    · rintro _ ⟨s, rfl⟩
      exact ⟨φ.symm s, (φ.symm s).2, (dif_pos (φ.symm s).2).trans (by simp)⟩

/-- A coordinate of an arc extends to a coordinate of a larger arc. -/
private theorem exists_isCoordinate_extend {A : Set X} {a b : ℝ} {e : ℝ → X}
    (he : IsCoordinate A a b e) {G : ℝ → X} (hG : IsOpenEmbedding G) (hA : A ⊆ range G) :
    ∃ (a' b' : ℝ) (e' : ℝ → X), a' ≤ a ∧ b ≤ b' ∧ IsCoordinate (range G) a' b' e' ∧
      EqOn e' e (Ioo a b) := by
  obtain ⟨hab, hemb, him⟩ := he
  obtain ⟨g, -, hg, hgim⟩ := exists_isCoordinate hG
  -- the old coordinate, read in the new one
  have hec : ContinuousOn e (Ioo a b) := continuousOn_iff_continuous_domRestrict.2 hemb.continuous
  have hmem : ∀ t ∈ Ioo a b, ∃ s ∈ Ioo (-1 : ℝ) 1, g s = e t := fun t ht =>
    hgim.symm.subset (hA (him.subset (mem_image_of_mem e ht)))
  choose! j hjI hj using hmem
  have hgi : InjOn g (Ioo (-1 : ℝ) 1) := injOn_iff_injective.2 hg.injective
  have hji : InjOn j (Ioo a b) := fun t ht t' ht' h =>
    (injOn_iff_injective.2 hemb.injective) ht ht' (by rw [← hj t ht, ← hj t' ht', h])
  have hjc : ContinuousOn j (Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hd : Continuous fun t : Ioo a b => (⟨j t, hjI t t.2⟩ : Ioo (-1 : ℝ) 1) := by
      rw [hg.isInducing.continuous_iff]
      exact hemb.continuous.congr fun t => (hj t t.2).symm
    exact continuous_subtype_val.comp hd
  have himo : IsOpen (j '' Ioo a b) := by
    have hA' : IsOpen A := him ▸ (range_domRestrict e (Ioo a b) ▸ hemb.isOpen_range)
    have : j '' Ioo a b = Subtype.val '' ((Ioo (-1 : ℝ) 1).domRestrict g ⁻¹' A) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨⟨j t, hjI t ht⟩, ?_, rfl⟩
        show g (j t) ∈ A
        rw [hj t ht]
        exact him.subset (mem_image_of_mem e ht)
      · rintro _ ⟨s, hs, rfl⟩
        obtain ⟨t, ht, htx⟩ := him.symm.subset hs
        exact ⟨t, ht, hgi (hjI t ht) s.2 ((hj t ht).trans htx)⟩
    rw [this]
    exact isOpen_Ioo.isOpenMap_subtype_val _ (hA'.preimage hg.continuous)
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_eq_Ioo himo (isPreconnected_Ioo.image j hjc)
    ((nonempty_Ioo.2 hab).image j) (image_subset_iff.2 hjI)
  -- increasing, or increasing after a reflection
  obtain ⟨g', j', c', d', hg', hgim', hj', hjm', hjim', hc', hd'⟩ : ∃ (g' : ℝ → X) (j' : ℝ → ℝ)
      (c' d' : ℝ), IsOpenEmbedding ((Ioo (-1 : ℝ) 1).domRestrict g') ∧
      g' '' Ioo (-1 : ℝ) 1 = range G ∧ (∀ t ∈ Ioo a b, g' (j' t) = e t) ∧
      StrictMonoOn j' (Ioo a b) ∧ j' '' Ioo a b = Ioo c' d' ∧ -1 ≤ c' ∧ d' ≤ 1 := by
    rcases hjc.strictMonoOn_of_injOn_Ioo hab hji with h | h
    · exact ⟨g, j, c, d, hg, hgim, hj, h, hcd, hc, hd⟩
    · have hneg : ∀ t : ℝ, t ∈ Ioo (-1 : ℝ) 1 ↔ -t ∈ Ioo (-1 : ℝ) 1 := fun t => by
        simp only [mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      refine ⟨fun t => g (-t), fun t => -j t, -d, -c,
        hg.comp ((Homeomorph.neg ℝ).subtype hneg).isOpenEmbedding, ?_,
        fun t ht => by simp only [neg_neg]; exact hj t ht, h.neg, ?_, by linarith, by linarith⟩
      · rw [← hgim]
        conv_lhs => rw [show (fun t => g (-t)) = g ∘ Neg.neg from rfl, image_comp]
        congr 1
        rw [image_neg_eq_neg, neg_Ioo]
        norm_num
      · rw [← image_image (g := fun t : ℝ => -t) (f := j), hcd]
        exact (image_neg_eq_neg).trans (neg_Ioo _ _)
  obtain ⟨a', b', σ, ha', hb', hσ, hσim, hσj⟩ := exists_extension hab hjm' hjim' hc' hd'
  have hab' : a' < b' := (ha'.trans_lt hab).trans_le hb'
  refine ⟨a', b', g' ∘ σ, ha', hb', ⟨hab', ?_, ?_⟩,
    fun t ht => (congrArg g' (hσj ht)).trans (hj' t ht)⟩
  · let o : Ioo a' b' ≃o Ioo (-1 : ℝ) 1 :=
      (hσ.orderIso σ (Ioo a' b')).trans (OrderIso.setCongr _ _ hσim)
    have : (Ioo a' b').domRestrict (g' ∘ σ) = (Ioo (-1 : ℝ) 1).domRestrict g' ∘ o := rfl
    rw [this]
    exact hg'.comp o.toHomeomorph.isOpenEmbedding
  · rw [image_comp, hσim, hgim']

/-- The union of an increasing sequence of open arcs that covers a space is a line. -/
theorem nonempty_homeomorph_real_of_increasing {G : ℕ → ℝ → X} (hG : ∀ n, IsOpenEmbedding (G n))
    (hmono : ∀ n, range (G n) ⊆ range (G (n + 1))) (hcov : ⋃ n, range (G n) = univ) :
    Nonempty (X ≃ₜ ℝ) := by
  obtain ⟨e₀, he₀⟩ := exists_isCoordinate (hG 0)
  have : Nonempty X := ⟨e₀ 0⟩
  -- the coordinates
  choose! a₁ b₁ e₁ ha₁ hb₁ he₁ heq₁ using fun (n : ℕ) (p : ℝ × ℝ × (ℝ → X))
      (hp : IsCoordinate (range (G n)) p.1 p.2.1 p.2.2) =>
    exists_isCoordinate_extend hp (hG (n + 1)) (hmono n)
  let s : ℕ → ℝ × ℝ × (ℝ → X) :=
    Nat.rec (-1, 1, e₀) fun n p => (a₁ n p, b₁ n p, e₁ n p)
  have hs : ∀ n, IsCoordinate (range (G n)) (s n).1 (s n).2.1 (s n).2.2 := by
    intro n
    induction n with
    | zero => exact he₀
    | succ n ih => exact he₁ n (s n) ih
  let I : ℕ → Set ℝ := fun n => Ioo (s n).1 (s n).2.1
  have hI : Monotone I := monotone_nat_of_le_succ fun n =>
    Ioo_subset_Ioo (ha₁ n _ (hs n)) (hb₁ n _ (hs n))
  have heq : ∀ n m, n ≤ m → EqOn (s m).2.2 (s n).2.2 (I n) := by
    intro n m hnm
    induction hnm with
    | refl => exact eqOn_refl _ _
    | @step m hnm ih => exact ((heq₁ m _ (hs m)).mono (hI hnm)).trans ih
  -- the union of the intervals is an interval
  set J : Set ℝ := ⋃ n, I n with hJ
  have hJo : IsOpen J := isOpen_iUnion fun n => isOpen_Ioo
  obtain ⟨φ⟩ : Nonempty (J ≃ₜ ℝ) := by
    obtain ⟨t₀, ht₀⟩ : (⋂ n, I n).Nonempty :=
      ⟨((s 0).1 + (s 0).2.1) / 2, mem_iInter.2 fun n => hI (Nat.zero_le n)
        ⟨by linarith [(hs 0).1], by linarith [(hs 0).1]⟩⟩
    have hJc : IsConnected J := ⟨⟨t₀, mem_iUnion.2 ⟨0, mem_iInter.1 ht₀ 0⟩⟩,
      isPreconnected_iUnion ⟨t₀, ht₀⟩ fun n => isPreconnected_Ioo⟩
    exact nonempty_homeomorph_of_isOpen_isConnected hJo hJc
  choose k hk using fun t : J => mem_iUnion.1 t.2
  let Φ : J → X := fun t => (s (k t)).2.2 t
  have hΦ : ∀ n (t : J), (t : ℝ) ∈ I n → Φ t = (s n).2.2 t := fun n t ht => by
    rcases le_total (k t) n with h | h
    · exact (heq _ _ h (hk t)).symm
    · exact heq _ _ h ht
  have hinj : Function.Injective Φ := fun t t' h => by
    obtain ⟨n, hn, hn'⟩ : ∃ n, (t : ℝ) ∈ I n ∧ (t' : ℝ) ∈ I n :=
      ⟨max (k t) (k t'), hI (le_max_left _ _) (hk t), hI (le_max_right _ _) (hk t')⟩
    rw [hΦ n t hn, hΦ n t' hn'] at h
    exact Subtype.ext ((injOn_iff_injective.2 (hs n).2.1.injective) hn hn' h)
  have hsurj : Function.Surjective Φ := fun x => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
    obtain ⟨t, ht, rfl⟩ := (hs n).2.2.symm.subset hn
    exact ⟨⟨t, mem_iUnion.2 ⟨n, ht⟩⟩, hΦ n _ ht⟩
  have hloc : IsLocalHomeomorph Φ := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro t
    refine ⟨Subtype.val ⁻¹' I (k t),
      (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds (hk t), ?_⟩
    let i : (Subtype.val ⁻¹' I (k t) : Set J) → I (k t) := fun u => ⟨u.1.1, u.2⟩
    have hi : IsOpenEmbedding i := by
      refine IsOpenEmbedding.of_comp i isOpen_Ioo.isOpenEmbedding_subtypeVal ?_
      exact hJo.isOpenEmbedding_subtypeVal.comp
        (isOpen_Ioo.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
    have : (Subtype.val ⁻¹' I (k t) : Set J).domRestrict Φ =
        (I (k t)).domRestrict (s (k t)).2.2 ∘ i := funext fun u => hΦ _ _ u.2
    rw [this]
    exact (hs (k t)).2.1.comp hi
  exact ⟨((hloc.toHomeomorphOfBijective ⟨hinj, hsurj⟩).symm).trans φ⟩

/-- A connected second countable Hausdorff space in which every point lies in an open arc is
homeomorphic to the line or to the circle. -/
theorem nonempty_homeomorph_real_or_circle [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (h : ∀ x : X, ∃ g : ℝ → X, IsOpenEmbedding g ∧ x ∈ range g) :
    Nonempty (X ≃ₜ ℝ) ∨ Nonempty (X ≃ₜ Circle) := by
  classical
  choose g hg hgx using h
  have hne : Nonempty X := ConnectedSpace.toNonempty
  obtain ⟨T, hT, hTcov⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => range (g x))
    fun x => (hg x).isOpen_range
  have hTcov' : ∀ x, ∃ y ∈ T, x ∈ range (g y) := fun x => by
    have : x ∈ ⋃ y ∈ T, range (g y) := hTcov.symm.subset (mem_iUnion.2 ⟨x, hgx x⟩)
    simpa using this
  obtain ⟨τ, rfl⟩ := hT.exists_eq_range
    (let ⟨y, hy, _⟩ := hTcov' hne.some; ⟨y, hy⟩)
  refine or_iff_not_imp_right.2 fun hno => ?_
  -- no two arcs form a circle
  have hmerge : ∀ {φ ψ : ℝ → X}, IsOpenEmbedding φ → IsOpenEmbedding ψ →
      (range φ ∩ range ψ).Nonempty →
      ∃ χ : ℝ → X, IsOpenEmbedding χ ∧ range χ = range φ ∪ range ψ := by
    intro φ ψ hφ hψ hmeet
    refine (exists_isOpenEmbedding_union_or_circle hφ hψ hmeet).resolve_right ?_
    rintro ⟨γ, hγ, hr⟩
    have huniv : range γ = univ := IsClopen.eq_univ
      ⟨(isCompact_range hγ.continuous).isClosed, hr ▸ hφ.isOpen_range.union hψ.isOpen_range⟩
      (range_nonempty γ)
    exact hno ⟨(hγ.toHomeomorph.trans
      ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ X))).symm⟩
  have hstep : ∀ (n : ℕ) (φ : ℝ → X), IsOpenEmbedding φ → ∃ χ : ℝ → X, IsOpenEmbedding χ ∧
      range φ ⊆ range χ ∧ ∀ i, i < n → (range φ ∩ range (g (τ i))).Nonempty →
        range (g (τ i)) ⊆ range χ := by
    intro n φ hφ
    induction n with
    | zero => exact ⟨φ, hφ, subset_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      obtain ⟨χ, hχ, hsub, hall⟩ := ih
      by_cases hn : (range φ ∩ range (g (τ n))).Nonempty
      · obtain ⟨χ', hχ', hr⟩ := hmerge hχ (hg (τ n)) (hn.mono (inter_subset_inter_left _ hsub))
        refine ⟨χ', hχ', hsub.trans (hr ▸ subset_union_left), fun i hi hm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact (hall i hi hm).trans (hr ▸ subset_union_left)
        · exact hr ▸ subset_union_right
      · refine ⟨χ, hχ, hsub, fun i hi hm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hall i hi hm
        · exact absurd hm hn
  choose χ hχ hsub hall using hstep
  -- the increasing sequence
  let G : ℕ → {φ : ℝ → X // IsOpenEmbedding φ} :=
    Nat.rec ⟨g (τ 0), hg _⟩ fun n φ => ⟨χ (n + 1) φ.1 φ.2, hχ _ _ _⟩
  have hmono : ∀ n, range (G n).1 ⊆ range (G (n + 1)).1 := fun n => hsub _ _ _
  have hU : Monotone fun n => range (G n).1 := monotone_nat_of_le_succ hmono
  refine nonempty_homeomorph_real_of_increasing (fun n => (G n).2) hmono ?_
  refine IsClopen.eq_univ ⟨⟨?_⟩, isOpen_iUnion fun n => (G n).2.isOpen_range⟩
    ⟨(G 0).1 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hTcov' x
  refine ⟨range (g (τ i)), fun y hy hyU => hx ?_, (hg _).isOpen_range, hi⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 hyU
  exact mem_iUnion.2 ⟨max m i + 1, hall (max m i + 1) (G (max m i)).1 (G (max m i)).2 i
    (Nat.lt_succ_of_le (le_max_right m i)) ⟨y, hU (le_max_left m i) hm, hy⟩ hi⟩

end OpenArc
