/-
An isotopy brings a circle to cross a second one finitely often and without bigons.
-/
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.CutCompletion
import Canon.Lemmas.Jordan.ArcEnds
import Canon.Lemmas.Port.Manifold.Surface.DiscNeighbourhood
import Canon.Lemmas.Port.Topology.CircleLift
import Canon.Lemmas.Surface.BigonPush
import Canon.Lemmas.Surface.CrossingOrPush

/-!
# Circles with fewest crossings

A bigon between two transverse embedded circles of a surface lies in a plane chart, in which the
arc through one side closes up to a Jordan curve with the other side as a crosscut, so the bigon
push frees its corners. Hence a circle with fewest common points with a second one, among its
images under isotopies of the surface, crosses it at finitely many points and has no bigon with
it.

## Main definitions

* `Surface.HasBigon`: two sets have a bigon in a third.

## Main results

* `Surface.exists_fewer_of_bigon_rungs`, `Surface.exists_fewer_of_hasBigon`
* `Surface.exists_isotopy_transverse_not_hasBigon`
-/

open Set Function Topology Metric Port
open scoped unitInterval ComplexConjugate

noncomputable section

namespace Surface

open MarkedSurface

/-- There is a disc in `F` with upper rim on `c` and lower rim on `c₂` whose open part misses
both and whose two corners are the only common points on its rim. -/
def HasBigon {X : Type*} [TopologicalSpace X] (F c c₂ : Set X) : Prop :=
  ∃ d : ℂ → X, ContinuousOn d (closedBall 0 1) ∧ InjOn d (closedBall 0 1) ∧
    MapsTo d (closedBall 0 1) F ∧ (∀ z, ‖z‖ = 1 → 0 ≤ z.im → d z ∈ c) ∧
    (∀ z, ‖z‖ = 1 → z.im ≤ 0 → d z ∈ c₂) ∧ (∀ z ∈ ball 0 1, d z ∉ c ∪ c₂) ∧
    ∀ z, ‖z‖ = 1 → z.im ≠ 0 → d z ∉ c ∩ c₂

/-- The point of the upper half circle at time `t`. -/
private def upperPoint (t : ℝ) : ℂ := (Circle.exp (Real.pi * t) : ℂ)

private theorem upperPoint_norm (t : ℝ) : ‖upperPoint t‖ = 1 := Circle.norm_coe _

private theorem upperPoint_im (t : ℝ) : (upperPoint t).im = Real.sin (Real.pi * t) := by
  rw [upperPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private theorem upperPoint_im_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (upperPoint t).im := by
  rw [upperPoint_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
    (mul_le_of_le_one_right Real.pi_pos.le ht.2)

private theorem continuous_upperPoint : Continuous upperPoint := by
  unfold upperPoint; fun_prop

private theorem injOn_upperPoint : InjOn upperPoint (Icc 0 1) := by
  intro s hs t ht h
  have h' := congrArg Complex.re h
  simp only [upperPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h'
  have hpi := Real.pi_pos
  exact mul_left_cancel₀ hpi.ne' (Real.injOn_cos
    ⟨mul_nonneg hpi.le hs.1, mul_le_of_le_one_right hpi.le hs.2⟩
    ⟨mul_nonneg hpi.le ht.1, mul_le_of_le_one_right hpi.le ht.2⟩ h')

private theorem exists_upperPoint_eq {z : ℂ} (hz : ‖z‖ = 1) (him : 0 ≤ z.im) :
    ∃ t ∈ Icc (0 : ℝ) 1, upperPoint t = z := by
  have h0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 him
  refine ⟨Complex.arg z / Real.pi, ⟨div_nonneg h0 Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Complex.arg_le_pi z)⟩, ?_⟩
  rw [upperPoint, mul_div_cancel₀ _ Real.pi_pos.ne', Circle.coe_exp]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

private theorem upperPoint_zero : upperPoint 0 = 1 := by simp [upperPoint]

private theorem upperPoint_one : upperPoint 1 = -1 := by
  simp [upperPoint, Circle.coe_exp]

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- An injective path in an embedded circle runs over less than a full turn. -/
private theorem exists_angles {e : Circle → S} (he : Continuous e) (hi : Injective e) {f : ℝ → S}
    (hf : ContinuousOn f (Icc 0 1)) (hfi : InjOn f (Icc 0 1))
    (hfe : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ range e) :
    ∃ a b : ℝ, a < b ∧ b < a + 2 * Real.pi ∧
      (fun t => e (Circle.exp t)) '' Icc a b = f '' Icc 0 1 := by
  have hemb : IsEmbedding e := (he.isClosedEmbedding hi).isEmbedding
  choose φ hφ using fun t : Icc (0 : ℝ) 1 => hfe t t.2
  have hφc : Continuous φ := hemb.continuous_iff.2
    ((continuousOn_iff_continuous_domRestrict.1 hf).congr fun t => (hφ t).symm)
  have hc : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc _ _
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    hc.contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) := hc.locallyPathConnectedSpace
  obtain ⟨L, hL, hLφ⟩ := exists_circleExp_lift hφc ⟨0, left_mem_Icc.2 zero_le_one⟩
  set g := fun t : Icc (0 : ℝ) 1 => 2 * Real.pi * L t
  have hg : ∀ t, e (Circle.exp (g t)) = f t := fun t => by rw [hLφ, hφ]
  have hgi : ∀ s t, Circle.exp (g s) = Circle.exp (g t) → s = t := fun s t h =>
    Subtype.ext (hfi s.2 t.2 (by rw [← hg, ← hg, h]))
  have hgc : Continuous g := continuous_const.mul hL
  have : ConnectedSpace (Icc (0 : ℝ) 1) := inferInstance
  have hcomp := (isCompact_range hgc)
  have hne : (range g).Nonempty := range_nonempty g
  have hconn : IsPreconnected (range g) := (isConnected_range hgc).isPreconnected
  have ha := hcomp.sInf_mem hne
  have hb := hcomp.sSup_mem hne
  set a := sInf (range g)
  set b := sSup (range g)
  have hrange : range g = Icc a b := eq_Icc_of_connected_compact ⟨hne, hconn⟩ hcomp
  have h01 : g ⟨0, left_mem_Icc.2 zero_le_one⟩ ≠ g ⟨1, right_mem_Icc.2 zero_le_one⟩ := fun h =>
    zero_ne_one (congrArg Subtype.val (hgi _ _ (congrArg Circle.exp h)))
  have hab : a < b := by
    have hle : a ≤ b := Real.sInf_le_sSup _ hcomp.bddBelow hcomp.bddAbove
    refine lt_of_le_of_ne hle fun h => h01 ?_
    have hs : ∀ t, g t = a := fun t => by
      have ht := hrange.le (mem_range_self t)
      rw [← h] at ht
      exact le_antisymm ht.2 ht.1
    rw [hs, hs]
  refine ⟨a, b, hab, ?_, ?_⟩
  · by_contra! h
    obtain ⟨s, hs⟩ : a ∈ range g := ha
    obtain ⟨t, ht⟩ : a + 2 * Real.pi ∈ range g := hrange.ge ⟨by linarith [Real.pi_pos], h⟩
    have hst : s = t := hgi s t <| by rw [hs, ht, Circle.exp_add_two_pi]
    rw [hst, ht] at hs
    linarith [Real.pi_pos]
  · rw [← hrange, ← range_comp]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, (hg t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, hg ⟨t, ht⟩⟩

/-- The swap of the two coordinates of the plane. -/
private def coordSwap : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.im, z.re⟩
  invFun z := ⟨z.im, z.re⟩
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_im.prodMk Complex.continuous_re)
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_im.prodMk Complex.continuous_re)

/-- **A bigon costs crossings, across rungs.** An isotopy of the surface applied to the first
circle frees the two corners of a bigon and adds no crossing. A closed set that crosses the bigon
in rungs from side to side is kept in its place. -/
theorem exists_fewer_of_bigon_rungs [SecondCountableTopology S] (hS : Port.HasPlaneCharts S)
    {e e' : Circle → S} (he : Continuous e) (hi : Injective e) (he' : Continuous e')
    (hi' : Injective e') (ht : Transverse ∅ (range e') (range e))
    {d : ℂ → S} (hdc : ContinuousOn d (closedBall 0 1)) (hdi : InjOn d (closedBall 0 1))
    (hup : ∀ z, ‖z‖ = 1 → 0 ≤ z.im → d z ∈ range e)
    (hlo : ∀ z, ‖z‖ = 1 → z.im ≤ 0 → d z ∈ range e')
    (hin : ∀ z ∈ ball 0 1, d z ∉ range e ∪ range e')
    (hrim : ∀ z, ‖z‖ = 1 → z.im ≠ 0 → d z ∉ range e ∩ range e')
    {Y : Set S} (hY : IsClosed Y) {n : ℕ} (r : Fin n → Set ℂ) (P Q : Fin n → ℂ)
    (hr : ∀ i, Jordan.IsArc (r i) (P i) (Q i)) (hrin : ∀ i, r i ⊆ ball 0 1 ∪ {P i, Q i})
    (hp : ∀ i, ‖P i‖ = 1 ∧ 0 < (P i).im) (hq : ∀ i, ‖Q i‖ = 1 ∧ (Q i).im < 0)
    (hdisj : ∀ i j, i ≠ j → Disjoint (r i) (r j))
    (hYd : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ Y ↔ z ∈ ⋃ i, r i)
    (hcp : ∀ i, CrossesAt Y (range e) (d (P i))) (hcq : ∀ i, CrossesAt Y (range e') (d (Q i))) :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      H 1 '' Y = Y ∧
      ∃ x ∈ range e ∩ range e', H 1 '' range e ∩ range e' ⊆ (range e ∩ range e') \ {x} := by
  obtain ⟨Φ, hΦ, hsub, -⟩ := IsDiscMap.exists_isOpenEmbedding_plane hS ⟨hdc, hdi⟩ isOpen_univ
    (subset_univ _)
  set f := (hΦ.toOpenPartialHomeomorph Φ).symm
  have hfs : f.source = range Φ := by simp [f]
  have hft : f.target = univ := by simp [f]
  have hΦf : ∀ x ∈ range Φ, Φ (f x) = x := fun x hx => f.left_inv (hfs ▸ hx)
  have hfΦ : ∀ z, f (Φ z) = z := fun z => f.right_inv (hft ▸ mem_univ z)
  set D : ℂ → ℂ := fun z => f (d z)
  have hdR : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ range Φ := fun z hz => hsub (mem_image_of_mem d hz)
  have hDc : ContinuousOn D (closedBall 0 1) :=
    f.continuousOn.comp hdc fun z hz => hfs.symm ▸ hdR z hz
  have hDi : InjOn D (closedBall 0 1) := fun z hz w hw h =>
    hdi hz hw (by rw [← hΦf _ (hdR z hz), ← hΦf _ (hdR w hw)]; exact congrArg Φ h)
  have hΦD : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (D z) = d z := fun z hz => hΦf _ (hdR z hz)
  -- the two sides of the rim
  have hmem : ∀ t, upperPoint t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (upperPoint_norm t).le
  have hmem' : ∀ t, conj (upperPoint t) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (by rw [RCLike.norm_conj, upperPoint_norm])
  obtain ⟨a, b, hab, hba, himg⟩ := exists_angles he hi (f := fun t => d (upperPoint t))
    (hdc.comp continuous_upperPoint.continuousOn fun t _ => hmem t)
    (fun s hs t ht h => injOn_upperPoint hs ht (hdi (hmem s) (hmem t) h))
    (fun t ht => hup _ (upperPoint_norm t) (upperPoint_im_nonneg ht))
  set q : ℝ → S := fun t => e (Circle.exp t)
  have hqc : Continuous q := he.comp Circle.exp.continuous
  have hqR : ∀ t ∈ Icc a b, q t ∈ range Φ := fun t ht => by
    obtain ⟨s, hs, hse⟩ := himg.le (mem_image_of_mem q ht)
    exact hse ▸ hdR _ (hmem s)
  obtain ⟨ε, hε, hεR, hεw⟩ : ∃ ε > 0, (∀ t ∈ Icc (a - ε) (b + ε), q t ∈ range Φ) ∧
      b + ε < a - ε + 2 * Real.pi := by
    obtain ⟨δ, hδ, hδR⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open
      (hΦ.isOpen_range.preimage hqc) hqR
    refine ⟨min (δ / 2) ((a + 2 * Real.pi - b) / 4), lt_min (half_pos hδ) (by linarith),
      fun t ht => hδR ?_, by linarith [min_le_right (δ / 2) ((a + 2 * Real.pi - b) / 4)]⟩
    have hd := min_le_left (δ / 2) ((a + 2 * Real.pi - b) / 4)
    rw [Metric.mem_thickening_iff]
    refine ⟨max a (min t b), ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    rcases le_total t a with h | h
    · rw [max_eq_left ((min_le_left _ _).trans h)]
      constructor <;> linarith [ht.1]
    · rw [max_eq_right (le_min h hab.le)]
      rcases le_total t b with h' | h'
      · rw [min_eq_left h']; constructor <;> linarith
      · rw [min_eq_right h']; constructor <;> linarith [ht.2]
  set A := a - ε
  set B := b + ε
  have hAa : A < a := by simp only [A]; linarith
  have hbB : b < B := by simp only [B]; linarith
  have hqi : InjOn q (Icc A B) := by
    intro s hs t ht h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi h)
    have hpi := Real.pi_pos
    have h0 : m = 0 := Int.abs_lt_one_iff.1 (by
      have : |(m : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
      exact_mod_cast this)
    simp [h0] at hm
    exact hm
  set k : ℝ → ℂ := fun t => f (q t)
  have hΦk : ∀ t ∈ Icc A B, Φ (k t) = q t := fun t ht => hΦf _ (hεR t ht)
  have hk : ContinuousOn k (Icc A B) :=
    f.continuousOn.comp hqc.continuousOn fun t ht => hfs.symm ▸ hεR t ht
  have hki : InjOn k (Icc A B) := fun s hs t ht h =>
    hqi hs ht (by rw [← hΦk s hs, ← hΦk t ht, h])
  have hsubI : Icc a b ⊆ Icc A B := Icc_subset_Icc hAa.le hbB.le
  set upArc := D '' (upperPoint '' Icc 0 1)
  set loArc := (fun t => D (conj (upperPoint t))) '' Icc 0 1
  have hkU : k '' Icc a b = upArc := by
    show (fun t => f (q t)) '' Icc a b = D '' (upperPoint '' Icc 0 1)
    rw [← image_image f q, himg, image_image, image_image]
  have hup' : Jordan.IsArc upArc (D 1) (D (-1)) := by
    rw [← upperPoint_one, ← upperPoint_zero, show upArc = (fun t => D (upperPoint t)) '' Icc 0 1
      from image_image _ _ _]
    exact Jordan.IsArc.of_Icc zero_lt_one (hDc.comp continuous_upperPoint.continuousOn
      fun t _ => hmem t) fun s hs t ht h => injOn_upperPoint hs ht (hDi (hmem s) (hmem t) h)
  have hlo' : Jordan.IsArc loArc (D 1) (D (-1)) := by
    have h := Jordan.IsArc.of_Icc (γ := fun t => D (conj (upperPoint t))) zero_lt_one
      (hDc.comp (Complex.continuous_conj.comp continuous_upperPoint).continuousOn
        fun t _ => hmem' t)
      fun s hs t ht h => injOn_upperPoint hs ht
        ((starRingEnd ℂ).injective (hDi (hmem' s) (hmem' t) h))
    simpa [upperPoint_zero, upperPoint_one] using h
  have hUarc : Jordan.IsArc (k '' Icc a b) (k a) (k b) :=
    Jordan.IsArc.of_Icc hab (hk.mono hsubI) (hki.mono hsubI)
  have hends : ({k a, k b} : Set ℂ) = {D 1, D (-1)} := by
    rcases (hkU ▸ hUarc).left_eq_or hup' with h | h <;>
      rcases (hkU ▸ hUarc).right_eq_or hup' with h' | h'
    · exact absurd (h.trans h'.symm) hUarc.ne
    · rw [h, h']
    · rw [h, h', pair_comm]
    · exact absurd (h.trans h'.symm) hUarc.ne
  have hloab : Jordan.IsArc loArc (k a) (k b) := by
    rcases (hkU ▸ hUarc).left_eq_or hup' with h | h <;>
      rcases (hkU ▸ hUarc).right_eq_or hup' with h' | h'
    · exact absurd (h.trans h'.symm) hUarc.ne
    · rw [h, h']; exact hlo'
    · rw [h, h']; exact hlo'.symm
    · exact absurd (h.trans h'.symm) hUarc.ne
  -- what the disc shows of the two circles
  have hone : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hneg : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hconj : ∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → D z ∈ loArc := fun z hz him => by
    obtain ⟨t, ht, hte⟩ := exists_upperPoint_eq (z := conj z) (by rw [RCLike.norm_conj, hz])
      (by rw [Complex.conj_im]; linarith)
    exact ⟨t, ht, by simp [hte]⟩
  have hupz : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → D z ∈ upArc := fun z hz him => by
    obtain ⟨t, ht, hte⟩ := exists_upperPoint_eq hz him
    exact ⟨z, ⟨t, ht, hte⟩, rfl⟩
  have hsphere : D '' sphere 0 1 = k '' Icc a b ∪ loArc := by
    rw [hkU]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rcases le_total 0 z.im with h | h
      exacts [Or.inl (hupz z hz h), Or.inr (hconj z hz h)]
    · rintro (⟨z, ⟨t, -, rfl⟩, rfl⟩ | ⟨t, -, rfl⟩)
      · exact mem_image_of_mem D (mem_sphere_zero_iff_norm.2 (upperPoint_norm t))
      · exact mem_image_of_mem D
          (mem_sphere_zero_iff_norm.2 (by rw [RCLike.norm_conj, upperPoint_norm]))
  have hcb : Jordan.cell (sphere (0 : ℂ) 1) = closedBall 0 1 := by
    rw [← frontier_closedBall (0 : ℂ) one_ne_zero]
    exact Jordan.cell_frontier_of_convex (convex_closedBall _ _) (isCompact_closedBall _ _)
      (by rw [interior_closedBall (0 : ℂ) one_ne_zero]; simp)
  have hcell : D '' closedBall 0 1 = Jordan.cell (k '' Icc a b ∪ loArc) := by
    have hJ : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) :=
      ⟨Subtype.val, continuous_subtype_val, Subtype.val_injective, Subtype.range_coe⟩
    rw [← hsphere, ← (Jordan.image_cell_eq hJ (hcb.symm ▸ hDc) (hcb.symm ▸ hDi)).2, hcb]
  -- a point of the disc on the first circle is on the upper arc, on the second on the lower
  have honX : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ range e → D z ∈ k '' Icc a b := by
    intro z hz hX
    rw [hkU]
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact absurd (Or.inl hX) (hin z (mem_ball_zero_iff.2 h))
    · rcases le_or_gt 0 z.im with h' | h'
      · exact hupz z h h'
      · exact absurd ⟨hX, hlo z h h'.le⟩ (hrim z h h'.ne)
  have honK : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ range e' → D z ∈ loArc := by
    intro z hz hK
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact absurd (Or.inr hK) (hin z (mem_ball_zero_iff.2 h))
    · rcases le_or_gt z.im 0 with h' | h'
      · exact hconj z h h'
      · exact absurd ⟨hup z h h'.le, hK⟩ (hrim z h h'.ne')
  have hloK : ∀ y ∈ loArc, Φ y ∈ range e' := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hΦD _ (hmem' t)]
    exact hlo _ (by rw [RCLike.norm_conj, upperPoint_norm])
      (by rw [Complex.conj_im]; linarith [upperPoint_im_nonneg ht])
  have hqX : ∀ t, q t ∈ range e := fun t => mem_range_self _
  have hkX : ∀ y ∈ k '' Icc A B, Φ y ∈ range e := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hΦk t ht]
    exact hqX t
  have hUL : k '' Icc a b ∩ loArc = {k a, k b} := by
    refine Subset.antisymm ?_ (insert_subset ⟨hUarc.left_mem, hloab.left_mem⟩
      (singleton_subset_iff.2 ⟨hUarc.right_mem, hloab.right_mem⟩))
    rintro _ ⟨hy, ⟨t, ht, rfl⟩⟩
    rw [hends]
    have hX : d (conj (upperPoint t)) ∈ range e := by
      rw [← hΦD _ (hmem' t)]
      exact hkX _ (image_mono hsubI hy)
    have him : (conj (upperPoint t)).im = 0 := by
      by_contra hne
      exact hrim _ (by rw [RCLike.norm_conj, upperPoint_norm]) hne
        ⟨hX, hΦD _ (hmem' t) ▸ hloK _ ⟨t, ht, rfl⟩⟩
    have hn : |(conj (upperPoint t)).re| = 1 := by
      rw [Complex.abs_re_eq_norm.2 him, RCLike.norm_conj, upperPoint_norm]
    rcases (abs_eq zero_le_one).1 hn with h | h
    · exact Or.inl (congrArg D (Complex.ext h (by simpa using him)))
    · exact Or.inr (congrArg D (Complex.ext (by simpa using h) (by simpa using him)))
  have hC : k '' Icc A B ∩ Jordan.cell (k '' Icc a b ∪ loArc) = k '' Icc a b := by
    refine Subset.antisymm ?_ fun y hy =>
      ⟨image_mono hsubI hy, Jordan.subset_cell _ (Or.inl hy)⟩
    rintro y ⟨hy, hyC⟩
    obtain ⟨z, hz, rfl⟩ := hcell.ge hyC
    exact honX z hz (hΦD z hz ▸ hkX _ hy)
  obtain ⟨g, ρ, Γ₂, hρ, hρC, hCg, hΓg, hcut, hgC⟩ :=
    Jordan.exists_isCut_completion hAa hab hbB hk hki hloab hUL hC
  -- the chart in which the first circle is the Jordan curve
  set V : Set S := (e '' (Circle.exp '' Ioo A B)ᶜ ∪ Φ '' ρ)ᶜ
  have hV : IsOpen V := by
    have ho : IsOpen (Circle.exp '' Ioo A B) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo
    exact ((ho.isClosed_compl.isCompact.image he).union
      (hρ.image hΦ.continuous)).isClosed.isOpen_compl
  set E₀ := (f.trans g).restr V
  have hEs : ∀ x, x ∈ E₀.source ↔ x ∈ range Φ ∧ f x ∈ g.source ∧ x ∈ V := fun x => by
    rw [OpenPartialHomeomorph.restr_source' _ _ hV, OpenPartialHomeomorph.trans_source, hfs]
    simp [and_assoc]
  have hin' : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ E₀.source ∧ E₀ (d z) = g (D z) := by
    intro z hz
    have hDC : D z ∈ Jordan.cell (k '' Icc a b ∪ loArc) := hcell ▸ mem_image_of_mem D hz
    refine ⟨(hEs _).2 ⟨hdR z hz, hCg hDC, ?_⟩, rfl⟩
    rintro (⟨w, hw, hwe⟩ | ⟨y, hy, hye⟩)
    · obtain ⟨t, ht, hte⟩ := honX z hz ⟨w, hwe⟩
      refine hw ⟨t, ⟨hAa.trans_le ht.1, ht.2.trans_lt hbB⟩, hi ?_⟩
      show q t = e w
      rw [hwe, ← hΦk t (hsubI ht), hte, hΦD z hz]
    · refine hρC.notMem_of_mem_left hy ?_
      rwa [← hΦ.injective ((hΦD z hz).trans hye.symm)]
  have hsymm : ∀ z ∈ closedBall (0 : ℂ) 1, E₀.symm (g (D z)) = d z := fun z hz => by
    rw [← (hin' z hz).2, E₀.left_inv (hin' z hz).1]
  have hcellT : ∀ w ∈ Jordan.cell (g '' (k '' Icc a b) ∪ g '' loArc),
      ∃ z ∈ closedBall (0 : ℂ) 1, g (D z) = w := by
    intro w hw
    rw [← hgC, ← hcell, image_image] at hw
    exact hw
  -- the rungs in that chart
  set G := fun z => g (D z)
  have hGc : ContinuousOn G (closedBall 0 1) :=
    g.continuousOn.comp hDc fun z hz => hCg (hcell ▸ mem_image_of_mem D hz)
  have hGi : InjOn G (closedBall 0 1) := fun z hz w hw h => hDi hz hw
    (g.injOn (hCg (hcell ▸ mem_image_of_mem D hz)) (hCg (hcell ▸ mem_image_of_mem D hw)) h)
  have hGr : G '' sphere 0 1 = g '' (k '' Icc a b) ∪ g '' loArc := by
    rw [← image_union, ← hsphere, image_image]
  have hball : ∀ z ∈ ball (0 : ℂ) 1,
      G z ∈ Jordan.inside (g '' (k '' Icc a b) ∪ g '' loArc) := fun z hz => by
    have hz' := ball_subset_closedBall hz
    have hmem : G z ∈ Jordan.cell (g '' (k '' Icc a b) ∪ g '' loArc) :=
      hgC ▸ hcell ▸ mem_image_of_mem g (mem_image_of_mem D hz')
    refine hmem.resolve_right fun hJ => ?_
    obtain ⟨w, hw, hwz⟩ := hGr.ge hJ
    exact (mem_ball_zero_iff.1 hz).ne
      (hGi (sphere_subset_closedBall hw) hz' hwz ▸ mem_sphere_zero_iff_norm.1 hw)
  have hside : ∀ z, ‖z‖ = 1 → z.im ≠ 0 → G z ∉ ({g (k a), g (k b)} : Set ℂ) := by
    intro z hz him h
    rw [← image_pair, hends, image_pair] at h
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rcases h with h | h
    · exact him (hGi hz' hone h ▸ Complex.one_im)
    · exact him (hGi hz' hneg h ▸ by simp)
  have hrc : ∀ i, r i ⊆ closedBall 0 1 := fun i z hz => by
    rcases hrin i hz with h | rfl | h
    exacts [ball_subset_closedBall h, mem_closedBall_zero_iff.2 (hp i).1.le,
      mem_closedBall_zero_iff.2 (mem_singleton_iff.1 h ▸ (hq i).1.le)]
  obtain ⟨H, hHc, hH0, hH1, hHY⟩ := exists_push_bigon_rungs (X := range e) (K := range e') E₀ hcut
    (fun w hw => by
      obtain ⟨z, hz, rfl⟩ := hcellT w hw
      exact (hin' z hz).2 ▸ E₀.map_source (hin' z hz).1)
    (fun x hx => by
      obtain ⟨hxR, hxg, hxV⟩ := (hEs x).1 hx
      constructor
      · rintro ⟨w, rfl⟩
        have hw : w ∈ Circle.exp '' Ioo A B := by
          by_contra hw
          exact hxV (Or.inl ⟨w, hw, rfl⟩)
        obtain ⟨t, ht, rfl⟩ := hw
        exact ⟨k t, Or.inl (mem_image_of_mem k (Ioo_subset_Icc_self ht)), rfl⟩
      · rintro ⟨y, hy, hyx⟩
        obtain rfl : y = f x := g.injOn (hΓg hy) hxg hyx
        rcases hy with hy | hy
        · exact hΦf x hxR ▸ hkX _ hy
        · exact absurd (Or.inr ⟨_, hy, hΦf x hxR⟩) hxV)
    (isCompact_range he').isClosed
    (fun x hx => by
      obtain ⟨w, rfl⟩ := hx
      exact planarAt_range_circle hS he' hi' w)
    (fun w hw => by
      obtain ⟨z, hz, rfl⟩ := hcellT w hw
      rw [hsymm z hz]
      constructor
      · exact fun hK => mem_image_of_mem g (honK z hz hK)
      · rintro ⟨y, hy, hyz⟩
        obtain rfl : y = D z := g.injOn (hCg (Jordan.subset_cell _ (Or.inr hy)))
          (hCg (hcell ▸ mem_image_of_mem D hz)) hyz
        exact hΦD z hz ▸ hloK _ hy)
    (fun w hw => by
      obtain ⟨t, htI, rfl⟩ : ∃ t ∈ ({a, b} : Set ℝ), g (k t) = w := by
        rcases hw with rfl | rfl
        exacts [⟨a, Or.inl rfl, rfl⟩, ⟨b, Or.inr rfl, rfl⟩]
      have htab : t ∈ Icc a b := by
        rcases htI with rfl | rfl
        exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le]
      obtain ⟨z, hz, hzt⟩ := hcell.ge (Jordan.subset_cell _ (Or.inl (mem_image_of_mem k htab)))
      have hlo_t : k t ∈ loArc := by
        rcases htI with rfl | rfl
        exacts [hloab.left_mem, hloab.right_mem]
      have hxK : d z ∈ range e' := hΦD z hz ▸ hzt ▸ hloK _ hlo_t
      have hxX : d z ∈ range e := hΦD z hz ▸ hzt ▸ hkX _ (mem_image_of_mem k (hsubI htab))
      obtain ⟨c, hxc, hc0, hcK, hcX⟩ := ht.1 (d z) ⟨hxK, hxX⟩ (notMem_empty _)
      rw [image_inter_source_eq_iff] at hcK hcX
      refine ⟨c.transHomeomorph coordSwap, ?_, ?_, ?_, ?_⟩
      · rw [← hzt, hsymm z hz]; exact hxc
      · rw [← hzt, hsymm z hz]
        show coordSwap (c (d z)) = 0
        rw [hc0]; rfl
      · rw [image_inter_source_eq_iff]
        exact fun y hy => hcX y hy
      · rw [image_inter_source_eq_iff]
        exact fun y hy => hcK y hy)
    hY (fun i => G '' r i) (fun i => G (P i)) (fun i => G (Q i))
    (fun i => (hr i).image (hGc.mono (hrc i)) (hGi.mono (hrc i)))
    (fun i => by
      rintro _ ⟨z, hz, rfl⟩
      rcases hrin i hz with h | rfl | h
      exacts [Or.inl (hball z h), Or.inr (Or.inl rfl),
        Or.inr (Or.inr (congrArg G (mem_singleton_iff.1 h)))])
    (fun i => ⟨mem_image_of_mem g (hkU.symm ▸ hupz _ (hp i).1 (hp i).2.le),
      hside _ (hp i).1 (hp i).2.ne'⟩)
    (fun i => ⟨mem_image_of_mem g (hconj _ (hq i).1 (hq i).2.le), hside _ (hq i).1 (hq i).2.ne⟩)
    (fun i j hij => disjoint_left.2 fun w ⟨z, hz, hzw⟩ ⟨z', hz', hzw'⟩ => disjoint_left.1
      (hdisj i j hij) hz (hGi (hrc i hz) (hrc j hz') (hzw.trans hzw'.symm) ▸ hz'))
    (fun w hw => by
      obtain ⟨z, hz, rfl⟩ := hcellT w hw
      rw [hsymm z hz, hYd z hz, ← image_iUnion]
      exact ⟨fun h => mem_image_of_mem G h, fun ⟨z', hz', h⟩ => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
        exact hGi (hrc i hi) hz h ▸ hz'⟩)
    (fun i => by rw [hsymm _ (hrc i (hr i).left_mem)]; exact hcp i)
    (fun i => by rw [hsymm _ (hrc i (hr i).right_mem)]; exact hcq i)
  refine ⟨H, hHc, hH0, hHY, E₀.symm (g (k a)), ?_,
    hH1.le.trans (sdiff_subset_sdiff_right (singleton_subset_iff.2 (mem_insert _ _)))⟩
  obtain ⟨z, hz, hzt⟩ := hcell.ge (Jordan.subset_cell _ (Or.inl hUarc.left_mem))
  rw [← hzt, hsymm z hz, ← hΦD z hz, hzt]
  exact ⟨hkX _ (mem_image_of_mem k (hsubI (left_mem_Icc.2 hab.le))), hloK _ hloab.left_mem⟩

/-- **A bigon costs crossings.** An isotopy of the surface applied to the first circle frees the
two corners of a bigon and adds no crossing. -/
theorem exists_fewer_of_hasBigon [SecondCountableTopology S] (hS : Port.HasPlaneCharts S)
    {e e' : Circle → S} (he : Continuous e) (hi : Injective e) (he' : Continuous e')
    (hi' : Injective e') (ht : Transverse ∅ (range e') (range e))
    (hb : HasBigon univ (range e) (range e')) :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      ∃ x ∈ range e ∩ range e', H 1 '' range e ∩ range e' ⊆ (range e ∩ range e') \ {x} := by
  obtain ⟨d, hdc, hdi, -, hup, hlo, hin, hrim⟩ := hb
  obtain ⟨H, hc, h0, -, hH⟩ := exists_fewer_of_bigon_rungs hS he hi he' hi' ht hdc hdi hup hlo hin
    hrim isClosed_empty (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun z _ => by simp) (fun i => i.elim0) fun i => i.elim0
  exact ⟨H, hc, h0, hH⟩

/-- **Fewest crossings.** An isotopy of the surface carries a circle to one that meets a second
circle in finitely many crossings and has no bigon with it. -/
theorem exists_isotopy_transverse_not_hasBigon [SecondCountableTopology S]
    (hS : Port.HasPlaneCharts S) {e e' : Circle → S} (he : Continuous e) (hi : Injective e)
    (he' : Continuous e') (hi' : Injective e') :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      (H 1 '' range e ∩ range e').Finite ∧ Transverse ∅ (range e') (H 1 '' range e) ∧
      ¬ HasBigon univ (H 1 '' range e) (range e') := by
  classical
  have hex : ∃ n : ℕ, ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧
      H 0 = Homeomorph.refl S ∧ (H 1 '' range e ∩ range e').encard = n := by
    obtain ⟨H, hc, h0, -, hf⟩ := exists_finite_crossings (isCurveDiagram_range_circle hS he' hi')
      (isCurveDiagram_range_circle hS he hi)
    rw [inter_comm] at hf
    exact ⟨_, H, hc, h0, hf.encard_eq_coe_toFinset_card⟩
  obtain ⟨H, hc, h0, hn⟩ := Nat.find_spec hex
  have hfin : (H 1 '' range e ∩ range e').Finite := finite_of_encard_eq_coe hn
  set e₁ := H 1 ∘ e
  have he₁ : range e₁ = H 1 '' range e := range_comp _ _
  have he₁c : Continuous e₁ := (H 1).continuous.comp he
  have he₁i : Injective e₁ := (H 1).injective.comp hi
  -- no isotopy does better
  have hleast : ∀ G : I → S ≃ₜ S, Continuous (fun p : I × S => G p.1 p.2) →
      G 0 = Homeomorph.refl S →
      (H 1 '' range e ∩ range e').encard ≤ (G 1 '' (H 1 '' range e) ∩ range e').encard := by
    intro G hG hG0
    rcases Set.finite_or_infinite (G 1 '' (H 1 '' range e) ∩ range e') with hf | hf
    · rw [hn, hf.encard_eq_coe_toFinset_card]
      refine Nat.cast_le.2 (Nat.find_min' hex ⟨fun t => (H t).trans (G t),
        hG.comp (continuous_fst.prodMk hc), by ext x; simp [h0, hG0], ?_⟩)
      rw [← hf.encard_eq_coe_toFinset_card, image_image]
      rfl
    · rw [hf.encard_eq]
      exact le_top
  have htr : Transverse ∅ (range e') (H 1 '' range e) := by
    refine transverse_of_least (fun x hx => ?_) (fun x hx => ?_) (by rwa [inter_comm])
      fun G hG hG0 => by rw [inter_comm, inter_comm (range e')]; exact hleast G hG hG0
    · obtain ⟨w, rfl⟩ := hx
      exact planarAt_range_circle hS he' hi' w
    · obtain ⟨w, rfl⟩ := he₁.ge hx
      exact he₁ ▸ planarAt_range_circle hS he₁c he₁i w
  refine ⟨H, hc, h0, hfin, htr, fun hb => ?_⟩
  rw [← he₁] at htr hb
  obtain ⟨G, hG, hG0, x, hx, hsub⟩ := exists_fewer_of_hasBigon hS he₁c he₁i he' hi' htr hb
  rw [he₁] at hsub hx
  exact ((encard_mono hsub).trans_lt (hfin.sdiff.encard_lt_encard
    (sdiff_singleton_ssubset.2 hx))).not_ge (hleast G hG hG0)

end Surface
