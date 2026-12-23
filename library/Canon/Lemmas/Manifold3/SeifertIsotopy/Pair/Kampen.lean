/-
The two sides of a level at a curve of the level.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.PuncturedBand
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.UrysohnsLemma

/-!
# The complement of a curve on a level, from the two sides

Let `γ` be a closed subset of a level with a band flow and `F` the level less `γ`.  A loop of `F`
that dies in the closed side dies off `γ`, as the side can be pushed off `γ` with the base point
fixed.  Conversely the complement of `γ` is covered by two open sets that retract into the closed
sides and meet in a band over `F`; so, by van Kampen, two homomorphisms of the groups of the sides
that agree on the group of `F` kill there what dies off `γ`.

## Main definitions

* `Manifold3.SeifertIsotopy.lowerPart`: the lower side with the band, off `γ`.

## Main results

* `Manifold3.SeifertIsotopy.ker_map_le_ker_map_compl`: a side is pushed off `γ`.
* `Manifold3.SeifertIsotopy.ker_map_compl_le_ker_comp`: the theorem of van Kampen.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ} {γ A A' F : Set M}

/-- **A side is pushed off the curve.** A loop of the level less `γ` that dies in a side dies in
the complement of `γ`. -/
theorem ker_map_le_ker_map_compl [T1Space M] [NormalSpace M] (hΘ : Thin.IsBandFlow h Θ t δ)
    (hh : Continuous h) (hγ : γ ⊆ h ⁻¹' {t}) (hγc : IsClosed γ) (hA : ∀ y ∈ A, h y ≤ t)
    (hF : ∀ y ∈ F, h y = t) (hFA : F ⊆ A) (hFγ : F ⊆ γᶜ) (x : F) :
    (FundamentalGroup.map (ContinuousMap.inclusion hFA) x).ker ≤
      (FundamentalGroup.map (ContinuousMap.inclusion hFγ) x).ker := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := (x : M))) hγc (disjoint_singleton_left.2 (hFγ x.2))
  have hδ := hΘ.pos
  let a : M → ℝ := fun y => max 0 (δ / 2 * ρ y + (h y - t))
  have ha : Continuous a :=
    continuous_const.max ((continuous_const.mul ρ.continuous).add (hh.sub continuous_const))
  have hmove : ∀ y ∈ A, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (y ∉ γ ∨ s = 1) →
      Θ (-(s * a y)) y ∉ γ := by
    intro y hy s hs0 hs1 hys
    rcases (mul_nonneg hs0 (le_max_left _ _ : 0 ≤ a y)).eq_or_lt with h0 | h0
    · rw [← h0, neg_zero, hΘ.map_zero]
      refine hys.elim id fun hs hyγ => ?_
      have h1 : max 0 (δ / 2 * ρ y + (h y - t)) = δ / 2 := by
        simp [hρ1 hyγ, show h y = t from hγ hyγ, (half_pos hδ).le]
      simp only [hs, one_mul, h1] at h0
      linarith
    · have hay : 0 < a y := pos_of_mul_pos_right h0 hs0
      have ha' : a y = δ / 2 * ρ y + (h y - t) :=
        max_eq_right (le_of_not_ge fun hc => hay.ne' (max_eq_left hc))
      have hρy := mul_le_mul_of_nonneg_left (hρ y).2 (half_pos hδ).le
      have hsa : s * a y ≤ a y := mul_le_of_le_one_left hay.le hs1
      have hyt := hA y hy
      intro hmem
      have := hΘ.height (-(s * a y)) y (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [show h (Θ (-(s * a y)) y) = t from hγ hmem] at this
      linarith
  let q : C(↥A, ↥γᶜ) := ⟨fun y => ⟨Θ (-(1 * a y)) y,
    hmove y y.2 1 zero_le_one le_rfl (Or.inr rfl)⟩,
    (hΘ.continuous.comp (((continuous_const.mul (ha.comp continuous_subtype_val)).neg).prodMk
      continuous_subtype_val)).subtype_mk _⟩
  have hax : a x = 0 := by
    simp [a, hρ0 rfl, hF x x.2]
  have hq : (q.comp (ContinuousMap.inclusion hFA)) x = ContinuousMap.inclusion hFγ x :=
    Subtype.ext (show Θ (-(1 * a x)) (x : M) = x by simp [hax, hΘ.map_zero])
  have hhom : (q.comp (ContinuousMap.inclusion hFA)).HomotopicRel
      (ContinuousMap.inclusion hFγ) {x} :=
    ⟨{ toFun := fun p => ⟨Θ (-((σ p.1 : ℝ) * a p.2)) p.2,
          hmove _ (hFA p.2.2) _ (σ p.1).2.1 (σ p.1).2.2 (Or.inl (hFγ p.2.2))⟩
       continuous_toFun := (hΘ.continuous.comp ((((continuous_subtype_val.comp
          (unitInterval.continuous_symm.comp continuous_fst)).mul
            (ha.comp (continuous_subtype_val.comp continuous_snd))).neg).prodMk
              (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun y => Subtype.ext (by simp [q]; rfl)
       map_one_left := fun y => Subtype.ext (by simp [hΘ.map_zero]; rfl)
       prop' := fun s y hy => by
        rw [mem_singleton_iff] at hy
        subst hy
        exact Subtype.ext (show Θ (-((σ s : ℝ) * a y)) (y : M) = Θ (-(1 * a y)) y by simp [hax]) }⟩
  intro c hc
  rw [MonoidHom.mem_ker, ← FundamentalGroup.mapOfEq_rfl_apply] at hc ⊢
  rw [← FundamentalGroup.mapOfEq_eq_of_homotopicRel hhom hq rfl,
    ← FundamentalGroup.mapOfEq_comp (ContinuousMap.inclusion hFA) q rfl hq, MonoidHom.comp_apply,
    hc, map_one]

/-- The lower side of the level and the band over the level less `γ`. -/
def lowerPart (h : M → ℝ) (Θ : ℝ → M → M) (t δ : ℝ) (γ : Set M) : Set M :=
  {y | y ∉ γ ∧ (h y < t ∨ |h y - t| < δ ∧ Θ (-(h y - t)) y ∉ γ)}

theorem isOpen_lowerPart (hΘ : Thin.IsBandFlow h Θ t δ) (hh : Continuous h) (hγc : IsClosed γ) :
    IsOpen (lowerPart h Θ t δ γ) :=
  hγc.isOpen_compl.inter ((isOpen_lt hh continuous_const).union
    ((isOpen_lt (hh.sub continuous_const).abs continuous_const).inter (hγc.isOpen_compl.preimage
      (hΘ.continuous.comp ((hh.sub continuous_const).neg.prodMk continuous_id)))))

omit [TopologicalSpace M] in
/-- The upper side of the level and the band, as the lower side of the reversed height. -/
theorem mem_lowerPart_neg {y : M} :
    y ∈ lowerPart (fun z => -h z) (fun s => Θ (-s)) (-t) δ γ ↔
      y ∉ γ ∧ (t < h y ∨ |h y - t| < δ ∧ Θ (-(h y - t)) y ∉ γ) := by
  show y ∉ γ ∧ (-h y < -t ∨ |-h y - -t| < δ ∧ Θ (- -(-h y - -t)) y ∉ γ) ↔ _
  rw [neg_lt_neg_iff, neg_sub_neg, abs_sub_comm, neg_neg, ← neg_sub (h y) t]

/-- The lower part retracts into the closed side, and on the band the retraction is homotopic to
the foot. -/
theorem exists_lowerPart_retraction (hΘ : Thin.IsBandFlow h Θ t δ) (hh : Continuous h)
    (hA : h ⁻¹' Iic t ⊆ A) :
    ∃ r : C(↥(lowerPart h Θ t δ γ), ↥A),
      (∀ y : lowerPart h Θ t δ γ, h (y : M) ≤ t → (r y : M) = y) ∧
      ∀ {Z : Type _} [TopologicalSpace Z] (b : C(Z, ↥(lowerPart h Θ t δ γ))) (k : C(Z, ↥A))
        (z₀ : Z), h (b z₀ : M) = t → (∀ z, |h (b z : M) - t| < δ) →
          (∀ z, (k z : M) = Θ (-(h (b z : M) - t)) (b z)) →
            (r.comp b).HomotopicRel k {z₀} := by
  have hδ := hΘ.pos
  -- moving down by a part of the height above the level
  have hdown : ∀ (y : M) (s : ℝ), |h y - t| < δ → 0 ≤ s → s ≤ 1 →
      Θ (-((1 - s) * max (h y - t) 0 + s * (h y - t))) y ∈ A := fun y s hy hs0 hs1 => by
    refine hA (mem_preimage.2 (mem_Iic.2 ?_))
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    have e1 := mul_nonneg (sub_nonneg.2 hs1) (le_max_right (h y - t) 0)
    have e2 := mul_le_mul_of_nonneg_left (le_max_left (h y - t) 0) (sub_nonneg.2 hs1)
    have e3 : max (h y - t) 0 ≤ δ := max_le h2.le hδ.le
    have e4 := mul_le_mul_of_nonneg_left e3 (sub_nonneg.2 hs1)
    have e5 := mul_le_mul_of_nonneg_left h1.le hs0
    have e6 := mul_le_mul_of_nonneg_left h2.le hs0
    have e7 : max (h y - t) 0 - (h y - t) ≤ δ :=
      sub_le_iff_le_add.2 (max_le (by linarith) (by linarith))
    have e8 := mul_le_mul_of_nonneg_left e7 (sub_nonneg.2 hs1)
    rw [hΘ.height _ _ hy.le (abs_le.2 ⟨by nlinarith, by nlinarith⟩)]
    nlinarith
  have hr : ∀ y ∈ lowerPart h Θ t δ γ, Θ (-max (h y - t) 0) y ∈ A := fun y hy => by
    by_cases hle : h y ≤ t
    · rw [max_eq_right (by linarith), neg_zero, hΘ.map_zero]
      exact hA hle
    · simpa using hdown y 0 (hy.2.resolve_left (by linarith)).1 le_rfl zero_le_one
  refine ⟨⟨fun y => ⟨_, hr y y.2⟩, (hΘ.continuous.comp
    (((((hh.comp continuous_subtype_val).sub continuous_const).max continuous_const).neg).prodMk
      continuous_subtype_val)).subtype_mk _⟩, fun y hy => ?_, ?_⟩
  · show Θ (-max (h (y : M) - t) 0) y = y
    rw [max_eq_right (by linarith), neg_zero, hΘ.map_zero]
  intro Z _ b k z₀ hz₀ hb hk
  have hc : Continuous fun p : I × Z => h (b p.2 : M) - t :=
    (hh.comp (continuous_subtype_val.comp (b.continuous.comp continuous_snd))).sub continuous_const
  have hcs : Continuous fun p : I × Z => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  refine ⟨{
    toFun := fun p => ⟨_, hdown (b p.2) p.1 (hb _) p.1.2.1 p.1.2.2⟩
    continuous_toFun := (hΘ.continuous.comp (((((continuous_const.sub hcs).mul
      (hc.max continuous_const)).add (hcs.mul hc)).neg).prodMk (continuous_subtype_val.comp
        (b.continuous.comp continuous_snd)))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by simp)
    map_one_left := fun z => Subtype.ext (by simp [hk])
    prop' := ?_ }⟩
  intro s z hz
  rw [mem_singleton_iff] at hz
  subst hz
  exact Subtype.ext (by simp [hz₀])

/-- **Van Kampen at a level.** Homomorphisms of the groups of the two closed sides that agree on
the group of the level less `γ` kill there the loops that die off `γ`. -/
theorem ker_map_compl_le_ker_comp [LocallyPathConnectedSpace M]
    (hΘ : Thin.IsBandFlow h Θ t δ) (hh : Continuous h) (hγ : γ ⊆ h ⁻¹' {t}) (hγc : IsClosed γ)
    (hA : h ⁻¹' Iic t ⊆ A) (hA' : h ⁻¹' Ici t ⊆ A') (hF : F = h ⁻¹' {t} \ γ)
    (hFc : IsPathConnected F) (hFA : F ⊆ A) (hFA' : F ⊆ A') (hFγ : F ⊆ γᶜ) (x : F)
    {G : Type*} [Group G] (ψ : FundamentalGroup A (ContinuousMap.inclusion hFA x) →* G)
    (ψ' : FundamentalGroup A' (ContinuousMap.inclusion hFA' x) →* G)
    (hagree : ψ.comp (FundamentalGroup.map (ContinuousMap.inclusion hFA) x) =
      ψ'.comp (FundamentalGroup.map (ContinuousMap.inclusion hFA') x)) :
    (FundamentalGroup.map (ContinuousMap.inclusion hFγ) x).ker ≤
      (ψ.comp (FundamentalGroup.map (ContinuousMap.inclusion hFA) x)).ker := by
  have hδ := hΘ.pos
  have : SimplyConnectedSpace (I × I) := unitInterval.simplyConnectedSpace_prod
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hxt : h (x : M) = t := (hF.subset x.2).1
  set U := lowerPart h Θ t δ γ with hU
  set V := lowerPart (fun z => -h z) (fun s => Θ (-s)) (-t) δ γ with hV
  -- the band
  have hband : ∀ y, |h y - t| < δ → Θ (-(h y - t)) y ∉ γ → y ∉ γ := fun y _ hf hy => hf (by
    rwa [show h y = t from hγ hy, sub_self, neg_zero, hΘ.map_zero])
  have hfoot : ∀ y ∈ U ∩ V, |h y - t| < δ ∧ Θ (-(h y - t)) y ∈ F := by
    rintro y ⟨⟨-, h1⟩, h2⟩
    obtain ⟨h3, h4⟩ : |h y - t| < δ ∧ Θ (-(h y - t)) y ∉ γ := by
      rcases (mem_lowerPart_neg.1 h2).2 with h2 | h2
      · exact h1.resolve_left h2.le.not_gt
      · exact h2
    exact ⟨h3, hF.symm.subset ⟨hΘ.height_foot h3.le, h4⟩⟩
  have hFUV : F ⊆ U ∩ V := fun y hy => by
    rw [hF] at hy
    have : |h y - t| < δ ∧ Θ (-(h y - t)) y ∉ γ := by
      rw [show h y = t from hy.1, sub_self, neg_zero, hΘ.map_zero, abs_zero]
      exact ⟨hδ, hy.2⟩
    exact ⟨⟨hy.2, Or.inr this⟩, mem_lowerPart_neg.2 ⟨hy.2, Or.inr this⟩⟩
  -- the component of the base point
  set C := pathComponentIn γᶜ (x : M) with hC
  have hseg : ∀ y, |h y - t| < δ → Θ (-(h y - t)) y ∉ γ → JoinedIn (U ∩ V) y x := by
    intro y hy hf
    have hmem : ∀ s : I, Θ (-((s : ℝ) * (h y - t))) y ∈ U ∩ V := fun s => by
      set w := Θ (-((s : ℝ) * (h y - t))) y with hw
      have hlt : |(1 - (s : ℝ)) * (h y - t)| < δ := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 s.2.2)]
        nlinarith [abs_nonneg (h y - t), s.2.1]
      have hhw : h w - t = (1 - (s : ℝ)) * (h y - t) := by
        rw [hw, hΘ.height _ _ hy.le (le_of_eq_of_le (congrArg abs (by ring)) hlt.le)]
        ring
      have h1 : |h w - t| < δ := hhw ▸ hlt
      have h2 : Θ (-(h w - t)) w ∉ γ := by
        rw [hhw, hw, ← hΘ.map_add]
        convert hf using 3
        ring
      exact ⟨⟨hband w h1 h2, Or.inr ⟨h1, h2⟩⟩,
        mem_lowerPart_neg.2 ⟨hband w h1 h2, Or.inr ⟨h1, h2⟩⟩⟩
    have h1 : JoinedIn (U ∩ V) y (Θ (-(h y - t)) y) :=
      ⟨⟨⟨fun s : I => Θ (-((s : ℝ) * (h y - t))) y, hΘ.continuous.comp
        (((continuous_subtype_val.mul continuous_const).neg).prodMk continuous_const)⟩,
        by simp [hΘ.map_zero], by simp⟩, hmem⟩
    exact h1.trans ((hFc.joinedIn _ (hF.symm.subset ⟨hΘ.height_foot hy.le, hf⟩) _ x.2).mono hFUV)
  have hjoin : ∀ y ∈ C, ∀ W : Set M, (W = U ∨ W = V) → y ∈ W →
      JoinedIn W y x := by
    intro y hy W hW hyW
    obtain ⟨c, hc⟩ : JoinedIn γᶜ y x := (show JoinedIn γᶜ (x : M) y from hy).symm
    -- reach the level
    obtain ⟨τ, hτ, hbefore⟩ : ∃ τ : I, h (c τ) = t ∧ ∀ s < τ, h (c s) ≠ t := by
      have hne : {s : I | h (c s) = t}.Nonempty := ⟨1, by simp [hxt]⟩
      obtain ⟨τ, hτ, hmin⟩ := (isClosed_eq (hh.comp c.continuous)
        continuous_const).isCompact.exists_isLeast hne
      exact ⟨τ, hτ, fun s hs he => (hmin he).not_gt hs⟩
    have hτF : c τ ∈ F := hF.symm.subset ⟨hτ, hc τ⟩
    rcases hW with rfl | rfl
    · rcases hyW.2 with hlt | ⟨h1, h2⟩
      · have hmem : ∀ s ∈ Icc 0 τ, c s ∈ U := fun s hs => by
          rcases hs.2.eq_or_lt with rfl | hsτ
          · exact (hFUV hτF).1
          refine ⟨hc s, Or.inl (lt_of_not_ge fun hge => ?_)⟩
          obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc (unitInterval.nonneg' (t := s))
            (hh.comp c.continuous).continuousOn
            (⟨by simpa using hlt.le, hge⟩ : t ∈ Icc (h (c 0)) (h (c s)))
          exact hbefore r (hr.2.trans_lt hsτ) hrt
        refine JoinedIn.trans ?_ ((hFc.joinedIn _ hτF _ x.2).mono fun z hz => (hFUV hz).1)
        exact ⟨(c.subpath 0 τ).cast c.source.symm rfl,
          VanKampen.subpath_mem_of_le c unitInterval.nonneg' hmem⟩
      · exact (hseg y h1 h2).mono inter_subset_left
    · rcases (mem_lowerPart_neg.1 hyW).2 with hlt | ⟨h1, h2⟩
      · have hmem : ∀ s ∈ Icc 0 τ, c s ∈ V := fun s hs => by
          rcases hs.2.eq_or_lt with rfl | hsτ
          · exact (hFUV hτF).2
          refine mem_lowerPart_neg.2 ⟨hc s, Or.inl (lt_of_not_ge fun hge => ?_)⟩
          obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc' (unitInterval.nonneg' (t := s))
            (hh.comp c.continuous).continuousOn
            (⟨hge, by simpa using hlt.le⟩ : t ∈ Icc (h (c s)) (h (c 0)))
          exact hbefore r (hr.2.trans_lt hsτ) hrt
        refine JoinedIn.trans ?_ ((hFc.joinedIn _ hτF _ x.2).mono fun z hz => (hFUV hz).2)
        exact ⟨(c.subpath 0 τ).cast c.source.symm rfl,
          VanKampen.subpath_mem_of_le c unitInterval.nonneg' hmem⟩
      · exact (hseg y h1 h2).mono inter_subset_right
  have hxC : (x : M) ∈ C := mem_pathComponentIn_self (hFγ x.2)
  -- path connected pieces of the component
  have hpc : ∀ W : Set M, (x : M) ∈ W → W ⊆ γᶜ → (∀ y ∈ C, y ∈ W → JoinedIn W y x) →
      IsPathConnected (Subtype.val ⁻¹' W : Set C) := by
    intro W hxW hWγ hj
    rw [IsEmbedding.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe]
    refine ⟨x, ⟨hxC, hxW⟩, fun {y} hy => ?_⟩
    obtain ⟨p, hp⟩ := (hj y hy.1 hy.2).symm
    refine ⟨p, fun s => ⟨?_, hp s⟩⟩
    exact (isPathConnected_range p.continuous).subset_pathComponentIn ⟨0, p.source⟩
      (range_subset_iff.2 fun r => hWγ (hp r)) (mem_range_self s)
  have hsub : ∀ y ∈ U, y ∈ γᶜ := fun y hy => hy.1
  have hUV : (Subtype.val ⁻¹' U ∪ Subtype.val ⁻¹' V : Set C) = univ := eq_univ_of_forall fun y => by
    have hy : (y : M) ∉ γ := pathComponentIn_subset y.2
    rcases lt_trichotomy (h (y : M)) t with hlt | heq | hgt
    · exact Or.inl ⟨hy, Or.inl hlt⟩
    · exact Or.inl (hFUV (hF.symm.subset ⟨heq, hy⟩)).1
    · exact Or.inr (mem_lowerPart_neg.2 ⟨hy, Or.inl hgt⟩)
  -- the two retractions
  obtain ⟨r, hr, hrh⟩ := exists_lowerPart_retraction (γ := γ) hΘ hh hA
  obtain ⟨r', hr', hrh'⟩ := exists_lowerPart_retraction (γ := γ) (A := A') hΘ.neg hh.neg
    (fun y hy => hA' (mem_preimage.2 (mem_Ici.2 (neg_le_neg_iff.1 (mem_Iic.1 (mem_preimage.1 hy))))))
  let iU : C(↥(Subtype.val ⁻¹' U : Set C), ↥U) :=
    ⟨fun z => ⟨z.1.1, z.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let iV : C(↥(Subtype.val ⁻¹' V : Set C), ↥V) :=
    ⟨fun z => ⟨z.1.1, z.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  set x₀ : C := ⟨x, hxC⟩
  have hxU : x₀ ∈ (Subtype.val ⁻¹' U : Set C) := (hFUV x.2).1
  have hxV : x₀ ∈ (Subtype.val ⁻¹' V : Set C) := (hFUV x.2).2
  have hrx : (r.comp iU) ⟨x₀, hxU⟩ = ContinuousMap.inclusion hFA x :=
    Subtype.ext (hr _ hxt.le)
  have hrx' : (r'.comp iV) ⟨x₀, hxV⟩ = ContinuousMap.inclusion hFA' x :=
    Subtype.ext (hr' _ (neg_le_neg hxt.ge))
  let f := ψ.comp (FundamentalGroup.mapOfEq (r.comp iU) hrx)
  let g := ψ'.comp (FundamentalGroup.mapOfEq (r'.comp iV) hrx')
  have hfg : ∀ c : FundamentalGroup ↥(Subtype.val ⁻¹' U ∩ Subtype.val ⁻¹' V : Set C)
      ⟨x₀, hxU, hxV⟩,
      f (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ c) =
        g (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) _ c) := by
    intro c
    let foot : C(↥(Subtype.val ⁻¹' U ∩ Subtype.val ⁻¹' V : Set C), ↥F) :=
      ⟨fun z => ⟨_, (hfoot z.1.1 ⟨z.2.1, z.2.2⟩).2⟩, (hΘ.continuous.comp
        ((((hh.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
          continuous_const).neg).prodMk
          (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩
    have hfx : foot ⟨x₀, hxU, hxV⟩ = x :=
      Subtype.ext (by simp [foot, x₀, hxt, hΘ.map_zero])
    have h1 := hrh (iU.comp (ContinuousMap.inclusion inter_subset_left))
      ((ContinuousMap.inclusion hFA).comp foot) ⟨x₀, hxU, hxV⟩ hxt
      (fun z => (hfoot z.1.1 ⟨z.2.1, z.2.2⟩).1) fun z => rfl
    have h2 := hrh' (iV.comp (ContinuousMap.inclusion inter_subset_right))
      ((ContinuousMap.inclusion hFA').comp foot) ⟨x₀, hxU, hxV⟩ (neg_inj.2 hxt)
      (fun z => by
        rw [neg_sub_neg, abs_sub_comm]
        exact (hfoot z.1.1 ⟨z.2.1, z.2.2⟩).1)
      fun z => by
        show Θ (-(h z.1.1 - t)) z.1.1 = Θ (- -(-h z.1.1 - -t)) z.1.1
        rw [neg_neg, neg_sub_neg, neg_sub]
    have hkA : ((ContinuousMap.inclusion hFA).comp foot) ⟨x₀, hxU, hxV⟩ =
        ContinuousMap.inclusion hFA x := congrArg (ContinuousMap.inclusion hFA) hfx
    have hkA' : ((ContinuousMap.inclusion hFA').comp foot) ⟨x₀, hxU, hxV⟩ =
        ContinuousMap.inclusion hFA' x := congrArg (ContinuousMap.inclusion hFA') hfx
    have eA : FundamentalGroup.mapOfEq (r.comp iU) hrx
          (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) _ c) =
        FundamentalGroup.map (ContinuousMap.inclusion hFA) x
          (FundamentalGroup.mapOfEq foot hfx c) :=
      (congrArg (fun w => FundamentalGroup.mapOfEq (r.comp iU) hrx w)
        (FundamentalGroup.mapOfEq_rfl_apply _ c).symm).trans
        (((MonoidHom.comp_apply _ _ c).symm.trans (DFunLike.congr_fun
          (FundamentalGroup.mapOfEq_comp (x := (⟨x₀, hxU, hxV⟩ :
              ↥(Subtype.val ⁻¹' U ∩ Subtype.val ⁻¹' V : Set C)))
            (ContinuousMap.inclusion inter_subset_left) (r.comp iU) rfl hrx hrx) c)).trans
        ((DFunLike.congr_fun (FundamentalGroup.mapOfEq_eq_of_homotopicRel h1 hrx hkA) c).trans
        ((DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp foot (ContinuousMap.inclusion hFA)
          hfx rfl hkA) c).symm.trans ((MonoidHom.comp_apply _ _ c).trans
            (FundamentalGroup.mapOfEq_rfl_apply _ _)))))
    have eA' : FundamentalGroup.mapOfEq (r'.comp iV) hrx'
          (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) _ c) =
        FundamentalGroup.map (ContinuousMap.inclusion hFA') x
          (FundamentalGroup.mapOfEq foot hfx c) :=
      (congrArg (fun w => FundamentalGroup.mapOfEq (r'.comp iV) hrx' w)
        (FundamentalGroup.mapOfEq_rfl_apply _ c).symm).trans
        (((MonoidHom.comp_apply _ _ c).symm.trans (DFunLike.congr_fun
          (FundamentalGroup.mapOfEq_comp (x := (⟨x₀, hxU, hxV⟩ :
              ↥(Subtype.val ⁻¹' U ∩ Subtype.val ⁻¹' V : Set C)))
            (ContinuousMap.inclusion inter_subset_right) (r'.comp iV) rfl hrx' hrx') c)).trans
        ((DFunLike.congr_fun (FundamentalGroup.mapOfEq_eq_of_homotopicRel h2 hrx' hkA') c).trans
        ((DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp foot (ContinuousMap.inclusion hFA')
          hfx rfl hkA') c).symm.trans ((MonoidHom.comp_apply _ _ c).trans
            (FundamentalGroup.mapOfEq_rfl_apply _ _)))))
    exact (congrArg ψ eA).trans ((DFunLike.congr_fun hagree _).trans (congrArg ψ' eA').symm)
  have : LocallyPathConnectedSpace C :=
    (hγc.isOpen_compl.pathComponentIn _).locallyPathConnectedSpace
  obtain ⟨Ψ, ⟨hΨ, -⟩, -⟩ := FundamentalGroup.existsUnique_monoidHom_of_isOpen_union
    (X := C) (x₀ := x₀) (U := Subtype.val ⁻¹' U) (V := Subtype.val ⁻¹' V)
    ((isOpen_lowerPart hΘ hh hγc).preimage continuous_subtype_val)
    ((isOpen_lowerPart hΘ.neg hh.neg hγc).preimage continuous_subtype_val) hUV
    (hpc U (hFUV x.2).1 hsub fun y hy hyU => hjoin y hy U (Or.inl rfl) hyU)
    (hpc V (hFUV x.2).2 (fun y hy => hy.1) fun y hy hyV => hjoin y hy V (Or.inr rfl) hyV)
    (hpc (U ∩ V) (hFUV x.2) (fun y hy => hy.1.1) fun y _ hy => by
      obtain ⟨hy1, hy2⟩ := hfoot y hy
      exact hseg y hy1 (hF.subset hy2).2)
    hxU hxV f g hfg
  intro c hc
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  let jU : C(↥F, ↥(Subtype.val ⁻¹' U : Set C)) :=
    ⟨fun z => ⟨⟨z, (isPathConnected_iff.1 hFc).2 x x.2 z z.2 |>.mono hFγ⟩, (hFUV z.2).1⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let jC : C(↥F, ↥C) := (⟨Subtype.val, continuous_subtype_val⟩ : C(_, ↥C)).comp jU
  have hjU : (r.comp iU).comp jU = ContinuousMap.inclusion hFA :=
    ContinuousMap.ext fun z => Subtype.ext (hr _ (hF.subset z.2).1.le)
  have hdie : FundamentalGroup.map jC x (Path.Homotopic.Quotient.mk p) = 1 := by
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1
      (hc : Path.Homotopic.Quotient.mk (p.map (ContinuousMap.inclusion hFγ).continuous) =
        Path.Homotopic.Quotient.mk (Path.refl _))
    have hmem : ∀ st, (H st : M) ∈ C := fun st =>
      (isPathConnected_range
        (continuous_subtype_val.comp H.continuous)).subset_pathComponentIn
        ⟨(0, 0), by simp; rfl⟩ (range_subset_iff.2 fun r => (H r).2) (mem_range_self st)
    exact Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun st => ⟨(H st : M), hmem st⟩
      continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
      map_zero_left := fun u => Subtype.ext
        (congrArg Subtype.val (H.apply_zero u) :)
      map_one_left := fun u => Subtype.ext (congrArg Subtype.val (H.apply_one u) :)
      prop' := fun s u hu => Subtype.ext (congrArg Subtype.val (H.eq_fst s hu) :) }⟩
  have key : ψ (FundamentalGroup.map (ContinuousMap.inclusion hFA) x
      (Path.Homotopic.Quotient.mk p)) = Ψ (FundamentalGroup.map jC x
        (Path.Homotopic.Quotient.mk p)) := by
    have e := DFunLike.congr_fun hΨ (FundamentalGroup.mapOfEq jU
      (rfl : jU x = ⟨x₀, hxU⟩) (Path.Homotopic.Quotient.mk p))
    rw [MonoidHom.comp_apply] at e
    simp only [f, MonoidHom.comp_apply] at e
    rw [← MonoidHom.comp_apply (FundamentalGroup.mapOfEq (r.comp iU) hrx),
      FundamentalGroup.mapOfEq_comp jU (r.comp iU) rfl hrx hrx] at e
    rw [← FundamentalGroup.mapOfEq_rfl_apply (ContinuousMap.inclusion hFA),
      ← FundamentalGroup.mapOfEq_eq_of_homotopicRel (f := (r.comp iU).comp jU)
        (hjU ▸ ⟨ContinuousMap.HomotopyRel.refl _ _⟩) hrx rfl]
    refine e.symm.trans (congrArg Ψ ?_)
    exact (FundamentalGroup.mapOfEq_rfl_apply _ _).symm.trans ((DFunLike.congr_fun
      (FundamentalGroup.mapOfEq_comp jU (⟨Subtype.val, continuous_subtype_val⟩ : C(_, ↥C))
        rfl rfl rfl) (Path.Homotopic.Quotient.mk p)).trans
          (FundamentalGroup.mapOfEq_rfl_apply jC (Path.Homotopic.Quotient.mk p)))
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, key, hdie, map_one]

end Manifold3.SeifertIsotopy

end
