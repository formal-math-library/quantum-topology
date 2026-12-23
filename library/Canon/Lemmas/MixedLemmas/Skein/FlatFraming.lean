/-
Flat framings of the systems of curves with straight ends of a surface.
-/
import Canon.Lemmas.Analysis.EndInverse
import Canon.Lemmas.Skein.Relative.GermTube
import Canon.Lemmas.Skein.Relative.SmoothingZone
import Canon.Lemmas.Skein.Relative.TaperCollar
import Canon.Lemmas.MixedLemmas.Skein.ArcBand
import Canon.Lemmas.MixedLemmas.Skein.StraightMulticurve

/-!
# Flat framings of curves with straight ends

A compact system of disjoint curves of a surface whose ends are the axes of half-plane charts is
the core of a framed link inside the surface: the framing is the thin band about the curves in the
surface itself, and near the ends it is the standard strip of the charts.

## Main results

* `IsStraightSystem.exists_isCollared`: the flat bands, with the standard collars at the ends.
* `IsStraightSystem.exists_isRelFramingOf`: the flat framing, with the standard framed ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein Skein.KRel Skein.SurfaceDiagram Skein.RelFibred
open FurtherTheory.ColouredRelExists

noncomputable section

namespace MixedLemmas.Skein

universe u

variable {F : Type u} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {k : ℕ} {C : Set F}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ}

/-- **The flat bands of a system of curves with straight ends.**  They are collars of the charts
near their ends. -/
theorem IsStraightSystem.exists_isCollared (h : IsStraightSystem C χ δ)
    (hwide : ∀ i x y, 0 ≤ x → x ≤ δ → |y| ≤ 1 → halfPoint x y ∈ (χ i).target ∧
      ((χ i).symm (halfPoint x y) ∈ C → y = 0))
    (hor : ∀ i, ∀ x ∈ (χ i).source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (χ i) x) :
    ∃ (ε : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F),
      IsRelLinkParam (𝓡∂ 2) univ (fun i t => (χ i).symm (halfPoint 0 t)) b a ∧
      IsCollared id χ ε a ∧ C = relCoreSet b a := by
  obtain ⟨n, m, ℓ, γ, τ, η, hP⟩ := h.exists_param
  have hη := hP.pos
  -- both ends of the arcs
  let dep : Bool → ℝ → ℝ := fun b s => if b then 1 - s else s
  have hside : ∀ x : Fin m × Bool, ∃ c > 0, c * η ≤ δ ∧ ∀ s ∈ Icc (0 : ℝ) η,
      γ x.1 (dep x.2 s) = (χ (τ x)).symm (halfPoint (c * s) 0) := by
    rintro ⟨j, _ | _⟩
    exacts [hP.start j, hP.stop j]
  choose c hc hcη hside using hside
  have hdd : ∀ b s, dep b (dep b s) = s := by
    rintro (_ | _) s <;> simp [dep]
  let a₀ : Fin m × Bool → ℝ := fun x => if x.2 then c x else 0
  let a₁ : Fin m × Bool → ℝ := fun x => if x.2 then -c x else c x
  let ν : Fin m × Bool → ℝ := fun x => if x.2 then 1 else -1
  have ha : ∀ x s, a₀ x + a₁ x * s = c x * dep x.2 s := by
    rintro ⟨j, _ | _⟩ s
    · simp [a₀, a₁, dep]
    · simp [a₀, a₁, dep]; ring
  have ha1 : ∀ x, a₁ x ≠ 0 := by
    rintro ⟨j, _ | _⟩ <;> simp [a₁, (hc _).ne']
  have hν : ∀ x, |ν x| = 1 := by
    rintro ⟨j, _ | _⟩ <;> simp [ν]
  have hν0 : ∀ x, ν x ≠ 0 := fun x => abs_ne_zero.1 (by rw [hν]; exact one_ne_zero)
  have hsign : ∀ x, a₁ x * ν x < 0 := by
    rintro ⟨j, _ | _⟩ <;> simp [a₁, ν, hc _]
  -- points of the surface
  have hℓC : ∀ i s, ℓ i s ∈ C := fun i s => by
    rw [hP.cover]
    exact Or.inl (mem_iUnion.2 ⟨i, mem_range_self _⟩)
  have hγC : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, γ j s ∈ C := fun j s hs => by
    rw [hP.cover]
    exact Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hs⟩)
  have hend : ∀ i, ∃ x : Fin m × Bool, τ x = i ∧
      (χ i).symm (halfPoint 0 0) = γ x.1 (dep x.2 0) := by
    intro i
    obtain ⟨x, rfl⟩ := hP.bijective.2 i
    exact ⟨x, rfl, by rw [hside x 0 ⟨le_rfl, hη.le⟩, mul_zero]⟩
  have hdep01 : ∀ b, dep b 0 ∈ Icc (0 : ℝ) 1 := by rintro (_ | _) <;> simp [dep]
  have hℓint : ∀ i s, (𝓡∂ 2).IsInteriorPoint (ℓ i s) := fun i s =>
    isInteriorPoint_of_isArcAt (h.arc _ (hℓC i s) fun p => by
      obtain ⟨x, -, hx⟩ := hend p
      rw [hx]
      exact hP.loop_ne_arc i x.1 s _ (hdep01 _))
  have hγint : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ j s) := fun j s hs =>
    isInteriorPoint_of_isArcAt (h.arc _ (hγC j s (Ioo_subset_Icc_self hs)) fun p => by
      obtain ⟨⟨j', b⟩, -, hx⟩ := hend p
      rw [hx]
      intro he
      have h1 := (hP.arc_injective j j' s (Ioo_subset_Icc_self hs) _ (hdep01 _) he).2
      cases b <;> simp [dep] at h1 <;> linarith [hs.1, hs.2])
  choose β hβ hβper hβ0 hβinj using fun i => exists_closedBand o (hP.contMDiff_loop i)
    (hP.periodic i) (hP.loop_regular i) (hℓint i)
  -- the straight bands at the ends
  let E : Fin m × Bool → ℝ × ℝ → F := fun x => endBand (χ (τ x)) (a₀ x) (a₁ x) (ν x)
  have hEeq : ∀ x q, E x q = (χ (τ x)).symm (halfPoint (c x * dep x.2 q.1) (ν x * q.2)) :=
    fun x q => by simp only [E, endBand, ha]
  have hνq : ∀ x (q : ℝ × ℝ), q.2 ∈ Icc (-1 : ℝ) 1 → |ν x * q.2| ≤ 1 := fun x q hq => by
    rw [abs_mul, hν, one_mul]
    exact abs_le.2 hq
  have hE : ∀ x (q : ℝ × ℝ), dep x.2 q.1 ∈ Icc (0 : ℝ) η → q.2 ∈ Icc (-1 : ℝ) 1 →
      0 ≤ c x * dep x.2 q.1 ∧ halfPoint (c x * dep x.2 q.1) (ν x * q.2) ∈ (χ (τ x)).target ∧
      (E x q ∈ C → q.2 = 0) := fun x q h1 h2 => by
    have h3 := hwide (τ x) (c x * dep x.2 q.1) (ν x * q.2) (mul_nonneg (hc x).le h1.1)
      ((mul_le_mul_of_nonneg_left h1.2 (hc x).le).trans (hcη x)) (hνq x q h2)
    exact ⟨mul_nonneg (hc x).le h1.1, h3.1, fun h4 =>
      (mul_eq_zero.1 (h3.2 (hEeq x q ▸ h4))).resolve_left (hν0 x)⟩
  have hEint : ∀ x (q : ℝ × ℝ), dep x.2 q.1 ∈ Icc (0 : ℝ) η → q.2 ∈ Icc (-1 : ℝ) 1 →
      ((𝓡∂ 2).IsInteriorPoint (E x q) ↔ 0 < dep x.2 q.1) := fun x q h1 h2 => by
    obtain ⟨h3, h4, -⟩ := hE x q h1 h2
    rw [hEeq, isInteriorPoint_symm_halfPoint_iff h3 h4]
    exact mul_pos_iff_of_pos_left (hc x)
  -- the rectangles
  have hband : ∀ j, ∃ (α : ℝ × ℝ → F) (δ : ℝ), 0 < δ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ α bandRect ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, α (s, 0) = γ j s ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) α bandRect ((s, 0) : ℝ × ℝ))) ∧
      ∀ q ∈ bandRect, (q.1 ≤ δ → α q = E (j, false) q) ∧ (1 - δ ≤ q.1 → α q = E (j, true) q) := by
    intro i
    obtain ⟨G, _, _, _, _, j, hsrc, htgt, hj, hj', ho⟩ :=
      exists_planarInterior ⟨_, hγint i (1 / 2) (by norm_num)⟩
    obtain ⟨o', ho'⟩ := ho o
    have hd : ∀ s ∈ Icc (1 - η) 1, 1 - s ∈ Icc (0 : ℝ) η := fun s hs =>
      ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
    have hsm : ∀ x (S : Set ℝ), (∀ s ∈ S, dep x.2 s ∈ Icc (0 : ℝ) η) →
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (E x) (S ×ˢ Icc (-1) 1) := fun x S hS =>
      contMDiffOn_endBand (h.isSmoothChart _) fun q hq => by
        rw [ha]
        exact ⟨(hE x q (hS _ hq.1) hq.2).1, (hE x q (hS _ hq.1) hq.2).2.1⟩
    have hf : ∀ b (J : Set ℝ), (∀ s ∈ J, dep b s ∈ Ioc (0 : ℝ) η) →
        IsField o' (j ∘ γ i) (j ∘ E (i, b)) J := fun b J hJ =>
      isField_endBand hsrc hj hj' ho' (h.isSmoothChart _) (hor _) (hsign (i, b)) fun s hs => by
        have h1 := hJ s hs
        have h2 := (hE (i, b) (s, 0) ⟨h1.1.le, h1.2⟩ (by norm_num)).2.1
        have h3 := hside (i, b) (dep b s) ⟨h1.1.le, h1.2⟩
        rw [mul_zero] at h2
        rw [ha]
        refine ⟨mul_pos (hc _) h1.1, h2, congrArg j ?_⟩
        rw [← h3, hdd]
    exact exists_properBand (o' := o') htgt hj hj' (hP.contMDiffOn_arc i) (hP.arc_regular i)
      (fun s hs => hsrc ▸ hγint i s hs) hη (hsm (i, false) _ fun s hs => hs) (hsm (i, true) _ hd)
      (fun q hq => hsrc ▸ (hEint (i, false) q ⟨hq.1.1.le, hq.1.2⟩ hq.2).2 hq.1.1)
      (fun q hq => hsrc ▸ (hEint (i, true) q (hd _ (Ico_subset_Icc_self hq.1)) hq.2).2
        (sub_pos.2 hq.1.2)) (hf false _ fun s hs => ⟨hs.1, hs.2.le⟩)
      (hf true _ fun s hs => ⟨sub_pos.2 hs.2, (hd s (Ioo_subset_Icc_self hs)).2⟩)
  choose α δ₀ hδ₀ hα hαcore hαend using hband
  obtain ⟨d, ⟨hdδ, hdη, hd2⟩, hd⟩ : ∃ d : ℝ, ((∀ j, d < δ₀ j) ∧ d < η ∧ d < 1 / 2) ∧ 0 < d := by
    have h1 : ∀ c : ℝ, 0 < c → ∀ᶠ d in 𝓝[>] (0 : ℝ), d < c := fun c hc =>
      nhdsWithin_le_nhds (Iio_mem_nhds hc)
    exact (((eventually_all.2 fun j => h1 _ (hδ₀ j)).and
      ((h1 _ hη).and (h1 _ one_half_pos))).and self_mem_nhdsWithin).exists
  have hcol : ∀ x, ∀ q ∈ bandRect, dep x.2 q.1 < δ₀ x.1 → α x.1 q = E x q := by
    rintro ⟨j, _ | _⟩ q hq hs
    · exact (hαend j q hq).1 (le_of_lt hs)
    · exact (hαend j q hq).2 (by linarith [show 1 - q.1 < δ₀ j from hs])
  have hdep : ∀ b, ∀ q ∈ bandRect, 0 ≤ dep b q.1 := by
    rintro (_ | _) q hq
    exacts [hq.1.1, sub_nonneg.2 hq.1.2]
  have hcold : ∀ x, ∀ q ∈ bandRect, dep x.2 q.1 ≤ d →
      α x.1 q = E x q ∧ dep x.2 q.1 ∈ Icc (0 : ℝ) η := fun x q hq hs =>
    ⟨hcol x q hq (hs.trans_lt (hdδ _)), hdep _ q hq, hs.trans hdη.le⟩
  have hcore : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, α j (s, 0) = γ j s := fun j s hs => by
    have key : ∀ b, dep b s = 0 → α j (s, 0) = γ j s := fun b hb => by
      have h1 : ((s, 0) : ℝ × ℝ) ∈ bandRect := ⟨hs, by norm_num⟩
      rw [(hcold (j, b) _ h1 (hb.le.trans hd.le)).1, hEeq]
      have h2 := hside (j, b) 0 ⟨le_rfl, hη.le⟩
      have h3 : dep b 0 = s := by rw [← hb, hdd]
      simp only [h3, mul_zero] at h2
      simp only [hb, mul_zero, h2]
    rcases hs.1.eq_or_lt with h1 | h1
    · exact key false h1.symm
    rcases hs.2.eq_or_lt with h2 | h2
    · exact key true (sub_eq_zero.2 h2.symm)
    exact (hαcore j s ⟨h1, h2⟩).1
  have hcases : ∀ q ∈ rectNear d 0, q.2 = 0 ∨ ∃ b, dep b q.1 ≤ d := by
    rintro q ⟨-, h | h | h⟩
    · exact Or.inl (abs_nonpos_iff.1 h)
    · exact Or.inr ⟨false, h⟩
    · exact Or.inr ⟨true, by show 1 - q.1 ≤ d; linarith⟩
  have hcoreq : ∀ j, ∀ q ∈ bandRect, q.2 = 0 → α j q = γ j q.1 := fun j q hq h => by
    rw [← hcore j q.1 hq.1, show q = (q.1, 0) from Prod.ext rfl h]
  have hcolC : ∀ x : Fin m × Bool, ∀ q ∈ bandRect, dep x.2 q.1 ≤ d → α x.1 q ∈ C → q.2 = 0 :=
    fun x q hq hs hqC => by
      obtain ⟨h1, h2⟩ := hcold x q hq hs
      exact (hE x q h2 hq.2).2.2 (h1 ▸ hqC)
  -- near the centre lines and the ends
  have hsame : ∀ j j', ∀ q ∈ rectNear d 0, ∀ q' ∈ rectNear d 0, α j q = α j' q' →
      q.2 = 0 → j = j' ∧ q = q' := by
    intro j j' q hq q' hq' he h0
    have hC' : α j' q' ∈ C := he ▸ hcoreq j q hq.1 h0 ▸ hγC j _ hq.1.1
    have h0' : q'.2 = 0 := (hcases q' hq').elim id fun ⟨bb, hb⟩ =>
      hcolC (j', bb) q' hq'.1 hb hC'
    rw [hcoreq j q hq.1 h0, hcoreq j' q' hq'.1 h0'] at he
    obtain ⟨h1, h2⟩ := hP.arc_injective j j' _ hq.1.1 _ hq'.1.1 he
    exact ⟨h1, Prod.ext h2 (h0.trans h0'.symm)⟩
  have hinj : ∀ j j', ∀ q ∈ rectNear d 0, ∀ q' ∈ rectNear d 0, α j q = α j' q' →
      j = j' ∧ q = q' := by
    intro j j' q hq q' hq' he
    rcases hcases q hq with h0 | ⟨b, hb⟩
    · exact hsame j j' q hq q' hq' he h0
    rcases hcases q' hq' with h0 | ⟨b', hb'⟩
    · exact (hsame j' j q' hq' q hq he.symm h0).imp Eq.symm Eq.symm
    obtain ⟨h1, h2⟩ := hcold (j, b) q hq.1 hb
    obtain ⟨h1', h2'⟩ := hcold (j', b') q' hq'.1 hb'
    obtain ⟨h3, h4, -⟩ := hE (j, b) q h2 hq.1.2
    obtain ⟨h3', h4', -⟩ := hE (j', b') q' h2' hq'.1.2
    rw [show α j q = E (j, b) q from h1, show α j' q' = E (j', b') q' from h1', hEeq, hEeq] at he
    have hτ : τ (j, b) = τ (j', b') := by
      by_contra hne
      exact Set.disjoint_left.1 (h.disjoint hne) ((χ _).map_target h4)
        (he ▸ (χ _).map_target h4')
    have hx := hP.bijective.1 hτ
    rw [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨h5, h6⟩ := halfPoint_injOn h3 h3' ((χ _).symm.injOn h4 h4' he)
    have h7 := mul_left_cancel₀ (hc (j, b)).ne' h5
    refine ⟨rfl, Prod.ext ?_ (mul_left_cancel₀ (hν0 (j, b)) h6)⟩
    rw [← hdd b q.1, ← hdd b q'.1]
    exact congrArg (dep b) h7
  have hmid : ∀ q ∈ rectNear d 0, (¬ ∃ b, dep b q.1 ≤ d) → q.2 = 0 ∧ q.1 ∈ Ioo (0 : ℝ) 1 :=
    fun q hq hn => by
      refine ⟨(hcases q hq).resolve_right hn, ?_, ?_⟩
      · by_contra h1
        exact hn ⟨false, (not_lt.1 h1).trans hd.le⟩
      · by_contra h1
        exact hn ⟨true, (sub_nonpos.2 (not_lt.1 h1)).trans hd.le⟩
  have himm : ∀ j, ∀ q ∈ rectNear d 0,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (α j) bandRect q) := by
    intro j q hq
    by_cases hb : ∃ b, dep b q.1 ≤ d
    · obtain ⟨b, hb⟩ := hb
      have hc : Continuous fun p : ℝ × ℝ => dep b p.1 := by
        cases b
        exacts [continuous_fst, continuous_const.sub continuous_fst]
      refine injective_mfderivWithin_endBand (h.isSmoothChart (τ (j, b))) (ha1 (j, b))
        (hν0 (j, b)) (a₀ := a₀ (j, b)) hq.1
        (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) q hq.1)
        ((hα j q hq.1).mdifferentiableWithinAt (by simp)) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt hc
        continuous_const).mem_nhds (show dep b q.1 < min (δ₀ j) η from
          hb.trans_lt (lt_min (hdδ j) hdη)))] with p hp hp'
      have h1 : dep b p.1 < min (δ₀ j) η := hp'
      have h2 := hE (j, b) p ⟨hdep b p hp, (h1.trans_le (min_le_right _ _)).le⟩ hp.2
      rw [ha]
      exact ⟨h2.1, h2.2.1, hcol (j, b) p hp (h1.trans_le (min_le_left _ _))⟩
    · obtain ⟨h0, h1⟩ := hmid q hq hb
      rw [show q = (q.1, 0) from Prod.ext rfl h0]
      exact (hαcore j q.1 h1).2
  have hbd : ∀ j, ∀ q ∈ rectNear d 0,
      ((𝓡∂ 2).IsBoundaryPoint (α j q) ↔ q.1 = 0 ∨ q.1 = 1) := by
    intro j q hq
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    by_cases hb : ∃ b, dep b q.1 ≤ d
    · obtain ⟨b, hb⟩ := hb
      obtain ⟨h1, h2⟩ := hcold (j, b) q hq.1 hb
      rw [show α j q = E (j, b) q from h1, hEint (j, b) q h2 hq.1.2, not_lt]
      have h3 := h2.1
      cases b <;> simp only [dep, Bool.false_eq_true, if_false, if_true] at hb h3 ⊢
      · exact ⟨fun h4 => .inl (le_antisymm h4 h3), fun h4 => h4.elim le_of_eq fun h5 => by linarith⟩
      · exact ⟨fun h4 => .inr (by linarith), fun h4 => h4.elim (fun h5 => by linarith) fun h5 => by
          linarith⟩
    · obtain ⟨h0, h1⟩ := hmid q hq hb
      rw [hcoreq j q hq.1 h0]
      exact iff_of_false (not_not.2 (hγint j _ h1)) (not_or.2 ⟨h1.1.ne', h1.2.ne⟩)
  -- the germ
  have hrb : regionBoundary (𝓡∂ 2) (univ : Set F) = (𝓡∂ 2).boundary F := by
    simp [regionBoundary]
  have hgerm : IsRelLinkParamOn (𝓡∂ 2) univ (fun i t => (χ i).symm (halfPoint 0 t)) d 0 β α := by
    refine ⟨hβ, hβper, fun i s t ht => ?_, fun i i' s t s' t' ht ht' he => ?_, fun i s t ht => ?_,
      hα, himm, hinj, fun i j s t ht q hq he => ?_, fun j q hq => ⟨mem_univ _, ?_⟩, fun j => ?_,
      fun i => ?_⟩
    · obtain rfl := abs_nonpos_iff.1 ht
      exact hβinj i s
    · obtain rfl := abs_nonpos_iff.1 ht
      obtain rfl := abs_nonpos_iff.1 ht'
      rw [hβ0, hβ0] at he
      obtain ⟨hii, z, hz⟩ := hP.loop_injective i i' s s' he
      exact ⟨hii, rfl, -z, by push_cast; linarith⟩
    · obtain rfl := abs_nonpos_iff.1 ht
      rw [interior_univ, hβ0]
      exact ⟨mem_univ _, hℓint i s⟩
    · obtain rfl := abs_nonpos_iff.1 ht
      rw [hβ0] at he
      have h0 : q.2 = 0 := (hcases q hq).elim id fun ⟨b, hb⟩ =>
        hcolC (j, b) q hq.1 hb (he ▸ hℓC i s)
      rw [hcoreq j q hq.1 h0] at he
      exact hP.loop_ne_arc i j s _ hq.1.1 he
    · rw [hrb]
      exact hbd j q hq
    · refine ⟨τ (j, false), τ (j, true), fun t ht => ⟨?_, ?_⟩⟩
      · rw [show α j (0, t) = E (j, false) (0, t) from
          (hcold (j, false) (0, t) ⟨by norm_num, ht⟩ (by simpa [dep] using hd.le)).1, hEeq]
        simp [dep, ν]
      · rw [show α j (1, t) = E (j, true) (1, t) from
          (hcold (j, true) (1, t) ⟨by norm_num, ht⟩ (by simpa [dep] using hd.le)).1, hEeq]
        simp [dep, ν]
    · obtain ⟨⟨j, b⟩, -, hx⟩ := hend i
      refine ⟨j, ?_⟩
      rw [hcore j 0 (by norm_num), hcore j 1 (by norm_num), hx]
      cases b
      exacts [.inl (by simp [dep]), .inr (by simp [dep])]
  -- thin the bands
  obtain ⟨w₀, hw₀, hon⟩ := exists_pos_forall_isRelLinkParamOn (b := fun _ => β) (a := fun _ => α)
    (fun i => (hβ i).comp contDiff_snd.contMDiff)
    (fun j => (hα j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) hd fun _ _ => hgerm
  have hw : 0 < min w₀ 1 := lt_min hw₀ one_pos
  obtain ⟨w, ht, hwe, hwm⟩ := exists_isTaper_collar hw (min_le_right _ _) hw (min_le_right _ _)
    (half_pos hd) (half_lt_self hd)
  have hlink := (hon 0 (left_mem_Icc.2 zero_le_one)).isRelLinkParam_narrow ht (min_le_left _ _)
    fun σ _ h1 h2 => by
      rw [hwm σ h1.le h2.le]
      exact min_le_left _ _
  -- run through the ends at unit speed
  have hθ : ∀ j, ∃ (θ : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      θ 0 = 0 ∧ θ 1 = 1 ∧ ∀ σ ∈ Icc 0 ε, θ σ ∈ Icc 0 (d / 2) ∧ c (j, false) * θ σ = σ ∧
        1 - θ (1 - σ) ∈ Icc 0 (d / 2) ∧ c (j, true) * (1 - θ (1 - σ)) = σ := fun j => by
    have h1 : ∀ x, deriv (fun s => c x * s) 0 ≠ 0 := fun x => by
      simpa using (hc x).ne'
    exact MonotoneInterpolation.exists_contDiff_deriv_pos_rightInverse_ends (half_pos hd)
      (contDiff_const.mul contDiff_id) (contDiff_const.mul contDiff_id) (mul_zero _) (mul_zero _)
      (fun σ hσ => mul_nonneg (hc _).le hσ.1) (fun σ hσ => mul_nonneg (hc _).le hσ.1) (h1 _) (h1 _)
  choose θ ε hε hθ hθd hθ0 hθ1 hθinv using hθ
  have hbij : ∀ j, BijOn (θ j) (Icc 0 1) (Icc 0 1) := fun j =>
    MonotoneInterpolation.bijOn_Icc_of_deriv_pos (hθ j) (hθd j) (hθ0 j) (hθ1 j)
  obtain ⟨ε₀, ⟨hε₀, hε₀2⟩, hε₀0⟩ : ∃ ε₀ : ℝ, ((∀ j, ε₀ ≤ ε j) ∧ ε₀ < 1 / 2) ∧ 0 < ε₀ := by
    have h1 : ∀ c : ℝ, 0 < c → ∀ᶠ d in 𝓝[>] (0 : ℝ), d < c := fun c hc =>
      nhdsWithin_le_nhds (Iio_mem_nhds hc)
    exact (((eventually_all.2 fun j => (h1 _ (hε j)).mono fun _ => le_of_lt).and
      (h1 _ one_half_pos)).and self_mem_nhdsWithin).exists
  refine ⟨ε₀, n, m, _, _, hlink.comp_lengthwise hθ hθd hθ0 hθ1, ⟨hε₀0, hε₀2, fun j =>
    ⟨τ (j, false), τ (j, true), fun σ hσ t ht' => ?_⟩⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hθinv j σ ⟨hσ.1, hσ.2.trans (hε₀ j)⟩
    have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, by linarith [hσ.2]⟩
    have hσ1' : 1 - σ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hσ1.2, by linarith [hσ.1]⟩
    have h5 := (hcold (j, false) (θ j σ, t) ⟨(hbij j).mapsTo hσ1, ht'⟩
      (show θ j σ ≤ d by linarith [h1.2])).1
    have h6 := (hcold (j, true) (θ j (1 - σ), t) ⟨(hbij j).mapsTo hσ1', ht'⟩
      (show 1 - θ j (1 - σ) ≤ d by linarith [h3.2])).1
    rw [hEeq] at h5 h6
    simp only [dep, ν, Bool.false_eq_true, if_false, if_true, h2, h4, one_mul, neg_mul] at h5 h6
    simp only [narrowArc_apply, hwe _ (.inl h1.2), hwe _ (.inr (sub_le_comm.1 h3.2)), one_mul]
    exact ⟨h5, h6⟩
  ext z
  simp only [relCoreSet, mem_ofPred_eq, thinBand_apply, narrowArc_apply, mul_zero, hβ0, hP.cover,
    mem_union, mem_iUnion, mem_range, mem_image]
  refine or_congr_right (exists_congr fun j => ⟨?_, ?_⟩)
  · rintro ⟨_, hs, rfl⟩
    obtain ⟨s, hs', rfl⟩ := (hbij j).surjOn hs
    exact ⟨s, hs'.1, hs'.2, hcore j _ hs⟩
  · rintro ⟨s, h1, h2, rfl⟩
    exact ⟨_, (hbij j).mapsTo ⟨h1, h2⟩, (hcore j _ ((hbij j).mapsTo ⟨h1, h2⟩)).symm⟩

/-- **The flat framing of a system of curves with straight ends.** -/
theorem IsStraightSystem.exists_isRelFramingOf (h : IsStraightSystem C χ δ)
    (hwide : ∀ i x y, 0 ≤ x → x ≤ δ → |y| ≤ 1 → halfPoint x y ∈ (χ i).target ∧
      ((χ i).symm (halfPoint x y) ∈ C → y = 0))
    (hor : ∀ i, ∀ x ∈ (χ i).source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (χ i) x) :
    ∃ L, Directed.IsRelFramingOf (𝓡∂ 2) univ (fun i t => (χ i).symm (halfPoint 0 t)) L C := by
  obtain ⟨-, n, m, b, a, hp, -, hC⟩ := h.exists_isCollared hwide hor
  exact ⟨_, ⟨n, m, b, a, hp, rfl⟩, n, m, b, a, hp, rfl, hC⟩

end MixedLemmas.Skein
