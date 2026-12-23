/-
The part of a three-manifold that is the three-sphere without a box.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LowerBox
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereCap
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereCharts

/-!
# The sphere without a box

A three-manifold with a Heegaard surface has a part that is the three-sphere without a box: the
parts below and above the saddles and the lines through a disc of the surface.

## Main result

* `SeibergWitten.HeegaardPlug.Skeleton.exists_outer`
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] {g : ℕ} {c : OpenPartialHomeomorph S ℂ}
  {β : OpenPartialHomeomorph (ℂ × ℝ) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The box of the three-sphere gives a flow box below the surface. -/
private theorem exists_isLowerBox (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β)
    (hβs : β.source = univ ×ˢ Ioo (-1) 4)
    (hβb : ∀ q ∈ β.source, (β q : EuclideanSpace ℝ (Fin 4)) = boxPoint q) {time : M → ℝ}
    {line : OpenPartialHomeomorph (S × ℝ) M}
    {f : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) M}
    (hf : IsSmoothChart (𝓡 3) (𝓡 3) f) (hfs : (β '' cylinder (1 / 2) 1 2)ᶜ ⊆ f.source)
    (ht : ∀ x ∈ f.source, time (f x) = sphereTime x)
    (hl : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ Ioo (0 : ℝ) 3,
      x = tubePoint q → f x = line (c.symm q.1, q.2)) :
    ∃ P : OpenPartialHomeomorph (ℂ × ℝ) M, IsLowerBox time line c P ∧ ∀ q, P q = f (β q) := by
  have hW : IsOpen {q : ℂ × ℝ | q.2 < 2 ∧ (q.2 < 1 ∨ 1 / 2 < ‖q.1‖)} :=
    (isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt continuous_snd continuous_const).union
        (isOpen_lt continuous_const continuous_fst.norm))
  have hs : ((β.trans f).restrOpen _ hW).source =
      {q | q.2 ∈ Ioo (-1) 2 ∧ (1 ≤ q.2 → 1 / 2 < ‖q.1‖)} := by
    ext q
    constructor
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      exact ⟨⟨(hβs.subset h1).2.1, h2⟩, fun h => h3.resolve_left h.not_gt⟩
    · rintro ⟨h1, h2⟩
      have h3 : q ∈ β.source := hβs ▸ ⟨mem_univ _, h1.1, by linarith [h1.2]⟩
      refine ⟨⟨h3, hfs ?_⟩, h1.2, (lt_or_ge q.2 1).imp_right h2⟩
      rintro ⟨p, hp, hpq⟩
      have h4 : p ∈ β.source := hβs ▸ ⟨mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      obtain rfl := β.injOn h4 h3 hpq
      exact (h2 hp.2.1).not_ge (mem_closedBall_zero_iff.1 hp.1)
  refine ⟨(β.trans f).restrOpen _ hW, ⟨(hβ.trans hf).restrOpen hW, hs, fun q hq => ?_,
    fun w hw hw' t ht' => ?_⟩, fun q => rfl⟩
  · exact (ht _ hq.1.2).trans ((congrArg sphereTime (hβb q hq.1.1)).trans (sphereTime_boxPoint q))
  · have h : (w⁻¹, t) ∈ β.source := hβs ▸ ⟨mem_univ _, by linarith [ht'.1], by linarith [ht'.2]⟩
    exact hl (β (w⁻¹, t)) (w, t) ⟨mem_ball_zero_iff.2 hw', ht'.1, by linarith [ht'.2]⟩
      ((hβb _ h).trans (boxPoint_inv hw t))

variable [ChartedSpace ℂ S]

private theorem Skeleton.mem_line_source [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {ι : S → M} {a b : Fin g → Circle → S} (L : Skeleton o ι a b)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) {w : ℂ} (hw : w ∈ closedBall 0 2)
    {t : ℝ} (ht : t ∈ Ioo (-1) 4) : (c.symm w, t) ∈ L.line.source := by
  have h := mem_image_of_mem c.symm hw
  rw [L.line_source]
  exact ⟨notMem_empty _, ht, fun _ i hi => disjoint_left.1 (hca i) hi h,
    fun _ i hi => disjoint_left.1 (hcb i) hi h⟩

/-- The parts before the saddles and after them and the lines through a disc together. -/
private theorem Skeleton.exists_sphereChart [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    (L : Skeleton o ι a b) (hc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) :
    ∃ f : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) M,
      IsSmoothChart (𝓡 3) (𝓡 3) f ∧ (∀ x ∈ f.source, L.time (f x) = sphereTime x) ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ Ioo (0 : ℝ) 3,
        x = tubePoint q → x ∈ f.source ∧ f x = L.line (c.symm q.1, q.2)) ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereTime x ∉ Icc 1 2 → x ∈ f.source) ∧
      ∀ y, L.time y ∉ Icc 1 2 → y ∈ f.target := by
  have := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4)))).2
    zero_le_one |>.to_subtype
  obtain ⟨F, hF, hFs, hFt, hF1, hF2⟩ :=
    L.lower.exists_sphereCap L.isSmoothChart_line L.line_source hc hct hca
  obtain ⟨F', hF', hFs', hFt', hF1', hF2'⟩ := L.upper.exists_sphereCap
    (isSmoothChart_reverseTime.trans L.isSmoothChart_line) L.reverse_source hc hct hcb
  obtain ⟨R, hR, hRs, hRt, hR1⟩ := exists_reflection
  obtain ⟨T, hT, hTs, hT1⟩ := exists_tubeChart
  let d := c.symm.prod (OpenPartialHomeomorph.refl ℝ)
  have hd : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) d :=
    ⟨(hc.contMDiffOn_symm.comp contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1).prodMk
      contDiff_snd.contMDiff.contMDiffOn,
      (hc.contMDiffOn.comp contMDiffOn_fst fun p hp => hp.1).prodMk_space contMDiffOn_snd⟩
  have hW : IsOpen (ball (0 : ℂ) 2 ×ˢ Ioo (0 : ℝ) 3) := isOpen_ball.prod isOpen_Ioo
  let G := (T.restrOpen _ hW).symm.trans (d.trans L.line)
  have hG : IsSmoothChart (𝓡 3) (𝓡 3) G :=
    (hT.restrOpen hW).symm.trans (hd.trans L.isSmoothChart_line)
  have hWT {q} (hq : q ∈ ball (0 : ℂ) 2 ×ˢ Ioo (0 : ℝ) 3) : q ∈ T.source :=
    hTs ▸ ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hl {q} (hq : q ∈ ball (0 : ℂ) 2 ×ˢ Ioo (0 : ℝ) 3) : (c.symm q.1, q.2) ∈ L.line.source :=
    L.mem_line_source hca hcb (ball_subset_closedBall hq.1)
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hG1 {x} (hx : x ∈ G.source) : ∃ q ∈ ball (0 : ℂ) 2 ×ˢ Ioo (0 : ℝ) 3, T q = x :=
    ⟨T.symm x, hx.1.2, T.right_inv hx.1.1⟩
  have hG2 {q} (hq : q ∈ ball (0 : ℂ) 2 ×ˢ Ioo (0 : ℝ) 3) :
      T q ∈ G.source ∧ G (T q) = L.line (c.symm q.1, q.2) := by
    have h := T.left_inv (hWT hq)
    refine ⟨⟨⟨T.map_source (hWT hq), ?_⟩, ?_⟩, congrArg (L.line ∘ d) h⟩
    · change T.symm (T q) ∈ ball (0 : ℂ) 2 ×ˢ Ioo (0 : ℝ) 3
      rwa [h]
    · change T.symm (T q) ∈ (d.trans L.line).source
      rw [h]
      exact ⟨⟨hct (ball_subset_closedBall hq.1), trivial⟩, hl hq⟩
  have hG3 {x} (hx : x ∈ G.source) : L.time (G x) = sphereTime x := by
    obtain ⟨q, hq, rfl⟩ := hG1 hx
    rw [(hG2 hq).2, L.time_line _ (hl hq), hT1 q (hWT hq), sphereTime_tubePoint]
  obtain ⟨f₁, hs₁, ht₁, hG₁, hF₁, hf₁, hf₁'⟩ := exists_openPartialHomeomorph_union (I := 𝓡 3)
    (J := 𝓡 3) (n := ∞) G F hG.1 hG.2 hF.1 hF.2 (fun x hx hx' => by
      obtain ⟨q, hq, rfl⟩ := hG1 hx
      have h := hFs.subset hx'
      rw [mem_ofPred_eq, hT1 q (hWT hq), sphereTime_tubePoint] at h
      exact (hG2 hq).2.trans (hF2 q ⟨ball_subset_closedBall hq.1, hq.2.1.le, h⟩ _
        (hT1 q (hWT hq))).symm) fun y hy hy' => by
      have h := hG3 (G.map_target hy)
      rw [G.right_inv hy] at h
      exact hFs.superset (h.symm.trans_lt (hFt.subset hy'))
  have h₁ {x} (hx : x ∈ f₁.source) : L.time (f₁ x) = sphereTime x := by
    rw [hs₁] at hx
    rcases hx with hx | hx
    · rw [hG₁ hx, hG3 hx]
    · rw [hF₁ hx, hF1 x hx]
  have hRF {x} : x ∈ (R.trans F').source ↔ 2 < sphereTime x := by
    refine (and_iff_right (hRs.superset (mem_univ x))).trans ?_
    change R x ∈ F'.source ↔ _
    rw [hFs', mem_ofPred_eq, (hR1 x).1]
    constructor <;> intro h <;> linarith
  have hRF1 : (R.trans F').target = {y | 2 < L.time y} := by
    ext y
    refine (and_iff_left (hRt.superset (mem_univ _))).trans ?_
    rw [hFt', mem_ofPred_eq, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hRF' := hR.trans hF'
  obtain ⟨f₂, hs₂, ht₂, hf₁₂, hF₂, hf₂, hf₂'⟩ := exists_openPartialHomeomorph_union (I := 𝓡 3)
    (J := 𝓡 3) (n := ∞) f₁ (R.trans F') hf₁ hf₁' hRF'.1 hRF'.2 (fun x hx hx' => by
      rw [hs₁] at hx
      have hx2 := hRF.1 hx'
      rcases hx with hx | hx
      · rw [hG₁ hx]
        obtain ⟨q, hq, rfl⟩ := hG1 hx
        rw [hT1 q (hWT hq), sphereTime_tubePoint] at hx2
        refine (hG2 hq).2.trans (Eq.trans ?_ (hF2' (q.1, 3 - q.2) ⟨ball_subset_closedBall hq.1,
          by linarith [hq.2.2], by linarith⟩ _ ((hR1 _).2.2 q (hT1 q (hWT hq)))).symm)
        exact congrArg (fun t => L.line (c.symm q.1, t)) (sub_sub_cancel 3 q.2).symm
      · exact absurd (hFs.subset hx) (by
          rw [mem_ofPred_eq]
          linarith)) fun y hy hy' => by
      have h := h₁ (f₁.map_target hy)
      rw [f₁.right_inv hy] at h
      exact hRF.2 ((hRF1.subset hy').trans_eq h)
  refine ⟨f₂, ⟨hf₂, hf₂'⟩, fun x hx => ?_, fun x q hq hx => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · rw [hs₂] at hx
    rcases hx with hx | hx
    · rw [hf₁₂ hx, h₁ hx]
    · have h := hF1' (R x) hx.2
      rw [(hR1 x).1] at h
      rw [hF₂ hx]
      exact sub_right_injective h
  · obtain rfl : T q = x := Subtype.ext ((hT1 q (hWT hq)).trans hx.symm)
    have h1 : T q ∈ f₁.source := hs₁ ▸ .inl (hG2 hq).1
    exact ⟨hs₂ ▸ .inl h1, (hf₁₂ h1).trans ((hG₁ (hG2 hq).1).trans (hG2 hq).2)⟩
  · rw [hs₂, hs₁, hFs]
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    exact hx.elim (fun h => .inl (.inr h)) fun h => .inr (hRF.2 h)
  · rw [ht₂, ht₁, hFt, hRF1]
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    exact hy.elim (fun h => .inl (.inr h)) .inr

/-- **The part of a three-manifold that is the three-sphere without a box.** -/
theorem Skeleton.exists_outer [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} (L : Skeleton o ι a b)
    (hc : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2))
    (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β) (hβs : β.source = univ ×ˢ Ioo (-1) 4)
    (hβb : ∀ q ∈ β.source, (β q : EuclideanSpace ℝ (Fin 4)) = boxPoint q) :
    ∃ (f : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) M)
      (P Q : OpenPartialHomeomorph (ℂ × ℝ) M),
      IsSmoothChart (𝓡 3) (𝓡 3) f ∧ f.source = (β '' cylinder (1 / 2) (1 / 2) (5 / 2))ᶜ ∧
      IsLowerBox L.time L.line c P ∧
      IsLowerBox (fun x => 3 - L.time x) (reverseTime.trans L.line) c Q ∧
      (∀ q ∈ P.source, q ∉ cylinder (1 / 2) (1 / 2) (5 / 2) → f (β q) = P q) ∧
      (∀ q ∈ Q.source, q ∉ cylinder (1 / 2) (1 / 2) (5 / 2) → f (β (q.1, 3 - q.2)) = Q q) ∧
      (∀ x, L.time x ∈ Ioo (0 : ℝ) 3 → (x ∈ core β f ↔
        ∀ q ∈ L.line.source, q.1 ∈ c.symm '' ball 0 1 → L.line q ≠ x)) ∧
      (∀ x ∈ core β f, L.time x < 1 → x ∈ P '' (closedBall 0 1 ×ˢ Ico 0 1)) ∧
      ∀ x ∈ core β f, 2 < L.time x → x ∈ Q '' (closedBall 0 1 ×ˢ Ico 0 1) := by
  obtain ⟨f, hf, hft, hfl, hfs, hfT⟩ := L.exists_sphereChart hc hct hca hcb
  obtain ⟨R, hR, hRs, -, hR1⟩ := exists_reflection
  have hmem {z : ℂ} {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 4) : (z, t) ∈ β.source :=
    hβs ▸ ⟨mem_univ _, ht⟩
  have hcov : (β '' cylinder (1 / 2) 1 2)ᶜ ⊆ f.source := by
    intro x hx
    by_cases h : sphereTime x ∈ Icc 1 2
    · have h1 : sphereTime x ∈ Ioo (-1 : ℝ) 4 := ⟨by linarith [h.1], by linarith [h.2]⟩
      rcases exists_boxPoint_or_tubePoint (norm_eq_of_mem_sphere x) h1 one_half_pos with
        ⟨z, hz, hzx⟩ | ⟨w, hw, hwx⟩
      · exact (hx ⟨(z, sphereTime x), ⟨hz, h⟩, Subtype.ext ((hβb _ (hmem h1)).trans hzx)⟩).elim
      · exact (hfl x (w, sphereTime x) ⟨by simpa using hw, by linarith [h.1], by linarith [h.2]⟩
          hwx.symm).1
    · exact hfs x h
  have hRβ {z : ℂ} {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 4) : R (β (z, t)) = β (z, 3 - t) :=
    Subtype.ext (((hR1 _).2.1 _ (hβb _ (hmem ht))).trans
      (hβb _ (hmem ⟨by linarith [ht.2], by linarith [ht.1]⟩)).symm)
  obtain ⟨P, hP, hPf⟩ := exists_isLowerBox hβ hβs hβb hf hcov hft fun x q hq hx => (hfl x q hq hx).2
  obtain ⟨Q, hQ, hQf⟩ := exists_isLowerBox (time := fun x => 3 - L.time x)
    (line := reverseTime.trans L.line) (c := c) hβ hβs hβb (hR.trans hf)
    (fun x hx => ⟨hRs.superset (mem_univ x), hcov fun ⟨q, hq, hqx⟩ => hx
      ⟨(q.1, 3 - q.2), ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩,
        R.injOn (hRs.superset (mem_univ _)) (hRs.superset (mem_univ _)) (by
          rw [hRβ ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩, sub_sub_cancel]
          exact hqx)⟩⟩)
    (fun x hx => by
      rw [show (R.trans f) x = f (R x) from rfl, hft (R x) hx.2, (hR1 x).1, sub_sub_cancel])
    fun x q hq hx => (hfl (R x) (q.1, 3 - q.2) ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
      ((hR1 x).2.2 q hx)).2
  have hK : IsClosed (β '' cylinder (1 / 2) (1 / 2) (5 / 2)) :=
    (((isCompact_closedBall 0 _).prod isCompact_Icc).image_of_continuousOn
      (β.continuousOn.mono fun q hq => hmem ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)).isClosed
  have hT {q : ℂ × ℝ} (hq : q.2 ∈ Ioo (-1 : ℝ) 4) : sphereTime (β q) = q.2 := by
    rw [hβb q (hmem hq), sphereTime_boxPoint]
  have hE {y} (hy : y ∈ core β (f.restrOpen _ hK.isOpen_compl)) (ht : L.time y ∉ Icc 1 2) :
      ∃ q ∈ cylinder 1 0 3, f (β q) = y ∧ L.time y = q.2 := by
    have hyf := hfT y ht
    obtain ⟨q, hq, hqy⟩ : f.symm y ∈ β '' cylinder 1 0 3 := by
      by_contra h
      exact hy ⟨f.symm y, h, f.right_inv hyf⟩
    have h1 : f (β q) = y := (congrArg f hqy).trans (f.right_inv hyf)
    refine ⟨q, hq, h1, ?_⟩
    rw [← h1, hft (β q) (hqy ▸ f.map_target hyf), hT ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩]
  refine ⟨f.restrOpen _ hK.isOpen_compl, P, Q, hf.restrOpen _, ?_, hP, hQ,
    fun q _ _ => (hPf q).symm, fun q hq _ => ?_, fun y hy => ?_, fun y hy ht => ?_,
    fun y hy ht => ?_⟩
  · exact inter_eq_right.2 fun x hx => hcov fun h => hx (image_mono
      (prod_mono subset_rfl (Icc_subset_Icc (by norm_num) (by norm_num))) h)
  · rw [hQ.source_eq] at hq
    exact (congrArg f (hRβ ⟨hq.1.1, by linarith [hq.1.2]⟩)).symm.trans (hQf q).symm
  · constructor
    · rintro h q hq ⟨w, hw, hwq⟩ rfl
      rw [L.time_line q hq] at hy
      have hw1 := mem_ball_zero_iff.1 hw
      obtain ⟨T, -, hTs, hT1⟩ := exists_tubeChart
      have h1 := hT1 (w, q.2) (hTs ▸ ⟨mem_univ _, by linarith [hy.1], by linarith [hy.2]⟩)
      refine h ⟨T (w, q.2), ?_, ?_⟩
      · rintro ⟨p, hp, hpT⟩
        refine boxPoint_ne_tubePoint (q := (w, q.2)) (mem_closedBall_zero_iff.1 hp.1) hw1
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ ?_
        rw [← h1, ← hpT]
        exact (hβb p (hmem ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)).symm
      · refine (hfl _ (w, q.2) ⟨mem_ball_zero_iff.2 (by linarith), hy⟩ h1).2.trans ?_
        exact congrArg L.line (Prod.ext hwq rfl)
    · rintro h ⟨x, hx, rfl⟩
      have hxf : x ∈ f.source := hcov fun h => hx (image_mono
        (prod_mono (closedBall_subset_closedBall (by norm_num))
          (Icc_subset_Icc (by norm_num) (by norm_num))) h)
      replace hy : sphereTime x ∈ Ioo (0 : ℝ) 3 := hft x hxf ▸ hy
      have hx4 : sphereTime x ∈ Ioo (-1 : ℝ) 4 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rcases exists_boxPoint_or_tubePoint (norm_eq_of_mem_sphere x) hx4 one_pos with
        ⟨z, hz, hzx⟩ | ⟨w, hw, hwx⟩
      · exact hx ⟨_, ⟨hz, hy.1.le, hy.2.le⟩, Subtype.ext ((hβb _ (hmem hx4)).trans hzx)⟩
      · rw [inv_one] at hw
        have hw2 := ball_subset_ball one_le_two hw
        exact h _ (L.mem_line_source hca hcb (ball_subset_closedBall hw2) hx4) ⟨w, hw, rfl⟩
          (hfl x (w, sphereTime x) ⟨hw2, hy⟩ hwx.symm).2.symm
  · obtain ⟨q, hq, hqy, hqt⟩ := hE hy fun h => h.1.not_gt ht
    exact ⟨q, ⟨hq.1, hq.2.1, hqt ▸ ht⟩, (hPf q).trans hqy⟩
  · obtain ⟨q, hq, hqy, hqt⟩ := hE hy fun h => h.2.not_gt ht
    refine ⟨(q.1, 3 - q.2), ⟨hq.1, by linarith [hq.2.2], by linarith⟩, (hQf _).trans ?_⟩
    refine (congrArg f ((hRβ ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩).trans ?_)).trans hqy
    rw [sub_sub_cancel]

end SeibergWitten.HeegaardPlug
