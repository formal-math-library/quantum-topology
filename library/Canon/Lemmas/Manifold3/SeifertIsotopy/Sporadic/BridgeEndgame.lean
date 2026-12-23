/-
The endgame for two caps whose classes make a simple path.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgeHomotopy
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EmbeddedPath
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FootClass

/-!
# Two caps and a simple path

A low arc and a high arc meet at a corner and the product of their classes is that of pushes of a
path, which continued by the germs is homotopic off the knot to a simple path between different
crossings. Then the projected arcs deform to the simple path off the other crossings, so the two
caps cancel and the knot becomes thinner. More generally this holds for any turn pair whose foot
curves have these classes.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.exists_pairWidth_lt_of_turnPair`
* `Manifold3.SeifertIsotopy.IsBandPushed.exists_pairWidth_lt_of_arcClass`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- The two joined paths between three crossings deform to the joined classes between two germs,
the middle crossing being allowed. -/
theorem IsHomotopicOff.join_germs {Y : Type*} [TopologicalSpace Y] {K : Set Y} {f₀ f₁ f₂ : Y}
    {b₀ b₁ b₂ : {y // y ∉ K}} (g₀ : Path f₀ b₀) (g₁ : Path f₁ b₁) (g₂ : Path f₂ b₂)
    (hg₀ : IsOffInside K g₀) (hg₁ : ∀ u : I, 0 < u → g₁ u ∉ K) (hg₂ : IsOffInside K g₂)
    {A : Path b₀ b₁} {B : Path b₁ b₂} {P : Path b₀ b₂} (hP : (A.trans B).Homotopic P)
    {X : Path f₀ f₁} {X' : Path f₁ f₂}
    (hX : IsHomotopicOff K X ((g₀.trans (A.map continuous_subtype_val)).trans g₁.symm))
    (hX' : IsHomotopicOff K X' ((g₁.trans (B.map continuous_subtype_val)).trans g₂.symm)) :
    IsHomotopicOff {y | y ∈ K ∧ y ≠ f₁} (X.trans X')
      ((g₀.trans (P.map continuous_subtype_val)).trans g₂.symm) := by
  set K' := {y | y ∈ K ∧ y ≠ f₁}
  have hKK : K' ⊆ K := fun y hy => hy.1
  have hf₁ : f₁ ∉ K' := fun hm => hm.2 rfl
  have hb : ∀ b : {y // y ∉ K}, (b : Y) ∉ K' := fun b hm => b.2 hm.1
  have hg₁' : ∀ u, g₁ u ∉ K' := fun u hm => by
    rcases eq_or_ne u 0 with rfl | hu
    · exact hm.2 g₁.source
    · exact hg₁ u (unitInterval.pos_iff_ne_zero.2 hu) hm.1
  set C := A.map continuous_subtype_val
  set D := B.map continuous_subtype_val
  set h₀ := g₀
  set h₂ := g₂.symm
  have i₀ : IsOffInside K' h₀ := hg₀.mono hKK
  have i₂ : IsOffInside K' h₂ := hg₂.symm.mono hKK
  have iC : IsOffInside K' C := fun u _ _ => hb (A u)
  have iD : IsOffInside K' D := fun u _ _ => hb (B u)
  have i₁ : IsOffInside K' g₁ := .of_forall hg₁'
  have iCg : IsOffInside K' (C.trans g₁.symm) := iC.trans i₁.symm (hb b₁)
  have igD : IsOffInside K' (g₁.trans D) := i₁.trans iD (hb b₁)
  refine ((hX.mono hKK).trans_congr (hX'.mono hKK) hf₁).trans ?_
  refine (IsHomotopicOff.trans_assoc (p := (h₀.trans C).trans g₁.symm) (q := g₁.trans D)
    (((i₀.trans iC (hb b₀)).trans i₁.symm (hb b₁)).trans (igD.trans i₂ (hb b₂)) hf₁)).symm.trans ?_
  refine IsHomotopicOff.trans_congr ?_ (.refl i₂) (hb b₂)
  refine ((IsHomotopicOff.trans_assoc (i₀.trans iCg (hb b₀))).trans_congr (.refl igD) hf₁).trans ?_
  refine (IsHomotopicOff.trans_assoc (i₀.trans (iCg.trans igD hf₁) (hb b₀))).trans ?_
  refine IsHomotopicOff.trans_congr (.refl i₀) ?_ (hb b₀)
  -- the middle, in the space of the points off the other crossings
  let ι : C({y // y ∉ K'}, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C({y // y ∉ K}, {y // y ∉ K'}) :=
    ⟨fun b => ⟨b, hb b⟩, continuous_subtype_val.subtype_mk _⟩
  let G₁ : Path (⟨f₁, hf₁⟩ : {y // y ∉ K'}) (j b₁) :=
    ⟨⟨fun u => ⟨g₁ u, hg₁' u⟩, g₁.continuous.subtype_mk _⟩, Subtype.ext g₁.source,
      Subtype.ext g₁.target⟩
  have hmid : (((A.map j.continuous).trans G₁.symm).trans
      (G₁.trans (B.map j.continuous))).Homotopic (P.map j.continuous) := by
    rw [← Path.Homotopic.Quotient.eq]
    rw [← Path.Homotopic.Quotient.eq] at hP
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_map] at hP ⊢
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk G₁).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans, ← hP]
    induction (Path.Homotopic.Quotient.mk A) using Path.Homotopic.Quotient.ind with | mk p =>
    induction (Path.Homotopic.Quotient.mk B) using Path.Homotopic.Quotient.ind with | mk p' =>
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      Path.map_trans]
  have h' := IsHomotopicOff.of_homotopic_map (P := K') ι (fun y => y.2) hmid
  simp only [Path.map_trans] at h'
  exact h'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {α : ℕ} {a : ℝ × ℝ → M} {Φ : C(SolidTorus, M)}
  {ψ : C(ℝ × ℝ, Cover)} {c c' d d' T : ℝ} {η : I}

namespace IsBandPushed

variable {hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η}

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **Two turns whose foot curves make a simple path cancel.** The knot `γ₁`, with the crossings
of `γ` at the level, falls through the slab, makes a turn pair along `W` and `W'` and falls
through it again. The foot curves are homotopic off
the knot to classes between germs, and the product of these, between the germs of the outer
corners, to a simple path between different crossings. -/
theorem exists_pairWidth_lt_of_turnPair (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hc : c ≤ t₀) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁) {γ₁ : ℝ → M} {Θ₁ : ℝ → M → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁) (hper : Periodic γ₁ 1)
    (hγi : ∀ s r, γ₁ s = γ₁ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ₁ s ≠ 0)
    (hΘ₁ : IsKnotFlow h γ₁ Θ₁ c d) (hK : ∀ y, h y = T → (y ∈ range γ₁ ↔ y ∈ range γ))
    (hfin : ∀ v ∈ Icc c d, (range γ₁ ∩ h ⁻¹' {v}).Finite)
    (hext : HasFiniteExtrema (h ∘ γ₁)) (hreg : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ₁ s) ≠ 0)
    {A₀ A₁ B₁ A₂ B₂ B₃ : ℝ} {W W' : ℝ → M}
    (hP : IsTurnPair h γ₁ Θ₁ t₀ t₁ T A₁ B₁ A₂ B₂ W W')
    (hA : A₀ < A₁) (hBA : B₁ < A₂) (hB : B₂ < B₃) (hwin : B₃ ≤ A₀ + 1)
    (hfall : ∀ u ∈ Icc A₀ A₁, deriv (h ∘ γ₁) u < 0) (hA₀ : h (γ₁ A₀) = t₁)
    (hrise : ∀ u ∈ Icc B₁ A₂, 0 < deriv (h ∘ γ₁) u)
    (hfall' : ∀ u ∈ Icc B₂ B₃, deriv (h ∘ γ₁) u < 0) (hB₃ : h (γ₁ B₃) = t₀)
    {z₀ z₁ z₂ : ↥(bandDomain (h ∘ a) c' d')}
    {X : Path (hp.foot z₀) (hp.foot z₁)} {X' : Path (hp.foot z₁) (hp.foot z₂)}
    (hX : ∀ u : I, (X u : M) = W (2 * u - 1)) (hX' : ∀ u : I, (X' u : M) = W' (2 * u - 1))
    {pL : Path (hp.push z₀) (hp.push z₁)} {pH : Path (hp.push z₁) (hp.push z₂)}
    {P : Path (hp.push z₀) (hp.push z₂)} (hLH : (pL.trans pH).Homotopic P)
    (hXoff : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X
      (((hp.germ z₀).trans (pL.map continuous_subtype_val)).trans (hp.germ z₁).symm))
    (hXoff' : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X'
      (((hp.germ z₁).trans (pH.map continuous_subtype_val)).trans (hp.germ z₂).symm))
    (hne : hp.foot z₀ ≠ hp.foot z₂) (x : Path (hp.foot z₀) (hp.foot z₂)) (hx : IsSimplePath x)
    (hxoff : ∀ u : I, 0 < u → u < 1 → (x u : M) ∉ range γ)
    (hPx : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ}
      (((hp.germ z₀).trans (P.map continuous_subtype_val)).trans (hp.germ z₂).symm) x) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      HasFiniteExtrema (h ∘ f ∘ γ₁) ∧ pairWidth (h ∘ f ∘ γ₁) < pairWidth (h ∘ γ₁) ∧
      ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ₁ s)) ≠ 0 := by
  set S := {y : {y : M // h y = T} | (y : M) ∈ range γ}
  have hfoot₁ : levelProj h Θ₁ T (γ₁ B₁) = hp.foot z₁ := by
    rw [← hP.right_low, ← X.target, hX 1]
    norm_num
  obtain ⟨F, hF⟩ := (IsHomotopicOff.join_germs (K := S) (hp.germ z₀) (hp.germ z₁) (hp.germ z₂)
    (fun s h0 _ => hp.germ_notMem z₀ h0) (fun s h0 => hp.germ_notMem z₁ h0)
    (fun s h0 _ => hp.germ_notMem z₂ h0) hLH hXoff hXoff').trans (hPx.mono fun y hy => hy.1)
  set G : ℝ × ℝ → M := fun z =>
    (F (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one ((z.2 + 1) / 4)) : M)
  have hu : ∀ {r : ℝ}, r ∈ Icc (-1 : ℝ) 3 → (r + 1) / 4 ∈ Icc (0 : ℝ) 1 := fun hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hG0 : ∀ r : ℝ, G (0, r) = (X.trans X') (projIcc 0 1 zero_le_one ((r + 1) / 4)) := fun r => by
    simp [G]
  have hG1 : ∀ r : ℝ, G (1, r) = x (projIcc 0 1 zero_le_one ((r + 1) / 4)) := fun r => by
    simp [G]
  have hinner : ∀ r ∈ Ioo (-1 : ℝ) 3,
      0 < projIcc 0 1 zero_le_one ((r + 1) / 4) ∧ projIcc 0 1 zero_le_one ((r + 1) / 4) < 1 := by
    intro r hr
    rw [projIcc_of_mem zero_le_one (hu (Ioo_subset_Icc_self hr))]
    exact ⟨show (0 : ℝ) < (r + 1) / 4 by linarith [hr.1],
      show (r + 1) / 4 < (1 : ℝ) by linarith [hr.2]⟩
  refine exists_pairWidth_lt_of_simple_foot (G := G) hγ hper hγi hγ' hh hΘ₁ hfin hext hreg hP hc ht
    hd hT hA hBA hB hwin hfall hA₀ hrise hfall' hB₃ ?_ (fun z _ => (F _).2) (fun r hr => ?_)
    (fun r hr => ?_) (fun s _ => ?_) (fun s _ r hr hm => ?_) (fun r hr r' hr' he => ?_)
    fun r hr => hG1 r ▸ fun hm => hxoff _ (hinner r hr).1 (hinner r hr).2
      ((hK _ (x _).2).1 hm)
  · exact (continuous_subtype_val.comp (F.continuous.comp (by fun_prop))).continuousOn
  · rw [hG0, projIcc_of_mem zero_le_one (hu ⟨hr.1, by linarith [hr.2]⟩), Path.trans_apply,
      dif_pos (show (r + 1) / 4 ≤ 1 / 2 by linarith [hr.2]), hX]
    congr 3
    ring
  · rw [hG0, projIcc_of_mem zero_le_one (hu ⟨by linarith [hr.1], by linarith [hr.2]⟩),
      Path.trans_apply]
    split_ifs with h2
    · obtain rfl : r = -1 := by linarith [hr.1, show (2 + r + 1) / 4 ≤ (1 / 2 : ℝ) from h2]
      rw [show (⟨2 * ((2 + -1 + 1) / 4 : ℝ), _⟩ : I) = 1 from Subtype.ext (by norm_num), X.target,
        ← X'.source, hX']
      norm_num
    · rw [hX']
      congr 3
      ring
  · simp only [G]
    rw [projIcc_of_le_left zero_le_one (by norm_num : ((-1 : ℝ) + 1) / 4 ≤ 0),
      projIcc_of_right_le zero_le_one (by norm_num : (1 : ℝ) ≤ (3 + 1) / 4)]
    constructor
    · rw [show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, Path.Homotopy.source,
        Path.Homotopy.source]
    · rw [show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, Path.Homotopy.target,
        Path.Homotopy.target]
  · by_contra hne'
    refine hF _ _ (hinner r hr).1 (hinner r hr).2 ⟨(hK _ (F _).2).1 hm, fun he => hne' ?_⟩
    show ((F _ : {y : M // h y = T}) : M) = _
    rw [he, hfoot₁]
  · simp only [hG1] at he
    have hinj : Injective x := fun u u' h' => by
      rcases hx u u' h' with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      all_goals simp only [x.source, x.target] at h'
      exacts [(hne h').elim, (hne h'.symm).elim]
    have := congrArg Subtype.val (hinj (Subtype.ext he))
    rw [projIcc_of_mem zero_le_one (hu hr), projIcc_of_mem zero_le_one (hu hr')] at this
    simp only at this
    linarith

variable [IsManifold (𝓡 3) 1 M]

/-- **Two caps whose classes make a simple path cancel.** The low arc `w` and the high arc `w'`
have classes at a common middle corner, and their product, between the germs of the outer
corners, is homotopic off the knot to a simple path between different crossings. -/
theorem exists_pairWidth_lt_of_arcClass (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d)
    (hT : 2 * T = t₀ + t₁) (hreg₀ : IsRegularLevel (h ∘ a) t₀)
    (hreg₁ : IsRegularLevel (h ∘ a) t₁) (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hext : HasFiniteExtrema (h ∘ γ)) (hreg : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0)
    (hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0) {e p q e' p' q' : ℝ}
    {w w' : ℝ → ℝ × ℝ} (hlow : IsSideArc (h ∘ a) t₀ e p q w)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e' p' q' w')
    {z₀ z₁ z₂ : ↥(bandDomain (h ∘ a) c' d')}
    {L : Path.Homotopic.Quotient (hp.push z₀) (hp.push z₁)}
    {H : Path.Homotopic.Quotient (hp.push z₁) (hp.push z₂)}
    (hL : hp.IsArcClass w z₀ z₁ L) (hH : hp.IsArcClass w' z₁ z₂ H)
    (P : Path (hp.push z₀) (hp.push z₂)) (hLH : L.trans H = Path.Homotopic.Quotient.mk P)
    (hne : hp.foot z₀ ≠ hp.foot z₂) (x : Path (hp.foot z₀) (hp.foot z₂)) (hx : IsSimplePath x)
    (hxoff : ∀ u : I, 0 < u → u < 1 → (x u : M) ∉ range γ)
    (hPx : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ}
      (((hp.germ z₀).trans (P.map continuous_subtype_val)).trans (hp.germ z₂).symm) x) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      HasFiniteExtrema (h ∘ f ∘ γ) ∧ pairWidth (h ∘ f ∘ γ) < pairWidth (h ∘ γ) ∧
      ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ s)) ≠ 0 := by
  obtain ⟨μ, μ', A₀, A₁, B₁, A₂, B₂, B₃, hμ, hμ', hlow', hhigh', hA, -, hBA, -, hB, hfall, hA₀,
    hrise, hfall', hB₃, -, hfoot₁, -, hwin, -⟩ :=
    exists_windows B hh (hfin T hp.level) ht hc hd hknot hreg₀ hreg₁ hlow hhigh hL hH rfl
  obtain ⟨pL, X, rfl, hX, hXoff⟩ :=
    hL.exists_foot B (hfin T hp.level) fun y hy => hlow.arc.inside y hy
  obtain ⟨pH, X', rfl, hX', hXoff'⟩ :=
    hH.exists_foot B (hfin T hp.level) fun y hy => hhigh.arc.inside y hy
  exact exists_pairWidth_lt_of_turnPair hp hh ht hc hd hT B.knot_smooth B.knot_period
    B.knot_injective B.knot_immersed hp.flow (fun _ _ => Iff.rfl) hfin hext hreg
    (isTurnPair_of_sideArc o B hh hreg₀ hreg₁ hp.flow hfin hμ hμ' hlow' hhigh' hc ht hd hp.level)
    hA hBA hB (hwin fun he => hne (Subtype.ext he)) hfall hA₀ hrise hfall' hB₃ hX hX'
    (Path.Homotopic.Quotient.exact (by rw [Path.Homotopic.Quotient.mk_trans]; exact hLH))
    hXoff hXoff' hne x hx hxoff hPx

end IsBandPushed

end Manifold3.SeifertIsotopy
