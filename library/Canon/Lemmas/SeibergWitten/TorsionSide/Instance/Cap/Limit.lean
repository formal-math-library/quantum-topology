/-
Monopoles of long necks of a cut manifold approach the glued configurations of tuples.
-/
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.ConjugateGlue
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Reference
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.ConjugationTail
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.LimitConjugate
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.LimitPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.LimitReference
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Leaves

/-!
# The limits of monopoles on long necks are tuples

A subsequence of monopoles of growing necks of a cut manifold approaches, after one conjugation and
gauge, the glueings of one monopole of the manifold with the middle tori removed.  On the pieces
this monopole gives a tuple of zeros, and conjugations to their representatives, which tend to one
along the ends, carry the sequence to the glued configurations of the tuple.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.hasGluedLimits`: the limits.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Function Module Manifold Quaternion MeasureTheory TopologicalSpace
open Manifold.FrameHodge

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

section Chain

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {he : IsLocalFrameOn (𝓡 3) E₃ ∞ e univ}
  {u v w : (x : M) → TangentSpace (𝓡 3) x}

/-- Conjugations compose on gauge classes. -/
private theorem exists_conjugated_gaugeEquivalent
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ x, v x ≠ 0)
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ x, w x ≠ 0)
    {q G : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ x, normSq (q x) = 1)
    (hqc : ∀ x, imQ (direction he v x) = star (q x) * imQ (direction he u x) * q x)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G) (hG1 : ∀ x, normSq (G x) = 1)
    (hGc : ∀ x, imQ (direction he w x) = star (G x) * imQ (direction he v x) * G x)
    {m m' q' l l' : Configuration he} (hm : GaugeEquivalent he u m m')
    (hq' : ∀ᵐ x ∂frameVolume e,
      (q'.1 x).1 = ((m'.1 x).1.1 * q x, (m'.1 x).1.2 + conjugationForm he u q x))
    (hl : GaugeEquivalent he v q' l)
    (hl' : ∀ᵐ x ∂frameVolume e,
      (l'.1 x).1 = ((l.1 x).1.1 * G x, (l.1 x).1.2 + conjugationForm he v G x)) :
    ∃ Q : Configuration he,
      (∀ᵐ x ∂frameVolume e, (Q.1 x).1 = ((m.1 x).1.1 * (q x * G x),
        (m.1 x).1.2 + conjugationForm he u (fun y => q y * G y) x)) ∧
      GaugeEquivalent he w Q l' := by
  have hg1 : ∀ x, normSq (q x * G x) = 1 := fun x => by rw [map_mul, hq1, hG1, one_mul]
  have hgc : ∀ x, imQ (direction he w x) =
      star (q x * G x) * imQ (direction he u x) * (q x * G x) := fun x => by
    simp only [hGc x, hqc x, star_mul, mul_assoc]
  obtain ⟨T, hT⟩ := exists_configurationEquiv_of_conjugation
    (SeibergWitten.contMDiff_direction he u hu.1 hu.2)
    (fun x => dotProduct_direction_self he u (hu.2 x))
    (g := fun x => q x * G x) (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq hG) hg1 hgc
  obtain ⟨T', hT'⟩ := exists_configurationEquiv_of_conjugation
    (SeibergWitten.contMDiff_direction he v hv.1 hv.2)
    (fun x => dotProduct_direction_self he v (hv.2 x)) hG hG1 hGc
  have h1 : T' q' = T m' := configuration_ext_fst (by
    filter_upwards [(hT' q').1, (hT m').1, hq'] with x a b c
    rw [a, b, c]
    show _ = ((m'.1 x).1.1 * (q x * G x), _ + conjugationForm he u (fun y => q y * G y) x)
    rw [Cylinder.conjugationForm_mul (hq.mdifferentiableAt (by simp))
      (hG.mdifferentiableAt (by simp)) (hG1 x) (hqc x), mul_assoc, add_assoc])
  have h2 : T' l = l' := configuration_ext_fst (by
    filter_upwards [(hT' l).1, hl'] with x a b
    rw [a, b])
  have h3 := (gaugeEquivalent_iff_of_conjugation hv hw hG1 hGc (hT' q').1 (hT' l).1).1 hl
  rw [h1, h2] at h3
  exact ⟨T m, (hT m).1, GaugeEquivalent.trans finrank_euclideanSpace_fin
    ((gaugeEquivalent_iff_of_conjugation hu hw hg1 hgc (hT m).1 (hT m').1).1 hm) h3⟩

end Chain

namespace TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} [Fintype ι] {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  [CompactSpace M.carrier] [ConnectedSpace M.carrier]
  (N : C.Neck d) (h : C.IsMatched d r) (hseam : 0 < C.numSeams)
  {κ : M.carrier → Fin 3 → ℝ} (hκp : ∀ a z, κ (C.pushed d a z) = N.pieceForm a z)
  {p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference}
  (hp : ∀ a z, Quot.mk _ (p a z) = z)
  (hpdir : ∀ a z x, 1 < (d a).exhaustion x →
    direction (d a).isFrame (p a z).1.1 x = direction (d a).isFrame (d a).endField x)
  {v : (∀ a, (d a).Zero) → M.Field}
  (hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v z x ≠ 0)
  (hvU : ∀ z, ∀ x ∈ C.seamRegion d 1,
    direction N.isFrame (v z) x = direction N.isFrame N.field x)
  (hvdir : ∀ z a x, direction N.isFrame (v z) (C.pushed d a x) =
    direction (N.isFrame_piece a) (p a (z a)).1.1 x)

include hseam hκp hp hpdir hvU hvdir in
/-- **The tuple of a monopole of the manifold with the middle tori removed**, with a conjugation
to the configuration of the tuple which tends to one along the ends. -/
theorem exists_tuple_endConjugation {w : M.Field}
    (hw : (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, w x ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hwt : ∀ x : endPiece (N.isCollar h), (x : M.carrier) ∈ C.seamRegion d 1 →
      |C.seamHeight d x| < t →
      direction (N.isCollar h).isLocalFrameOn_endFrame
          (fun y : endPiece (N.isCollar h) => (w (y : M.carrier) : E₃)) x =
        direction N.isFrame N.field (x : M.carrier))
    {c : M.carrier → C₇} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ c)
    (hct : ∀ x ∈ C.seamRegion d 1, |C.seamHeight d x| < t →
      c x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0))
    {F₀ : endPiece (N.isCollar h) → C₇}
    (hF₀ : IsEndMonopole (N.isCollar h).isLocalFrameOn_endFrame
      (fun y : endPiece (N.isCollar h) => (w (y : M.carrier) : E₃))
      (frameTwoForm (N.isCollar h).isLocalFrameOn_endFrame
        fun y : endPiece (N.isCollar h) => κ y)
      (fun y : endPiece (N.isCollar h) => c y) F₀)
    {F : (∀ a, (d a).Zero) → endPiece (N.isCollar h) → C₇}
    (hF : ∀ z a x (hx : C.pushed d a x ∈ endPiece (N.isCollar h)), F z ⟨C.pushed d a x, hx⟩ =
      rotatedConfiguration (d a).isFrame (N.pieceFrame a) (p a (z a)).1.1
        (fun y => ((p a (z a)).1.2 y).1) (fun y => ((p a (z a)).1.2 y).2) x) :
    ∃ (z : ∀ a, (d a).Zero) (Γ : endPiece (N.isCollar h) → ℍ[ℝ]),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Γ ∧ (∀ x, normSq (Γ x) = 1) ∧
      (∀ x, imQ (direction (N.isCollar h).isLocalFrameOn_endFrame
          (fun y : endPiece (N.isCollar h) => (v z (y : M.carrier) : E₃)) x) =
        star (Γ x) * imQ (direction (N.isCollar h).isLocalFrameOn_endFrame
          (fun y : endPiece (N.isCollar h) => (w (y : M.carrier) : E₃)) x) * Γ x) ∧
      (∀ x, F z x = ((F₀ x).1 * Γ x, (F₀ x).2 + conjugationForm
        (N.isCollar h).isLocalFrameOn_endFrame
        (fun y : endPiece (N.isCollar h) => (w (y : M.carrier) : E₃)) Γ x)) ∧
      Tendsto Γ (comap (fun x : endPiece (N.isCollar h) =>
        endExhaustion (C.seamRegion d 1) (C.seamHeight d) (x : M.carrier)) atTop) (𝓝 1) := by
  choose w' f hwF hwd hwT hf hFf using fun a => N.exists_piece_of_isEndMonopole h (N.isCollar h) a
    (v := fun y : endPiece (N.isCollar h) => (w (y : M.carrier) : E₃))
    ⟨contMDiff_opens_vectorField hw.1, fun x => hw.2 (x : M.carrier)⟩ ht ht1 hwt
    (fun s => form_eq_form_endField hseam a s)
    (η' := frameTwoForm (N.isCollar h).isLocalFrameOn_endFrame
      fun y : endPiece (N.isCollar h) => κ y)
    (fun s hs k => by rw [frameTwoForm_apply_succ, hκp])
    hc hct hF₀
  choose T hT using hwT
  set q : ∀ a, EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference :=
    fun a => ⟨(w' a, f a), hwF a, hf a⟩
  set z : ∀ a, (d a).Zero := fun a => Quot.mk _ (q a)
  have hconj : ∀ a, IsConjugate (d a).isFrame (w' a, f a) (p a (z a)).1 := fun a =>
    (endZero_mk_eq_iff (q a) (p a (z a))).1 (hp a (z a)).symm
  choose g hg hg1 hgc hgf using hconj
  have hgt : ∀ a, Tendsto (g a) (comap (d a).exhaustion atTop) (𝓝 1) := fun a =>
    (d a).tendsto_conjugation (T := max (T a) 1)
      (fun x hx => hT a x ((le_max_left _ _).trans_lt hx))
      (fun x hx => hpdir a _ x ((le_max_right _ _).trans_lt hx))
      (hf a) (p a (z a)).2.2 (hg a) (hg1 a) (hgc a) (hgf a)
  exact ⟨z, N.exists_endConjugation h (N.isCollar h) hwF hwd
    (w' := fun a => (p a (z a)).1.1) (fun a x => by
      exact (hvdir z a x).symm.trans
        (((N.isCollar_of_direction_eq h (hvU z)).direction_endFrame
          ⟨C.pushed d a x, N.pushed_mem_endPiece h (N.isCollar h) a x⟩).symm))
    hg hg1 hgc hgf hgt hFf (fun a x hx => hF z a x hx)⟩

include h hseam hκp hp hpdir hv hvU hvdir in
/-- **The limits of monopoles of long necks** are glued configurations of tuples. -/
theorem hasGluedLimits (hr : 0 < r) (hκ : κ ∈ coclosedForms N.isFrame)
    (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
    {ϑ : M.carrier → Fin 3 → ℝ} (hϑ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ϑ)
    (hϑc : ∀ k x, frameCurl N.isFrame (fun i y => ϑ y i) k x = 0)
    (hϑU : ∀ z ∈ C.seamRegion d 1, ϑ z = direction N.isFrame N.field z) :
    N.HasGluedLimits h κ p v := by
  intro R hR F D N₀ j δ χ χ' η c hg u hus hu0 hud φ m hφ hm
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : LocallyCompactSpace (endPiece (N.isCollar h)) :=
    (endPiece (N.isCollar h)).isOpen.locallyCompactSpace
  obtain ⟨ψ, q, w, t, c₀, hc₀, F₀, D₀, l, hψ, hψN, ht, ht1, hw, hq, hq1, hwq, hws, hwt, hct, hF₀,
      hD₀, hchain, hlim⟩ :=
    N.exists_endMonopole_limit h hr ⟨hus, hu0⟩ hud hκ hκU hϑ hϑc hϑU
      (fun a ha => ⟨(hg.cutoff a ha).1, (hg.cutoff a ha).2.1, (hg.cutoff a ha).2.2.1⟩)
      hg.tendsto_bound hg.eventually_one hφ m hm
  obtain ⟨z, Γ, hΓ, hΓ1, hΓc, hΓf, hΓt⟩ := N.exists_tuple_endConjugation h hseam hκp hp hpdir hvU
    hvdir hw ht ht1 hwt hc₀ hct hF₀ hg.apply_pushed
  have hwfield : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x : endPiece (N.isCollar h) =>
      (⟨x, (w (x : M.carrier) : E₃)⟩ : TangentBundle (𝓡 3) (endPiece (N.isCollar h)))) ∧
        ∀ x : endPiece (N.isCollar h), (w (x : M.carrier) : E₃) ≠ 0 :=
    ⟨contMDiff_opens_vectorField hw.1, fun x => hw.2 (x : M.carrier)⟩
  obtain ⟨S, -, hpos, hend⟩ := (N.isCollar h).isCylindricalEnd_endExhaustion_sub
    (v := fun y : endPiece (N.isCollar h) => (w (y : M.carrier) : E₃)) ht hwt
  set τ' := fun x : endPiece (N.isCollar h) =>
    endExhaustion (C.seamRegion d 1) (C.seamHeight d) (x : M.carrier) - S
  have hΓt' : Tendsto Γ (comap τ' atTop) (𝓝 1) := hΓt.mono_left <| tendsto_iff_comap.1 <|
    (tendsto_atTop_add_const_right _ S tendsto_comap).congr fun x => sub_add_cancel _ S
  -- along the sequence
  set s : ℕ → ℝ := fun k => φ (ψ k)
  have hs : Tendsto s atTop atTop := hφ.comp hψ.tendsto_atTop
  have hexh : ∀ m : ℝ, ∀ᶠ k in atTop, ∀ x, τ' x ≤ m →
      x ∈ (j (s k)).source ∧ χ (s k) x = 1 ∧
        ∀ i, frameDeriv (endFrame (N.isCollar h)) i (χ (s k)) x = 0 := fun m => by
    filter_upwards [hs.eventually (hg.eventually_one _ (hend.isCompact_le m))] with k hk x hx
    have h1 : χ (s k) x = 1 := (hk x hx).eq_of_nhds
    refine ⟨by_contra fun hxs => ?_, h1, fun i => ?_⟩
    · have := (hg.cutoff _ (hψN k)).2.2.1.eq_zero hxs
      rw [h1] at this
      exact one_ne_zero this
    · rw [frameDeriv_congr_germ i (hk x hx), frameDeriv_fun_const]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hexh 0)
  set a : ℕ → ℝ := fun k => s (k + K₀)
  have ha : Tendsto a atTop atTop := hs.comp (tendsto_add_atTop_nat K₀)
  have hρ : ∀ k, IsNeckProfile (cappedProfile (a k)) := fun k => isNeckProfile_cappedProfile _
  have hjv : ∀ k, ⇑(j (a k)) = Subtype.val := fun k => (hg.cutoff _ (hψN _)).1
  have hjid := fun k => (hg.cutoff (a k) (hψN _)).2.1
  have hcut := fun k => (hg.cutoff (a k) (hψN _)).2.2.1
  have hdir : ∀ (u' : M.Field) (k : ℕ) (x : endPiece (N.isCollar h)), x ∈ (j (a k)).source →
      direction ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ k)) u' (j (a k) x) =
        direction (N.isCollar h).isLocalFrameOn_endFrame
          (fun y : endPiece (N.isCollar h) => (u' (y : M.carrier) : E₃)) x := fun u' k x hx => by
    refine (direction_eq_of_identification (hjid k) hx ?_).symm
    rw [hjv k, mfderiv_opens_subtype_val]
    rfl
  have hvs : ∀ k, direction ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ k)) (v z) =
      direction N.isFrame (v z) := fun k =>
    (N.isCollar_of_direction_eq h (hvU z)).direction_stretchFrame (hρ k)
  have hneck : ∀ k, ∀ y ∈ tailSet (j (a k)) τ' 0,
      direction ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ k)) w y =
        direction ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ k)) (v z) y ∧
      c₀ y = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0) ∧
      R y = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0) := fun k y hy => by
    have hyt : y ∈ C.seamRegion d 1 ∧ |C.seamHeight d y| < t := by
      rcases hy with hy | ⟨hy, hy'⟩
      · by_cases hyE : y ∈ endPiece (N.isCollar h)
        · refine hpos ⟨y, hyE⟩ (sub_pos.1 (not_le.1 fun hle => hy ?_))
          have hys := (hK₀ _ (Nat.le_add_left K₀ k) ⟨y, hyE⟩ hle).1
          simpa only [hjv k] using (j (a k)).map_source hys
        · rw [(N.isCollar h).mem_endPiece, Classical.not_imp, not_not] at hyE
          exact ⟨hyE.1, by rw [hyE.2, abs_zero]; exact ht⟩
      · have hval : (((j (a k)).symm y : endPiece (N.isCollar h)) : M.carrier) = y :=
          (congrFun (hjv k) _).symm.trans ((j (a k)).right_inv hy)
        simpa only [hval] using hpos _ (sub_pos.1 hy')
    exact ⟨by rw [hws _ y hyt.1 hyt.2, hvs k, hvU z y hyt.1], hct y hyt.1 hyt.2,
      hg.reference_eq y hyt.1⟩
  obtain ⟨b₀, -, hb⟩ := hend.exists_bound_frameDeriv_direction hwfield
  choose cw hcw using fun k => exists_isGlued (hg.cutoff _ (hψN k)).2.2.1
    (hg.cutoff _ (hψN k)).2.1 (smoothJet ((N.isCollar h).isLocalFrameOn_stretchFrame
      (isNeckProfile_cappedProfile (φ (ψ k)))) hc₀) D₀
  have hFR : ∀ i x, frameDeriv (endFrame (N.isCollar h)) i
      (fun y : endPiece (N.isCollar h) => F z y - R (y : M.carrier)) x =
      frameDeriv (endFrame (N.isCollar h)) i (F z) x - frameDeriv (endFrame (N.isCollar h)) i
        (fun y : endPiece (N.isCollar h) => R (y : M.carrier)) x := fun i x => by
    refine eq_sub_of_add_eq ?_
    have hFs := hg.contMDiff z
    have hRs : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ fun y : endPiece (N.isCollar h) => R (y : M.carrier) :=
      hR.comp contMDiff_subtype_val
    rw [← frameDeriv_fun_add (endFrame (N.isCollar h)) i
      ((hFs.sub hRs).mdifferentiableAt (by simp)) (hRs.mdifferentiableAt (by simp))]
    simp only [sub_add_cancel]
  obtain ⟨G, g', hG, hg'⟩ := exists_conjugate_glue (u := fun _ => w) (v := fun _ => v z) hjid hcut
    (hg.tendsto_bound.comp ha) hend
    (fun m => (tendsto_add_atTop_nat K₀).eventually (hexh m))
    (fun k => SeibergWitten.contMDiff_direction _ w hw.1 hw.2)
    (SeibergWitten.contMDiff_direction _ _ hwfield.1 hwfield.2)
    (v' := fun y : endPiece (N.isCollar h) => (v z (y : M.carrier) : E₃))
    ⟨contMDiff_opens_vectorField (hv z).1, fun x => (hv z).2 (x : M.carrier)⟩
    (fun k x hx => hdir w k x hx) (fun k x hx => hdir (v z) k x hx)
    (c := fun _ => c₀) (R := fun _ => R) (fun _ => hc₀) (fun _ => hR)
    (c' := fun y : endPiece (N.isCollar h) => c₀ (y : M.carrier))
    (R' := fun y : endPiece (N.isCollar h) => R (y : M.carrier))
    (fun k x _ => by rw [hjv k]) (fun k x _ => by rw [hjv k])
    (R₁ := 0) (b := b₀) (s := 2 * Real.sqrt r)
    (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 hr)) hneck
    (fun x _ i => (norm_le_norm_imQCLM _).trans (hb x i))
    hF₀.contMDiff (hg.contMDiff z) hD₀ (D := D z)
    ((hg.jet_eq z).mono fun x hx => hx.trans (Prod.ext rfl (funext fun i => hFR i x)))
    hΓ hΓ1 hΓc hΓf hΓt' (fun k => hcw (k + K₀)) (fun k => hg.isGlued z (a k) (hψN _))
    ((hlim cw hcw).comp (tendsto_add_atTop_nat K₀))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hG
  have hG' := fun k => hK₁ (k + K₁) (Nat.le_add_left K₁ k)
  have hgc : ∀ k x, imQ (direction N.isFrame (v z) x) =
      star (q x * G (k + K₁) x) * imQ (direction N.isFrame u x) * (q x * G (k + K₁) x) :=
    fun k x => by
    rw [← hvs (k + K₁), (hG' k).2.2.1 x, hwq _ x]
    simp only [star_mul, mul_assoc]
  have hgs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => q x * G (k + K₁) x := fun k =>
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hq (hG' k).1
  have hg1 : ∀ k x, normSq (q x * G (k + K₁) x) = 1 := fun k x => by
    rw [map_mul, hq1, (hG' k).2.1, one_mul]
  have hkey : ∀ k,
      ∃ Q : Configuration ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ (k + K₁))),
      (∀ᵐ x ∂frameVolume (stretchFrame (C.seamRegion d 1) (C.seamHeight d)
          (cappedProfile (a (k + K₁))) N.frame),
        (Q.1 x).1 = (((m (ψ (k + K₁ + K₀))).1 x).1.1 * (q x * G (k + K₁) x),
          ((m (ψ (k + K₁ + K₀))).1 x).1.2 +
            conjugationForm ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ (k + K₁))) u
              (fun y => q y * G (k + K₁) y) x)) ∧
      GaugeEquivalent ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ (k + K₁))) (v z) Q
        (g' (k + K₁)) :=
    fun k => by
    obtain ⟨m', q', h1, h2, h3⟩ := hchain (k + K₁ + K₀)
    refine exists_conjugated_gaugeEquivalent ⟨hus, hu0⟩ hw (hv z) hq hq1 (fun x => ?_)
      (hG' k).1 (hG' k).2.1 (hG' k).2.2.1 h1 h2 h3 (hG' k).2.2.2
    rw [hwq _ x,
      (N.isCollar_of_direction_eq h hud).direction_stretchFrame (hρ (k + K₁))]
  choose Q hQ hQl using hkey
  exact ⟨fun k => ψ (k + K₁ + K₀), z, fun k x => q x * G (k + K₁) x, Q, fun k => g' (k + K₁),
    hψ.comp ((strictMono_id.add_const K₁).add_const K₀),
    homologous_of_conjugation N.isFrame hus hu0 (hv z).1 (hv z).2 (hgs 0).continuous (hg1 0)
      (hgc 0),
    fun k => ⟨hgs k, hg1 k, hgc k, hQ k, hQl k⟩, hg'.comp (tendsto_add_atTop_nat K₁)⟩

end TorsionSide.TorusCut.Neck

end SeibergWitten

end
