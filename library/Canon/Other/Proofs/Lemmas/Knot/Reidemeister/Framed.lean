import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Theorem

/-!
# Blackboard framings along a moving link

While the projection of a moving link stays immersed, its blackboard framing moves with it, so it
changes only at cusps, and there by one first move. Hence a function of framed links that is
unchanged by isotopy and by first moves of diagrams depends only on the underlying link.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- Reparametrising the components keeps the blackboard framing. -/
theorem Link.blackboard_isIsotopic_of_reparam {L M : Link}
    (e : Fin L.numComponents ≃ Fin M.numComponents) (h : Fin L.numComponents → CircleReparam)
    (H : ∀ i t, M.curve (e i) ((h i).toFun t) = L.curve i t)
    (hL : ∀ i t, deriv (L.shadow i) t ≠ 0) (hM : ∀ i t, deriv (M.shadow i) t ≠ 0) :
    (L.blackboard hL).IsIsotopic (M.blackboard hM) := by
  refine ⟨e, .refl, h, fun i t => (H i t).symm, fun i => ?_⟩
  have hi : (fun t => M.curve (e i) ((h i).toFun t)) = L.curve i := funext (H i)
  show AreFramingsHomotopic (fun t => M.curve (e i) ((h i).toFun t))
    (fun t => fderiv ℝ (fun x => x) (L.curve i t) (blackboardField (L.curve i) t))
    fun t => blackboardField (M.curve (e i)) ((h i).toFun t)
  simp only [fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq, hi]
  set g := (h i).toFun
  have hg : ∀ t, 0 < deriv g t := (h i).deriv_pos
  have hd : ∀ t, deriv (L.curve i) t = deriv g t • deriv (M.curve (e i)) (g t) := fun t => by
    rw [← hi]
    exact (((M.smooth (e i)).differentiable (by simp) _).hasDerivAt.scomp t
      ((h i).differentiable t).hasDerivAt).deriv
  have hscale : (fun t => blackboardField (M.curve (e i)) (g t)) = normalField (L.curve i)
      (fun t => Real.exp (-Real.log (deriv g t)) * Real.cos 0)
      fun t => Real.exp (-Real.log (deriv g t)) * Real.sin 0 := by
    funext t
    ext m
    fin_cases m <;>
      simp [normalField, blackboardField, hd, Real.exp_neg, Real.exp_log (hg t), (hg t).ne']
  have hzero : blackboardField (L.curve i) = turnedField (L.curve i) fun _ => 0 := by
    funext t
    simp [turnedField, normalField]
  rw [hscale, hzero]
  refine ((Link.isShadowImmersed hL i).areFramingsHomotopic_turnedField (k := 0)
    ((((contDiff_infty_iff_deriv.mp (h i).smooth).2).log fun t => (hg t).ne').neg) (fun t => ?_)
    contDiff_const contDiff_const (by simp) (by simp)).symm
  have hper : deriv g (t + 1) = deriv g t := by
    rw [← deriv_comp_add_const, show (fun x => g (x + 1)) = fun x => g x + 1 from
      funext (h i).map_add_one, deriv_add_const]
  show -Real.log (deriv g (t + 1)) = -Real.log (deriv g t)
  rw [hper]

namespace CurveFamily

variable {F : CurveFamily}

/-- Between times with immersed projections the blackboard framed links are isotopic. -/
theorem blackboard_link_isIsotopic {σ σ' : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1)
    (himm : ∀ τ ∈ uIcc σ σ', ∀ i t, partialParam (F.plane i) (τ, t) ≠ 0)
    (h : ∀ i t, deriv ((F.link hσ).shadow i) t ≠ 0)
    (h' : ∀ i t, deriv ((F.link hσ').shadow i) t ≠ 0) :
    ((F.link hσ).blackboard h).IsIsotopic ((F.link hσ').blackboard h') := by
  let τ : ℝ → ℝ := fun u => σ + Real.smoothTransition u * (σ' - σ)
  have hτu : ∀ u, τ u ∈ uIcc σ σ' := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    simp only [τ, mem_uIcc]
    rcases le_total σ σ' with hle | hle
    · exact .inl ⟨by nlinarith, by nlinarith⟩
    · exact .inr ⟨by nlinarith, by nlinarith⟩
  have hI : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u => uIcc_subset_Icc hσ hσ' (hτu u)
  have himm' : ∀ u i t, deriv ((F.link (hI u)).shadow i) t ≠ 0 := fun u i t =>
    (deriv_link_shadow (hI u) i t).trans_ne (himm _ (hτu u) i t)
  let B : ℝ → SpatialFramedLink := fun u => (F.link (hI u)).blackboard (himm' u)
  have hτs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (τ p.1, p.2) :=
    (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const)).prodMk contDiff_snd
  have hfield : ∀ u (i : Fin F.numComponents) t, (B u).framing i t =
      !₂[-(partialParam (F.plane i) (τ u, t)).2, (partialParam (F.plane i) (τ u, t)).1, 0] := by
    intro u i t
    have hd := (F.link (hI u)).deriv_shadow i t
    rw [deriv_link_shadow] at hd
    simp [B, Link.blackboard, blackboardField, hd]
  have hB : ∀ u v (hv : v ∈ Icc (0 : ℝ) 1) (hv' : ∀ i t, deriv ((F.link hv).shadow i) t ≠ 0)
      (i : Fin F.numComponents), τ u = v → (B u).curve i = ((F.link hv).blackboard hv').curve i ∧
        (B u).framing i = ((F.link hv).blackboard hv').framing i := by
    rintro u v hv hv' i rfl
    exact ⟨rfl, rfl⟩
  refine SpatialFramedLink.isIsotopic_of_family (Equiv.refl _)
    (H := fun i u => (B u).curve i) (W := fun i u => (B u).framing i) (fun i => ?_) (fun i => ?_)
    (fun i u => (B u).periodic i) (fun i u => (B u).deriv_ne_zero i) (fun u => (B u).eq_imp)
    (fun i u => (B u).isFraming i) (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_
  · change Fin F.numComponents at i
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [((F.contDiff_plane i).comp hτs).fst, ((F.contDiff_plane i).comp hτs).snd,
      (F.contDiff_height i).comp hτs]
  · change Fin F.numComponents at i
    have hp := (contDiff_partialParam (F.contDiff_plane i)).comp hτs
    refine contDiff_euclidean.2 fun j => ?_
    simp only [Function.uncurry_def, hfield]
    fin_cases j
    exacts [hp.snd.neg, hp.fst, contDiff_const]
  · exact (hB 0 σ hσ h i (by simp [τ])).1
  · exact (hB 0 σ hσ h i (by simp [τ])).2
  · exact (hB 1 σ' hσ' h' i (by simp [τ])).1
  · exact (hB 1 σ' hσ' h' i (by simp [τ])).2

/-- The values of `g` at all immersed times near a cusp agree. -/
theorem IsCuspAt.eventually_eq {V : Sort*} (g : SpatialFramedLink → V)
    (iso : ∀ F G, F.IsIsotopic G → g F = g G)
    (move : ∀ (D D' : LinkDiagram) F G, D.IsReidemeisterOne D' → D.RepresentsFramed F →
      D'.RepresentsFramed G → g F = g G)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) {x : Fin F.numComponents × ℝ} (h : F.IsCuspAt τ₀ x) :
    ∃ v, ∀ᶠ τ in 𝓝 τ₀, ∀ (hτ : τ ∈ Icc (0 : ℝ) 1)
      (hi : ∀ i t, deriv ((F.link hτ).shadow i) t ≠ 0), g ((F.link hτ).blackboard hi) = v := by
  obtain ⟨η, κ, σ, hσ, D₀, hη, hball, hσb, hσside, hD₀, hgen, hside⟩ :=
    h.exists_isReidemeisterOne hτ₀
  refine ⟨g ((F.link hσ).blackboard hD₀.1.immersed), ?_⟩
  filter_upwards [Metric.ball_mem_nhds τ₀ hη] with τ hτb hτ hi
  have hne : τ ≠ τ₀ := fun e => by
    subst e
    exact hi x.1 x.2 ((deriv_link_shadow hτ x.1 x.2).trans h.eq_zero)
  have hgenτ := hgen τ hτb hτ hne
  obtain ⟨D, hD⟩ := hgenτ.exists_isProjectionOf
  rcases le_or_gt 0 (κ * (τ - τ₀)) with hs | hs
  · refine iso _ _ (blackboard_link_isIsotopic hτ hσ (fun u hu i t => ?_) _ _)
    have hub : u ∈ Metric.ball τ₀ η := by
      rw [Real.ball_eq_Ioo] at hτb hσb ⊢
      rcases mem_uIcc.1 hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [⟨by linarith [hτb.1], by linarith [hσb.2]⟩, ⟨by linarith [hσb.1], by linarith [hτb.2]⟩]
    have hune : u ≠ τ₀ := fun e => by
      subst e
      have hτpos : 0 < κ * (τ - u) :=
        hs.lt_of_ne fun e => hne (by
          have hκ : κ ≠ 0 := left_ne_zero_of_mul hσside.ne'
          linarith [(mul_eq_zero.1 e.symm).resolve_left hκ])
      rcases mem_uIcc.1 hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases lt_trichotomy κ 0 with hk | hk | hk
      all_goals first
        | exact absurd hσside (by rw [hk]; simp)
        | nlinarith
    rw [← deriv_link_shadow (hball hub)]
    exact (hgen u hub (hball hub) hune).immersed i t
  · exact move D D₀ _ _ ((hside τ hτb hτ D hD).2 hs) ⟨_, hD, SpatialFramedLink.isIsotopic_refl _⟩
      ⟨_, hD₀, SpatialFramedLink.isIsotopic_refl _⟩

end CurveFamily

namespace SpatialFramedLink

open CurveFamily in
/-- A function that isotopies of framed links and first moves of diagrams leave unchanged depends
only on the isotopy type of the underlying link. -/
theorem eq_of_isIsotopic_toLink {V : Sort*} (g : SpatialFramedLink → V)
    (iso : ∀ F G, F.IsIsotopic G → g F = g G)
    (move : ∀ (D D' : LinkDiagram) F G, D.IsReidemeisterOne D' → D.RepresentsFramed F →
      D'.RepresentsFramed G → g F = g G)
    {A B : SpatialFramedLink} (h : A.toLink.IsIsotopic B.toLink) : g A = g B := by
  obtain ⟨D, hDA⟩ := A.exists_representsFramed
  obtain ⟨D', hD'B⟩ := B.exists_representsFramed
  have hM := hDA.represents
  obtain ⟨M, hMp, hMA⟩ := hDA
  obtain ⟨M', hM'p, hM'B⟩ := hD'B
  obtain ⟨e, ψ, r, H⟩ := (hMA.toLink.trans h).trans hM'B.toLink.symm
  change Fin M.numComponents ≃ Fin M'.numComponents at e
  set F := CurveFamily.ofIsotopy M ψ
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have H₀ : ∀ i t, (F.link h₀).curve (Equiv.refl _ i) (CircleReparam.id.toFun t) =
      M.curve i t := fun i t => (link_ofIsotopy_curve M ψ h₀ i t).trans (ψ.map_zero _)
  have H₁ : ∀ j t, (F.link h₁).curve (e.symm j) (((r (e.symm j)).symm).toFun t) =
      M'.curve j t := fun j t => by
    refine (link_ofIsotopy_curve M ψ h₁ _ _).trans ((H _ _).trans ?_)
    show M'.curve (e (e.symm j)) _ = _
    rw [e.apply_symm_apply]
    exact congrArg _ ((r (e.symm j)).toFun_symm t)
  obtain ⟨G, hG, hG₀, hG₁⟩ := F.exists_isInGeneralPosition
    (hMp.1.of_reparam (h := fun _ => .id) H₀) (hM'p.1.of_reparam H₁)
  let P : ℝ → Prop := fun τ => ∀ᶠ σ in 𝓝 τ, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hi : ∀ i t, deriv ((G.link hσ).shadow i) t ≠ 0), g ((G.link hσ).blackboard hi) = g A
  -- near every time the immersed times have one value
  have hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ v, ∀ᶠ σ in 𝓝 τ, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1)
      (hi : ∀ i t, deriv ((G.link hσ).shadow i) t ≠ 0), g ((G.link hσ).blackboard hi) = v := by
    intro τ hτ
    have regular : (∀ i t, partialParam (G.plane i) (τ, t) ≠ 0) → ∃ v, ∀ᶠ σ in 𝓝 τ,
        ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (hi : ∀ i t, deriv ((G.link hσ).shadow i) t ≠ 0),
          g ((G.link hσ).blackboard hi) = v := fun himm => by
      obtain ⟨η, hη, hev⟩ := Metric.eventually_nhds_iff_ball.1 <| eventually_immersed (F := G)
        (τ₀ := τ) (Q := fun _ => True) fun i t _ =>
          ((contDiff_partialParam (G.contDiff_plane i)).continuous.continuousAt.eventually_ne
            (himm i t)).mono fun z hz _ => hz
      refine ⟨g ((G.link hτ).blackboard fun i t =>
          (deriv_link_shadow hτ i t).trans_ne (himm i t)), ?_⟩
      filter_upwards [Metric.ball_mem_nhds τ hη] with σ hσb hσ hi
      refine iso _ _ (blackboard_link_isIsotopic hσ hτ (fun u hu => hev u ?_ trivial) _ _)
      rw [Real.ball_eq_Ioo] at hσb ⊢
      rcases mem_uIcc.1 hu with ⟨a, b⟩ | ⟨a, b⟩
      exacts [⟨by linarith [hσb.1], by linarith⟩, ⟨by linarith, by linarith [hσb.2]⟩]
    rcases hG τ hτ with hgen | ⟨hτ', ⟨x, hx⟩ | ⟨a, b, hab⟩ | ⟨a, b, c, habc⟩⟩
    · exact regular fun i t => by rw [← deriv_link_shadow hτ]; exact hgen.immersed i t
    · exact hx.eventually_eq g iso move hτ'
    · exact regular hab.immersed
    · exact regular habc.immersed
  have himmersed : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ U ∈ 𝓝 τ, ∃ σ ∈ U, ∃ hσ : σ ∈ Icc (0 : ℝ) 1,
      ∀ i t, deriv ((G.link hσ).shadow i) t ≠ 0 := by
    intro τ hτ U hU
    rcases hG τ hτ with hgen | ⟨hτ', ⟨x, hx⟩ | ⟨a, b, hab⟩ | ⟨a, b, c, habc⟩⟩
    · exact ⟨τ, mem_of_mem_nhds hU, hτ, hgen.immersed⟩
    · obtain ⟨η, -, -, -, -, hη, hball, -, -, -, hgen, -⟩ := hx.exists_isReidemeisterOne hτ'
      obtain ⟨σ, ⟨hσb, hσU⟩, hσne⟩ := (inter_mem (nhdsWithin_le_nhds (inter_mem
        (Metric.ball_mem_nhds τ hη) hU)) self_mem_nhdsWithin :
        (Metric.ball τ η ∩ U) ∩ {τ}ᶜ ∈ 𝓝[≠] τ) |> Filter.nonempty_of_mem
      exact ⟨σ, hσU, hball hσb, (hgen σ hσb (hball hσb) hσne).immersed⟩
    · exact ⟨τ, mem_of_mem_nhds hU, hτ, fun i t =>
        (deriv_link_shadow hτ i t).trans_ne (hab.immersed i t)⟩
    · exact ⟨τ, mem_of_mem_nhds hU, hτ, fun i t =>
        (deriv_link_shadow hτ i t).trans_ne (habc.immersed i t)⟩
  have hP : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1] τ, P τ ↔ P σ := by
    intro τ hτ
    obtain ⟨v, hv⟩ := hloc τ hτ
    have hv' := eventually_eventually_nhds.2 hv
    filter_upwards [nhdsWithin_le_nhds hv', self_mem_nhdsWithin] with σ hσ hσI
    have key : ∀ ρ ∈ Icc (0 : ℝ) 1, (∀ᶠ σ in 𝓝 ρ, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1)
        (hi : ∀ i t, deriv ((G.link hσ).shadow i) t ≠ 0),
          g ((G.link hσ).blackboard hi) = v) → (P ρ ↔ v = g A) := by
      refine fun ρ hρ hev => ⟨fun hPρ => ?_, fun e => hev.mono fun σ h hσ hi => (h hσ hi).trans e⟩
      obtain ⟨s, ⟨hs₁, hs₂⟩, hsI, hsi⟩ := himmersed ρ hρ _ (inter_mem hev hPρ)
      exact (hs₁ hsI hsi).symm.trans (hs₂ hsI hsi)
    exact (key τ hτ hv).trans (key σ hσI hσ).symm
  have hstart : P 0 := by
    obtain ⟨v, hv⟩ := hloc 0 h₀
    refine hv.mono fun σ h hσ hi => (h hσ hi).trans ?_
    have hi₀ : ∀ i t, deriv ((G.link h₀).shadow i) t ≠ 0 :=
      (hG₀ ▸ hMp.1.of_reparam (h := fun _ => .id) H₀ : (G.link h₀).IsGeneric).immersed
    rw [← hv.self_of_nhds h₀ hi₀]
    refine (iso _ _ ?_).trans (iso _ _ hMA)
    refine SpatialFramedLink.IsIsotopic.symm ?_
    have := Link.blackboard_isIsotopic_of_reparam (L := M) (M := F.link h₀) (Equiv.refl _)
      (fun _ => .id) H₀ hMp.1.immersed (hMp.1.of_reparam (h := fun _ => .id) H₀).immersed
    convert this using 2
  have hend := ((isPreconnected_Icc.induction₂ (fun σ τ => P σ ↔ P τ) hP
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) h₀ h₁).1 hstart).self_of_nhds
      h₁
  have hi₁ : ∀ i t, deriv ((G.link h₁).shadow i) t ≠ 0 :=
    (hG₁ ▸ hM'p.1.of_reparam H₁ : (G.link h₁).IsGeneric).immersed
  rw [← hend hi₁, ← iso _ _ hM'B]
  have := Link.blackboard_isIsotopic_of_reparam (L := M') (M := F.link h₁) e.symm
    (fun j => (r (e.symm j)).symm) H₁ hM'p.1.immersed (hM'p.1.of_reparam H₁).immersed
  refine (iso _ _ ?_).symm
  convert this using 2

end SpatialFramedLink

end Canon

end
