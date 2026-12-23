import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SelfSwitch
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CircleFramings
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CrossingChange

/-!
# Exchanges about every knot are trivial

Whether the exchanges in all coordinates about a knot keep the Fenn–Rourke class does not change
under isotopies and changes of parameter, and holds for a knot if it holds for the knot given a
full twist. The twists switch crossings until the knot is the round circle, for which it holds.

## Main results

* `Canon.IsFrameMap.hasTrivialExchanges`
-/

noncomputable section

open Set Function
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- In all coordinates with the given axis exchanges keep the Fenn–Rourke class. -/
def IsTrivialAxis (c : ℝ → E) : Prop :=
  ∀ G : ℝ → ℂ → E, IsFrameMap G → (∀ x, G x 0 = c x) → HasTrivialExchanges G

namespace IsTrivialAxis

variable {c : ℝ → E}

/-- Ambient isotopies keep it. -/
theorem of_isotopy (ψ : AmbientIsotopy) (h : IsTrivialAxis fun t => ψ.toFun 1 (c t)) :
    IsTrivialAxis c := fun G hG hax => by
  have h1 := isFamilyInvariant_hasTrivialExchanges (fun u x w => ψ.toFun u (G x w))
    (ψ.smooth.comp (contDiff_fst.prodMk (hG.contDiff.comp contDiff_snd)))
    fun u _ => hG.isotopy_comp ψ u
  simp only [ψ.map_zero] at h1
  exact h1.2 (h _ (hG.isotopy_comp ψ 1) fun x => by rw [hax])

/-- Changes of parameter keep it. -/
theorem of_reparam (g : CircleReparam) (h : IsTrivialAxis fun t => c (g.toFun t)) :
    IsTrivialAxis c := fun G hG hax => by
  have h1 := isFamilyInvariant_hasTrivialExchanges (fun u x w => G ((g.path u).toFun x) w)
    (hG.contDiff.comp ((g.contDiff_path.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
      contDiff_snd.snd)) fun u _ => hG.comp_reparam (g.path u)
  simp only [CircleReparam.path, Real.smoothTransition.zero, Real.smoothTransition.one, sub_self,
    sub_zero, one_mul, zero_mul, add_zero, zero_add] at h1
  exact h1.2 (h _ (hG.comp_reparam g) fun x => by rw [hax])

/-- It holds for a knot if it holds for the knot given a full twist. -/
theorem of_fullTwist {m : ℤ} (hm : m = 1 ∨ m = -1) (hwall : ∀ t, c t ∉ twistWall)
    (h : IsTrivialAxis fun t => fullTwist m (c t)) : IsTrivialAxis c := fun G hG hax => by
  have hw : ∀ x, G x 0 ∉ twistWall := fun x => by rw [hax]; exact hwall x
  obtain ⟨ρ, δ₀, hρ, hδ₀, hdist⟩ := exists_tube_dist_wall hG hw
  have hoff : ∀ x w, ‖w‖ < ρ → G x w ∉ twistWall := fun x w hw hc =>
    (hdist x w hw.le _ hc).not_gt (by simpa using hδ₀)
  refine HasTrivialExchanges.of_fullTwist hm hG hw (hG.twistTube (k := m) hρ hoff)
    (half_pos hρ) (fun x w hw => ?_) (h _ (hG.twistTube hρ hoff) fun x => ?_)
  · rw [twistTube, discCutoff_of_le hρ hw.le]
  · rw [twistTube, discCutoff_of_le hρ (by simpa using (half_pos hρ).le), hax]

end IsTrivialAxis

/-- Exchanges about the round circle are trivial. -/
theorem isTrivialAxis_circle : IsTrivialAxis HopfPair.horizontalCircle := fun _ hG hax =>
  hasTrivialExchanges_of_axis_circle hG hax

/-- The axis moves along an isotopy of knots. -/
theorem Link.IsIsotopic.isTrivialAxis {L L' : Link} (h : L.IsIsotopic L')
    (hL' : ∀ i, IsTrivialAxis (L'.curve i)) (i : Fin L.numComponents) :
    IsTrivialAxis (L.curve i) := by
  obtain ⟨e, ψ, g, H⟩ := h
  refine IsTrivialAxis.of_isotopy ψ ?_
  simp only [H]
  refine IsTrivialAxis.of_reparam (g i).symm ?_
  simp only [CircleReparam.symm, CircleReparam.toFun_symm]
  exact hL' (e i)

namespace Link

open SlabLink (turnCos)

/-- Switching the crossings at which the lower branch comes first from above one by one proves
the claim for a knot in general position. -/
theorem isTrivialAxis_of_isGeneric {L : Link} (hg : L.IsGeneric) (h1 : L.numComponents = 1)
    (i : Fin L.numComponents) : IsTrivialAxis (L.curve i) := by
  have hsub : ∀ k : Fin L.numComponents, k = i := fun k => Fin.ext (by omega)
  let F : Set ℝ :=
    Prod.snd '' {p : Fin L.numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p}
  obtain ⟨τ, hτ⟩ := exists_turningHeight (hg.finite_doublePoints.image Prod.snd)
    (show F ⊆ Ico 0 1 from image_subset_iff.2 fun p hp => hp.1)
  have hdp : ∀ {s t : ℝ}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → s ≠ t →
      L.shadow i s = L.shadow i t → s ∈ F := fun {s t} hs ht hst e =>
    ⟨(i, s), ⟨hs, (i, t), ht, fun ⟨_, k, hk⟩ => hst <| by
      rw [← Int.fract_eq_self.2 hs, ← Int.fract_eq_self.2 ht, show s = t + k from hk,
        Int.fract_add_intCast], e.symm⟩, rfl⟩
  set g : ℝ → ℝ := fun t => turnCos (τ.toFun t)
  let bad : (ℝ → ℝ) → Set (ℝ × ℝ) := fun f =>
    {p | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧ L.shadow i p.1 = L.shadow i p.2 ∧
      f p.1 < f p.2 ∧ ¬g p.1 < g p.2}
  have hfin : ∀ f, (bad f).Finite := fun f =>
    ((hg.finite_doublePoints.image Prod.snd).prod
      (hg.finite_doublePoints.image Prod.snd)).subset fun p ⟨h₁, h₂, e, hlt, _⟩ =>
        have hne : p.1 ≠ p.2 := fun h => hlt.ne (congrArg f h)
        ⟨hdp h₁ h₂ hne e, hdp h₂ h₁ hne.symm e.symm⟩
  suffices H : ∀ (n : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : Periodic f 1)
      (hsep : L.SeparatesDoublePoints fun _ => f), (bad f).ncard = n →
      IsTrivialAxis ((L.withHeight hg (fun _ => f) (fun _ => hf) (fun _ => hp) hsep).curve i) by
    have hsep : L.SeparatesDoublePoints fun _ t => L.curve i t 2 := fun p q hp hq hs he =>
      L.eq_of_sameParam_of_mem hp hq (L.eq_imp _ _ _ _ (by
        simp only [shadow, Prod.mk.injEq] at hs
        simp only [hsub p.1, hsub q.1] at hs he ⊢
        ext j; fin_cases j; exacts [hs.1, hs.2, he]))
    have := H _ (fun t => L.curve i t 2) (contDiff_euclidean.1 (L.smooth i) 2)
      (fun t => by simp [L.periodic i t]) hsep rfl
    convert this using 1
    funext t
    ext j
    fin_cases j <;> simp [withHeight]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hp hsep hn
    set M := L.withHeight hg (fun _ => f) (fun _ => hf) (fun _ => hp) hsep
    have hM : M.IsGeneric := isGeneric_withHeight
    have hMs : M.shadow = L.shadow := shadow_withHeight
    have hM2 : ∀ t, M.curve i t 2 = f t := fun t => withHeight_apply_two i t
    rcases (bad f).eq_empty_or_nonempty with hb | ⟨⟨s, t⟩, hs, ht, hst, hlt, hbad⟩
    · -- no crossing left to switch: one maximum and one minimum
      have hall : ∀ k : Fin M.numComponents, k = i := hsub
      obtain ⟨K₁, i₁, e₁, hK₁⟩ := exists_isIsotopic_height hM (f := fun _ => g)
        (fun _ => SlabLink.contDiff_turnCos.comp τ.smooth)
        (fun _ t => by simp [g, τ.map_add_one, SlabLink.turnCos_periodic _])
        fun p q hp' hq' hs' hlt' => by
          rw [hMs, hall p.1, hall q.1] at hs'
          rw [hall p.1, hall q.1, hM2, hM2] at hlt'
          by_contra hng
          exact notMem_empty (p.2, q.2) (hb ▸ ⟨hp', hq', hs', hlt', hng⟩)
      obtain ⟨K₂, i₂, e₂, hK₂⟩ := K₁.exists_isIsotopic_reparam fun _ => τ.symm
      have hn2 : K₂.numComponents = 1 := (i₁.trans i₂).numComponents_eq.symm.trans h1
      have i₃ := SlabLink.isIsotopic_unlink K₂ (Equiv.refl _) fun j t => by
        rw [show K₂.curve j t = K₂.curve (e₂ (e₂.symm j)) t by simp, hK₂,
          show e₂.symm j = e₁ (e₁.symm (e₂.symm j)) by simp, hK₁,
          show ((Equiv.refl _ j : Fin K₂.numComponents) : ℕ) = 0 by
            show (j : ℕ) = 0
            have := j.2
            omega]
        simpa [g] using congrArg turnCos
          (show τ.toFun (τ.symm.toFun t) = t from τ.toFun_symm t)
      rw [hn2] at i₃
      exact ((i₁.trans i₂).trans i₃).isTrivialAxis
        (fun k => by rw [CircleFraming.curve_unlink_one]; exact isTrivialAxis_circle) i
    have hne : ¬SameParam (i, s) (i, t) := fun h => by
      have := L.eq_of_sameParam_of_mem (p := (i, s)) (q := (i, t)) hs ht h
      simp only [Prod.mk.injEq, true_and] at this
      exact hlt.ne (congrArg f this)
    obtain ⟨f', m, c, ψ, χ, hf', hp', hfs, hft, hfo, hth, -, hχ, -⟩ :=
      M.exists_twisted_switch hM i hne (hMs ▸ hst) (σ := 1) (.inl rfl)
    simp only [hMs, hM2] at hfs hft hfo
    -- at the other double points the heights are as they were
    have hother : ∀ {x y : ℝ}, x ∈ Ico (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 → x ≠ y →
        L.shadow i x = L.shadow i y → x ≠ s → x ≠ t → f' x = f x := fun {x y} hx hy hxy e h₁ h₂ =>
      hfo x (i, y) (fun h => hxy (congrArg Prod.snd
        (L.eq_of_sameParam_of_mem (p := (i, x)) (q := (i, y)) hx hy h))) e
        (fun h => h₁ (congrArg Prod.snd
          (L.eq_of_sameParam_of_mem (p := (i, x)) (q := (i, s)) hx hs h)))
        fun h => h₂ (congrArg Prod.snd
          (L.eq_of_sameParam_of_mem (p := (i, x)) (q := (i, t)) hx ht h))
    have hst' : s ≠ t := fun e => hlt.ne (congrArg f e)
    have partner : ∀ {x y : ℝ}, x ∈ Ico (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 → x ≠ y →
        L.shadow i x = L.shadow i y → (x = s → y = t) ∧ (x = t → y = s)
            := fun {x y} hx hy hxy e => by
      constructor <;> rintro rfl
      · rcases hg.double (i, x) (i, y) (i, t) hx hy ht e hst with h | h | h
        · exact absurd (congrArg Prod.snd h) hxy
        · exact absurd (congrArg Prod.snd h) hst'
        · exact congrArg Prod.snd h
      · rcases hg.double (i, x) (i, y) (i, s) hx hy hs e hst.symm with h | h | h
        · exact absurd (congrArg Prod.snd h) hxy
        · exact absurd (congrArg Prod.snd h) hst'.symm
        · exact congrArg Prod.snd h
    have horder : ∀ {x y : ℝ}, x ∈ Ico (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 → x ≠ y →
        L.shadow i x = L.shadow i y → (x = s ∧ y = t) ∨ (x = t ∧ y = s) ∨
          (x ≠ s ∧ x ≠ t ∧ f' x = f x ∧ f' y = f y) := fun {x y} hx hy hxy e => by
      by_cases h₁ : x = s
      · exact .inl ⟨h₁, (partner hx hy hxy e).1 h₁⟩
      by_cases h₂ : x = t
      · exact .inr (.inl ⟨h₂, (partner hx hy hxy e).2 h₂⟩)
      · refine .inr (.inr ⟨h₁, h₂, hother hx hy hxy e h₁ h₂,
          hother hy hx hxy.symm e.symm (fun h => ?_) fun h => ?_⟩)
        · exact h₂ ((partner hy hx hxy.symm e.symm).1 h)
        · exact h₁ ((partner hy hx hxy.symm e.symm).2 h)
    have hsep' : L.SeparatesDoublePoints fun _ => f' := fun p q hp₀ hq₀ hs₀ he₀ => by
      refine Prod.ext ((hsub p.1).trans (hsub q.1).symm) ?_
      by_contra hne₀
      rw [hsub p.1, hsub q.1] at hs₀
      rcases horder hp₀ hq₀ hne₀ hs₀ with ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, -, a, b⟩
      · simp only [a, b, hfs, hft] at he₀; exact hlt.ne' he₀
      · simp only [a, b, hfs, hft] at he₀; exact hlt.ne he₀
      · simp only [a, b] at he₀
        exact hne₀ (Prod.ext_iff.1 (hsep (i, p.2) (i, q.2) hp₀ hq₀ hs₀ he₀)).2
    have hcard : (bad f').ncard < n := by
      rw [← hn]
      refine ncard_lt_ncard ⟨fun p ⟨hx, hy, e, hl, hg'⟩ => ?_, fun hh => ?_⟩ (hfin f)
      · have hxy : p.1 ≠ p.2 := fun h => hl.ne (congrArg f' h)
        rcases horder hx hy hxy e with ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, -, a, b⟩
        · rw [a, b, hfs, hft] at hl; exact absurd hl hlt.not_gt
        · rw [a, b] at hg'
          exact absurd ((not_lt.1 hbad).lt_of_ne fun he => hst'
            (hτ (hdp hs ht hst' hst) (hdp ht hs hst'.symm hst.symm) he.symm)) hg'
        · exact ⟨hx, hy, e, a ▸ b ▸ hl, hg'⟩
      · have := (hh (show (s, t) ∈ bad f from ⟨hs, ht, hst, hlt, hbad⟩)).2.2.2.1
        rw [hfs, hft] at this
        exact hlt.not_gt this
    have key := ih _ hcard f' hf' hp' hsep' rfl
    refine IsTrivialAxis.of_isotopy ψ (IsTrivialAxis.of_fullTwist hth.sign hth.notMem_twistWall ?_)
    refine IsTrivialAxis.of_isotopy χ.symm ?_
    convert key using 1
    funext r
    show χ.invFun 1 (fullTwist m ((M.move ψ).curve i r)) = _
    rw [← hχ, χ.left_inv]
    ext j
    fin_cases j <;> simp [M, withHeight]

end Link

/-- Exchanges about every knot keep the Fenn–Rourke class. -/
theorem IsFrameMap.hasTrivialExchanges {G : ℝ → ℂ → E} (hG : IsFrameMap G) :
    HasTrivialExchanges G := by
  let L : Link :=
    { numComponents := 1
      curve := fun _ x => G x 0
      smooth := fun _ => hG.contDiff_axis
      periodic := fun _ => hG.periodic_axis
      deriv_ne_zero := fun _ => hG.deriv_axis_ne_zero
      eq_imp := fun i j s t h => ⟨Subsingleton.elim i j, hG.injective_axis s t h⟩ }
  obtain ⟨L', hi, hL'⟩ := L.exists_isIsotopic_isGeneric
  exact hi.isTrivialAxis
    (fun k => Link.isTrivialAxis_of_isGeneric hL' hi.numComponents_eq.symm k)
    (0 : Fin 1) G hG fun _ => rfl

end Canon
