import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.InnerRuns
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.VisitRuns
import Canon.Other.Proofs.Lemmas.Topology.PersistentCrossing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Crossings between runs through a resting disc

In a sweep that rests outside a disc two runs through it keep their ends. If at the beginning one
passes over the other at one crossing only, then at the end it passes over it somewhere.

## Main results

* `LinkCobordism.Sweep.exists_isOnRun_over`.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

/-- A point of space as a point of the plane and a height. -/
private def planeHeight : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ := fun v => ((v 0, v 1), v 2)

private theorem continuous_planeHeight : Continuous planeHeight := by
  unfold planeHeight; fun_prop

private theorem planeHeight_injective : Injective planeHeight := fun v w h => by
  obtain ⟨h₀, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 h₀
  ext k; fin_cases k <;> assumption

namespace Link

variable {L : Link} {U : Set (ℝ × ℝ)} {x y : EuclideanSpace ℝ (Fin 3)}

/-- A parametrised run through a region. -/
private def IsRunAt (L : Link) (U : Set (ℝ × ℝ)) (x y : EuclideanSpace ℝ (Fin 3))
    (i : Fin L.numComponents) (s δ : ℝ) : Prop :=
  0 < δ ∧ L.curve i s = x ∧ L.curve i (s + δ) = y ∧ L.shadow i s ∉ U ∧
    L.shadow i (s + δ) ∉ U ∧ ∀ u ∈ Ioo s (s + δ), L.shadow i u ∈ U

/-- A run between two points stays short of a period. -/
private theorem IsRunAt.lt_one {i : Fin L.numComponents} {s δ : ℝ}
    (h : L.IsRunAt U x y i s δ) (hxy : x ≠ y) : δ < 1 := by
  obtain ⟨hδ, hx, hy, hsU, -, hin⟩ := h
  rcases lt_trichotomy δ 1 with h | rfl | h
  · exact h
  · exact absurd (hx.symm.trans ((L.curve_add_int i s 1).symm.trans
      (by rw [Int.cast_one]; exact hy))) hxy
  · refine absurd ?_ hsU
    rw [← L.shadow_add_int i s 1]
    exact hin _ ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- The parametrisations of one run differ by a period. -/
private theorem IsRunAt.unique {i i' : Fin L.numComponents} {s δ s' δ' : ℝ}
    (h : L.IsRunAt U x y i s δ) (h' : L.IsRunAt U x y i' s' δ') (hxy : x ≠ y) :
    i' = i ∧ δ' = δ ∧ ∃ n : ℤ, s' = s + n := by
  obtain ⟨hl, hl'⟩ := And.intro (h.lt_one hxy) (h'.lt_one hxy)
  obtain ⟨e, n, hn⟩ := L.eq_imp _ _ _ _ (h'.2.1.trans h.2.1.symm)
  obtain ⟨-, m, hm⟩ := L.eq_imp _ _ _ _ (h'.2.2.1.trans h.2.2.1.symm)
  have hdiff : ((n - m : ℤ) : ℝ) = δ' - δ := by push_cast; linarith
  have h₁ : ((-1 : ℤ) : ℝ) < ((n - m : ℤ) : ℝ) := by
    push_cast at hdiff ⊢; linarith [h'.1]
  have h₂ : ((n - m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast at hdiff ⊢; linarith [h.1]
  rw [Int.cast_lt] at h₁ h₂
  obtain rfl : n = m := by omega
  exact ⟨e, by push_cast at hdiff; linarith, -n, by push_cast; linarith⟩

private theorem IsRunAt.eq {i i' : Fin L.numComponents} {s δ s' δ' : ℝ}
    (h : L.IsRunAt U x y i s δ) (h' : L.IsRunAt U x y i' s' δ') (hxy : x ≠ y) (θ : ℝ) :
    L.curve i' (s' + θ * δ') = L.curve i (s + θ * δ) := by
  obtain ⟨rfl, rfl, n, rfl⟩ := h.unique h' hxy
  rw [add_right_comm, L.curve_add_int]

private theorem IsRunAt.isOnRun {i : Fin L.numComponents} {s δ θ : ℝ}
    (h : L.IsRunAt U x y i s δ) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    L.IsOnRun U (i, s + θ * δ) x y := by
  obtain ⟨hδ, hx, hy, hsU, heU, hin⟩ := h
  exact ⟨s, δ, hδ, hx, hy, hsU, heU, hin, lt_add_of_pos_right s (mul_pos hθ.1 hδ),
    by nlinarith [hθ.2]⟩

end Link

namespace LinkCobordism.Sweep

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b r : ℝ} {c : ℝ × ℝ}
  (γ : T.Sweep a b L L')
  (hrest : ∀ τ ∈ Icc a b, ∀ z, ((z 0, z 1) : ℝ × ℝ) ∉ openRoundDisc c r →
    (z ∈ (γ.link τ).image ↔ z ∈ L.image))
  (htrans : ∀ τ ∈ Icc a b, ∀ i s, (((γ.link τ).shadow i s).1 - c.1) ^ 2 +
    (((γ.link τ).shadow i s).2 - c.2) ^ 2 = r ^ 2 → (γ.link τ).radialSpeed c i s ≠ 0)
  {x y : EuclideanSpace ℝ (Fin 3)}

include hrest htrans in
/-- A run followed through a sweep, as a family of paths parametrised by the unit interval. -/
private theorem exists_runFamily (hxy : x ≠ y)
    (hrun : L.RunsThrough (openRoundDisc c r) x y) :
    ∃ G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn G (Icc a b ×ˢ univ) ∧
      ∀ τ ∈ Icc a b, ∃ i s δ, (γ.link τ).IsRunAt (openRoundDisc c r) x y i s δ ∧
        ∀ θ, G (τ, θ) = (γ.link τ).curve i (s + θ * δ) := by
  have hall : ∀ τ, ∃ g : ℝ → EuclideanSpace ℝ (Fin 3), τ ∈ Icc a b →
      ∃ i s δ, (γ.link τ).IsRunAt (openRoundDisc c r) x y i s δ ∧
        ∀ θ, g θ = (γ.link τ).curve i (s + θ * δ) := fun τ => by
    by_cases hτ : τ ∈ Icc a b
    · obtain ⟨i, s, δ, h⟩ := (γ.runsThrough_link_iff hrest htrans hxy hτ).2 hrun
      exact ⟨_, fun _ => ⟨i, s, δ, h, fun θ => rfl⟩⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose g hg using hall
  refine ⟨fun p => g p.1 p.2, ?_, hg⟩
  rintro ⟨τ₀, θ₀⟩ ⟨hτ₀, -⟩
  obtain ⟨i₀, s₀, δ₀, h₀, -⟩ := hg τ₀ hτ₀
  obtain ⟨j, rfl⟩ := (γ.component τ₀).surjective i₀
  have hl := h₀.lt_one hxy
  obtain ⟨hδ, hx, hy, hsU, heU, -⟩ := id h₀
  have hmem : ∀ u, (γ.link τ₀).shadow (γ.component τ₀ j) u ∉ openRoundDisc c r → ∀ τ ∈ Icc a b,
      (γ.link τ₀).curve (γ.component τ₀ j) u ∈ (γ.link τ).image := fun u hu τ hτ =>
    (hrest τ hτ _ hu).2 ((hrest τ₀ hτ₀ _ hu).1 (mem_iUnion.2 ⟨_, u, rfl⟩))
  obtain ⟨σ, hσ, hσx⟩ := γ.exists_param hτ₀ (fun τ hτ => hx ▸ hmem _ hsU τ hτ) hx
  obtain ⟨ρ, hρ, hρy⟩ := γ.exists_param hτ₀ (fun τ hτ => hy ▸ hmem _ heU τ hτ) hy
  have hloc : ∀ᶠ τ in 𝓝[Icc a b] τ₀, ∀ θ, g τ θ =
      (γ.link τ).curve (γ.component τ j) (σ τ + θ * (ρ τ - σ τ)) := by
    filter_upwards [self_mem_nhdsWithin, hσx, hρy, (hρ.sub hσ).eventually
      (Ioo_mem_nhds (show (0 : ℝ) < s₀ + δ₀ - s₀ by linarith)
        (show s₀ + δ₀ - s₀ < 1 by linarith))] with τ hτ hσx hρy hgap θ
    obtain ⟨k, sk, dk, hk, hgk⟩ := hg τ hτ
    have hl := hk.lt_one hxy
    obtain ⟨hd, hxk, hyk, -⟩ := id hk
    rw [hgk]
    obtain ⟨e, n, hn⟩ := (γ.link τ).eq_imp _ _ _ _ (hσx.trans hxk.symm)
    obtain ⟨-, m, hm⟩ := (γ.link τ).eq_imp _ _ _ _ (hρy.trans hyk.symm)
    have hdiff : ((n - m : ℤ) : ℝ) = (ρ τ - σ τ) - dk := by push_cast; linarith
    have h₁ : ((-1 : ℤ) : ℝ) < ((n - m : ℤ) : ℝ) := by
      push_cast at hdiff ⊢; linarith [hgap.1]
    have h₂ : ((n - m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast at hdiff ⊢; linarith [hgap.2]
    rw [Int.cast_lt] at h₁ h₂
    obtain rfl : n = m := by omega
    rw [← e, show sk + θ * dk = σ τ + θ * (ρ τ - σ τ) + n by
      push_cast at hdiff
      linear_combination hn + θ * hdiff, (γ.link τ).curve_add_int]
  have hfst : Tendsto Prod.fst (𝓝[Icc a b ×ˢ univ] (τ₀, θ₀)) (𝓝[Icc a b] τ₀) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.1
  refine ContinuousWithinAt.congr_of_eventuallyEq (f :=
    fun p : ℝ × ℝ => (γ.link p.1).curve (γ.component p.1 j) (σ p.1 + p.2 * (ρ p.1 - σ p.1)))
    ?_ ((hfst.eventually hloc).mono fun p hp => hp p.2)
    (hloc.self_of_nhdsWithin hτ₀ θ₀)
  have hσ₀ : Tendsto σ (𝓝[Icc a b] τ₀) (𝓝 (σ τ₀)) ∧ Tendsto ρ (𝓝[Icc a b] τ₀) (𝓝 (ρ τ₀)) :=
    ⟨tendsto_nhds_unique (tendsto_pure_nhds σ τ₀) (hσ.mono_left (pure_le_nhdsWithin hτ₀)) ▸ hσ,
      tendsto_nhds_unique (tendsto_pure_nhds ρ τ₀) (hρ.mono_left (pure_le_nhdsWithin hτ₀)) ▸ hρ⟩
  refine ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => (γ.link p.1).curve (γ.component p.1 j) p.2)
    (f := fun p : ℝ × ℝ => (p.1, σ p.1 + p.2 * (ρ p.1 - σ p.1)))
    (γ.continuousOn j _ ⟨hτ₀, mem_univ _⟩) (continuousWithinAt_fst.prodMk ?_)
    fun p hp => ⟨hp.1, mem_univ _⟩
  exact (hσ₀.1.comp hfst).add
    (continuousWithinAt_snd.tendsto.mul ((hσ₀.2.comp hfst).sub (hσ₀.1.comp hfst)))

variable {x' y' : EuclideanSpace ℝ (Fin 3)} {p q : Fin L.numComponents × ℝ}

include hrest htrans in
/-- **Crossings between runs persist.** If a run passes over another at one crossing only, then
at the end of a sweep that rests outside the disc the runs with the same ends have a crossing
at which the first is over the second. -/
theorem exists_isOnRun_over (hxy : x ≠ y) (hxy' : x' ≠ y')
    (hP : L.IsOnRun (openRoundDisc c r) p x y) (hQ : L.IsOnRun (openRoundDisc c r) q x' y')
    (hsh : L.shadow p.1 p.2 = L.shadow q.1 q.2) (hlt : L.curve q.1 q.2 2 < L.curve p.1 p.2 2)
    (hcross : Link.planeCross (deriv (L.shadow p.1) p.2) (deriv (L.shadow q.1) q.2) ≠ 0)
    (huniq : ∀ p' q' : Fin L.numComponents × ℝ, L.IsOnRun (openRoundDisc c r) p' x y →
      L.IsOnRun (openRoundDisc c r) q' x' y' → L.shadow p'.1 p'.2 = L.shadow q'.1 q'.2 →
      L.curve q'.1 q'.2 2 < L.curve p'.1 p'.2 2 →
        L.curve p'.1 p'.2 = L.curve p.1 p.2 ∧ L.curve q'.1 q'.2 = L.curve q.1 q.2)
    (hsep : ∀ v ∈ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ w ∈ ({x', y'} : Set (EuclideanSpace ℝ (Fin 3))),
        ((v 0, v 1) : ℝ × ℝ) ≠ (w 0, w 1)) :
    ∃ p' q' : Fin L'.numComponents × ℝ, L'.IsOnRun (openRoundDisc c r) p' x y ∧
      L'.IsOnRun (openRoundDisc c r) q' x' y' ∧ L'.shadow p'.1 p'.2 = L'.shadow q'.1 q'.2 ∧
      L'.curve q'.1 q'.2 2 < L'.curve p'.1 p'.2 2 := by
  obtain ⟨G, hG, hGr⟩ := γ.exists_runFamily hrest htrans hxy hP.runsThrough
  obtain ⟨G', hG', hGr'⟩ := γ.exists_runFamily hrest htrans hxy' hQ.runsThrough
  set Φ : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
    planeHeight (G (z.1, z.2.1)) - planeHeight (G' (z.1, z.2.2)) with hΦdef
  have hends : ∀ {τ θ}, τ ∈ Icc a b → θ ∈ Icc (0 : ℝ) 1 → θ ∉ Ioo (0 : ℝ) 1 →
      G (τ, θ) ∈ ({x, y} : Set _) ∧ G' (τ, θ) ∈ ({x', y'} : Set _) := fun {τ θ} hτ hθ hno => by
    obtain ⟨i, s, δ, h, hg⟩ := hGr τ hτ
    obtain ⟨i', s', δ', h', hg'⟩ := hGr' τ hτ
    rw [hg, hg']
    obtain rfl | rfl : θ = 0 ∨ θ = 1 := by
      rcases hθ.1.eq_or_lt with e | e
      · exact .inl e.symm
      · exact .inr (hθ.2.eq_or_lt.resolve_right fun e' => hno ⟨e, e'⟩)
    · simp [h.2.1, h'.2.1]
    · simp [h.2.2.1, h'.2.2.1]
  have hU : ∀ v ∈ ({x, y, x', y'} : Set (EuclideanSpace ℝ (Fin 3))),
      ((v 0, v 1) : ℝ × ℝ) ∉ openRoundDisc c r := by
    obtain ⟨_, _, _, -, hx, hy, hsU, heU, -⟩ := hP.runsThrough
    obtain ⟨_, _, _, -, hx', hy', hsU', heU', -⟩ := hQ.runsThrough
    rintro v (rfl | rfl | rfl | rfl)
    · exact hx ▸ hsU
    · exact hy ▸ heU
    · exact hx' ▸ hsU'
    · exact hy' ▸ heU'
  have hedge : ∀ τ ∈ Icc a b, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      z ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → (Φ (τ, z)).1 ≠ 0 := fun τ hτ z hz hno h0 => by
    obtain ⟨i, s, δ, h, hg⟩ := hGr τ hτ
    obtain ⟨i', s', δ', h', hg'⟩ := hGr' τ hτ
    have he : (planeHeight (G (τ, z.1))).1 = (planeHeight (G' (τ, z.2))).1 := sub_eq_zero.1 h0
    by_cases h₁ : z.1 ∈ Ioo (0 : ℝ) 1 <;> by_cases h₂ : z.2 ∈ Ioo (0 : ℝ) 1
    · exact hno ⟨h₁, h₂⟩
    · refine hU (G' (τ, z.2)) ?_ (show (planeHeight (G' (τ, z.2))).1 ∈ _ from he ▸ ?_)
      · rcases (hends hτ hz.2 h₂).2 with e | e <;> simp [show G' (τ, z.2) = _ from e]
      · rw [hg]
        exact (h.isOnRun h₁).shadow_mem
    · refine hU (G (τ, z.1)) ?_ (show (planeHeight (G (τ, z.1))).1 ∈ _ from he.symm ▸ ?_)
      · rcases (hends hτ hz.1 h₁).1 with e | e <;> simp [show G (τ, z.1) = _ from e]
      · rw [hg']
        exact (h'.isOnRun h₂).shadow_mem
    · exact hsep _ (hends hτ hz.1 h₁).1 _ (hends hτ hz.2 h₂).2 he
  have hne : ∀ τ ∈ Icc a b, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Φ (τ, z) ≠ 0 :=
    fun τ hτ z hz h0 => by
      obtain ⟨h₁, h₂⟩ : z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 :=
        not_not.1 fun hno => hedge τ hτ z hz hno (congrArg Prod.fst h0)
      obtain ⟨i, s, δ, h, hg⟩ := hGr τ hτ
      obtain ⟨i', s', δ', h', hg'⟩ := hGr' τ hτ
      have he : G (τ, z.1) = G' (τ, z.2) := planeHeight_injective (sub_eq_zero.1 h0)
      rw [hg, hg'] at he
      obtain ⟨rfl, -⟩ := ((h.isOnRun h₁).of_curve_eq (q := (i', s' + z.2 * δ')) he.symm).unique
        (h'.isOnRun h₂)
      exact hsep x (by simp) x (by simp) rfl
  -- the beginning
  obtain ⟨sp, δp, hδp, hpx, hpy, hpsU, hpeU, hpin, hp⟩ := id hP
  obtain ⟨sq, δq, hδq, hqx, hqy, hqsU, hqeU, hqin, hq⟩ := id hQ
  have hp' : L.IsRunAt (openRoundDisc c r) x y p.1 sp δp :=
    ⟨hδp, hpx, hpy, hpsU, hpeU, hpin⟩
  have hq' : L.IsRunAt (openRoundDisc c r) x' y' q.1 sq δq :=
    ⟨hδq, hqx, hqy, hqsU, hqeU, hqin⟩
  have ha := left_mem_Icc.2 γ.le
  have hstart : ∀ {u v : EuclideanSpace ℝ (Fin 3)} {k : Fin L.numComponents} {s δ : ℝ}
      {H : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}, L.IsRunAt (openRoundDisc c r) u v k s δ → u ≠ v →
      (∃ i' s' δ', (γ.link a).IsRunAt (openRoundDisc c r) u v i' s' δ' ∧
        ∀ θ, H (a, θ) = (γ.link a).curve i' (s' + θ * δ')) →
      ∀ θ, H (a, θ) = L.curve k (s + θ * δ) := by
    rintro u v k s δ H ⟨hδ, hu, hv, hsU, heU, hin⟩ huv ⟨i', s', δ', h, hg⟩ θ
    have hk : (γ.link a).IsRunAt (openRoundDisc c r) u v (γ.component a k) s δ := by
      refine ⟨hδ, (γ.start_eq k s).trans hu, (γ.start_eq k _).trans hv, ?_, ?_, fun w hw => ?_⟩
      · rwa [Link.shadow, γ.start_eq]
      · rwa [Link.shadow, γ.start_eq]
      · rw [Link.shadow, γ.start_eq]; exact hin w hw
    rw [hg, hk.eq h huv, γ.start_eq]
  have hGa := hstart hp' hxy (hGr a ha)
  have hGa' := hstart hq' hxy' (hGr' a ha)
  set θ₀ : ℝ × ℝ := ((p.2 - sp) / δp, (q.2 - sq) / δq) with hθ₀def
  have hθp : sp + θ₀.1 * δp = p.2 := by rw [hθ₀def]; field_simp; ring
  have hθq : sq + θ₀.2 * δq = q.2 := by rw [hθ₀def]; field_simp; ring
  have hθ₀ : θ₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
    ⟨⟨div_pos (sub_pos.2 hp.1) hδp, (div_lt_one hδp).2 (by linarith [hp.2])⟩,
      div_pos (sub_pos.2 hq.1) hδq, (div_lt_one hδq).2 (by linarith [hq.2])⟩
  have hΦa : ∀ z : ℝ × ℝ, Φ (a, z) = (L.shadow p.1 (sp + z.1 * δp) -
      L.shadow q.1 (sq + z.2 * δq),
      L.curve p.1 (sp + z.1 * δp) 2 - L.curve q.1 (sq + z.2 * δq) 2) := fun z => by
    simp [hΦdef, hGa, hGa', planeHeight, Link.shadow]
  -- the derivative there
  set V := deriv (L.shadow p.1) p.2 with hV
  set W := deriv (L.shadow q.1) q.2 with hW
  let A₀ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (δp • V) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (δq • W)
  have hA₀ : ∀ z : ℝ × ℝ, A₀ z = z.1 • (δp • V) - z.2 • (δq • W) := fun z => by simp [A₀]
  have hker : Injective A₀ := (injective_iff_map_eq_zero _).2 fun z hz => by
    rw [hA₀] at hz
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hz
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at e₁ e₂
    have hd : V.1 * W.2 - V.2 * W.1 ≠ 0 := hcross
    have z₁ : z.1 * δp * (V.1 * W.2 - V.2 * W.1) = 0 := by linear_combination W.2 * e₁ - W.1 * e₂
    have z₂ : z.2 * δq * (V.1 * W.2 - V.2 * W.1) = 0 := by linear_combination V.2 * e₁ - V.1 * e₂
    simp only [mul_eq_zero, hδp.ne', hδq.ne', hd, or_false] at z₁ z₂
    exact Prod.ext z₁ z₂
  let A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo A₀.toLinearMap hker).toContinuousLinearEquiv
  have hA : HasFDerivAt (fun z => (Φ (a, z)).1) (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) θ₀ := by
    have hder : ∀ (i : Fin L.numComponents) (u : ℝ),
        HasDerivAt (L.shadow i) (deriv (L.shadow i) u) u := fun i u =>
      ((L.contDiff_shadow_infty i).differentiable (by simp) u).hasDerivAt
    have e₁ : HasFDerivAt (fun z : ℝ × ℝ => L.shadow p.1 (sp + z.1 * δp))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (δp • V)) θ₀ := by
      have := (hder p.1 (sp + θ₀.1 * δp)).hasFDerivAt.comp θ₀
        (((hasFDerivAt_fst (𝕜 := ℝ) (p := θ₀)).mul_const δp).const_add sp)
      refine this.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
      rw [hθp]; simp [hV, smul_smul, mul_comm]
    have e₂ : HasFDerivAt (fun z : ℝ × ℝ => L.shadow q.1 (sq + z.2 * δq))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (δq • W)) θ₀ := by
      have := (hder q.1 (sq + θ₀.2 * δq)).hasFDerivAt.comp θ₀
        (((hasFDerivAt_snd (𝕜 := ℝ) (p := θ₀)).mul_const δq).const_add sq)
      refine this.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
      rw [hθq]; simp [hW, smul_smul, mul_comm]
    simp only [hΦa]
    exact e₁.sub e₂
  have hcont : ContinuousOn Φ (Icc a b ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) :=
    ((continuous_planeHeight.comp_continuousOn (hG.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      fun z hz => ⟨hz.1, mem_univ _⟩)).sub (continuous_planeHeight.comp_continuousOn (hG'.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun z hz => ⟨hz.1, mem_univ _⟩)))
  obtain ⟨z, ⟨hz₁, hz₂⟩, hz0, hzpos⟩ := exists_fst_eq_zero_of_pos γ.le hcont hne hedge hθ₀
    (by simp [hΦa, hθp, hθq, hsh]) (by simp [hΦa, hθp, hθq, hlt]) (fun z hz h0 hpos => by
      obtain ⟨h₁, h₂⟩ : z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 :=
        not_not.1 fun hno => hedge a ha z hz hno h0
      rw [hΦa] at h0 hpos
      obtain ⟨u₁, u₂⟩ := huniq _ _ (hp'.isOnRun h₁) (hq'.isOnRun h₂) (sub_eq_zero.1 h0)
        (sub_pos.1 hpos)
      have key : ∀ {u v : EuclideanSpace ℝ (Fin 3)} {k : Fin L.numComponents} {s δ t t' : ℝ},
          L.IsRunAt (openRoundDisc c r) u v k s δ → u ≠ v → t ∈ Ioo (0 : ℝ) 1 →
          t' ∈ Ioo (0 : ℝ) 1 → L.curve k (s + t * δ) = L.curve k (s + t' * δ) → t = t' := by
        intro u v k s δ t t' h huv ht ht' he
        obtain ⟨-, n, hn⟩ := L.eq_imp _ _ _ _ he
        have hl := h.lt_one huv
        have h₁ : ((-1 : ℤ) : ℝ) < (n : ℤ) := by
          push_cast; nlinarith [h.1, ht.1, ht.2, ht'.1, ht'.2]
        have h₂ : ((n : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast; nlinarith [h.1, ht.1, ht.2, ht'.1, ht'.2]
        rw [Int.cast_lt] at h₁ h₂
        obtain rfl : n = 0 := by omega
        push_cast at hn
        exact mul_right_cancel₀ h.1.ne' (by linarith)
      exact Prod.ext (key hp' hxy h₁ hθ₀.1 (u₁.trans (congrArg _ hθp.symm)))
        (key hq' hxy' h₂ hθ₀.2 (u₂.trans (congrArg _ hθq.symm)))) hA
  -- the end
  have hfin : ∀ {u v : EuclideanSpace ℝ (Fin 3)} {H : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      (∃ i s δ, (γ.link b).IsRunAt (openRoundDisc c r) u v i s δ ∧
        ∀ θ, H (b, θ) = (γ.link b).curve i (s + θ * δ)) →
      ∃ p' : Fin L'.numComponents × ℝ, L'.IsOnRun (openRoundDisc c r) p' u v ∧
        L'.curve p'.1 p'.2 = H (b, t) := by
    rintro u v H t ht ⟨i, s, δ, ⟨hδ, hu, hv, hsU, heU, hin⟩, hg⟩
    obtain ⟨j, rfl⟩ := (γ.component b).surjective i
    obtain ⟨θ, hθ⟩ := γ.final_eq j
    have hshad : ∀ w, L'.shadow (γ.final j) (θ.toFun w) =
        (γ.link b).shadow (γ.component b j) w := fun w => by simp only [Link.shadow, hθ]
    refine ⟨(γ.final j, θ.toFun (s + t * δ)), ⟨θ.toFun s, θ.toFun (s + δ) - θ.toFun s,
      sub_pos.2 (θ.strictMono (lt_add_of_pos_right s hδ)), (hθ s).trans hu,
      by rw [add_sub_cancel]; exact (hθ _).trans hv, by rwa [hshad],
      by rwa [add_sub_cancel, hshad], fun w hw => ?_,
      θ.strictMono (lt_add_of_pos_right s (mul_pos ht.1 hδ)),
      by rw [add_sub_cancel]; exact θ.strictMono (by nlinarith [ht.2])⟩, (hθ _).trans (hg t).symm⟩
    rw [add_sub_cancel] at hw
    obtain ⟨w', rfl⟩ := θ.surjective w
    rw [hshad]
    exact hin _ ⟨θ.strictMono.lt_iff_lt.1 hw.1, θ.strictMono.lt_iff_lt.1 hw.2⟩
  have hb := right_mem_Icc.2 γ.le
  obtain ⟨p', hp₁, hp₂⟩ := hfin hz₁ (hGr b hb)
  obtain ⟨q', hq₁, hq₂⟩ := hfin hz₂ (hGr' b hb)
  refine ⟨p', q', hp₁, hq₁, ?_, ?_⟩
  · simp only [Link.shadow, hp₂, hq₂]
    exact sub_eq_zero.1 hz0
  · rw [hp₂, hq₂]
    exact sub_pos.1 hzpos

end LinkCobordism.Sweep

end Canon

end
