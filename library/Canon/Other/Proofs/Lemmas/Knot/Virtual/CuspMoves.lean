import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.CuspTimes
import Canon.Other.Proofs.Lemmas.Knot.Virtual.EventWindows
import Canon.Other.Proofs.Lemmas.Knot.Virtual.NearbyCrossings

/-!
# A cusp changes Gauss diagrams by a first move

The Gauss diagrams of a moving link just before and just after a cusp have the crossings away from
the cusp in common. On one side there is one more, whose two visits are neighbours, so all these
diagrams are virtually equivalent.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceFamily

variable {S : ClosedOrientedManifold 2} {A : SurfaceAtlas S} {G : SurfaceFamily A} {τ₀ : ℝ}
  {x : Fin G.numComponents × ℝ}

/-- At the time of a cusp the parameters near it meet no others. -/
theorem IsCuspAt.exists_not_isMeeting (h : G.IsCuspAt τ₀ x) :
    ∃ η > 0, ∀ t ∈ Icc (x.2 - η) (x.2 + η), ∀ b, ¬G.IsMeeting τ₀ (x.1, t) b := by
  obtain ⟨i, s₀⟩ := x
  obtain ⟨l, r, -, hl, hr, -, hev⟩ := h.exists_unfolding 1 one_pos
  dsimp only at hl hr
  obtain ⟨-, hinj, -, -⟩ := hev.self_of_nhds
  have hinj' := hinj (by simp)
  have key : ∀ j, ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Icc (0 : ℝ) 1, ¬G.IsMeeting τ₀ (i, s) (j, t) := fun j => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    by_cases he : G.shadow i (τ₀, s₀) = G.shadow j (τ₀, t)
    · obtain ⟨hij, k, hk⟩ : SameParam (i, s₀) (j, t) :=
        by_contra fun hne => h.not_isMeeting (j, t) ⟨he, hne⟩
      simp only at hij hk
      subst hij hk
      have hc : Tendsto (fun z : ℝ × ℝ => (z.1, z.2 - (k : ℝ))) (𝓝 (s₀, s₀ + k))
          (𝓝 (s₀, s₀)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [hc.eventually
        (prod_mem_nhds (Icc_mem_nhds hl hr) (Icc_mem_nhds hl hr))] with z hz hm
      refine hm.2 ⟨rfl, k, ?_⟩
      have := hinj' hz.1 hz.2 (hm.1.trans (shadow_eq_of_sameParam
        (⟨rfl, k, by simp⟩ : SameParam (i, z.2 - (k : ℝ)) (i, z.2)) τ₀))
      simp only at this ⊢
      linarith
    · have c₁ : Continuous fun z : ℝ × ℝ => G.shadow i (τ₀, z.1) :=
        (G.contMDiff_shadow i).continuous.comp (by fun_prop)
      have c₂ : Continuous fun z : ℝ × ℝ => G.shadow j (τ₀, z.2) :=
        (G.contMDiff_shadow j).continuous.comp (by fun_prop)
      filter_upwards [(isOpen_ne_fun c₁ c₂).mem_nhds he] with z hz hm
      exact hz hm.1
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  refine ⟨η / 2, half_pos hη, fun t ht b hm => ?_⟩
  refine hball ?_ b.1 (Int.fract b.2) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    (hm.congr (sameParam_self _) (SameParam.symm ⟨rfl, ⌊b.2⌋, (Int.fract_add_floor _).symm⟩))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- Round a cusp all times but its own are times of general position, and the Gauss diagrams of
the links at those times are virtually equivalent. -/
theorem IsCuspAt.exists_nhds_isVirtuallyEquivalent (h : G.IsCuspAt τ₀ x)
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ U ∈ 𝓝 τ₀, (∀ σ ∈ U, σ ≠ τ₀ → G.IsGenericAt σ) ∧
      ∀ σ ∈ U, ∀ σ' ∈ U, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1)
        (D D' : GaussDiagram), D.IsGaussDiagramOf (G.linkAt hσ) →
          D'.IsGaussDiagramOf (G.linkAt hσ') → D.IsVirtuallyEquivalent D' := by
  classical
  have hunf := h.exists_unfolding
  obtain ⟨η, hη, hfree⟩ := h.exists_not_isMeeting
  obtain ⟨l₁, r₁, -, hl₁, hr₁, -, hev₁⟩ := hunf (1 / 4) (by norm_num)
  obtain ⟨m, hm, hmη, hml, hmr, hm4⟩ :
      ∃ m : ℝ, 0 < m ∧ 2 * m < η ∧ m < x.2 - l₁ ∧ m < r₁ - x.2 ∧ m < 1 / 4 := by
    have hpos : 0 < min (min (η / 2) (1 / 4)) (min (x.2 - l₁) (r₁ - x.2)) :=
      lt_min (lt_min (by linarith) (by norm_num)) (lt_min (sub_pos.2 hl₁) (sub_pos.2 hr₁))
    refine ⟨_, half_pos hpos, ?_⟩
    have h₁ := min_le_left (min (η / 2) (1 / 4)) (min (x.2 - l₁) (r₁ - x.2))
    have h₂ := min_le_right (min (η / 2) (1 / 4)) (min (x.2 - l₁) (r₁ - x.2))
    have h₃ := min_le_left (η / 2) (1 / 4 : ℝ)
    have h₄ := min_le_right (η / 2) (1 / 4 : ℝ)
    have h₅ := min_le_left (x.2 - l₁) (r₁ - x.2)
    have h₆ := min_le_right (x.2 - l₁) (r₁ - x.2)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨l₂, r₂, hl₂, -, -, hr₂, hev₂⟩ := hunf (m / 2) (half_pos hm)
  set W := periodicWindow x.1 (x.2 - m) (x.2 + m)
  have hgen : G.IsGenericOn τ₀ {a | a.2 ∉ W a.1} := by
    refine ⟨fun a ha hv => ha ?_, fun a _ b _ => h.transverse a b,
      fun a _ b _ c _ => h.noTriple a b c⟩
    obtain ⟨hi, k, hk⟩ := h.sameParam a hv
    exact ⟨hi.symm, -k, by push_cast; linarith, by push_cast; linarith⟩
  have hin : ∀ a b, G.IsMeeting τ₀ a b → a.2 ∈ closure (W a.1) →
      a.2 ∈ W a.1 ∧ b.2 ∈ W b.1 := fun a b hab ha => by
    obtain ⟨hi, k, hk⟩ := mem_periodicWindow_of_mem_closure (l' := x.2 - 2 * m)
      (r' := x.2 + 2 * m) (by linarith) (by linarith) ha
    exact absurd (hab.congr (⟨hi, k, rfl⟩ : SameParam a (x.1, a.2 + k)) (sameParam_self b))
      (hfree _ ⟨by linarith [hk.1], by linarith [hk.2]⟩ b)
  obtain ⟨C, hC, P, s, hcomp, -, hev⟩ := exists_nearby_crossings
    (ℓ := fun y : ThickenedSurface S => (y.2 : ℝ))
    (continuous_subtype_val.comp continuous_snd)
    (fun y y' hp hℓ => Prod.ext hp (Subtype.ext hℓ)) hτ₀ W (isOpen_periodicWindow _ _ _)
    (fun i t ht k => add_int_mem_periodicWindow ht k) hgen hin
  obtain ⟨U, hU, hUall⟩ := eventually_iff_exists_mem.1
    ((h.eventually_isGenericAt hτ₀).and (hev.and (hev₁.and hev₂)))
  obtain ⟨D₀, hD₀⟩ := GaussDiagram.exists_isReadFrom (P τ₀) s hev.self_of_nhds.2.2.2.1
  -- every diagram of a nearby time is equivalent to the one read from the persisting crossings
  suffices key : ∀ σ ∈ U, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (D : GaussDiagram),
      D.IsGaussDiagramOf (G.linkAt hσ) → D.IsVirtuallyEquivalent D₀ from
    ⟨U, hU, fun σ hσ => (hUall σ hσ).1, fun σ hσU σ' hσU' hσ hσ' D D' hD hD' =>
      Relation.EqvGen.trans _ _ _ (key σ hσU hσ D hD) (.symm _ _ (key σ' hσU' hσ' D' hD'))⟩
  intro σ hσU hσ D hD
  have hgσ : G.IsGenericAt σ := (isGeneric_linkAt_iff hσ).1 hD.1
  obtain ⟨-, ⟨hmeet, hlt, hs, hinj, hfloor, hout, hcov⟩, ⟨-, hinj₁, -, htwo₁⟩, -, -, -, htwo₂⟩ :=
    hUall σ hσU
  have hPW : ∀ y, (P σ y).2 ∉ W (P σ y).1 := fun y hy => hout y (subset_closure hy)
  -- meetings inside the window are seen in the first unfolding
  have hins : ∀ u v, G.IsMeeting σ u v → u.2 ∈ W u.1 → v.2 ∈ W v.1 → ∃ a b, a ≠ b ∧
      a ∈ Icc l₁ r₁ ∧ b ∈ Icc l₁ r₁ ∧ SameParam (x.1, a) u ∧ SameParam (x.1, b) v ∧
      G.shadow x.1 (σ, a) = G.shadow x.1 (σ, b) := fun u v huv hu hv => by
    obtain ⟨hu₁, k, hk⟩ := hu
    obtain ⟨hv₁, k', hk'⟩ := hv
    have su : SameParam u (x.1, u.2 + k) := ⟨hu₁, k, rfl⟩
    have sv : SameParam v (x.1, v.2 + k') := ⟨hv₁, k', rfl⟩
    have hm' := huv.congr su sv
    exact ⟨_, _, fun e => hm'.2 ⟨rfl, 0, by simp [e]⟩,
      ⟨by linarith [hk.1], by linarith [hk.2]⟩, ⟨by linarith [hk'.1], by linarith [hk'.2]⟩,
      su.symm, sv.symm, hm'.1⟩
  rcases le_or_gt 0 (G.cuspTurn τ₀ x * G.cuspSpeed τ₀ x * (σ - τ₀)) with hc | hc
  · -- no crossing in the window
    have hlist : G.IsListing σ (P σ) s :=
      isListing_of_not_inside hmeet hlt hs hinj hcov fun u v huv hu hv => by
        obtain ⟨a, b, hab, ha, hb, -, -, he⟩ := hins u v huv hu hv
        exact hab (hinj₁ hc ha hb he)
    refine .rel _ _ (.inl (((hlist.isGaussDiagramOf_linkAt_iff hσ hgσ).1 hD).isIso_of_floor hD₀
      (fun y => (hcomp σ y).symm) fun y z hyz hne => hfloor y z ?_ hne))
    rwa [hcomp σ y, hcomp σ z] at hyz
  · -- one crossing in the window
    obtain ⟨u, v, hlu, huv, hvr, he, -, -⟩ := htwo₂ hc
    obtain ⟨_, _, -, -, -, -, -, huniq⟩ := htwo₁ hc
    have hu₁ : u ∈ Icc l₁ r₁ := ⟨by linarith, by linarith⟩
    have hv₁ : v ∈ Icc l₁ r₁ := ⟨by linarith, by linarith⟩
    obtain ⟨rfl, rfl⟩ := huniq u hu₁ v hv₁ huv he
    have hne : ¬SameParam (x.1, u) (x.1, v) := fun ⟨_, k, hk⟩ => by
      simp only at hk
      have h1 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
      have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at h1 h2
      omega
    obtain ⟨R, β, hRβ, hRβ', hRm, hRlt⟩ := exists_ordered hσ (⟨he, hne⟩ :
      G.IsMeeting σ (x.1, u) (x.1, v))
    have hRW : ∀ γ, (R γ).2 ∈ W (R γ).1 ∧ (R γ).1 = x.1 ∧ (R γ).2 ∈ Icc l₂ r₂ := fun γ => by
      obtain rfl | rfl : γ = β ∨ γ = !β := by cases γ <;> cases β <;> simp
      · rw [hRβ]
        exact ⟨⟨rfl, 0, by simp; constructor <;> linarith⟩, rfl, hlu, by linarith⟩
      · rw [hRβ']
        exact ⟨⟨rfl, 0, by simp; constructor <;> linarith⟩, rfl, by linarith, hvr⟩
    have hRinj : ∀ y z : PUnit.{1} × Bool, SameParam (R y.2) (R z.2) → y = z := by
      rintro ⟨⟨⟩, _ | _⟩ ⟨⟨⟩, _ | _⟩ hyz
      exacts [rfl, absurd hyz.symm hRm.2, absurd hyz hRm.2, rfl]
    have hRcov : ∀ a b, G.IsMeeting σ a b → a.2 ∈ W a.1 → b.2 ∈ W b.1 →
        ∃ (_ : PUnit.{1}) (γ : Bool), SameParam (R γ) a ∧ SameParam (R (!γ)) b :=
      fun a b hab ha hb => by
        obtain ⟨a', b', hne', ha', hb', sa, sb, he'⟩ := hins a b hab ha hb
        rcases hne'.lt_or_gt with hlt' | hlt'
        · obtain ⟨rfl, rfl⟩ := huniq _ ha' _ hb' hlt' he'
          exact ⟨⟨⟩, β, hRβ.symm ▸ sa, hRβ'.symm ▸ sb⟩
        · obtain ⟨rfl, rfl⟩ := huniq _ hb' _ ha' hlt' he'.symm
          exact ⟨⟨⟩, !β, hRβ'.symm ▸ sa, by rw [Bool.not_not, hRβ]; exact sb⟩
    have hlist := isListing_sum (C' := PUnit.{1}) (W := W) (R := fun y => R y.2)
      (fun i t ht k => add_int_mem_periodicWindow ht k) hmeet hlt hs hinj hPW hcov
      (fun _ => hRm) (fun _ => hRlt) hRinj (fun y => (hRW y.2).1) hRcov
    set t : Option C → Bool := fun o =>
      o.elim (decide (G.IsMarkedAt σ (R true) (R false))) s
    set Q : Option C × Bool → Fin G.numComponents × ℝ := fun y =>
      y.1.elim (R y.2) fun c => P σ (c, y.2)
    have hread : D.IsReadFrom Q t :=
      ((hlist.isGaussDiagramOf_linkAt_iff hσ hgσ).1 hD).reindex
        (Equiv.optionEquivSumPUnit C).symm (by rintro (c | c) γ <;> rfl) (by rintro (c | c) <;> rfl)
    refine .rel _ _ (.inr (.inl (hread.isFirstMove hD₀ (fun _ => rfl)
      (fun c γ => hcomp σ (c, γ)) (fun y z hyz hne' => (hfloor y z hyz hne').symm) (b := β) ?_ ?_)))
    · refine ⟨((hRW _).2.1).trans (hRW β).2.1.symm, l₂, r₂, by linarith, (hRW β).2.2,
        (hRW (!β)).2.2, by simpa [Q, hRβ, hRβ'] using huv.ne, ?_⟩
      rintro ⟨_ | c, γ⟩ h₁ h₂ hz k
      · cases γ <;> cases β <;> simp at h₁ h₂
      · exact notMem_Icc_of_notMem_periodicWindow (hPW (c, γ)) (hz.trans (hRW β).2.1)
          (by linarith) (by linarith) k
    · simpa [Q, hRβ, hRβ'] using huv

end Canon.SurfaceFamily
