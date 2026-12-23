/-
Balls joined by one-handles.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.BallGlue
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamModels
import Canon.Lemmas.Manifold3.HandlebodyForms.Proofs.BallsWithHandles

/-!
# Balls joined by one-handles

Two balls with a common disc of their spheres make a ball, and so do two balls joined by a
one-handle.  So a connected orientable three-manifold made of `n` balls and `m` one-handles is the
handlebody of genus `m + 1 - n`.

## Main results

* `Manifold3.exists_ball_union`: two balls with a common disc.
* `Manifold3.IsBallsWithHandles.nonempty_homeomorph_handlebody`: the handlebody.
-/

noncomputable section

open Set Metric Function Topology

namespace Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Handle : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- A map of a compact space with the fibres of a map onto another space embeds that space. -/
theorem exists_isEmbedding_of_fibres {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [CompactSpace Y] [T2Space Z] [T2Space W] {P : Y → Z} {P' : Y → W}
    (hP : Continuous P) (hs : Surjective P) (hP' : Continuous P')
    (h : ∀ a b, P a = P b ↔ P' a = P' b) : ∃ δ : Z → W, IsEmbedding δ ∧ ∀ a, δ (P a) = P' a := by
  have hδ : ∀ a, P' (surjInv hs (P a)) = P' a := fun a => (h _ _).1 (surjInv_eq hs _)
  have := hs.compactSpace hP
  refine ⟨P' ∘ surjInv hs, (Continuous.isClosedEmbedding ?_ fun x y hxy => ?_).isEmbedding, hδ⟩
  · exact (hP.isClosedMap.isQuotientMap hP hs).continuous_iff.2 (hP'.congr fun a => (hδ a).symm)
  · rw [← surjInv_eq hs x, ← surjInv_eq hs y]
    exact (h _ _).2 hxy

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Two balls with a common disc of their spheres make a ball**, and what is left of the spheres
lies in its sphere. -/
theorem exists_ball_union {β γ : closedBall (0 : E3) 1 → X} (hβ : IsEmbedding β)
    (hγ : IsEmbedding γ) {κ : closedBall (0 : E2) 1 → X} (hκ : IsEmbedding κ)
    (hβκ : ∀ z, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧ β x = κ z)
    (hγκ : ∀ z, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧ γ x = κ z)
    (h : ∀ x y, β x = γ y → β x ∈ range κ) :
    ∃ δ : closedBall (0 : E3) 1 → X, IsEmbedding δ ∧ range δ = range β ∪ range γ ∧
      (∀ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 → β x ∉ κ '' {z | ‖(z : E2)‖ < 1} →
        ∃ y : closedBall (0 : E3) 1, ‖(y : E3)‖ = 1 ∧ δ y = β x) ∧
      ∀ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 → γ x ∉ κ '' {z | ‖(z : E2)‖ < 1} →
        ∃ y : closedBall (0 : E3) 1, ‖(y : E3)‖ = 1 ∧ δ y = γ x := by
  let O := Complex.orthonormalBasisOneI.repr
  have hO : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 → (clip (O w) : E2) = O w := fun {w} hw =>
    clip_of_norm_le ((O.norm_map w).trans_le (mem_closedBall_zero_iff.1 hw))
  have key : ∀ {β : closedBall (0 : E3) 1 → X}, IsEmbedding β →
      (∀ z, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧ β x = κ z) →
      ∃ d : ℂ → Canon.TwoSphere, Canon.IsDiscMap d ∧
        ∀ w, β ⟨d w, sphere_subset_closedBall (d w).2⟩ = κ (clip (O w)) := fun {β} hβ h => by
    choose q hq hqβ using h
    have hqc : Continuous q := hβ.continuous_iff.2 (hκ.continuous.congr fun z => (hqβ z).symm)
    refine ⟨fun w => ⟨q (clip (O w)), mem_sphere_zero_iff_norm.2 (hq _)⟩,
      ⟨Continuous.continuousOn ?_, fun w hw w' hw' he => ?_⟩, fun w => hqβ _⟩
    · exact (continuous_subtype_val.comp
        (hqc.comp (continuous_clip.comp O.continuous))).subtype_mk _
    · have h1 := hκ.injective ((hqβ _).symm.trans ((congrArg β (Subtype.ext
        (congrArg Subtype.val he :))).trans (hqβ _)))
      exact O.injective ((hO hw).symm.trans ((congrArg Subtype.val h1).trans (hO hw')))
  obtain ⟨d, hd, hdβ⟩ := key hβ hβκ
  obtain ⟨d', hd', hdγ⟩ := key hγ hγκ
  obtain ⟨e, he, hcov, heq, hn⟩ := Canon.ShadowRow.exists_ballGlue hd hd'
  have hmem : ∀ s, ∀ x ∈ closedBall (0 : E3) 1, e s x ∈ closedBall (0 : E3) 1 := fun s x hx =>
    hcov.le (by cases s; exacts [.inl (mem_image_of_mem _ hx), .inr (mem_image_of_mem _ hx)])
  let P : closedBall (0 : E3) 1 × Bool → closedBall (0 : E3) 1 := fun p =>
    ⟨e p.2 p.1, hmem p.2 p.1 p.1.2⟩
  let P' : closedBall (0 : E3) 1 × Bool → X := fun p => cond p.2 (γ p.1) (β p.1)
  have hP : Continuous P := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_right.2 fun s => ?_) _
    exact continuousOn_iff_continuous_domRestrict.1 (he s).1
  have hP' : Continuous P' := continuous_prod_of_discrete_right.2 fun s => by
    cases s
    exacts [hβ.continuous, hγ.continuous]
  have hs : Surjective P := fun y => by
    rcases hcov.ge y.2 with ⟨x, hx, hy⟩ | ⟨x, hx, hy⟩
    exacts [⟨(⟨x, hx⟩, false), Subtype.ext hy⟩, ⟨(⟨x, hx⟩, true), Subtype.ext hy⟩]
  have hβγ : ∀ x y : closedBall (0 : E3) 1, e false x = e true y ↔ β x = γ y := fun x y => by
    rw [heq x x.2 y y.2]
    constructor
    · rintro ⟨w, hw, hx, hy⟩
      rw [show x = ⟨d w, sphere_subset_closedBall (d w).2⟩ from Subtype.ext hx, hdβ, ← hdγ]
      exact congrArg γ (Subtype.ext hy.symm)
    · intro hxy
      obtain ⟨z, hz⟩ := h x y hxy
      have hw : O.symm z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, O.symm.norm_map]
        exact mem_closedBall_zero_iff.1 z.2
      have hc : clip (O (O.symm z)) = z := Subtype.ext ((hO hw).trans (O.apply_symm_apply _))
      exact ⟨O.symm z, hw, congrArg Subtype.val (hβ.injective (hz.symm.trans (hc ▸ (hdβ _).symm))),
        congrArg Subtype.val (hγ.injective (hxy.symm.trans (hz.symm.trans (hc ▸ (hdγ _).symm))))⟩
  obtain ⟨δ, hδ, hδP⟩ := exists_isEmbedding_of_fibres hP hs hP' fun ⟨x, s⟩ ⟨y, t⟩ => by
    rw [Subtype.ext_iff]
    cases s <;> cases t
    · exact ⟨fun hxy => congrArg β (Subtype.ext ((he false).2 x.2 y.2 hxy)),
        fun hxy => congrArg (fun x : closedBall (0 : E3) 1 => e false x) (hβ.injective hxy)⟩
    · exact hβγ x y
    · exact eq_comm.trans ((hβγ y x).trans eq_comm)
    · exact ⟨fun hxy => congrArg γ (Subtype.ext ((he true).2 x.2 y.2 hxy)),
        fun hxy => congrArg (fun x : closedBall (0 : E3) 1 => e true x) (hγ.injective hxy)⟩
  have hlt : ∀ w ∈ ball (0 : ℂ) 1, ‖(clip (O w) : E2)‖ < 1 := fun w hw => by
    rw [hO (ball_subset_closedBall hw), O.norm_map]
    exact mem_ball_zero_iff.1 hw
  refine ⟨δ, hδ, ?_, fun x hx hxκ => ⟨P (x, false), (hn false x x.2).2 ⟨hx, fun w hw hxw => hxκ ?_⟩,
    hδP _⟩, fun x hx hxκ => ⟨P (x, true), (hn true x x.2).2 ⟨hx, fun w hw hxw => hxκ ?_⟩, hδP _⟩⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨x, s⟩, rfl⟩ := hs x
      rw [hδP]
      cases s
      exacts [.inl (mem_range_self _), .inr (mem_range_self _)]
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      exacts [⟨_, hδP (x, false)⟩, ⟨_, hδP (x, true)⟩]
  · exact ⟨_, hlt w hw, (hdβ w).symm.trans (congrArg β (Subtype.ext hxw.symm))⟩
  · exact ⟨_, hlt w hw, (hdγ w).symm.trans (congrArg γ (Subtype.ext hxw.symm))⟩

namespace IsBallsWithHandles

variable {V E : Type*} {b : V → closedBall (0 : E3) 1 → X}
  {h : E → closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → X} (H : IsBallsWithHandles b h)

include H

/-- Each foot of a handle lies in one ball. -/
theorem exists_foot_ball [Finite V] (e : E) (s : Bool) : ∃ v, ∀ z, ∃ x : closedBall (0 : E3) 1,
    ‖(x : E3)‖ = 1 ∧ b v x = h e (z, Canon.faceLevel s) := by
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : PreconnectedSpace (closedBall (0 : E2) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  choose v x hx hvx using fun z => H.exists_foot e (z, Canon.faceLevel s) (Canon.abs_faceLevel s)
  have hc : Continuous fun z => h e (z, Canon.faceLevel s) :=
    (H.isEmbedding_handle e).continuous.comp (by fun_prop)
  have hv : IsLocallyConstant v := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun v' => ?_
    have h1 : v ⁻¹' {v'} = (⋃ v'' : {v'' // v'' ≠ v'},
        (fun z => h e (z, Canon.faceLevel s)) ⁻¹' range (b v''))ᶜ := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · rintro rfl v'' ⟨y, hy⟩
        exact v''.2 (H.ball_inj (hy.trans (hvx z).symm)).1
      · intro hz
        by_contra hne
        exact hz ⟨v z, hne⟩ ⟨x z, hvx z⟩
    rw [h1]
    exact (isClosed_iUnion_of_finite fun v'' : {v'' // v'' ≠ v'} => (isCompact_range
      (H.isEmbedding_ball v'').continuous).isClosed.preimage hc).isOpen_compl
  refine ⟨v ⟨0, mem_closedBall_self zero_le_one⟩, fun z => ⟨x z, hx z, ?_⟩⟩
  rw [← hvx z, hv.apply_eq_of_preconnectedSpace z]

/-- Two balls joined by a handle make a ball. -/
theorem exists_joined_ball {e : E} {v v' : V} (hne : v ≠ v')
    (h₀ : ∀ z, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧
      b v x = h e (z, Canon.faceLevel false))
    (h₁ : ∀ z, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧
      b v' x = h e (z, Canon.faceLevel true)) :
    ∃ δ : closedBall (0 : E3) 1 → X, IsEmbedding δ ∧
      range δ = range (b v) ∪ range (h e) ∪ range (b v') ∧
      ∀ u, u = v ∨ u = v' → ∀ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 → b u x ∉ range (h e) →
        ∃ y : closedBall (0 : E3) 1, ‖(y : E3)‖ = 1 ∧ δ y = b u x := by
  obtain ⟨Θ, hΘ⟩ := BorderedFloer.Gluing.exists_stackChart
  have hκ : ∀ s, IsEmbedding fun z => h e (z, Canon.faceLevel s) := fun s =>
    (H.isEmbedding_handle e).comp (isEmbedding_prodMkLeft _)
  have hΘ1 : ∀ z s, ‖(Θ (z, Canon.faceLevel s) : E3)‖ = 1 := fun z s =>
    (hΘ _).2 (.inr (by cases s <;> simp [Canon.faceLevel]))
  -- the first ball with the handle
  obtain ⟨δ₀, hδ₀, hr₀, hs₀, ht₀⟩ := exists_ball_union (H.isEmbedding_ball v)
    ((H.isEmbedding_handle e).comp Θ.symm.isEmbedding) (hκ false) h₀
    (fun z => ⟨Θ (z, Canon.faceLevel false), hΘ1 _ _, by simp⟩) fun x y hxy => by
      obtain ⟨s, hs⟩ := Canon.exists_eq_faceLevel (H.abs_eq_one hxy)
      have hy : h e (Θ.symm y) = h e ((Θ.symm y).1, Canon.faceLevel s) :=
        congrArg (h e) (Prod.ext rfl hs)
      cases s
      · exact ⟨_, (hxy.trans hy).symm⟩
      · obtain ⟨x', -, hx'⟩ := h₁ (Θ.symm y).1
        exact absurd (H.ball_inj (hxy.trans (hy.trans hx'.symm))).1 hne
  have hlevel : ∀ {z z' s}, h e (z, Canon.faceLevel s) = h e (z', Canon.faceLevel !s) → False :=
    fun {z z' s} he => by
      have := Canon.faceLevel_injective (congrArg Prod.snd ((H.isEmbedding_handle e).injective he))
      cases s <;> exact absurd this (by simp)
  -- the second ball
  obtain ⟨δ, hδ, hr, hs, ht⟩ := exists_ball_union hδ₀ (H.isEmbedding_ball v') (hκ true)
    (fun z => by
      obtain ⟨y, hy, hyδ⟩ := ht₀ (Θ (z, Canon.faceLevel true)) (hΘ1 _ _) (by
        rintro ⟨z', -, hz'⟩
        rw [comp_apply, Θ.symm_apply_apply] at hz'
        exact hlevel hz')
      exact ⟨y, hy, by simpa using hyδ⟩) h₁ fun x y hxy => by
      rcases hr₀.le (mem_range_self x) with ⟨x', hx'⟩ | ⟨w, hw⟩
      · exact absurd (H.ball_inj (hx'.trans hxy)).1 hne
      · rw [comp_apply] at hw
        obtain ⟨s, hs⟩ := Canon.exists_eq_faceLevel (H.abs_eq_one (hxy.symm.trans hw.symm))
        have hy : h e (Θ.symm w) = h e ((Θ.symm w).1, Canon.faceLevel s) :=
          congrArg (h e) (Prod.ext rfl hs)
        cases s
        · obtain ⟨x', -, hx'⟩ := h₀ (Θ.symm w).1
          exact absurd (H.ball_inj (hx'.trans (hy.symm.trans (hw.trans hxy)))).1 hne
        · exact ⟨_, hy.symm.trans hw⟩
  refine ⟨δ, hδ, ?_, ?_⟩
  · rw [hr, hr₀, range_comp, Θ.symm.range_coe, image_univ]
  · rintro u (rfl | rfl) x hx hxe
    · obtain ⟨y, hy, hyx⟩ := hs₀ x hx fun ⟨z, _, hz⟩ => hxe ⟨_, hz⟩
      rw [← hyx] at hxe ⊢
      exact hs y hy fun ⟨z, _, hz⟩ => hxe ⟨_, hz⟩
    · exact ht x hx fun ⟨z, _, hz⟩ => hxe ⟨_, hz⟩

/-- A handle between two balls can be joined with them to one ball. -/
theorem exists_join [DecidableEq V] {e : E} {v v' : V} (hne : v ≠ v')
    (h₀ : ∀ z, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧
      b v x = h e (z, Canon.faceLevel false))
    (h₁ : ∀ z, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧
      b v' x = h e (z, Canon.faceLevel true)) :
    ∃ b' : {u // u ≠ v'} → closedBall (0 : E3) 1 → X,
      IsBallsWithHandles b' fun e' : {e' // e' ≠ e} => h e' := by
  obtain ⟨δ, hδ, hr, hs⟩ := H.exists_joined_ball hne h₀ h₁
  let b' : {u // u ≠ v'} → closedBall (0 : E3) 1 → X := fun u => if u.1 = v then δ else b u
  have hv : ∀ u : {u // u ≠ v'}, u.1 = v → b' u = δ := fun u hu => if_pos hu
  have hu : ∀ u : {u // u ≠ v'}, u.1 ≠ v → b' u = b u := fun u hu => if_neg hu
  have hfoot : ∀ {u x w}, b u x = h e w → u = v ∨ u = v' := fun {u x w} hx => by
    obtain ⟨s, hs⟩ := Canon.exists_eq_faceLevel (H.abs_eq_one hx)
    have hw : h e w = h e (w.1, Canon.faceLevel s) := congrArg (h e) (Prod.ext rfl hs)
    cases s
    · obtain ⟨y, -, hy⟩ := h₀ w.1
      exact .inl (H.ball_inj (hx.trans (hw.trans hy.symm))).1
    · obtain ⟨y, -, hy⟩ := h₁ w.1
      exact .inr (H.ball_inj (hx.trans (hw.trans hy.symm))).1
  have hδb : ∀ {u}, u ≠ v → u ≠ v' → Disjoint (range δ) (range (b u)) := fun {u} h1 h2 => by
    rw [hr]
    refine Disjoint.union_left (Disjoint.union_left (H.disjoint_ball h1.symm) ?_)
      (H.disjoint_ball h2.symm)
    refine disjoint_left.2 fun y ⟨w, hw⟩ ⟨x, hx⟩ => ?_
    exact (hfoot (hx.trans hw.symm)).elim h1 h2
  refine ⟨b', fun u => ?_, fun e' => H.isEmbedding_handle _, fun u u' huu' => ?_,
    fun e' e'' h => H.disjoint_handle (Subtype.coe_injective.ne h), fun e' w hw => ?_,
    fun {u x e' w} hx => ?_, fun y => ?_⟩
  · by_cases h : u.1 = v
    · rw [hv u h]
      exact hδ
    · rw [hu u h]
      exact H.isEmbedding_ball _
  · show Disjoint (range (b' u)) (range (b' u'))
    by_cases h : u.1 = v <;> by_cases h' : u'.1 = v
    · exact absurd (Subtype.ext (h.trans h'.symm)) huu'
    · rw [hv u h, hu u' h']
      exact hδb h' u'.2
    · rw [hu u h, hv u' h']
      exact (hδb h u.2).symm
    · rw [hu u h, hu u' h']
      exact H.disjoint_ball (Subtype.coe_injective.ne huu')
  · obtain ⟨u, x, hx, hux⟩ := H.exists_foot e' w hw
    by_cases h : u = v ∨ u = v'
    · obtain ⟨y, hy, hyx⟩ := hs u h x hx fun ⟨w', hw'⟩ =>
        e'.2 (H.handle_inj (hw'.trans hux)).1.symm
      exact ⟨⟨v, hne⟩, y, hy, by rw [hv _ rfl, hyx, hux]⟩
    · rw [not_or] at h
      exact ⟨⟨u, h.2⟩, x, hx, by rw [hu _ h.1, hux]⟩
  · by_cases h : u.1 = v
    · rw [hv u h] at hx
      rcases hr.le (mem_range_self x) with (⟨y, hy⟩ | ⟨w', hw'⟩) | ⟨y, hy⟩
      · exact H.abs_eq_one (hy.trans hx)
      · exact absurd (H.handle_inj (hw'.trans hx)).1.symm e'.2
      · exact H.abs_eq_one (hy.trans hx)
    · rw [hu u h] at hx
      exact H.abs_eq_one hx
  · have key : y ∈ range δ → ∃ u x, b' u x = y := fun ⟨x, hx⟩ => ⟨⟨v, hne⟩, x, by rw [hv _ rfl, hx]⟩
    rcases H.cover y with ⟨u, x, rfl⟩ | ⟨e', w, rfl⟩
    · by_cases h1 : u = v
      · exact .inl (key (hr.ge (.inl (.inl (h1 ▸ mem_range_self x)))))
      by_cases h2 : u = v'
      · exact .inl (key (hr.ge (.inr (h2 ▸ mem_range_self x))))
      · exact .inl ⟨⟨u, h2⟩, x, by rw [hu _ h1]⟩
    · by_cases h1 : e' = e
      · exact .inl (key (hr.ge (.inl (.inr (h1 ▸ mem_range_self w)))))
      · exact .inr ⟨⟨e', h1⟩, w, rfl⟩

/-- If there are several balls in a connected space, some handle joins two of them. -/
theorem exists_joining [Finite V] [Finite E] [PreconnectedSpace X] [Nontrivial V] :
    ∃ e v v', v ≠ v' ∧
      (∀ z, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧
        b v x = h e (z, Canon.faceLevel false)) ∧
      ∀ z, ∃ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 ∧
        b v' x = h e (z, Canon.faceLevel true) := by
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  choose φ hφ using fun p : E × Bool => H.exists_foot_ball p.1 p.2
  by_contra! hno
  have hφ' : ∀ e s, φ (e, s) = φ (e, false) := fun e s => by
    by_contra hne
    cases s
    · exact hne rfl
    · obtain ⟨z, hz⟩ := hno e _ _ (Ne.symm hne) (hφ (e, false))
      obtain ⟨x, hx, hxz⟩ := hφ (e, true) z
      exact hz x hx hxz
  have hfoot : ∀ {u x e w}, b u x = h e w → u = φ (e, false) := fun {u x e w} hx => by
    obtain ⟨s, hs⟩ := Canon.exists_eq_faceLevel (H.abs_eq_one hx)
    obtain ⟨y, -, hy⟩ := hφ (e, s) w.1
    have hw : h e w = h e (w.1, Canon.faceLevel s) := congrArg (h e) (Prod.ext rfl hs)
    rw [← hφ' e s]
    exact (H.ball_inj (hx.trans (hw.trans hy.symm))).1
  let C : V → Set X := fun v => range (b v) ∪ ⋃ e : {e // φ (e, false) = v}, range (h e)
  have hC : ∀ v, IsClosed (C v) := fun v =>
    (isCompact_range (H.isEmbedding_ball v).continuous).isClosed.union
      (isClosed_iUnion_of_finite fun e : {e // φ (e, false) = v} =>
        (isCompact_range (H.isEmbedding_handle e).continuous).isClosed)
  obtain ⟨v, v', hne⟩ := exists_pair_ne V
  have hcompl : (C v)ᶜ = ⋃ u : {u // u ≠ v}, C u := by
    ext y
    rw [mem_compl_iff, mem_iUnion]
    constructor
    · intro hy
      rcases H.cover y with ⟨u, x, rfl⟩ | ⟨e, w, rfl⟩
      · exact ⟨⟨u, fun hu => hy (.inl (hu ▸ mem_range_self x))⟩, .inl (mem_range_self x)⟩
      · exact ⟨⟨φ (e, false), fun hu => hy (.inr (mem_iUnion.2 ⟨⟨e, hu⟩, w, rfl⟩))⟩,
          .inr (mem_iUnion.2 ⟨⟨e, rfl⟩, w, rfl⟩)⟩
    · rintro ⟨u, ⟨x, rfl⟩ | hu⟩ (⟨x', hx'⟩ | hy)
      · exact u.2 (H.ball_inj hx').1.symm
      · obtain ⟨e, w, hw⟩ := mem_iUnion.1 hy
        exact u.2 ((hfoot hw.symm).trans e.2)
      · obtain ⟨e, w, hw⟩ := mem_iUnion.1 hu
        exact u.2 (e.2.symm.trans (hfoot (hx'.trans hw.symm)).symm)
      · obtain ⟨e, w, hw⟩ := mem_iUnion.1 hu
        obtain ⟨e', w', hw'⟩ := mem_iUnion.1 hy
        exact u.2 (e.2.symm.trans ((H.handle_inj (hw.trans hw'.symm)).1 ▸ e'.2))
  have hopen : IsOpen (C v) := isClosed_compl_iff.1
    (hcompl ▸ isClosed_iUnion_of_finite fun u : {u // u ≠ v} => hC u)
  have hv' := (IsClopen.eq_univ ⟨hC v, hopen⟩
    ⟨b v ⟨0, mem_closedBall_self zero_le_one⟩, .inl (mem_range_self _)⟩).ge
      (mem_univ (b v' ⟨0, mem_closedBall_self zero_le_one⟩))
  rcases hv' with ⟨x, hx⟩ | hx
  · exact hne (H.ball_inj hx).1
  · obtain ⟨e, w, hw⟩ := mem_iUnion.1 hx
    simpa using H.norm_eq_one hw.symm

/-- **Balls joined by one-handles are a handlebody.**  A connected orientable three-manifold made of
finitely many balls and one-handles is a handlebody, and its genus is the number of the handles less
that of the balls, plus one. -/
theorem nonempty_homeomorph_handlebody [Finite V] [Finite E] [ConnectedSpace X]
    (hX : Canon.IsOrientableManifold 3 X) :
    Nonempty (X ≃ₜ handlebody (Nat.card E + 1 - Nat.card V)) := by
  classical
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V E with | _ n ih
  subst hn
  rcases subsingleton_or_nontrivial V with _ | _
  · obtain ⟨v⟩ : Nonempty V := by
      obtain ⟨y⟩ : Nonempty X := inferInstance
      rcases H.cover y with ⟨v, -⟩ | ⟨e, -⟩
      · exact ⟨v⟩
      · exact ⟨(H.exists_foot_ball e false).choose⟩
    have : Unique V := uniqueOfSubsingleton v
    rw [Nat.card_unique (α := V), Nat.add_sub_cancel]
    exact H.nonempty_homeomorph_handlebody_of_subsingleton hX v
  · obtain ⟨e, v, v', hne, h₀, h₁⟩ := H.exists_joining
    obtain ⟨b', H'⟩ := H.exists_join hne h₀ h₁
    have hV : Nat.card {u // u ≠ v'} + 1 = Nat.card V :=
      Finite.card_option.symm.trans (Nat.card_congr (Equiv.optionSubtypeNe v'))
    have hE : Nat.card {e' // e' ≠ e} + 1 = Nat.card E :=
      Finite.card_option.symm.trans (Nat.card_congr (Equiv.optionSubtypeNe e))
    have := ih _ (by omega) H' rfl
    rwa [show Nat.card E + 1 - Nat.card V =
      Nat.card {e' // e' ≠ e} + 1 - Nat.card {u // u ≠ v'} by omega]

end IsBallsWithHandles

end Manifold3
