import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Filling

/-!
# Pockets of a frame

A pocket of an open piece without crossings is the part of the piece off the edge and the sheet
that its fillings exhaust. It is open, closed off the piece in the open cut, and one side of the
piece near it; loops in it bound discs in the open cut, and the new sutures of small cuts have one
sign where they meet it.

## Main definitions

* `Canon.Sutured.Frame.IsPocket`

## Main results

* `Canon.Sutured.Frame.IsTransversal.exists_pocket`
* `Canon.Sutured.Frame.IsTransversal.eventually_two_le_crossings`
* `Canon.Sutured.Frame.IsPositioned.not_isPocket`
* `Canon.Sutured.Frame.IsPocket.subset_of_isPreconnected`
* `Canon.Sutured.Frame.IsPocket.exists_disc`
* `Canon.Sutured.Frame.IsPocket.notMem_closure_of_sign`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ : N → ℂ}

/-- `R` is a pocket of the open piece of `z`, on the side `0 < s * Im disc` of it: at arbitrarily
small widths what of it is in the cut and the piece make a filling with new sutures of the sign of
`σ`. -/
structure Frame.IsPocket (F : Frame O P) (φ : N → ℂ) (z : N) (s σ : ℝ) (R : Set N) : Prop where
  mem : z ∈ discSet P F.core F.disc ∩ P.openCut φ
  core_free : ∀ i, Disjoint (F.openPiece φ z) {y | F.core i y = 0}
  sign_eq : s = 1 ∨ s = -1
  sutureSign_eq : σ = 1 ∨ σ = -1
  subset : R ⊆ P.openCut φ \ F.openPiece φ z
  frequently_filling : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ W, F.IsFilling φ (F.openPiece φ z) s σ δ W ∧
    W \ F.openPiece φ z = R ∩ {y | 0 ≤ P.cutHeight φ δ y}

/-- In position no piece has a pocket. -/
theorem Frame.IsPositioned.not_isPocket {F : Frame O P} (hpos : F.IsPositioned φ)
    (z : N) (s τ : ℝ) (R : Set N) : ¬ F.IsPocket φ z s τ R := by
  intro h
  obtain ⟨δ, ⟨W, hW, -⟩, htwo, hδ, hzδ⟩ :=
    (h.frequently_filling.and_eventually (hpos.two_le_crossings.and
      (Ioo_mem_nhdsGT (show 0 < Piece.cutGauge φ z * P.height z from h.mem.2)))).exists
  set C := connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) z
  have hz : z ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y} :=
    ⟨h.mem.1, (sub_pos.2 hzδ).le⟩
  have hCK : C ⊆ F.openPiece φ z := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hz) fun y hy => by
      obtain ⟨hy1, hy2⟩ := connectedComponentIn_subset _ _ hy
      exact ⟨hy1, Piece.mem_openCut_of_cutHeight hδ hy2⟩
  have h2 := htwo z hz fun i => (h.core_free i).mono_left hCK
  rw [show C ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0} = ∅ from
    eq_empty_iff_forall_notMem.2 fun y ⟨hy, h0, hs⟩ => by
      have := hW.sign_pos y (hW.subset ⟨hCK hy, h0.ge⟩) h0
      rw [hs, mul_zero] at this
      exact this.false, ncard_empty] at h2
  omega

namespace Frame.IsPocket

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}
  (h : F.IsPocket φ z s σ R)
include h

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
theorem mul_self_sign : s * s = 1 := by rcases h.sign_eq with rfl | rfl <;> norm_num

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- Each point of the open cut is strictly inside cuts at which the pocket gives fillings. -/
theorem exists_filling {x : N} (hx : x ∈ P.openCut φ) :
    ∃ δ > 0, 0 < P.cutHeight φ δ x ∧ ∃ W, F.IsFilling φ (F.openPiece φ z) s σ δ W ∧
      W \ F.openPiece φ z = R ∩ {y | 0 ≤ P.cutHeight φ δ y} := by
  obtain ⟨δ, hW, hδ, hxδ⟩ := (h.frequently_filling.and_eventually (Ioo_mem_nhdsGT
    (show 0 < Piece.cutGauge φ x * P.height x from hx))).exists
  exact ⟨δ, hδ, sub_pos.2 hxδ, hW⟩

omit [T2Space N] [SigmaCompactSpace N] in
/-- Near the piece the pocket is one open side of the disc. -/
theorem eventually_near (hφ : Continuous φ) {x : N} (hx : x ∈ F.openPiece φ z) :
    ∀ᶠ y in 𝓝 x, y ∈ R ↔ 0 < s * (F.disc y).im := by
  obtain ⟨δ, -, hxδ, W, hW, hWR⟩ := h.exists_filling (F.openPiece_subset φ z hx).2
  filter_upwards [hW.eventually_near x hx hxδ.le,
    eventually_mem_openPiece hφ hx h.core_free,
    ((isOpen_lt continuous_const (Piece.continuous_cutHeight hφ δ)).mem_nhds hxδ)]
    with y hy hyK (hyδ : 0 < P.cutHeight φ δ y)
  constructor
  · intro hyR
    have hyW : y ∈ W \ F.openPiece φ z := hWR.ge ⟨hyR, hyδ.le⟩
    refine lt_of_le_of_ne ((hy hyδ.le).1 hyW.1) fun h0 => hyW.2 (hyK.2 ?_)
    exact (mul_eq_zero.1 h0.symm).resolve_left fun hs => by simpa [hs] using h.mul_self_sign
  · intro hpos
    refine (hWR.le (show y ∈ W \ F.openPiece φ z from ⟨(hy hyδ.le).2 hpos.le, fun hyP => ?_⟩)).1
    simp [show F.disc y = 1 from (F.openPiece_subset φ z hyP).1.2] at hpos

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The pocket is open. -/
theorem isOpen (hφ : Continuous φ) : IsOpen R := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨hxU, hxK⟩ := h.subset hx
  obtain ⟨δ, -, hxδ, W, hW, hWR⟩ := h.exists_filling hxU
  have hxW : x ∈ W \ F.openPiece φ z := hWR.ge ⟨hx, hxδ.le⟩
  have hK : (F.openPiece φ z)ᶜ ∈ 𝓝 x := mem_of_superset
    (isClosed_closure.isOpen_compl.mem_nhds fun hc => hxK (closure_openPiece_inter ⟨hc, hxU⟩))
    (compl_subset_compl.2 subset_closure)
  filter_upwards [hW.eventually_off x hxδ.le hxK,
    (isOpen_lt continuous_const (Piece.continuous_cutHeight hφ δ)).mem_nhds hxδ, hK]
    with y hy (hyδ : 0 < P.cutHeight φ δ y) hyK
  exact (hWR.le (show y ∈ W \ F.openPiece φ z from ⟨(hy hyδ.le).2 hxW.1, hyK⟩)).1

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The pocket and the piece are closed in the open cut. -/
theorem closure_inter_openCut (hφ : Continuous φ) :
    closure R ∩ P.openCut φ ⊆ R ∪ F.openPiece φ z := by
  rintro x ⟨hx, hxU⟩
  obtain ⟨δ, -, hxδ, W, hW, hWR⟩ := h.exists_filling hxU
  have hev := (isOpen_lt continuous_const (Piece.continuous_cutHeight hφ δ)).mem_nhds hxδ
  have hxW : x ∈ W := hW.isClosed.closure_subset_iff.2 subset_rfl <| by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, ⟨hy, (hyδ : 0 < P.cutHeight φ δ y)⟩, hyR⟩ :=
      mem_closure_iff_nhds.1 hx _ (inter_mem hU hev)
    exact ⟨y, hy, (hWR.ge ⟨hyR, hyδ.le⟩).1⟩
  exact (em (x ∈ F.openPiece φ z)).symm.imp
    (fun hxK => (hWR.le (show x ∈ W \ F.openPiece φ z from ⟨hxW, hxK⟩)).1) id

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A connected part of the open cut off the piece that meets the pocket lies in it. -/
theorem subset_of_isPreconnected (hφ : Continuous φ) {S : Set N} (hS : IsPreconnected S)
    (hSU : S ⊆ P.openCut φ) (hSK : Disjoint S (F.openPiece φ z)) (hne : (S ∩ R).Nonempty) :
    S ⊆ R := by
  refine hS.subset_left_of_subset_union (h.isOpen hφ) isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_) hne
  refine (em (y ∈ closure R)).imp (fun hc => ?_) id
  exact (h.closure_inter_openCut hφ ⟨hc, hSU hy⟩).resolve_right (disjoint_left.1 hSK hy)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The pocket lies in the component of the piece in the open cut. -/
theorem subset_component : R ⊆ connectedComponentIn (P.openCut φ) z := fun x hx => by
  obtain ⟨δ, -, hxδ, W, hW, hWR⟩ := h.exists_filling (h.subset hx).1
  exact hW.subset_component z (mem_openPiece h.mem) (hWR.ge ⟨hx, hxδ.le⟩).1

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A loop in the pocket bounds a disc in the open cut. -/
theorem exists_disc [SimplyConnectedSpace N] (hφ : Continuous φ) {f : ℂ → N}
    (hf : ContinuousOn f (sphere 0 1)) (hfR : MapsTo f (sphere 0 1) R) :
    ∃ g : ℂ → N, ContinuousOn g (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) (P.openCut φ) ∧
      (sphere 0 1).EqOn g f := by
  have hS : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (((Complex.continuous_normSq.comp (hφ.sub continuous_const)).mul
      P.continuous_height).comp_continuousOn hf)
  obtain ⟨δ, hW, hδ, hwδ⟩ := (h.frequently_filling.and_eventually (Ioc_mem_nhdsGT
    (show 0 < Piece.cutGauge φ (f w) * P.height (f w) from (h.subset (hfR hw)).1))).exists
  obtain ⟨W, hW, hWR⟩ := hW
  have hfW : MapsTo f (sphere 0 1) W := fun v hv =>
    (hWR.ge ⟨hfR hv, show 0 ≤ P.cutHeight φ δ (f v) from sub_nonneg.2 (hwδ.trans (hmin hv))⟩).1
  let γ : C(Circle, N) := ⟨fun u => f u, hf.comp_continuous continuous_subtype_val hS⟩
  let γu : C(Circle, (univ : Set N)) := ⟨fun u => ⟨γ u, trivial⟩, γ.continuous.subtype_mk _⟩
  have hnull : γu.Nullhomotopic :=
    (nullhomotopic_of_simplyConnectedSpace γ).comp_right
      ⟨fun y => (⟨y, trivial⟩ : (univ : Set N)), continuous_id.subtype_mk _⟩
  obtain ⟨g, hg, -, hge⟩ := Chartwise.exists_disc_of_nullhomotopic γu hnull
  obtain ⟨g', hg', hgW, he⟩ := hW.discsRetreat g hg (fun v _ => trivial) fun v hv => by
    rw [show g v = f v from hge ⟨v, mem_sphere_zero_iff_norm.2 (by simpa using hv)⟩]
    exact hfW hv
  exact ⟨g', hg', fun v hv => Piece.mem_openCut_of_cutHeight hδ (hW.subset_cut (hgW hv)),
    fun v hv => (he hv).trans (hge ⟨v, mem_sphere_zero_iff_norm.2 (by simpa using hv)⟩)⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A connected part of the pocket where the new sutures have the other sign comes to no point of
the piece outside the open cut. -/
theorem notMem_closure_of_sign (hφ : Continuous φ) {S : Set N} (hS : IsPreconnected S)
    (hSR : S ⊆ R) (hsign : ∀ y ∈ S, σ * P.cutSign φ y ≤ 0) {x : N} (hx : x ∈ P.side)
    (hxU : x ∉ P.openCut φ) : x ∉ closure S := fun hxS => by
  set u : N → ℝ := fun y => Piece.cutGauge φ y * P.height y
  have hu : Continuous u :=
    (Complex.continuous_normSq.comp (hφ.sub continuous_const)).mul P.continuous_height
  obtain ⟨y₀, hy₀⟩ := closure_nonempty_iff.1 ⟨x, hxS⟩
  obtain ⟨δ, hW, hδ, hy₀δ⟩ := (h.frequently_filling.and_eventually (Ioc_mem_nhdsGT
    (show 0 < u y₀ from (h.subset (hSR hy₀)).1))).exists
  obtain ⟨W, hW, hWR⟩ := hW
  have hux : u x = 0 :=
    le_antisymm (not_lt.1 hxU) (mul_nonneg (Complex.normSq_nonneg _) hx)
  obtain ⟨y₁, hy₁u, hy₁⟩ := mem_closure_iff_nhds.1 hxS _
    (hu.continuousAt.eventually_lt_const (show u x < δ from hux ▸ hδ))
  obtain ⟨y, hy, hyu⟩ := hS.intermediate_value hy₁ hy₀ hu.continuousOn
    (show δ ∈ Icc (u y₁) (u y₀) from ⟨le_of_lt hy₁u, hy₀δ⟩)
  have hy0 : P.cutHeight φ δ y = 0 := sub_eq_zero.2 hyu
  exact (hsign y hy).not_gt (hW.sign_pos y (hWR.ge ⟨hSR hy, hy0.ge⟩).1 hy0)

end Frame.IsPocket

namespace Frame.IsTransversal

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {F : Frame O P} (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include hφ hpos

/-- An open piece off the cores whose rims at arbitrarily small widths cross no new suture has a
pocket. -/
theorem exists_pocket (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ)
    (hE : IsConnected P.edge)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty) {z : N}
    (hz : z ∈ discSet P F.core F.disc ∩ P.openCut φ)
    (hfree : ∀ i, Disjoint (F.openPiece φ z) {y | F.core i y = 0})
    (hcross : ∃ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ y ∈ F.openPiece φ z, P.cutHeight φ δ y = 0 → P.cutSign φ y ≠ 0) :
    ∃ s σ R, F.IsPocket φ z s σ R := by
  classical
  set K := F.openPiece φ z
  have hsome : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ p ∈ ({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ),
      (∀ x, 0 ≤ P.cutHeight φ δ x → connectedComponentIn {y | 0 ≤ P.cutHeight φ δ y} x =
        connectedComponentIn (P.openCut φ) x ∩ {y | 0 ≤ P.cutHeight φ δ y}) ∧
      0 ≤ P.cutHeight φ δ z ∧ ∃ W, F.IsFilling φ K p.1 p.2 δ W := by
    refine (hcross.and_eventually ((hpos.eventually_exists_filling hφ hN hm hE hchild).and
      ((hpos.eventually_component_eq hφ).and (Piece.eventually_cutHeight_nonneg hz.2)))).mono ?_
    rintro δ ⟨hc, hfill, hcomp, hzδ⟩
    obtain ⟨s, σ, hs, hσ, W, hW⟩ := hfill z hz hfree hc ⟨z, mem_openPiece hz, hzδ⟩
    exact ⟨(s, σ), ⟨hs.imp id id, hσ.imp id id⟩, hcomp, hzδ, W, hW⟩
  -- one pair of signs occurs at arbitrarily small widths
  obtain ⟨⟨s, σ⟩, hp, hfreq⟩ : ∃ p ∈ ({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ),
      ∃ᶠ δ in 𝓝[>] (0 : ℝ), (∀ x, 0 ≤ P.cutHeight φ δ x →
        connectedComponentIn {y | 0 ≤ P.cutHeight φ δ y} x =
          connectedComponentIn (P.openCut φ) x ∩ {y | 0 ≤ P.cutHeight φ δ y}) ∧
      0 ≤ P.cutHeight φ δ z ∧ ∃ W, F.IsFilling φ K p.1 p.2 δ W := by
    have hfin : (({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ)).Finite :=
      ((finite_singleton _).insert _).prod ((finite_singleton _).insert _)
    by_contra hno
    refine hsome (((eventually_all_finite hfin).2 fun p hp => not_frequently.1
      fun hfr => hno ⟨p, hp, hfr⟩).mono fun δ hδ ⟨p, hp, hgood⟩ => hδ p hp hgood)
  let R : Set N := {y | ∃ δ > 0, (∀ x, 0 ≤ P.cutHeight φ δ x →
      connectedComponentIn {v | 0 ≤ P.cutHeight φ δ v} x =
        connectedComponentIn (P.openCut φ) x ∩ {v | 0 ≤ P.cutHeight φ δ v}) ∧
      0 ≤ P.cutHeight φ δ z ∧ ∃ W, F.IsFilling φ K s σ δ W ∧ y ∈ W \ K}
  -- fillings of two widths agree above both
  have hagree : ∀ {δ δ' : ℝ} {W W' : Set N}, 0 < δ' → δ' ≤ δ →
      (∀ x, 0 ≤ P.cutHeight φ δ x → connectedComponentIn {v | 0 ≤ P.cutHeight φ δ v} x =
        connectedComponentIn (P.openCut φ) x ∩ {v | 0 ≤ P.cutHeight φ δ v}) →
      0 ≤ P.cutHeight φ δ z → F.IsFilling φ K s σ δ W → F.IsFilling φ K s σ δ' W' →
      ∀ y, y ∉ K → 0 ≤ P.cutHeight φ δ y → (y ∈ W ↔ y ∈ W') := by
    intro δ δ' W W' hδ' hle hcomp hzδ hW hW' y hyK hyδ
    have hmono : ∀ v, 0 ≤ P.cutHeight φ δ v → 0 ≤ P.cutHeight φ δ' v := fun v hv => by
      simp only [Piece.cutHeight] at hv ⊢
      linarith
    set Z := connectedComponentIn (P.openCut φ) z ∩ {v | 0 ≤ P.cutHeight φ δ v}
    by_cases hyZ : y ∈ Z
    swap
    · exact iff_of_false (fun hyW => hyZ ⟨hW.subset_component z (mem_openPiece hz) hyW, hyδ⟩)
        fun hyW => hyZ ⟨hW'.subset_component z (mem_openPiece hz) hyW, hyδ⟩
    have hTc : IsClosed (K ∩ {v | 0 ≤ P.cutHeight φ δ' v}) := by
      refine isClosed_of_closure_subset fun x hx => ?_
      have hx' : 0 ≤ P.cutHeight φ δ' x :=
        closure_minimal inter_subset_right (isClosed_le continuous_const
          (Piece.continuous_cutHeight hφ.contMDiff.continuous δ')) hx
      exact ⟨closure_openPiece_inter ⟨closure_mono inter_subset_left hx,
        Piece.mem_openCut_of_cutHeight hδ' hx'⟩, hx'⟩
    refine mem_iff_of_agree (T := K ∩ {v | 0 ≤ P.cutHeight φ δ' v})
      (show IsPreconnected Z from (hcomp z hzδ).subst isPreconnected_connectedComponentIn) hTc
      ⟨z, ⟨mem_connectedComponentIn hz.2, hzδ⟩, mem_openPiece hz, hmono z hzδ⟩
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) ⟨hyZ, fun hy => hyK hy.1⟩
    · filter_upwards [nhdsWithin_le_nhds (hW.eventually_off x hx.1.2
        fun hK => hx.2 ⟨hK, hmono x hx.1.2⟩), self_mem_nhdsWithin] with v hv hvZ
      exact hv hvZ.2
    · filter_upwards [nhdsWithin_le_nhds (hW'.eventually_off x (hmono x hx.1.2)
        fun hK => hx.2 ⟨hK, hmono x hx.1.2⟩), self_mem_nhdsWithin] with v hv hvZ
      exact hv (hmono v hvZ.2)
    · filter_upwards [nhdsWithin_le_nhds (hW.eventually_near x hx.2.1 hx.1.2),
        nhdsWithin_le_nhds (hW'.eventually_near x hx.2.1 (hmono x hx.1.2)),
        self_mem_nhdsWithin] with v hv hv' hvZ _
      exact (hv hvZ.2).trans (hv' (hmono v hvZ.2)).symm
  refine ⟨s, σ, R, hz, hfree, hp.1.imp id id, hp.2.imp id id, ?_,
    (hfreq.and_eventually self_mem_nhdsWithin).mono ?_⟩
  · rintro y ⟨δ, hδ, -, -, W, hW, hy⟩
    exact ⟨Piece.mem_openCut_of_cutHeight hδ (hW.subset_cut hy.1), hy.2⟩
  · rintro δ ⟨⟨hcomp, hzδ, W, hW⟩, (hδ : 0 < δ)⟩
    refine ⟨W, hW, Subset.antisymm (fun y hy =>
      ⟨⟨δ, hδ, hcomp, hzδ, W, hW, hy⟩, hW.subset_cut hy.1⟩) ?_⟩
    rintro y ⟨⟨δ', hδ', hcomp', hzδ', W', hW', hy⟩, hyδ⟩
    refine ⟨?_, hy.2⟩
    rcases le_total δ' δ with hle | hle
    · exact (hagree hδ' hle hcomp hzδ hW hW' y hy.2 hyδ).2 hy.1
    · exact (hagree hδ hle hcomp' hzδ' hW' hW y hy.2 (hW'.subset_cut hy.1)).1 hy.1

/-- If no point of `B` has a pocket, the pieces off the cores at points of `B` cross the new
sutures of small cuts at least twice. -/
theorem eventually_two_le_crossings (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ)
    (hE : IsConnected P.edge)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty) {B : Set N}
    (hB : ∀ z ∈ B, ∀ (s σ : ℝ) (R : Set N), ¬ F.IsPocket φ z s σ R) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y},
      x ∈ B → (∀ i, Disjoint (connectedComponentIn
        (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x) {y | F.core i y = 0}) →
      2 ≤ (connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x ∩
        {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard := by
  by_contra h
  obtain ⟨z, hz, hzB, hfree, hcross⟩ := hpos.exists_free_piece_mem hφ (B := B)
    ((not_eventually.1 h).mono fun δ hδ => by simpa only [not_forall, exists_prop, not_le] using hδ)
  obtain ⟨s, σ, R, hR⟩ := hpos.exists_pocket hφ hN hm hE hchild hz hfree hcross
  exact hB z hzB s σ R hR

end Frame.IsTransversal

end Canon.Sutured

end
