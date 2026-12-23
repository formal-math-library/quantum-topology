import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Slides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BodyLines
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.ColumnNegative
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.FarSutures
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Literal
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Pattern
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Turning
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Visible

/-!
# The slide at a least frame

At a least frame slide charts at all crossed cores give a frame transversal to the sheet itself.
Its screen is the arcs through the copies of the top arcs, with push patterns at the cores that
face the body. Either the index of the body is below the bound, and then no piece of the body is
negative, or it is equal: then each core has a planar witness, as one without would make a column
negative on all its lines, so the screen is certified.

## Main results

* `Canon.Sutured.Frame.IsLeast.exists_slide`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- **The slide at a least frame**, without a swap of the sheet: a frame with the same cores whose
screen is seen from the body, with a push pattern at each core that faces it. Either the index of
the body is strictly below the bound and no piece of the body has a pocket, or it is equal, the
leading entries are kept and the screen with the patterns is a screen. -/
theorem Frame.IsLeast.exists_slide [SimplyConnectedSpace N] {F : Frame O P} {φ : N → ℂ}
    (h : F.IsLeast φ) (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hP : P.IsTaut) (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) (hn : P.HasNormalRim φ)
    (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) :
    ∃ F₂ : Frame O P, F₂.IsTransversal φ ∧
      Finset.univ.val.map F₂.label = Finset.univ.val.map F.label ∧
      ∃ T : Set N, T ⊆ discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} ∧ IsClosed T ∧
        (∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ discSet P F₂.core F₂.disc → φ y = 1 → y ∈ T) ∧
        (∀ x ∈ T, x ∈ closure (F₂.body T)) ∧
        ∃ (ι : Type) (_ : Fintype ι) (i : ι → Fin F₂.card) (n : ι → ℕ)
          (c : ∀ a, Fin (n a) → ℝ) (e : ι → OpenPartialHomeomorph (ℂ × ℝ) N),
          (∀ a, F₂.HasPushPattern φ (i a) (c a) (e a)) ∧
          (Pairwise fun a b => Disjoint (e a '' pushBox) (e b '' pushBox)) ∧
          F₂.bodyIndex φ T ≤ F.collarIndex + ∑ a, n a ∧
          ((F₂.bodyIndex φ T < F.collarIndex + ∑ a, n a ∧
              ∀ z ∈ F₂.body T, ∀ (s τ : ℝ) (R : Set N), ¬ F₂.IsPocket φ z s τ R) ∨
            F₂.collarIndex ≤ F₂.bodyIndex φ T ∧
              F₂.leading = (Finset.univ.val.map F.label, F₂.collarIndex, F.total,
                F.total - F.posDiscs.ncard, 2 * F.total - F.posRegions.ncard) ∧
              (F₂.IsNullOffBands φ → F.IsNullOffBands φ) ∧
              ∃ K, F₂.IsScreen φ K T ∧ ∀ a, e a '' pushBox ∩ P.side ⊆ K) := by
  classical
  obtain ⟨S, m₀, hret, hlevels, hS⟩ := h.exists_slides hφ hm hinc
  choose hm₀ hedge hcard hfaces hwit hplanar hcollar using hS
  obtain ⟨F₂, G, σ, ψ, hsl, hindex, hlead, hnull⟩ := S.exists_isSlid_self hN hφ hm h.transverse
    h.transverse_edge h.off_sutures hplanar h.arcs
  have hlab : Finset.univ.val.map F₂.label = Finset.univ.val.map F.label :=
    congrArg Prod.fst hlead
  have hscreen : S.screenOn F₂ φ univ = S.screen F₂ φ := by
    simp [Slides.screenOn, Slides.screen]
  -- a pattern at each core that faces the body
  have hpat : ∀ a : {b // S.FacesBody b}, ∃ (c : Fin (S.slopes a.1).card → ℝ)
      (e : OpenPartialHomeomorph (ℂ × ℝ) N),
      F₂.HasPushPattern φ (σ.symm (S.core a.1)) c e ∧
        e '' pushBox ⊆ S.chart a.1 '' slideBox (S.len a.1) := by
    rintro ⟨b, hb⟩
    refine (S.isSlideChart b).exists_pushPattern hφ (fun p hp h0 => ?_)
      (fun x hx hxc => hsl.mouth_subset b _ x (σ.apply_symm_apply _) hx hxc) (fun p hp h0 => ?_)
      hsl.eqOn_edge (fun _ _ => .of_forall fun _ _ => Iff.rfl) hb <;>
      obtain ⟨j, hj, h1, h2, h3, h4⟩ := hsl.box b p hp h0
    · obtain rfl : j = σ.symm (S.core b) := by rw [← hj, σ.symm_apply_apply]
      exact ⟨h1, h2, h3⟩
    · exact h4
  choose c e hpush hbox using hpat
  have hdisj : Pairwise fun a a' => Disjoint (e a '' pushBox) (e a' '' pushBox) := fun a a' ha =>
    (S.pairwise_disjoint fun he => ha (Subtype.ext he)).mono (hbox a) (hbox a')
  have hbase := fun b => hsl.base_ray hret hφ (hm₀ b) (hedge b) (hcard b) (hfaces b)
  obtain ⟨hle, hequal⟩ := hsl.bodyIndex_le hindex (hsl.body_inter_sutures_subset hret)
    (fun b m hm => hsl.disjoint_body_farSide hret hm)
    (fun b b' m hm m' hm' hne => hsl.disjoint_farSide hret hm hm' hne)
    (fun b m hm => (hsl.screenArc_ends hret hφ hm).1)
    (fun x hx => by
      obtain ⟨b, -⟩ := mem_iUnion.1 hx.1.1
      obtain ⟨b', m, t, hm, -, h1, h2, h3⟩ := (hsl.screenArc_ends hret hφ (hm₀ b)).2 x hx
      exact ⟨b', m, t, hm, h1, h2, h3⟩)
    (fun b m hm' hout => hsl.exists_far_suture_of_belowLevel hplanar hlevels hm'
      (S.isSlideChart b).top_mem.1 hout)
    hm₀ (fun b => h.cuts_nonempty hφ hm (S.isSlideChart b).toIsSlideBox) (fun b => (hbase b).2)
  have hedge' : ∀ b, ∃ m ∈ S.slopes b, (S.topArc b m ∩ P.edge).Nonempty := fun b =>
    ⟨m₀ b, hm₀ b, hedge b⟩
  have hslopes : ∀ b, (S.slopes b).Nonempty := fun b => ⟨m₀ b, hm₀ b⟩
  have hcollar' := fun b => (⟨m₀ b, hcollar b⟩ :
    ∃ m₁ H, F.IsSquareCollar φ (S.baseSquare b)
      (S.chart b '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 (S.reach b) ∧ p.2 = S.arc b p.1.re})
      (S.belowTop b m₁ ∪ S.topArc b m₁) (S.topArc b m₁) H)
  have hcore := fun y hoff s τ R hR => hsl.not_disjoint_of_isPocket h hN hm hP hne hE hn hchild
    hinc hslopes hcollar' (y := y) hoff s τ R hR
  have hbelow : ∀ b, ∀ m ∈ S.slopes b, ∀ l ∈ S.levels b,
      ((S.levelArc F₂ φ b m l ∩ P.edge) \ S.boxes).Nonempty →
      ((connectedComponentIn (discSet P F₂.core F₂.disc \ S.levelArc F₂ φ b m l)
        (S.point b m (5 / 2, 0)) ∩ P.sutures) \ S.boxes).Nonempty := fun b m hm l hl =>
    hsl.exists_far_suture_of_belowLevel hplanar hlevels hm hl
  -- no column is negative on all its lines, so no piece free of lines is negative
  have hcol := fun b x₀ hi hgap => hsl.exists_not_pocket hret h hN hm hP hne hE hn hchild hinc
    hlab hplanar hslopes hcollar' hcore hbelow (b := b) (x₀ := x₀) (hi := hi) hgap
  have hlit := fun z hoff =>
    hsl.not_isPocket_of_notMem_line hN hm hE hchild hcore hcol (z := z) hoff
  refine ⟨F₂, hsl.isTransversal, hlab, S.screen F₂ φ, hscreen ▸ ?_, hscreen ▸ hsl.isClosed_screenOn,
    fun x hx => hscreen ▸ hsl.eventually_mem_screenOn (hscreen.symm ▸ hx),
    fun x hx => hsl.mem_closure_body_screen hφ hx, _, inferInstance, _, _, c, e, hpush, hdisj, hle,
    hle.lt_or_eq.imp (fun hlt => ⟨hlt, fun z hz => hsl.not_isPocket_of_body hret hlit hz⟩)
      fun he => ⟨(hequal he).1, hlead, hnull, ?_⟩⟩
  · exact iUnion₂_subset fun b _ => iUnion₂_subset fun m _ => connectedComponentIn_subset _ _
  -- in the equality case every core has a planar witness
  have hgood : ∀ b, S.HasPlanarWitness b := fun b => by
    by_contra hb
    obtain ⟨x₀, hi, hgap, hall⟩ := hsl.exists_forall_isPocket_of_bad hφ hplanar hret h hN hm hE
      hchild hlit (hbelow b)
      ⟨hb, fun m hm he hw => hb (hwit b ⟨m, hm, he, hw⟩)⟩
      ((hequal he).2 b)
    obtain ⟨m, hm', hnot⟩ := hcol b x₀ hi hgap
    obtain ⟨s, τ, R, hR⟩ := hall m hm'
    exact hnot s τ R hR
  obtain ⟨K, hK, heK⟩ := hsl.exists_isScreenOn (B := univ)
    (fun b _ m hm => hsl.hasWitness_of_planar hφ (hgood b) hm) (β := fun a : {b // S.FacesBody b} =>
      a.1) (fun _ => mem_univ _) (fun a => σ.apply_symm_apply _)
    (fun a => Finset.card_ne_zero_of_mem (hm₀ a.1)) hpush hbox
  exact ⟨K, hscreen ▸ hK, heK⟩

end Canon.Sutured

end
