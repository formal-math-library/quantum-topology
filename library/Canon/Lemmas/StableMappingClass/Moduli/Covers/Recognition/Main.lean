/-
Curves near a branched cover are recognised by their branch values.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Assembly
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Eventually
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Maps

/-!
# Recognising curves by branch values

A curve that follows a branched cover is the model curve of its branch values: the values at
the critical points, the value and the smoothing at the nodes and the values at the marks.  So
curves with functions converging to a cover are eventually isomorphic to model curves of small
parameters, by maps near the given ones off the marks.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Follows.exists_nodalIso`
* `StableMappingClass.Moduli.CoverDiscs.Normalises.eventually_exists_nodalIso`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ}

/-- **A curve following a cover is a model curve**, by a map which is the lift away from the
small discs at the marks. -/
theorem Follows.exists_nodalIso {R η : ℝ} {D : StableNodalCurve g n}
    {h : C.carrier → D.carrier} {G : D.carrier → ℂ} {q : P → D.carrier}
    {neck : Fin C.nodes → Set D.carrier} {cap : Fin n → Set D.carrier} {U : Set C.carrier}
    {Φ : C.carrier → D.carrier} (hF : F.Follows f P r R η D h G q neck cap U Φ)
    (hN : F.Normalises f P r) :
    ∃ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), ‖w‖ ≤ 3 * η ∧
      ∃ e : RiemannSurface.Biholomorph (F.curve w ⟨f, P, r, hN⟩ hw).carrier D.carrier,
        IsNodalIso (F.curve w ⟨f, P, r, hN⟩ hw) D e ∧
        (∀ x, G (e.toEquiv x) = F.coverFun f r w hw x) ∧
        ∀ x : F.core, (∀ i, (x : C.carrier) ∉ F.disc (.inr i) (2 * η)) →
          (x : C.carrier) ∈ U ∧ e.toEquiv (F.ofCore w hw x) = Φ x := by
  classical
  obtain ⟨hcrit, hpair⟩ := hF.exists_branch_points hN
  choose p hQ hp using hcrit
  choose δc hδc hψc using fun j => hF.exists_crit_model j (hQ j) (hp j)
  choose δn tn hδn htn ht0 hψn using fun k => hF.exists_node_model k (hpair k)
  obtain ⟨Φ', ξ, hΦd, hΦi, hΦG, hΦeq, hmark, hmeet, hcover⟩ := hF.exists_core_map hN
  set w : Param F.crit C.nodes n := (δc, fun k => (δn k, tn k), ξ)
  have h3 : (0 : ℝ) ≤ 3 * η := by linarith [hF.pos]
  have hwle : ‖w‖ ≤ 3 * η := norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg h3).2 hδc,
    norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg h3).2 fun k =>
      norm_prod_le_iff.2 ⟨hδn k, htn k⟩, (pi_norm_le_iff_of_nonneg h3).2 fun i => (hmark i).1⟩⟩
  have hw : ‖w‖ < 1 / 8 := by linarith [hF.small]
  choose ψc hψc using fun j => hψc j w hw rfl
  choose ψn hψn hψpair using fun k => hψn k w hw rfl
  obtain ⟨Ψ, hΨd, hΨi, hΨglue, hΨG, hΨmem, hΨcover, hΨval⟩ := exists_pieces_map hF hw
    (Sum.elim ψc (Sum.elim ψn fun _ _ _ => Φ F.nonempty_core.some)) (by
      rintro (j | ⟨k, b⟩)
      exacts [hψc j, hψn k])
  have := F.riemannSurface_carrier w hw
  obtain ⟨e, he₁, he₂⟩ := F.exists_biholomorph_carrier hw hΦd hΦi hΨd hΨi
    (fun x s hs => by
      rw [hΨglue x s hs, hΦeq x (F.collar_subset_core s hs) fun i => ?_]
      rintro ⟨z, hz, rfl⟩
      obtain ⟨v, hv, he⟩ := hs
      have := (F.eq_of_symm_eq (mem_ball_zero_iff.1 hv.1).le
        ((mem_closedBall_zero_iff.1 hz).trans (by linarith [hF.small])) he).1
      simp at this)
    (fun x hx y hy he => by
      obtain ⟨c, hc⟩ := hΨmem y hy
      exact hmeet x hx c (he ▸ hc))
    fun y => by
      by_cases hy : ∃ c, y ∈ F.sitePart f r R η h G neck cap (F.cutSite c)
      · exact Or.inr (hΨcover _ hy.choose_spec)
      · exact Or.inl (hcover y (not_exists.1 hy))
  obtain ⟨ν, hν, hνmem⟩ := hF.exists_node_bijective
  refine ⟨w, hw, hwle, e, isNodalIso_of_equiv ((F.keptEquiv w).trans ((Equiv.subtypeEquivRight
    fun k => ht0 k).trans (Equiv.ofBijective ν hν))) (fun l => ?_) (fun i => ?_), fun x => ?_,
    fun x hx => ⟨hF.subset (hF.mem_outside_of_mem_core x.2 hx), (he₁ x).trans (hΦeq x x.2 hx)⟩⟩
  · -- the nodes
    rcases hK : F.keptEquiv w l with ⟨k, hk⟩
    have hval : ∀ b, e.toEquiv (F.specialPoint w hw (.inr (k, b))) = ψn k (.inr (k, b)) 0 :=
      fun b => by
      have hsrc : pieceSource w (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, b) := by
        simp only [pieceSource, hk, decide_true, Bool.and_true]
      have h0 : F.specialValue w (.inr (k, b)) = 0 := by
        cases b <;> simp [specialValue, halfPow, hk]
      have hmem := (specialValue_mem hw (F := F) (.inr (k, b))).1
      rw [hsrc, h0] at hmem
      refine (he₂ _).trans ?_
      change Ψ (F.shift (pieceSource w (.inr (k, b))) + F.specialValue w (.inr (k, b))) = _
      rw [hsrc, h0, hΨval _ _ hmem]
      rfl
    obtain ⟨⟨m, hm⟩, hmem⟩ := hψpair k hk
    set K : {k : Fin C.nodes // ¬Disjoint (neck k) (D.branchSet ∪ range D.mark)} :=
      ⟨k, (ht0 k).1 hk⟩
    have hmK : m = ν K := by
      obtain ⟨K', hK'⟩ := hν.2 m
      rw [← hK']
      refine congrArg ν (Subtype.ext ?_)
      by_contra hne
      refine Set.disjoint_left.1 (hF.disjoint (i := .inl K'.1) (j := .inl k)
        fun h' => hne (Sum.inl_injective h')) ?_ hmem
      rcases Sym2.eq_iff.1 hm with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1 ▸ hK' ▸ (hνmem K').1
      · exact h2 ▸ hK' ▸ (hνmem K').2
    have hl : D.node (ν K) = (e.toEquiv (F.specialPoint w hw (.inr (k, false))),
        e.toEquiv (F.specialPoint w hw (.inr (k, true)))) ∨
        D.node (ν K) = (e.toEquiv (F.specialPoint w hw (.inr (k, true))),
          e.toEquiv (F.specialPoint w hw (.inr (k, false)))) := by
      rw [hval, hval, ← hmK]
      rcases Sym2.eq_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inl (Prod.ext h1 h2), Or.inr (Prod.ext h1 h2)]
    change D.node (ν (Equiv.subtypeEquivRight (fun k => ht0 k) (F.keptEquiv w l))) =
        (e.toEquiv (F.specialPoint w hw (.inr ((F.keptEquiv w l).1, false))),
          e.toEquiv (F.specialPoint w hw (.inr ((F.keptEquiv w l).1, true)))) ∨
      D.node (ν (Equiv.subtypeEquivRight (fun k => ht0 k) (F.keptEquiv w l))) =
        (e.toEquiv (F.specialPoint w hw (.inr ((F.keptEquiv w l).1, true))),
          e.toEquiv (F.specialPoint w hw (.inr ((F.keptEquiv w l).1, false))))
    rw [hK]
    exact hl
  · -- the marks
    exact ((he₁ _).trans (hmark i).2).symm
  · -- the function
    obtain ⟨x | y, rfl⟩ := (F.model w hw).surjective_proj x
    · change G (e.toEquiv (F.ofCore w hw x)) = F.coverFun f r w hw (F.ofCore w hw x)
      rw [he₁, coverFun_ofCore, hΦG x x.2]
    · change G (e.toEquiv (F.ofPiece w hw y)) = F.coverFun f r w hw (F.ofPiece w hw y)
      rw [he₂, coverFun_ofPiece hN hw, hΨG y y.2]

/-- **Recognition of curves near a cover.**  If curves converge to `C` by maps `h a`, with
functions which have simple poles tending to those of the cover and tend to it, then eventually
they are model curves of small parameters, with the cover's model function, by maps near `h a`
on the core off small discs at the marks. -/
theorem Normalises.eventually_exists_nodalIso (hN : F.Normalises f P r)
    (hf0 : ∀ p ∈ P, f p = 0) {α : Type*} {l : Filter α} {D : α → StableNodalCurve g n}
    {h : ∀ a, C.carrier → (D a).carrier} {ρ ε : α → ℝ} (hρ : Tendsto ρ l (𝓝[>] 0))
    (hD : ∀ᶠ a in l, IsNearlyWithinBy F.siteCoord (ρ a) (ε a) (D a) (h a))
    (H : IsCurveLimit l C.node (fun a => (D a).node) h (range F.siteCentre))
    {q : ∀ a, P → (D a).carrier} (hq : IsPoleFamily l h Subtype.val q)
    {G : ∀ a, (D a).carrier → ℂ} (hG : ∀ a, G a ∈ polarFunctions (D a).node (q a))
    (hconv : ∀ K, IsCompact K → Disjoint K (range F.siteCentre ∪ P) →
      TendstoUniformlyOn (fun a x => G a (h a x)) f l K)
    {O : Set (C.carrier × C.carrier)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O)
    {U : Set (Param F.crit C.nodes n)} (hU : U ∈ 𝓝 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in l, ∃ w ∈ U, ∃ (hw : ‖w‖ < 1 / 8)
      (e : RiemannSurface.Biholomorph (F.curve w ⟨f, P, r, hN⟩ hw).carrier (D a).carrier),
      IsNodalIso (F.curve w ⟨f, P, r, hN⟩ hw) (D a) e ∧
      (∀ x, G a (e.toEquiv x) = F.coverFun f r w hw x) ∧
      ∀ x : F.core, (∀ i, (x : C.carrier) ∉ F.openDisc (.inr i) η) →
        ∃ y, ((x : C.carrier), y) ∈ O ∧ h a y = e.toEquiv (F.ofCore w hw x) := by
  obtain ⟨R, hR⟩ := hN.exists_radius
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨η', hη', h1, h2, h3, h4⟩ : ∃ η', 0 < η' ∧ η' < 1 / 32 ∧ η' < R - 2 ∧ 2 * η' < η ∧
      3 * η' ≤ δ := by
    have h1 : 0 < min (min (1 / 32) (R - 2)) (min η δ) :=
      lt_min (lt_min (by norm_num) (by linarith [hR.two_lt])) (lt_min hη hδ)
    have h2 := min_le_left (min (1 / 32) (R - 2)) (min η δ)
    have h3 := min_le_right (min (1 / 32) (R - 2)) (min η δ)
    refine ⟨min (min (1 / 32) (R - 2)) (min η δ) / 4, by linarith, ?_, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (1 / 32) (R - 2), min_le_right (1 / 32) (R - 2),
        min_le_left η δ, min_le_right η δ]
  filter_upwards [hN.eventually_follows hR hf0 hρ hD H hq hG hconv hη' h1 h2 hO hdiag]
    with a ha
  obtain ⟨neck, cap, V, Φ, hF, hnear⟩ := ha
  obtain ⟨w, hw, hwle, e, he, hG', hΦ⟩ := hF.exists_nodalIso hN
  refine ⟨w, hδU (mem_closedBall_zero_iff.2 (hwle.trans h4)), hw, e, he, hG', fun x hx => ?_⟩
  obtain ⟨hxV, hex⟩ := hΦ x fun i hi =>
    hx i (image_mono (closedBall_subset_ball h3) hi)
  obtain ⟨y, hy, hhy⟩ := hnear x hxV
  exact ⟨y, hy, hhy.trans hex.symm⟩

end StableMappingClass.Moduli.CoverDiscs
