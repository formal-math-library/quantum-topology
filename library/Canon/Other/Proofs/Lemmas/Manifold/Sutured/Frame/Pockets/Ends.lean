import Canon.Other.Proofs.Lemmas.Combinatorics.NoncrossingPairs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.ChordPhases
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.SideLoops
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscChain

/-!
# The ends of a pocket

An end of a pocket is an arc alone at its patch, or a segment of the rim of the piece in the edge
that cuts off with its chord a half disc of the edge off the sutures, the cores and the piece. The
chords do not cross, so two of them join neighbours on the rim of the piece and there are two ends.
With normal rim every patch meets the piece, so the half discs lie in the closure of the pocket,
which may hold other pieces of the discs.

## Main definitions

* `Canon.Sutured.Frame.IsPocketEnd`

## Main results

* `Canon.Sutured.Frame.IsPocket.exists_bandEnd`
* `Canon.Sutured.Frame.IsPocket.exists_ends`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ : N → ℂ}

/-- `u` is an end of the pocket `R` of the piece of `z`: an arc alone at its patch, or the upper
half rim of a half disc in the edge off the sutures and cores that meets the closure of the piece
in it alone, has its lower half rim in the sheet and lies in the closure of the pocket. The sheet
meets the half disc in the lower half rim alone and near `u` the discs meet it in `u` alone. -/
def IsPocketEnd (F : Frame O P) (φ : N → ℂ) (z : N) (R : Set N) {n : ℕ} (arc : Fin n → Set N)
    (u : Set N) : Prop :=
  (∃ j, u = arc j ∧ ∀ x ∈ arc j, ∀ k,
      arc k ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x → k = j) ∨
  ∃ g : ℂ → N, IsDiscMap g ∧ u = g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} ∧
    g '' closedBall 0 1 ⊆ P.edge \ P.sutures ∧
    (∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0) ∧
    g '' closedBall 0 1 ∩ closure (F.openPiece φ z) = u ∧
    g '' {w | ‖w‖ = 1 ∧ w.im ≤ 0} ⊆ φ ⁻¹' {1} ∧ u ∩ φ ⁻¹' {1} = {g 1, g (-1)} ∧
    g '' closedBall 0 1 ⊆ closure R ∧
    g '' closedBall 0 1 ∩ φ ⁻¹' {1} ⊆ g '' {w | ‖w‖ = 1 ∧ w.im ≤ 0} ∧
    ∀ y ∈ u, ∀ᶠ v in 𝓝 y, v ∈ g '' closedBall 0 1 ∩ discSet P F.core F.disc → v ∈ u

namespace IsPocket

/-- A closed curve and a path between two points make one disjoint loop. -/
private theorem exists_loop {X : Type*} [TopologicalSpace X] {c e : ℝ → X} {a b : ℝ} (hab : a < b)
    (hc : Continuous c) (hci : InjOn c (Icc a b)) (he : Continuous e) (hei : InjOn e (Icc 0 1))
    (h0 : e 0 = c a) (h1 : e 1 = c b)
    (hint : c '' Icc a b ∩ e '' Icc 0 1 ⊆ {c a, c b}) :
    ∃ ℓ : ℝ → X, Continuous ℓ ∧ Periodic ℓ 1 ∧ InjOn ℓ (Ico 0 1) ∧
      range ℓ = c '' Icc a b ∪ e '' Icc 0 1 := by
  set p : ℝ → X := fun t => if t ≤ 1 / 2 then c (a + 2 * t * (b - a)) else e (2 - 2 * t)
  have hp : Continuous p := Continuous.if_le (hc.comp (by fun_prop)) (he.comp (by fun_prop))
    continuous_id continuous_const fun t ht => by
      rw [show t = 1 / 2 from ht]
      norm_num [h1]
  have hends : p 1 = p 0 := by norm_num [p, h0]
  have hlow : ∀ t ∈ Icc (0 : ℝ) (1 / 2), a + 2 * t * (b - a) ∈ Icc a b := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have himg : p '' Icc 0 1 = c '' Icc a b ∪ e '' Icc 0 1 := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨t, ht, rfl⟩
      by_cases h : t ≤ 1 / 2
      · exact .inl (by simp only [p, if_pos h]; exact mem_image_of_mem c (hlow t ⟨ht.1, h⟩))
      · exact .inr (by
          simp only [p, if_neg h]
          exact mem_image_of_mem e ⟨by linarith [ht.2], by linarith [not_le.1 h]⟩)
    · rintro _ ⟨v, hv, rfl⟩
      have hd : 0 < b - a := sub_pos.2 hab
      have hle : (v - a) / (2 * (b - a)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith [hv.2]
      refine ⟨(v - a) / (2 * (b - a)),
        ⟨div_nonneg (sub_nonneg.2 hv.1) (by positivity), hle.trans (by norm_num)⟩, ?_⟩
      simp only [p, if_pos hle]
      congr 1
      field_simp
      ring
    · rintro _ ⟨v, hv, rfl⟩
      rcases hv.2.eq_or_lt with rfl | hlt
      · refine ⟨1 / 2, by norm_num, ?_⟩
        norm_num [p, h1]
      refine ⟨1 - v / 2, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
      simp only [p, if_neg (show ¬ 1 - v / 2 ≤ 1 / 2 by linarith)]
      congr 1
      ring
  refine ⟨p ∘ Int.fract, ContinuousOn.comp_fract'' hp.continuousOn hends.symm,
    fun t => by simp [comp_apply], fun u hu v hv huv => ?_, ?_⟩
  · rw [comp_apply, comp_apply, Int.fract_eq_self.2 hu, Int.fract_eq_self.2 hv] at huv
    have key : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) (1 / 2) → v ∈ Ioo (1 / 2) (1 : ℝ) →
        c (a + 2 * u * (b - a)) ≠ e (2 - 2 * v) := fun u v hu hv he' => by
      have hv' : 2 - 2 * v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      rcases hint ⟨mem_image_of_mem c (hlow u hu), he' ▸ mem_image_of_mem e hv'⟩ with h' | h' <;>
        rw [he'] at h'
      · linarith [hv.2, hei hv' (left_mem_Icc.2 zero_le_one) (h'.trans h0.symm)]
      · linarith [hv.1, hei hv' (right_mem_Icc.2 zero_le_one) (h'.trans h1.symm)]
    by_cases hu' : u ≤ 1 / 2 <;> by_cases hv' : v ≤ 1 / 2 <;>
      simp only [p, hu', hv', ↓reduceIte] at huv
    · have := hci (hlow u ⟨hu.1, hu'⟩) (hlow v ⟨hv.1, hv'⟩) huv
      nlinarith
    · exact absurd huv (key u v ⟨hu.1, hu'⟩ ⟨not_le.1 hv', hv.2⟩)
    · exact absurd huv.symm (key v u ⟨hv.1, hv'⟩ ⟨not_le.1 hu', hu.2⟩)
    · have := hei ⟨by linarith [hu.2], by linarith [not_le.1 hu']⟩
        ⟨by linarith [hv.2], by linarith [not_le.1 hv']⟩ huv
      linarith
  · rw [← himg]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact mem_image_of_mem p ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl | hlt
      · exact ⟨0, by simp [hends]⟩
      · exact ⟨t, by simp [Int.fract_eq_self.2 ⟨ht.1, hlt⟩]⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N} {n : ℕ} {arc part : Fin n → Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
  (A : F.HasOuterParts φ z arc part)
  (hN : IsOrientableManifold 3 N) (hn : P.HasNormalRim φ) (hP : P.IsTaut)
  (hne : P.sutures.Nonempty)
  (hE : IsConnected P.edge) (hm : P.MeetsEdge φ)
  (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
    (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
      C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
  (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty)
include h hφ hpos A hm hinc

omit A hm hinc [SimplyConnectedSpace N] [SigmaCompactSpace N] in
/-- Where the closure of the pocket comes to a point of the edge in the piece or at the sheet, the
edge off it is connected nearby. -/
private theorem exists_edge_outside {p : N} (hp : p ∈ closure R ∩ P.edge)
    (hp' : p ∈ closure (F.openPiece φ z) ∨ φ p = 1) {V : Set N} (hV : V ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ V ∧ IsPreconnected (W ∩ (P.edge \ closure R)) := by
  have hhalf : ∀ c : ℝ, Convex ℝ {a : ℝ | 0 < c * a} := fun c =>
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c)
  have hσ : σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hs : s ≠ 0 := fun hs => by simpa [hs] using h.mul_self_sign
  have hd' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun v => (F.disc v).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  by_cases hpK : p ∈ closure (F.openPiece φ z)
  · have hpS : p ∈ discSet P F.core F.disc :=
      closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hpK
    by_cases h1 : φ p = 1
    · obtain ⟨W, hW, hpW, hWU, -, -, hbox⟩ := exists_submersion_box
        (P.isCompactSide.contMDiff.prodMk_space (hφ.contMDiff_im.prodMk_space hd'))
        (hpos.transverse_edge p hpS hp.2 h1)
        (inter_mem hV (h.eventually_mem_closure_arc hφ hpos hpK h1))
      refine ⟨W, hW.mem_nhds hpW, fun v hv => (hWU hv).1, ?_⟩
      set G : N → ℝ × ℝ × ℝ := fun v => (P.height v, (φ v).im, (F.disc v).im)
      set Z₁ : Set (ℝ × ℝ × ℝ) := {0} ×ˢ {a | 0 < σ * a} ×ˢ univ
      set Z₂ : Set (ℝ × ℝ × ℝ) := {0} ×ˢ univ ×ˢ {a | 0 < -s * a}
      set Z : Set (ℝ × ℝ × ℝ) := {0} ×ˢ {a | 0 < σ * a} ×ˢ {a | 0 < -s * a}
      have hadh : ∀ c : ℝ, c ≠ 0 → (0 : ℝ) ∈ closure {a : ℝ | 0 < c * a} := fun c hc => by
        refine mem_closure_of_tendsto (f := fun t => t * c) (b := 𝓝[>] (0 : ℝ))
          (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul c)).mono_left
            nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        show 0 < c * (t * c)
        nlinarith [mul_pos ht (mul_self_pos.2 hc)]
      obtain ⟨w, hwW, hw⟩ : (W ∩ G ⁻¹' Z).Nonempty := closure_nonempty_iff.1 ⟨p,
        (hbox Z ((convex_singleton 0).prod ((hhalf _).prod (hhalf _)))).2 p hpW (by
          rw [closure_prod_eq, closure_prod_eq]
          refine ⟨subset_closure hp.2, ?_, ?_⟩
          · simpa [G, h1] using hadh σ hσ
          · simpa [G, show F.disc p = 1 from hpS.2] using hadh (-s) (neg_ne_zero.2 hs))⟩
      have heq : W ∩ (P.edge \ closure R) = W ∩ G ⁻¹' Z₁ ∪ W ∩ G ⁻¹' Z₂ := by
        ext v
        constructor
        · rintro ⟨hv, hv0, hvR⟩
          by_cases hle : σ * (φ v).im ≤ 0
          · refine .inr ⟨hv, hv0, trivial, show 0 < -s * (F.disc v).im from ?_⟩
            have := not_le.1 fun hsd => hvR ((hWU hv).2.2 ⟨(Eq.symm hv0).le, hle, hsd⟩)
            linarith
          · exact .inl ⟨hv, hv0, not_le.1 hle, trivial⟩
        · rintro (⟨hv, hv0, (hlt : 0 < σ * (φ v).im), -⟩ |
            ⟨hv, hv0, -, (hlt : 0 < -s * (F.disc v).im)⟩)
          · exact ⟨hv, hv0, fun hvR => ((hWU hv).2.1 hvR).2.1.not_gt hlt⟩
          · exact ⟨hv, hv0, fun hvR => by nlinarith [((hWU hv).2.1 hvR).2.2]⟩
      rw [heq]
      exact (hbox Z₁ ((convex_singleton 0).prod ((hhalf _).prod convex_univ))).1.union w
        ⟨hwW, hw.1, hw.2.1, trivial⟩ ⟨hwW, hw.1, trivial, hw.2.2⟩
        (hbox Z₂ ((convex_singleton 0).prod (convex_univ.prod (hhalf _)))).1
    · obtain ⟨W, hW, hpW, hWU, -, -, hbox⟩ := exists_submersion_box
        (P.isCompactSide.contMDiff.prodMk_space hd') (F.transverse_edge p hpS hp.2)
        (inter_mem hV (h.eventually_mem_closure_edge_piece hφ hpos hpK hp.2 h1))
      refine ⟨W, hW.mem_nhds hpW, fun v hv => (hWU hv).1, ?_⟩
      convert (hbox _ ((convex_singleton (0 : ℝ)).prod (hhalf (-s)))).1 using 1
      ext v
      constructor
      · rintro ⟨hv, hv0, hvR⟩
        have := not_le.1 fun hsd => hvR ((hWU hv).2.2 ⟨(Eq.symm hv0).le, hsd⟩)
        exact ⟨hv, hv0, show 0 < -s * (F.disc v).im by linarith⟩
      · rintro ⟨hv, hv0, (hlt : 0 < -s * (F.disc v).im)⟩
        exact ⟨hv, hv0, fun hvR => by nlinarith [((hWU hv).2.1 hvR).2]⟩
  · have h1 : φ p = 1 := hp'.resolve_left hpK
    obtain ⟨W, hW, hpW, hWU, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im) (hφ.transverse p hp.2 h1)
      (inter_mem hV (h.eventually_mem_closure_sheet hφ hpos hp.1 h1 hpK))
    refine ⟨W, hW.mem_nhds hpW, fun v hv => (hWU hv).1, ?_⟩
    convert (hbox _ ((convex_singleton (0 : ℝ)).prod (hhalf σ))).1 using 1
    ext v
    constructor
    · rintro ⟨hv, hv0, hvR⟩
      exact ⟨hv, hv0, not_le.1 fun hle => hvR ((hWU hv).2.2 ⟨(Eq.symm hv0).le, hle⟩)⟩
    · rintro ⟨hv, hv0, (hlt : 0 < σ * (φ v).im)⟩
      exact ⟨hv, hv0, fun hvR => ((hWU hv).2.1 hvR).2.not_gt hlt⟩

omit A hm hinc [SimplyConnectedSpace N] [SigmaCompactSpace N] in
/-- Where the piece comes to the edge off the sheet the discs are the closure of the piece. -/
private theorem eventually_discSet_subset_closure_piece {p : N}
    (hp : p ∈ closure (F.openPiece φ z)) (h1 : φ p ≠ 1) :
    ∀ᶠ v in 𝓝 p, v ∈ discSet P F.core F.disc → v ∈ closure (F.openPiece φ z) := by
  have hφc := hφ.contMDiff.continuous
  have hpS : p ∈ discSet P F.core F.disc :=
    closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1) F.isCompact_discSet.isClosed hp
  obtain ⟨W, hW, hpW, hWU, hbox⟩ := Piece.exists_sideBox
    (Complex.imCLM.contMDiff.comp F.contMDiff :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im) hpS.1.1
    (fun _ => surjective_mfderiv_of_ne_zero (F.regular p hpS)) (F.transverse_edge p hpS)
    ((F.eventually_mem_discSet_iff hpS).and (hφc.continuousAt.eventually_ne h1))
  obtain ⟨hc, hcl⟩ := hbox {(0 : ℝ)} (convex_singleton 0)
  obtain ⟨k, hkW, hk⟩ := mem_closure_iff.1 hp W hW hpW
  obtain ⟨hkS, hkU⟩ := F.openPiece_subset φ z hk
  filter_upwards [hW.mem_nhds hpW] with v hv hvS
  refine closure_mono ?_ (hcl v hv hvS.1.1
    (subset_closure (by simp [show F.disc v = 1 from hvS.2])))
  rw [show F.openPiece φ z = F.openPiece φ k from connectedComponentIn_eq hk]
  refine hc.subset_connectedComponentIn
    ⟨hkW, Piece.pos_of_mem_openCut hkU, by simp [show F.disc k = 1 from hkS.2]⟩ fun u hu => ?_
  obtain ⟨hu1, hu3⟩ := hWU hu.1
  exact ⟨hu1.2 ⟨hu.2.1.le,
    fun i hi => absurd hi (h.core_neg_of_mem_closure_piece hpos hφc hp i).ne, hu.2.2⟩,
    Piece.mem_openCut hu.2.1 hu3⟩

variable {q : ℂ → N} {α β : Fin n → ℝ}
  (hC : CircleArcsData (fun t => q (anglePoint t)) α β)
  (hq : IsDiscMap q) (hqc : q '' closedBall 0 1 = closure (F.openPiece φ z))
  (hqb : q '' ball 0 1 = F.openPiece φ z)
  (hqs : q '' sphere 0 1 = closure (F.openPiece φ z) ∩ (P.edge ∪ φ ⁻¹' {1}))
  (hk : ∀ k, (fun t => q (anglePoint t)) '' Icc (α k) (β k) = arc k ∧
    ({q (anglePoint (α k)), q (anglePoint (β k))} : Set N) = arc k ∩ P.edge)
  (hrest : hC.rest = closure (F.openPiece φ z) ∩ P.edge)
  (hends : hC.ends = closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}))
include hN hn hP hne hE hchild hq hqc hqb hqs hk hrest hends

/-- A segment of the piece in the edge whose two ends are joined by a chord is an end. -/
theorem exists_bandEnd {a b : ℝ} (hab : a < b) (hba : b < a + 2 * π)
    (ha : q (anglePoint a) ∈ hC.ends) (hb : q (anglePoint b) ∈ hC.ends)
    (hseg : (fun t => q (anglePoint t)) '' Icc a b ⊆ hC.rest)
    (hfree : ∀ t ∈ Ioo a b, q (anglePoint t) ∉ hC.ends)
    (hchord : q (anglePoint b) ∈ connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1})
      (q (anglePoint a))) :
    F.IsPocketEnd φ z R arc ((fun t => q (anglePoint t)) '' Icc a b) := by
  classical
  have hφc := hφ.contMDiff.continuous
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  set c := fun t => q (anglePoint t)
  set T := closure R ∩ P.edge ∩ φ ⁻¹' {1}
  set band := (closure R ∩ P.edge) \ φ ⁻¹' {1}
  have hKR := h.closure_piece_subset hφ
  have haV := hends.subset ha
  have hbV := hends.subset hb
  have hKT : ∀ v ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}), v ∈ T := fun v hv =>
    ⟨⟨hKR hv.1, hv.2.1⟩, hv.2.2⟩
  have hne' : c a ≠ c b := fun e => hab.ne (hC.injective_window (w := a) ⟨le_rfl, by linarith⟩
    ⟨hab.le, hba⟩ e)
  obtain ⟨y, -, -, hcomp, ⟨e, hec, hei, he0, he1, heΓ⟩, -⟩ :=
    h.exists_chord hφ hpos A hm hinc haV
  set Γ := connectedComponentIn T (c a)
  obtain rfl : c b = y := (hcomp.subset ⟨hchord, hbV.1⟩).resolve_left hne'.symm
  set I := c '' Icc a b
  have hcc : Continuous c := hC.continuous
  have hIK : ∀ v ∈ I, v ∈ closure (F.openPiece φ z) ∧ v ∈ P.edge := fun v hv =>
    hrest.subset (hseg hv)
  have hIclosed : IsClosed I := (isCompact_Icc.image hcc).isClosed
  have hΓT : Γ ⊆ T := connectedComponentIn_subset _ _
  have hI1 : ∀ v ∈ I, φ v = 1 → v = c a ∨ v = c b := by
    rintro _ ⟨t, ht, rfl⟩ h1
    by_contra! hne''
    refine hfree t ⟨ht.1.lt_of_ne fun e' => hne''.1 (e' ▸ rfl),
      ht.2.lt_of_ne fun e' => hne''.2 (e' ▸ rfl)⟩ (hends.ge ?_)
    exact ⟨(hIK _ (mem_image_of_mem c ht)).1, (hIK _ (mem_image_of_mem c ht)).2, h1⟩
  -- the band at the segment
  set t₀ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by simp only [t₀]; linarith, by simp only [t₀]; linarith⟩
  have hIo : c '' Ioo a b ⊆ band := by
    rintro _ ⟨t, ht, rfl⟩
    have htI := hIK _ (mem_image_of_mem c (Ioo_subset_Icc_self ht))
    exact ⟨⟨hKR htI.1, htI.2⟩, fun h1 => hfree t ht (hends.ge ⟨htI.1, htI.2, h1⟩)⟩
  set B := connectedComponentIn band (c t₀)
  have hBb : B ⊆ band := connectedComponentIn_subset _ _
  have hIB : c '' Ioo a b ⊆ B := (isPreconnected_Ioo.image c
    hcc.continuousOn).subset_connectedComponentIn (mem_image_of_mem c ht₀) hIo
  have hBp : IsPreconnected B := isPreconnected_connectedComponentIn
  have ht₀B : c t₀ ∈ B := hIB (mem_image_of_mem c ht₀)
  have hedge : IsClosed P.edge := isClosed_eq P.continuous_height continuous_const
  have hclB : closure B ⊆ closure R ∩ P.edge :=
    closure_minimal (fun v hv => (hBb hv).1) (isClosed_closure.inter hedge)
  have hBrel : ∀ v ∈ closure B, φ v ≠ 1 → v ∈ B := fun v hv h1 =>
    (hBp.subset_closure (subset_insert v B)
      (insert_subset hv subset_closure)).subset_connectedComponentIn (F := band) (.inr ht₀B)
      (insert_subset (show v ∈ band from ⟨hclB hv, h1⟩) hBb) (mem_insert v B)
  -- along the chords the band is one
  have hprop : ∀ p ∈ T, p ∈ closure B →
      ∀ᶠ v in 𝓝 p, v ∈ closure R ∩ P.edge → v ∈ closure B := by
    intro p hp hpB
    obtain ⟨W, hW, -, hWp, -⟩ := h.exists_band_nhds hφ hpos hp.1 hp.2 (V := univ) univ_mem
    obtain ⟨v, hvW, hvB⟩ := mem_closure_iff_nhds.1 hpB W hW
    have hWB : W ∩ band ⊆ B := fun w hw =>
      (hWp.union v (show v ∈ W ∩ band from ⟨hvW, hBb hvB⟩) hvB hBp).subset_connectedComponentIn
        (F := band) (.inr ht₀B) (union_subset inter_subset_right hBb) (.inl hw)
    filter_upwards [interior_mem_nhds.2 hW] with w hw hwR
    by_cases h1 : φ w = 1
    · obtain ⟨W', -, hW'W, -, hwcl⟩ :=
        h.exists_band_nhds hφ hpos hwR h1 (isOpen_interior.mem_nhds hw)
      exact closure_mono (fun u hu => hWB ⟨interior_subset (hW'W hu.1), hu.2⟩) hwcl
    · exact subset_closure (hWB ⟨interior_subset hw, hwR, h1⟩)
  have hTB : ∀ p ∈ T, p ∈ closure B → connectedComponentIn T p ⊆ closure B := by
    intro p hp hpB v hv
    by_contra hvB
    obtain ⟨w, hwT, hw1, hw2⟩ := (isPreconnected_connectedComponentIn (F := T) (x := p))
      (interior {w | w ∈ closure R ∩ P.edge → w ∈ closure B}) (closure B)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl
      (fun w hw => (em (w ∈ closure B)).imp (fun hwB => mem_interior_iff_mem_nhds.2
        (hprop w (connectedComponentIn_subset _ _ hw) hwB)) id)
      ⟨p, mem_connectedComponentIn hp, mem_interior_iff_mem_nhds.2 (hprop p hp hpB)⟩ ⟨v, hv, hvB⟩
    exact hw2 (interior_subset (s := {w | w ∈ closure R ∩ P.edge → w ∈ closure B}) hw1
      (connectedComponentIn_subset _ _ hwT).1)
  -- the band comes to the piece in the segment alone
  have hBI : ∀ v ∈ B, v ∈ closure (F.openPiece φ z) → v ∈ I := by
    intro v hv hvK
    obtain ⟨w, hw, hwe⟩ := hqs.ge ⟨hvK, .inl (hBb hv).1.2⟩
    obtain ⟨t, ht, rfl⟩ := exists_anglePoint_eq a (mem_sphere_zero_iff_norm.1 hw)
    rw [← hwe] at hv ⊢
    by_contra hvI
    have htb : b < t := not_le.1 fun hle => hvI ⟨t, ⟨ht.1, hle⟩, rfl⟩
    exact h.not_connected_across_chord hφ hpos A hC hq hqc hqb hqs hk hN hE hm hinc hchild
      ht₀.1 ht₀.2 htb ht.2 haV hchord hBp hBb ht₀B hv
  have hclBI : ∀ v ∈ closure B, v ∈ closure (F.openPiece φ z) → v ∈ I := by
    intro v hv hvK
    by_cases h1 : φ v = 1
    swap
    · exact hBI v (hBrel v hv h1) hvK
    by_contra hvI
    have hvV : v ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}) := ⟨hvK, (hclB hv).2, h1⟩
    obtain ⟨w, hw, hwK⟩ := mem_closure_iff_nhds.1 (hC.mem_closure_rest_diff_ends (hends.ge hvV)) _
      (inter_mem (hprop v (hKT v hvV) hv) (hIclosed.isOpen_compl.mem_nhds hvI))
    have hwr := hrest.subset hwK.1
    have hw1 : φ w ≠ 1 := fun e' => hwK.2 (hends.ge ⟨hwr.1, hwr.2, e'⟩)
    exact hw.2 (hBI w (hBrel w (hw.1 ⟨hKR hwr.1, hwr.2⟩) hw1) hwr.1)
  have hIclB : I ⊆ closure B := by
    refine ((image_mono (closure_Ioo hab.ne).ge).trans
      (image_closure_subset_closure_image hcc)).trans (closure_mono hIB)
  have hΓB : Γ ⊆ closure B :=
    hTB _ (hKT _ haV) (hIclB (mem_image_of_mem c (left_mem_Icc.2 hab.le)))
  set Y := closure B
  have hYc : IsClosed Y := isClosed_closure
  have hYe : Y ⊆ P.edge \ P.sutures := fun v hv => ⟨(hclB hv).2, fun hs' => by
    simpa [show P.sign v = 0 from hs'.2] using
      h.sign_pos_of_mem_closure hφ hpos (hclB hv).1 hs'.1⟩
  -- no patch is off the piece, so the band has no holes
  have hhole : ∀ p ∈ Y, φ p = 1 → p ∈ Γ := by
    intro p hp h1
    by_contra hpΓ
    have hpT : p ∈ T := ⟨hclB hp, h1⟩
    refine h.not_disjoint_patch hφ hpos hN hn hP hne hm hinc ⟨(hclB hp).1, h1⟩
      (h.disjoint_patch_of_disjoint hφ hpos A hm hinc hpT ?_)
    refine disjoint_left.2 fun v hv hvK => hpΓ ?_
    have hvI := hclBI v (hTB p hpT hp hv) hvK
    have hvT := connectedComponentIn_subset _ _ hv
    have hvΓ : v ∈ Γ := by
      rcases hI1 v hvI hvT.2 with rfl | rfl
      exacts [mem_connectedComponentIn (hKT _ haV), hchord]
    show p ∈ connectedComponentIn T (c a)
    rw [connectedComponentIn_eq hvΓ, ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn hpT
  have hYopen : ∀ p ∈ Y, p ∉ I → p ∉ Γ → ∀ᶠ v in 𝓝 p, v ∈ P.edge → v ∈ Y := by
    intro p hp hpI hpΓ
    have h1 : φ p ≠ 1 := fun h1 => hpΓ (hhole p hp h1)
    obtain ⟨W', hW', hpW', hW'U, -, -, hbox⟩ := exists_submersion_box
      P.isCompactSide.contMDiff
      (surjective_mfderiv_of_ne_zero (P.isCompactSide.regular p (hclB hp).2))
      (h.eventually_mem_band hφ ⟨hclB hp, h1⟩ fun hK => hpI (hclBI p hp hK))
    filter_upwards [hW'.mem_nhds hpW'] with v hv hv0
    have hpm : p ∈ W' ∩ P.height ⁻¹' {0} := ⟨hpW', (hclB hp).2⟩
    exact subset_closure (((hbox _ (convex_singleton (0 : ℝ))).1.union p hpm
      (hBrel p hp h1) hBp).subset_connectedComponentIn (F := band) (.inr ht₀B)
      (union_subset (fun w hw => hW'U hw.1 hw.2) hBb) (.inl ⟨hv, hv0⟩))
  -- the loop of the segment and the chord bounds a disc in the edge
  have hIΓ : I ∩ Γ ⊆ {c a, c b} := fun v hv => hcomp.subset ⟨hv.2, (hIK v hv.1).1⟩
  obtain ⟨ℓ, hℓ, hℓp, hℓi, hℓr⟩ := exists_loop hab hcc
    (fun u hu v hv e' => hC.injective_window (w := a) ⟨hu.1, by linarith [hu.2]⟩
      ⟨hv.1, by linarith [hv.2]⟩ e') hec hei he0 he1 (heΓ.symm ▸ hIΓ)
  rw [heΓ] at hℓr
  have hℓR : ∀ t, ℓ t ∈ closure R ∩ P.edge := fun t => by
    rcases hℓr.subset (mem_range_self t) with hv | hv
    exacts [⟨hKR (hIK _ hv).1, (hIK _ hv).2⟩, (hΓT hv).1]
  obtain ⟨D₀, hD₀, hD₀s, hD₀ℓ⟩ := h.exists_disc_of_loop hφ hpos hℓ hℓp fun t => (hℓR t).1
  have hturn : ∀ w ∈ sphere (0 : ℂ) 1, ∃ t ∈ Ico (0 : ℝ) 1,
      Complex.exp (2 * π * Complex.I * t) = w := fun w hw => by
    obtain ⟨r, hr, hrw⟩ := exists_anglePoint_eq 0 (mem_sphere_zero_iff_norm.1 hw)
    have hπ := Real.two_pi_pos
    refine ⟨r / (2 * π), ⟨div_nonneg hr.1 hπ.le, (div_lt_one hπ).2 (by simpa using hr.2)⟩, ?_⟩
    rw [← hrw]
    unfold anglePoint
    congr 1
    push_cast
    field_simp
  have hD₀r : D₀ '' sphere 0 1 = range ℓ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t, -, rfl⟩ := hturn w hw
      exact ⟨t, (hD₀ℓ t).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_exp_turn t), hD₀ℓ t⟩
  obtain ⟨E', hE', hE'm, hE'r⟩ := hP.exists_disc_edge hN hne hD₀ hD₀s
    (fun u hu v hv huv => by
      obtain ⟨t, ht, rfl⟩ := hturn u hu
      obtain ⟨r, hr, rfl⟩ := hturn v hv
      rw [hD₀ℓ, hD₀ℓ] at huv
      rw [hℓi ht hr huv])
    (fun w hw => by
      obtain ⟨t, -, rfl⟩ := hturn w hw
      rw [hD₀ℓ]
      exact ⟨(hℓR t).2, fun hs' => by
        simpa [show P.sign (ℓ t) = 0 from hs'.2] using
          h.sign_pos_of_mem_closure hφ hpos (hℓR t).1 hs'.1⟩)
  rw [hD₀r, hℓr] at hE'r
  have hE'e : MapsTo E' (closedBall 0 1) P.edge := fun w hw => (hE'm hw).1
  obtain ⟨V₀, hV₀, hV₀e⟩ := hE'.exists_isOpen_inter_eq P.hasPlaneCharts_edge hE'e
  -- the disc is filled by the band and what lies beyond its holes
  have hsub : E' '' ball 0 1 ⊆ Y := by
    by_contra hnot
    have hrimY : I ∪ Γ ⊆ Y := union_subset hIclB hΓB
    have hoff : ∀ v ∈ E' '' ball 0 1, v ∉ I ∧ v ∉ Γ := by
      rintro _ ⟨w, hw, rfl⟩
      refine not_or.1 fun hm' => ?_
      obtain ⟨u, hu, hue⟩ := hE'r.ge hm'
      rw [hE'.injOn (sphere_subset_closedBall hu) (ball_subset_closedBall hw) hue] at hu
      exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hu)
    have hdisj : Disjoint (E' '' ball 0 1) Y := disjoint_left.2 fun v hv hvY => hnot fun w hw => by
      by_contra hwY
      obtain ⟨u, hu, hu1, hu2⟩ := (isPreconnected_ball.image E'
        (hE'.continuousOn.mono ball_subset_closedBall))
        (interior {u | u ∈ P.edge → u ∈ Y}) Yᶜ isOpen_interior hYc.isOpen_compl
        (fun u hu => (em (u ∈ Y)).imp (fun huY => mem_interior_iff_mem_nhds.2
          (hYopen u huY (hoff u hu).1 (hoff u hu).2)) id)
        ⟨v, hv, mem_interior_iff_mem_nhds.2 (hYopen v hvY (hoff v hv).1 (hoff v hv).2)⟩
        ⟨w, hw, hwY⟩
      obtain ⟨u', hu', rfl⟩ := hu
      exact hu2 (interior_subset (s := {u | u ∈ P.edge → u ∈ Y}) hu1
        (hE'e (ball_subset_closedBall hu')))
    have hrimopen : ∀ p ∈ I ∪ Γ, ∀ᶠ v in 𝓝 p, v ∈ P.edge →
        v ∈ E' '' closedBall 0 1 ∪ Y := by
      intro p hp
      have hpR : p ∈ closure R ∩ P.edge :=
        hp.elim (fun hv => ⟨hKR (hIK _ hv).1, (hIK _ hv).2⟩) fun hv => (hΓT hv).1
      have hp' : p ∈ closure (F.openPiece φ z) ∨ φ p = 1 :=
        hp.imp (fun hv => (hIK _ hv).1) fun hv => (hΓT hv).2
      have hinY : ∀ᶠ v in 𝓝 p, v ∈ closure R ∩ P.edge → v ∈ Y := by
        by_cases h1 : φ p = 1
        · exact (hprop p ⟨hpR, h1⟩ (hp.elim (fun hv => hIclB hv) fun hv => hΓB hv)).mono
            fun v hv hv' => hv hv'
        have hpI : p ∈ I := hp.resolve_right fun hv => h1 (hΓT hv).2
        obtain ⟨W', hW', hpW', hW'U, -, -, hbox⟩ := exists_submersion_box
          (P.isCompactSide.contMDiff.prodMk_space (Complex.imCLM.contMDiff.comp F.contMDiff :
            ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun v => (F.disc v).im))
          (F.transverse_edge p (closure_minimal (fun y hy => (F.openPiece_subset φ z hy).1)
            F.isCompact_discSet.isClosed (hIK p hpI).1) hpR.2)
          (inter_mem (h.eventually_mem_closure_edge_piece hφ hpos (hIK p hpI).1 hpR.2 h1)
            (hφc.continuousAt.eventually_ne h1))
        filter_upwards [hW'.mem_nhds hpW'] with v hv ⟨hvR, hv0⟩
        set Q : Set (ℝ × ℝ) := {0} ×ˢ {a : ℝ | 0 ≤ s * a}
        have hpm : p ∈ W' ∩ (fun v => (P.height v, (F.disc v).im)) ⁻¹' Q :=
          ⟨hpW', hpR.2, ((hW'U hpW').1.1 hpR.1).2⟩
        refine subset_closure (((hbox Q ((convex_singleton 0).prod
          ((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s)))).1.union p
            hpm (hBrel p (hIclB hpI) h1)
            hBp).subset_connectedComponentIn (F := band) (.inr ht₀B)
            (union_subset (fun w hw => ?_) hBb)
            (.inl ⟨hv, hv0, ((hW'U hv).1.1 hvR).2⟩))
        exact ⟨⟨(hW'U hw.1).1.2 ⟨(Eq.symm hw.2.1).le, hw.2.2⟩, hw.2.1⟩, (hW'U hw.1).2⟩
      obtain ⟨W', hW', hW'U, hW'p⟩ := h.exists_edge_outside hφ hpos hpR hp' hinY
      obtain ⟨w, hw, hwW⟩ : ∃ w ∈ E' '' ball 0 1, w ∈ W' := by
        obtain ⟨u, hu, rfl⟩ := hE'r.ge hp
        obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1
          (hE'.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hu).le) W' hW'
        exact ⟨w, hw', hw⟩
      have hwe : w ∈ P.edge := by
        obtain ⟨u, hu, rfl⟩ := hw
        exact hE'e (ball_subset_closedBall hu)
      have hwR : w ∉ closure R := fun hwR => disjoint_left.1 hdisj hw (hW'U hwW ⟨hwR, hwe⟩)
      filter_upwards [hW'] with v hv hv0
      by_cases hvR : v ∈ closure R
      · exact .inr (hW'U hv ⟨hvR, hv0⟩)
      refine .inl (image_mono ball_subset_closedBall ?_)
      by_contra hvb
      obtain ⟨u, hu, hu1, hu2⟩ := hW'p V₀ (E' '' closedBall 0 1)ᶜ hV₀
        hE'.isCompact_image.isClosed.isOpen_compl
        (fun u hu => by
          by_cases huD : u ∈ E' '' closedBall 0 1
          · refine .inl (hV₀e.ge ?_).2
            rw [← ball_union_sphere, image_union] at huD
            exact huD.resolve_right fun hr => hu.2.2 <|
              ((hE'r.subset hr).elim (fun hv => hKR (hIK _ hv).1) fun hv => (hΓT hv).1.1)
          · exact .inr huD)
        ⟨w, ⟨hwW, hwe, hwR⟩, (hV₀e.ge hw).2⟩
        ⟨v, ⟨hv, hv0, hvR⟩, fun hvD => by
          rw [← ball_union_sphere, image_union] at hvD
          exact hvR ((hE'r.subset (hvD.resolve_left hvb)).elim (fun hv' => hKR (hIK _ hv').1)
            fun hv' => (hΓT hv').1.1)⟩
      exact hu2 (image_mono ball_subset_closedBall (hV₀e.subset ⟨hu.2.1, hu1⟩))
    -- so the disc and the band would fill the edge
    set Z := E' '' closedBall 0 1 ∪ Y
    have hZopen : ∀ p ∈ Z, ∀ᶠ v in 𝓝 p, v ∈ P.edge → v ∈ Z := by
      intro p hp
      by_cases hpr : p ∈ I ∪ Γ
      · exact hrimopen p hpr
      rcases hp with hp | hp
      · rw [← ball_union_sphere, image_union, hE'r] at hp
        filter_upwards [hV₀.mem_nhds (hV₀e.ge (hp.resolve_right hpr)).2] with v hv hv0
        exact .inl (image_mono ball_subset_closedBall (hV₀e.subset ⟨hv0, hv⟩))
      · exact (hYopen p hp (fun hv => hpr (.inl hv)) fun hv => hpr (.inr hv)).mono
          fun v hv hv0 => .inr (hv hv0)
    obtain ⟨x, hx⟩ := hne
    have hxZ : x ∉ Z := fun hxZ => hxZ.elim
      (fun ⟨w, hw, hwx⟩ => (hE'm hw).2 (hwx ▸ hx)) fun hxY => (hYe hxY).2 hx
    obtain ⟨v, hv, hv1, hv2⟩ := hE.isPreconnected (interior {v | v ∈ P.edge → v ∈ Z}) Zᶜ
      isOpen_interior (hE'.isCompact_image.isClosed.union hYc).isOpen_compl
      (fun v _ => (em (v ∈ Z)).imp (fun hvZ => mem_interior_iff_mem_nhds.2 (hZopen v hvZ)) id)
      ⟨c t₀, (hBb ht₀B).1.2, mem_interior_iff_mem_nhds.2
        (hZopen _ (.inr (subset_closure ht₀B)))⟩
      ⟨x, hx.1, hxZ⟩
    exact hv2 (interior_subset (s := {v | v ∈ P.edge → v ∈ Z}) hv1 hv)
  have hE'Y : E' '' closedBall 0 1 ⊆ Y := by
    rintro _ ⟨w, hw, rfl⟩
    exact closure_minimal hsub hYc (hE'.mem_closure_image_ball (mem_closedBall_zero_iff.1 hw))
  have hIE : I ⊆ E' '' closedBall 0 1 := fun v hv =>
    image_mono sphere_subset_closedBall (hE'r.ge (.inl hv))
  obtain ⟨g, hgcont, hgi, hgc, hgs, hge⟩ := exists_disc_lowerHalf hE'.continuousOn hE'.injOn
    hec.continuousOn hei (heΓ.symm ▸ fun v hv => hE'r.ge (.inr hv))
  have hg : IsDiscMap g := ⟨hgcont, hgi⟩
  have hgl : g '' {w | ‖w‖ = 1 ∧ w.im ≤ 0} = Γ := by
    rw [← heΓ]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
      exact ⟨_, half_re_mem_Icc hw.le, (hge w hw hw0).symm⟩
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨h1, h2, h3⟩ := lowerSemicirclePoint_spec hr
      exact ⟨_, ⟨h1, h2⟩, (hge _ h1 h2).trans (congrArg e h3)⟩
  have hgm : g (-1) = e 0 := (hge _ (by simp) (by simp)).trans (congrArg e (by simp))
  have hg1 : g 1 = e 1 := (hge _ norm_one (by simp)).trans (congrArg e (by norm_num))
  rw [he0] at hgm
  rw [he1] at hg1
  rw [hE'r] at hgs
  have hup : I = g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
    have hkey : ∀ w ∈ sphere (0 : ℂ) 1, g w ∈ I → g w ∈ Γ → 0 ≤ w.im := by
      intro w hw hwI hwΓ
      rcases hIΓ ⟨hwI, hwΓ⟩ with e' | e'
      · rw [hg.injOn (sphere_subset_closedBall hw) (by simp) (e'.trans hgm.symm)]
        simp
      · rw [hg.injOn (sphere_subset_closedBall hw) (by simp) (e'.trans hg1.symm)]
        simp
    refine Subset.antisymm (fun v hv => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := hgs.ge (.inl hv)
      refine ⟨w, ⟨mem_sphere_zero_iff_norm.1 hw, not_lt.1 fun hlt => ?_⟩, rfl⟩
      exact hlt.not_ge (hkey w hw hv
        (hgl.subset (mem_image_of_mem g ⟨mem_sphere_zero_iff_norm.1 hw, hlt.le⟩)))
    · rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
      refine (hgs.subset (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 hw))).elim id fun hwΓ => ?_
      obtain ⟨u, ⟨hu, hu0⟩, hue⟩ := hgl.ge hwΓ
      obtain rfl := hg.injOn (mem_closedBall_zero_iff.2 hu.le) (mem_closedBall_zero_iff.2 hw.le) hue
      have hre : u.re = 1 ∨ u.re = -1 := by
        have := Complex.normSq_eq_norm_sq u
        rw [hu, Complex.normSq_apply, le_antisymm hu0 hw0] at this
        exact mul_self_eq_one_iff.1 (by simpa using this)
      have hu' : u = 1 ∨ u = -1 := hre.imp
        (fun e' => Complex.ext e' (le_antisymm hu0 hw0))
        fun e' => Complex.ext (by simpa using e') (by simpa using le_antisymm hu0 hw0)
      rcases hu' with rfl | rfl
      · exact hg1 ▸ mem_image_of_mem c (right_mem_Icc.2 hab.le)
      · exact hgm ▸ mem_image_of_mem c (left_mem_Icc.2 hab.le)
  refine .inr ⟨g, hg, hup, hgc.trans_subset fun v hv => hYe (hE'Y hv),
    fun v hv i => h.core_neg_of_mem_closure hφ hpos (hclB (hE'Y (hgc.subset hv))).1 i, ?_,
    hgl.trans_subset fun v hv => (hΓT hv).2, ?_, fun v hv => (hclB (hE'Y (hgc.subset hv))).1,
    fun v hv => hgl.ge (hhole v (hE'Y (hgc.subset hv.1)) hv.2), fun y hy => ?_⟩
  · rw [hgc]
    exact Subset.antisymm (fun v hv => hclBI v (hE'Y hv.1) hv.2)
      fun v hv => ⟨hIE hv, (hIK v hv).1⟩
  · rw [hgm, hg1, pair_comm]
    refine Subset.antisymm (fun v hv => hI1 v hv.1 hv.2) ?_
    rintro v (rfl | rfl)
    exacts [⟨mem_image_of_mem c (left_mem_Icc.2 hab.le), haV.2.2⟩,
      ⟨mem_image_of_mem c (right_mem_Icc.2 hab.le), hbV.2.2⟩]
  · have hu : ∀ v ∈ g '' closedBall 0 1, v ∈ closure (F.openPiece φ z) → v ∈ I := fun v hv hvK =>
      hclBI v (hE'Y (hgc.subset hv)) hvK
    by_cases h1 : φ y = 1
    · filter_upwards [h.eventually_mem_closure_piece hφ hpos (hIK y hy).1 h1] with v hv hvg
      exact hu v hvg.1 (hv (hclB (hE'Y (hgc.subset hvg.1))).1
        (by simp [show F.disc v = 1 from hvg.2.2]))
    · filter_upwards [h.eventually_discSet_subset_closure_piece hφ hpos (hIK y hy).1 h1]
        with v hv hvg
      exact hu v hvg.1 (hv hvg.2)

omit hN hn hP hne hE hchild hq hqb hqc hqs hk hrest hends A hm hinc in
omit [SimplyConnectedSpace N] [SigmaCompactSpace N] in
/-- The rim of the piece meets the sheet. -/
private theorem nonempty_arcs (A : F.HasOuterParts φ z arc part) : Nonempty (Fin n) := by
  by_contra hno
  rw [not_nonempty_iff] at hno
  have hD : connectedComponentIn (discSet P F.core F.disc) z = closure (F.openPiece φ z) := by
    rw [A.disc_eq, iUnion_of_empty, union_empty]
  have h2 := F.two_le_crossings z h.mem.1 fun i => disjoint_left.2 fun v hv hv0 =>
    (h.core_neg_of_mem_closure_piece hpos hφ.contMDiff.continuous (hD.subset hv) i).ne hv0
  obtain ⟨v, hv⟩ := nonempty_of_ncard_ne_zero (two_pos.trans_le h2).ne'
  simpa [show P.sign v = 0 from hv.2.2] using
    h.sign_pos_of_mem_closure hφ hpos (h.closure_piece_subset hφ (hD.subset hv.1)) hv.2.1

omit hq hqb hqc hqs hk hrest hends in
/-- A pocket has two ends, which meet in points of the sheet alone. -/
theorem exists_ends : ∃ u v, u ≠ v ∧ u ∩ v ⊆ φ ⁻¹' {1} ∧
    F.IsPocketEnd φ z R arc u ∧ F.IsPocketEnd φ z R arc v := by
  classical
  obtain ⟨q, α, β, hC, hq, hqc, hqb, hqs, hrange, hrest, hends, hk⟩ :=
    h.exists_piece_circle hφ hpos A
  set c := fun t => q (anglePoint t)
  have := h.nonempty_arcs hφ hpos A
  obtain ⟨m, t, hm2, hmono, hadd, hte, hsurj, hfree, hinj⟩ := hC.exists_cyclic_order
  set T := closure R ∩ P.edge ∩ φ ⁻¹' {1}
  have htm : t m = t 0 + 2 * π := by simpa using hadd 0
  have hpartner : ∀ i, i < m → ∃ j < m, c (t j) ≠ c (t i) ∧
      connectedComponentIn T (c (t i)) ∩ closure (F.openPiece φ z) = {c (t i), c (t j)} ∧
      ∀ k, c (t i) ∈ arc k → c (t j) ∈ arc k → ∀ l,
        arc l ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) (c (t i)) → l = k := by
    intro i _
    obtain ⟨y, hy, hyne, hcomp, -, hself⟩ :=
      h.exists_chord hφ hpos A hm hinc (hends.subset (hte i))
    obtain ⟨j, hj, rfl⟩ := hsurj y (hends.ge hy)
    exact ⟨j, hj, hyne, hcomp, hself⟩
  choose! M hMlt hMne hMcomp hMself using hpartner
  have hmem : ∀ i < m, c (t (M i)) ∈ connectedComponentIn T (c (t i)) := fun i hi =>
    ((hMcomp i hi).ge (.inr rfl)).1
  have hinv : ∀ i < m, M (M i) = i := fun i hi => by
    have h1 := hMcomp _ (hMlt i hi)
    rw [← connectedComponentIn_eq (hmem i hi), hMcomp i hi] at h1
    refine hinj _ _ (hMlt _ (hMlt i hi)) hi ?_
    exact ((h1.ge (.inr rfl)).resolve_right (hMne _ (hMlt i hi)))
  obtain ⟨i, j, hi, hj, hij, hMi, hMj⟩ := exists_two_adjacent_of_noncrossing hm2 hMlt hinv
    (fun i hi e => hMne i hi (by rw [e])) fun i j hij hji hMij hMjm => by
      have hlt : t (M j) < t i + 2 * π := by rw [← hadd]; exact hmono (by omega)
      exact h.not_interleaved_chords hφ hpos A hC hq hqc hqb hqs hk hN hE hm hinc hchild
        (hmono hij) (hmono hji) (hmono hMij) hlt (hends.subset (hte i)) (hends.subset (hte j))
        (hmem i (by omega)) (hmem j (by omega))
  have hend : ∀ i < m, M i = (i + 1) % m →
      F.IsPocketEnd φ z R arc (c '' Icc (t i) (t (i + 1))) := by
    intro i hi hMi
    have hnext : c (t (M i)) = c (t (i + 1)) := by
      rw [hMi]
      rcases (Nat.succ_le_iff.2 hi).eq_or_lt with e | e
      · rw [show i + 1 = m from e, Nat.mod_self, htm]
        exact (hC.periodic (t 0)).symm
      · rw [Nat.mod_eq_of_lt e]
    have hlt := hmono (Nat.lt_succ_self i)
    rcases hC.gap_cases hlt (hte i) (hte (i + 1)) (hfree i) with hg | ⟨k, hk', -, hpair⟩
    · refine h.exists_bandEnd hφ hpos A hN hn hP hne hE hm hinc hchild hC hq hqc hqb hqs hk hrest
        hends hlt ?_ (hte i) (hte (i + 1)) hg (hfree i)
        (show c (t (i + 1)) ∈ connectedComponentIn T (c (t i)) from hnext ▸ hmem i hi)
      rw [← hadd]
      exact hmono (by omega)
    · have hxk : c (t i) ∈ arc k := (hk k).1 ▸ hk' ▸ mem_image_of_mem c (left_mem_Icc.2 hlt.le)
      have hyk : c (t (M i)) ∈ arc k :=
        hnext ▸ (hk k).1 ▸ hk' ▸ mem_image_of_mem c (right_mem_Icc.2 hlt.le)
      refine .inl ⟨k, hk'.trans (hk k).1, fun x hx l hl => hMself i hi k hxk hyk l ?_⟩
      rw [← connectedComponentIn_eq
        ((A.isConnected_arc k).isPreconnected.subset_connectedComponentIn hxk
          (h.arc_subset_patches hφ A k) hx)] at hl
      exact hl
  -- the two gaps are different and meet in ends of arcs
  have hwin : ∀ {k w}, k < m → w ∈ Ioo (t k) (t (k + 1)) → w ∈ Ico (t 0) (t 0 + 2 * π) :=
    fun {k w} hkm hw => ⟨(hmono.monotone (Nat.zero_le k)).trans hw.1.le,
      htm ▸ hw.2.trans_le (hmono.monotone hkm)⟩
  have hinner : ∀ {k w}, w ∈ Icc (t k) (t (k + 1)) → c w ∉ hC.ends →
      w ∈ Ioo (t k) (t (k + 1)) := fun {k w} hw hno =>
    ⟨hw.1.lt_of_ne fun e => hno (e ▸ hte k), hw.2.lt_of_ne fun e => hno (e.symm ▸ hte (k + 1))⟩
  have hmeet : ∀ u ∈ Icc (t i) (t (i + 1)), ∀ v ∈ Icc (t j) (t (j + 1)), c v = c u →
      c u ∈ hC.ends := by
    intro u hu v hv hvu
    by_contra hno
    have hu' := hinner hu hno
    have hv' := hinner hv (hvu.symm ▸ hno)
    obtain rfl := hC.injective_window (hwin hj hv') (hwin hi hu') hvu
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · linarith [hu'.2, hv'.1, hmono.monotone (show i + 1 ≤ j from hlt)]
    · exact hij rfl
    · linarith [hv'.2, hu'.1, hmono.monotone (show j + 1 ≤ i from hlt)]
  refine ⟨_, _, fun e => ?_, ?_, hend i hi hMi, hend j hj hMj⟩
  · obtain ⟨u, hu⟩ := exists_between (hmono (Nat.lt_succ_self i))
    obtain ⟨v, hv, hvu⟩ := e.subset (mem_image_of_mem c (Ioo_subset_Icc_self hu))
    exact hfree i u hu (hmeet u (Ioo_subset_Icc_self hu) v hv hvu)
  · rintro _ ⟨⟨u, hu, rfl⟩, v, hv, hvu⟩
    exact (hends.subset (hmeet u hu v hv hvu)).2.2

end IsPocket

end Canon.Sutured.Frame

end
