import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.EnclosedSet
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# No second lift of a piece in the set enclosed by it

In a covering whose loops fix an edge of the tree of a collared set let a piece off the set lift to
an end of the edge and an open set with compact closure change only across this lift and the sheet
of the edge. A lift of the piece in the open set and the given one are alike: paths from both with
one image end at the edge together, as both come to it at the rim. If there were one, a path off the
collared set from the piece to another edge at the same end could be followed up to that edge by
lifts in the closed set that start alike; but at the collared set the closed set only meets the
given edge. So there is none.

Route: alike lifts stand in for the covering belonging to the surface, which is not built.

## Main results

* `Canon.TwoSidedCut.notMem_piece_of_enclosed`
-/

noncomputable section

open Set Topology Filter Function MulAction
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

/-- A class followed by a path, its ends renamed. -/
private theorem trans_cast_eq {M : Type*} [TopologicalSpace M] {b u u' v v' : M}
    (p : Quotient b u) (ρ : Path u v) (ρ' : Path u' v') (hu : u' = u) (hv : v' = v)
    (h : ∀ t, ρ' t = ρ t) :
    (p.trans (qmk ρ)).cast rfl hv = (p.cast rfl hu).trans (qmk ρ') := by
  subst hu hv
  simp [show ρ' = ρ from Path.ext (funext h)]

namespace TwoSidedCut

variable {M X : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] (C : TwoSidedCut M) [TopologicalSpace X]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  {π : X → M} (hπ : IsCoveringMap π) {x₁ : X}

include hloc

/-- An open set with compact closure enclosed by the lift of a piece and the sheet of an edge, in a
covering whose loops fix the edge, holds no point over the piece, when each vertex has two
neighbours. -/
theorem notMem_piece_of_enclosed {e₀ : Piece (π x₁) C.surface} {a : ℝ} (ha : a ≠ 0)
    (hbig : ∀ {v w : Piece (π x₁) C.surfaceᶜ}, (C.graph (π x₁)).Adj v w →
      ∃ w', (C.graph (π x₁)).Adj v w' ∧ w' ≠ w)
    (hloops : ∀ Γ : Path x₁ x₁,
      (FundamentalGroup.fromPath (qmk (Γ.map hπ.continuous))) • e₀ = e₀)
    {Δ Sig : Set X} (hΔc : IsCompact (closure Δ)) (hdis : Disjoint Δ Sig) (hSig : IsClosed Sig)
    (hΔloc : ∀ x ∉ Sig, ∀ᶠ w in 𝓝 x, w ∈ Δ ↔ x ∈ Δ)
    (hedge : ∀ x ∈ Sig, ∀ (h : π x ∈ C.surface) (Γ : Path x₁ x),
      Piece.of h (qmk (Γ.map hπ.continuous)) = e₀)
    (hvertex : ∀ x ∈ Sig, ∀ (h : π x ∉ C.surface) (Γ : Path x₁ x),
      Piece.of (W := C.surfaceᶜ) h (qmk (Γ.map hπ.continuous)) = C.side ha e₀)
    {P : Set M} (hP : IsPathConnected P) (hPS : ∀ y ∈ P, y ∉ C.surface) {G : M → X}
    (hG : ContinuousOn G P) (hπG : ∀ y ∈ P, π (G y) = y) (hGSig : ∀ y ∈ P, G y ∈ Sig)
    (hSigP : ∀ x ∈ Sig, π x ∉ C.surface → π x ∈ P ∧ x = G (π x))
    {y₁ z : M} (hz : z ∈ C.surface) (θ : Path y₁ z) (hθ : ∀ u, u ≠ 1 → θ u ∈ P)
    (hGθ : ∀ δ : C(I, X), δ 0 = G y₁ → (∀ u, π (δ u) = θ u) → δ 1 ∈ Sig) :
    ∀ x ∈ Δ, π x ∉ P := by
  classical
  intro x₂ hx₂ hx₂P
  obtain ⟨hvert, -⟩ :=
    C.enclosed_at_vertex hloc hπ ha hbig hloops hΔc hdis hSig hΔloc hedge hvertex
  have hπc := hπ.continuous
  have hy₁ : y₁ ∈ P := θ.source ▸ hθ 0 zero_ne_one
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hΔo : IsOpen Δ := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hΔloc x (disjoint_left.1 hdis hx)] with w hw using hw.2 hx
  have hcl : ∀ {x}, x ∈ closure Δ → x ∉ Δ → x ∈ Sig := fun {x} hx hxΔ => by
    by_contra h
    obtain ⟨w, hw, hwΔ⟩ := mem_closure_iff_nhds.1 hx _ (hΔloc x h)
    exact hxΔ (hw.1 hwΔ)
  -- lifts of paths through a given point
  have hthrough : ∀ (ρ : C(I, M)) (t : I) {x : X}, π x = ρ t →
      ∃ δ : C(I, X), δ t = x ∧ ∀ u, π (δ u) = ρ u := fun ρ t x hx => by
    obtain ⟨δ, ⟨hδ, hδπ⟩, -⟩ := hπ.existsUnique_continuousMap_lifts ρ t x hx
    exact ⟨δ, hδ, congrFun hδπ⟩
  have huniq : ∀ (δ δ' : C(I, X)), (∀ u, π (δ u) = π (δ' u)) → ∀ t, δ t = δ' t → δ = δ' :=
    fun δ δ' h t ht => DFunLike.coe_injective
      (hπ.eq_of_comp_eq δ.continuous δ'.continuous (funext h) t ht)
  -- lifts of paths in the piece from the set stay in it
  have hstay : ∀ δ : C(I, X), δ 0 ∈ Δ → (∀ u, π (δ u) ∈ P) → ∀ u, δ u ∈ Δ := fun δ hδ hδP => by
    have hns : ∀ u, δ u ∉ Sig := fun u hu => by
      let γ : C(I, X) := ⟨fun v => G (π (δ v)), hG.comp_continuous (by fun_prop) hδP⟩
      have h := huniq δ γ (fun v => (hπG _ (hδP v)).symm) u (hSigP _ hu (hPS _ (hδP u))).2
      exact disjoint_left.1 hdis hδ
        ((show δ 0 = G (π (δ 0)) from congrFun (congrArg DFunLike.coe h) 0) ▸ hGSig _ (hδP 0))
    intro u
    refine (isPreconnected_range δ.continuous).subset_left_of_subset_union hΔo
      (v := (closure Δ)ᶜ) isClosed_closure.isOpen_compl
      (disjoint_left.2 fun x hx h => h (subset_closure hx))
      (range_subset_iff.2 fun v => ?_) ⟨_, ⟨0, rfl⟩, hδ⟩ ⟨u, rfl⟩
    exact (em (δ v ∈ closure Δ)).imp (fun h => by_contra fun h' => hns v (hcl h h')) id
  -- lifts ending at the edge, and lifts that end there together
  let E : X → Prop := fun q => ∀ (h : π q ∈ C.surface) (Γ : Path x₁ q),
    Piece.of h (qmk (Γ.map hπc)) = e₀
  let Rel : X → X → Prop := fun x x' => π x' = π x ∧ ∀ δ δ' : C(I, X),
    (∀ u, π (δ' u) = π (δ u)) → δ 0 = x → δ' 0 = x' → π (δ 1) ∈ C.surface → (E (δ 1) ↔ E (δ' 1))
  have htrans : ∀ {x x' x''}, Rel x x' → Rel x' x'' → Rel x x'' := fun {x x' x''} h h' => by
    refine ⟨h'.1.trans h.1, fun δ δ'' he h0 h0'' h1 => ?_⟩
    obtain ⟨δ', hδ', hπδ'⟩ := hthrough ⟨fun u => π (δ u), by fun_prop⟩ 0
      (show π x' = π (δ 0) by rw [h0, h.1])
    exact (h.2 δ δ' hπδ' h0 hδ' h1).trans
      (h'.2 δ' δ'' (fun u => (he u).trans (hπδ' u).symm) hδ' h0'' (hπδ' 1 ▸ h1))
  have htransport : ∀ {x x' w w'} (p : Path w x) (p' : Path w' x'),
      (∀ u, π (p' u) = π (p u)) → Rel w w' → Rel x x' := fun {x x' w w'} p p' hp h => by
    refine ⟨by simpa using hp 1, fun δ δ' he h0 h0' h1 => ?_⟩
    let q : Path w (δ 1) := p.trans ⟨δ, h0, rfl⟩
    let q' : Path w' (δ' 1) := p'.trans ⟨δ', h0', rfl⟩
    have := h.2 q.toContinuousMap q'.toContinuousMap (fun u => ?_) q.source q'.source
      (by simpa using h1)
    · simpa using this
    · show π (q' u) = π (q u)
      simp only [q, q', Path.trans_apply]
      split_ifs
      exacts [hp _, he _]
  have hback : ∀ (δ δ' : C(I, X)), (∀ u, π (δ' u) = π (δ u)) → ∀ t, Rel (δ t) (δ' t) →
      Rel (δ 0) (δ' 0) := fun δ δ' he t => htransport
    ⟨⟨fun u => δ (t * unitInterval.symm u), by fun_prop⟩, by simp, by simp⟩
    ⟨⟨fun u => δ' (t * unitInterval.symm u), by fun_prop⟩, by simp, by simp⟩ fun u => he _
  -- two points at the edge over one point are alike
  have hatEdge : ∀ {q q'}, π q ∈ C.surface → π q' = π q → E q → E q' → Rel q q' :=
    fun {q q'} hq hqq hE hE' => by
    refine ⟨hqq, fun δ δ' he h0 h0' h1 => ?_⟩
    have h1' : π (δ' 1) ∈ C.surface := (he 1).symm ▸ h1
    let Γ := PathConnectedSpace.somePath x₁ q
    let Γ' := PathConnectedSpace.somePath x₁ q'
    let η : Path q (δ 1) := ⟨δ, h0, rfl⟩
    let η' : Path q' (δ' 1) := ⟨δ', h0', rfl⟩
    let p : Quotient (π x₁) (π q) := qmk (Γ.map hπc)
    let p' : Quotient (π x₁) (π q) := (qmk (Γ'.map hπc)).cast rfl hqq.symm
    set g : FundamentalGroup M (π x₁) := (FundamentalGroup.fromPath (p'.trans p.symm))⁻¹
    have hgp : g⁻¹.toPath.trans p = p' := by
      rw [inv_inv]
      show (p'.trans p.symm).trans p = p'
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    have hg : g • e₀ = e₀ := by
      conv_lhs => rw [← hE hq Γ, Piece.smul_of, hgp]
      rw [Piece.of_cast _ hq (hqq.symm ▸ hq)]
      exact hE' _ Γ'
    -- the classes at an end differ by loops that fix the edge
    have hindep : ∀ {x} (h : π x ∈ C.surface) (Λ : Path x₁ x),
        (E x ↔ Piece.of h (qmk (Λ.map hπc)) = e₀) := fun {x} h Λ => by
      refine ⟨fun hx => hx h Λ, fun hx _ Λ' => ?_⟩
      have hl := hloops (Λ'.trans Λ.symm)
      set k := FundamentalGroup.fromPath (qmk ((Λ'.trans Λ.symm).map hπc))
      have hk : k⁻¹ • e₀ = e₀ := inv_smul_eq_iff.2 hl.symm
      rw [← hk, ← hx, Piece.smul_of, inv_inv]
      congr 1
      show _ = (qmk ((Λ'.trans Λ.symm).map hπc)).trans _
      rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, ← Path.map_symm,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    rw [hindep h1 (Γ.trans η), hindep h1' (Γ'.trans η'), Path.map_trans, Path.map_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      ← Piece.of_cast (he 1).symm h1 h1' ((qmk (Γ'.map hπc)).trans (qmk (η'.map hπc))),
      trans_cast_eq _ (η'.map hπc) (η.map hπc) hqq.symm (he 1).symm fun u => (he u).symm,
      show ((qmk (Γ'.map hπc)).cast rfl hqq.symm) = g⁻¹.toPath.trans p from hgp.symm,
      Path.Homotopic.Quotient.trans_assoc, ← Piece.smul_of]
    exact ⟨fun h => by rw [h, hg], fun h => by
      rw [← inv_smul_eq_iff.2 hg.symm, ← h, inv_smul_smul]⟩
  -- the piece has lifts in the set, all alike the given one
  have hpath : ∀ y ∈ P, ∀ y' ∈ P, ∃ ρ : C(I, M), ρ 0 = y ∧ ρ 1 = y' ∧ ∀ u, ρ u ∈ P :=
    fun y hy y' hy' => by
    obtain ⟨ρ, hρ⟩ := hP.joinedIn y hy y' hy'
    exact ⟨ρ, ρ.source, ρ.target, hρ⟩
  have hbase : ∀ x ∈ Δ, π x = y₁ → Rel x (G y₁) := fun x hx hxy => by
    obtain ⟨δ, hδ0, hδ⟩ := hthrough θ.toContinuousMap 0 (hxy.trans θ.source.symm)
    obtain ⟨δ', hδ'0, hδ'⟩ := hthrough θ.toContinuousMap 0
      ((hπG y₁ hy₁).trans θ.source.symm)
    have h1 : δ 1 ∈ closure Δ := by
      have hsub : Iio (1 : I) ⊆ δ ⁻¹' closure Δ := fun t ht => subset_closure <| by
        have h := hstay (δ.comp ⟨fun u => t * u, by fun_prop⟩) (by simpa [hδ0] using hx)
          (fun u => by
            show π (δ (t * u)) ∈ P
            rw [hδ]
            exact hθ _ fun he => ht.not_ge
              ((le_of_eq he.symm).trans
                (Subtype.coe_le_coe.1 (mul_le_of_le_one_right t.2.1 u.2.2)))) 1
        simpa using h
      have h := closure_minimal hsub (isClosed_closure.preimage δ.continuous)
      rw [closure_Iio' ⟨0, zero_lt_one⟩] at h
      exact h self_mem_Iic
    have hz1 : π (δ 1) ∈ C.surface := by rw [hδ]; simpa using hz
    have hE : E (δ 1) := hedge _ (hcl h1 fun h => (hvert _ h).1 hz1)
    have hE' : E (δ' 1) := hedge _ (hGθ δ' hδ'0 hδ')
    have := hback δ δ' (fun u => (hδ' u).trans (hδ u).symm) 1
      (hatEdge hz1 ((hδ' 1).trans (hδ 1).symm) hE hE')
    rwa [hδ0, hδ'0] at this
  have hlift : ∀ y ∈ P, ∃ x ∈ Δ, π x = y ∧ Rel x (G y) := fun y hy => by
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := hpath _ hx₂P y hy
    obtain ⟨δ, hδ0, hδ⟩ := hthrough ρ 0 hρ0.symm
    have hx := hstay δ (hδ0 ▸ hx₂) (fun u => hδ u ▸ hρ u) 1
    refine ⟨δ 1, hx, (hδ 1).trans hρ1, ?_⟩
    obtain ⟨τ, hτ0, hτ1, hτ⟩ := hpath y hy y₁ hy₁
    obtain ⟨ε, hε0, hε⟩ := hthrough τ 0 (show π (δ 1) = τ 0 by rw [hδ, hρ1, hτ0])
    have h := hbase (ε 1) (hstay ε (hε0 ▸ hx) (fun u => hε u ▸ hτ u) 1) ((hε 1).trans hτ1)
    let γ : C(I, X) := ⟨fun u => G (τ u), hG.comp_continuous τ.continuous hτ⟩
    have := hback ε γ (fun u => (hπG _ (hτ u)).trans (hε u).symm) 1
      (show Rel (ε 1) (G (τ 1)) by rw [hτ1]; exact h)
    rw [hε0, show γ 0 = G y from congrArg G hτ0] at this
    exact this
  -- a path off the collared set from the piece to another edge at the end
  obtain ⟨α, hα0, hα1, hαS, hαE⟩ : ∃ α : C(I, M), α 0 = y₁ ∧ α 1 ∈ C.surface ∧
      (∀ u, u ≠ 1 → α u ∉ C.surface) ∧
      ∀ δ : C(I, X), δ 0 = G y₁ → (∀ u, π (δ u) = α u) → ¬ E (δ 1) := by
    have hmp : (C.graph (π x₁)).Adj (C.minus e₀) (C.plus e₀) :=
      (C.graph_adj_iff hloc).2 (.inl ⟨e₀, rfl, rfl⟩)
    obtain ⟨w, hw⟩ : ∃ w, (C.graph (π x₁)).Adj (C.side ha e₀) w ∧
        w = C.side (neg_ne_zero.2 ha) e₀ := by
      refine ⟨_, ?_, rfl⟩
      rcases ha.lt_or_gt with h | h
      · rw [C.side_eq_side ha (neg_ne_zero.2 one_ne_zero) (by linarith),
          C.side_eq_side (neg_ne_zero.2 ha) one_ne_zero (by linarith)]
        exact hmp
      · rw [C.side_eq_side ha one_ne_zero (by linarith),
          C.side_eq_side (neg_ne_zero.2 ha) (neg_ne_zero.2 one_ne_zero) (by linarith)]
        exact hmp.symm
    obtain ⟨w', hw', hne'⟩ := hbig hw.1
    obtain ⟨c, hc, e₂, hcv, hcw⟩ : ∃ (c : ℝ) (hc : c ≠ 0) (e : Piece (π x₁) C.surface),
        C.side hc e = C.side ha e₀ ∧ C.side (neg_ne_zero.2 hc) e = w' := by
      rcases (C.graph_adj_iff hloc).1 hw' with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · exact ⟨-1, by norm_num, e, h1,
          (C.side_eq_side _ one_ne_zero (by norm_num) e).trans h2⟩
      · exact ⟨1, one_ne_zero, e, h2, h1⟩
    have hne : e₂ ≠ e₀ := by
      rintro rfl
      rcases lt_trichotomy (a * c) 0 with h | h | h
      · exact hw'.ne (by rw [← hcw, C.side_eq_side (neg_ne_zero.2 hc) ha (by nlinarith)])
      · exact mul_ne_zero ha hc h
      · exact hne' (by
          rw [hw.2, ← hcw, C.side_eq_side (neg_ne_zero.2 hc) (neg_ne_zero.2 ha) (by nlinarith)])
    obtain ⟨s, hs, p, rfl⟩ := e₂.exists_of
    let Γ := PathConnectedSpace.somePath x₁ (G y₁)
    have hGy : π (G y₁) ∉ C.surface := by rw [hπG y₁ hy₁]; exact hPS y₁ hy₁
    have hv : Piece.of (W := C.surfaceᶜ) hGy (qmk (Γ.map hπc)) = C.side hc (Piece.of hs p) :=
      (hvertex _ (hGSig y₁ hy₁) hGy Γ).trans hcv.symm
    rw [C.side_of] at hv
    obtain ⟨η, hη, hh⟩ := Piece.of_eq_of_iff.1 hv
    let ω : Path (π (G y₁)) s := η.trans ((C.fibrePath ⟨s, hs⟩ 0 c).cast
      (C.collar_zero ⟨s, hs⟩).symm rfl).symm
    refine ⟨ω.toContinuousMap, ω.source.trans (hπG y₁ hy₁), by simpa using hs, fun u hu => ?_,
      fun δ hδ0 hδ hE => hne ?_⟩
    · show ω u ∉ C.surface
      simp only [ω, Path.trans_apply, Path.symm_apply, comp_apply, Path.cast_coe, fibrePath_apply]
      split_ifs with h
      · exact hη _
      · rw [C.collar_mem_surface_iff]
        intro h0
        refine hu (Subtype.ext (show (u : ℝ) = 1 from ?_))
        simp only [AffineMap.lineMap_apply_module, smul_eq_mul, mul_zero, zero_add,
          unitInterval.coe_symm_eq, mul_eq_zero, hc, or_false] at h0
        linarith
    · have h1 : π (δ 1) = s := (hδ 1).trans ω.target
      let δp : Path (G y₁) (δ 1) := ⟨δ, hδ0, rfl⟩
      have h := hE (h1.symm ▸ hs) (Γ.trans δp)
      rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, ← Piece.of_cast h1.symm hs _] at h
      rw [← h]
      congr 1
      rw [trans_cast_eq _ (δp.map hπc) ω rfl h1.symm fun u => (hδ u).symm,
        Path.Homotopic.Quotient.cast_rfl_rfl]
      simp only [ω, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [← Path.Homotopic.Quotient.trans_assoc, ← hh, ← C.out_eq,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
  -- it is followed by lifts in the closed set that start alike
  obtain ⟨δ₁, hδ₁0, hδ₁⟩ := hthrough α 0 ((hπG y₁ hy₁).trans hα0.symm)
  let Good : I → Prop := fun t => ∃ δ : C(I, X), (∀ u, π (δ u) = α u) ∧ δ t ∈ closure Δ ∧
    Rel (δ 0) (G y₁)
  have hnot : ¬ Good 1 := fun ⟨δ, hδ, h1, hR⟩ => by
    have h1S : π (δ 1) ∈ C.surface := hδ 1 ▸ hα1
    refine hαE δ₁ hδ₁0 hδ₁ ((hR.2 δ δ₁ (fun u => (hδ₁ u).trans (hδ u).symm) rfl hδ₁0 h1S).1 ?_)
    exact hedge _ (hcl h1 fun h => (hvert _ h).1 h1S)
  have hopen : ∀ t, Good t → ∀ᶠ t' in 𝓝 t, Good t' := fun t ⟨δ, hδ, ht, hR⟩ => by
    rcases eq_or_ne t 1 with rfl | ht1
    · exact absurd ⟨δ, hδ, ht, hR⟩ hnot
    obtain ⟨δ', hδ', hΔ', hR'⟩ : ∃ δ' : C(I, X), (∀ u, π (δ' u) = α u) ∧ δ' t ∈ Δ ∧
        Rel (δ' 0) (G y₁) := by
      by_cases hΔ : δ t ∈ Δ
      · exact ⟨δ, hδ, hΔ, hR⟩
      obtain ⟨htP, hte⟩ := hSigP _ (hcl ht hΔ) (hδ t ▸ hαS t ht1)
      obtain ⟨x, hx, hxπ, hxR⟩ := hlift _ htP
      obtain ⟨δ', hδ't, hδ'⟩ := hthrough α t (hxπ.trans (hδ t))
      exact ⟨δ', hδ', hδ't.symm ▸ hx, htrans
        (hback δ' δ (fun u => (hδ u).trans (hδ' u).symm) t (by rw [hδ't, hte]; exact hxR)) hR⟩
    filter_upwards [δ'.continuous.continuousAt.preimage_mem_nhds (hΔo.mem_nhds hΔ')] with t' ht'
    exact ⟨δ', hδ', subset_closure ht', hR'⟩
  have hclosed : ∀ t, ¬ Good t → ∀ᶠ t' in 𝓝 t, ¬ Good t' := fun t ht => by
    have := hΔc.eventually_forall_of_forall_eventually (x₀ := t)
      (P := fun t' x => ∀ δ : C(I, X), (∀ u, π (δ u) = α u) → δ t' = x → ¬ Rel (δ 0) (G y₁))
      fun x hx => by
        by_cases hxt : π x = α t
        · obtain ⟨δ, hδt, hδ⟩ := hthrough α t hxt
          obtain ⟨e, hxe, he⟩ := hπ.isLocalHomeomorph x
          filter_upwards [(continuous_snd.tendsto (t, x)).eventually (e.open_source.mem_nhds hxe),
            ((δ.continuous.comp continuous_fst).tendsto (t, x)).eventually
              (e.open_source.mem_nhds (show δ t ∈ e.source from hδt.symm ▸ hxe))]
            with ⟨t', x'⟩ (h2 : x' ∈ e.source) (h3 : δ t' ∈ e.source) δ' hδ' hδ't hR
          have h : δ' = δ := huniq δ' δ (fun u => (hδ' u).trans (hδ u).symm) t' (hδ't.trans
            (e.injOn h2 h3 (by rw [← he, hδ t', ← hδ' t', hδ't])))
          exact ht ⟨δ, hδ, hδt.symm ▸ hx, h ▸ hR⟩
        · filter_upwards [(isOpen_ne_fun (hπc.comp continuous_snd)
            (α.continuous.comp continuous_fst)).mem_nhds (show (t, x) ∈ _ from hxt)]
            with ⟨t', x'⟩ (h : π x' ≠ α t') δ hδ hδt
          exact absurd ((congrArg π hδt).symm.trans (hδ t')) h
    filter_upwards [this] with t' ht' ⟨δ, hδ, hδt, hR⟩
    exact ht' _ hδt δ hδ rfl hR
  obtain ⟨x, hx, hxy, hxR⟩ := hlift y₁ hy₁
  obtain ⟨δ, hδ0, hδ⟩ := hthrough α 0 (hxy.trans hα0.symm)
  have huniv : {t | Good t} = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 hclosed),
      isOpen_iff_mem_nhds.2 hopen⟩ ⟨0, δ, hδ, hδ0.symm ▸ subset_closure hx, hδ0.symm ▸ hxR⟩
  exact hnot (huniv.symm.subset (mem_univ (1 : I)))

end TwoSidedCut

end Canon

end
