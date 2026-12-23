/-
The graphs of the band on two spanning levels of an exceptional slab.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Spanning
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EventSlab
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPush
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelAlign

/-!
# Two spanning levels of an exceptional slab

Between the saddle values of an exceptional slab the heights along both edges of the band move
without turning, so the arcs of two spanning levels may be numbered alike: equal shift, crossings
joined along the edges inside the slab and the same two seams. The equation of the side of the
discs then holds for at most one side, and both levels have their discs on the same one.

## Main results

* `Manifold3.SeifertIsotopy.IsBandGraph.exists_neg`
* `Manifold3.SeifertIsotopy.Thin.IsEventSlab.exists_isDiscGraph_pair`
-/

open Set Function Filter Topology Port AlgebraicTopology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin Surface

/-- The family of arcs of a level is one of the opposite height. -/
theorem IsSpanningFamily.neg {g : ℝ × ℝ → ℝ} {t : ℝ} {n : ℕ} {τ : ℤ} {θ θ' : ℤ → ℝ}
    {w : ℤ → ℝ → ℝ × ℝ} (F : IsSpanningFamily g t n τ θ θ' w) :
    IsSpanningFamily (fun z => -g z) (-t) n τ θ θ' w :=
  ⟨fun l => (F.arc l).neg, F.left, F.right, F.period, F.eq_of_meet⟩

/-- Between levels without critical points a value is reached once from a given start. -/
theorem eq_of_uIcc_subset {f : ℝ → ℝ} (hf : Continuous f) {S : Set ℝ}
    (hd : ∀ s, f s ∈ S → deriv f s ≠ 0) {x y y' : ℝ} (hy : uIcc x y ⊆ f ⁻¹' S)
    (hy' : uIcc x y' ⊆ f ⁻¹' S) (he : f y = f y') : y = y' := by
  have key : ∀ {y y'}, uIcc x y ⊆ f ⁻¹' S → uIcc x y' ⊆ f ⁻¹' S → f y = f y' → ¬y < y' := by
    intro y y' hy hy' he hlt
    obtain ⟨s, hs, hs0⟩ := exists_deriv_eq_zero hlt hf.continuousOn he
    refine hd s ?_ hs0
    rcases uIcc_subset_uIcc_union_uIcc (b := x) (Icc_subset_uIcc (Ioo_subset_Icc_self hs)) with h | h
    · exact hy (uIcc_comm y x ▸ h)
    · exact hy' h
  rcases lt_trichotomy y y' with h | h | h
  exacts [absurd h (key hy hy' he), h, absurd h (key hy' hy he.symm)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The graph of a level is one of the opposite height, with the same arcs. -/
theorem IsBandGraph.exists_neg {n : ℕ} {t : ℝ} {τ : ℤ} {θ θ' : ℤ → ℝ} {w : ℤ → ℝ → ℝ × ℝ}
    {P : Finset {y : M // h y = t}} {c : ZMod n → C(I, {y : M // h y = t})}
    (G : IsBandGraph γ a h t τ θ θ' w P c) :
    ∃ (P' : Finset {y : M // -h y = -t}) (c' : ZMod n → C(I, {y : M // -h y = -t})),
      IsBandGraph γ a (fun x => -h x) (-t) τ θ θ' w P' c' ∧ P'.card = P.card ∧
        ∀ l s, (c' l s : M) = c l s := by
  let φ : {y : M // h y = t} ≃ₜ {y : M // -h y = -t} :=
    (Homeomorph.refl M).subtype fun _ => neg_inj.symm
  refine ⟨P.map φ.toEquiv.toEmbedding, fun l => (⟨φ, φ.continuous⟩ : C(_, _)).comp (c l),
    ⟨G.family.neg, G.regular.neg, fun s hs => G.left_zero s (neg_inj.1 hs),
      fun s hs => G.right_zero s (neg_inj.1 hs), fun y => ?_, fun l s => G.arcs l s⟩,
    Finset.card_map _, fun _ _ => rfl⟩
  rw [Finset.mem_map_equiv]
  exact G.vertices _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The crossings of the left edge are those of the graph, in order. -/
theorem IsBandGraph.isCrossings_left {n : ℕ} {t : ℝ} {τ : ℤ} {θ θ' : ℤ → ℝ}
    {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = t}} {c : ZMod n → C(I, {y : M // h y = t})}
    (G : IsBandGraph γ a h t τ θ θ' w P c) (hθ : StrictMono θ) :
    IsCrossings (fun s => (h ∘ a) (-1, s)) t θ :=
  ⟨hθ, fun s => ⟨G.left_zero s, by
    rintro ⟨i, rfl⟩
    have := (G.family.arc i).level (-1) (by simp)
    rwa [G.family.left] at this⟩⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The crossings of the right edge are those of the graph, in order. -/
theorem IsBandGraph.isCrossings_right {n : ℕ} {t : ℝ} {τ : ℤ} {θ θ' : ℤ → ℝ}
    {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = t}} {c : ZMod n → C(I, {y : M // h y = t})}
    (G : IsBandGraph γ a h t τ θ θ' w P c) (hθ' : StrictMono θ') :
    IsCrossings (fun s => (h ∘ a) (1, s)) t θ' :=
  ⟨hθ', fun s => ⟨G.right_zero s, by
    rintro ⟨i, rfl⟩
    have := (G.family.arc (i - τ)).level 1 (by simp)
    rwa [G.family.right, sub_add_cancel] at this⟩⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {U : Set ℝ} {t₀ v w t₁ : ℝ}
  {V V' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' : ℕ}
  {κ κ' : ℤ}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- In the slab the height does not turn along the edges of the band. -/
theorem Thin.IsEventSlab.edge_deriv_ne (hs : IsEventSlab h γ α a U t₀ v w t₁)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a) {z : ℝ × ℝ} (hz : |z.1| = 1)
    (hI : (h ∘ a) z ∈ Icc t₀ t₁) : fderiv ℝ (h ∘ a) z (0, 1) ≠ 0 := by
  obtain ⟨b, x⟩ := z
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ u : ℝ, a (b, u) = γ (α * u + k) := by
    rcases (abs_eq zero_le_one).1 hz with rfl | rfl
    · exact B.right_edge
    · exact ⟨0, fun u => by rw [add_zero, B.left_edge]⟩
  rw [fderiv_edge ((contMDiff_iff_contDiff.1 (hh.comp B.knot_smooth)).differentiable (by simp))
    ((contMDiff_iff_contDiff.1 (hh.comp B.smooth)).differentiable (by simp)) hk]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (by have := B.two_le; omega))
    (hs.knot _ (by rw [← hk]; exact hI))

open Classical in
/-- **The graphs of two spanning levels of the slab**: the same numbers and seams, crossings
aligned along the edges and discs on the same side. -/
theorem Thin.IsEventSlab.exists_isDiscGraph_pair (hs : IsEventSlab h γ α a U t₀ v w t₁)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a) (hα : 3 ≤ α)
    (hmid : ∀ t ∈ U, IsRegularLevel (h ∘ a) t → IsSpanningLevel (h ∘ a) t →
      t ∈ Set.range (h ∘ γ) → ConnectedSpace {y : M // h y = t} ∧
        ∃ N, IsHomologyFinite {y : M // h y = t} N ∧ -2 ≤ eulerCharacteristic {y : M // h y = t})
    (hS : IsStripSide a V Φ ψ δ q κ) (hS' : IsStripSide a V' Φ' ψ' δ' q' κ')
    (hVV : Disjoint V V') (hcompl : V ∪ V' = (a '' strip)ᶜ) (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hqt : IsCoprime (q : ℤ) κ) (hqt' : IsCoprime (q' : ℤ) κ')
    (heuler : (δ - δ') * q * q' + ((κ : ℝ) * q' - κ' * q) ≠ 0) {ta tb : ℝ} (hva : v < ta)
    (hab : ta ≤ tb) (hbw : tb < w) (hga : IsRegularLevel (h ∘ a) ta)
    (hgb : IsRegularLevel (h ∘ a) tb) :
    ∃ (m : ℕ) (τ e e' : ℤ) (θ θ' φ φ' : ℤ → ℝ) (u u' : ℤ → ℝ → ℝ × ℝ)
      (P : Finset {y : M // h y = ta}) (c : ZMod (α * (2 * m)) → C(I, {y : M // h y = ta}))
      (P' : Finset {y : M // h y = tb}) (c' : ZMod (α * (2 * m)) → C(I, {y : M // h y = tb})),
      (∀ i, {-1} ×ˢ uIcc (θ i) (φ i) ⊆ bandDomain (h ∘ a) ta tb ∧
        {1} ×ˢ uIcc (θ' i) (φ' i) ⊆ bandDomain (h ∘ a) ta tb) ∧
      ((IsDiscGraph γ α a h ta Φ Φ' ψ ψ' δ δ' q κ τ e e' θ θ' u P c ∧
          IsDiscGraph γ α a h tb Φ Φ' ψ ψ' δ δ' q κ τ e e' φ φ' u' P' c') ∨
        (IsDiscGraph γ α a h ta Φ' Φ ψ' ψ δ' δ q' κ' τ e' e θ θ' u P c ∧
          IsDiscGraph γ α a h tb Φ' Φ ψ' ψ δ' δ q' κ' τ e' e φ φ' u' P' c')) := by
  have hsub : Icc ta tb ⊆ Icc t₀ t₁ :=
    Icc_subset_Icc (hs.lower.trans hva).le (hbw.trans hs.upper).le
  have hlevel : ∀ t ∈ Icc ta tb, IsRegularLevel (h ∘ a) t →
      (∃ m τ θ θ' u P, ∃ c : ZMod (α * (2 * m)) → C(I, {y : M // h y = t}), 0 < m ∧
        IsBandGraph γ a h t τ θ θ' u P c ∧ Even τ ∧ P.card = 2 * m ∧ StrictMono θ ∧
        StrictMono θ' ∧ ∃ k : ℝ, ∀ δ : ℝ, (∀ r : ℝ, a (1, r) = a (-1, r + δ)) →
          ∃ e : ℤ, α * δ = k + e ∧ ∀ i, θ' i + δ = θ (i + (2 * m : ℕ) * e)) ∧
        (∀ y, h y = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) ∧
        (∀ x : {y : M // h y = t}, ∃ y ∈ connectedComponent x, (y : M) ∈ Set.range γ) ∧
        ∃ N, IsHomologyFinite {y : M // h y = t} N ∧
          -2 ≤ eulerCharacteristic {y : M // h y = t} := fun t ht hg => by
    have hsp := hs.spanning t ⟨hva.trans_le ht.1, ht.2.trans_lt hbw⟩ hg
    obtain ⟨s, hst⟩ := hs.range (hsub ht)
    obtain ⟨hc, hN⟩ := hmid t (hs.subset (hsub ht)) hg hsp ⟨s, hst⟩
    refine ⟨exists_isBandGraph B hh hg hsp ⟨s, hst⟩, fun y hy => hs.regular y (by
      rw [hy]; exact hsub ht), fun x => ⟨⟨γ s, hst⟩, ?_, mem_range_self s⟩, hN⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  obtain ⟨⟨m, τ, θ, θ', u, P, c, hm, G, hτ, hcard, hθ, hθ', k, hk⟩, hra, hma, Na, hNa, hχa⟩ :=
    hlevel ta (left_mem_Icc.2 hab) hga
  obtain ⟨e, hek, hde⟩ := hk δ hS.band_seam
  obtain ⟨e', hek', hde'⟩ := hk δ' hS'.band_seam
  have hd : (α : ℝ) * (δ - δ') = e - e' := by linarith
  -- the same numbers at the upper level
  obtain ⟨φ, φ', u', P', c', G', hcard', hφ, hφ', hal⟩ : ∃ (φ φ' : ℤ → ℝ)
      (u' : ℤ → ℝ → ℝ × ℝ) (P' : Finset {y : M // h y = tb})
      (c' : ZMod (α * (2 * m)) → C(I, {y : M // h y = tb})),
      IsBandGraph γ a h tb τ φ φ' u' P' c' ∧ P'.card = 2 * m ∧ StrictMono φ ∧ StrictMono φ' ∧
        ∀ i, {-1} ×ˢ uIcc (θ i) (φ i) ⊆ bandDomain (h ∘ a) ta tb ∧
          {1} ×ˢ uIcc (θ' i) (φ' i) ⊆ bandDomain (h ∘ a) ta tb := by
    rcases hab.eq_or_lt with rfl | hlt
    · refine ⟨θ, θ', u, P, c, G, hcard, hθ, hθ', fun i => ?_⟩
      have hl := (G.family.arc i).level (-1) (by simp)
      have hr := (G.family.arc (i - τ)).level 1 (by simp)
      rw [G.family.left] at hl
      rw [G.family.right, sub_add_cancel] at hr
      constructor <;> rintro ⟨x, y⟩ ⟨rfl, hy⟩ <;> rw [uIcc_self, mem_singleton_iff] at hy <;>
        subst hy
      · exact ⟨by simp [strip], le_of_eq hl.symm, le_of_eq hl⟩
      · exact ⟨by simp [strip], le_of_eq hr.symm, le_of_eq hr⟩
    obtain ⟨⟨m', τ', φ, φ', u', P', c', -, G', -, hcard', hφ, hφ', -⟩, -⟩ :=
      hlevel tb (right_mem_Icc.2 hab) hgb
    obtain ⟨hn, j, j', hj, -, hcl, hcr, hal⟩ := exists_levelAlign hlt hga (fun z hz hI => hs.edge_deriv_ne hh B hz (hsub hI))
      G.family (G.isCrossings_left hθ) (G.isCrossings_right hθ') G'.family (G'.isCrossings_left hφ)
      (G'.isCrossings_right hφ')
    obtain rfl : m = m' := by
      have := Nat.eq_of_mul_eq_mul_left (by omega) hn
      omega
    exact ⟨fun i => φ (i + j), fun i => φ' (i + j'), fun i => u' (i + j), P', fun l => c' (l + (j : ZMod (α * (2 * m)))),
      G'.shift hj, hcard', hcl.mono, hcr.mono, hal⟩
  -- the same seams at the upper level
  have hseam : ∀ {δ : ℝ} {e : ℤ}, (∀ r, a (1, r) = a (-1, r + δ)) →
      (∀ i, θ' i + δ = θ (i + (2 * m : ℕ) * e)) →
      ∀ i, φ' i + δ = φ (i + (2 * m : ℕ) * e) := fun {δ e} hr hde i => by
    refine eq_of_uIcc_subset (f := fun s => h (a (-1, s)))
      (hh.continuous.comp (B.smooth.continuous.comp (by fun_prop))) (S := Icc ta tb)
      (fun x hx hd0 => ?_) (x := θ (i + (2 * m : ℕ) * e)) (fun x hx => ?_)
      (fun x hx => ((hal _).1 (mk_mem_prod (mem_singleton _) hx)).2) ?_
    · refine hs.edge_deriv_ne hh B (z := (-1, x)) (by simp) (hsub hx) (Eq.trans ?_ hd0)
      exact (((G.regular.smooth.differentiable (by simp) (-1, x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x (-1 : ℝ)).prodMk (hasDerivAt_id x))).deriv).symm
    · show h (a (-1, x)) ∈ Icc ta tb
      rw [← sub_add_cancel x δ, ← hr]
      refine ((hal i).2 (mk_mem_prod (mem_singleton _) ?_)).2
      rw [← hde] at hx
      simp only [mem_uIcc] at hx ⊢
      rcases hx with hx | hx
      exacts [Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩]
    · have h1 := (G'.isCrossings_right hφ').iff (φ' i) |>.2 ⟨i, rfl⟩
      have h2 := (G'.isCrossings_left hφ).iff (φ (i + (2 * m : ℕ) * e)) |>.2 ⟨_, rfl⟩
      show h (a (-1, φ' i + δ)) = h (a (-1, φ _))
      rw [← hr]
      exact h1.trans h2.symm
  obtain ⟨-, hrb, hmb, Nb, hNb, hχb⟩ := hlevel tb (right_mem_Icc.2 hab) hgb
  refine ⟨m, τ, e, e', θ, θ', φ, φ', u, u', P, c, P', c', hal, ?_⟩
  rcases G.isDiscGraph_or B hα hh hra hma hS hS' hVV hcompl hq hq' hqt hqt' heuler hθ hθ' hm hτ
      hcard hde hde' hd hNa hχa with D | D <;>
    rcases G'.isDiscGraph_or B hα hh hrb hmb hS hS' hVV hcompl hq hq' hqt hqt' heuler hφ hφ' hm hτ
      hcard' (hseam hS.band_seam hde) (hseam hS'.band_seam hde') hd hNb hχb with D' | D'
  · exact Or.inl ⟨D, D'⟩
  · exact absurd (by ring : (q' : ℤ) * -κ' + κ' * q' = 0)
      (D.winding_ne heuler (Int.natCast_ne_zero.2 (by omega))
        (by linear_combination D'.meridional))
  · exact absurd (by ring : (q' : ℤ) * -κ' + κ' * q' = 0)
      (D'.winding_ne heuler (Int.natCast_ne_zero.2 (by omega))
        (by linear_combination D.meridional))
  · exact Or.inr ⟨D, D'⟩

end Manifold3.SeifertIsotopy

end
