/-
The spanning arcs of a level on a band are a graph of arcs on the level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.BandSide
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.LevelGraph
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Move

/-!
# The graph of the arcs on a band

The height along a knot crosses a regular value `2 m` times a period, up and down alternately. A
band that winds `α` times round the knot at each edge meets each crossing `α` times at each edge;
when all arcs of the level on the band span, they are `α · 2 m` arcs, numbered along the left edge,
and form a graph on the level: at a vertex they leave in distinct directions, as the sheets of the
band do.

## Main results

* `Manifold3.SeifertIsotopy.exists_isBandGraph`: the arcs, with the even shift and the `2 m`
  vertices.
* `Manifold3.SeifertIsotopy.IsBandGraph.isArcGraph`
* `Manifold3.SeifertIsotopy.IsStripSide.band_seam`
-/

open Set Function Topology Filter
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin Surface Port

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

/-- The velocity of a knot has period one. -/
theorem curveVelocity_add_int (B : IsBandMap γ α a) (s : ℝ) (k : ℤ) :
    curveVelocity γ (s + k) = curveVelocity γ s := by
  have he : (fun r => γ (r + k)) = γ := funext fun r => by
    simpa using B.knot_period.int_mul k r
  have h := curveVelocity_comp (Φ := γ) (k := fun r : ℝ => r + k)
    ((B.knot_smooth.mdifferentiable (by simp)) _) ((hasDerivAt_id s).add_const (k : ℝ))
  rw [he] at h
  exact h.symm

/-- At an edge the band runs along the knot, `α` times as fast. -/
theorem exists_edge_velocity (B : IsBandMap γ α a) {z : ℝ × ℝ} (hz : |z.1| = 1) :
    ∃ s, γ s = a z ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a z ((0, 1) : ℝ × ℝ) = (α : ℝ) • curveVelocity γ s := by
  obtain ⟨e, θ⟩ := z
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ u : ℝ, a (e, u) = γ (α * u + k) := by
    rcases (abs_eq zero_le_one).1 hz with rfl | rfl
    · exact B.right_edge
    · exact ⟨0, fun u => by rw [add_zero, B.left_edge]⟩
  refine ⟨α * θ + k, (hk θ).symm, ?_⟩
  have h1 := curveVelocity_comp (Φ := a) (k := fun u : ℝ => (e, u))
    ((B.smooth.mdifferentiable (by simp)) _) ((hasDerivAt_const θ e).prodMk (hasDerivAt_id θ))
  have h2 := curveVelocity_comp (Φ := γ) (k := fun u : ℝ => α * u + k)
    ((B.knot_smooth.mdifferentiable (by simp)) _)
    (((hasDerivAt_id θ).const_mul (α : ℝ)).add_const k)
  rw [show (fun r => a (e, r)) = fun r => γ (α * r + k) from funext hk, h2, mul_one] at h1
  refine h1.symm.trans ?_
  rw [show curveVelocity γ (α * θ + k) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (α * θ + k) (1 : ℝ) from rfl]
  refine Eq.trans ?_ (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (α * θ + k)) (α : ℝ) (1 : ℝ))
  exact congrArg _ (mul_one (α : ℝ)).symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The right edge of a band is joined to the left one by the shift of a side. -/
theorem IsStripSide.band_seam {U : Set M} {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ}
    {q t₀ : ℤ} (hS : IsStripSide a U Φ ψ δ q t₀) (u : ℝ) : a (1, u) = a (-1, u + δ) := by
  rw [← hS.lift (1, u) (by simp [strip]), hS.seam, coverMap_shift, hS.lift _ (by simp [strip])]

variable {n : ℕ} {h : M → ℝ} {t : ℝ} {τ : ℤ} {θ θ' : ℤ → ℝ} {w : ℤ → ℝ → ℝ × ℝ}
  {P : Finset {y : M // h y = t}} {c : ZMod n → C(I, {y : M // h y = t})}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- An arc leaves an edge into the strip. -/
theorem exists_outgoing (hg : IsRegularLevel (h ∘ a) t) (hw : ∀ l, IsBandArc (h ∘ a) t (w l))
    (hl : ∀ l, (w l (-1)).1 = -1) (hr : ∀ l, (w l 1).1 = 1) (l : ℤ) {s : I}
    (hs : s = 0 ∨ s = 1) :
    ∃ x e : ℝ, 0 < x ∧ (1 - 2 * (s : ℝ)) • deriv (w l) (2 * (s : ℝ) - 1) =
      x • ((-(w l (2 * (s : ℝ) - 1)).1, 0) : ℝ × ℝ) + e • ((0, 1) : ℝ × ℝ) := by
  set y := 2 * (s : ℝ) - 1 with hy_def
  have hy : y = -1 ∧ (w l (-1)).1 = -1 ∨ y = 1 ∧ (w l 1).1 = 1 := by
    rcases hs with rfl | rfl
    · exact Or.inl ⟨by norm_num [hy_def], hl l⟩
    · exact Or.inr ⟨by norm_num [hy_def], hr l⟩
  have hyI : y ∈ Icc (-1 : ℝ) 1 := time_mem s
  set v := deriv (w l) y
  have hpos : 0 < v.1 := by
    refine (deriv_fst_nonneg (hw l) hy).lt_of_ne fun h0 => (hw l).velocity y hyI ?_
    have hd : fderiv ℝ (h ∘ a) (w l y) v = 0 := by
      have h1 := ((hg.smooth.differentiable (by simp) (w l y)).hasFDerivAt.comp_hasDerivAt y
        ((hw l).smooth.differentiable (by simp) y).hasDerivAt)
      exact (uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) y hyI).eq_deriv _
        h1.hasDerivWithinAt ((hasDerivWithinAt_const y (Icc (-1 : ℝ) 1) t).congr
          (fun r hr => (hw l).level r hr) ((hw l).level y hyI))
    have hedge : |(w l y).1| = 1 := by
      rcases hy with ⟨hy, he⟩ | ⟨hy, he⟩ <;> rw [hy, he] <;> simp
    rw [fderiv_apply_prod (h ∘ a) (w l y) v, ← h0, zero_mul, zero_add] at hd
    exact Prod.ext h0.symm ((mul_eq_zero.1 hd).resolve_right (hg.edge _ hedge ((hw l).level y hyI)))
  refine ⟨v.1, (1 - 2 * (s : ℝ)) * v.2, hpos, ?_⟩
  rcases hy with ⟨hy, he⟩ | ⟨hy, he⟩
  · rw [hy, he, show 1 - 2 * (s : ℝ) = 1 by linarith [hy_def.symm.trans hy]]
    ext <;> simp
  · rw [hy, he, show 1 - 2 * (s : ℝ) = -1 by linarith [hy_def.symm.trans hy]]
    ext <;> simp

namespace IsBandGraph

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **The arcs of a band form a graph on the level.** -/
theorem isArcGraph [NeZero n] (G : IsBandGraph γ a h t τ θ θ' w P c) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) : IsArcGraph P c := by
  have hcast : ∀ l : ZMod n, ((l.cast : ℤ) : ZMod n) = l := fun l => ZMod.intCast_zmod_cast l
  have hw := G.family.arc
  have hl : ∀ l, (w l (-1)).1 = -1 := fun l => by rw [G.family.left]
  have hr : ∀ l, (w l 1).1 = 1 := fun l => by rw [G.family.right]
  let W : ZMod n → ℝ → M := fun l r => a (w l.cast (2 * r - 1))
  have hvel : ∀ (l : ZMod n) (r : ℝ), curveVelocity (W l) r =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a (w l.cast (2 * r - 1))
        ((2 : ℝ) • deriv (w l.cast) (2 * r - 1)) := fun l r =>
    curveVelocity_comp ((B.smooth.mdifferentiable (by simp)) _)
      (((hw l.cast).smooth.differentiable (by simp) _).hasDerivAt.scomp r
        (by simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).sub_const 1))
  have hout : ∀ (l : ZMod n) (s : I), s = 0 ∨ s = 1 → ∀ s₀, γ s₀ = a (w l.cast (2 * (s : ℝ) - 1)) →
      ∃ x e : ℝ, 0 < x ∧ (1 - 2 * (s : ℝ)) • curveVelocity (W l) s =
        x • inwardDirection a (w l.cast (2 * (s : ℝ) - 1)) + e • curveVelocity γ s₀ := by
    intro l s hs s₀ hs₀
    obtain ⟨x, e, hx, hxe⟩ := exists_outgoing G.regular hw hl hr l.cast hs
    obtain ⟨s₁, hs₁, hA⟩ := exists_edge_velocity B (z := w l.cast (2 * (s : ℝ) - 1)) (by
      rcases hs with rfl | rfl
      · norm_num [hl]
      · norm_num [hr])
    obtain ⟨k, rfl⟩ := B.knot_injective _ _ (hs₁.trans hs₀.symm)
    refine ⟨2 * x, 2 * e * α, by positivity, ?_⟩
    let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a (w l.cast (2 * (s : ℝ) - 1))
    have hA' : A (0, 1) = (α : ℝ) • curveVelocity γ s₁ := hA
    rw [hvel, curveVelocity_add_int B]
    show (1 - 2 * (s : ℝ)) • A ((2 : ℝ) • deriv (w l.cast) (2 * (s : ℝ) - 1)) =
      (2 * x) • A (-(w l.cast (2 * (s : ℝ) - 1)).1, 0) + (2 * e * α) • curveVelocity γ s₁
    rw [← map_smul, smul_comm, hxe, map_smul, map_add, map_smul, map_smul, hA', smul_add, smul_smul,
      smul_smul, smul_smul]
  refine isArcGraph_of_curves hh hreg (fun l => ?_) (fun l s h0 h1 hP => ?_)
    (fun l l' s s' h0 h1 => G.interior_injective B l l' h0 h1) (fun v hv => ?_) W
    (fun l => B.smooth.comp ((hw l.cast).smooth.comp (by fun_prop)).contMDiff)
    (fun l s => ?_) (fun l s => ?_) ?_
  · rw [← hcast l]
    exact ⟨(G.mem_vertices_iff B _ _).2 (Or.inl rfl), (G.mem_vertices_iff B _ _).2 (Or.inr rfl)⟩
  · rw [← hcast l, G.mem_vertices_iff B] at hP
    rcases hP with rfl | rfl
    · exact lt_irrefl _ h0
    · exact lt_irrefl _ h1
  · obtain ⟨l, hl⟩ := G.exists_start B hv
    obtain ⟨l', hl'⟩ := G.exists_finish B hv
    exact ⟨l, l', hl, hl'⟩
  · show a (w l.cast _) = _
    rw [← G.arcs, hcast]
  · rw [hvel]
    exact (map_ne_zero_iff _ (B.immersed _ (G.mem_strip l.cast s))).2
      (smul_ne_zero two_ne_zero ((hw l.cast).velocity _ (time_mem s)))
  · intro l l' s s' hs hs' he r hr0 hd
    set z := w l.cast (2 * (s : ℝ) - 1) with hz_def
    set z' := w l'.cast (2 * (s' : ℝ) - 1) with hz'_def
    have hedge : ∀ (l : ZMod n) (s : I), s = 0 ∨ s = 1 →
        (w l.cast (2 * (s : ℝ) - 1)).1 = 1 ∨ (w l.cast (2 * (s : ℝ) - 1)).1 = -1 := by
      rintro l s (rfl | rfl)
      · exact Or.inr (by norm_num [hl])
      · exact Or.inl (by norm_num [hr])
    have hae : a z = a z' := by
      have := congrArg Subtype.val he
      rwa [← hcast l, ← hcast l', G.arcs, G.arcs] at this
    by_cases hk : ∃ k : ℤ, z = z' + (0, (k : ℝ))
    · obtain ⟨k, hk⟩ := hk
      rw [hz_def, hz'_def, ← G.family.period_mul] at hk
      obtain ⟨hll, hss⟩ := G.family.eq_of_meet _ _ _ (time_mem s) _ (time_mem s') hk
      refine ⟨?_, Subtype.ext (show (s : ℝ) = s' by linarith)⟩
      rw [← hcast l, hll]
      simp
    · push Not at hk
      obtain ⟨s₀, hs₀⟩ : a z' ∈ range γ := edge_mem_range B (by
        rcases hedge l' s' hs' with h1 | h1 <;> rw [h1] <;> simp)
      obtain ⟨x, e, hx, hxe⟩ := hout l s hs s₀ (hs₀.trans hae.symm)
      obtain ⟨x', e', hx', hxe'⟩ := hout l' s' hs' s₀ hs₀
      refine absurd ?_ (B.distinct_sheets z' z (hedge l' s' hs') (hedge l s hs) hae.symm hk s₀ hs₀
        (x⁻¹ * (r * x')) (x⁻¹ * (r * e' - e)) (by positivity))
      rw [hxe, hxe', ← hz_def, ← hz'_def] at hd
      calc inwardDirection a z
          = x⁻¹ • ((x • inwardDirection a z + e • curveVelocity γ s₀) - e • curveVelocity γ s₀) := by
            rw [add_sub_cancel_right, inv_smul_smul₀ hx.ne']
        _ = _ := by
            rw [hd]
            module

end IsBandGraph

/-- Zeros numbered periodically are numbered so over any number of periods. -/
theorem numbering_add_mul {ζ : ℤ → ℝ} {N : ℕ} (hζ : ∀ i, ζ (i + N) = ζ i + 1) (i k : ℤ) :
    ζ (i + k * N) = ζ i + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, ← add_assoc, hζ, ih]; push_cast; ring
  | pred k ih =>
    have h := hζ (i + (-(k : ℤ) - 1) * N)
    rw [show i + (-(k : ℤ) - 1) * N + N = i + -(k : ℤ) * N by ring, ih] at h
    push_cast at h ⊢
    linarith

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The height along an edge of the band is the height along the knot, run `α` times as fast. -/
theorem fderiv_edge {h : M → ℝ} (hγ : Differentiable ℝ (h ∘ γ)) (hg : Differentiable ℝ (h ∘ a))
    {e k θ : ℝ} (he : ∀ u, a (e, u) = γ (α * u + k)) :
    fderiv ℝ (h ∘ a) (e, θ) (0, 1) = α * deriv (h ∘ γ) (α * θ + k) := by
  have h1 := (hg (e, θ)).hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ e).prodMk (hasDerivAt_id θ))
  have h2 := (hγ (α * θ + k)).hasDerivAt.comp θ (((hasDerivAt_id θ).const_mul (α : ℝ)).add_const k)
  rw [show (h ∘ a) ∘ Prod.mk e = (h ∘ γ) ∘ fun u => α * id u + k from
    funext fun u => congrArg h (he u)] at h1
  rw [h1.unique h2]
  ring

open Classical in
/-- **The arcs of a band on which all arcs of a level span** form a band graph with an even shift
and `2 m` vertices, and a seam moves the crossings of the right edge to those of the left one by
whole periods along the knot. -/
theorem exists_isBandGraph [IsManifold (𝓡 3) ∞ M] (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hg : IsRegularLevel (h ∘ a) t)
    (hspan : ∀ v, IsBandArc (h ∘ a) t v → (v (-1)).1 ≠ (v 1).1) (hex : ∃ s, h (γ s) = t) :
    ∃ (m : ℕ) (τ : ℤ) (θ θ' : ℤ → ℝ) (w : ℤ → ℝ → ℝ × ℝ) (P : Finset {y : M // h y = t})
      (c : ZMod (α * (2 * m)) → C(I, {y : M // h y = t})),
      0 < m ∧ IsBandGraph γ a h t τ θ θ' w P c ∧ Even τ ∧ P.card = 2 * m ∧
      StrictMono θ ∧ StrictMono θ' ∧
      ∃ k : ℝ, ∀ δ : ℝ, (∀ u : ℝ, a (1, u) = a (-1, u + δ)) →
        ∃ e : ℤ, α * δ = k + e ∧ ∀ i, θ' i + δ = θ (i + (2 * m : ℕ) * e) := by
  obtain ⟨k₀, hk₀⟩ := B.right_edge
  have hαR : (α : ℝ) ≠ 0 := by exact_mod_cast (by have := B.two_le; omega : α ≠ 0)
  have hαpos : (0 : ℝ) < α := by exact_mod_cast (by have := B.two_le; omega : 0 < α)
  have hγd : Differentiable ℝ (h ∘ γ) :=
    (contMDiff_iff_contDiff.1 (hh.comp B.knot_smooth)).differentiable (by simp)
  have hgd : Differentiable ℝ (h ∘ a) := hg.smooth.differentiable (by simp)
  have hL : ∀ s, a (-1, s / α) = γ s := fun s => by rw [B.left_edge, mul_div_cancel₀ _ hαR]
  -- the crossings of the knot
  obtain ⟨m, ζ, hm, hζ, hζ0, hζp, hζs⟩ := exists_crossings (f := fun s => h (γ s) - t)
    (hγd.continuous.sub continuous_const) (fun s => by simp [B.knot_period s])
    (f' := deriv (h ∘ γ)) (fun s _ => (hγd s).hasDerivAt.sub_const t)
    (fun s hs hne => by
      have h1 := fderiv_edge (e := -1) (k := 0) (θ := s / α) hγd hgd
        (fun u => by rw [add_zero, B.left_edge])
      rw [add_zero, mul_div_cancel₀ _ hαR, hne, mul_zero] at h1
      refine hg.edge _ (by simp) ?_ h1
      show h (a (-1, s / α)) = t
      rw [hL]
      linarith)
    (hex.imp fun s hs => sub_eq_zero.2 hs)
  replace hζ0 : ∀ s, h (γ s) = t ↔ ∃ i, ζ i = s := fun s => sub_eq_zero.symm.trans (hζ0 s)
  have hζk := numbering_add_mul hζp
  set n := α * (2 * m) with hn
  have hn0 : 0 < n := Nat.mul_pos (by have := B.two_le; omega) (by omega)
  have : NeZero n := ⟨hn0.ne'⟩
  -- the crossings of the edges
  let θ : ℤ → ℝ := fun i => ζ i / α
  let θ' : ℤ → ℝ := fun i => (ζ i - k₀) / α
  have hθ : StrictMono θ := fun i j hij => div_lt_div_of_pos_right (hζ hij) hαpos
  have hθ' : StrictMono θ' := fun i j hij =>
    div_lt_div_of_pos_right (sub_lt_sub_right (hζ hij) _) hαpos
  have hθz : ∀ s, (h ∘ a) (-1, s) = t ↔ ∃ i, θ i = s := fun s => by
    show h (a (-1, s)) = t ↔ _
    rw [B.left_edge, hζ0]
    exact exists_congr fun i => by rw [div_eq_iff hαR, mul_comm s]
  have hθ'z : ∀ s, (h ∘ a) (1, s) = t ↔ ∃ i, θ' i = s := fun s => by
    show h (a (1, s)) = t ↔ _
    rw [hk₀, hζ0]
    exact exists_congr fun i => by rw [div_eq_iff hαR, sub_eq_iff_eq_add, mul_comm s]
  have hθn : ∀ i, θ (i + n) = θ i + 1 := fun i => by
    show ζ (i + n) / α = ζ i / α + 1
    rw [show ((n : ℕ) : ℤ) = (α : ℤ) * (2 * m : ℕ) by simp [hn], hζk, add_div, Int.cast_natCast,
      div_self hαR]
  obtain ⟨w, τ, hfam, hτ⟩ := exists_isSpanningFamily hg hspan hn0 hθ hθz hθn hθ' hθ'z
  -- the vertices
  have hP₀ : ∀ i : ℤ, h (γ (ζ i)) = t := fun i => (hζ0 _).2 ⟨i, rfl⟩
  let P : Finset {y : M // h y = t} :=
    (Finset.range (2 * m)).image fun i : ℕ => ⟨γ (ζ i), hP₀ i⟩
  let c : ZMod n → C(I, {y : M // h y = t}) := fun l =>
    ⟨fun s => ⟨a (w l.cast (2 * (s : ℝ) - 1)), (hfam.arc _).level _ (time_mem s)⟩,
      (B.smooth.continuous.comp ((hfam.arc _).smooth.continuous.comp (by fun_prop))).subtype_mk _⟩
  refine ⟨m, τ, θ, θ', w, P, c, hm, ⟨hfam, hg, fun s => (hθz s).1, fun s => (hθ'z s).1,
    fun v => ?_, fun l s => ?_⟩, hτ fun i j => ?_, ?_, hθ, hθ', k₀, fun δ hseam => ?_⟩
  · constructor
    · intro hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact mem_range_self _
    · rintro ⟨s, hs⟩
      obtain ⟨i, rfl⟩ := (hζ0 s).1 (by rw [hs]; exact v.2)
      have hN : (0 : ℤ) < (2 * m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m)
      refine Finset.mem_image.2 ⟨(i % (2 * m : ℕ)).toNat, Finset.mem_range.2 ?_, Subtype.ext ?_⟩
      · have := Int.emod_lt_of_pos i hN
        have := Int.emod_nonneg i hN.ne'
        omega
      · rw [Int.toNat_of_nonneg (Int.emod_nonneg i hN.ne'), ← hs,
          show ζ i = ζ (i % (2 * m : ℕ) + i / (2 * m : ℕ) * (2 * m : ℕ)) by
            rw [Int.emod_add_ediv_mul], hζk]
        exact (B.knot_period.int_mul (i / (2 * m : ℕ)) _).symm.trans (by rw [mul_one])
  · show a (w ((l : ZMod n).cast) _) = a (w l _)
    conv_rhs => rw [← Int.emod_add_ediv_mul l n, hfam.period_mul]
    rw [band_add_int B, ZMod.coe_intCast]
  · rw [fderiv_edge hγd hgd (fun u => by rw [add_zero, B.left_edge]), fderiv_edge hγd hgd hk₀,
      mul_pos_iff_of_pos_left hαpos, mul_pos_iff_of_pos_left hαpos,
      show (α : ℝ) * θ i + 0 = ζ i by simp [θ, mul_div_cancel₀ _ hαR],
      show (α : ℝ) * θ' j + k₀ = ζ j by simp [θ', mul_div_cancel₀ _ hαR]]
    exact hζs i j
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    rw [Finset.coe_range, mem_Iio] at hi hj
    obtain ⟨k, hk⟩ := B.knot_injective _ _ (Subtype.mk.inj he)
    rw [← hζk] at hk
    have hji := hζ.injective hk
    have hlt : k = 0 := by
      have hi' : (i : ℤ) < (2 * m : ℕ) := by exact_mod_cast hi
      have hj' : (j : ℤ) < (2 * m : ℕ) := by exact_mod_cast hj
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · nlinarith [Int.natCast_nonneg j,
          mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (Int.natCast_nonneg (2 * m))]
      · exact hk0
      · nlinarith [Int.natCast_nonneg i,
          mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg (2 * m))]
    subst hlt
    omega
  · obtain ⟨e, he⟩ := B.knot_injective k₀ (α * δ) (by
      have h1 := hseam 0
      rwa [hk₀, B.left_edge, mul_zero, zero_add, zero_add] at h1)
    refine ⟨e, he, fun i => ?_⟩
    rw [mul_comm ((2 * m : ℕ) : ℤ) e]
    show (ζ i - k₀) / α + δ = ζ _ / α
    rw [hζk, div_add' _ _ _ hαR, mul_comm δ, he]
    ring

end Manifold3.SeifertIsotopy

end
