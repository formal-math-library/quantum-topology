/-
Graphs over the radius, moved profiles and the diagrams of moving strands.
-/
import Canon.Models.StatementNotions.Shapes.Compose
import Canon.Models.StatementNotions.Shapes.Constructor
import Canon.Models.StatementNotions.Shapes.Layers
import Canon.Models.StatementNotions.Shapes.StraightEnds

/-!
# Graphs over the radius

Strands and the ends of born curves are graphs over the radius.  A profile moved by a family
supported in the shell is a profile, if the vector `I` stays off it.  Strands moving over `[r, 1]`
have diagrams: radial ones, which give the identity, and braid cobordisms.

## Main definitions and results

* `Lasagna.Shape.graph i w σ J`: the graph of `w` over the radii in `J`, run in the direction `σ`.
* `Lasagna.Shape.arc_eq_graph`: a curve with monotone radius is a graph.
* `Lasagna.Shape.IsProfile.map`: moved profiles.
* `Lasagna.Shape.exists_strandDiagram`: the diagram of moving strands.
* `Lasagna.Theory.totalMap_of_isRadial`: radial diagrams give the identity.
* `Lasagna.Theory.totalMap_eq_id`: constant strands give the identity.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ}

namespace Shape

/-- The graph of a path over the radii in `J`, run in the direction `σ`. -/
def graph (i : Fin m) (w : ℝ → ℂ) (σ : ℝ) (J : Set ℝ) : Shape m :=
  {q | ∃ ρ ∈ J, ∃ c : ℝ, 0 < c ∧ q = (i, (ρ, w ρ), (c * σ) • ((1 : ℝ), deriv w ρ))}

/-- Strands are graphs. -/
theorem strands_eq_iUnion {k : (Fin m → ℕ) × (Fin m → ℕ)} (w : Strand k → ℝ → ℂ) (J : Set ℝ) :
    strands k w J = ⋃ a : Strand k, graph a.1 (w a) a.direction J := by
  ext q
  simp only [strands, graph, mem_iUnion, mem_ofPred_eq]

/-- A graph over a union of sets of radii. -/
theorem graph_union (i : Fin m) (w : ℝ → ℂ) (σ : ℝ) (J J' : Set ℝ) :
    graph i w σ (J ∪ J') = graph i w σ J ∪ graph i w σ J' := by
  ext q
  simp only [graph, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨u, h | h, hc⟩
    exacts [.inl ⟨u, h, hc⟩, .inr ⟨u, h, hc⟩]
  · rintro (⟨u, h, hc⟩ | ⟨u, h, hc⟩)
    exacts [⟨u, .inl h, hc⟩, ⟨u, .inr h, hc⟩]

/-- **A curve along which the radius is monotone is a graph.** -/
theorem arc_eq_graph (i : Fin m) {M : ℝ → ℝ × ℂ} {H : ℝ → ℝ} {w : ℝ → ℂ} {a b σ : ℝ}
    (hM : Differentiable ℝ M) (hH : Differentiable ℝ H) (hw : Differentiable ℝ w) (hab : a < b)
    (hEq : EqOn M (fun u => (H u, w (H u))) (Icc a b)) (hσ : σ = 1 ∨ σ = -1)
    (hd : ∀ u ∈ Icc a b, 0 < σ * deriv H u) :
    arc i M (Icc a b) = graph i w σ (uIcc (H a) (H b)) := by
  have hM' : Differentiable ℝ fun u => (H u, w (H u)) := hH.prodMk (hw.comp hH)
  rw [arc_congr i hM hM' hab hEq]
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hv : ∀ u, deriv (fun u => (H u, w (H u))) u = deriv H u • ((1 : ℝ), deriv w (H u)) :=
    fun u => by
      refine ((hH u).hasDerivAt.prodMk
        ((hw _).hasDerivAt.scomp u (hH u).hasDerivAt)).deriv.trans ?_
      ext <;> simp
  have himg : H '' Icc a b = uIcc (H a) (H b) := by
    have hpos : StrictMonoOn (fun u => σ * H u) (Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b) (hH.const_mul σ).continuous.continuousOn
        fun u hu => by
          rw [deriv_const_mul σ (hH u)]
          exact hd u (interior_subset hu)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have h1 := hpos.monotoneOn (left_mem_Icc.2 hab.le) hu hu.1
      have h2 := hpos.monotoneOn hu (right_mem_Icc.2 hab.le) hu.2
      rcases hσ with rfl | rfl
      · exact Icc_subset_uIcc ⟨by linarith, by linarith⟩
      · exact Icc_subset_uIcc' ⟨by linarith, by linarith⟩
    · rw [← uIcc_of_le hab.le]
      exact intermediate_value_uIcc hH.continuous.continuousOn
  ext q
  constructor
  · rintro ⟨u, hu, c, hc, rfl⟩
    refine ⟨H u, himg ▸ mem_image_of_mem H hu, c * (σ * deriv H u), mul_pos hc (hd u hu), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    rw [hv, smul_smul]
    congr 1
    linear_combination -(c * deriv H u) * hσ2
  · rintro ⟨ρ, hρ, c, hc, rfl⟩
    obtain ⟨u, hu, rfl⟩ := himg.ge hρ
    refine ⟨u, hu, c / (σ * deriv H u), div_pos hc (hd u hu), ?_⟩
    have h0 := hd u hu
    have hH0 : deriv H u ≠ 0 := fun e => by simp [e] at h0
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    rw [hv, smul_smul]
    congr 1
    rcases hσ with rfl | rfl <;> field_simp

/-- A move that is the identity near a shape keeps it. -/
theorem map_eq_self {Φ : Fin m → ℝ × ℂ → ℝ × ℂ} {S : Shape m}
    (h : ∀ i p v, (i, p, v) ∈ S → Φ i =ᶠ[𝓝 p] id) : map Φ S = S := by
  refine (image_congr ?_).trans (image_id S)
  rintro ⟨i, p, v⟩ hS
  refine Prod.ext rfl (Prod.ext (h i p v hS).self_of_nhds ?_)
  show fderiv ℝ (Φ i) p v = v
  rw [(h i p v hS).fderiv_eq, fderiv_id]
  rfl

/-- The points of a profile have positive radius, and where the radius is stationary the
velocities have a real part. -/
theorem IsProfile.pos_and_re {r : ℝ} {k l : (Fin m → ℕ) × (Fin m → ℕ)} {κ : Type}
    {comp : κ → Fin m} {curve : κ → ℝ → ℝ × ℂ} (h : IsProfile r k l comp curve) (hr : 0 < r)
    {i : Fin m} {p v : ℝ × ℂ} (hq : (i, p, v) ∈ ofCurves comp curve) :
    0 < p.1 ∧ (v.1 = 0 → v.2.re ≠ 0) := by
  obtain ⟨α, u, hu, c, hc, e⟩ := hq
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  refine ⟨hr.trans_le (h.mem_Icc α u hu).1, fun h0 => ?_⟩
  simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, hc.ne', false_or] at h0
  simp only [Prod.smul_snd, Complex.smul_re, smul_eq_mul]
  exact mul_ne_zero hc.ne' (h.re_ne_zero α u hu h0)

/-- **Moved profiles.** -/
theorem IsProfile.map {r : ℝ} {k l : (Fin m → ℕ) × (Fin m → ℕ)} {κ : Type} {comp : κ → Fin m}
    {curve : κ → ℝ → ℝ × ℂ} (h : IsProfile r k l comp curve)
    {Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΦ : ∀ i, Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) (Φ i)) (τ : ℝ)
    (hI : ∀ i p v, (i, p, v) ∈ ofCurves comp curve →
      (fderiv ℝ (Φ i τ) p v).1 = 0 → (fderiv ℝ (Φ i τ) p v).2.re ≠ 0) :
    IsProfile r k l comp (fun α => Φ (comp α) τ ∘ curve α) ∧
      ofCurves comp (fun α => Φ (comp α) τ ∘ curve α) =
        Shape.map (fun i => Φ i τ) (ofCurves comp curve) := by
  have hd : ∀ i, Differentiable ℝ (Φ i τ) := fun i =>
    ((hΦ i).contDiff τ).differentiable (by simp)
  have hc : ∀ α, Differentiable ℝ (curve α) := fun α => (h.contDiff α).differentiable (by simp)
  have hv : ∀ α u, deriv (Φ (comp α) τ ∘ curve α) u =
      fderiv ℝ (Φ (comp α) τ) (curve α u) (deriv (curve α) u) := fun α u =>
    ((hd _ _).hasFDerivAt.comp_hasDerivAt u (hc α u).hasDerivAt).deriv
  have hout : ∀ i (p : ℝ × ℂ), p.1 ∉ Ioo r 1 → Φ i τ =ᶠ[𝓝 p] id := fun i p hp => by
    obtain ⟨-, -, -, C, hC, hCO, hid⟩ := hΦ i
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hp (hCO h).1] with q hq
    exact hid τ q hq
  have hIcc : ∀ i (p : ℝ × ℂ), p.1 ∈ Icc r 1 → (Φ i τ p).1 ∈ Icc r 1 := fun i p hp => by
    by_cases hp' : p.1 ∈ Ioo r 1
    · exact Ioo_subset_Icc_self ((hΦ i).mapsTo τ ⟨hp', mem_univ _⟩).1
    · rw [(hout i p hp').self_of_nhds]
      exact hp
  have hend : ∀ α u, (curve α u).1 ∉ Ioo r 1 →
      (Φ (comp α) τ ∘ curve α) u = curve α u ∧
        deriv (Φ (comp α) τ ∘ curve α) u = deriv (curve α) u := fun α u hu =>
    ⟨(hout _ _ hu).self_of_nhds, by
      rw [hv, (hout _ _ hu).fderiv_eq, fderiv_id]
      rfl⟩
  refine ⟨⟨fun α => ((hΦ _).contDiff τ).comp (h.contDiff α),
    fun α u hu => hIcc _ _ (h.mem_Icc α u hu),
    fun α u hu => ((hΦ _).mapsTo τ ⟨h.mem_Ioo α u hu, mem_univ _⟩).1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro α u hu
    rw [hv]
    exact hI _ _ _ ⟨α, u, hu, 1, one_pos, by rw [one_smul]⟩
  · intro α β u hu v hv' hcomp e
    simp only [Function.comp_apply, hcomp] at e
    exact h.injective α β u hu v hv' hcomp (((hΦ _).bijective τ).1 e)
  · intro α u hu
    rcases h.exists_strand α u hu with ⟨a, ha, he, hs⟩ | ⟨a, ha, he, hs⟩
    · obtain ⟨e1, e2⟩ := hend α u (by rw [he]; exact fun hh => lt_irrefl _ hh.1)
      exact .inl ⟨a, ha, e1.trans he, by rwa [e2]⟩
    · obtain ⟨e1, e2⟩ := hend α u (by rw [he]; exact fun hh => lt_irrefl _ hh.2)
      exact .inr ⟨a, ha, e1.trans he, by rwa [e2]⟩
  · intro a
    obtain ⟨α, u, hu, ha, he⟩ := h.exists_inner a
    exact ⟨α, u, hu, ha, (hend α u (by rw [he]; exact fun hh => lt_irrefl _ hh.1)).1.trans he⟩
  · intro a
    obtain ⟨α, u, hu, ha, he⟩ := h.exists_outer a
    exact ⟨α, u, hu, ha, (hend α u (by rw [he]; exact fun hh => lt_irrefl _ hh.2)).1.trans he⟩
  · ext q
    constructor
    · rintro ⟨α, u, hu, c, hc', rfl⟩
      refine ⟨_, ⟨α, u, hu, c, hc', rfl⟩, ?_⟩
      dsimp only
      rw [map_smul, hv]
      rfl
    · rintro ⟨_, ⟨α, u, hu, c, hc', rfl⟩, rfl⟩
      refine ⟨α, u, hu, c, hc', ?_⟩
      dsimp only
      rw [map_smul, hv]
      rfl

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)

/-- The points swept by moving strands. -/
theorem carrier_strands {k : (Fin m → ℕ) × (Fin m → ℕ)} (w : Strand k → ℝ → ℂ) (J : Set ℝ) :
    carrier T (strands k w J) =
      {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ J, x = ρ • (T a.1 (t, w a ρ) : E4)} := by
  ext x
  constructor
  · rintro ⟨i, p, v, ⟨a, ρ, hρ, c, -, e⟩, t, rfl⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨a, t, ρ, hρ, rfl⟩
  · rintro ⟨a, t, ρ, hρ, rfl⟩
    exact ⟨_, _, _, ⟨a, ρ, hρ, 1, one_pos, rfl⟩, t, rfl⟩

/-- The framing of moving strands. -/
theorem normal_strands {k : (Fin m → ℕ) × (Fin m → ℕ)} (w : Strand k → ℝ → ℂ) (J : Set ℝ) :
    normal T (strands k w J) = {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ J,
      x = radialField ρ (T.parallelField (w a ρ) Complex.I a.1 t)} := by
  have key := fun (a : Strand k) (ρ t : ℝ) => shellVector_normal (T := T) a.1 ρ t (w a ρ)
  ext x
  constructor
  · rintro ⟨i, p, v, ⟨a, ρ, hρ, c, -, e⟩, t, rfl⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨a, t, ρ, hρ, key a ρ t⟩
  · rintro ⟨a, t, ρ, hρ, rfl⟩
    exact ⟨_, _, _, ⟨a, ρ, hρ, 1, one_pos, rfl⟩, t, (key a ρ t).symm⟩

/-- **Moving strands have a diagram.** -/
theorem exists_strandDiagram {k l : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (w : Strand k → ℝ → ℂ) (hw : ∀ a, ContDiff ℝ ∞ (w a)) (f : Strand k ≃ Strand l)
    (hf : ∀ a, (f a).1 = a.1 ∧ (f a).direction = a.direction)
    (hw0 : ∀ a, w a r = a.point) (hw1 : ∀ a, w a 1 = (f a).point)
    (hwinj : ∀ a b, ∀ ρ ∈ Icc r 1, a.1 = b.1 → w a ρ = w b ρ → a = b) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T l),
      (∀ q, (E.ball ()).toFun q = r • q) ∧ E.surface.HasShape T (strands k w (Icc r 1)) := by
  have h := isProfile_layers hr.2 w hw f hf hw0 hw1 hwinj (Empty.elim) (fun j : Empty => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun _ j => j.elim) (fun j => j.elim)
    (fun a => .inl ⟨f.symm a, f.apply_symm_apply a⟩)
  obtain ⟨E, hE, hS⟩ := h.exists_diagram T hr
  rw [ofCurves_layers hr.2 (fun j : Empty => j.elim) (fun a => (hw a).differentiable (by simp))
    (fun j => j.elim), iUnion_of_empty, union_empty] at hS
  exact ⟨E, hE, hS⟩

variable {T} in
/-- Constant strands over a centred ball are radial. -/
theorem isRadial_of_hasShape {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (hE : ∀ q, (E.ball ()).toFun q = r • q)
    (hS : E.surface.HasShape T (strands k (constPath k) (Icc r 1))) : E.IsRadial := by
  refine ⟨r, hr.1, hr.2, fun p _ => hE p, ?_, ?_⟩
  · rw [hS.carrier_eq, carrier_strands]
    ext x
    constructor
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      refine ⟨strandCurve T a (a.direction * t), ?_, ρ, hρ, ?_⟩
      · rw [BraidShell.carrier_cable_eq]
        exact ⟨a, _, rfl⟩
      · rcases a.direction_eq with h | h <;> simp [strandCurve, h, constPath]
    · rintro ⟨p, hp, ρ, hρ, rfl⟩
      rw [BraidShell.carrier_cable_eq] at hp
      obtain ⟨a, t, rfl⟩ := hp
      exact ⟨a, a.direction * t, ρ, hρ, rfl⟩
  · rw [hS.normal_eq, normal_strands]
    ext x
    constructor
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
    · rintro ⟨_, ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨a, t, ρ, hρ, rfl⟩

end Shape

variable {R : Type w} [CommRing R] {N : ℕ}

/-- Radial diagrams give the identity. -/
theorem Theory.totalMap_of_isRadial (A : Theory.{v} R N) {K : SphereLink}
    (D : Diagram (fun _ : Unit => K) K) (h : D.IsRadial) : A.totalMap D = LinearMap.id := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of, LinearMap.id_apply]
  exact A.evaluate_radial' D h d x

/-- A cable has radial diagrams over all balls. -/
theorem exists_radial_hasShape {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k),
      (∀ q, (E.ball ()).toFun q = r • q) ∧ E.IsRadial ∧
        E.surface.HasShape T (Shape.strands k (Shape.constPath k) (Icc r 1)) := by
  obtain ⟨E, hE, hS⟩ := Shape.exists_strandDiagram T hr (Shape.constPath k)
    (fun _ => contDiff_const) (Equiv.refl _) (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl)
    fun _ _ _ _ hc h => Strand.point_injective hc h
  exact ⟨E, hE, Shape.isRadial_of_hasShape hr E hE hS, hS⟩

/-- **Constant strands give the identity.** -/
theorem Theory.totalMap_eq_id (A : Theory.{v} R N)
    {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (D : Diagram (fun _ : Unit => cable T k) (cable T k))
    (hb : ∀ x, (D.ball ()).toFun x = r • x)
    (hS : D.surface.HasShape T (Shape.strands k (Shape.constPath k) (Icc r 1))) :
    A.totalMap D = LinearMap.id :=
  A.totalMap_of_isRadial D (Shape.isRadial_of_hasShape hr D hb hS)

end Lasagna

end
