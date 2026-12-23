/-
Squares of strips that are cut into two different triangles.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.EvenPowers
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Laws
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Surfaces

/-!
# The triangles of a square of strips

The square of two families of strips over intervals is cut into two triangles.  The lengths of the
strips over their vertices tell them apart.

## Main results

* `StatementNotions.OpenModuli.exists_triangles`
-/

open CategoryTheory ChainFactorization

noncomputable section

namespace StatementNotions.OpenModuli

namespace Triangles

variable {L : Type} {α : OpenBoundary L} {m n : ℕ} {b : ExtendedSimplex n} {c c' : ℝ}

/-- The incoming and the outgoing collars of the strip over `b` differ by the factor `c`. -/
def HasFactor (S : SurfaceFamily α.1 α.1 n) (b : ExtendedSimplex n) (c : ℝ) : Prop :=
  ∀ k k' z w, S.incoming k b z = S.outgoing k' b w ↔ k = k' ∧ z.1.1 = c • w.1.1

theorem HasFactor.composite {X Y Z : SurfaceFamily α.1 α.1 n} {i j}
    (h : SurfaceFamily.IsComposite X Y Z i j) (hc : 1 ≤ c) (hc' : 1 ≤ c') (hX : HasFactor X b c)
    (hY : HasFactor Y b c') : HasFactor Z b (c * c') := fun k k' z w => by
  rw [h.incoming, h.outgoing, h.eq_iff]
  constructor
  · rintro ⟨m, u, h1, h2⟩
    obtain ⟨rfl, hu⟩ := (hX k m z u).1 h1.symm
    obtain ⟨rfl, hw⟩ := (hY k k' u w).1 h2
    exact ⟨rfl, by rw [hu, hw, smul_smul]⟩
  · rintro ⟨rfl, hz⟩
    have hw : ‖c' • w.1.1‖ = c' * ‖w.1.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hc')]
    have hz' : ‖z.1.1‖ = c * (c' * ‖w.1.1‖) := by
      rw [hz, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    have h1 : 1 < c' * ‖w.1.1‖ := by nlinarith [w.2.1]
    have h8 : c' * ‖w.1.1‖ < 8 := by nlinarith [z.2.2]
    let u : halfAnnulus := ⟨⟨c' • w.1.1, mul_nonneg (zero_le_one.trans hc') w.1.2⟩,
      hw ▸ h1, hw ▸ h8⟩
    exact ⟨k, u, ((hX k k z u).2 ⟨rfl, by rw [hz, mul_smul]⟩).symm, (hY k k u w).2 ⟨rfl, rfl⟩⟩

theorem HasFactor.unique {S : SurfaceFamily α.1 α.1 n} (k : Fin α.1.numOpen) (hc : 1 ≤ c)
    (hc5 : c ≤ 5) (h : HasFactor S b c) (h' : HasFactor S b c') : c = c' := by
  have hv : ‖(!₂[6 / 5, 0] : Plane)‖ = 6 / 5 := by
    rw [EuclideanSpace.norm_eq]
    simpa using Real.sqrt_sq (show (0 : ℝ) ≤ 6 / 5 by norm_num)
  have hcv : ‖c • (!₂[6 / 5, 0] : Plane)‖ = c * (6 / 5) := by
    rw [norm_smul, hv, Real.norm_of_nonneg (by linarith)]
  let w : halfAnnulus := ⟨⟨!₂[6 / 5, 0], by simp; norm_num⟩,
    show 1 < ‖_‖ by rw [hv]; norm_num, show ‖_‖ < 8 by rw [hv]; norm_num⟩
  let z : halfAnnulus := ⟨⟨c • !₂[6 / 5, 0], mul_nonneg (by linarith) w.1.2⟩,
    show 1 < ‖_‖ by rw [hcv]; linarith, show ‖_‖ < 8 by rw [hcv]; linarith⟩
  have e := ((h' k k z w).1 ((h k k z w).2 ⟨rfl, rfl⟩)).2
  exact smul_left_injective ℝ (fun h0 => by rw [h0, norm_zero] at hv; norm_num at hv) e

/-- A vertex of the simplex of dimension `n`. -/
def vertex (n k : ℕ) : ExtendedSimplex n :=
  ExtendedSimplex.map (fun _ : Fin 1 => Fin.ofNat (n + 1) k) ((ExtendedSimplex.chart 0).symm 0)

/-- The strips over the vertices of a triangle have the factors `1`, `5` and `10`. -/
def IsTriangle (X : SurfaceFamily α.1 α.1 n) : Prop :=
  n = 2 ∧ HasFactor X (vertex n 0) 1 ∧ HasFactor X (vertex n 1) 5 ∧ HasFactor X (vertex n 2) 10

theorem IsTriangle.of_isIso {X Y : SurfaceFamily α.1 α.1 n} {φ} (h : SurfaceFamily.IsIso X Y φ) :
    IsTriangle X ↔ IsTriangle Y := by
  have hi : ∀ b, Function.Injective (φ b) := h.isSmoothEmbedding.isEmbeddingFamily.injective
  simp only [IsTriangle, HasFactor, ← h.incoming, ← h.outgoing, (hi _).eq_iff]

theorem not_isTriangle_comap (k : Fin α.1.numOpen) (i : Fin (n + 1))
    (X : SurfaceFamily α.1 α.1 n) : ¬ IsTriangle (X.comap i.predAbove) := by
  rintro ⟨hn, h0, h1, h2⟩
  obtain rfl : n = 1 := by omega
  have key : ∀ k : ℕ, ExtendedSimplex.map i.predAbove (vertex 2 k) = ExtendedSimplex.map
      (fun _ : Fin 1 => i.predAbove (Fin.ofNat 3 k)) ((ExtendedSimplex.chart 0).symm 0) :=
    fun k => (simplexMap_comp _ _ _).symm
  have h : ∀ (k : ℕ) (c : ℝ), HasFactor (X.comap i.predAbove) (vertex 2 k) c →
      HasFactor X (ExtendedSimplex.map (fun _ : Fin 1 => i.predAbove (Fin.ofNat 3 k))
        ((ExtendedSimplex.chart 0).symm 0)) c := fun k c h => key k ▸ h
  have h0 := h 0 1 h0
  have h1 := h 1 5 h1
  have h2 := h 2 10 h2
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  obtain rfl | rfl := hi i
  · exact absurd (HasFactor.unique k le_rfl (by norm_num) h0 h1) (by norm_num)
  · exact absurd (HasFactor.unique k (by norm_num) le_rfl h1 h2) (by norm_num)

open Classical in
theorem exists_functional (k : Fin α.1.numOpen) : ∃ φ : SurfaceChains (det ℚ 0 α α) →ₗ[ℚ] ℚ,
    ∀ {e} (x : TwistedSimplex (det ℚ 0 α α) 2 e), (IsTriangle x.1.toOpen → x.2 ≠ 0 →
      φ (surfaceChain x) ≠ 0) ∧ (¬ IsTriangle x.1.toOpen → φ (surfaceChain x) = 0) := by
  obtain ⟨v, hv, hv0⟩ : ∃ v : ∀ (X : ModuliSimplex α.1 α.1) (e : ℤ),
        (det ℚ 0 α α).1.obj (.op X) e →ₗ[ℚ] ℚ,
      (∀ {X Y : ModuliSimplex α.1 α.1} (f : X ⟶ Y) (e : ℤ) (s : (det ℚ 0 α α).1.obj (.op Y) e),
        v X e ((det ℚ 0 α α).1.map f.op e s) = v Y e s) ∧ ∀ X e s, v X e s = 0 → s = 0 :=
    exists_trivialisation ℚ Even.zero α.1 α.1
  let f : (Σ n e, TwistedSimplex (det ℚ 0 α α) n e) → ℚ := fun x =>
    if IsTriangle x.2.2.1.toOpen then v _ _ x.2.2.2 else 0
  have hf : chainRelations (det ℚ 0 α α) ≤ LinearMap.ker (Finsupp.linearCombination ℚ f) := by
    refine Submodule.span_le.2 ?_
    rintro _ ((⟨n, e, x, y, ⟨g, hg, h⟩, rfl⟩ | ⟨n, e, i, x, rfl⟩) | ⟨n, e, X, s, t, r, rfl⟩)
    · have hi : IsTriangle x.1.toOpen ↔ IsTriangle y.1.toOpen := IsTriangle.of_isIso
        (OpenClosedFamily.isIso_toOpen_iff.2 (ModuliSimplex.isIso_of_eq_id g hg))
      simp [f, ← h, hv, hi]
    · have h : f ⟨n + 1, e, x.comap i.predAbove⟩ = 0 :=
        if_neg (not_isTriangle_comap k i x.1.toOpen)
      simp [h]
    · by_cases h : IsTriangle X.toOpen <;> simp [f, h]
  have hx : ∀ {e} (x : TwistedSimplex (det ℚ 0 α α) 2 e), _ = f ⟨2, e, x⟩ :=
    SurfaceChains.lift_surfaceChain hf
  exact ⟨SurfaceChains.lift f hf, fun x => ⟨fun h h0 h' =>
    h0 (hv0 _ _ _ ((if_pos h).symm.trans ((hx x).symm.trans h'))), fun h =>
      (hx x).trans (if_neg h)⟩⟩

theorem map_const_apply_one (j : Fin 2) (b : ExtendedSimplex 0) :
    (ExtendedSimplex.map (fun _ : Fin 1 => j) b).1 1 = (j : ℝ) := by
  obtain rfl : b = ⟨fun _ => 1, by simp⟩ := Subsingleton.elim _ _
  have hj : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  obtain rfl | rfl := hj j <;>
    simp [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply]

theorem exists_strips (α : OpenBoundary L) (r : ℝ) : ∃ S : SurfaceFamily α.1 α.1 1,
    ∀ (θ : Fin 3 → Fin 2) (k : ℕ),
      HasFactor (S.comap θ) (vertex 2 k) (1 + (r * (θ (Fin.ofNat 3 k) : ℕ)) ^ 2) := by
  obtain ⟨S, hS, -⟩ := SurfaceFamily.exists_flatStrip (BoundaryIso.refl α.1) α.2 (n := 1)
    (q := fun b => r * b.1 1)
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 1)).contMDiff.comp contMDiff_simplexVal)
  refine ⟨S, fun θ k l l' z w => (hS l l' _ z w).trans ?_⟩
  rw [vertex, ← simplexMap_comp]
  rw [show (ExtendedSimplex.map (θ ∘ fun _ : Fin 1 => Fin.ofNat 3 k) _).1 1 = _ from
    map_const_apply_one (θ (Fin.ofNat 3 k)) _]

theorem exists_twistedSimplex (α : OpenBoundary L) (r : ℝ) :
    ∃ (e : ℤ) (x : TwistedSimplex (det ℚ 0 α α) 1 e), x.2 ≠ 0 ∧ ∀ (θ : Fin 3 → Fin 2) (k : ℕ),
      HasFactor (x.comap θ).1.toOpen (vertex 2 k) (1 + (r * (θ (Fin.ofNat 3 k) : ℕ)) ^ 2) := by
  obtain ⟨S, hS⟩ := exists_strips α r
  obtain ⟨s, hs⟩ := TwistedSimplex.exists_ne_zero (α := α) (β := α) ℚ 0 S.toOpenClosed
  exact ⟨_, ⟨_, s⟩, hs, hS⟩

theorem comap_ne_zero {e : ℤ} {x : TwistedSimplex (det ℚ 0 α α) n e} (hx : x.2 ≠ 0)
    (θ : Fin (m + 1) → Fin (n + 1)) : (x.comap θ).2 ≠ 0 := fun h =>
  hx ((bijective_detSystem_map (ModuliSimplex.proj θ x.1) e).1 (h.trans (map_zero _).symm))

end Triangles

open Triangles

/-- Two families of strips over intervals whose composites over the two triangles of their square
are different chains. -/
theorem exists_triangles : ∃ (α : OpenBoundary Unit) (e e' : ℤ) (x : TwistedSimplex (det ℚ 0 α α) 1 e)
    (y : TwistedSimplex (det ℚ 0 α α) 1 e') (z z' : TwistedSimplex (det ℚ 0 α α) 2 (e' + e)),
      (y.comap (Fin.predAbove 1)).IsComposite (x.comap (Fin.predAbove 0)) z ∧
        (y.comap (Fin.predAbove 0)).IsComposite (x.comap (Fin.predAbove 1)) z' ∧
          surfaceChain z ≠ surfaceChain z' := by
  let α : OpenBoundary Unit := ⟨⟨0, 1, fun _ => (), fun _ => ()⟩, rfl⟩
  obtain ⟨e, x, hx, hx'⟩ := exists_twistedSimplex α 2
  obtain ⟨e', y, hy, hy'⟩ := exists_twistedSimplex α 1
  have hc := isCompatible_isComposite (K := ℚ) (d := 0) α α α
  obtain ⟨z, hz⟩ := hc.1 (y.comap (Fin.predAbove (n := 2) 1)) (x.comap (Fin.predAbove (n := 2) 0))
  obtain ⟨z', hz'⟩ := hc.1 (y.comap (Fin.predAbove (n := 2) 0)) (x.comap (Fin.predAbove (n := 2) 1))
  refine ⟨α, e, e', x, y, z, z', hz, hz', fun h => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_functional (α := α) 0
  have hne : z'.2 ≠ 0 := hc.ne_zero hz' (comap_ne_zero hy _) (comap_ne_zero hx _)
  have h1le : ∀ r : ℝ, 1 ≤ 1 + r ^ 2 := fun r => by nlinarith [sq_nonneg r]
  have key : ∀ {θ θ' : Fin 3 → Fin 2} {w}, (y.comap θ').IsComposite (x.comap θ) w →
      ∀ (k : ℕ) (s t : ℕ), (θ (Fin.ofNat 3 k) : ℕ) = s → (θ' (Fin.ofNat 3 k) : ℕ) = t →
        HasFactor w.1.toOpen (vertex 2 k) ((1 + (2 * s) ^ 2) * (1 + (1 * t) ^ 2)) := by
    rintro θ θ' w ⟨i, j, hij, -⟩ k _ _ rfl rfl
    exact HasFactor.composite (OpenClosedFamily.isComposite_toOpen_iff.2 hij)
      (h1le _) (h1le _) (hx' θ k) (hy' θ' k)
  have ht : IsTriangle z'.1.toOpen :=
    ⟨rfl, by convert key hz' 0 0 0 rfl rfl; norm_num, by convert key hz' 1 1 0 rfl rfl; norm_num,
      by convert key hz' 2 1 1 rfl rfl; norm_num⟩
  have ht' : ¬ IsTriangle z.1.toOpen := fun ht => by
    have := HasFactor.unique 0 (by norm_num) (by norm_num) (key hz 1 0 1 rfl rfl) ht.2.2.1
    norm_num at this
  exact (hφ z').1 ht hne ((congrArg φ h).symm.trans ((hφ z).2 ht'))

end StatementNotions.OpenModuli

end
