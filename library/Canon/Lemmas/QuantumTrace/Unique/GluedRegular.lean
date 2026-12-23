/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.GluedChain
import Canon.Lemmas.QuantumTrace.Unique.CollarJunction

/-!
# The chains of a glued arc system are regular curves

The chain of an arc of an arc system glued to a fan
(`Canon/Lemmas/QuantumTrace/Unique/GluedChain.lean`) runs through the glued edge.  In a glued
space of triangles which is triangulated by its own triangles, it is a regular curve: inside
the triangles it is a regular arc of a triangle, and near the glued edge the arc and the arc of
the fan run on collar lines, which form one straight line in the chart around the edge, provided
the arc of the fan is run through at the right speed.

## Main definitions and results

* `Skein.IsChainLength G φ f x g y ends ℓ`: the lengths `ℓ` given to the arcs of the fan along
  the chains match the collars, so that a chain runs through the glued edge at one speed.
* `Skein.exists_isChainLength`: such lengths exist.
* `Skein.mfderivWithin_gluedChain_ne_zero`: the chains are smooth with a nonzero velocity.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A curve of a manifold which is regular at a time within the part of a set of times near
that time is regular there within the whole set. -/
theorem regular_of_inter {H M : Type*} [TopologicalSpace H] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
    {Γ : ℝ → M} {D U : Set ℝ} {s : ℝ} (hU : U ∈ 𝓝 s)
    (h : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ Γ (D ∩ U) s ∧ mfderivWithin 𝓘(ℝ, ℝ) I Γ (D ∩ U) s ≠ 0) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ Γ D s ∧ mfderivWithin 𝓘(ℝ, ℝ) I Γ D s ≠ 0 := by
  refine ⟨(contMDiffWithinAt_inter hU).1 h.1, ?_⟩
  rw [← mfderivWithin_inter hU]
  exact h.2

/-- A curve of the glued space which, at the times of a set `D` near the time `s`, runs in the
face `f` along a regular arc `z` of the plane of barycentric coordinates, reparametrised by an
affine map, is regular at `s` within `D`. -/
theorem mfderivWithin_faceCurve_affine_ne_zero [Fact (SideLeTwo side)] (f : F)
    {z : ℝ → Fin 3 → ℝ} (hz : ∀ i, ContDiff ℝ ∞ fun τ => z τ i)
    (hsum : ∀ τ, z τ 0 + z τ 1 + z τ 2 = 1) (hmem : ∀ τ ∈ Icc (0 : ℝ) 1, z τ ∈ idealTriangle)
    (hd : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ i, deriv (fun s => z s i) τ ≠ 0) {a₀ a₁ : ℝ} (ha : a₁ ≠ 0)
    {D U : Set ℝ} {s : ℝ} (hU : U ∈ 𝓝 s) (hs : s ∈ D) (hu : UniqueDiffWithinAt ℝ D s)
    (hD : ∀ s' ∈ D ∩ U, a₀ + a₁ * s' ∈ Icc (0 : ℝ) 1) {Γ : ℝ → IdealRealization side}
    (hΓ : ∀ s' ∈ D ∩ U, Γ s' = faceCurve side f z (a₀ + a₁ * s')) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ Γ D s ∧ mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) Γ D s ≠ 0 := by
  refine regular_of_inter hU ?_
  have hs' : s ∈ D ∩ U := ⟨hs, mem_of_mem_nhds hU⟩
  have haff : ContDiff ℝ ∞ fun s' : ℝ => a₀ + a₁ * s' :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  obtain ⟨i, hi⟩ := hd _ (hD s hs')
  have hderiv : deriv (fun s' => z (a₀ + a₁ * s') i) s ≠ 0 := by
    have h1 : HasDerivAt (fun τ => z τ i) (deriv (fun τ => z τ i) (a₀ + a₁ * s)) (a₀ + a₁ * s) :=
      ((hz i).differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun s' : ℝ => a₀ + a₁ * s') a₁ s := by
      simpa using ((hasDerivAt_id s).const_mul a₁).const_add a₀
    have h3 := h1.comp s h2
    rw [show (fun s' => z (a₀ + a₁ * s') i) = (fun τ => z τ i) ∘ fun s' : ℝ => a₀ + a₁ * s'
      from rfl, h3.deriv]
    exact mul_ne_zero hi ha
  have hA := mfderivWithin_faceCurve_ne_zero (side := side) f (x := fun s' => z (a₀ + a₁ * s'))
    (D := D ∩ U) (fun i => (hz i).comp haff) (fun s' => hsum _) (fun s' hs' => hmem _ (hD s' hs'))
    hs' (hu.inter hU) ⟨i, hderiv⟩
  have heq : ∀ s' ∈ D ∩ U, Γ s' = faceCurve side f (fun s' => z (a₀ + a₁ * s')) s' := hΓ
  refine ⟨hA.1.congr heq (heq s hs'), ?_⟩
  rw [mfderivWithin_congr heq (heq s hs')]
  exact hA.2

/-- The point over `p` of the side `k` of a face and the point over `1 - p` of the side `l` of
another face are one point of the glued space when the two sides are glued. -/
theorem mkOfPlane_collarPoint_zero_eq {f₁ f₂ : F} {k l : Fin 3} (hne : (f₂, l) ≠ (f₁, k))
    (hside : side f₂ l = side f₁ k) {p : ℝ} (h₁ : collarPoint k p 0 ∈ idealTriangle)
    (h₂ : collarPoint l (1 - p) 0 ∈ idealTriangle) :
    mkOfPlane side f₁ (collarPoint k p 0) = mkOfPlane side f₂ (collarPoint l (1 - p) 0) := by
  rw [mkOfPlane_of_mem f₁ h₁, mkOfPlane_of_mem f₂ h₂]
  refine mk_eq_mk_of_glued ⟨k, l, fun h => hne h.symm, hside.symm, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp

end Surface.IdealRealization

namespace Skein

open Surface Surface.IdealTriangulation Surface.IdealRealization

universe u v t

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] {F F₂ FQ : Type v}
  {E E₂ EQ : Type t} {lam : IdealTriangulation S F E} {lam₂ : IdealTriangulation T F₂ E₂}
  {Fm : Type u} {Em : Type*} {sideQ : Fm → Fin 3 → Em}
  {lamQ : IdealTriangulation (IdealRealization sideQ) FQ EQ} {G : Gluing lam lam₂ lamQ}
  {φ : FQ → Fm} {m n : ℕ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {g : Fin n → F₂}
  {y : Fin n → ℝ → Fin 3 → ℝ} {ends : Fin n → Fin m × Bool} {ℓ : Fin m × Bool → ℝ}

/-- In a glued space of triangles which is triangulated by its own triangles, the image of the
curve of the first piece along a curve `z` of the face `f₀` is the curve of the corresponding
triangle along `z`. -/
theorem map₁_arcCurve (G : Gluing lam lam₂ lamQ)
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x) (f₀ : F)
    {z : ℝ → Fin 3 → ℝ} {τ : ℝ} (h : z τ ∈ idealTriangle) :
    G.map₁ (lam.arcCurve f₀ z τ) = faceCurve sideQ (φ (G.faceMap₁ f₀)) z τ := by
  rw [lam.arcCurve_of_mem f₀ h, G.map₁_faceMap, hstd, faceCurve_of_mem _ h]

/-- In a glued space of triangles which is triangulated by its own triangles, the image of the
curve of the second piece along a curve `z` of the face `f₀` is the curve of the corresponding
triangle along `z`. -/
theorem map₂_arcCurve (G : Gluing lam lam₂ lamQ)
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x) (f₀ : F₂)
    {z : ℝ → Fin 3 → ℝ} {τ : ℝ} (h : z τ ∈ idealTriangle) :
    G.map₂ (lam₂.arcCurve f₀ z τ) = faceCurve sideQ (φ (G.faceMap₂ f₀)) z τ := by
  rw [lam₂.arcCurve_of_mem f₀ h, G.map₂_faceMap, hstd, faceCurve_of_mem _ h]

/-- The lengths `ℓ` given to the arcs of the fan along the chains *match the collars*: the
length is positive at the ends where an arc of the fan starts and `0` at the other ends, and
at the end where the `i`-th arc of the fan starts, the arc of `x` runs on the collar line over
a point `p` of a side of its triangle at a speed `c`, while the arc of the fan starts on the
collar line over the point `1 - p` of the side glued to it, at the speed `c * ℓ (ends i)`: the
chain runs through the glued edge at the speed `c`. -/
structure IsChainLength (G : Gluing lam lam₂ lamQ) (φ : FQ → Fm) (f : Fin m → F)
    (x : Fin m → ℝ → Fin 3 → ℝ) (g : Fin n → F₂) (y : Fin n → ℝ → Fin 3 → ℝ)
    (ends : Fin n → Fin m × Bool) (ℓ : Fin m × Bool → ℝ) : Prop where
  pos : ∀ i, 0 < ℓ (ends i)
  eq_zero : ∀ p, p ∉ range ends → ℓ p = 0
  collar : ∀ i, ∃ (k l : Fin 3) (p c δ : ℝ), 0 < c ∧ 0 < δ ∧
    (φ (G.faceMap₂ (g i)), l) ≠ (φ (G.faceMap₁ (f (ends i).1)), k) ∧
    sideQ (φ (G.faceMap₂ (g i))) l = sideQ (φ (G.faceMap₁ (f (ends i).1))) k ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam (ends i).2| ≤ δ →
      x (ends i).1 τ = collarPoint k p (c * |τ - endParam (ends i).2|)) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ δ → y i τ = collarPoint l (1 - p) (c * ℓ (ends i) * τ)

/-- The lengths of the arcs of the fan along the chains are not negative. -/
theorem IsChainLength.nonneg (hℓ : IsChainLength G φ f x g y ends ℓ) (p : Fin m × Bool) :
    0 ≤ ℓ p := by
  by_cases hp : p ∈ range ends
  · obtain ⟨i, rfl⟩ := hp
    exact (hℓ.pos i).le
  · exact (hℓ.eq_zero p hp).ge

/-- The chain of an arc at a parameter of the arc, in the glued space of triangles. -/
theorem gluedChain_eq_faceCurve_of_mem
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x)
    (hx : IsArcSystem lam f x) (j : Fin m) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    gluedChain G f x g y ends ℓ j τ = faceCurve sideQ (φ (G.faceMap₁ (f j))) (x j) τ := by
  rw [gluedChain_of_mem j hτ, map₁_arcCurve G hstd _ ((hx.isFaceArc j).mem τ hτ)]

/-- The chain of an arc beyond an end where an arc of the fan starts, in the glued space of
triangles. -/
theorem gluedChain_beyondParam_eq_faceCurve
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x)
    (hy : IsArcSystem lam₂ g y) (hends : Function.Injective ends) {i : Fin n} {j : Fin m}
    {b : Bool} (hi : ends i = (j, b)) {d : ℝ} (hd : 0 < d) (hd' : d ≤ ℓ (j, b)) :
    gluedChain G f x g y ends ℓ j (beyondParam b d) =
      faceCurve sideQ (φ (G.faceMap₂ (g i))) (y i) (d / ℓ (j, b)) := by
  rw [gluedChain_beyondParam hends hi hd, map₂_arcCurve G hstd _
    ((hy.isFaceArc i).mem _ ⟨div_nonneg hd.le (hd.le.trans hd'),
      (div_le_one (hd.trans_le hd')).2 hd'⟩)]

/-- Near an end, at a parameter of the arc, the chain of an arc runs on the collar line of its
triangle. -/
theorem gluedChain_eq_mkOfPlane_of_collar
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x)
    (hx : IsArcSystem lam f x) {j : Fin m} {b : Bool} {k : Fin 3} {p c δ : ℝ}
    (hxc : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      x j τ = collarPoint k p (c * |τ - endParam b|))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτδ : |τ - endParam b| ≤ δ) :
    collarPoint k p (c * |τ - endParam b|) ∈ idealTriangle ∧
      gluedChain G f x g y ends ℓ j τ =
        mkOfPlane sideQ (φ (G.faceMap₁ (f j))) (collarPoint k p (c * |τ - endParam b|)) := by
  rw [← hxc τ hτ hτδ]
  exact ⟨(hx.isFaceArc j).mem τ hτ, gluedChain_eq_faceCurve_of_mem hstd hx j hτ⟩

/-- Beyond an end where an arc of the fan starts, and near that end, the chain of an arc runs
on the collar line of the glued side of the triangle of the arc of the fan. -/
theorem gluedChain_beyondParam_eq_mkOfPlane_of_collar
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x)
    (hx : IsArcSystem lam f x) (hy : IsArcSystem lam₂ g y) (hends : Function.Injective ends)
    {i : Fin n} {j : Fin m} {b : Bool} (hi : ends i = (j, b)) {k l : Fin 3} {p c δ : ℝ}
    (hpos : 0 < ℓ (j, b)) (hδ : 0 < δ)
    (hne : (φ (G.faceMap₂ (g i)), l) ≠ (φ (G.faceMap₁ (f j)), k))
    (hside : sideQ (φ (G.faceMap₂ (g i))) l = sideQ (φ (G.faceMap₁ (f j))) k)
    (hxc : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      x j τ = collarPoint k p (c * |τ - endParam b|))
    (hyc : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ δ → y i τ = collarPoint l (1 - p) (c * ℓ (j, b) * τ))
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ ℓ (j, b)) (hdδ : d ≤ δ * ℓ (j, b)) :
    collarPoint l (1 - p) (c * d) ∈ idealTriangle ∧
      gluedChain G f x g y ends ℓ j (beyondParam b d) =
        mkOfPlane sideQ (φ (G.faceMap₂ (g i))) (collarPoint l (1 - p) (c * d)) := by
  have hτ : d / ℓ (j, b) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hd hpos.le, (div_le_one hpos).2 hd'⟩
  have hτδ : d / ℓ (j, b) ≤ δ := (div_le_iff₀ hpos).2 hdδ
  have hy' : y i (d / ℓ (j, b)) = collarPoint l (1 - p) (c * d) := by
    rw [hyc _ hτ hτδ]
    congr 1
    field_simp
  have hmem : collarPoint l (1 - p) (c * d) ∈ idealTriangle :=
    hy' ▸ (hy.isFaceArc i).mem _ hτ
  refine ⟨hmem, ?_⟩
  rcases hd.eq_or_lt with rfl | hd0
  · have hend : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
    obtain ⟨h1, h2⟩ := gluedChain_eq_mkOfPlane_of_collar (G := G) (g := g) (y := y)
      (ends := ends) (ℓ := ℓ) hstd hx hxc hend (by simpa using hδ.le)
    rw [beyondParam_zero, h2]
    simp only [sub_self, abs_zero, mul_zero] at h1 ⊢
    exact mkOfPlane_collarPoint_zero_eq hne hside h1 (by simpa using hmem)
  · rw [gluedChain_beyondParam_eq_faceCurve hstd hy hends hi hd0 hd', ← hy']
    rfl

/-- **The chains are regular curves.**  In a glued space of triangles which is triangulated by
its own triangles, the chain of an arc of `x`, parametrised over `[0, 1]`, is smooth with a
nonzero velocity, when the lengths of the arcs of the fan match the collars: inside the
triangles the chain is a regular arc of a triangle, and through the glued edge it is a straight
line of the chart around the edge. -/
theorem mfderivWithin_gluedChain_ne_zero [Fact (SideLeTwo sideQ)]
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x)
    (hx : IsArcSystem lam f x) (hy : IsArcSystem lam₂ g y) (hends : Function.Injective ends)
    (hℓ : IsChainLength G φ f x g y ends ℓ) (j : Fin m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞
        (fun s => gluedChain G f x g y ends ℓ j (chainParam ℓ j s)) (Icc 0 1) s ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (fun s => gluedChain G f x g y ends ℓ j (chainParam ℓ j s)) (Icc 0 1) s ≠ 0 := by
  have hnn := hℓ.nonneg
  have h0 := hnn (j, false)
  have h1 := hnn (j, true)
  have hL : 0 < ℓ (j, false) + 1 + ℓ (j, true) := by linarith
  have hcp : ∀ s', chainParam ℓ j s' =
      -ℓ (j, false) + (ℓ (j, false) + 1 + ℓ (j, true)) * s' := fun _ => rfl
  have hcont : Continuous (chainParam ℓ j) := by
    unfold chainParam
    fun_prop
  have hu := uniqueDiffOn_Icc_zero_one s hs
  have hdom : ∀ s' ∈ Icc (0 : ℝ) 1, chainParam ℓ j s' ∈ chainDom ℓ j := fun s' hs' =>
    chainParam_mem hnn j hs'
  by_cases hglue : ∃ b, (j, b) ∈ range ends ∧ chainParam ℓ j s = endParam b
  · -- at an end of the arc where an arc of the fan starts: the junction
    obtain ⟨b, ⟨i, hi⟩, hb⟩ := hglue
    obtain ⟨k, l, p, c, δ, hc, hδ, hne, hside, hxc, hyc⟩ := hℓ.collar i
    have hpos := hℓ.pos i
    rw [hi] at hne hside hxc hyc hpos
    have hshift : ∀ s', chainParam ℓ j s' =
        endParam b + (ℓ (j, false) + 1 + ℓ (j, true)) * (s' - s) := by
      intro s'
      rw [← hb, hcp, hcp]
      ring
    generalize ℓ (j, false) + 1 + ℓ (j, true) = L at hL hshift
    obtain ⟨ε, hεpos, hεδ, hε1, hεℓ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε ≤ 1 ∧ ε ≤ δ * ℓ (j, b) :=
      ⟨min (min δ 1) (δ * ℓ (j, b)), lt_min (lt_min hδ one_pos) (mul_pos hδ hpos),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        min_le_right _ _⟩
    have hU : {s' : ℝ | |L * (s' - s)| < ε} ∈ 𝓝 s := by
      have hc' : Continuous fun s' : ℝ => |L * (s' - s)| := by fun_prop
      exact hc'.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hεpos))
    refine regular_of_inter hU ?_
    have hsD : s ∈ Icc (0 : ℝ) 1 ∩ {s' : ℝ | |L * (s' - s)| < ε} := ⟨hs, mem_of_mem_nhds hU⟩
    have huD := hu.inter hU
    have hv : 0 < c * L := mul_pos hc hL
    have hdist : ∀ s' ∈ Icc (0 : ℝ) 1 ∩ {s' : ℝ | |L * (s' - s)| < ε}, L * |s' - s| < ε := by
      intro s' hs'
      rw [← abs_of_pos hL, ← abs_mul]
      exact hs'.2
    -- on the side of the arc the chain runs on the collar line of the arc
    have hX : ∀ s' ∈ Icc (0 : ℝ) 1 ∩ {s' : ℝ | |L * (s' - s)| < ε},
        chainParam ℓ j s' ∈ Icc (0 : ℝ) 1 →
        collarPoint k p (c * L * |s' - s|) ∈ idealTriangle ∧
          gluedChain G f x g y ends ℓ j (chainParam ℓ j s') =
            mkOfPlane sideQ (φ (G.faceMap₁ (f j))) (collarPoint k p (c * L * |s' - s|)) := by
      intro s' hs' hmem
      have habs : |chainParam ℓ j s' - endParam b| = L * |s' - s| := by
        rw [hshift, add_sub_cancel_left, abs_mul, abs_of_pos hL]
      have h3 := gluedChain_eq_mkOfPlane_of_collar (G := G) (g := g) (y := y) (ends := ends)
        (ℓ := ℓ) hstd hx hxc hmem (by rw [habs]; exact ((hdist s' hs').le).trans hεδ)
      rwa [habs, ← mul_assoc] at h3
    -- on the side of the fan it runs on the collar line of the arc of the fan
    have hY : ∀ s' ∈ Icc (0 : ℝ) 1 ∩ {s' : ℝ | |L * (s' - s)| < ε},
        chainParam ℓ j s' = beyondParam b (L * |s' - s|) →
        collarPoint l (1 - p) (c * L * |s' - s|) ∈ idealTriangle ∧
          gluedChain G f x g y ends ℓ j (chainParam ℓ j s') =
            mkOfPlane sideQ (φ (G.faceMap₂ (g i))) (collarPoint l (1 - p) (c * L * |s' - s|)) := by
      intro s' hs' hbeyond
      have hd0 : 0 ≤ L * |s' - s| := mul_nonneg hL.le (abs_nonneg _)
      have hdℓ : L * |s' - s| ≤ ℓ (j, b) := by
        have h4 := hdom s' hs'.1
        rw [hbeyond] at h4
        cases b
        · have := h4.1
          simp only [beyondParam_false] at this
          linarith
        · have := h4.2
          simp only [beyondParam_true] at this
          linarith
      have h3 := gluedChain_beyondParam_eq_mkOfPlane_of_collar hstd hx hy hends hi hpos hδ hne
        hside hxc hyc hd0 hdℓ ((hdist s' hs').le.trans hεℓ)
      rw [hbeyond]
      rwa [← mul_assoc] at h3
    cases b
    · -- the start of the arc: the arc of the fan comes first
      have hend : endParam false = 0 := rfl
      have hfan : ∀ s' ∈ Icc (0 : ℝ) 1 ∩ {s' : ℝ | |L * (s' - s)| < ε}, s' ≤ s →
          |s' - s| = s - s' ∧ chainParam ℓ j s' = beyondParam false (L * |s' - s|) := by
        intro s' _ hle
        have h5 : |s' - s| = s - s' := by
          rw [abs_of_nonpos (by linarith)]
          ring
        refine ⟨h5, ?_⟩
        rw [hshift, hend, h5, beyondParam_false]
        ring
      have harc : ∀ s' ∈ Icc (0 : ℝ) 1 ∩ {s' : ℝ | |L * (s' - s)| < ε}, s ≤ s' →
          |s' - s| = s' - s ∧ chainParam ℓ j s' ∈ Icc (0 : ℝ) 1 := by
        intro s' hs' hle
        have h5 : |s' - s| = s' - s := abs_of_nonneg (by linarith)
        refine ⟨h5, ?_⟩
        have h6 := hdist s' hs'
        rw [h5] at h6
        rw [hshift, hend, zero_add]
        exact ⟨mul_nonneg hL.le (by linarith), by linarith⟩
      refine mfderivWithin_collarJunction_ne_zero (f₁ := φ (G.faceMap₂ (g i)))
        (f₂ := φ (G.faceMap₁ (f j))) (k := l) (l := k) (p := 1 - p) (v := c * L) (t₁ := s)
        hne.symm hside.symm hv hsD huD ?_ ?_ ?_
      · intro s' hs' hle
        obtain ⟨h5, h6⟩ := hfan s' hs' hle
        have h7 := (hY s' hs' h6).1
        rwa [h5] at h7
      · intro s' hs' hle
        obtain ⟨h5, h6⟩ := hfan s' hs' hle
        have h7 := (hY s' hs' h6).2
        rwa [h5] at h7
      · intro s' hs' hle
        obtain ⟨h5, h6⟩ := harc s' hs' hle
        have h7 := (hX s' hs' h6).2
        rw [h5] at h7
        rwa [sub_sub_cancel]
    · -- the end of the arc: the arc comes first
      have hend : endParam true = 1 := rfl
      have harc : ∀ s' ∈ Icc (0 : ℝ) 1 ∩ {s' : ℝ | |L * (s' - s)| < ε}, s' ≤ s →
          |s' - s| = s - s' ∧ chainParam ℓ j s' ∈ Icc (0 : ℝ) 1 := by
        intro s' hs' hle
        have h5 : |s' - s| = s - s' := by
          rw [abs_of_nonpos (by linarith)]
          ring
        refine ⟨h5, ?_⟩
        have h6 := hdist s' hs'
        rw [h5] at h6
        rw [hshift, hend]
        have h8 : 0 ≤ L * (s - s') := mul_nonneg hL.le (by linarith)
        constructor <;> nlinarith
      have hfan : ∀ s' ∈ Icc (0 : ℝ) 1 ∩ {s' : ℝ | |L * (s' - s)| < ε}, s ≤ s' →
          |s' - s| = s' - s ∧ chainParam ℓ j s' = beyondParam true (L * |s' - s|) := by
        intro s' _ hle
        have h5 : |s' - s| = s' - s := abs_of_nonneg (by linarith)
        refine ⟨h5, ?_⟩
        rw [hshift, hend, h5, beyondParam_true]
      refine mfderivWithin_collarJunction_ne_zero (f₁ := φ (G.faceMap₁ (f j)))
        (f₂ := φ (G.faceMap₂ (g i))) (k := k) (l := l) (p := p) (v := c * L) (t₁ := s)
        hne hside hv hsD huD ?_ ?_ ?_
      · intro s' hs' hle
        obtain ⟨h5, h6⟩ := harc s' hs' hle
        have h7 := (hX s' hs' h6).1
        rwa [h5] at h7
      · intro s' hs' hle
        obtain ⟨h5, h6⟩ := harc s' hs' hle
        have h7 := (hX s' hs' h6).2
        rwa [h5] at h7
      · intro s' hs' hle
        obtain ⟨h5, h6⟩ := hfan s' hs' hle
        have h7 := (hY s' hs' h6).2
        rwa [h5] at h7
  · by_cases hin : chainParam ℓ j s ∈ Icc (0 : ℝ) 1
    · -- at a parameter of the arc
      have hlow : ∀ᶠ s' in 𝓝 s, 0 ≤ s' → 0 ≤ chainParam ℓ j s' := by
        by_cases hg : (j, false) ∈ range ends
        · have hpos : 0 < chainParam ℓ j s :=
            lt_of_le_of_ne hin.1 fun h => hglue ⟨false, hg, h.symm⟩
          filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hpos)] with s' hs' _
          exact hs'.le
        · refine Filter.Eventually.of_forall fun s' hs' => ?_
          rw [hcp, hℓ.eq_zero _ hg]
          nlinarith
      have hup : ∀ᶠ s' in 𝓝 s, s' ≤ 1 → chainParam ℓ j s' ≤ 1 := by
        by_cases hg : (j, true) ∈ range ends
        · have hlt : chainParam ℓ j s < 1 :=
            lt_of_le_of_ne hin.2 fun h => hglue ⟨true, hg, h⟩
          filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlt)] with s' hs' _
          exact hs'.le
        · refine Filter.Eventually.of_forall fun s' hs' => ?_
          rw [hcp, hℓ.eq_zero _ hg]
          nlinarith
      have hj := hx.isFaceArc j
      exact mfderivWithin_faceCurve_affine_ne_zero (φ (G.faceMap₁ (f j))) hj.contDiff hj.sum_eq
        hj.mem hj.deriv_ne hL.ne' (hlow.and hup) hs hu
        (fun s' hs' => ⟨hs'.2.1 hs'.1.1, hs'.2.2 hs'.1.2⟩)
        (fun s' hs' => gluedChain_eq_faceCurve_of_mem hstd hx j
          ⟨hs'.2.1 hs'.1.1, hs'.2.2 hs'.1.2⟩)
    · -- beyond an end of the arc, on an arc of the fan
      obtain ⟨b, d, hd, hbd⟩ := exists_beyondParam_of_notMem hin
      have hsdom := hdom s hs
      have hdle : d ≤ ℓ (j, b) := by
        rw [hbd] at hsdom
        cases b
        · have := hsdom.1
          simp only [beyondParam_false] at this
          linarith
        · have := hsdom.2
          simp only [beyondParam_true] at this
          linarith
      have hpos : 0 < ℓ (j, b) := hd.trans_le hdle
      have hg : (j, b) ∈ range ends := by
        by_contra hg
        rw [hℓ.eq_zero _ hg] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨i, hi⟩ := hg
      have hi' := hy.isFaceArc i
      cases b
      · have hU : {s' : ℝ | chainParam ℓ j s' < 0} ∈ 𝓝 s := by
          refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
          rw [hbd, beyondParam_false]
          linarith
        have key : ∀ s' ∈ Icc (0 : ℝ) 1 ∩ {s' : ℝ | chainParam ℓ j s' < 0},
            1 + -(ℓ (j, false) + 1 + ℓ (j, true)) / ℓ (j, false) * s' ∈ Icc (0 : ℝ) 1 ∧
              gluedChain G f x g y ends ℓ j (chainParam ℓ j s') =
                faceCurve sideQ (φ (G.faceMap₂ (g i))) (y i)
                  (1 + -(ℓ (j, false) + 1 + ℓ (j, true)) / ℓ (j, false) * s') := by
          intro s' hs'
          have hd1 : 0 < -chainParam ℓ j s' := by linarith [hs'.2.out]
          have hd2 : -chainParam ℓ j s' ≤ ℓ (j, false) := by linarith [(hdom s' hs'.1).1]
          have heq : -chainParam ℓ j s' / ℓ (j, false) =
              1 + -(ℓ (j, false) + 1 + ℓ (j, true)) / ℓ (j, false) * s' := by
            rw [hcp]
            field_simp
            ring
          have h3 := gluedChain_beyondParam_eq_faceCurve (G := G) (f := f) (x := x) hstd hy hends
            hi hd1 hd2
          rw [beyondParam_false, neg_neg, heq] at h3
          refine ⟨?_, h3⟩
          rw [← heq]
          exact ⟨div_nonneg hd1.le hpos.le, (div_le_one hpos).2 hd2⟩
        exact mfderivWithin_faceCurve_affine_ne_zero (φ (G.faceMap₂ (g i))) hi'.contDiff
          hi'.sum_eq hi'.mem hi'.deriv_ne (div_ne_zero (neg_ne_zero.2 hL.ne') hpos.ne') hU hs hu
          (fun s' hs' => (key s' hs').1) (fun s' hs' => (key s' hs').2)
      · have hU : {s' : ℝ | 1 < chainParam ℓ j s'} ∈ 𝓝 s := by
          refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
          rw [hbd, beyondParam_true]
          linarith
        have key : ∀ s' ∈ Icc (0 : ℝ) 1 ∩ {s' : ℝ | 1 < chainParam ℓ j s'},
            (-ℓ (j, false) - 1) / ℓ (j, true) +
                (ℓ (j, false) + 1 + ℓ (j, true)) / ℓ (j, true) * s' ∈ Icc (0 : ℝ) 1 ∧
              gluedChain G f x g y ends ℓ j (chainParam ℓ j s') =
                faceCurve sideQ (φ (G.faceMap₂ (g i))) (y i)
                  ((-ℓ (j, false) - 1) / ℓ (j, true) +
                    (ℓ (j, false) + 1 + ℓ (j, true)) / ℓ (j, true) * s') := by
          intro s' hs'
          have hd1 : 0 < chainParam ℓ j s' - 1 := by linarith [hs'.2.out]
          have hd2 : chainParam ℓ j s' - 1 ≤ ℓ (j, true) := by linarith [(hdom s' hs'.1).2]
          have heq : (chainParam ℓ j s' - 1) / ℓ (j, true) =
              (-ℓ (j, false) - 1) / ℓ (j, true) +
                (ℓ (j, false) + 1 + ℓ (j, true)) / ℓ (j, true) * s' := by
            rw [hcp]
            field_simp
            ring
          have h3 := gluedChain_beyondParam_eq_faceCurve (G := G) (f := f) (x := x) hstd hy hends
            hi hd1 hd2
          rw [beyondParam_true, add_sub_cancel, heq] at h3
          refine ⟨?_, h3⟩
          rw [← heq]
          exact ⟨div_nonneg hd1.le hpos.le, (div_le_one hpos).2 hd2⟩
        exact mfderivWithin_faceCurve_affine_ne_zero (φ (G.faceMap₂ (g i))) hi'.contDiff
          hi'.sum_eq hi'.mem hi'.deriv_ne (div_ne_zero hL.ne' hpos.ne') hU hs hu
          (fun s' hs' => (key s' hs').1) (fun s' hs' => (key s' hs').2)

/-- **Lengths that match the collars exist.**  In a glued space of triangles which is
triangulated by its own triangles, if every arc of the fan starts at the end `ends i` of the arc
system `x`, then the arcs of the fan can be given lengths that match the collars: the ratio of
the speeds of the two arcs on their collar lines at the glued edge. -/
theorem exists_isChainLength [hs : Fact (SideLeTwo sideQ)] (hφ : Function.Injective φ)
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x)
    (hx : IsArcSystem lam f x) (hy : IsArcSystem lam₂ g y) (hends : Function.Injective ends)
    (hjoin : ∀ i, G.map₁ (lam.arcCurve (f (ends i).1) (x (ends i).1) (endParam (ends i).2)) =
      G.map₂ (lam₂.arcCurve (g i) (y i) 0)) :
    ∃ ℓ : Fin m × Bool → ℝ, IsChainLength G φ f x g y ends ℓ := by
  have key : ∀ i, ∃ (k l : Fin 3) (p c c' δ : ℝ), 0 < c ∧ 0 < c' ∧ 0 < δ ∧
      (φ (G.faceMap₂ (g i)), l) ≠ (φ (G.faceMap₁ (f (ends i).1)), k) ∧
      sideQ (φ (G.faceMap₂ (g i))) l = sideQ (φ (G.faceMap₁ (f (ends i).1))) k ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam (ends i).2| ≤ δ →
        x (ends i).1 τ = collarPoint k p (c * |τ - endParam (ends i).2|)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ δ → y i τ = collarPoint l (1 - p) (c' * τ) := by
    intro i
    obtain ⟨k, p, c, δ, hc, hδ, hxc⟩ := hx.collar (ends i).1 (ends i).2
    obtain ⟨l, p', c', δ', hc', hδ', hyc⟩ := hy.collar i false
    have hend : endParam (ends i).2 ∈ Icc (0 : ℝ) 1 := by cases (ends i).2 <;> simp [endParam]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hxe : x (ends i).1 (endParam (ends i).2) = collarPoint k p 0 := by
      rw [hxc _ hend (by simpa using hδ.le)]
      simp
    have hye : y i 0 = collarPoint l p' 0 := by
      rw [hyc 0 h0 (by simpa [endParam] using hδ'.le)]
      simp [endParam]
    have hxm := (hx.isFaceArc (ends i).1).mem _ hend
    have hym := (hy.isFaceArc i).mem 0 h0
    have hj := hjoin i
    rw [map₁_arcCurve G hstd _ hxm, map₂_arcCurve G hstd _ hym, faceCurve_of_mem _ hxm,
      faceCurve_of_mem _ hym, mk_eq_mk_iff hs.out] at hj
    rcases hj with ⟨hf, -⟩ | ⟨k', l', hne, hside, hxk, hyl, h1, -⟩
    · exact absurd (hφ hf) (G.faceMap₁_ne_faceMap₂ _ _)
    · change x (ends i).1 (endParam (ends i).2) (k' + 2) = 0 at hxk
      change y i 0 (l' + 2) = 0 at hyl
      change y i 0 l' = x (ends i).1 (endParam (ends i).2) (k' + 1) at h1
      obtain rfl : k' = k := side_unique hxm hxk (by rw [hxe]; simp)
      obtain rfl : l' = l := side_unique hym hyl (by rw [hye]; simp)
      have hp : p' = 1 - p := by
        rw [hxe, hye] at h1
        simp only [collarPoint_self, collarPoint_add_one] at h1
        linarith
      subst hp
      refine ⟨k', l', p, c, c', min δ δ', hc, hc', lt_min hδ hδ', fun h => hne h.symm,
        hside.symm, fun τ hτ hτδ => hxc τ hτ (hτδ.trans (min_le_left _ _)), fun τ hτ hτδ => ?_⟩
      have h2 : |τ - endParam false| = τ := by
        simp only [endParam, cond_false, sub_zero]
        exact abs_of_nonneg hτ.1
      rw [hyc τ hτ (by rw [h2]; exact hτδ.trans (min_le_right _ _)), h2]
  choose k l p c c' δ hc hc' hδ hne hside hxc hyc using key
  have hℓ : ∀ i, (match fanAt ends (ends i) with
      | some i' => c' i' / c i'
      | none => 0) = c' i / c i := fun i => by rw [fanAt_ends hends i]
  refine ⟨fun q => match fanAt ends q with
    | some i => c' i / c i
    | none => 0, fun i => ?_, fun q hq => ?_, fun i => ?_⟩
  · rw [hℓ i]
    exact div_pos (hc' i) (hc i)
  · change (match fanAt ends q with
      | some i => c' i / c i
      | none => 0) = 0
    rw [fanAt_eq_none_iff.2 hq]
  · refine ⟨k i, l i, p i, c i, δ i, hc i, hδ i, hne i, hside i, hxc i, fun τ hτ hτδ => ?_⟩
    rw [hyc i τ hτ hτδ]
    change _ = collarPoint (l i) (1 - p i) (c i * (match fanAt ends (ends i) with
      | some i' => c' i' / c i'
      | none => 0) * τ)
    rw [hℓ i]
    congr 1
    have := (hc i).ne'
    field_simp

end Skein
