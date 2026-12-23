/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.FanReduction

/-!
# The relabelling defect and a cap

Let `lam` and `lam'` be two smooth ideal triangulations of an oriented surface `S`, the faces,
sides and edges of the second being those of the first re-indexed.  Glue a triangle along its
side `0` to a boundary edge of `S`, a second triangle along its side `0` to another boundary
edge, and the sides `1` of the two triangles to each other.  A tangle of `S` with an end over
each of the two edges is continued by a fan in each triangle, and the two arcs that leave the
fans through the sides `1` are joined: the tangle so obtained has one arc fewer.  By the State
Sum Property, applied three times, the relabelling defect of this tangle is expressed through
the defects of the given tangle with all states at its ends over the two edges, and the values
of the traces of the two triangles on the two fans separate these states.  So the relabelling
defect of a tangle of `S` vanishes as soon as the defect vanishes at all tangles of the capped
surface with one arc fewer.

## Main statements

* `Surface.IdealTriangulation.Gluing.map₁_mem_edgeSet`, `…map₂_mem_edgeSet`: the maps of a
  gluing carry every edge into the edge that it becomes.
* `Skein.IsQuantumTrace.relabelDefect_eq_zero_of_cap`: the cap reduction.
-/

open scoped Manifold ContDiff TensorProduct
open Set MulOpposite Function

noncomputable section

universe u v t

namespace Surface.IdealTriangulation

open Skein

section Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type t} {T₁ : IdealTriangulation S₁ F₁ E₁}
  {T₂ : IdealTriangulation S₂ F₂ E₂} {T : IdealTriangulation S F E}

/-- The first map of a gluing carries every edge into the edge that it becomes. -/
theorem Gluing.map₁_mem_edgeSet (G : Gluing T₁ T₂ T) {e : E₁} {x : S₁} (hx : x ∈ T₁.edgeSet e) :
    G.map₁ x ∈ T.edgeSet (G.edgeMap₁ e) := by
  obtain ⟨f, k, y, rfl, hy, rfl⟩ := hx
  rw [G.map₁_faceMap, ← G.side_faceMap₁]
  exact T.faceMap_mem_edgeSet hy

/-- The second map of a gluing carries every edge into the edge that it becomes. -/
theorem Gluing.map₂_mem_edgeSet (G : Gluing T₁ T₂ T) {e : E₂} {x : S₂} (hx : x ∈ T₂.edgeSet e) :
    G.map₂ x ∈ T.edgeSet (G.edgeMap₂ e) := by
  obtain ⟨f, k, y, rfl, hy, rfl⟩ := hx
  rw [G.map₂_faceMap, ← G.side_faceMap₂]
  exact T.faceMap_mem_edgeSet hy

/-- **The edges of the ends of a tangle with a fan.**  In the situation of
`Surface.IdealTriangulation.Gluing.exists_isTangleParam_fan`, if the end `p` of the tangle
`a` lies over the edge `ε p`, then every end of the glued tangle `a'` lies over the edge
that `ε p` becomes, for an end which comes from the end `p` of `a`, over the side `1` of the
triangle for the end `i₀` of the fan, and over its side `2` for the other ends of the fan. -/
theorem Gluing.fan_end_mem_edgeSet (G : Gluing T₁ T₂ T) (f₂ : F₂) {m m' N : ℕ}
    {a : Fin m → ℝ × ℝ → S₁ × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    {f : Fin m' × Bool → (Fin m × Bool) ⊕ Fin N} {i₀ : Fin N} {q hstar : ℝ}
    {ε : Fin m × Bool → E₁} (hε : ∀ p, (a p.1 (endParam p.2, 0)).1 ∈ T₁.edgeSet (ε p))
    (he₁ : ∀ e' p, f e' = Sum.inl p → a' e'.1 (endParam e'.2, 0) =
      (G.map₁ (a p.1 (endParam p.2, 0)).1, (a p.1 (endParam p.2, 0)).2))
    (he₂ : ∀ e', f e' = Sum.inr i₀ → ∃ x, T₂.IsSidePoint f₂ 1 q x ∧
      a' e'.1 (endParam e'.2, 0) = (G.map₂ x, hstar))
    (he₃ : ∀ e' i, f e' = Sum.inr i → i ≠ i₀ →
      (a' e'.1 (endParam e'.2, 0)).1 ∈ T.edgeSet (G.edgeMap₂ (T₂.side f₂ 2)))
    (e' : Fin m' × Bool) :
    (a' e'.1 (endParam e'.2, 0)).1 ∈ T.edgeSet (Sum.elim (fun p => G.edgeMap₁ (ε p))
      (fun i => if i = i₀ then G.edgeMap₂ (T₂.side f₂ 1) else G.edgeMap₂ (T₂.side f₂ 2))
      (f e')) := by
  rcases hfe : f e' with p | i
  · rw [he₁ e' p hfe]
    exact G.map₁_mem_edgeSet (hε p)
  · by_cases hii : i = i₀
    · subst hii
      obtain ⟨x, hx, hxe⟩ := he₂ e' hfe
      rw [hxe, Sum.elim_inr, if_pos rfl]
      exact G.map₂_mem_edgeSet hx.mem_edgeSet
    · rw [Sum.elim_inr, if_neg hii]
      exact he₃ e' i hfe hii

end Gluing

end Surface.IdealTriangulation

namespace Skein

/-- The ends of `m` arcs with a given property can be listed without repetition. -/
theorem exists_injective_range_eq {m : ℕ} (P : Fin m × Bool → Prop) :
    ∃ (N : ℕ) (ends : Fin N → Fin m × Bool), Injective ends ∧ ∀ q, P q ↔ q ∈ range ends := by
  classical
  refine ⟨Fintype.card {p // P p}, fun i => ((Fintype.equivFin {p // P p}).symm i).1,
    Subtype.val_injective.comp (Fintype.equivFin _).symm.injective, fun q => ⟨fun hq => ?_, ?_⟩⟩
  · exact ⟨Fintype.equivFin {p // P p} ⟨q, hq⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ((Fintype.equivFin {p // P p}).symm i).2

/-- A state restated at one end. -/
theorem restate_const {m : ℕ} (σ : Fin m → Bool → ℤˣ) (p₀ : Fin m × Bool) (t : Fin 1 → ℤˣ)
    (j : Fin m) (b : Bool) :
    restate σ (fun _ : Fin 1 => p₀) t j b = if (j, b) = p₀ then t 0 else σ j b := by
  by_cases h : (j, b) = p₀
  · rw [if_pos h, restate]
    have h0 : (j, b) = (fun _ : Fin 1 => p₀) 0 := h
    rw [h0, (injective_of_subsingleton _).extend_apply]
  · rw [if_neg h, restate, Function.extend_apply']
    rintro ⟨i, hi⟩
    exact h hi.symm

end Skein

namespace Skein

namespace IsQuantumTrace

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S Ta S1 Tb S2 S3 : Type u}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [TopologicalSpace Ta] [ChartedSpace (EuclideanHalfSpace 2) Ta] [IsManifold (𝓡∂ 2) ∞ Ta]
  [TopologicalSpace S1] [ChartedSpace (EuclideanHalfSpace 2) S1] [IsManifold (𝓡∂ 2) ∞ S1]
  [TopologicalSpace Tb] [ChartedSpace (EuclideanHalfSpace 2) Tb] [IsManifold (𝓡∂ 2) ∞ Tb]
  [TopologicalSpace S2] [ChartedSpace (EuclideanHalfSpace 2) S2] [IsManifold (𝓡∂ 2) ∞ S2]
  [TopologicalSpace S3] [ChartedSpace (EuclideanHalfSpace 2) S3] [IsManifold (𝓡∂ 2) ∞ S3]
  {o : Manifold.Orientation (𝓡∂ 2) S} {oa : Manifold.Orientation (𝓡∂ 2) Ta}
  {o1 : Manifold.Orientation (𝓡∂ 2) S1} {ob : Manifold.Orientation (𝓡∂ 2) Tb}
  {o2 : Manifold.Orientation (𝓡∂ 2) S2} {o3 : Manifold.Orientation (𝓡∂ 2) S3}
  {F F' Fa Fa' F1 F1' Fb Fb' F2 F2' F3 F3' : Type v}
  {E E' Ea Ea' E1 E1' Eb Eb' E2 E2' E3 E3' : Type t}
  [Fintype F] [Fintype F'] [Fintype Fa] [Fintype Fa'] [Fintype F1] [Fintype F1'] [Fintype Fb]
  [Fintype Fb'] [Fintype F2] [Fintype F2'] [Fintype F3] [Fintype F3'] [Subsingleton Fa]
  [Subsingleton Fb]
  {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
  {tria : IdealTriangulation Ta Fa Ea} {tria' : IdealTriangulation Ta Fa' Ea'}
  {lam1 : IdealTriangulation S1 F1 E1} {lam1' : IdealTriangulation S1 F1' E1'}
  {trib : IdealTriangulation Tb Fb Eb} {trib' : IdealTriangulation Tb Fb' Eb'}
  {lam2 : IdealTriangulation S2 F2 E2} {lam2' : IdealTriangulation S2 F2' E2'}
  {lam3 : IdealTriangulation S3 F3 E3} {lam3' : IdealTriangulation S3 F3' E3'}

/-- **The cap reduction.**  Let a triangle be glued along its side `0` to the boundary edge
`G1.edge₁` of `(S, lam)`, a second triangle along its side `0` to another boundary edge `b2`,
and the sides `1` of the two triangles to each other, and let the same be done, by the same
maps, for `lam'` and re-parametrised triangles whose relabelling defects vanish.  If the
relabelling defect of the triangulations of the surface so obtained vanishes at every tangle
with `m - 1` arcs, then the relabelling defect of `(lam, lam')` vanishes at every tangle of `S`
with `m` arcs which has an end over each of the two edges. -/
theorem relabelDefect_eq_zero_of_cap (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    -- the first triangle
    (hta : tria.IsSmooth (𝓡∂ 2) oa) (hta' : tria'.IsSmooth (𝓡∂ 2) oa)
    (σa : Ea ≃ Ea') (τa : Fa ≃ Fa') (ra : Fa → Fin 3)
    (hsidea : ∀ f k, tria'.side (τa f) (k + ra f) = σa (tria.side f k))
    (fa : Fa) (hinja : Injective (tria.side fa))
    (hTria : ∀ L, relabelDefect Tr hta hta' σa τa ra hsidea L = 0)
    (h1 : lam1.IsSmooth (𝓡∂ 2) o1) (h1' : lam1'.IsSmooth (𝓡∂ 2) o1)
    (σ1 : E1 ≃ E1') (τ1 : F1 ≃ F1') (r1 : F1 → Fin 3)
    (hside1 : ∀ f k, lam1'.side (τ1 f) (k + r1 f) = σ1 (lam1.side f k))
    (G1 : Gluing lam tria lam1) (G1' : Gluing lam' tria' lam1')
    (hG1m₁ : G1'.map₁ = G1.map₁) (hG1m₂ : G1'.map₂ = G1.map₂)
    (hG1s₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G1.map₁) (hG1o₁ : o.Preserves o1 G1.map₁)
    (hG1s₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G1.map₂) (hG1o₂ : oa.Preserves o1 G1.map₂)
    (hG1σ₁ : ∀ a, σ1 (G1.edgeMap₁ a) = G1'.edgeMap₁ (σ a))
    (hG1σ₂ : ∀ a, σ1 (G1.edgeMap₂ a) = G1'.edgeMap₂ (σa a))
    (hG1e : G1.edge₂ = tria.side fa 0)
    -- the second triangle
    (htb : trib.IsSmooth (𝓡∂ 2) ob) (htb' : trib'.IsSmooth (𝓡∂ 2) ob)
    (σb : Eb ≃ Eb') (τb : Fb ≃ Fb') (rb : Fb → Fin 3)
    (hsideb : ∀ f k, trib'.side (τb f) (k + rb f) = σb (trib.side f k))
    (fb : Fb) (hinjb : Injective (trib.side fb))
    (hTrib : ∀ L, relabelDefect Tr htb htb' σb τb rb hsideb L = 0)
    (h2 : lam2.IsSmooth (𝓡∂ 2) o2) (h2' : lam2'.IsSmooth (𝓡∂ 2) o2)
    (σ2 : E2 ≃ E2') (τ2 : F2 ≃ F2') (r2 : F2 → Fin 3)
    (hside2 : ∀ f k, lam2'.side (τ2 f) (k + r2 f) = σ2 (lam2.side f k))
    (G2 : Gluing lam1 trib lam2) (G2' : Gluing lam1' trib' lam2')
    (hG2m₁ : G2'.map₁ = G2.map₁) (hG2m₂ : G2'.map₂ = G2.map₂)
    (hG2s₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G2.map₁) (hG2o₁ : o1.Preserves o2 G2.map₁)
    (hG2s₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G2.map₂) (hG2o₂ : ob.Preserves o2 G2.map₂)
    (hG2σ₁ : ∀ a, σ2 (G2.edgeMap₁ a) = G2'.edgeMap₁ (σ1 a))
    (hG2σ₂ : ∀ a, σ2 (G2.edgeMap₂ a) = G2'.edgeMap₂ (σb a))
    (hG2e : G2.edge₂ = trib.side fb 0)
    -- the two sides `1` glued to each other
    (h3 : lam3.IsSmooth (𝓡∂ 2) o3) (h3' : lam3'.IsSmooth (𝓡∂ 2) o3)
    (σ3 : E3 ≃ E3') (τ3 : F3 ≃ F3') (r3 : F3 → Fin 3)
    (hside3 : ∀ f k, lam3'.side (τ3 f) (k + r3 f) = σ3 (lam3.side f k))
    (SG : SelfGluing lam2 lam3) (SG' : SelfGluing lam2' lam3') (hSGm : SG'.map = SG.map)
    (hSGs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ SG.map) (hSGo : o2.Preserves o3 SG.map)
    (hSGσ : ∀ a, σ3 (SG.edgeMap a) = SG'.edgeMap (σ2 a))
    -- the edges
    (b2 : E) (hb2 : b2 ≠ G1.edge₁) (hG2e₁ : G2.edge₁ = G1.edgeMap₁ b2)
    (hSG₁ : SG.edge₁ = G2.edgeMap₁ (G1.edgeMap₂ (tria.side fa 1)))
    (hSG₂ : SG.edge₂ = G2.edgeMap₂ (trib.side fb 1))
    -- the tangle
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hpar : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (st : Fin m → Bool → ℤˣ)
    (hend₁ : ∃ q : Fin m × Bool, (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet G1.edge₁)
    (hend₂ : ∃ q : Fin m × Bool, (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet b2)
    (hnext : ∀ {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → S3 × ℝ} {a' : Fin m' → ℝ × ℝ → S3 × ℝ}
      (hpar' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S3) c' a') (st' : Fin m' → Bool → ℤˣ),
      m' + 1 = m →
      relabelDefect Tr h3 h3' σ3 τ3 r3 hside3 (StatedTangle.ofParam hpar' st') = 0) :
    relabelDefect Tr h h' σ τ r hside (StatedTangle.ofParam hpar st) = 0 := by
  classical
  have := lam.t2Space
  obtain ⟨n₀, c₀, a₀, hpar₀, hiso, hedge₀, -, hinj₀⟩ := hpar.exists_isotopicB_injective_ends h
  rw [relabelDefect_eq_of_isotopicB h h' σ τ r hside (hiso st)]
  -- the edge of every end
  have hbd₀ : ∀ p : Fin m × Bool, ∃ e, (a₀ p.1 (endParam p.2, 0)).1 ∈ lam.edgeSet e := by
    intro p
    have hx : (a₀ p.1 (endParam p.2, 0)).1 ∈ (𝓡∂ 2).boundary S :=
      (hpar₀.2.1 p.1 (endParam p.2) (endParam_mem p.2) 0 (by norm_num)).1
    obtain ⟨e, -, he⟩ := (mem_boundary_iff (T := lam)).1 hx
    exact ⟨e, he⟩
  choose ε₀ hε₀ using hbd₀
  -- the ends over the first edge, and the first fan
  obtain ⟨N₁, ends₁, hi₁, hr₁⟩ := exists_injective_range_eq fun p : Fin m × Bool =>
    (a₀ p.1 (endParam p.2, 0)).1 ∈ lam.edgeSet G1.edge₁
  have hdist₁ : Injective fun i => (a₀ (ends₁ i).1 (endParam (ends₁ i).2, 0)).1 :=
    hinj₀.comp hi₁
  have hN₁ : 0 < N₁ := by
    obtain ⟨q, hq⟩ := hend₁
    obtain ⟨j, -⟩ := (hr₁ q).1 ((hedge₀ q _).2 hq)
    exact j.pos
  obtain ⟨i₁, ord₁, hord₁, H₁⟩ := exists_isTangleParam_fan_relabelDefect hTr h h' σ τ r hside
    hta hta' σa τa ra hsidea fa hinja hTria h1 h1' σ1 τ1 r1 hside1 G1 G1' hG1m₁ hG1m₂ hG1s₁
    hG1o₁ hG1s₂ hG1o₂ hG1σ₁ hG1σ₂ hG1e hpar₀ hi₁ hr₁ hdist₁ hN₁
  obtain ⟨n₁, m₁, c₁, a₁, hpar₁, f₁, hm₁, hf₁, hfl₁, hfr₁, he₁₁, he₁₂, he₁₃, Hst₁⟩ :=
    H₁ (1 / 2) ⟨by norm_num, by norm_num⟩ 0
  subst hm₁
  -- the edge of every end of the first glued tangle
  set ε₁ : Fin m₁ × Bool → E1 := fun e' => Sum.elim (fun p => G1.edgeMap₁ (ε₀ p))
    (fun i => if i = i₁ then G1.edgeMap₂ (tria.side fa 1) else G1.edgeMap₂ (tria.side fa 2))
    (f₁ e') with hε₁def
  have hε₁ : ∀ e', (a₁ e'.1 (endParam e'.2, 0)).1 ∈ lam1.edgeSet (ε₁ e') := fun e' =>
    G1.fan_end_mem_edgeSet fa hε₀ he₁₁ he₁₂ (fun e' i hfe hi => (he₁₃ e' i hfe hi).1) e'
  -- the ends of the first glued tangle over the second edge
  have hcl₂ : ∀ e' : Fin m₁ × Bool,
      (a₁ e'.1 (endParam e'.2, 0)).1 ∈ lam1.edgeSet G2.edge₁ ↔
        ∃ p, f₁ e' = Sum.inl p ∧ ε₀ p = b2 := by
    intro e'
    rw [hG2e₁]
    constructor
    · intro hmem
      have heq := eq_of_mem_edgeSet (hε₁ e') hmem
      rcases hfe : f₁ e' with p | i
      · refine ⟨p, rfl, G1.edgeMap₁_injective ?_⟩
        simpa only [hε₁def, hfe, Sum.elim_inl] using heq
      · exfalso
        simp only [hε₁def, hfe, Sum.elim_inr] at heq
        split_ifs at heq
        · exact hb2 ((G1.edgeMap_eq_iff _ _).1 heq.symm).1
        · exact hb2 ((G1.edgeMap_eq_iff _ _).1 heq.symm).1
    · rintro ⟨p, hfe, hp⟩
      have := hε₁ e'
      simp only [hε₁def, hfe, Sum.elim_inl, hp] at this
      exact this
  obtain ⟨N₂, ends₂, hi₂, hr₂⟩ := exists_injective_range_eq fun e' : Fin m₁ × Bool =>
    (a₁ e'.1 (endParam e'.2, 0)).1 ∈ lam1.edgeSet G2.edge₁
  have hB2 : ∀ i : Fin N₂, ∃ p, f₁ (ends₂ i) = Sum.inl p ∧ ε₀ p = b2 := fun i =>
    (hcl₂ _).1 ((hr₂ _).2 ⟨i, rfl⟩)
  choose endsB hendsB hendsB' using hB2
  have hiB : Injective endsB := fun i j hij => hi₂ (hf₁ (by rw [hendsB i, hendsB j, hij]))
  have hdist₂ : Injective fun i => (a₁ (ends₂ i).1 (endParam (ends₂ i).2, 0)).1 := by
    intro i j hij
    simp only at hij
    rw [he₁₁ _ _ (hendsB i), he₁₁ _ _ (hendsB j)] at hij
    exact hiB (hinj₀ (G1.isClosedEmbedding_map₁.injective hij))
  have hN₂ : 0 < N₂ := by
    obtain ⟨q, hq⟩ := hend₂
    have hq₀ := (hedge₀ q _).2 hq
    have hq₁ : q ∉ range ends₁ := fun hmem => hb2 (eq_of_mem_edgeSet hq₀ ((hr₁ q).2 hmem))
    obtain ⟨e', he'⟩ := (hfl₁ q).2 hq₁
    obtain ⟨j, -⟩ := (hr₂ e').1 ((hcl₂ e').2 ⟨q, he', eq_of_mem_edgeSet (hε₀ q) hq₀⟩)
    exact j.pos
  -- the second fan
  obtain ⟨i₂, ord₂, hord₂, H₂⟩ := exists_isTangleParam_fan_relabelDefect hTr h1 h1' σ1 τ1 r1
    hside1 htb htb' σb τb rb hsideb fb hinjb hTrib h2 h2' σ2 τ2 r2 hside2 G2 G2' hG2m₁ hG2m₂
    hG2s₁ hG2o₁ hG2s₂ hG2o₂ hG2σ₁ hG2σ₂ hG2e hpar₁ hi₂ hr₂ hdist₂ hN₂
  obtain ⟨n₂, m₂, c₂, a₂, hpar₂, f₂, hm₂, hf₂, hfl₂, hfr₂, he₂₁, he₂₂, he₂₃, Hst₂⟩ :=
    H₂ (1 / 2) ⟨by norm_num, by norm_num⟩ 0
  subst hm₂
  set ε₂ : Fin m₂ × Bool → E2 := fun e' => Sum.elim (fun p => G2.edgeMap₁ (ε₁ p))
    (fun i => if i = i₂ then G2.edgeMap₂ (trib.side fb 1) else G2.edgeMap₂ (trib.side fb 2))
    (f₂ e') with hε₂def
  have hε₂ : ∀ e', (a₂ e'.1 (endParam e'.2, 0)).1 ∈ lam2.edgeSet (ε₂ e') := fun e' =>
    G2.fan_end_mem_edgeSet fb hε₁ he₂₁ he₂₂ (fun e' i hfe hi => (he₂₃ e' i hfe hi).1) e'
  -- the two ends that are glued to each other
  obtain ⟨eA₁, heA₁⟩ := hfr₁ i₁
  have heA₁n : eA₁ ∉ range ends₂ := by
    intro hmem
    obtain ⟨p, hp, -⟩ := (hcl₂ eA₁).1 ((hr₂ eA₁).2 hmem)
    rw [heA₁] at hp
    exact Sum.inr_ne_inl hp
  obtain ⟨eA, heA⟩ := (hfl₂ eA₁).2 heA₁n
  obtain ⟨eB, heB⟩ := hfr₂ i₂
  obtain ⟨xa, hxa, hxa'⟩ := he₁₂ eA₁ heA₁
  obtain ⟨xb, hxb, hxb'⟩ := he₂₂ eB heB
  have hA : a₂ eA.1 (endParam eA.2, 0) = (G2.map₁ (G1.map₂ xa), 0) := by
    rw [he₂₁ eA eA₁ heA, hxa']
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hmatch : SG.map (G2.map₁ (G1.map₂ xa)) = SG.map (G2.map₂ xb) := by
    obtain ⟨ya, hya2, hya1, rfl⟩ := hxa
    obtain ⟨yb, hyb2, hyb1, rfl⟩ := hxb
    have hA' : lam3.IsSidePoint (SG.faceMap (G2.faceMap₁ (G1.faceMap₂ fa))) 1 (1 / 2)
        (SG.map (G2.map₁ (G1.map₂ (tria.faceMap fa ya)))) :=
      ⟨ya, hya2, hya1, by rw [G1.map₂_faceMap, G2.map₁_faceMap, SG.map_faceMap]⟩
    have hB' : lam3.IsSidePoint (SG.faceMap (G2.faceMap₂ fb)) 1 (1 / 2)
        (SG.map (G2.map₂ (trib.faceMap fb yb))) :=
      ⟨yb, hyb2, hyb1, by rw [G2.map₂_faceMap, SG.map_faceMap]⟩
    have hne : (SG.faceMap (G2.faceMap₁ (G1.faceMap₂ fa)), (1 : Fin 3)) ≠
        (SG.faceMap (G2.faceMap₂ fb), 1) := by
      intro heq
      have h1 := SG.faceMap_bijective.1 (Prod.mk.inj heq).1
      exact Sum.inl_ne_inr (G2.faceMap_bijective.1 (a₁ := Sum.inl (G1.faceMap₂ fa))
        (a₂ := Sum.inr fb) h1)
    have hs : lam3.side (SG.faceMap (G2.faceMap₁ (G1.faceMap₂ fa))) 1 =
        lam3.side (SG.faceMap (G2.faceMap₂ fb)) 1 := by
      rw [SG.side_faceMap, SG.side_faceMap, G2.side_faceMap₁, G2.side_faceMap₂,
        G1.side_faceMap₂, ← hSG₁, ← hSG₂]
      exact SG.edgeMap_edge₁
    have hopp := hA'.opposite hne hs
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hopp
    exact hopp.eq hB'
  have hrA : ∀ q : Fin m₂ × Bool, (a₂ q.1 (endParam q.2, 0)).1 ∈ lam2.edgeSet SG.edge₁ ↔
      q ∈ range (fun _ : Fin 1 => eA) := by
    intro q
    rw [hSG₁]
    constructor
    · intro hmem
      have heq := eq_of_mem_edgeSet (hε₂ q) hmem
      rcases hfq : f₂ q with p | i
      · simp only [hε₂def, hfq, Sum.elim_inl] at heq
        have heq' := G2.edgeMap₁_injective heq
        rcases hfp : f₁ p with p₀ | j
        · simp only [hε₁def, hfp, Sum.elim_inl] at heq'
          have h3 := ((G1.edgeMap_eq_iff _ _).1 heq').2
          rw [hG1e] at h3
          exact absurd (hinja h3).symm h01
        · simp only [hε₁def, hfp, Sum.elim_inr] at heq'
          split_ifs at heq' with hj
          · subst hj
            have hp : p = eA₁ := hf₁ (hfp.trans heA₁.symm)
            exact ⟨0, hf₂ (heA.trans (by rw [hfq, hp]))⟩
          · exact absurd (hinja (G1.edgeMap₂_injective heq')).symm h12
      · simp only [hε₂def, hfq, Sum.elim_inr] at heq
        split_ifs at heq
        · have h3 := ((G2.edgeMap_eq_iff _ _).1 heq.symm).2
          rw [hG2e] at h3
          exact absurd (hinjb h3).symm h01
        · have h3 := ((G2.edgeMap_eq_iff _ _).1 heq.symm).2
          rw [hG2e] at h3
          exact absurd (hinjb h3).symm h02
    · rintro ⟨-, rfl⟩
      have := hε₂ eA
      simp only [hε₂def, heA, Sum.elim_inl, hε₁def, heA₁, Sum.elim_inr, if_true] at this
      exact this
  have hrB : ∀ q : Fin m₂ × Bool, (a₂ q.1 (endParam q.2, 0)).1 ∈ lam2.edgeSet SG.edge₂ ↔
      q ∈ range (fun _ : Fin 1 => eB) := by
    intro q
    rw [hSG₂]
    constructor
    · intro hmem
      have heq := eq_of_mem_edgeSet (hε₂ q) hmem
      rcases hfq : f₂ q with p | i
      · simp only [hε₂def, hfq, Sum.elim_inl] at heq
        have h3 := ((G2.edgeMap_eq_iff _ _).1 heq).2
        rw [hG2e] at h3
        exact absurd (hinjb h3).symm h01
      · simp only [hε₂def, hfq, Sum.elim_inr] at heq
        split_ifs at heq with hi
        · subst hi
          exact ⟨0, hf₂ (heB.trans hfq.symm)⟩
        · exact absurd (hinjb (G2.edgeMap₂_injective heq)).symm h12
    · rintro ⟨-, rfl⟩
      have := hε₂ eB
      simp only [hε₂def, heB, Sum.elim_inr, if_true] at this
      exact this
  obtain ⟨n₃, m₃, c₃, a₃, hpar₃, f₃, hm₃, -, -, -, -, Hst₃⟩ :=
    SG.exists_isTangleParam_selfStateSum h3 hSGs hSGo hpar₂ (ends₁ := fun _ : Fin 1 => eA)
      (ends₂ := fun _ : Fin 1 => eB) (injective_of_subsingleton _) (injective_of_subsingleton _)
      hrA hrB fun _ => ⟨by rw [hA, hxb']; exact hmatch, by rw [hA, hxb']⟩
  -- the state matrix of the two fans joined by one arc is injective
  have hX := eq_zero_of_forall_sum_tmul_fanValue_tmul_fanValue w tria.side fa hinja 0
    trib.side fb hinjb 0 (fun i => decide (i = i₁)) (fun i => decide (i = i₂)) (i₁ := i₁)
    (i₂ := i₂) (by simp) (by simp) hord₁ hord₂
    (fun t₁ t₂ => relabelDefect Tr h h' σ τ r hside
      (StatedTangle.ofParam hpar₀ (restate (restate st endsB t₂) ends₁ t₁)))
    (fun s₁ s₂ => ?_) (fun i => st (ends₁ i).1 (ends₁ i).2) (fun i => st (endsB i).1 (endsB i).2)
  · rw [restate_self st hiB, restate_self st hi₁] at hX
    exact hX
  -- the states of the two glued tangles
  set stA : ℤˣ → Fin m₂ → Bool → ℤˣ := fun ε k e =>
    Sum.elim (fun p => st p.1 p.2) (update s₁ i₁ ε) (f₁ (k, e)) with hstAdef
  set stB : Fin m₂ → Bool → ℤˣ := fun k e =>
    Sum.elim (fun p => stA 1 p.1 p.2) s₂ (f₂ (k, e)) with hstBdef
  obtain ⟨hK₃, hsum₃⟩ := Hst₃ stB
  have hinv : ∀ {F₀ : Type v} {E₀ : Type t} [Fintype F₀] {lam₀ : IdealTriangulation S2 F₀ E₀}
      (h₀ : lam₀.IsSmooth (𝓡∂ 2) o2) (T T' : StatedSurfaceTangle (𝓡∂ 2) S2),
      T.IsotopicB T' →
      Tr S2 o2 F₀ E₀ lam₀ h₀ (op (CoarseStatedSkein.mk o2 R _ T)) =
        Tr S2 o2 F₀ E₀ lam₀ h₀ (op (CoarseStatedSkein.mk o2 R _ T')) := by
    intro F₀ E₀ _ lam₀ h₀ T T' hTT'
    have e : CoarseStatedSkein.mk o2 R (w⁻¹ ^ 2) T = CoarseStatedSkein.mk o2 R (w⁻¹ ^ 2) T' :=
      TangleSkein.mk_eq_of_isotopicB _ _ _ _ _ hTT'
    rw [e]
  have hB := sum_relabelDefect_eq_zero_of_selfGluing hTr h2 h2' h3 h3' SG SG' hSGm hSGs hSGo
    σ2 τ2 r2 hside2 σ3 τ3 r3 hside3 hSGσ _ hK₃
    (fun t : Fin 1 → ℤˣ => StatedTangle.ofParam hpar₂
      (restate (restate stB (fun _ => eA) t) (fun _ => eB) t))
    (hsum₃ _ (hinv h2)) (hsum₃ _ (hinv h2')) (hnext hpar₃ _ hm₃)
  have hst₂ : ∀ t : Fin 1 → ℤˣ, restate (restate stB (fun _ => eA) t) (fun _ => eB) t =
      fun k e => Sum.elim (fun p => stA (t 0) p.1 p.2) (update s₂ i₂ (t 0)) (f₂ (k, e)) := by
    intro t
    funext k e
    rw [restate_const, restate_const]
    rcases hfq : f₂ (k, e) with p | i
    · have hkB : (k, e) ≠ eB := fun hh => by
        rw [hh, heB] at hfq
        exact Sum.inr_ne_inl hfq
      rw [if_neg hkB, Sum.elim_inl]
      by_cases hkA : (k, e) = eA
      · rw [if_pos hkA]
        have hp : p = eA₁ := Sum.inl_injective (by rw [← hfq, hkA, heA])
        subst hp
        simp only [hstAdef, Prod.mk.eta, heA₁, Sum.elim_inr, update_self]
      · rw [if_neg hkA]
        have hp : p ≠ eA₁ := fun hh => hkA (hf₂ (by rw [hfq, heA, hh]))
        simp only [hstBdef, hfq, Sum.elim_inl, hstAdef, Prod.mk.eta]
        rcases hfp : f₁ p with p₀ | j
        · rfl
        · have hj : j ≠ i₁ := fun hh => hp (hf₁ (by rw [hfp, heA₁, hh]))
          simp only [Sum.elim_inr, update_of_ne hj]
    · rw [Sum.elim_inr]
      by_cases hi : i = i₂
      · subst hi
        have hkB : (k, e) = eB := hf₂ (hfq.trans heB.symm)
        rw [if_pos hkB, update_self]
      · have hkB : (k, e) ≠ eB := fun hh => hi (Sum.inr_injective (by rw [← hfq, hh, heB]))
        have hkA : (k, e) ≠ eA := fun hh => by
          rw [hh, heA] at hfq
          exact Sum.inl_ne_inr hfq
        rw [if_neg hkB, if_neg hkA, update_of_ne hi]
        simp only [hstBdef, hfq, Sum.elim_inr]
  have hst₁ : ∀ (ε : ℤˣ) (t₂ : Fin N₂ → ℤˣ), restate (stA ε) ends₂ t₂ = fun k e =>
      Sum.elim (fun p => restate st endsB t₂ p.1 p.2) (update s₁ i₁ ε) (f₁ (k, e)) := by
    intro ε t₂
    funext k e
    by_cases hk : (k, e) ∈ range ends₂
    · obtain ⟨i, hi⟩ := hk
      have h5 := restate_apply_of_injective (stA ε) hi₂ t₂ i
      rw [hi] at h5
      rw [h5, ← hi, hendsB i, Sum.elim_inl]
      exact (restate_apply_of_injective st hiB t₂ i).symm
    · have h5 := restate_apply_of_notMem (stA ε) t₂ hk
      rw [h5]
      simp only [hstAdef]
      rcases hfp : f₁ (k, e) with p | j
      · have hp : p ∉ range endsB := by
          rintro ⟨i, rfl⟩
          exact hk ⟨i, hf₁ ((hendsB i).trans hfp.symm)⟩
        rw [Sum.elim_inl, Sum.elim_inl]
        exact (restate_apply_of_notMem st t₂ hp).symm
      · rfl
  -- the embeddings of the two gluings
  have e1 : ∑ t : Fin 1 → ℤˣ, ∑ t₂ : Fin N₂ → ℤˣ,
      relabelDefect Tr h1 h1' σ1 τ1 r1 hside1 (StatedTangle.ofParam hpar₁ fun k e =>
        Sum.elim (fun p => restate st endsB t₂ p.1 p.2) (update s₁ i₁ (t 0)) (f₁ (k, e)))
      ⊗ₜ[R] ChekhovFock.relabel w trib.side trib'.side σb τb rb hsideb
        (fanValue (R := R) w trib.side fb 0 (fun i => decide (i = i₂)) ord₂ t₂
          (update s₂ i₂ (t 0))) = 0 := by
    have e0 := congrArg (G2'.chekhovFockHom w) hB
    rw [map_sum, map_zero] at e0
    rw [← e0]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hst₂ t, Hst₂ (stA (t 0)) (update s₂ i₂ (t 0))]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [hst₁]
  have e2 : ∑ t : Fin 1 → ℤˣ, ∑ t₂ : Fin N₂ → ℤˣ, (∑ t₁ : Fin N₁ → ℤˣ,
      relabelDefect Tr h h' σ τ r hside
        (StatedTangle.ofParam hpar₀ (restate (restate st endsB t₂) ends₁ t₁))
      ⊗ₜ[R] ChekhovFock.relabel w tria.side tria'.side σa τa ra hsidea
        (fanValue (R := R) w tria.side fa 0 (fun i => decide (i = i₁)) ord₁ t₁
          (update s₁ i₁ (t 0))))
      ⊗ₜ[R] ChekhovFock.relabel w trib.side trib'.side σb τb rb hsideb
        (fanValue (R := R) w trib.side fb 0 (fun i => decide (i = i₂)) ord₂ t₂
          (update s₂ i₂ (t 0))) = 0 := by
    have e0 := congrArg (TensorProduct.map (G1'.chekhovFockHom w).toLinearMap
      (LinearMap.id (R := R) (M := ChekhovFock R w trib'.side))) e1
    rw [map_sum, map_zero] at e0
    rw [← e0]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      Hst₁ (restate st endsB t₂) (update s₁ i₁ (t 0))]
  have e3 := congrArg (fun z => TensorProduct.map (LinearMap.id (R := R)
      (M := ChekhovFock R w lam'.side))
    (TensorProduct.map
      (ChekhovFock.relabel w tria'.side tria.side σa.symm τa.symm (fun f => -ra (τa.symm f))
        (ChekhovFock.relabelSide_symm tria.side tria'.side hsidea)).toLinearMap
      (ChekhovFock.relabel w trib'.side trib.side σb.symm τb.symm (fun f => -rb (τb.symm f))
        (ChekhovFock.relabelSide_symm trib.side trib'.side hsideb)).toLinearMap)
    (TensorProduct.assoc R _ _ _ z)) e2
  simp only [map_sum, TensorProduct.sum_tmul, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, AlgHom.toLinearMap_apply, ChekhovFock.relabel_symm_relabel,
    map_zero] at e3
  rw [← e3, ← (Equiv.funUnique (Fin 1) ℤˣ).sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  rfl

end IsQuantumTrace

end Skein
