/-
The lifted pieces of a structure on a fundamental shadow link are rigid.
-/
import Canon.Lemmas.Hyperbolic.Branched.ModelRegion
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Hyperbolic.Turnover.Rigidity
import Canon.Lemmas.Topology.FundamentalShadowLink.BlockModel
import Canon.Lemmas.Topology.FundamentalShadowLink.Periphery
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceConjugacy

/-!
# Rigidity of the pieces

A hyperbolic structure on the complement of a fundamental shadow link realises a peripheral
structure with parameters `a` when its ends, with the angles of `a`, have the meridians of the
periphery.  For small `a` the holonomies of the six meridians of every lifted piece are then those
of the truncated tetrahedron of the vertex, carried by an isometry that is unique and changes
across a triangle by the matching of the tetrahedra.  So two such structures have conjugate
holonomy.

## Main definitions

* `FundamentalShadowLink.Periphery.IsIndex`: the index of the edge between two faces.
* `FundamentalShadowLink.Periphery.IsRealisation`.

## Main results

* `FundamentalShadowLink.eventually_exists_blockConj`.
* `FundamentalShadowLink.eventually_exists_semiconjBy`.
-/

noncomputable section

open Real Set Metric Topology Filter
open scoped MatrixGroups
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron Hyperbolic Hyperbolic.UpperHalfSpace
open Hyperbolic.Branched Hyperbolic.Turnover

namespace FundamentalShadowLink

open PieceLift

variable {g : ℕ} {D : FundamentalShadowLink g}

/-- The pairing of two faces of a block is the cosine of the angle at their edge. -/
theorem BlockModel.minkowskiPairing_eq {a : ConnectedComponents D.link → ℝ} (B : D.BlockModel a)
    (v : Fin g) {k l : Fin 4} (h : k ≠ l) :
    minkowskiPairing ((B.tet v).unitNormal k) ((B.tet v).unitNormal l) =
      cos (D.edgeAngle a v (edgeIndex k l)) := by
  rw [(B.tet v).minkowskiPairing_unitNormal, gramMatrix, Matrix.of_apply, if_neg h, neg_neg,
    B.angles_eq]

variable {W : Type*} [TopologicalSpace W] [SimplyConnectedSpace W] {p : W → D.Complement}
  {hp : IsCoveringMap p} {ι : Type*} (P : D.Periphery hp ι)

namespace Periphery

/-- `i` is the index of the edge between the faces `k` and `l` of a lifted piece. -/
def IsIndex (L : D.PieceLift p) (k l : Fin 4) (i : ι) : Prop :=
  meridian hp L k l = P.mer i ∨ meridian hp L k l = (P.mer i)⁻¹

variable {P} {L L' : D.PieceLift p} {k l m k' l' : Fin 4} {i j : ι}

/-- An edge and its index do not depend on the order of the faces. -/
theorem IsIndex.symm (h : P.IsIndex L k l i) : P.IsIndex L l k i := by
  rw [IsIndex, ← meridian_inv]
  rcases h with h | h <;> simp [h]

/-- Edges with one meridian have one index. -/
theorem IsIndex.eq_of_meridian (h : P.IsIndex L k l i) (h' : P.IsIndex L' k' l' j)
    (e : meridian hp L k l = meridian hp L' k' l') : i = j := by
  refine P.mer_injective ?_
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h'] at e
  · exact Or.inl e
  · exact Or.inr e
  · exact Or.inr (by rw [← e, inv_inv])
  · exact Or.inl (inv_injective e)

/-- Edges with a common face have different indices. -/
theorem IsIndex.ne_of_common (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) (h : P.IsIndex L k l i)
    (h' : P.IsIndex L k m j) : i ≠ j := fun e => by
  subst e
  exact P.meridian_ne L i k l m hkl hkm hlm h h'

variable (P)

/-- Every edge has an index, of the component with the angle of that edge. -/
theorem exists_isIndex (L : D.PieceLift p) (h : k ≠ l) : ∃ i, P.IsIndex L k l i ∧
    ∀ a : ConnectedComponents D.link → ℝ,
      D.edgeAngle a L.vertex (edgeIndex k l) = π * |a (P.comp i)| := by
  obtain ⟨e, rfl, rfl⟩ : ∃ e : Equiv.Perm (Fin 4), e 0 = k ∧ e 1 = l := by
    revert h
    revert k l
    decide
  obtain ⟨i, hc, hi⟩ := P.exists_index L e
  exact ⟨i, hi, fun a => by rw [D.edgeAngle_edgeIndex, hc]⟩

/-- A developed structure with holonomy `ρ` realises the periphery with parameters `a`: it has an
end for every index, with the meridian and the angle of that index. -/
structure IsRealisation (a : ConnectedComponents D.link → ℝ) {X : Type*} [MetricSpace X]
    (τ : deckTransformations p →* X ≃ᵢ X)
    (ρ : deckTransformations p →* Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (F : X → Hyperbolic.UpperHalfSpace) (Sing : Set X) (E : ι → EndData X) (t₁ : ℝ) : Prop where
  isEndSystem : IsEndSystem F Sing E t₁
  isHypBall : ∀ (x : X) (r : ℝ), 0 < r → HypConvex.IsHypBall x r
  nonsingular : Singᶜ.Nonempty
  equivariant : ∀ φ x, F (τ φ x) = ρ φ (F x)
  mer_eq : ∀ i, (E i).mer = τ (P.mer i)
  coefficients : ∀ i, 4 * (E i).outer * (E i).inner = sin (π * a (P.comp i)) ^ 2

namespace IsRealisation

variable {P} {a : ConnectedComponents D.link → ℝ} {X : Type*} [MetricSpace X]
  {τ : deckTransformations p →* X ≃ᵢ X}
  {ρ : deckTransformations p →* Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  {F : X → Hyperbolic.UpperHalfSpace} {Sing : Set X} {E : ι → EndData X} {t₁ : ℝ}
  (hR : P.IsRealisation a τ ρ F Sing E t₁)
include hR

/-- The holonomy of a meridian is that of its end. -/
theorem map_mer (i : ι) : ρ (P.mer i) = moebius (E i).hol := by
  obtain ⟨x, hx⟩ := hR.nonsingular
  obtain ⟨ε, hε, -, -, himage⟩ := hR.isEndSystem.developing.chart x hx
  refine isometryEquiv_eq_of_eqOn isOpen_ball ⟨F x, mem_ball_self hε⟩ fun u hu => ?_
  rw [← himage] at hu
  obtain ⟨y, -, rfl⟩ := hu
  rw [← hR.equivariant, ← hR.mer_eq, (hR.isEndSystem.isEnd i).equivariant, moebius_apply]

/-- The meridian of an edge displaces as that of its end. -/
theorem dist_map_meridian (h : P.IsIndex L k l i) (x : X) :
    dist x (τ (meridian hp L k l) x) = dist x ((E i).mer x) := by
  rw [hR.mer_eq]
  rcases h with h | h <;> rw [h]
  rw [map_inv, ← (τ (P.mer i)).dist_eq, IsometryEquiv.apply_inv_self, dist_comm]

/-- The holonomy of an edge displaces as that of its end. -/
theorem dist_holonomy (h : P.IsIndex L k l i) (u : Hyperbolic.UpperHalfSpace) :
    dist u (ρ (meridian hp L k l) u) = dist u ((E i).hol • u) := by
  rw [← moebius_apply, ← hR.map_mer]
  rcases h with h | h <;> rw [h]
  rw [map_inv, ← (ρ (P.mer i)).dist_eq, IsometryEquiv.apply_inv_self, dist_comm]

/-- The matrix of the holonomy of an edge. -/
theorem exists_matrix (h : P.IsIndex L k l i) (ha : |a (P.comp i)| ≤ 1 / 2) :
    ∃ M : SL(2, ℂ), moebius M = ρ (meridian hp L k l) ∧
      (M : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * (cos (π * |a (P.comp i)|) : ℂ) := by
  have hπ := pi_pos
  have hcos : √(1 - 4 * (E i).outer * (E i).inner) = cos (π * |a (P.comp i)|) := by
    have hs : cos (π * a (P.comp i)) = cos (π * |a (P.comp i)|) := by
      rw [← cos_abs (π * _), abs_mul, abs_of_pos hπ]
    rw [hR.coefficients, ← cos_sq', hs, sqrt_sq]
    exact cos_nonneg_of_mem_Icc ⟨by nlinarith [abs_nonneg (a (P.comp i))],
      by nlinarith [abs_nonneg (a (P.comp i))]⟩
  have ht : ((E i).hol : Matrix (Fin 2) (Fin 2) ℂ).trace =
      2 * (cos (π * |a (P.comp i)|) : ℂ) := by
    rw [(hR.isEndSystem.isEnd i).hol_trace, hcos]; push_cast; rfl
  rcases h with h | h
  · exact ⟨(E i).hol, by rw [h, hR.map_mer], ht⟩
  · refine ⟨(E i).hol⁻¹, by rw [h, map_inv, map_inv, hR.map_mer], ?_⟩
    rw [← ht, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      Matrix.trace_fin_two]
    simp [add_comm]

variable [CompleteSpace X]

/-- Two edges with a common face have a point near both tubes. -/
theorem exists_near (hlm : l ≠ m) {A B : ι}
    (hA : P.IsIndex L k l A) (hB : P.IsIndex L k m B) :
    ∃ w, infDist w (E A).carrier ≤ (E A).radius (1 / 20) + 6 ∧
      infDist w (E B).carrier ≤ (E B).radius (1 / 20) + 6 := by
  obtain ⟨G, hG, -⟩ := P.exists_isIndex L (Ne.symm hlm)
  refine hR.isEndSystem.exists_near_two hR.isHypBall A B G (fun x => hR.dist_map_meridian hA.symm x)
    (fun x => hR.dist_map_meridian hB x) (fun x => hR.dist_map_meridian hG x) fun x => ?_
  rw [← IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply, ← map_mul, ← map_mul, meridian_mul,
    meridian_mul, meridian_self, map_one, IsometryEquiv.coe_one, id_eq]

/-- Two ends with a point near both tubes have no point moved little by both holonomies. -/
theorem not_exists_slow {A B : ι} (hA : P.IsIndex L k l A) (hB : P.IsIndex L' k' l' B)
    (hAB : A ≠ B) {w : X} (hwA : infDist w (E A).carrier ≤ (E A).radius (1 / 20) + 36)
    (hwB : infDist w (E B).carrier ≤ (E B).radius (1 / 20) + 36) :
    ¬ ∃ u, sinh (dist u (ρ (meridian hp L k l) u) / 2) < exp (-300) / 40 ∧
      sinh (dist u (ρ (meridian hp L' k' l') u) / 2) < exp (-300) / 40 := by
  simp only [hR.dist_holonomy hA, hR.dist_holonomy hB]
  exact hR.isEndSystem.not_exists_sinh_lt hR.isHypBall hAB hwA hwB (by norm_num)

end IsRealisation

end Periphery

/-- **The pieces are rigid**: for small parameters each lifted piece of a realisation carries the
rotations of the tetrahedron of its vertex, by isometries that do not fold across triangles. -/
theorem eventually_exists_blockConj :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ (B : D.BlockModel a) {W : Type*}
      [TopologicalSpace W] [SimplyConnectedSpace W] {p : W → D.Complement} {hp : IsCoveringMap p}
      {ι : Type*} (P : D.Periphery hp ι) {X : Type*} [MetricSpace X] [CompleteSpace X]
      (τ : deckTransformations p →* X ≃ᵢ X)
      (ρ : deckTransformations p →* Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
      (F : X → Hyperbolic.UpperHalfSpace) (Sing : Set X) (E : ι → EndData X) (t₁ : ℝ),
      P.IsRealisation a τ ρ F Sing E t₁ →
      ∃ Φ : D.PieceLift p → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
        (∀ L x y, x ≠ y → Φ L * ρ (meridian hp L (faceThird x y) (faceFourth x y)) * (Φ L)⁻¹ =
          moebius ((B.tet L.vertex).edgeRotation x y)) ∧
        ∀ L i, Φ (cross hp L i) = B.across L.vertex i * Φ L := by
  obtain ⟨η₁, hη₁, hrigid⟩ := exists_radius_rigidity (τ := exp (-300) / 40) (by positivity)
  obtain ⟨η₂, hη₂, hneigh⟩ := exists_radius_neighbour (τ := exp (-300) / 40) (by positivity)
  have hev : ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ),
      ∀ v k, 1 - min η₁ η₂ < cos (D.edgeAngle a v k) := by
    refine eventually_all.2 fun v => eventually_all.2 fun k => ?_
    have hc : Continuous fun a => cos (D.edgeAngle a v k) := by unfold edgeAngle; fun_prop
    exact hc.continuousAt.eventually (eventually_gt_nhds (by simp [edgeAngle, hη₁, hη₂]))
  filter_upwards [hev] with a ha B W _ _ p hp ι P X _ _ τ ρ F Sing E t₁ hR
  have hpair : ∀ v {k l : Fin 4}, k ≠ l →
      1 - min η₁ η₂ < minkowskiPairing ((B.tet v).unitNormal k) ((B.tet v).unitNormal l) ∧
        minkowskiPairing ((B.tet v).unitNormal k) ((B.tet v).unitNormal l) ≤ 1 := fun v k l h => by
    rw [B.minkowskiPairing_eq v h]
    exact ⟨ha v _, cos_le_one _⟩
  have hblock : ∀ L : D.PieceLift p, ∃ (Φ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
      (M : Fin 4 → Fin 4 → SL(2, ℂ)),
      (∀ x y, x ≠ y → moebius (M x y) = ρ (meridian hp L (faceThird x y) (faceFourth x y))) ∧
      ∀ x y, x ≠ y → Φ * moebius (M x y) * Φ⁻¹ =
        moebius ((B.tet L.vertex).edgeRotation x y) := by
    intro L
    set T := B.tet L.vertex with hT
    have hM : ∀ x y, x ≠ y → ∃ M : SL(2, ℂ),
        moebius M = ρ (meridian hp L (faceThird x y) (faceFourth x y)) ∧
          (M : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 * (normalCos T.unitNormal x y : ℂ) := by
      intro x y hxy
      have hne := faceThird_ne_faceFourth hxy
      obtain ⟨i, hi, hang⟩ := P.exists_isIndex L hne
      have hsmall : π * |a (P.comp i)| < π / 3 := by rw [← hang]; exact B.small L.vertex _
      obtain ⟨M, h1, h2⟩ := hR.exists_matrix hi (by nlinarith [pi_pos])
      refine ⟨M, h1, ?_⟩
      rw [h2, normalCos, hT, B.minkowskiPairing_eq _ hne, hang]
    choose! M hM htr using hM
    set c : Fin 4 → Fin 4 → ℝ := fun x y => if x = y then 1 else normalCos T.unitNormal x y
    have hc : ∀ x y, x ≠ y → c x y = normalCos T.unitNormal x y := fun x y h => if_neg h
    obtain ⟨Φ, hΦ⟩ := hrigid c (fun x y => by
        rcases eq_or_ne x y with rfl | h
        · rfl
        · rw [hc _ _ h, hc _ _ h.symm, normalCos, normalCos, (faceThird_comm h).1,
            (faceThird_comm h).2, minkowskiPairing_comm])
      (fun x y => by
        rcases eq_or_ne x y with rfl | h
        · simp [c, hη₁]
        · rw [hc _ _ h, normalCos, abs_lt]
          have := hpair L.vertex (faceThird_ne_faceFourth h)
          exact ⟨⟨by linarith [min_le_left η₁ η₂], by linarith⟩, this.2⟩)
      M (fun x y h => by rw [hc _ _ h]; exact htr x y h)
      (fun x y h => by
        rw [map_mul, hM x y h, hM y x h.symm, ← map_mul, (faceThird_comm h).1,
          (faceThird_comm h).2, meridian_mul, meridian_self, map_one])
      (fun σ hσ => by
        obtain ⟨h12, h13, h21, h22⟩ : faceThird (σ 0) (σ 2) = σ 3 ∧ faceFourth (σ 0) (σ 2) = σ 1 ∧
            faceThird (σ 0) (σ 3) = σ 1 ∧ faceFourth (σ 0) (σ 3) = σ 2 := by
          revert σ
          decide
        rw [map_mul, map_mul, hM _ _ (σ.injective.ne (by decide)),
          hM _ _ (σ.injective.ne (by decide)), hM _ _ (σ.injective.ne (by decide)),
          (faceThird_spec hσ).1, (faceThird_spec hσ).2, h12, h13, h21, h22, ← map_mul, ← map_mul,
          meridian_mul, meridian_mul, meridian_self, map_one])
      (fun x y z hxy hxz hyz => by
        obtain ⟨k, l, m, hkl, hkm, hlm, hl, hm⟩ : ∃ k l m : Fin 4, k ≠ l ∧ k ≠ m ∧ l ≠ m ∧
            (faceThird x y = k ∧ faceFourth x y = l ∨ faceThird x y = l ∧ faceFourth x y = k) ∧
            (faceThird x z = k ∧ faceFourth x z = m ∨ faceThird x z = m ∧ faceFourth x z = k) := by
          clear hpair hM htr hc
          revert x y z
          decide
        obtain ⟨A, hA, -⟩ := P.exists_isIndex L hkl
        obtain ⟨A', hA', -⟩ := P.exists_isIndex L hkm
        obtain ⟨w, hw, hw'⟩ := hR.exists_near hlm hA hA'
        have e : P.IsIndex L (faceThird x y) (faceFourth x y) A := by
          rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
          exacts [hA, hA.symm]
        have e' : P.IsIndex L (faceThird x z) (faceFourth x z) A' := by
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
          exacts [hA', hA'.symm]
        simp only [← moebius_apply, hM x y hxy, hM x z hxz]
        exact hR.not_exists_slow e e' (hA.ne_of_common hkl hkm hlm hA')
          (w := w) (by linarith) (by linarith))
      T.unitNormal T.minkowskiPairing_unitNormal_self (fun x y h => (hc x y h).symm)
    exact ⟨Φ, M, hM, hΦ⟩
  choose Φ M hM hΦ using hblock
  refine ⟨Φ, fun L x y h => by rw [← hM L x y h]; exact hΦ L x y h, fun L i => ?_⟩
  set γ := D.gluing (L.vertex, i) with hγ
  have hΦ' := hΦ (cross hp L i)
  rw [cross_vertex] at hΦ'
  refine hneigh (B.tet L.vertex) (B.tet (D.partner (L.vertex, i)).1) (B.nearRegular _)
    (fun k l h => ⟨by linarith [(hpair L.vertex h).1, min_le_right η₁ η₂],
      by linarith [(hpair (D.partner (L.vertex, i)).1 h).1, min_le_right η₁ η₂]⟩) γ i
    (B.across L.vertex i) (fun j k hj hk => ?_) (fun x j hj => B.across_coord _ i x j hj)
    (fun x => B.across_trunc _ i x) (M L) (M (cross hp L i)) (Φ L) (Φ (cross hp L i)) (hΦ L) hΦ'
    (fun x y x' y' hxy hxy' h3 h4 h3' h4' => ?_) ?_
  · rw [minkowskiPairing_unitNormal, minkowskiPairing_unitNormal,
      gramMatrix_edgeAngle_gluing B.angles_eq L.vertex i j k hj hk]
  · rw [hM L x y hxy, hM (cross hp L i) x' y' hxy', h3', h4',
      meridian_cross hp (Ne.symm h3) (Ne.symm h4)]
  · obtain ⟨k, l, m, hki, hli, hmi, hkl, hkm, hlm⟩ : ∃ k l m : Fin 4,
        k ≠ i ∧ l ≠ i ∧ m ≠ i ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m := by
      clear hΦ' hγ
      revert i
      decide
    obtain ⟨x, y, hxy, hx, hy⟩ := exists_edge_of_faces hmi.symm
    obtain ⟨x', y', hxy', hx', hy'⟩ := exists_edge_of_faces (γ.injective.ne hmi.symm)
    refine ⟨x, y, x', y', hxy, hxy', hx, hx', by rw [hy', hy], ?_⟩
    simp only [← moebius_apply, hM L x y hxy, hM (cross hp L i) x' y' hxy', hx, hy, hx', hy']
    obtain ⟨A, hA, -⟩ := P.exists_isIndex L hkm.symm
    obtain ⟨A', hA', -⟩ := P.exists_isIndex L hlm.symm
    obtain ⟨G, hG, -⟩ := P.exists_isIndex L hmi
    obtain ⟨G', hG', -⟩ := P.exists_isIndex (cross hp L i) (γ.injective.ne hmi)
    -- the two shared edges at the face `m` seen from the two sides
    have hAA : P.IsIndex (cross hp L i) (γ m) (γ k) A := by
      rwa [Periphery.IsIndex, meridian_cross hp hmi.symm hki.symm]
    have hAA' : P.IsIndex (cross hp L i) (γ m) (γ l) A' := by
      rwa [Periphery.IsIndex, meridian_cross hp hmi.symm hli.symm]
    have hne := hA.ne_of_common hkm.symm hlm.symm hkl hA'
    obtain ⟨q, hq, hq'⟩ := hR.exists_near hkl hA hA'
    obtain ⟨u, hu, hu'⟩ := hR.exists_near hki hA hG
    obtain ⟨v, hv, hv'⟩ := hR.exists_near hli hA' hG
    obtain ⟨u₁, hu₁, hu₁'⟩ := hR.exists_near (γ.injective.ne hki) hAA hG'
    obtain ⟨v₁, hv₁, hv₁'⟩ := hR.exists_near (γ.injective.ne hli) hAA' hG'
    have h6 : (6 : ℝ) ≤ 140 := by norm_num
    have hS := hR.isEndSystem
    exact hR.not_exists_slow hG.symm hG'.symm
      (fun e => P.meridian_cross_ne L i m G hmi.symm hG.symm (e ▸ hG'.symm)) (w := q)
      (by linarith [hS.infDist_le_of_pairs hR.isHypBall hne h6 hq hq' hu hu' hv hv'])
      (by linarith [hS.infDist_le_of_pairs hR.isHypBall hne h6 hq hq' hu₁ hu₁' hv₁ hv₁'])

/-- **Rigidity**: for small parameters two realisations have conjugate holonomy. -/
theorem eventually_exists_semiconjBy :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), D.BlockModel a → ∀ {W : Type*}
      [TopologicalSpace W] [SimplyConnectedSpace W] {p : W → D.Complement} {hp : IsCoveringMap p}
      {ι : Type*} (P : D.Periphery hp ι) {X₀ X : Type*} [MetricSpace X₀] [CompleteSpace X₀]
      [MetricSpace X] [CompleteSpace X]
      (τ₀ : deckTransformations p →* X₀ ≃ᵢ X₀) (τ : deckTransformations p →* X ≃ᵢ X)
      (ρ₀ ρ : deckTransformations p →* Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
      (F₀ : X₀ → Hyperbolic.UpperHalfSpace) (F : X → Hyperbolic.UpperHalfSpace) (Sing₀ : Set X₀)
      (Sing : Set X) (E₀ : ι → EndData X₀) (E : ι → EndData X) (t₀ t₁ : ℝ),
      P.IsRealisation a τ₀ ρ₀ F₀ Sing₀ E₀ t₀ → P.IsRealisation a τ ρ F Sing E t₁ →
      ∃ c, ∀ φ, SemiconjBy c (ρ₀ φ) (ρ φ) := by
  have hev : ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ),
      ∀ v k, 9 / 10 < cos (D.edgeAngle a v k) := by
    refine eventually_all.2 fun v => eventually_all.2 fun k => ?_
    have hc : Continuous fun a => cos (D.edgeAngle a v k) := by unfold edgeAngle; fun_prop
    exact hc.continuousAt.eventually (eventually_gt_nhds (by simp [edgeAngle]; norm_num))
  filter_upwards [D.eventually_exists_blockConj, D.eventually_exists_blockConj, hev]
    with a h₀ h₁ ha
  intro B W _ _ p hp ι P X₀ X _ _ _ _ τ₀ τ ρ₀ ρ F₀ F Sing₀ Sing E₀ E t₀ t₁ hR₀ hR
  obtain ⟨Φ₀, hΦ₀, hG₀⟩ := h₀ B P τ₀ ρ₀ F₀ Sing₀ E₀ t₀ hR₀
  obtain ⟨Φ, hΦ, hG⟩ := h₁ B P τ ρ F Sing E t₁ hR
  have hc : ∀ L k l, SemiconjBy ((Φ L)⁻¹ * Φ₀ L) (ρ₀ (meridian hp L k l))
      (ρ (meridian hp L k l)) := by
    intro L k l
    rcases eq_or_ne k l with rfl | hkl
    · simp
    obtain ⟨x, y, hxy, rfl, rfl⟩ := exists_edge_of_faces hkl
    have h := (hΦ₀ L x y hxy).trans (hΦ L x y hxy).symm
    rw [SemiconjBy]
    calc (Φ L)⁻¹ * Φ₀ L * ρ₀ (meridian hp L (faceThird x y) (faceFourth x y))
        = (Φ L)⁻¹ * (Φ₀ L * ρ₀ (meridian hp L (faceThird x y) (faceFourth x y)) * (Φ₀ L)⁻¹) *
            Φ₀ L := by group
      _ = _ := by rw [h]; group
  have huniq : ∀ L (c c' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      (∀ k l, SemiconjBy c (ρ₀ (meridian hp L k l)) (ρ (meridian hp L k l))) →
      (∀ k l, SemiconjBy c' (ρ₀ (meridian hp L k l)) (ρ (meridian hp L k l))) → c = c' := by
    intro L c c' h h'
    have hpos : ∀ k l, k ≠ l →
        9 / 10 < minkowskiPairing ((B.tet L.vertex).unitNormal k)
          ((B.tet L.vertex).unitNormal l) := fun k l hkl => by
      rw [B.minkowskiPairing_eq _ hkl]; exact ha _ _
    have h1 := eq_one_of_commute_rotations (B.nearRegular _) hpos
      (Λ := Φ₀ L * (c⁻¹ * c') * (Φ₀ L)⁻¹) fun x y hxy => by
        have hcomm : c⁻¹ * c' * ρ₀ (meridian hp L (faceThird x y) (faceFourth x y)) =
            ρ₀ (meridian hp L (faceThird x y) (faceFourth x y)) * (c⁻¹ * c') :=
          (h _ _).inv_symm_left.mul_left (h' _ _)
        rw [← hΦ₀ L x y hxy]
        calc _ = Φ₀ L * (c⁻¹ * c' * ρ₀ (meridian hp L (faceThird x y) (faceFourth x y))) *
              (Φ₀ L)⁻¹ := by group
          _ = _ := by rw [hcomm]; group
    rw [mul_inv_eq_one, mul_eq_left, inv_mul_eq_one] at h1
    exact h1
  obtain ⟨c, -, hc'⟩ := PieceLift.exists_conj hp ρ₀ ρ (fun L => ⟨_, hc L⟩) huniq
    fun L i c c' h h' => by
      rw [huniq L c _ h (hc L), huniq _ c' _ h' (hc _), hG L i, hG₀ L i]
      group
  exact ⟨c, hc'⟩

end FundamentalShadowLink
