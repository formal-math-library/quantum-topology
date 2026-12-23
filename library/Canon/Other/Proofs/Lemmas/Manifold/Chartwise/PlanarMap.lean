import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarInjective
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarMatched
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarSides
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarTwist

/-!
# Realising a homomorphism of surface groups which respects cut systems

On closed oriented surfaces of genus at least two with cut systems, a homomorphism of fundamental
groups which takes the loops off the cores to such loops, and the edge at each side of a band to
the edge at the same side up to sense, is induced by a diffeomorphism: matched planar models give
the diffeomorphism off the cores, and twists along the bands correct the loops across them.

## Main results

* `Canon.exists_diffeomorph_of_planarLoops`: the realisation.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)

namespace Canon

open AxisPunctures

namespace PlanarModel

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] {g n : ℕ}
  {e : Fin g → ℝ × ℝ → S} {e' : Fin g → ℝ × ℝ → S'}

/-- A move of the plane read in two models, on loops. -/
theorem mapOfEq_hom (M : PlanarModel e n) (M' : PlanarModel e' n) (h : PlaneMove n)
    (φ : C(S, S')) (hφ : ∀ z : complement n, φ (M.chart z) = M'.chart (h.map z))
    (hb : φ (M.chart (base n)) = M'.chart (base n))
    (c : FundamentalGroup (complement n) (base n)) :
    FundamentalGroup.mapOfEq φ hb (M.hom c) = M'.hom (h.hom c) := by
  induction c using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [PlanarModel.hom, PlaneMove.hom, pushHom, FundamentalGroup.mapOfEq_apply]
  change ((((Path.Homotopic.Quotient.mk p).map M.chart)).map φ).cast hb.symm hb.symm =
    (((Path.Homotopic.Quotient.mk p).map h.map).cast h.map_apply_base.symm
      h.map_apply_base.symm).map M'.chart
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hφ (p t)))

/-- The move between two models, near the cores. -/
theorem apply_band_of_move (M : PlanarModel e n) (M' : PlanarModel e' n)
    (hE : M'.endEquiv = M.endEquiv) {η : Fin g × Bool → ℤˣ}
    (hsign : ∀ k, M'.sign k = η k * M.sign k) (h : PlaneMove n) {r₁ : ℝ}
    (hfix : ∀ r, 0 < r → r < r₁ → ∀ l t, h.toDiffeo (endPoint (n := n) l r t) = endPoint l r t)
    (i : Fin g) {t u : ℝ} (hu : 0 < |u|) (hu' : |u| < min r₁ (min M.radius M'.radius)) :
    M'.toFun (h.toDiffeo (M.invFun (e i (t, u)))) =
      e' i (((η (i, decide (0 < u)) : ℤ) : ℝ) * t, u) := by
  obtain ⟨h1, h2, h3⟩ : |u| < r₁ ∧ |u| < M.radius ∧ |u| < M'.radius :=
    ⟨hu'.trans_le (min_le_left _ _),
      hu'.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hu'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hu0 : u = coreSide (decide (0 < u)) * |u| := by
    by_cases hp : 0 < u
    · simp [coreSide, hp, abs_of_pos hp]
    · simp [coreSide, hp, abs_of_nonpos (not_lt.1 hp)]
  set k : Fin g × Bool := (i, decide (0 < u))
  have hM := M.toFun_endPoint k |u| t hu h2
  rw [show e i (t, u) = e k.1 (t, coreSide k.2 * |u|) from congrArg (e i) (Prod.ext rfl hu0), ← hM,
    M.leftInvOn (endPoint_mem_complement _ hu (M.radius_mul_le h2) _), hfix _ hu h1,
    show ((M.sign k : ℤ) : ℝ) * t = ((M'.sign k : ℤ) : ℝ) * (((η k : ℤ) : ℝ) * t) by
      rw [hsign, Units.val_mul, Int.cast_mul, mul_comm ((η k : ℤ) : ℝ), mul_assoc,
        ← mul_assoc ((η k : ℤ) : ℝ), ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
        one_mul], ← hE, M'.toFun_endPoint k |u| _ hu h3]
  exact congrArg (e' i) (Prod.ext rfl hu0.symm)

/-- Matched models give a diffeomorphism which off the cores is the move of the plane. -/
theorem exists_diffeomorph_of_move [T2Space S] [IsManifold (𝓡 2) ∞ S] [T2Space S']
    [IsManifold (𝓡 2) ∞ S'] (M : PlanarModel e n) (M' : PlanarModel e' n)
    (hE : M'.endEquiv = M.endEquiv) (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (he' : ∀ i, IsAnnularBand (𝓡 2) (e' i))
    (hd' : Pairwise (Disjoint on fun i => range (e' i))) {η : Fin g → Bool → ℤˣ}
    (hside : ∀ i b, η i b = η i true) (hsign : ∀ k, M'.sign k = η k.1 k.2 * M.sign k)
    (h : PlaneMove n) (hps : ∀ k, h.perm k = k ∧ h.sign k = 1) :
    ∃ φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S', ∀ z : complement n, φ (M.chart z) = M'.chart (h.map z) := by
  obtain ⟨r₁, hr₁, hfix⟩ := h.exists_endPoint_fixed hps
  obtain ⟨φ, hφ, -⟩ := exists_diffeomorph_of_coreCompl he hd he' hd'
    (f := fun y => M'.toFun (h.toDiffeo (M.invFun y)))
    (f' := fun y => M.toFun (h.symm.toDiffeo (M'.invFun y)))
    (M'.contMDiffOn_toFun.comp (h.toDiffeo.contMDiff.comp_contMDiffOn M.contMDiffOn_invFun)
      fun y hy => h.map_mem (M.mapsTo_invFun hy))
    (M.contMDiffOn_toFun.comp (h.symm.toDiffeo.contMDiff.comp_contMDiffOn M'.contMDiffOn_invFun)
      fun y hy => h.symm.map_mem (M'.mapsTo_invFun hy))
    (fun y hy => M'.mapsTo_toFun (h.map_mem (M.mapsTo_invFun hy)))
    (fun y hy => M.mapsTo_toFun (h.symm.map_mem (M'.mapsTo_invFun hy)))
    (fun y hy => by
      change M.toFun (h.toDiffeo.symm (M'.invFun (M'.toFun _))) = y
      rw [M'.leftInvOn (h.map_mem (M.mapsTo_invFun hy)), h.toDiffeo.symm_apply_apply,
        M.rightInvOn hy])
    (fun y hy => by
      change M'.toFun (h.toDiffeo (M.invFun (M.toFun (h.toDiffeo.symm _)))) = y
      rw [M.leftInvOn (show h.toDiffeo.symm (M'.invFun y) ∈ complement n from
        h.symm.map_mem (M'.mapsTo_invFun hy)), h.toDiffeo.apply_symm_apply, M'.rightInvOn hy])
    (fun i => η i true)
    (lt_min hr₁ (lt_min M.radius_pos M'.radius_pos)) fun i t u hu hu' => by
      rw [M.apply_band_of_move M' hE (η := fun k => η k.1 k.2) hsign h hfix i hu hu']
      change e' i (((η i (decide (0 < u)) : ℤ) : ℝ) * t, u) = _
      rw [hside]
  refine ⟨φ, fun z => (hφ (M.mapsTo_toFun z.2)).trans ?_⟩
  change M'.toFun (h.toDiffeo (M.invFun (M.toFun z.1))) = M'.toFun (h.toDiffeo z.1)
  rw [M.leftInvOn z.2]

end PlanarModel

/-- If two elements conjugate `a` to `b` after an isomorphism, and what commutes with `b` is a
power of it, they differ by a power of `b`. -/
theorem exists_zpow_mul_of_conj {G H : Type*} [Group G] [Group H] {ψ : G →* H}
    (hψ : Bijective ψ) {γ a b : G} {c : H} (hγ : γ * a * γ⁻¹ = b) (hc : c * ψ a * c⁻¹ = ψ b)
    (hcent : ∀ z, Commute z b → z ∈ Subgroup.zpowers b) : ∃ m : ℤ, c = ψ (b ^ m * γ) := by
  obtain ⟨z, hz⟩ := hψ.2 (c * (ψ γ)⁻¹)
  have h2 : ψ γ * ψ a * (ψ γ)⁻¹ = ψ b := by rw [← hγ, map_mul, map_mul, map_inv]
  have h3 : ψ z * ψ b * (ψ z)⁻¹ = ψ b := by
    calc ψ z * ψ b * (ψ z)⁻¹
        = c * (ψ γ)⁻¹ * (ψ γ * ψ a * (ψ γ)⁻¹) * (c * (ψ γ)⁻¹)⁻¹ := by rw [hz, h2]
      _ = c * ψ a * c⁻¹ := by group
      _ = ψ b := hc
  obtain ⟨m, hm⟩ := hcent z (hψ.1 (by
    rw [map_mul, map_mul]
    exact mul_inv_eq_iff_eq_mul.1 h3))
  exact ⟨m, by rw [map_mul, show b ^ m = z from hm, hz, inv_mul_cancel_right]⟩

open PlanarModel in
/-- A homomorphism respecting cut systems is induced by a diffeomorphism. -/
theorem exists_diffeomorph_of_planarLoops {S S' : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] [ConnectedSpace S'.carrier] {g : ℕ} (hg : 2 ≤ g)
    (hS : homTwoCard S.carrier = 2 ^ (2 * g)) (hS' : homTwoCard S'.carrier = 2 ^ (2 * g))
    {e : Fin g → ℝ × ℝ → S.carrier} {e' : Fin g → ℝ × ℝ → S'.carrier}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (hc : IsConnected (coreCompl e)) (he' : ∀ i, IsAnnularBand (𝓡 2) (e' i))
    (hd' : Pairwise (Disjoint on fun i => range (e' i))) (hc' : IsConnected (coreCompl e'))
    {x : S.carrier} {x' : S'.carrier} (hx : x ∈ coreCompl e) (hx' : x' ∈ coreCompl e')
    (θ : FundamentalGroup S.carrier x →* FundamentalGroup S'.carrier x')
    (hB : ∀ p : Path x x, (∀ t, p t ∈ coreCompl e) → ∃ p' : Path x' x',
      (∀ t, p' t ∈ coreCompl e') ∧ θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p'))
    {η : Fin g × Bool → ℤˣ}
    (hC : ∀ k : Fin g × Bool, ∃ (r : Path x (e k.1 (0, coreSide k.2)))
      (r' : Path x' (e' k.1 (0, coreSide k.2))), (∀ t, r t ∈ coreCompl e) ∧
        (∀ t, r' t ∈ coreCompl e') ∧
        θ (tie (Path.Homotopic.Quotient.mk r)
            (Path.Homotopic.Quotient.mk (bandEdge (he k.1) (coreSide k.2)))) =
          tie (Path.Homotopic.Quotient.mk r')
            (Path.Homotopic.Quotient.mk (bandEdge (he' k.1) (coreSide k.2))) ^ (η k : ℤ)) :
    ∃ (φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.carrier) (w : Path x' (φ x)),
      ∀ c, θ c = tieHom (Path.Homotopic.Quotient.mk w)
        (FundamentalGroup.map (⟨φ, φ.continuous⟩ : C(S.carrier, S'.carrier)) x c) := by
  classical
  set n := 2 * g - 1 with hn
  let E : Fin g × Bool ≃ Option (Fin n) := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨M, hM⟩ := exists_planarModel he hd hc hS E
  obtain ⟨M₀, hM₀⟩ := exists_planarModel he' hd' hc' hS' E
  have hinjS : ∀ M : PlanarModel e n, Injective M.hom := fun M =>
    M.injective_hom he hd (by omega)
  have hinjS' : ∀ M' : PlanarModel e' n, Injective M'.hom := fun M' =>
    M'.injective_hom he' hd' (by omega)
  obtain ⟨M', h, u, u', G, hE', hsign, hps, hact⟩ := M.exists_matched M₀ (hM₀.trans hM.symm) hinjS'
    he hd hc he' hd' hc' hx hx' θ hB hC
  -- the senses at the two sides agree
  have hside : ∀ i b, η (i, b) = η (i, true) := fun i b => by
    cases b
    · obtain ⟨r, r', -, hr', hrr⟩ := hC (i, false)
      obtain ⟨r₁, r₁', -, -, hrr₁⟩ := hC (i, true)
      exact units_side_eq hg hS' (he i) (he' i) θ hrr hrr₁
        (M'.tie_edge_ne_one (by omega) (hinjS' M') he' hd' hc' hx' i false
          (by rw [coreSide_mul_self]; exact one_pos) r' hr')
    · rfl
  -- the diffeomorphism off the cores
  obtain ⟨φ₀, hchart⟩ := M.exists_diffeomorph_of_move M' hE' he hd he' hd'
    (η := fun i b => η (i, b)) hside hsign h hps
  have hx₀ : M.chart (base n) ∈ coreCompl e := M.mapsTo_toFun (base n).2
  have hb₀ : φ₀ (M.chart (base n)) = M'.chart (base n) := by rw [hchart, h.map_apply_base]
  set ψ := FundamentalGroup.mapOfEq (⟨φ₀, φ₀.continuous⟩ : C(S.carrier, S'.carrier)) hb₀
  have hψ : Bijective ψ := bijective_mapOfEq_homeomorph φ₀.toHomeomorph hb₀
  obtain ⟨θ₂, hθ₂⟩ : ∃ θ₂ : FundamentalGroup S.carrier (M.chart (base n)) →*
      FundamentalGroup S'.carrier (M'.chart (base n)), ∀ c, θ₂ c =
        G⁻¹ * tieHom (Path.Homotopic.Quotient.mk u')
          (θ (tieHom (Path.Homotopic.Quotient.mk u.symm) c)) * G :=
    ⟨(MulAut.conj G⁻¹).toMonoidHom.comp ((tieHom (Path.Homotopic.Quotient.mk u')).comp
      (θ.comp (tieHom (Path.Homotopic.Quotient.mk u.symm)))), fun c => by simp⟩
  have hhom : ∀ c, θ₂ (M.hom c) = ψ (M.hom c) := fun c => by
    rw [hθ₂, hact, M.mapOfEq_hom M' h _ hchart hb₀]
    group
  -- the crossings
  have hne : ∀ b, coreSide b * 1 ≠ 0 := fun b => mul_ne_zero (coreSide_ne_zero b) one_ne_zero
  choose w hw using fun i b =>
    exists_path_coreCompl he hc hx₀ (apply_mem_coreCompl he hd i (q := (0, coreSide b * 1)) (hne b))
  have hcross : ∀ i, ∃ m : ℤ,
      θ₂ (crossingLoop (he i) (coreSide false * 1) (coreSide true * 1)
          (Path.Homotopic.Quotient.mk (w i false)) (Path.Homotopic.Quotient.mk (w i true))) =
        ψ (tie (Path.Homotopic.Quotient.mk (w i true))
              (Path.Homotopic.Quotient.mk (bandEdge (he i) (coreSide true * 1))) ^ m *
            crossingLoop (he i) (coreSide false * 1) (coreSide true * 1)
              (Path.Homotopic.Quotient.mk (w i false))
              (Path.Homotopic.Quotient.mk (w i true))) := fun i => by
    have hside' : ∀ b, θ₂ (tie (Path.Homotopic.Quotient.mk (w i b))
        (Path.Homotopic.Quotient.mk (bandEdge (he i) (coreSide b * 1)))) =
        ψ (tie (Path.Homotopic.Quotient.mk (w i b))
          (Path.Homotopic.Quotient.mk (bandEdge (he i) (coreSide b * 1)))) := fun b => by
      obtain ⟨q, hq, hqa⟩ := exists_loop_eq_tie he hd i (hne b) (w i b) (hw i b)
      obtain ⟨c, hc'⟩ := M.mem_range_hom_iff.2 ⟨q, hq, rfl⟩
      rw [← hqa, ← hc', hhom]
    have hconj := crossingLoop_conj (he i) (coreSide false * 1) (coreSide true * 1)
      (Path.Homotopic.Quotient.mk (w i false)) (Path.Homotopic.Quotient.mk (w i true))
    refine exists_zpow_mul_of_conj hψ hconj ?_ fun z hz => mem_zpowers_of_commute_tie hg hS (he i)
      _ (M.tie_edge_ne_one (by omega) (hinjS M) he hd hc hx₀ i true
        (by simp [coreSide]) (w i true) (hw i true)) hz
    rw [← hside' false, ← hside' true, ← map_inv, ← map_mul, ← map_mul, hconj]
  choose m hm using hcross
  obtain ⟨τ, hτ₀, hτhom, hτγ⟩ := M.exists_twists he hd one_pos w hw m
  set τs := FundamentalGroup.mapOfEq (⟨τ, τ.continuous⟩ : C(S.carrier, S.carrier)) hτ₀
  have hall : θ₂ = ψ.comp τs := M.eq_of_crossings he hd hc one_pos w hw
    (fun c => by rw [MonoidHom.comp_apply, hτhom, hhom])
    (fun i => by rw [MonoidHom.comp_apply, hτγ, hm])
  -- the diffeomorphism
  have hb : (τ.trans φ₀) (M.chart (base n)) = M'.chart (base n) := by
    change φ₀ (τ (M.chart (base n))) = _
    rw [hτ₀, hb₀]
  obtain ⟨W, hW⟩ := exists_eq_tieHom_map θ u u' G
    (⟨τ.trans φ₀, (τ.trans φ₀).continuous⟩ : C(S.carrier, S'.carrier)) hb fun c => by
      rw [← hθ₂, hall, MonoidHom.comp_apply]
      simp only [ψ, τs, FundamentalGroup.mapOfEq_apply]
      induction c using Path.Homotopic.Quotient.ind with | mk p => ?_
      simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))
  exact ⟨τ.trans φ₀, W, hW⟩

end Canon

end
