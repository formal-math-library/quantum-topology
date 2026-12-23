/-
Planar models matched by a homomorphism.
-/
import Canon.Lemmas.Surface.PlanarMatching.Models
import Canon.Lemmas.Surface.PlanarMatching.Moves

/-!
# Planar models matched by a homomorphism
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)

namespace PlanarMatching

namespace AxisPunctures

/-- A loop tied by a path, as the loop along the path, itself and back. -/
theorem tieHom_fromPath {X : Type*} [TopologicalSpace X] {x a : X} (u : Path x a) (p : Path a a) :
    tieHom (Path.Homotopic.Quotient.mk u)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((u.trans p).trans u.symm)) := by
  rw [tieHom_apply, tie, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]

variable {n : ℕ}

/-- The exponent sum at one lasso, which takes the loop round all punctures to one. -/
theorem exists_exponentHom (j : Fin n) :
    ∃ χ : FundamentalGroup (complement n) (base n) →* Multiplicative ℤ,
      (∀ i, χ (lasso n i) = if i = j then Multiplicative.ofAdd 1 else 1) ∧
        χ (span n n 0) = Multiplicative.ofAdd 1 := by
  let L : FreeGroup (Fin n) ≃* FundamentalGroup (complement n) (base n) :=
    MulEquiv.ofBijective _ (bijective_lift_lasso n)
  let χ : FundamentalGroup (complement n) (base n) →* Multiplicative ℤ :=
    (FreeGroup.lift fun i => if i = j then Multiplicative.ofAdd 1 else 1).comp L.symm.toMonoidHom
  have hχ : ∀ i, χ (lasso n i) = if i = j then Multiplicative.ofAdd 1 else 1 := fun i => by
    have h : L.symm (lasso n i) = FreeGroup.of i := L.injective (by simp [L])
    simp [χ, h]
  refine ⟨χ, hχ, ?_⟩
  rw [← prod_lasso, map_list_prod, List.map_ofFn, List.prod_ofFn]
  simp [hχ]

/-- An endomorphism taking the element of each end to a conjugate of a power of itself with
exponent a sign takes all to powers with one sign. -/
theorem units_eq_of_endWord
    (Φ : FundamentalGroup (complement n) (base n) →* FundamentalGroup (complement n) (base n))
    {ε : Option (Fin n) → ℤˣ}
    (h : ∀ l, ∃ g, Φ (endWord l) = g * endWord l ^ (ε l : ℤ) * g⁻¹) (l : Option (Fin n)) :
    ε l = ε none := by
  cases l with
  | none => rfl
  | some j =>
    obtain ⟨χ, hχ, hspan⟩ := exists_exponentHom j
    have hl : ∀ i, χ (Φ (lasso n i)) = if i = j then Multiplicative.ofAdd (ε (some i) : ℤ) else 1 :=
      fun i => by
      obtain ⟨g, hg⟩ := h (some i)
      rw [show Φ (lasso n i) = g * lasso n i ^ (ε (some i) : ℤ) * g⁻¹ from hg, map_mul, map_mul,
        map_inv, mul_inv_cancel_comm, map_zpow, hχ]
      split_ifs <;> simp [← ofAdd_zsmul]
    obtain ⟨g, hg⟩ := h none
    have h1 := congrArg χ hg
    simp only [endWord] at h1
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_zpow, hspan, ← prod_lasso,
      map_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn, List.prod_ofFn] at h1
    simp [hl, ← ofAdd_zsmul] at h1
    exact Units.ext h1

end AxisPunctures

open AxisPunctures

/-- Two points of the connected complement of cores are joined in it. -/
theorem exists_path_coreCompl {ι : Type*} [Finite ι] {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {e : ι → ℝ × ℝ → S}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hc : IsConnected (coreCompl e)) {a b : S}
    (ha : a ∈ coreCompl e) (hb : b ∈ coreCompl e) :
    ∃ p : Path a b, ∀ t, p t ∈ coreCompl e := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have h := ((isOpen_coreCompl he).isConnected_iff_isPathConnected.1 hc).joinedIn a ha b hb
  exact ⟨h.somePath, h.somePath_mem⟩

/-- Two paths with values in a set compose to one. -/
theorem trans_apply_mem {X : Type*} [TopologicalSpace X] {U : Set X} {a b c : X} {p : Path a b}
    {q : Path b c} (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) (t : I) : p.trans q t ∈ U := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- The reverse of a path with values in a set is one. -/
theorem symm_apply_mem {X : Type*} [TopologicalSpace X] {U : Set X} {a b : X} {p : Path a b}
    (hp : ∀ t, p t ∈ U) (t : I) : p.symm t ∈ U :=
  hp (unitInterval.symm t)

/-- A straight segment across a band on one side of its core is off the cores. -/
theorem bandSeg_mem_coreCompl {ι M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {e : ι → ℝ × ℝ → M}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (i : ι) (b : Bool) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (t : I) :
    bandSeg (he i) (coreSide b * u) (coreSide b * v) t ∈ coreCompl e := by
  refine apply_mem_coreCompl he hd i ?_
  change AffineMap.lineMap (coreSide b * u) (coreSide b * v) (t : ℝ) ≠ 0
  have h : AffineMap.lineMap (coreSide b * u) (coreSide b * v) (t : ℝ) =
      coreSide b * ((1 - (t : ℝ)) * u + (t : ℝ) * v) := by
    simp [AffineMap.lineMap_apply_module]; ring
  rw [h]
  refine mul_ne_zero (coreSide_ne_zero b) (ne_of_gt ?_)
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · rw [← h0]; simpa using hu
  · nlinarith [t.2.2, mul_pos h0 hv]

namespace PlanarModel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g n : ℕ}
  {e : Fin g → ℝ × ℝ → S}

/-- An edge at height one, tied in the complement of the cores, is the element of its end. -/
theorem exists_hom_eq_tie (M : PlanarModel e n) (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (k : Fin g × Bool)
    (r : Path (M.chart (base n)) (e k.1 (0, coreSide k.2))) (hr : ∀ t, r t ∈ coreCompl e) :
    ∃ d, M.hom (d * endWord (M.endEquiv k) * d⁻¹) =
      tie (Path.Homotopic.Quotient.mk r)
        (Path.Homotopic.Quotient.mk (bandEdge (he k.1) (coreSide k.2))) ^ (M.sign k : ℤ) := by
  obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < M.radius :=
    ⟨_, half_pos M.radius_pos, half_lt_self M.radius_pos⟩
  let seg := bandSeg (he k.1) (coreSide k.2) (coreSide k.2 * r₀)
  have hseg : ∀ t, seg t ∈ coreCompl e := fun t => by
    have h := bandSeg_mem_coreCompl he hd k.1 k.2 one_pos hr₀ t
    simpa [seg, bandSeg] using h
  obtain ⟨p₀, hp₀⟩ := M.exists_map_chart_eq
    ((r.trans seg).cast rfl (M.chart_endPt k hr₀ hr₀'))
    (fun t => trans_apply_mem hr hseg t)
  obtain ⟨d, hd'⟩ := exists_tie_endCircle_eq_conj (M.endEquiv k) hr₀ (M.radius_mul_le hr₀')
    (Path.Homotopic.Quotient.mk p₀)
  refine ⟨d, ?_⟩
  rw [← hd', M.hom_tie_endCircle he k hr₀ hr₀']
  congr 1
  have h1 : ((Path.Homotopic.Quotient.mk p₀).map M.chart).cast rfl (M.chart_endPt k hr₀ hr₀').symm =
      (Path.Homotopic.Quotient.mk r).trans (Path.Homotopic.Quotient.mk seg) := by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_trans]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hp₀ t))
  rw [h1]
  exact tie_trans _ _ (bandEdge_trans_bandSeg (he k.1) (coreSide k.2) (coreSide k.2 * r₀))

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  {e' : Fin g → ℝ × ℝ → S'}

/-- A homomorphism respecting complements of cores and sides of bands, in two planar models. -/
theorem exists_endHom (M : PlanarModel e n) (M' : PlanarModel e' n)
    (hE : M'.endEquiv = M.endEquiv) (hinj : Injective M'.hom)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (he' : ∀ i, IsAnnularBand (𝓡 2) (e' i)) (hd' : Pairwise (Disjoint on fun i => range (e' i)))
    {x : S} {x' : S'} (θ : FundamentalGroup S x →* FundamentalGroup S' x')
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
            (Path.Homotopic.Quotient.mk (bandEdge (he' k.1) (coreSide k.2))) ^ (η k : ℤ))
    (u : Path (M.chart (base n)) x) (hu : ∀ t, u t ∈ coreCompl e)
    (u' : Path (M'.chart (base n)) x') (hu' : ∀ t, u' t ∈ coreCompl e') :
    ∃ Φ : FundamentalGroup (complement n) (base n) →* FundamentalGroup (complement n) (base n),
      (∀ c, M'.hom (Φ c) = tieHom (Path.Homotopic.Quotient.mk u')
        (θ (tieHom (Path.Homotopic.Quotient.mk u.symm) (M.hom c)))) ∧
      ∀ k, ∃ d, Φ (endWord (M.endEquiv k)) =
        d * endWord (M.endEquiv k) ^ ((η k * M.sign k * M'.sign k : ℤˣ) : ℤ) * d⁻¹ := by
  let θ₁ := (tieHom (Path.Homotopic.Quotient.mk u')).comp
    (θ.comp ((tieHom (Path.Homotopic.Quotient.mk u.symm)).comp M.hom))
  have hθ₁ : ∀ c, θ₁ c ∈ M'.hom.range := fun c => by
    obtain ⟨p, hp, hc⟩ := M.mem_range_hom_iff.1 ⟨c, rfl⟩
    have hus : ∀ t, u.symm t ∈ coreCompl e := symm_apply_mem hu
    obtain ⟨p', hp', hθ⟩ := hB ((u.symm.trans p).trans u.symm.symm)
      (trans_apply_mem (trans_apply_mem hus hp) (symm_apply_mem hus))
    refine M'.mem_range_hom_iff.2 ⟨(u'.trans p').trans u'.symm,
      trans_apply_mem (trans_apply_mem hu' hp') (symm_apply_mem hu'), ?_⟩
    rw [← tieHom_fromPath] at hθ
    rw [← tieHom_fromPath, ← hθ, hc]
    rfl
  let Φ : FundamentalGroup (complement n) (base n) →* FundamentalGroup (complement n) (base n) :=
    (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp (θ₁.codRestrict M'.hom.range hθ₁)
  have hΦ : ∀ c, M'.hom (Φ c) = θ₁ c := fun c =>
    MonoidHom.apply_ofInjective_symm hinj ⟨θ₁ c, hθ₁ c⟩
  refine ⟨Φ, hΦ, fun k => ?_⟩
  obtain ⟨r, r', hr, hr', hθ⟩ := hC k
  obtain ⟨d, hdr⟩ := M.exists_hom_eq_tie he hd k (u.trans r) (trans_apply_mem hu hr)
  obtain ⟨d', hdr'⟩ := M'.exists_hom_eq_tie he' hd' k (u'.trans r')
    (trans_apply_mem hu' hr')
  rw [hE] at hdr'
  set W := endWord (M.endEquiv k)
  have hUU : (Path.Homotopic.Quotient.mk u.symm).trans (Path.Homotopic.Quotient.mk (u.trans r)) =
      Path.Homotopic.Quotient.mk r := by
    rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have h1 : θ₁ (d * W * d⁻¹) =
      M'.hom ((d' * W * d'⁻¹) ^ ((η k * M.sign k * M'.sign k : ℤˣ) : ℤ)) := by
    simp only [θ₁, MonoidHom.comp_apply]
    rw [hdr, map_zpow (tieHom _), tie_tie, hUU, map_zpow θ, hθ,
      ← zpow_mul, map_zpow (tieHom _), tie_tie, map_zpow M'.hom, hdr',
      Path.Homotopic.Quotient.mk_trans, ← zpow_mul]
    congr 1
    rcases Int.units_eq_one_or (η k) with a | a <;> rcases Int.units_eq_one_or (M.sign k) with b | b
      <;> rcases Int.units_eq_one_or (M'.sign k) with c | c <;> simp [a, b, c]
  have h2 := hinj ((hΦ _).trans h1)
  refine ⟨(Φ d)⁻¹ * d', ?_⟩
  rw [map_mul, map_mul, map_inv, conj_zpow] at h2
  rw [mul_inv_rev, inv_inv,
    show Φ W = (Φ d)⁻¹ * (Φ d * Φ W * (Φ d)⁻¹) * Φ d by group, h2]
  group

end PlanarModel

end PlanarMatching

end

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace PlanarMatching

open AxisPunctures

namespace PlanarModel

variable {S S' : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S']
  [T2Space S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {g n : ℕ} {e : Fin g → ℝ × ℝ → S} {e' : Fin g → ℝ × ℝ → S'}

/-- Models in which a homomorphism respecting complements and sides is a move of the plane. -/
theorem exists_matched (M : PlanarModel e n) (M₀ : PlanarModel e' n)
    (hE : M₀.endEquiv = M.endEquiv) (hinj : ∀ M' : PlanarModel e' n, Injective M'.hom)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (hc : IsConnected (coreCompl e)) (he' : ∀ i, IsAnnularBand (𝓡 2) (e' i))
    (hd' : Pairwise (Disjoint on fun i => range (e' i))) (hc' : IsConnected (coreCompl e'))
    {x : S} {x' : S'} (hx : x ∈ coreCompl e) (hx' : x' ∈ coreCompl e')
    (θ : FundamentalGroup S x →* FundamentalGroup S' x')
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
    ∃ (M' : PlanarModel e' n) (h : PlaneMove n) (u : Path (M.chart (base n)) x)
      (u' : Path (M'.chart (base n)) x') (G : FundamentalGroup S' (M'.chart (base n))),
      M'.endEquiv = M.endEquiv ∧ (∀ k, M'.sign k = η k * M.sign k) ∧
      (∀ k, h.perm k = k ∧ h.sign k = 1) ∧
      (∀ t, u t ∈ coreCompl e) ∧ (∀ t, u' t ∈ coreCompl e') ∧ G ∈ M'.hom.range ∧
      ∀ c, tieHom (Path.Homotopic.Quotient.mk u')
          (θ (tieHom (Path.Homotopic.Quotient.mk u.symm) (M.hom c))) =
        G * M'.hom (h.hom c) * G⁻¹ := by
  have hb : ∀ N : PlanarModel e' n, N.chart (base n) ∈ coreCompl e' :=
    fun N => N.mapsTo_toFun (base n).2
  obtain ⟨u, hu⟩ := exists_path_coreCompl he hc (M.mapsTo_toFun (base n).2) hx
  -- the senses agree at all ends
  have hconst : ∀ M' : PlanarModel e' n, M'.endEquiv = M.endEquiv →
      ∃ c : ℤˣ, ∀ k, η k * M.sign k * M'.sign k = c := fun M' hM' => by
    obtain ⟨u', hu'⟩ := exists_path_coreCompl he' hc' (hb M') hx'
    obtain ⟨Φ, -, hΦ⟩ := M.exists_endHom M' hM' (hinj M') he hd he' hd' θ hB hC u hu u' hu'
    refine ⟨η (M.endEquiv.symm none) * M.sign (M.endEquiv.symm none) *
      M'.sign (M.endEquiv.symm none), fun k => ?_⟩
    have h := units_eq_of_endWord Φ (ε := fun l => η (M.endEquiv.symm l) *
      M.sign (M.endEquiv.symm l) * M'.sign (M.endEquiv.symm l)) (fun l => by
        simpa using hΦ (M.endEquiv.symm l)) (M.endEquiv k)
    simpa using h
  obtain ⟨M', hM', hsign⟩ : ∃ M' : PlanarModel e' n, M'.endEquiv = M.endEquiv ∧
      ∀ k, η k * M.sign k * M'.sign k = 1 := by
    obtain ⟨c, hcst⟩ := hconst M₀ hE
    rcases Int.units_eq_one_or c with rfl | rfl
    · exact ⟨M₀, hE, hcst⟩
    · exact ⟨M₀.reflect, hE, fun k => by rw [sign_reflect, mul_neg, hcst, neg_neg]⟩
  obtain ⟨u', hu'⟩ := exists_path_coreCompl he' hc' (hb M') hx'
  obtain ⟨Φ, hhom, hΦ⟩ := M.exists_endHom M' hM' (hinj M') he hd he' hd' θ hB hC u hu u' hu'
  have hΦ' : ∀ l, ∃ d, Φ (endWord l) = d * endWord l * d⁻¹ := fun l => by
    obtain ⟨d, hd⟩ := hΦ (M.endEquiv.symm l)
    rw [hsign, Equiv.apply_symm_apply, Units.val_one, zpow_one] at hd
    exact ⟨d, hd⟩
  obtain ⟨g₀, hg₀⟩ := hΦ' none
  obtain ⟨h, G, hps, hh⟩ := exists_planeMove Φ (fun k => hΦ' (some k)) (g₀ := g₀)
    (by rw [prod_lasso]; exact hg₀)
  refine ⟨M', h, u, u', M'.hom G, hM', fun k => ?_, hps, hu, hu', ⟨G, rfl⟩,
    fun c => ?_⟩
  · have := hsign k
    rw [mul_eq_one_iff_inv_eq, Int.units_inv_eq_self] at this
    exact this.symm
  · rw [← hhom, hh, map_mul, map_mul, map_inv]

end PlanarModel

end PlanarMatching

end
