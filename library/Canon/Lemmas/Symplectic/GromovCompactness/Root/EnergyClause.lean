/-
The energy clause of Gromov convergence for a root with trees of bubbles.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Disc
import Canon.Lemmas.Symplectic.GromovCompactness.Root.NodeEnergy
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Join

/-!
# The energies at the nodes of the limit of a sequence of discs

The part of the disc that a parameter carries into a ball about a node is, in the reading of the
disc on the half plane, the image of the ball read on the side of the vertex.  Its area is
therefore the energy of the maps seen there, and so the limits of these areas are, as the radius
shrinks, the energies of the two branches of the edge.

## Main results

* `Symplectic.GromovCompactness.area_chartBall`: areas as energies on the half plane.
* `Symplectic.GromovCompactness.exists_areaLimit_point`, `exists_areaLimit_infty`: the two ends
  of an edge at one vertex.
* `PointTrees.energy_clause`: the energy clause for all edges of a limit.
-/

open Set Filter Metric MeasureTheory JHolomorphic Matrix
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **Areas as energies.**  The area of the disc on the part carried into a ball about a node is
the energy on the image of the ball read on the half plane, and the rest is on the image of the
complement. -/
theorem area_chartBall (h : IsCurveSetting L e Ω J) {k : Option ℕ} {u : ℂ → X}
    (hσ : σ.IsTamed (J k))
    (hΩσ : ∀ (x : X) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hu : IsDisc (J k) L u) {G P : GL (Fin 2) ℂ} (hG : MapsHalfSphere G) {S : Set (ℝ × ℝ)}
    {c : ℝ × ℝ} {r : ℝ} (hr : r ≠ 0)
    (hP : ∀ y : OnePoint ℂ, P • y = G • planeFrame c r • sideChart S • y)
    (x : OnePoint ℂ) (ε : ℝ) :
    σ.area u {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ P⁻¹ • (z : OnePoint ℂ) ∈ nodeBall x ε} =
        (energyOn Ω e halfPlane (fun z => reparametrise u G (planePoint z))
          (affineMap c r '' chartBall S x ε)).toReal ∧
      σ.area u {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ P⁻¹ • (z : OnePoint ℂ) ∈ nodeBall x ε} =
        σ.area u (closedBall 0 1) -
          (energyOn Ω e halfPlane (fun z => reparametrise u G (planePoint z))
            (affineMap c r '' (chartBall S x ε)ᶜ)).toReal := by
  set v : ℝ × ℝ → X := fun z => reparametrise u G (planePoint z)
  set A' : Set ℂ := {z : ℂ | P⁻¹ • (z : OnePoint ℂ) ∈ nodeBall x ε} with hA'
  have hA'm : MeasurableSet A' := ((isOpen_nodeBall x ε).preimage
    ((OnePoint.continuous_gl_smul P⁻¹).comp OnePoint.continuous_coe)).measurableSet
  set T : Set ℂ → Set (ℝ × ℝ) := fun A => Complex.equivRealProdCLM.symm ⁻¹' (mobiusMap G ⁻¹' A)
  have hbij : Function.Bijective (affineMap c r) :=
    coe_affineHomeomorph (c := c) hr ▸ (affineHomeomorph c hr).bijective
  -- on the half plane the part is the image of the ball
  have hmem : ∀ y ∈ halfPlane, y ∈ T A' ↔ y ∈ affineMap c r '' chartBall S x ε := by
    intro y hy
    obtain ⟨ζ, rfl⟩ := hbij.2 y
    rw [hbij.1.mem_set_image]
    have hd := hG.denom_ne_zero (mem_halfPlane_iff_re.1 hy)
    have hkey : P⁻¹ • ((mobiusMap G (Complex.equivRealProdCLM.symm (affineMap c r ζ)) : ℂ) :
        OnePoint ℂ) = sideChart S • planePoint ζ := by
      rw [inv_smul_eq_iff, coe_mobiusMap hd, hP, ← sideChart_inv_smul S (planePoint ζ),
        smul_inv_smul, planeFrame_smul_planePoint hr]
      rfl
    simp only [T, A', mem_preimage, mem_ofPred_eq, hkey, chartBall]
  have hhalf : IsSideSet halfPlane := IsCurveSide.isSideSet (Or.inr rfl)
  have hE : ∀ {A : Set ℂ}, MeasurableSet A → energyOn Ω e halfPlane v (T A) =
      ENNReal.ofReal (σ.area u (closedBall 0 1 ∩ A)) ∧ 0 ≤ σ.area u (closedBall 0 1 ∩ A) :=
    fun hA => energyOn_discReading h.target.contMDiff h.continuous_form h.form_self hΩσ hσ hu
      (h.sq_apply k) hG hA
  have hset : {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ P⁻¹ • (z : OnePoint ℂ) ∈ nodeBall x ε} =
      closedBall 0 1 ∩ A' := rfl
  have himA : energyOn Ω e halfPlane v (affineMap c r '' chartBall S x ε) =
      energyOn Ω e halfPlane v (T A') := by
    unfold energyOn
    congr 2
    ext y
    exact and_congr_right fun hy => (hmem y hy).symm
  have himAc : energyOn Ω e halfPlane v (affineMap c r '' (chartBall S x ε)ᶜ) =
      energyOn Ω e halfPlane v (T A'ᶜ) := by
    unfold energyOn
    congr 2
    ext y
    refine and_congr_right fun hy => ?_
    rw [image_compl_eq hbij]
    exact (not_congr (hmem y hy)).symm
  have hT : MeasurableSet (T A') :=
    ((measurable_mobiusMap G) hA'm).preimage Complex.equivRealProdCLM.symm.continuous.measurable
  obtain ⟨h1, h1'⟩ := hE hA'm
  obtain ⟨h2, h2'⟩ := hE hA'm.compl
  obtain ⟨h0, h0'⟩ := hE MeasurableSet.univ
  rw [inter_univ] at h0 h0'
  have hsplit : energyOn Ω e halfPlane v (T univ) =
      energyOn Ω e halfPlane v (T A') + energyOn Ω e halfPlane v (T A'ᶜ) := by
    rw [show T univ = univ by simp [T], show T A'ᶜ = (T A')ᶜ from rfl,
      ← energyMeasure_apply_of_subset (Ω := Ω) (e := e) (S := halfPlane) v (D := univ)
        MeasurableSet.univ (subset_univ _),
      ← energyMeasure_apply_of_subset v (D := univ) hT (subset_univ _),
      ← energyMeasure_apply_of_subset v (D := univ) hT.compl (subset_univ _),
      measure_add_measure_compl hT]
  rw [h0, h1, h2, ← ENNReal.ofReal_add h1' h2',
    ENNReal.ofReal_eq_ofReal_iff h0' (add_nonneg h1' h2')] at hsplit
  rw [hset, himA, himAc, h1, h2, ENNReal.toReal_ofReal h1', ENNReal.toReal_ofReal h2']
  exact ⟨rfl, by linarith⟩

/-- The data at one vertex: the side `S` seen at the centres `c` and scales `r` of the readings
`V` on the half plane, with the limit and its points. -/
structure IsVertexLimit (L : Set X) (e : X → W) (Ω : X → W →L[ℝ] W →L[ℝ] ℝ)
    (J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (V : ℕ → ℝ × ℝ → X)
    (S : Set (ℝ × ℝ)) (c : ℕ → ℝ × ℝ) (r : ℕ → ℝ) (w : ℝ × ℝ → X) (B : Finset (ℝ × ℝ))
    (mass : ℝ × ℝ → ℝ) : Prop where
  /-- It is a side. -/
  side : IsCurveSide S
  /-- The scales are positive. -/
  scale_pos : ∀ k, 0 < r k
  /-- Squares eventually match the side. -/
  eventually_match : ∀ R : ℝ, ∀ᶠ k in atTop, ∀ ζ ∈ ball (0 : ℝ × ℝ) R,
    affineMap (c k) (r k) ζ ∈ halfPlane ↔ ζ ∈ S
  /-- The limit is a curve. -/
  holomorphic : IsHolomorphicOn L J₀ S univ w
  /-- It has finite energy. -/
  energy_ne_top : energyOn Ω e S w univ ≠ ⊤
  /-- The maps seen converge to it off the points. -/
  tendsto : TendstoSmoothlyOn e S (B : Set (ℝ × ℝ))ᶜ (fun k => V k ∘ affineMap (c k) (r k)) w
  /-- The amounts concentrate at the points. -/
  hasMassAt : ∀ z ∈ B, HasMassAt Ω e S (fun k => V k ∘ affineMap (c k) (r k)) z (mass z)

section Vertex

variable {u : ℕ → ℂ → X} {κ : ℕ → Option ℕ} {G P : ℕ → GL (Fin 2) ℂ} {S : Set (ℝ × ℝ)}
  {c : ℕ → ℝ × ℝ} {r : ℕ → ℝ} {w : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The domains of the maps seen at a vertex. -/
private theorem IsVertexLimit.eventually_subset {V : ℕ → ℝ × ℝ → X}
    {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hl : IsVertexLimit L e Ω J₀ V S c r w B mass) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∀ᶠ k in atTop, K ⊆ interior {ζ | affineMap (c k) (r k) ζ ∈ halfPlane ↔ ζ ∈ S} := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  filter_upwards [hl.eventually_match R] with k hk
  exact hR.trans (interior_maximal hk isOpen_ball)

/-- The maps seen at a vertex are curves on their domains. -/
private theorem isHolomorphicOn_seen (h : IsCurveSetting L e Ω J) (hu : ∀ k, IsDisc (J (κ k)) L (u k))
    (hG : ∀ k, MapsHalfSphere (G k))
    (hl : IsVertexLimit L e Ω (J none) (fun k z => reparametrise (u k) (G k) (planePoint z)) S c r w
      B mass) (k : ℕ) :
    IsHolomorphicOn L (J (κ k)) S
      (interior {ζ | affineMap (c k) (r k) ζ ∈ halfPlane ↔ ζ ∈ S})
      ((fun z => reparametrise (u k) (G k) (planePoint z)) ∘ affineMap (c k) (r k)) :=
  (isHolomorphicOn_discReading (hu k) (h.sq_apply _) (hG k)).comp_affine (hl.scale_pos k).ne'
    isOpen_interior (mapsTo_univ _ _) fun _ hζ => (interior_subset hζ :)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The energy seen at a vertex on a part of the domain. -/
private theorem energyOn_seen
    (hl : IsVertexLimit L e Ω (J none) (fun k z => reparametrise (u k) (G k) (planePoint z)) S c r w
      B mass) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∀ᶠ k in atTop, energyOn Ω e halfPlane (fun z => reparametrise (u k) (G k) (planePoint z))
        (affineMap (c k) (r k) '' A) =
      energyOn Ω e S ((fun z => reparametrise (u k) (G k) (planePoint z)) ∘ affineMap (c k) (r k))
        A := by
  filter_upwards [hl.eventually_subset hAb.isCompact_closure] with k hk
  exact (energyOn_comp_affine (hl.scale_pos k) isOpen_interior
    (fun _ hζ => (interior_subset hζ :)) (IsCurveSide.isSideSet (Or.inr rfl)).uniqueDiffOn
    hl.side.isSideSet.uniqueDiffOn hl.side.isSideSet.isClosed.measurableSet hA
    (subset_closure.trans hk)).symm

variable (h : IsCurveSetting L e Ω J) (hσ : ∀ k, σ.IsTamed (J (κ k)))
  (hΩσ : ∀ (x : X) (ξ η : TangentSpace 𝓘(ℝ, E) x),
    Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
  (hu : ∀ k, IsDisc (J (κ k)) L (u k)) (hG : ∀ k, MapsHalfSphere (G k))
  (hl : IsVertexLimit L e Ω (J none) (fun k z => reparametrise (u k) (G k) (planePoint z)) S c r w
    B mass)
  (hP : ∀ k (y : OnePoint ℂ), P k • y = G k • planeFrame (c k) (r k) • sideChart S • y)

include h hσ hΩσ hu hG hl hP

/-- **The area about a node towards a child** has the amount of that point as its limit. -/
theorem exists_areaLimit_point {z : ℝ × ℝ} (hz : z ∈ B) :
    ∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ,
      (∀ ε ∈ Ioo 0 ε₀, Tendsto (fun k => σ.area (u k) {y : ℂ | y ∈ closedBall (0 : ℂ) 1 ∧
        (P k)⁻¹ • (y : OnePoint ℂ) ∈ nodeBall (sideChart S • planePoint z) ε}) atTop (𝓝 (m ε))) ∧
      Tendsto m (𝓝[>] 0) (𝓝 (mass z)) :=
  exists_nodeEnergy_point h hl.side.isSideSet (isHolomorphicOn_seen h hu hG hl)
    (fun _ hK => hl.eventually_subset hK) hl.holomorphic hl.energy_ne_top hl.tendsto hl.hasMassAt hz
    fun ε _ hb => (energyOn_seen hl (isOpen_chartBall S _ ε).measurableSet hb).mono fun k hk =>
      (area_chartBall h (hσ k) hΩσ (hu k) (hG k) (hl.scale_pos k).ne' (hP k) _ ε).1.trans
        (congrArg ENNReal.toReal hk)

/-- **The area about the node towards the parent** has what is left of the total as its limit. -/
theorem exists_areaLimit_infty {T : ℝ}
    (htotal : Tendsto (fun k => σ.area (u k) (closedBall 0 1)) atTop (𝓝 T)) :
    ∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ,
      (∀ ε ∈ Ioo 0 ε₀, Tendsto (fun k => σ.area (u k) {y : ℂ | y ∈ closedBall (0 : ℂ) 1 ∧
        (P k)⁻¹ • (y : OnePoint ℂ) ∈ nodeBall (sideChart S • OnePoint.infty) ε}) atTop (𝓝 (m ε))) ∧
      Tendsto m (𝓝[>] 0)
        (𝓝 (T - ((energyOn Ω e S w univ).toReal + ∑ z ∈ B, mass z))) :=
  exists_nodeEnergy_infty h hl.side.isSideSet (isHolomorphicOn_seen h hu hG hl)
    (fun _ hK => hl.eventually_subset hK) hl.holomorphic hl.energy_ne_top hl.tendsto hl.hasMassAt
    htotal fun ε hε => (energyOn_seen hl (isOpen_chartBall S _ ε).measurableSet.compl
      (isCompact_compl_chartBall S hε).isBounded).mono fun k hk =>
        (area_chartBall h (hσ k) hΩσ (hu k) (hG k) (hl.scale_pos k).ne' (hP k) _ ε).2.trans
          (congrArg (fun t : ℝ≥0∞ => _ - t.toReal) hk)

end Vertex

namespace PointTrees

variable {ħ : ℝ} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}
  (T : PointTrees L e Ω (J none) ħ v w B mass)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A vertex of a tree as a vertex limit of the readings on the half plane. -/
theorem isVertexLimit (he : Topology.IsInducing e) (hB : (B : Set (ℝ × ℝ)) ⊆ halfPlane) (z : B)
    (i : (T z).vertex) :
    IsVertexLimit L e Ω (J none) v ((T z).side i) (fun k => affineMap z.1 1 ((T z).centre i k))
      ((T z).scale i) ((T z).limit i) ((T z).points i) ((T z).pointMass i) := by
  have hcomp : (fun k => v k ∘ affineMap (affineMap z.1 1 ((T z).centre i k)) ((T z).scale i k)) =
      fun k => (v k ∘ affineMap z.1 1) ∘ affineMap ((T z).centre i k) ((T z).scale i k) := by
    funext k
    rw [Function.comp_assoc, affineMap_comp_affineMap, one_mul]
  obtain ⟨hol, hE, -⟩ := (T z).limit_spec he i
  refine ⟨(T z).isCurveSide i, (T z).scale_pos i, fun R => ?_, hol, hE, hcomp ▸ (T z).tendsto i,
    fun a ha => hcomp ▸ (T z).hasMassAt i ha⟩
  have hnn : 0 ≤ z.1.1 := (hB z.2).1
  obtain ⟨htc, hts⟩ := (T z).tendsto_centre_scale i
  have hlim : Tendsto (fun k => ‖(T z).centre i k‖ + (T z).scale i k * R) atTop (𝓝 0) := by
    simpa using htc.norm.add (hts.mul_const R)
  have hsmall : ∀ᶠ k in atTop, z.1.1 ≠ 0 → ‖(T z).centre i k‖ + (T z).scale i k * R < z.1.1 := by
    by_cases hz : z.1.1 = 0
    · exact Eventually.of_forall fun k hk => absurd hz hk
    · exact (hlim.eventually_lt_const (lt_of_le_of_ne hnn (Ne.symm hz))).mono fun k hk _ => hk
  filter_upwards [(T z).eventually_mem_side i R, hsmall] with k hk hk' ζ hζ
  rw [← hk ζ hζ, show affineMap (affineMap z.1 1 ((T z).centre i k)) ((T z).scale i k) ζ =
    affineMap z.1 1 (affineMap ((T z).centre i k) ((T z).scale i k) ζ) by
      simp [affineMap, add_assoc]]
  set p := affineMap ((T z).centre i k) ((T z).scale i k) ζ
  have hp : (affineMap z.1 1 p).1 = z.1.1 + p.1 := by simp [affineMap]
  by_cases hz : z.1.1 = 0
  · rw [nodeSide_eq_halfPlane_iff.2 hz]
    simp [halfPlane, hz, affineMap, p]
  · have hbound : ‖p‖ ≤ ‖(T z).centre i k‖ + (T z).scale i k * R := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg ((T z).scale_pos i k).le]
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hζ).le ((T z).scale_pos i k).le
    have hp1 : |p.1| ≤ ‖p‖ := le_trans (le_of_eq (Real.norm_eq_abs _).symm) (norm_fst_le p)
    have hin : affineMap z.1 1 p ∈ halfPlane := by
      refine ⟨?_, trivial⟩
      rw [mem_Ici, hp]
      linarith [hk' hz, neg_abs_le p.1]
    rw [nodeSide, if_neg hz]
    exact iff_of_true hin trivial

open Classical in
/-- **The energy clause.**  Along every edge of the joined components the areas about the two
ends of the node tend, as the radius shrinks, to the energies of the two branches. -/
theorem energy_clause {q : X} {hB : (B : Set (ℝ × ℝ)) ⊆ halfPlane} {u : ℕ → ℂ → X}
    {κ : ℕ → Option ℕ} {g : ℕ → GL (Fin 2) ℂ} (h : IsCurveSetting L e Ω J)
    (hσ : ∀ k, σ.IsTamed (J (κ k)))
    (hΩσ : ∀ (x : X) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hu : ∀ k, IsDisc (J (κ k)) L (u k)) (hg : ∀ k, IsDiscAutomorphism (g k))
    (hv : ∀ k y, v k y = reparametrise (u k) (g k * cayleyGL) (planePoint y))
    (hw : IsHolomorphicOn L (J none) halfPlane univ w)
    (hwfin : energyOn Ω e halfPlane w univ ≠ ⊤)
    (hconv : TendstoSmoothlyOn e halfPlane (B : Set (ℝ × ℝ))ᶜ v w)
    (hmass : ∀ z ∈ B, HasMassAt Ω e halfPlane v z (mass z))
    (htotal : Tendsto (fun k => σ.area (u k) (closedBall 0 1)) atTop
      (𝓝 ((energyOn Ω e halfPlane w univ).toReal + ∑ z ∈ B, mass z))) :
    letI := (T.data q hB).fintype
    ∀ x, x ≠ (T.data q hB).root →
      (∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ,
        (∀ ε ∈ Ioo 0 ε₀, Tendsto (fun k => σ.area (u k) {y : ℂ | y ∈ closedBall (0 : ℂ) 1 ∧
          (T.param g (T.parentFn x) k)⁻¹ • (y : OnePoint ℂ) ∈ nodeBall (T.downNode x) ε}) atTop
            (𝓝 (m ε))) ∧
          Tendsto m (𝓝[>] 0) (𝓝 (∑ y with IsBelow T.parentFn none x y, T.energy y))) ∧
      ∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ,
        (∀ ε ∈ Ioo 0 ε₀, Tendsto (fun k => σ.area (u k) {y : ℂ | y ∈ closedBall (0 : ℂ) 1 ∧
          (T.param g x k)⁻¹ • (y : OnePoint ℂ) ∈ nodeBall (T.upNode x) ε}) atTop (𝓝 (m ε))) ∧
          Tendsto m (𝓝[>] 0) (𝓝 (∑ y with ¬IsBelow T.parentFn none x y, T.energy y)) := by
  let := (T.data q hB).fintype
  rintro (_ | ⟨z, i⟩) hx
  · exact absurd rfl hx
  have hG : ∀ k, MapsHalfSphere (g k * cayleyGL) := fun k => mapsHalfSphere_mul_cayleyGL (hg k)
  obtain rfl : v = fun k y => reparametrise (u k) (g k * cayleyGL) (planePoint y) :=
    funext fun k => funext (hv k)
  have hroot : IsVertexLimit L e Ω (J none)
      (fun k y => reparametrise (u k) (g k * cayleyGL) (planePoint y)) halfPlane (fun _ => 0)
      (fun _ => 1) w B mass := by
    have hid : affineMap (0 : ℝ × ℝ) 1 = id := funext fun y => by simp [affineMap]
    exact ⟨Or.inr rfl, fun _ => one_pos,
      fun R => Eventually.of_forall fun k ζ _ => by simp [affineMap], hw, hwfin,
      by simpa [hid] using hconv, fun a ha => by simpa [hid] using hmass a ha⟩
  have hvert := fun j : (T z).vertex =>
    T.isVertexLimit h.target.isClosedEmbedding.isInducing hB z j
  have hP : ∀ (j : (T z).vertex) k (y : OnePoint ℂ), T.param g (some ⟨z, j⟩) k • y =
      (g k * cayleyGL) • planeFrame (affineMap z.1 1 ((T z).centre j k)) ((T z).scale j k) •
        sideChart ((T z).side j) • y := fun j k y => by
    have hmul := planeFrame_mul (c := z.1) (c' := (T z).centre j k) one_ne_zero
      ((T z).scale_pos j k).ne'
    rw [one_mul] at hmul
    simp only [param, Option.elim_some, BubbleTree.param, mul_smul, ← hmul]
  have hP0 : ∀ k (y : OnePoint ℂ), T.param g none k • y =
      (g k * cayleyGL) • planeFrame 0 1 • sideChart halfPlane • y := fun k y => by
    have hid : planeFrame (0 : ℝ × ℝ) 1 • sideChart halfPlane • y = sideChart halfPlane • y := by
      generalize sideChart halfPlane • y = p
      induction p using OnePoint.rec with
      | infty => rw [planeFrame_eq one_ne_zero, affineGL_smul_infty]
      | coe a => rw [planeFrame_eq one_ne_zero, affineGL_smul_coe]; simp
    rw [hid, sideChart_halfPlane, mul_smul, cayleyGL_smul_smul]
    rfl
  refine ⟨?_, ?_⟩
  · -- the end at the parent
    rw [← T.sum_below_energy (q := q) (hB := hB) z i]
    rcases eq_or_ne i (T z).root with rfl | hi
    · rw [T.parentFn_root, T.downNode_root, (T z).mass_root,
        show cayleyGL • planePoint z.1 = sideChart halfPlane • planePoint z.1 by
          rw [sideChart_halfPlane]]
      exact exists_areaLimit_point h hσ hΩσ hu hG hroot hP0 z.2
    · rw [T.parentFn_some hi, T.downNode_some hi]
      have hp := (T z).parent_eq_some hi
      rw [← (T z).pointMass_attach i _ hp]
      exact exists_areaLimit_point h hσ hΩσ hu hG (hvert _) (hP _) ((T z).attach_mem i _ hp)
  · -- the end at the vertex
    have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y => IsBelow T.parentFn none (some ⟨z, i⟩) y) T.energy
    rw [T.sum_energy (q := q) (hB := hB), ← T.sum_below_energy (q := q) (hB := hB) z i] at hsum
    rw [eq_sub_of_add_eq' hsum, ((T z).node_data i).2]
    exact exists_areaLimit_infty h hσ hΩσ hu hG (hvert i) (hP i) htotal

end PointTrees

end Symplectic.GromovCompactness
