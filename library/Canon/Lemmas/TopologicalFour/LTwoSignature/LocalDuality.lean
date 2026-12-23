/-
Rational cochains supported in a chart cell of a closed topological manifold.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionChart
import Canon.Lemmas.Duality.ConvexChartHomology
import Canon.Lemmas.Duality.DirectedUnion
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.Manifold.ChartSign

/-!
# Cohomology with supports in a chart cell

A *cell* of a space `X` is a compact subset of the source of a chart to `ℝᵈ⁺¹` with convex image.
For a cycle `z` of degree `d + 1` which generates the local homology at every point, a rational
cocycle supported in a cell `K`, that is vanishing on the simplices which miss `K`, is the
coboundary of a cochain supported in `K` unless its degree is `d + 1`, and in that degree as soon
as its value on `z` is zero; the value `1` occurs.  These are the local inputs of Poincaré
duality on chains with control on supports.

## Main results

* `TopologicalFour.LTwo.exists_cell_superset`: small sets lie in small cells.
* `TopologicalFour.LTwo.IsCell.exists_eq_coboundary`: no cohomology off the top degree.
* `TopologicalFour.LTwo.IsCell.exists_eq_coboundary_of_value_eq_zero`,
  `TopologicalFour.LTwo.IsCell.exists_cocycle_value_eq_one`: the top degree.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

noncomputable section

namespace TopologicalFour.LTwo

variable {X : Type} [TopologicalSpace X]

/-- A nonempty compact subset of the source of some chart with values in `ℝⁿ` whose image is
convex. -/
def IsCell (n : ℕ) (K : Set X) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
    K ⊆ Φ.source ∧ Convex ℝ (Φ '' K)

/-- The cycle `z` generates the local homology at every point. -/
def IsLocallyGenerating {n : ℕ} (z : singularChain X n) : Prop :=
  singularChainBoundary X n z = 0 ∧ ∀ (x : X) (c : singularChain X n),
    singularChainBoundary X n c ∈ singularChainsIn X {x}ᶜ (n - 1) →
      ∃ m : ℤ, HomologousRel {x}ᶜ c (m • z)

/-- Small subsets of a compact metric manifold lie in small cells. -/
theorem exists_cell_superset {Y : Type} [MetricSpace Y] [CompactSpace Y] {n : ℕ}
    (hY : ∀ x : Y, ∃ Φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : Set Y, A.Nonempty → (∀ a ∈ A, ∀ b ∈ A, dist a b < δ) →
      ∃ K, IsCell n K ∧ A ⊆ K ∧ ∀ a ∈ K, ∀ b ∈ K, dist a b < ε := by
  have key : ∀ x : Y, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
      ∃ K, IsCell n K ∧ U ⊆ K ∧ ∀ a ∈ K, ∀ b ∈ K, dist a b < ε := fun x => by
    obtain ⟨Φ, hx⟩ := hY x
    have hn : Φ.target ∩ Φ.symm ⁻¹' Metric.ball x (ε / 2) ∈ nhds (Φ x) :=
      (Φ.symm.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨Φ.map_source hx, by simp [Φ.left_inv hx, hε]⟩
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
    refine ⟨Φ.source ∩ Φ ⁻¹' Metric.ball (Φ x) r, Φ.isOpen_inter_preimage Metric.isOpen_ball,
      ⟨hx, Metric.mem_ball_self hr⟩, Φ.symm '' Metric.closedBall (Φ x) r,
      ⟨(Metric.nonempty_closedBall.2 hr.le).image _,
        (isCompact_closedBall _ _).image_of_continuousOn
          (Φ.continuousOn_symm.mono fun y hy => (hsub hy).1), Φ, ?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact Φ.map_target (hsub hy).1
    · rw [Set.image_image, Set.image_congr fun y hy => Φ.right_inv (hsub hy).1, Set.image_id']
      exact convex_closedBall _ _
    · exact fun y hy => ⟨Φ y, Metric.ball_subset_closedBall hy.2, Φ.left_inv hy.1⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      calc dist (Φ.symm a) (Φ.symm b) ≤ dist (Φ.symm a) x + dist (Φ.symm b) x :=
            dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hsub ha).2 (hsub hb).2
        _ = ε := add_halves ε
  choose U hU hxU K hK hUK hKε using key
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (s := univ) isCompact_univ hU
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  refine ⟨δ, hδ, fun A ⟨a, ha⟩ hA => ?_⟩
  obtain ⟨x, hx⟩ := hcov a (mem_univ a)
  exact ⟨K x, hK x, fun b hb => hUK x (hx (Metric.mem_ball'.2 (hA a ha b hb))), hKε x⟩

/-- A cocycle vanishing on the chains in `S` takes equal values on chains homologous relative to
`S`. -/
theorem value_eq_of_homologousRel {n : ℕ} {ω : singularCochain X ℚ n} {S : Set X}
    (hω : singularCoboundary ℚ X ℚ n ω = 0) (hS : IsVanishingOn ω S) {c c' : singularChain X n}
    (h : HomologousRel S c c') :
    Finsupp.linearCombination ℤ ω c = Finsupp.linearCombination ℤ ω c' := by
  obtain ⟨w, u, hu, hw⟩ := h
  have h1 := congrArg (Finsupp.linearCombination ℤ ω) hw
  have h0 : Finsupp.linearCombination ℤ (0 : singularCochain X ℚ (n + 1)) w = 0 := by
    simp
  rw [← linearCombination_singularCoboundary_eq (R := ℚ), hω, h0, map_sub, map_sub,
    hS.linearCombination_eq_zero hu, sub_zero] at h1
  exact (sub_eq_zero.1 h1.symm).symm

/-- A rational cochain vanishing on the simplices in `S` and on the cycles relative to `S` is the
coboundary of a cochain vanishing on the simplices in `S`. -/
theorem exists_eq_coboundary_of_forall_value_eq_zero {k : ℕ} {S : Set X}
    (ω : singularCochain X ℚ (k + 1))
    (h : ∀ c, singularChainBoundary X (k + 1) c ∈ singularChainsIn X S k →
      Finsupp.linearCombination ℤ ω c = 0) :
    ∃ β : singularCochain X ℚ k, IsVanishingOn β S ∧ singularCoboundary ℚ X ℚ k β = ω := by
  let f : singularChain X (k + 1) × singularChainsIn X S k →ₗ[ℤ] singularChain X k :=
    (singularChainBoundary X (k + 1)).coprod (singularChainsIn X S k).subtype
  let φ : singularChain X (k + 1) × singularChainsIn X S k →ₗ[ℤ] ℚ :=
    (Finsupp.linearCombination ℤ ω).comp (LinearMap.fst ℤ _ _)
  have hker : LinearMap.ker f ≤ LinearMap.ker φ := fun p hp =>
    h p.1 (by
      have h0 := LinearMap.mem_ker.1 hp
      rw [LinearMap.coprod_apply] at h0
      rw [eq_neg_of_add_eq_zero_left h0]
      exact Submodule.neg_mem _ p.2.2)
  obtain ⟨β, hβ⟩ := exists_cochain_linearCombination_eq (LinearMap.range f)
    (((LinearMap.ker f).liftQ φ hker).comp f.quotKerEquivRange.symm.toLinearMap)
  have hf : ∀ p, Finsupp.linearCombination ℤ β (f p) = φ p := fun p => by
    rw [hβ ⟨f p, LinearMap.mem_range_self f p⟩, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  refine ⟨β, fun σ hσ => ?_, funext fun σ => ?_⟩
  · simpa [f, φ] using hf (0, ⟨_, single_mem_singularChainsIn_of_forall_mem σ hσ 1⟩)
  · have h1 := linearCombination_singularCoboundary_eq (R := ℚ) k β (Finsupp.single σ 1)
    rw [Finsupp.linearCombination_single, one_smul] at h1
    rw [h1]
    simpa [f, φ] using hf (Finsupp.single σ 1, 0)

variable [T2Space X] {d : ℕ} {K : Set X} {z : singularChain X (d + 1)}

/-- A chain whose boundary misses a cell is homologous to a multiple of a generating cycle
relative to the complement of the cell. -/
theorem IsCell.exists_homologousRel_zsmul (hK : IsCell (d + 1) K) (hz : IsLocallyGenerating z)
    (c : singularChain X (d + 1))
    (hc : singularChainBoundary X (d + 1) c ∈ singularChainsIn X Kᶜ d) :
    ∃ m : ℤ, HomologousRel Kᶜ c (m • z) := by
  obtain ⟨⟨x, hx⟩, hKc, Φ, hKs, hconv⟩ := hK
  obtain ⟨m, hm⟩ := hz.2 x c (singularChainsIn_mono (compl_subset_compl.2
    (singleton_subset_iff.2 hx)) _ hc)
  refine ⟨m, HomologousRel.of_sub ?_⟩
  have hgK : Φ.symm '' (Φ '' K) = K := by
    rw [Set.image_image, Set.image_congr fun y hy => Φ.left_inv (hKs hy), Set.image_id']
  rw [← hgK]
  refine homologousRel_compl_zero_of_convex_chart Φ.open_target Φ.continuousOn_symm Φ.symm.injOn
    (fun U hU hUo => Φ.symm.isOpen_image_of_subset_source hUo hU)
    (hKc.image_of_continuousOn (Φ.continuousOn.mono hKs)) hconv
    (fun _ ⟨y, hy, e⟩ => e ▸ Φ.map_source (hKs hy)) _ ?_ (x := x) (by rw [hgK]; exact hx) ?_
  · rw [hgK, map_sub, map_smul, hz.1, smul_zero, zero_sub]
    exact Submodule.neg_mem _ hc
  · obtain ⟨w, u, hu, hw⟩ := hm
    exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩

/-- No nonzero multiple of a generating cycle is homologous to zero relative to the complement of
a point with a chart. -/
theorem IsLocallyGenerating.eq_zero_of_homologousRel (hz : IsLocallyGenerating z) {x : X}
    {Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1)))} (hx : x ∈ Φ.source) {k : ℤ}
    (hk : HomologousRel {x}ᶜ (k • z) 0) : k = 0 := by
  obtain ⟨a, ha, t₀, w, -, -, -, -, hgen, hbd⟩ := exists_affineSimplexOn_isLocalGenerator
    (X := X) (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) Φ.open_target
    Φ.continuousOn_symm Φ.symm.injOn (fun U hU hUo => Φ.symm.isOpen_image_of_subset_source hUo hU)
    (Φ.map_source hx) (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.orientation
  rw [Φ.left_inv hx] at hgen hbd
  obtain ⟨l, hl⟩ := hz.2 x _ hbd
  obtain ⟨m, hm⟩ := hgen.2 z (by rw [hz.1]; exact Submodule.zero_mem _)
  have hkm : k * m = 0 := hgen.1 _ (by
    simpa [Finsupp.smul_single] using (hm.zsmul k).symm.trans hk)
  have hlm : 1 - l * m = 0 := hgen.1 _ (by
    have h := (hl.trans (hm.zsmul l)).add
      (HomologousRel.refl {x}ᶜ (-(l • Finsupp.single (affineSimplexOn Φ.continuousOn_symm a ha) m)))
    rw [Finsupp.smul_single, smul_eq_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, ← Finsupp.single_sub,
      sub_self] at h
    exact h)
  rcases mul_eq_zero.1 hkm with h | h
  · exact h
  · simp [h] at hlm

/-- **No cohomology with supports in a cell off the top degree.** -/
theorem IsCell.exists_eq_coboundary (hK : IsCell (d + 1) K) {k : ℕ} (hk : k + 1 ≠ d + 1)
    {ω : singularCochain X ℚ (k + 1)} (hω : singularCoboundary ℚ X ℚ (k + 1) ω = 0)
    (hv : IsVanishingOn ω Kᶜ) :
    ∃ β : singularCochain X ℚ k, IsVanishingOn β Kᶜ ∧ singularCoboundary ℚ X ℚ k β = ω := by
  refine exists_eq_coboundary_of_forall_value_eq_zero ω fun c hc => ?_
  obtain ⟨-, hKc, Φ, hKs, hconv⟩ := hK
  rw [value_eq_of_homologousRel hω hv (homologousRel_compl_zero_of_isOpenEmbedding Φ.open_source
    Φ.isOpenEmbedding_restrict hKc hKs hconv hk c hc), map_zero]

/-- A cocycle of degree zero with supports in a cell is zero. -/
theorem IsCell.eq_zero_of_cocycle (hK : IsCell (d + 1) K) {ω : singularCochain X ℚ 0}
    (hω : singularCoboundary ℚ X ℚ 0 ω = 0) (hv : IsVanishingOn ω Kᶜ) : ω = 0 := by
  obtain ⟨-, hKc, Φ, hKs, hconv⟩ := hK
  funext σ
  have h := value_eq_of_homologousRel hω hv (homologousRel_compl_zero_of_isOpenEmbedding
    Φ.open_source Φ.isOpenEmbedding_restrict hKc hKs hconv (i := 0) (by omega)
    (Finsupp.single σ 1) (by simp [singularChainBoundary]))
  simpa using h

/-- **The top degree: detection.**  A cocycle of top degree with supports in a cell and value
zero on a generating cycle is a coboundary with supports in the cell. -/
theorem IsCell.exists_eq_coboundary_of_value_eq_zero (hK : IsCell (d + 1) K)
    (hz : IsLocallyGenerating z) {ω : singularCochain X ℚ (d + 1)}
    (hω : singularCoboundary ℚ X ℚ (d + 1) ω = 0) (hv : IsVanishingOn ω Kᶜ)
    (hval : Finsupp.linearCombination ℤ ω z = 0) :
    ∃ β : singularCochain X ℚ d, IsVanishingOn β Kᶜ ∧ singularCoboundary ℚ X ℚ d β = ω := by
  refine exists_eq_coboundary_of_forall_value_eq_zero ω fun c hc => ?_
  obtain ⟨m, hm⟩ := hK.exists_homologousRel_zsmul hz c hc
  rw [value_eq_of_homologousRel hω hv hm, map_zsmul, hval, smul_zero]

/-- **The top degree: existence.**  Every cell carries a cocycle of top degree with value `1` on
a generating cycle. -/
theorem IsCell.exists_cocycle_value_eq_one (hK : IsCell (d + 1) K) (hz : IsLocallyGenerating z) :
    ∃ θ : singularCochain X ℚ (d + 1), singularCoboundary ℚ X ℚ (d + 1) θ = 0 ∧
      IsVanishingOn θ Kᶜ ∧ Finsupp.linearCombination ℤ θ z = 1 := by
  obtain ⟨x, hx⟩ := hK.1
  obtain ⟨Φ, hKs⟩ : ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))),
      K ⊆ Φ.source := ⟨hK.2.2.choose, hK.2.2.choose_spec.1⟩
  let Z : Submodule ℤ (singularChain X (d + 1)) :=
    (singularChainsIn X Kᶜ d).comap (singularChainBoundary X (d + 1))
  have huniq : ∀ {c : singularChain X (d + 1)} {m m' : ℤ}, HomologousRel Kᶜ c (m • z) →
      HomologousRel Kᶜ c (m' • z) → m = m' := by
    intro c m m' h h'
    have h2 := ((h.symm.trans h').add (HomologousRel.refl Kᶜ (-(m' • z))))
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_smul, sub_self] at h2
    refine sub_eq_zero.1 (hz.eq_zero_of_homologousRel (hKs hx) ?_)
    exact h2.mono (compl_subset_compl.2 (singleton_subset_iff.2 hx))
  choose m hm using fun c : Z => hK.exists_homologousRel_zsmul hz c.1 c.2
  let φ : Z →ₗ[ℤ] ℚ :=
    { toFun := fun c => (m c : ℚ)
      map_add' := fun c c' => by
        have h := (hm c).add (hm c')
        rw [← add_smul] at h
        exact_mod_cast congrArg (Int.cast (R := ℚ)) (huniq (hm (c + c')) h)
      map_smul' := fun a c => by
        have h := (hm c).zsmul a
        rw [smul_smul] at h
        simpa using congrArg (Int.cast (R := ℚ)) (huniq (hm (a • c)) h) }
  obtain ⟨θ, hθ⟩ := exists_cochain_linearCombination_eq Z φ
  have hzero : ∀ c : Z, HomologousRel Kᶜ (c : singularChain X (d + 1)) 0 →
      Finsupp.linearCombination ℤ θ (c : singularChain X (d + 1)) = 0 := fun c h => by
    rw [hθ c]
    have := huniq (hm c) (by simpa using h : HomologousRel Kᶜ c.1 ((0 : ℤ) • z))
    simp [φ, this]
  refine ⟨θ, funext fun σ => ?_, fun σ hσ => ?_, ?_⟩
  · have hb : singularChainBoundary X (d + 1 + 1) (Finsupp.single σ 1) ∈ Z := by
      refine Submodule.mem_comap.2 ?_
      rw [show singularChainBoundary X (d + 1) (singularChainBoundary X (d + 1 + 1)
        (Finsupp.single σ 1)) = 0 from singularChainBoundary_singularChainBoundary d _]
      exact Submodule.zero_mem _
    have h1 := linearCombination_singularCoboundary_eq (R := ℚ) (d + 1) θ (Finsupp.single σ 1)
    rw [Finsupp.linearCombination_single, one_smul,
      hzero ⟨_, hb⟩ ⟨-Finsupp.single σ 1, 0, Submodule.zero_mem _, by simp [map_neg]⟩] at h1
    simpa using h1
  · have hmem := single_mem_singularChainsIn_of_forall_mem σ hσ 1
    have h := hzero ⟨_, show _ ∈ Z from singularChainBoundary_mem_singularChainsIn hmem⟩
      (HomologousRel.of_mem hmem)
    simpa using h
  · have hzZ : z ∈ Z := by simp [Z, hz.1]
    rw [hθ ⟨z, hzZ⟩]
    have := huniq (hm ⟨z, hzZ⟩) (by rw [one_smul]; exact HomologousRel.refl _ _)
    simp [φ, this]

end TopologicalFour.LTwo
