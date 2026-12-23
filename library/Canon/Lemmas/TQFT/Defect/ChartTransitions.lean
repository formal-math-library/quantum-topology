/-
Transitions between charts of a stratified 3-manifold.
-/
import Canon.AlgebraicTopology.TQFT.Defect.Incidence
import Canon.Lemmas.Topology.HyperplaneSides

/-!
# Charts of a stratified 3-manifold read in coordinates

* `map_coords`, `exists_lift`: coordinates of a positive chart near a point.
* `exists_transition`: the change between two positive charts has local degree one.
* `HasCoordinates.exists_transition`: the change between coordinates of a stratum.
* `linearModel`: linear changes of signed coordinates of a half space.
-/

open Set Filter Topology TopologicalSpace SignedModel Metric
open scoped ContDiff

noncomputable section

universe u

namespace OrientedStratified.Stratification

theorem interior_halfSpace (j : ℕ) :
    _root_.interior (halfSpace (j + 1)) = {v : Fin (j + 1) → ℝ | 0 < v (Fin.last j)} := by
  rw [show halfSpace (j + 1) = lastIn j (Ici 0) from rfl, interior_lastIn, interior_Ici]
  rfl

theorem mem_interior_halfSpace {j : ℕ} {v : Fin (j + 1) → ℝ} :
    v ∈ _root_.interior (halfSpace (j + 1)) ↔ 0 < v (Fin.last j) := by
  rw [interior_halfSpace]
  rfl

theorem mem_halfSpace_three {v : Fin 3 → ℝ} : v ∈ halfSpace 3 ↔ 0 ≤ v 2 := Iff.rfl

section Linear

variable {j : ℕ}

/-- A linear change of signed coordinates of a half space that keeps the last coordinate and
multiplies the sign by `τ`. -/
def linearModel (L : (Fin (j + 1) → ℝ) ≃L[ℝ] (Fin (j + 1) → ℝ))
    (hL : ∀ v, L v (Fin.last j) = v (Fin.last j)) (τ : ℤˣ) :
    SignedModel (halfSpace (j + 1)) ≃ₜ SignedModel (halfSpace (j + 1)) where
  toFun p := (τ * p.1, ⟨L p.2, show (0 : ℝ) ≤ L p.2 (Fin.last j) by rw [hL]; exact p.2.2⟩)
  invFun p := (τ * p.1, ⟨L.symm p.2, show (0 : ℝ) ≤ L.symm p.2 (Fin.last j) by
    rw [← hL (L.symm p.2), L.apply_symm_apply]; exact p.2.2⟩)
  left_inv p := by simp [← mul_assoc, Int.units_mul_self]
  right_inv p := by simp [← mul_assoc, Int.units_mul_self]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem linearModel_mem_smoothGroupoid {L : (Fin (j + 1) → ℝ) ≃L[ℝ] (Fin (j + 1) → ℝ)}
    {hL : ∀ v, L v (Fin.last j) = v (Fin.last j)} {τ : ℤˣ}
    (hdet : 0 < sign τ * (L : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ).det) :
    (linearModel L hL τ).toOpenPartialHomeomorph ∈ smoothGroupoid (halfSpace (j + 1)) := by
  have hsymm : ∀ v, L.symm v (Fin.last j) = v (Fin.last j) := fun v => by
    rw [← hL (L.symm v), L.apply_symm_apply]
  have key : ∀ (K : (Fin (j + 1) → ℝ) ≃L[ℝ] (Fin (j + 1) → ℝ))
      (hK : ∀ v, K v (Fin.last j) = v (Fin.last j)),
      0 < sign τ * (K : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ).det →
      ∀ p, IsSmoothChangeAt 1 (linearModel K hK τ) p := by
    intro K hK hd p
    refine ⟨?_, K, ?_, K.contDiff.contDiffAt, ?_⟩
    · simp [KeepsInterior, mem_interior_halfSpace, linearModel, hK]
    · filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_discrete {p.1}).mem_nhds rfl)] with q hq
      exact ⟨by simp [linearModel, show q.1 = p.1 from hq], rfl⟩
    · rw [show sign (1 * (p.1 * (linearModel K hK τ p).1)) = sign τ by
        simp [linearModel, mul_left_comm p.1, Int.units_mul_self],
        show fderiv ℝ (K : (Fin (j + 1) → ℝ) → Fin (j + 1) → ℝ) p.2 =
          (K : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ) from K.fderiv]
      exact hd
  have hd' : 0 < sign τ * (L.symm : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ).det := by
    have h1 : (L : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ).det *
        (L.symm : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
        show ((L : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ) : (Fin (j + 1) → ℝ) →ₗ[ℝ] _) ∘ₗ
          ((L.symm : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ) : (Fin (j + 1) → ℝ) →ₗ[ℝ] _) =
          LinearMap.id from LinearMap.ext fun v => L.apply_symm_apply v, LinearMap.det_id]
    nlinarith [sign_mul_self τ, hdet, mul_self_nonneg
      ((L.symm : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ).det)]
  exact ⟨fun p _ => key L hL hdet p, fun p _ => key L.symm hsymm hd' p⟩

theorem linearModel_mem_degreeGroupoid {L : (Fin (j + 1) → ℝ) ≃L[ℝ] (Fin (j + 1) → ℝ)}
    {hL : ∀ v, L v (Fin.last j) = v (Fin.last j)} {τ : ℤˣ}
    (hdet : 0 < sign τ * (L : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ).det) :
    (linearModel L hL τ).toOpenPartialHomeomorph ∈ degreeGroupoid (halfSpace (j + 1)) :=
  smoothGroupoid_le_degreeGroupoid (linearModel_mem_smoothGroupoid hdet)

end Linear

variable {X : Type u} [TopologicalSpace X] {S : Stratification halfSpace 3 X}
  {e e' : OpenPartialHomeomorph X (SignedModel (halfSpace 3))} {x : X}

theorem continuousAt_coords {y : X} (hy : y ∈ e.source) : ContinuousAt (coords e) y :=
  (continuous_subtype_val.comp continuous_snd).continuousAt.comp (e.continuousAt hy)

theorem map_coords {y : X} (hy : y ∈ e.source) :
    map (coords e) (𝓝 y) = 𝓝[halfSpace 3] (coords e y) := by
  calc map (coords e) (𝓝 y) = map (fun z : halfSpace 3 => (z : Fin 3 → ℝ))
        (map Prod.snd (map e (𝓝 y))) := by simp only [Filter.map_map, Function.comp_def]; rfl
    _ = 𝓝[halfSpace 3] (coords e y) := by
        rw [e.map_nhds_eq hy, map_snd_nhds, map_nhds_subtype_val]
        rfl

theorem nhdsWithin_halfSpace_of_pos {v : Fin 3 → ℝ} (hv : 0 < v 2) :
    𝓝[halfSpace 3] v = 𝓝 v :=
  nhdsWithin_eq_nhds.2 <| mem_of_superset
    (isOpen_interior.mem_nhds (mem_interior_halfSpace.2 hv)) interior_subset

theorem map_coords_of_pos {y : X} (hy : y ∈ e.source) (hpos : 0 < coords e y 2) :
    map (coords e) (𝓝 y) = 𝓝 (coords e y) := by
  rw [map_coords hy, nhdsWithin_halfSpace_of_pos hpos]

theorem coords_nonneg (y : X) : 0 ≤ coords e y 2 := (e y).2.2

/-- Near `x` a positive chart is inverted by a continuous map on a ball of the half space. -/
theorem IsPositiveChart.exists_lift (h : S.IsPositiveChart x e) :
    ∃ δ > 0, ∃ l : (Fin 3 → ℝ) → X, ContinuousOn l (ball (coords e x) δ ∩ halfSpace 3) ∧
      (∀ v ∈ ball (coords e x) δ ∩ halfSpace 3, l v ∈ e.source ∧ coords e (l v) = v) ∧
      ∀ᶠ y in 𝓝 x, coords e y ∈ ball (coords e x) δ ∩ halfSpace 3 ∧ l (coords e y) = y := by
  classical
  obtain ⟨-, hx, hsign⟩ := h
  let m : halfSpace 3 → SignedModel (halfSpace 3) := fun v => (1, v)
  have hm : Continuous m := by fun_prop
  have hxt : (1, (e x).2) ∈ e.target := by
    rw [show ((1 : ℤˣ), (e x).2) = e x from Prod.ext (hsign x hx).symm rfl]
    exact e.map_source hx
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1
    ((e.open_target.preimage hm).mem_nhds (show (e x).2 ∈ m ⁻¹' e.target from hxt))
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1 hWo
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV (coords e x)
    (show (e x).2 ∈ Subtype.val ⁻¹' V from hVW.symm ▸ hxW)
  have hmem : ∀ v : halfSpace 3, (v : Fin 3 → ℝ) ∈ ball (coords e x) δ → m v ∈ e.target :=
    fun v hv => hW (hVW ▸ hball hv)
  let l : (Fin 3 → ℝ) → X := fun v =>
    if hv : v ∈ halfSpace 3 then e.symm (m ⟨v, hv⟩) else x
  refine ⟨δ, hδ, l, ?_, fun v hv => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (e.continuousOn_symm.comp_continuous
      (hm.comp (continuous_subtype_val.subtype_mk fun v => v.2.2))
      (fun v => hmem _ v.2.1)).congr fun v => ?_
    simp [l, v.2.2, m]
  · simp only [l, dif_pos hv.2]
    refine ⟨e.map_target (hmem ⟨v, hv.2⟩ hv.1), ?_⟩
    rw [coords, e.right_inv (hmem ⟨v, hv.2⟩ hv.1)]
  · filter_upwards [(continuousAt_coords hx).eventually (ball_mem_nhds _ hδ),
      e.open_source.mem_nhds hx] with y hy hys
    refine ⟨⟨hy, (e y).2.2⟩, ?_⟩
    simp only [l, dif_pos (show coords e y ∈ halfSpace 3 from (e y).2.2)]
    rw [show m ⟨coords e y, (e y).2.2⟩ = e y from Prod.ext (hsign y hys).symm rfl]
    exact e.left_inv hys

/-- The change between two positive charts at an interior point has local degree one. -/
theorem exists_transition (h : S.IsPositiveChart x e) (h' : S.IsPositiveChart x e')
    (hpos : 0 < coords e x 2) :
    0 < coords e' x 2 ∧ ∃ g, IsOrientationPreservingAt g (coords e x) ∧
      ∀ᶠ y in 𝓝 x, g (coords e y) = coords e' y := by
  obtain ⟨he, hx, hsign⟩ := h
  obtain ⟨he', hx', hsign'⟩ := h'
  have hp : e x ∈ (e.symm.trans e').source :=
    ⟨e.map_source hx, by simp [e.left_inv hx, hx']⟩
  obtain ⟨hkeep, hdeg⟩ := (S.orientation.compatible e he e' he').1 (e x) hp
  have hval : (e.symm.trans e') (e x) = e' x := by simp [e.left_inv hx]
  obtain ⟨g, hg, A, hA, hAg⟩ := hdeg (mem_interior_halfSpace.2 hpos)
  refine ⟨?_, g, ?_, ?_⟩
  · have := hkeep.1 (mem_interior_halfSpace.2 hpos)
    rw [hval] at this
    exact mem_interior_halfSpace.1 this
  · rw [hval, hsign x hx, hsign' x hx', mul_one, mul_one, sign_one, one_mul] at hA
    have h1 := IsOrientationPreservingAt.comp
      ((A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).isOrientationPreservingAt_of_det_pos hA _) hAg
    refine h1.congr (Eventually.of_forall fun v => ?_)
    simp
  · filter_upwards [(e.continuousAt hx).eventually hg, e.open_source.mem_nhds hx] with y hy hys
    rw [show coords e y = ((e y).2 : Fin 3 → ℝ) from rfl, ← hy.2]
    simp [coords, e.left_inv hys]

theorem eventually_nhds_stratum {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {S : Stratification C n X}
    {j : ℕ} {hx : x ∈ S.stratum j} {P : X → Prop} :
    (∀ᶠ y : S.stratum j in 𝓝 ⟨x, hx⟩, P y.1) ↔ ∀ᶠ y in 𝓝 x, y ∈ S.stratum j → P y := by
  rw [← eventually_map (m := Subtype.val) (P := P), map_nhds_subtype_val, eventually_nhdsWithin_iff]

/-- Two systems of coordinates on a stratum differ by a map with the Jacobian of that sign. -/
theorem HasCoordinates.exists_transition {j : ℕ} {σ σ' : ℤˣ} {q q' : X → Fin j → ℝ}
    (h : S.HasCoordinates j σ q x) (h' : S.HasCoordinates j σ' q' x) :
    ∃ g A, HasFDerivAt g A (q x) ∧ 0 < sign (σ * σ') * A.det ∧
      ∀ᶠ y in 𝓝 x, y ∈ S.stratum j → g (q y) = q' y := by
  obtain ⟨hx, c, hc, hxc, hq⟩ := h
  obtain ⟨_, c', hc', hxc', hq'⟩ := h'
  have hp : c ⟨x, hx⟩ ∈ (c.symm.trans c').source :=
    ⟨c.map_source hxc, by simp [c.left_inv hxc, hxc']⟩
  obtain ⟨-, g, hg, hgs, hdet⟩ := ((S.strataAtlas j).compatible c hc c' hc').1 _ hp
  have hval : (c.symm.trans c') (c ⟨x, hx⟩) = c' ⟨x, hx⟩ := by simp [c.left_inv hxc]
  obtain ⟨hσ, hqx⟩ := hq.self_of_nhds
  rw [hval, hσ, hq'.self_of_nhds.1, one_mul, hqx] at hdet
  rw [hqx] at hgs
  refine ⟨g, _, (hgs.differentiableAt (by simp)).hasFDerivAt, hdet, ?_⟩
  refine eventually_nhds_stratum (hx := hx).1 ?_
  filter_upwards [(c.continuousAt hxc).eventually hg, c.open_source.mem_nhds hxc, hq, hq']
    with y hy hys hyq hyq'
  rw [← hyq.2, ← hyq'.2, ← hy.2]
  simp [c.left_inv hys]

/-- Coordinates of a stratum composed with a linear map keeping the last coordinate. -/
theorem HasCoordinates.linear {j : ℕ} {σ τ : ℤˣ} {q : X → Fin (j + 1) → ℝ}
    (h : S.HasCoordinates (j + 1) σ q x) (L : (Fin (j + 1) → ℝ) ≃L[ℝ] (Fin (j + 1) → ℝ))
    (hL : ∀ v, L v (Fin.last j) = v (Fin.last j))
    (hdet : 0 < sign τ * (L : (Fin (j + 1) → ℝ) →L[ℝ] Fin (j + 1) → ℝ).det) :
    S.HasCoordinates (j + 1) (τ * σ) (fun y => L (q y)) x := by
  obtain ⟨hx, c, hc, hxc, hq⟩ := h
  refine ⟨hx, c.trans (linearModel L hL τ).toOpenPartialHomeomorph,
    (S.strataAtlas _).trans_mem hc (linearModel_mem_smoothGroupoid hdet), by simp [hxc], ?_⟩
  filter_upwards [hq] with y hy
  simp [linearModel, hy.1, hy.2]

theorem HasCoordinates.congr {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {S : Stratification C n X} {j : ℕ}
    {σ : ℤˣ} {q q' : X → Fin j → ℝ}
    (h : S.HasCoordinates j σ q x) (hq : ∀ᶠ y in 𝓝 x, y ∈ S.stratum j → q' y = q y) :
    S.HasCoordinates j σ q' x := by
  obtain ⟨hx, c, hc, hxc, hqc⟩ := h
  refine ⟨hx, c, hc, hxc, ?_⟩
  filter_upwards [hqc, eventually_nhds_stratum.2 hq] with y hy hy'
  exact ⟨hy.1, hy.2.trans hy'.symm⟩

theorem mem_strataOfDim {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {S : Stratification C n X}
    {j : ℕ} {y : X} (hy : y ∈ S.stratum j) :
    connectedComponentIn (S.stratum j) y ∈ S.strataOfDim j :=
  ⟨y, hy, rfl⟩

theorem eq_of_mem_strataOfDim {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {S : Stratification C n X}
    {j : ℕ} {T T' : Set X} (hT : T ∈ S.strataOfDim j)
    (hT' : T' ∈ S.strataOfDim j) {y : X} (hy : y ∈ T) (hy' : y ∈ T') : T = T' := by
  obtain ⟨a, -, rfl⟩ := hT
  obtain ⟨b, -, rfl⟩ := hT'
  rw [connectedComponentIn_eq hy, connectedComponentIn_eq hy']

theorem subset_stratum_of_mem_strataOfDim {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {S : Stratification C n X}
    {j : ℕ} {T : Set X} (hT : T ∈ S.strataOfDim j) :
    T ⊆ S.stratum j := by
  obtain ⟨a, -, rfl⟩ := hT
  exact connectedComponentIn_subset _ _

theorem isPreconnected_of_mem_strataOfDim {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {S : Stratification C n X}
    {j : ℕ} {T : Set X} (hT : T ∈ S.strataOfDim j) :
    IsPreconnected T := by
  obtain ⟨a, -, rfl⟩ := hT
  exact isPreconnected_connectedComponentIn

/-- A local property of the points of a preconnected set that has at most one value at each point
has one value on all of it. -/
theorem existsUnique_of_local {α : Type*} {T : Set X} (hT : IsPreconnected T) (hne : T.Nonempty)
    (R : X → α → Prop) (hex : ∀ x ∈ T, ∃ a, R x a)
    (huniq : ∀ x ∈ T, ∀ a b, R x a → R x b → a = b)
    (hopen : ∀ x ∈ T, ∀ a, R x a → ∀ᶠ y in 𝓝 x, y ∈ T → R y a) :
    ∃! a, ∃ x ∈ T, R x a := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨a, ha⟩ := hex x₀ hx₀
  refine ⟨a, ⟨x₀, hx₀, ha⟩, fun b ⟨x, hx, hb⟩ => ?_⟩
  let U := _root_.interior {y | y ∈ T → R y a}
  let V := _root_.interior {y | y ∈ T → ∃ c, c ≠ a ∧ R y c}
  by_contra hne'
  obtain ⟨y, hy, hyU, hyV⟩ := hT U V isOpen_interior isOpen_interior
    (fun y hy => by
      obtain ⟨c, hc⟩ := hex y hy
      by_cases h : c = a
      · exact .inl (mem_interior_iff_mem_nhds.2 (hopen y hy a (h ▸ hc)))
      · refine .inr (mem_interior_iff_mem_nhds.2 ?_)
        filter_upwards [hopen y hy c hc] with z hz hzT
        exact ⟨c, h, hz hzT⟩)
    ⟨x₀, hx₀, mem_interior_iff_mem_nhds.2 (hopen x₀ hx₀ a ha)⟩
    ⟨x, hx, mem_interior_iff_mem_nhds.2 ((hopen x hx b hb).mono fun z hz hzT => ⟨b, hne', hz hzT⟩)⟩
  obtain ⟨c, hc, hcy⟩ := interior_subset (s := {y | y ∈ T → ∃ c, c ≠ a ∧ R y c}) hyV hy
  exact hc (huniq y hy _ _ hcy (interior_subset (s := {y | y ∈ T → R y a}) hyU hy))

end OrientedStratified.Stratification
