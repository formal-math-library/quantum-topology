import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Cells
import Canon.Other.Proofs.Manifold.Triangulation.SingularPL

/-!
# Piecewise-linear homeomorphisms on cones over complexes

A piecewise-linear homeomorphism of realisations extends to a positively homogeneous map of the
cones over the complexes, which is linear on each closed cell cut out by the signs of finitely many
linear functionals.
-/

open Set Filter
open scoped Topology

namespace Canon.Stellar

variable {V W : Type*} {κ : Type*}

/-- The faces of a complex together with the empty set. -/
def baseFaces (K : AbstractSimplicialComplex V) : Set (Finset V) := insert ∅ K.faces

/-- The empty set belongs to the base. -/
theorem empty_mem_baseFaces (K : AbstractSimplicialComplex V) : ∅ ∈ baseFaces K :=
  mem_insert _ _

/-- The faces of a complex together with the empty set form a lower set. -/
theorem isLowerSet_baseFaces (K : AbstractSimplicialComplex V) : IsLowerSet (baseFaces K) := by
  intro s t hts hs
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact empty_mem_baseFaces K
  rcases hs with rfl | hs
  · exact (ht.ne_empty (Finset.subset_empty.1 hts)).elim
  · exact Or.inr ((K.isRelLowerSet_faces hs).2 hts ht)

variable [Fintype V] [Fintype W]

section Linear

omit [Fintype V] in
/-- The functions given by linear functionals form, with the coordinates, a piecewise-linear
family on the cone over a complex. -/
theorem isPiecewiseLinearFamily_of_linear {K : Set (Finset V)}
    (ψ : κ → (V → ℝ) →ₗ[ℝ] ℝ) : IsPiecewiseLinearFamily K (fun i x => ψ i x) := by
  intro c hc
  refine ⟨Sum.elim (fun v => LinearMap.proj v) ψ, fun x => ⟨⟨fun hx i => ?_, fun hx => ?_⟩,
    fun _ _ i => by cases i <;> rfl⟩⟩
  · cases i with
    | inl v => exact hx.2 (Sum.inl v)
    | inr j => exact hx.2 (Sum.inr j)
  obtain ⟨x₀, ⟨⟨h₀, s, hs, hsupp⟩, -⟩, rfl⟩ := hc
  refine ⟨⟨fun v => ?_, s, hs, fun v hv => hsupp v fun h => hv ?_⟩, fun i => ?_⟩
  · rcases hx (Sum.inl v) with h | h
    · exact (sign_eq_zero_iff.1 h).ge
    · refine le_of_not_gt fun hlt => ?_
      change SignType.sign (x v) = SignType.sign (x₀ v) at h
      rw [sign_neg hlt, eq_comm, sign_eq_neg_one_iff] at h
      exact absurd h (h₀ v).not_gt
  · have hv' := hx (Sum.inl v)
    simp only [Sum.elim_inl, LinearMap.proj_apply, signs_inl, h, sign_zero, signLE_zero,
      sign_eq_zero_iff] at hv'
    exact hv'
  · cases i with
    | inl v => exact hx (Sum.inl v)
    | inr j => exact hx (Sum.inr j)

end Linear

section Cone

/-- The positively homogeneous extension of a map of the simplex of a base. -/
noncomputable def coneMap (f : (V → ℝ) → W → ℝ) (x : V → ℝ) : W → ℝ :=
  (∑ v, x v) • f ((∑ v, x v)⁻¹ • x)

omit [Fintype W] in
/-- The extension sends the apex to the apex. -/
@[simp]
theorem coneMap_zero (f : (V → ℝ) → W → ℝ) : coneMap f 0 = 0 := by simp [coneMap]

variable {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {x : V → ℝ}

/-- A non-zero point of the cone over a complex has positive total and lies over the
realisation. -/
theorem sum_pos_and_smul_mem (hx : x ∈ coneOn (baseFaces K)) (hx' : x ≠ 0) :
    0 < ∑ v, x v ∧ (∑ v, x v)⁻¹ • x ∈ geometricRealization K := by
  obtain ⟨h₀, s, hs, hsupp⟩ := hx
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hx'
  have hpos : 0 < ∑ v, x v :=
    Finset.sum_pos' (fun v _ => h₀ v) ⟨v, Finset.mem_univ v, (h₀ v).lt_of_ne' hv⟩
  rcases hs with rfl | hs
  · exact absurd (hsupp v hv) (Finset.notMem_empty v)
  refine ⟨hpos, mem_iUnion₂.2 ⟨s, hs, ⟨fun w => mul_nonneg (inv_nonneg.2 hpos.le) (h₀ w), ?_⟩,
    fun w hw => ?_⟩⟩
  · simp [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
  · have : x w = 0 := by_contra fun h => hw (hsupp w h)
    simp [this]

/-- The non-negative multiples of the points of the realisation lie in the cone. -/
theorem smul_mem_coneOn {p : V → ℝ} (hp : p ∈ geometricRealization K) {r : ℝ} (hr : 0 ≤ r) :
    r • p ∈ coneOn (baseFaces K) := by
  obtain ⟨s, hs, ⟨h₀, -⟩, hp₀⟩ := mem_iUnion₂.1 hp
  exact ⟨fun v => mul_nonneg hr (h₀ v), s, Or.inr hs,
    fun v hv => by_contra fun h => hv (by simp [hp₀ v h])⟩

/-- The points of the realisation have total `1`. -/
theorem sum_eq_one_of_mem {p : V → ℝ} (hp : p ∈ geometricRealization K) : ∑ v, p v = 1 := by
  obtain ⟨s, -, hp', -⟩ := mem_iUnion₂.1 hp
  exact hp'.2

variable {f : (V → ℝ) → W → ℝ}

/-- The extension of a map of realisations maps the cone into the cone. -/
theorem mapsTo_coneMap (hf : MapsTo f (geometricRealization K) (geometricRealization L)) :
    MapsTo (coneMap f) (coneOn (baseFaces K)) (coneOn (baseFaces L)) := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx'
  · rw [coneMap_zero]
    exact ⟨fun _ => le_rfl, ∅, empty_mem_baseFaces L, fun w hw => absurd rfl hw⟩
  · obtain ⟨hpos, hp⟩ := sum_pos_and_smul_mem hx hx'
    exact smul_mem_coneOn (hf hp) hpos.le

/-- The extension of a map of realisations keeps the total of a point of the cone. -/
theorem sum_coneMap (hf : MapsTo f (geometricRealization K) (geometricRealization L))
    (hx : x ∈ coneOn (baseFaces K)) : ∑ w, coneMap f x w = ∑ v, x v := by
  rcases eq_or_ne x 0 with rfl | hx'
  · simp
  · obtain ⟨-, hp⟩ := sum_pos_and_smul_mem hx hx'
    simp [coneMap, ← Finset.mul_sum, sum_eq_one_of_mem (hf hp)]

/-- The extensions of mutually inverse maps are mutually inverse on the cones. -/
theorem coneMap_leftInvOn {g : (W → ℝ) → V → ℝ}
    (hf : MapsTo f (geometricRealization K) (geometricRealization L))
    (hg : LeftInvOn g f (geometricRealization K)) :
    LeftInvOn (coneMap g) (coneMap f) (coneOn (baseFaces K)) := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx'
  · simp
  obtain ⟨hpos, hp⟩ := sum_pos_and_smul_mem hx hx'
  rw [coneMap, sum_coneMap hf hx, coneMap, inv_smul_smul₀ hpos.ne', hg hp, smul_inv_smul₀ hpos.ne']

omit [Fintype W] in
/-- The extension of a continuous map is continuous off the apex. -/
theorem continuousOn_coneMap (hf : ContinuousOn f (geometricRealization K)) :
    ContinuousOn (coneMap f) (coneOn (baseFaces K) \ {0}) := by
  have hsum : Continuous fun x : V → ℝ => ∑ v, x v :=
    continuous_finsetSum _ fun v _ => continuous_apply v
  refine hsum.continuousOn.smul (hf.comp ?_ fun x hx => (sum_pos_and_smul_mem hx.1 hx.2).2)
  exact (hsum.continuousOn.inv₀ fun x hx => (sum_pos_and_smul_mem hx.1 hx.2).1.ne').smul
    continuousOn_id

omit [Fintype W] in
/-- The realisation of a finite complex is compact. -/
theorem isCompact_geometricRealization (K : AbstractSimplicialComplex V) :
    IsCompact (geometricRealization K) :=
  (Set.toFinite K.faces).isCompact_biUnion fun s _ =>
    (isCompact_stdSimplex ℝ V).of_isClosed_subset (isClosed_closedSimplex s) fun _ hx => hx.1

/-- The linear map that agrees with an affine one on the affine hyperplane of total `1`. -/
noncomputable def homogenize (g : (V → ℝ) →ᴬ[ℝ] (W → ℝ)) : (V → ℝ) →ₗ[ℝ] (W → ℝ) :=
  (g.contLinear : (V → ℝ) →ₗ[ℝ] (W → ℝ)) +
    (∑ v, LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ).smulRight (g 0)

omit [Fintype W] in
/-- The homogenisation is the cone extension off the hyperplane of total `0`. -/
theorem homogenize_apply (g : (V → ℝ) →ᴬ[ℝ] (W → ℝ)) (hx : ∑ v, x v ≠ 0) :
    homogenize g x = (∑ v, x v) • g ((∑ v, x v)⁻¹ • x) := by
  have h := congrFun (ContinuousAffineMap.decomp g) ((∑ v, x v)⁻¹ • x)
  rw [h, Pi.add_apply, map_smul, smul_add, smul_inv_smul₀ hx]
  simp [homogenize, LinearMap.coe_sum, Finset.sum_apply]

/-- A piecewise-linear homeomorphism, extended to the cones, is linear on each closed cell of
finitely many linear functionals. -/
theorem exists_linearizing_family_map (h : PLHomeomorph K L) :
    ∃ (m : ℕ) (ψ : Fin m → (V → ℝ) →ₗ[ℝ] ℝ),
      ∀ c ∈ cells (baseFaces K) (fun i x => ψ i x), ∃ l : (V → ℝ) →ₗ[ℝ] (W → ℝ),
        ∀ x ∈ coneOn (baseFaces K), IsFace (signs (fun i x => ψ i x) x) c →
          coneMap h.toFun x = l x := by
  classical
  obtain ⟨A, hA, hsel⟩ :=
    h.isPiecewiseAffineOn.exists_finite_selection (isCompact_geometricRealization K)
  have := hA.to_subtype
  have := Fintype.ofFinite A
  let e := Fintype.equivFin (A × A × W)
  let ψ : Fin (Fintype.card (A × A × W)) → (V → ℝ) →ₗ[ℝ] ℝ := fun i =>
    LinearMap.proj (e.symm i).2.2 ∘ₗ
      (homogenize (e.symm i).1.1 - homogenize (e.symm i).2.1.1)
  refine ⟨_, ψ, fun c hc => ?_⟩
  have hF : IsPiecewiseLinearFamily (baseFaces K) (fun i x => ψ i x) :=
    isPiecewiseLinearFamily_of_linear ψ
  obtain ⟨x₀, hx₀, rfl⟩ := hc
  let S : Set (V → ℝ) := {x | x ∈ coneOn (baseFaces K) \ {0} ∧
    signs (fun i x => ψ i x) x = signs (fun i x => ψ i x) x₀}
  have hS : Convex ℝ S := fun x hx y hy a b ha hb hab => by
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simpa [hab] using hy
    · obtain ⟨h₁, h₂⟩ := hF.combination hx.1 hy.1.1 (hx.2 ▸ hy.2 ▸ IsFace.refl _) ha' hb
      exact ⟨h₁, h₂.trans hx.2⟩
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS.isPreconnected
  have : Nonempty S := ⟨⟨x₀, hx₀, rfl⟩⟩
  have hcont := continuousOn_coneMap (K := K) h.isPiecewiseAffineOn.1
  obtain ⟨g, hg⟩ := exists_eq_of_selection (f := fun y : S => coneMap h.toFun y)
    ((hcont.mono fun y hy => hy.1).domRestrict)
    (g := fun (a : A) (y : S) => homogenize a.1 y)
    (fun a => (LinearMap.continuous_of_finiteDimensional _).comp continuous_subtype_val)
    (fun y => by
      obtain ⟨hpos, hp⟩ := sum_pos_and_smul_mem y.2.1.1 y.2.1.2
      obtain ⟨a, ha, hya⟩ := hsel _ hp
      exact ⟨⟨a, ha⟩, by rw [homogenize_apply _ hpos.ne', coneMap, hya]⟩)
    (by
      rintro a a' ⟨y, hy⟩
      funext z w
      have hzy := congrFun (z.2.2.trans y.2.2.symm) (Sum.inr (e (a, a', w)))
      simp only [signs, withCoords, Sum.elim_inr, ψ, Equiv.symm_apply_apply,
        LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.proj_apply, Pi.sub_apply] at hzy
      rw [hy, sub_self, sign_zero, sign_eq_zero_iff, sub_eq_zero] at hzy
      exact hzy)
  refine ⟨homogenize g.1, fun x hx hxc => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx'
  · simp
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • x₀ + x ∈ S := eventually_mem_nhdsWithin.mono fun t ht => by
    have := hF.combination hx₀ hx hxc (a := t) ht zero_le_one
    rwa [one_smul] at this
  have hlim : Tendsto (fun t : ℝ => t • x₀ + x) (𝓝[>] 0) (𝓝[coneOn (baseFaces K) \ {0}] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun t ht => ht.1⟩
    exact (((continuous_id.smul continuous_const).add continuous_const).tendsto' 0 x
      (by simp)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique ((hcont x ⟨hx, hx'⟩).tendsto.comp hlim) ?_
  refine Tendsto.congr' ?_ (((LinearMap.continuous_of_finiteDimensional (homogenize g.1)).tendsto
    x).comp (hlim.mono_right nhdsWithin_le_nhds))
  exact hev.mono fun t ht => (congrFun hg ⟨_, ht⟩).symm

end Cone

end Canon.Stellar
