import Canon.Lemmas.Tangle.Higher.BoxFamily
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Tangle.Higher.Framing

/-!
# Families in a self-framed Euclidean space times a box

For `V = ℝ^r` framed by itself the charts are the identity, `V × ℝ^d` is the Euclidean space
`ℝ^(r+d)`, the local equations are those of that space and the Gauss planes are its normal planes.
-/

open scoped Manifold ContDiff

open HigherBord

namespace HigherTangle

variable {r d l : ℕ}

/-- The pair that gives a vector. -/
theorem euclideanPair_symm_apply (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) :
    (euclideanPair r d).symm v =
      (WithLp.toLp 2 fun i => v (Sum.inl i), WithLp.toLp 2 fun j => v (Sum.inr j)) :=
  rfl

/-- The chart of `ℝ^r × ℝ^d` at a point is the identity. -/
theorem extChartAt_euclideanProd (x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d)) :
    extChartAt ((𝓡 r).prod (𝓡 d)) x = PartialEquiv.refl _ := by
  rw [extChartAt_prod, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id,
    PartialEquiv.refl_prod_refl]

/-- The local equations in `ℝ^r × ℝ^d` are those of the vector space. -/
theorem isLocalEquationAt_euclideanProd_iff
    {M : Set (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d)} {c : ℕ}
    {F : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d) → Fin c → ℝ} :
    IsLocalEquationAt ((𝓡 r).prod (𝓡 d)) M x F ↔ IsLocalEquation M x F := by
  have hr : Set.range ((𝓡 r).prod (𝓡 d)) = Set.univ := by
    rw [ModelWithCorners.range_prod]
    simp
  simp only [IsLocalEquationAt, IsLocalEquation, extChartAt_euclideanProd, PartialEquiv.refl_coe,
    id_eq, PartialEquiv.refl_symm, PartialEquiv.refl_target, Set.preimage_id, Set.inter_univ, hr,
    posTangentConeAt_univ, Set.mem_univ, true_and, Function.Surjective]

/-- A linear isomorphism carries the local equations of a set to those of its preimage. -/
theorem isLocalEquation_preimage_equiv_iff {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E') {N : Set E'} {x : E} {c : ℕ}
    {G : E' → Fin c → ℝ} :
    IsLocalEquation (e ⁻¹' N) x (G ∘ e) ↔ IsLocalEquation N (e x) G := by
  constructor
  · intro h
    have h' := IsLocalEquation.comp_linear (e.symm : E' →L[ℝ] E) (x' := e x)
      (F := G ∘ e) (M := e ⁻¹' N) (by simpa using h) fun y => by
        obtain ⟨v, hv⟩ := h.2.1 y
        exact ⟨e v, by simpa using hv⟩
    have h1 : (G ∘ e) ∘ (e.symm : E' →L[ℝ] E) = G := by ext z; simp
    have h2 : (e.symm : E' →L[ℝ] E) ⁻¹' (e ⁻¹' N) = N := by ext z; simp
    rwa [h1, h2] at h'
  · intro h
    refine h.comp_linear (e : E →L[ℝ] E') fun y => ?_
    obtain ⟨v, hv⟩ := h.2.1 y
    exact ⟨e.symm v, by simpa using hv⟩

/-- The tangent space in `ℝ^r × ℝ^d` is that of the Euclidean space `ℝ^(r+d)`. -/
theorem mem_tangentSpaceAt_euclideanProd {N : Set (EuclideanSpace ℝ (Fin r ⊕ Fin d))}
    (x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d)) :
    v ∈ (tangentSpaceAt ((𝓡 r).prod (𝓡 d)) (euclideanPair r d ⁻¹' N) x :
        Submodule ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d))) ↔
      euclideanPair r d v ∈ tangentSpace N (euclideanPair r d x) := by
  refine mem_tangentSpaceAt_iff.trans ?_
  rw [mem_tangentSpace_iff]
  simp only [isLocalEquationAt_euclideanProd_iff, extChartAt_euclideanProd, PartialEquiv.refl_coe,
    id_eq]
  constructor
  · intro h c G hG
    have h' := h c _ ((isLocalEquation_preimage_equiv_iff (euclideanPair r d)).2 hG)
    rw [ContinuousLinearEquiv.comp_right_fderiv] at h'
    exact h'
  · intro h c F hF
    have hG : IsLocalEquation N (euclideanPair r d x) (F ∘ (euclideanPair r d).symm) :=
      (isLocalEquation_preimage_equiv_iff (euclideanPair r d)).1 (by
        convert hF using 1
        ext z
        simp)
    have h' := h c _ hG
    rw [ContinuousLinearEquiv.comp_right_fderiv] at h'
    simpa using h'

/-- For the framing of `ℝ^r` by itself the Gauss plane in `ℝ^r × ℝ^d` is the normal plane in
`ℝ^(r+d)`. -/
theorem gaussPlane_boxFraming_self (N : Set (EuclideanSpace ℝ (Fin r ⊕ Fin d)))
    (x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin d)) :
    (boxFraming (StableFraming.self (EuclideanSpace ℝ (Fin r))) d).gaussPlane
        (euclideanPair r d ⁻¹' N) x =
      (StableFraming.self _).gaussPlane N (euclideanPair r d x) := by
  rw [StableFraming.gaussPlane_self, StableFraming.gaussPlane]
  congr 1
  ext u
  constructor
  · rintro ⟨⟨v, w⟩, ⟨hv, -⟩, rfl⟩
    exact (mem_tangentSpaceAt_euclideanProd x v).1 hv
  · intro hu
    refine ⟨((euclideanPair r d).symm u, 0), ⟨?_, Submodule.mem_top⟩, ?_⟩
    · refine (mem_tangentSpaceAt_euclideanProd x _).2 ?_
      simpa using hu
    · exact (euclideanPair r d).apply_symm_apply u

variable {k : ℕ} {q : Fin (0 + k) → ℕ}

/-- A family in `ℝ^r × ℝ^d × |Δ^l|_e` from one over the Euclidean space `ℝ^r`. -/
def totalOfEuclidean (M : Set (EuclideanSpace ℝ (Fin r) × (Fin d → ℝ) × ExtSimplex l)) :
    Set (Total r d l) :=
  {x | (WithLp.toLp 2 x.1, x.2) ∈ M}

/-- A family over the Euclidean space `ℝ^r` from one in `ℝ^r × ℝ^d × |Δ^l|_e`. -/
def euclideanOfTotal (M : Set (Total r d l)) :
    Set (EuclideanSpace ℝ (Fin r) × (Fin d → ℝ) × ExtSimplex l) :=
  {x | (WithLp.ofLp x.1, x.2) ∈ M}

/-- The homeomorphism of the two total spaces. -/
def totalHomeomorph (r d l : ℕ) :
    EuclideanSpace ℝ (Fin r) × (Fin d → ℝ) × ExtSimplex l ≃ₜ Total r d l :=
  (PiLp.homeomorph 2 fun _ : Fin r => ℝ).prodCongr (Homeomorph.refl _)

/-- In the charts a family over the Euclidean space is its image in the ambient space. -/
theorem familyInChart_euclidean (v : EuclideanSpace ℝ (Fin r))
    (M : Set (EuclideanSpace ℝ (Fin r) × (Fin d → ℝ) × ExtSimplex l)) :
    familyInChart v M = Total.toAmbient '' totalOfEuclidean M := by
  ext e
  simp only [familyInChart, coordinatesAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    id_eq, PartialEquiv.refl_source, Set.preimage_univ, Set.inter_univ]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(WithLp.ofLp x.1, x.2), hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(WithLp.toLp 2 x.1, x.2), hx, rfl⟩

/-- The coordinates of a point of the Euclidean space in its chart. -/
theorem coordinatesAt_euclidean (v : EuclideanSpace ℝ (Fin r))
    (x : EuclideanSpace ℝ (Fin r) × (Fin d → ℝ) × ExtSimplex l) :
    coordinatesAt v x = Total.toAmbient (WithLp.ofLp x.1, x.2) := by
  simp only [coordinatesAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  rfl

/-- The members of a family over the Euclidean space are the preimages of its fibres. -/
theorem member_euclidean (M : Set (EuclideanSpace ℝ (Fin r) × (Fin d → ℝ) × ExtSimplex l))
    (s : ExtSimplex l) : member M s = euclideanPair r d ⁻¹' fibre (totalOfEuclidean M) s :=
  rfl

end HigherTangle
