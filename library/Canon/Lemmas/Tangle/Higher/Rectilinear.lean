import Canon.Lemmas.Tangle.Higher.Juxtapose
import Canon.Tangle.Higher.Empty

/-!
# Rectilinear maps of framed tangles

A rectilinear map `x ↦ c • x + a` of `ℝ^r`, with `c ≠ 0`, acts on the framed tangles in
`ℝ^r × ℝ^e × ℝ^n`: the translations are in `Canon.Lemmas.Tangle.Higher.Juxtapose`, and this file
adds the scalings.  A scaling changes the normal planes of a tangle: the normal plane of the
scaled manifold is the image of the normal plane under the inverse transpose of the scaling, and
the framing is carried along by the action of this linear automorphism on the Grassmannian.

## Main definitions

* `RealGrassmannian.mapEquiv B`: the action of a linear automorphism `B` on the Grassmannian; it
  is continuous (`RealGrassmannian.continuous_mapEquiv`).
* `HigherTangle.Framing.mapEquiv`: the image of a framed subset under a linear automorphism.
* `HigherTangle.scaleV r d c`: the scaling by `c` of the first `r` coordinates of `ℝ^r × ℝ^d`.
* `HigherBord.PBordSimplex.scale`, `HigherTangle.TangSimplex.scale`: the scaled families.
* `HigherTangle.TangSimplex.existsUnique_iUnion`: a finite family of simplices of framed tangles
  with the same intervals and pairwise disjoint manifolds has exactly one union.
-/

open Module

namespace RealGrassmannian

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The image of a plane under a linear automorphism `B` of `E`, as a map of the Grassmannian. -/
noncomputable def mapEquiv (B : E ≃L[ℝ] E) (P : RealGrassmannian d E) : RealGrassmannian d E :=
  ⟨(P.toSubmodule.map (B : E →ₗ[ℝ] E)).starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]
    exact (LinearEquiv.finrank_map_eq B.toLinearEquiv P.toSubmodule).trans P.2.2⟩

/-- The plane of the image of a point of the Grassmannian under a linear automorphism. -/
theorem toSubmodule_mapEquiv (B : E ≃L[ℝ] E) (P : RealGrassmannian d E) :
    (mapEquiv B P).toSubmodule = P.toSubmodule.map (B : E →ₗ[ℝ] E) :=
  Submodule.range_starProjection _

/-- Two points of the Grassmannian with the same plane are equal. -/
theorem eq_of_toSubmodule_eq {P Q : RealGrassmannian d E} (h : P.toSubmodule = Q.toSubmodule) :
    P = Q :=
  Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff P.2.1 Q.2.1).mpr h)

/-- The image of `P` under `B` is the only point `Q` of the Grassmannian whose projection fixes
the image under `B` of the plane of `P`. -/
theorem eq_mapEquiv_iff (B : E ≃L[ℝ] E) (P Q : RealGrassmannian d E) :
    Q = mapEquiv B P ↔ Q.1 ∘L ((B : E →L[ℝ] E) ∘L P.1) = (B : E →L[ℝ] E) ∘L P.1 := by
  constructor
  · rintro rfl
    ext x
    exact Submodule.starProjection_eq_self_iff.2 ⟨P.1 x, ⟨x, rfl⟩, rfl⟩
  · intro h
    have hle : P.toSubmodule.map (B : E →ₗ[ℝ] E) ≤ Q.toSubmodule := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨B (P.1 x), congrArg (fun f : E →L[ℝ] E => f x) h⟩
    have heq : P.toSubmodule.map (B : E →ₗ[ℝ] E) = Q.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hle
        (((LinearEquiv.finrank_map_eq B.toLinearEquiv P.toSubmodule).trans P.2.2).trans
          Q.2.2.symm)
    exact eq_of_toSubmodule_eq (heq.symm.trans (toSubmodule_mapEquiv B P).symm)

/-- The action of a linear automorphism on the Grassmannian is continuous. -/
theorem continuous_mapEquiv (B : E ≃L[ℝ] E) :
    Continuous (mapEquiv (d := d) B) := by
  have : CompactSpace (RealGrassmannian d E) :=
    isCompact_iff_compactSpace.mp (StarProjection.isCompact_setOf_finrank_range_eq d)
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have hset : mapEquiv B ⁻¹' C = Prod.fst ''
      ({pq : RealGrassmannian d E × RealGrassmannian d E |
        pq.2.1 ∘L ((B : E →L[ℝ] E) ∘L pq.1.1) = (B : E →L[ℝ] E) ∘L pq.1.1} ∩
          Prod.snd ⁻¹' C) := by
    ext P
    constructor
    · intro hP
      exact ⟨(P, mapEquiv B P), ⟨(eq_mapEquiv_iff B P _).1 rfl, hP⟩, rfl⟩
    · rintro ⟨⟨P', Q⟩, ⟨hQ, hC'⟩, rfl⟩
      have : Q = mapEquiv B P' := (eq_mapEquiv_iff B P' Q).2 hQ
      exact this ▸ hC'
  rw [hset]
  refine isClosedMap_fst_of_compactSpace _ (IsClosed.inter ?_ (hC.preimage continuous_snd))
  exact isClosed_eq
    ((continuous_subtype_val.comp continuous_snd).clm_comp
      (continuous_const.clm_comp (continuous_subtype_val.comp continuous_fst)))
    (continuous_const.clm_comp (continuous_subtype_val.comp continuous_fst))

/-- A linear automorphism that fixes every vector acts trivially on the Grassmannian. -/
theorem mapEquiv_of_forall_apply_eq (B : E ≃L[ℝ] E) (h : ∀ v, B v = v)
    (P : RealGrassmannian d E) : mapEquiv B P = P := by
  refine eq_of_toSubmodule_eq ?_
  rw [toSubmodule_mapEquiv]
  have hB : (B : E →ₗ[ℝ] E) = LinearMap.id := LinearMap.ext h
  rw [hB, Submodule.map_id]

/-- The action of a composite of linear automorphisms on the Grassmannian. -/
theorem mapEquiv_mapEquiv (B B' B'' : E ≃L[ℝ] E) (h : ∀ v, B' (B v) = B'' v)
    (P : RealGrassmannian d E) : mapEquiv B' (mapEquiv B P) = mapEquiv B'' P := by
  refine eq_of_toSubmodule_eq ?_
  have hB : (B' : E →ₗ[ℝ] E) ∘ₗ (B : E →ₗ[ℝ] E) = (B'' : E →ₗ[ℝ] E) := LinearMap.ext h
  rw [toSubmodule_mapEquiv, toSubmodule_mapEquiv, toSubmodule_mapEquiv, ← Submodule.map_comp, hB]

end RealGrassmannian

namespace HigherTangle

open HigherBord

section FramingMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A local equation of `M` at `A x`, for a linear automorphism `A`, gives a local equation of
the preimage of `M` at `x`. -/
theorem isLocalEquation_preimage_equiv [NormedSpace ℝ E] (A : E ≃L[ℝ] E) {M : Set E} {x : E}
    {c : ℕ} {G : E → Fin c → ℝ} (h : IsLocalEquation M (A x) G) :
    IsLocalEquation (A ⁻¹' M) x (G ∘ A) :=
  h.comp_linear (A : E →L[ℝ] E) fun y => by
    obtain ⟨e, he⟩ := h.2.1 y
    exact ⟨A.symm e, by simpa using he⟩

/-- The tangent space of the preimage of a submanifold under a linear automorphism `A` is the
preimage of the tangent space. -/
theorem tangentSpace_preimage_equiv (A : E ≃L[ℝ] E) {M : Set E} {x : E} {c : ℕ}
    {G : E → Fin c → ℝ} (h : IsLocalEquation M (A x) G) (hx : A x ∈ M) :
    tangentSpace (A ⁻¹' M) x = (tangentSpace M (A x)).comap (A : E →ₗ[ℝ] E) := by
  have hd : fderiv ℝ (G ∘ A) x = (fderiv ℝ G (A x)).comp (A : E →L[ℝ] E) :=
    fderiv_comp_linear h.1 (A : E →L[ℝ] E) x
  rw [tangentSpace_eq_ker (isLocalEquation_preimage_equiv A h) hx, tangentSpace_eq_ker h hx, hd]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The orthogonal complement of the image of a subspace under a linear automorphism `A` is the
image of its orthogonal complement under the inverse transpose `B` of `A`. -/
theorem orthogonal_comap_symm (A B : E ≃L[ℝ] E)
    (hAB : ∀ x y, inner ℝ (B x) (A y) = inner ℝ x y) (T : Submodule ℝ E) :
    (T.comap (A.symm : E →ₗ[ℝ] E))ᗮ = Tᗮ.map (B : E →ₗ[ℝ] E) := by
  ext w
  rw [Submodule.mem_orthogonal', Submodule.mem_map]
  constructor
  · intro h
    refine ⟨B.symm w, (Submodule.mem_orthogonal' _ _).2 fun t ht => ?_, B.apply_symm_apply w⟩
    have h1 := h (A t) (by simpa using ht)
    have h2 := hAB (B.symm w) t
    rw [B.apply_symm_apply] at h2
    rw [← h2]
    exact h1
  · rintro ⟨z, hz, rfl⟩ u hu
    have h2 := hAB z (A.symm u)
    rw [A.apply_symm_apply] at h2
    exact h2.trans ((Submodule.mem_orthogonal' _ _).1 hz _ hu)

/-- The image of a framed subset under a linear automorphism `A` that, with its inverse
transpose `B`, preserves the base plane: the plane at a point is the image under `B` of the plane
of the given framing at the point that is carried to it. -/
noncomputable def Framing.mapEquiv {c : ℕ} {M : Set E} {P₀ : Submodule ℝ E}
    (F : Framing (StableFraming.self _) c M P₀) (A B : E ≃L[ℝ] E)
    (hAB : ∀ x y, inner ℝ (B x) (A y) = inner ℝ x y)
    (hP₀ : P₀.map (B : E →ₗ[ℝ] E) = P₀) {M' : Set E} (hM : M' = A.symm ⁻¹' M) :
    Framing (StableFraming.self _) c M' P₀ :=
  Framing.ofEuclidean
    (isSubmanifold := fun x hx => by
      subst hM
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ hx
      exact ⟨_, isLocalEquation_preimage_equiv A.symm hG⟩)
    (toFun := fun x t => RealGrassmannian.mapEquiv B (F.toFun ⟨A.symm x, hM.subset x.2⟩ t))
    (continuous_toFun := by
      have h1 : Continuous fun p : ↥M' × unitInterval =>
          ((⟨A.symm (p.1 : E), hM.subset p.1.2⟩ : M), p.2) :=
        ((A.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
          _).prodMk continuous_snd
      exact (RealGrassmannian.continuous_mapEquiv B).comp (F.continuous_toFun.comp h1))
    (map_zero := fun x => by
      obtain ⟨x, hx⟩ := x
      subst hM
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ hx
      rw [RealGrassmannian.toSubmodule_mapEquiv, F.map_zero_eq ⟨A.symm x, hx⟩,
        tangentSpace_preimage_equiv A.symm hG hx, orthogonal_comap_symm A B hAB])
    (map_one := fun x => by
      rw [RealGrassmannian.toSubmodule_mapEquiv, F.map_one, hP₀])

end FramingMap

section ScaleV

variable {r d : ℕ}

/-- The linear automorphism of `ℝ^r × ℝ^d` that multiplies the first `r` coordinates by `c`. -/
noncomputable def scaleV (r d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin r ⊕ Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v =>
        WithLp.toLp 2 (Sum.elim (fun i => c * v (Sum.inl i)) fun j => v (Sum.inr j))
      invFun := fun v =>
        WithLp.toLp 2 (Sum.elim (fun i => c⁻¹ * v (Sum.inl i)) fun j => v (Sum.inr j))
      map_add' := fun v w => by
        ext i
        rcases i with i | j
        · simp [mul_add]
        · simp
      map_smul' := fun a v => by
        ext i
        rcases i with i | j
        · simp [mul_left_comm]
        · simp
      left_inv := fun v => by
        ext i
        rcases i with i | j
        · simp [hc]
        · simp
      right_inv := fun v => by
        ext i
        rcases i with i | j
        · simp [hc]
        · simp }

@[simp]
theorem scaleV_apply_inl (c : ℝ) (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) (i : Fin r) :
    scaleV r d c hc v (Sum.inl i) = c * v (Sum.inl i) :=
  rfl

@[simp]
theorem scaleV_apply_inr (c : ℝ) (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) (j : Fin d) :
    scaleV r d c hc v (Sum.inr j) = v (Sum.inr j) :=
  rfl

@[simp]
theorem scaleV_symm_apply_inl (c : ℝ) (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin r ⊕ Fin d))
    (i : Fin r) : (scaleV r d c hc).symm v (Sum.inl i) = c⁻¹ * v (Sum.inl i) :=
  rfl

@[simp]
theorem scaleV_symm_apply_inr (c : ℝ) (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin r ⊕ Fin d))
    (j : Fin d) : (scaleV r d c hc).symm v (Sum.inr j) = v (Sum.inr j) :=
  rfl

/-- The scaling by `c⁻¹` of the first coordinates is the inverse transpose of the scaling by
`c`. -/
theorem inner_scaleV_inv (c : ℝ) (hc : c ≠ 0) (v w : EuclideanSpace ℝ (Fin r ⊕ Fin d)) :
    inner ℝ (scaleV r d c⁻¹ (inv_ne_zero hc) v) (scaleV r d c hc w) = inner ℝ v w := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, scaleV_apply_inl, scaleV_apply_inr]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  field_simp

/-- The scalings of the first `r` coordinates preserve the base plane. -/
theorem map_scaleV_basePlane (r e n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (basePlane r e n).map (scaleV r (e + n) c hc : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) = basePlane r e n := by
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩ j
    exact hz j
  · intro hw
    exact ⟨(scaleV r (e + n) c hc).symm w, fun j => hw j,
      (scaleV r (e + n) c hc).apply_symm_apply w⟩

end ScaleV

end HigherTangle

namespace HigherBord

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-- The image of a family of bordisms under the scaling of `ℝ^r` by a factor `c ≠ 0` is a family
of bordisms with the same intervals. -/
theorem PBordSimplex.exists_scale (c : ℝ) (hc : c ≠ 0) (σ : PBordSimplex r n d k l) :
    ∃ τ : PBordSimplex r n d k l, τ.I = σ.I ∧ τ.M = {x | (c⁻¹ • x.1, x.2) ∈ σ.M} := by
  obtain ⟨τ, hI, hM⟩ := σ.exists_image_linearEquiv
    (LinearEquiv.smulOfNeZero ℝ (Fin r → ℝ) c hc).toContinuousLinearEquiv
  refine ⟨τ, hI, hM.trans ?_⟩
  ext x
  rfl

/-- The image of a family of bordisms under the scaling of `ℝ^r` by a factor `c ≠ 0`. -/
def PBordSimplex.scale (c : ℝ) (hc : c ≠ 0) (σ : PBordSimplex r n d k l) :
    PBordSimplex r n d k l where
  I := σ.I
  M := {x | (c⁻¹ • x.1, x.2) ∈ σ.M}
  subset_box x hx := σ.subset_box (c⁻¹ • x.1, x.2) hx
  isBounded := by
    obtain ⟨τ, -, hM⟩ := σ.exists_scale c hc
    exact hM ▸ τ.isBounded
  isClosed := by
    obtain ⟨τ, hI, hM⟩ := σ.exists_scale c hc
    have h := τ.isClosed
    rwa [hI, hM] at h
  proper := by
    obtain ⟨τ, hI, hM⟩ := σ.exists_scale c hc
    have h := τ.proper
    rwa [hI, hM] at h
  submersion := by
    obtain ⟨τ, -, hM⟩ := σ.exists_scale c hc
    have h := τ.submersion
    rwa [hM] at h
  cut_submersive := by
    obtain ⟨τ, hI, hM⟩ := σ.exists_scale c hc
    have h := τ.cut_submersive
    rwa [hI, hM] at h

end HigherBord

namespace HigherTangle

open HigherBord

section Scale

variable {r e n l m : ℕ} {k k' : Fin (e + n) → ℕ}

/-- The fibres of the image of a family under the scaling of `ℝ^r` by `c` are the images of the
fibres. -/
theorem fibre_scale {d : ℕ} (c : ℝ) (hc : c ≠ 0) (M : Set (Total r d l)) (s : ExtSimplex l) :
    fibre {x : Total r d l | (c⁻¹ • x.1, x.2) ∈ M} s = (scaleV r d c hc).symm ⁻¹' fibre M s :=
  rfl

/-- The image of a simplex of framed tangles under the scaling of `ℝ^r` by a factor `c ≠ 0`: the
manifold is scaled, and the plane at a point is the plane of the given framing at the point that
is carried to it, with its `ℝ^r` components divided by `c`. -/
noncomputable def TangSimplex.scale (c : ℝ) (hc : c ≠ 0) (σ : TangSimplex r e n k l) :
    TangSimplex r e n k l where
  toPBordSimplex := σ.toPBordSimplex.scale c hc
  framing s := (σ.framing s).mapEquiv (scaleV r (e + n) c hc)
    (scaleV r (e + n) c⁻¹ (inv_ne_zero hc)) (inner_scaleV_inv c hc)
    (map_scaleV_basePlane r e n c⁻¹ (inv_ne_zero hc)) (fibre_scale c hc σ.M s)
  continuous_framing := by
    have h1 : Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
        q.1 ∈ fibre (σ.toPBordSimplex.scale c hc).M q.2} × unitInterval =>
        ((⟨((scaleV r (e + n) c hc).symm p.1.1.1, p.1.1.2), p.1.2⟩ :
          {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l // q.1 ∈ fibre σ.M q.2}),
          p.2) :=
      ((((scaleV r (e + n) c hc).symm.continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk
            continuous_snd
    exact (RealGrassmannian.continuous_mapEquiv _).comp (σ.continuous_framing.comp h1)

namespace TangSimplex

/-- The planes of the framing of a scaled simplex: a vector lies in the plane at a point exactly
when the vector with its `ℝ^r` components multiplied by `c` lies in the plane of the given
framing at the point that is carried to it. -/
theorem mem_scale_framing_iff (c : ℝ) (hc : c ≠ 0) (σ : TangSimplex r e n k l) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre (σ.scale c hc).M s)
    (t : unitInterval) (u : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :
    u ∈ (((σ.scale c hc).framing s).toFun ⟨v, hv⟩ t).toSubmodule ↔
      scaleV r (e + n) c hc u ∈
        ((σ.framing s).toFun ⟨(scaleV r (e + n) c hc).symm v, hv⟩ t).toSubmodule := by
  have hinv : ∀ z : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)),
      scaleV r (e + n) c hc (scaleV r (e + n) c⁻¹ (inv_ne_zero hc) z) = z := fun z => by
    ext i
    rcases i with i | j
    · simp [hc]
    · simp
  have hinv' : ∀ z : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)),
      scaleV r (e + n) c⁻¹ (inv_ne_zero hc) (scaleV r (e + n) c hc z) = z := fun z => by
    ext i
    rcases i with i | j
    · simp [hc]
    · simp
  change u ∈ (RealGrassmannian.mapEquiv (scaleV r (e + n) c⁻¹ (inv_ne_zero hc))
    ((σ.framing s).toFun ⟨(scaleV r (e + n) c hc).symm v, hv⟩ t)).toSubmodule ↔ _
  rw [RealGrassmannian.toSubmodule_mapEquiv, Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    change scaleV r (e + n) c hc (scaleV r (e + n) c⁻¹ (inv_ne_zero hc) z) ∈ _
    rw [hinv]
    exact hz
  · intro h
    exact ⟨_, h, hinv' u⟩

/-- Scalings commute with the spatial structure maps. -/
theorem scale_spatial (c : ℝ) (hc : c ≠ 0) (f : Fin (m + 1) → Fin (l + 1))
    (σ : TangSimplex r e n k l) : (σ.spatial f).scale c hc = (σ.scale c hc).spatial f :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl

/-- Scalings commute with the simplicial structure maps. -/
theorem scale_reindex (c : ℝ) (hc : c ≠ 0)
    (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1)) (σ : TangSimplex r e n k l) :
    (σ.reindex g).scale c hc = (σ.scale c hc).reindex g :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl

/-- The scaling by `1` is the identity. -/
theorem scale_one (σ : TangSimplex r e n k l) : σ.scale 1 one_ne_zero = σ := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => ?_
  · ext x
    change ((1 : ℝ)⁻¹ • x.1, x.2) ∈ σ.M ↔ x ∈ σ.M
    rw [inv_one, one_smul]
  · have h0 : (scaleV r (e + n) 1 one_ne_zero).symm v = v := by
      ext i
      rcases i with i | j <;> simp
    change RealGrassmannian.mapEquiv _ ((σ.framing s).toFun ⟨_, hv⟩ t) = _
    rw [RealGrassmannian.mapEquiv_of_forall_apply_eq _ fun z => by
      ext i
      rcases i with i | j <;> simp]
    exact σ.framing_congr_point s h0 _ hv' t

/-- Scaling by `c` and then by `c'` is scaling by `c' * c`. -/
theorem scale_scale (c c' : ℝ) (hc : c ≠ 0) (hc' : c' ≠ 0) (σ : TangSimplex r e n k l) :
    (σ.scale c hc).scale c' hc' = σ.scale (c' * c) (mul_ne_zero hc' hc) := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => ?_
  · ext x
    change (c⁻¹ • c'⁻¹ • x.1, x.2) ∈ σ.M ↔ ((c' * c)⁻¹ • x.1, x.2) ∈ σ.M
    rw [smul_smul, mul_inv_rev]
  · have h0 : (scaleV r (e + n) c hc).symm ((scaleV r (e + n) c' hc').symm v) =
        (scaleV r (e + n) (c' * c) (mul_ne_zero hc' hc)).symm v := by
      ext i
      rcases i with i | j
      · simp [mul_inv_rev, mul_assoc]
      · simp
    change RealGrassmannian.mapEquiv _ (RealGrassmannian.mapEquiv _
      ((σ.framing s).toFun ⟨_, hv⟩ t)) = RealGrassmannian.mapEquiv _
        ((σ.framing s).toFun ⟨_, hv'⟩ t)
    rw [RealGrassmannian.mapEquiv_mapEquiv _ _
      (scaleV r (e + n) (c' * c)⁻¹ (inv_ne_zero (mul_ne_zero hc' hc))) fun z => by
        ext i
        rcases i with i | j
        · simp [mul_inv_rev, mul_assoc, mul_left_comm]
        · simp]
    exact congrArg _ (σ.framing_congr_point s h0 _ _ t)

/-- Scaling after a translation is the translation by the scaled vector after the scaling. -/
theorem scale_translate (c : ℝ) (hc : c ≠ 0) (a : Fin r → ℝ) (σ : TangSimplex r e n k l) :
    (σ.translate a).scale c hc = (σ.scale c hc).translate (c • a) := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => ?_
  · ext x
    change (c⁻¹ • x.1 - a, x.2) ∈ σ.M ↔ (c⁻¹ • (x.1 - c • a), x.2) ∈ σ.M
    rw [smul_sub, inv_smul_smul₀ hc]
  · have h0 : (scaleV r (e + n) c hc).symm v + -inlVec (e + n) a =
        (scaleV r (e + n) c hc).symm (v + -inlVec (e + n) (c • a)) := by
      ext i
      rcases i with i | j
      · simp [inlVec, hc]
      · simp [inlVec]
    exact congrArg (RealGrassmannian.mapEquiv (scaleV r (e + n) c⁻¹ (inv_ne_zero hc)))
      (σ.framing_congr_point s h0 _ _ t)

/-- A simplex of framed tangles lies over the open unit disk of `ℝ^r` after a rescaling: for
some `c > 0` the sum of the squares of the `ℝ^r` coordinates is less than `1` at every point of
the manifold of the simplex scaled by `c`. -/
theorem exists_scale_sum_sq_lt_one (σ : TangSimplex r e n k l) :
    ∃ (c : ℝ) (hc : 0 < c), ∀ x ∈ (σ.scale c hc.ne').M, ∑ i, x.1 i ^ 2 < 1 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  have hB : 0 < |C| + 1 := by positivity
  have hD : 0 < (r : ℝ) * (|C| + 1) + 1 := by positivity
  refine ⟨((r : ℝ) * (|C| + 1) + 1)⁻¹, inv_pos.2 hD, fun x hx => ?_⟩
  have hx' : ((((r : ℝ) * (|C| + 1) + 1)⁻¹)⁻¹ • x.1, x.2) ∈ σ.M := hx
  rw [inv_inv] at hx'
  have h1 : ‖((r : ℝ) * (|C| + 1) + 1) • x.1‖ ≤ C := hC _ ⟨_, hx', rfl⟩
  have h2 : ∀ i, x.1 i ^ 2 ≤ ((|C| + 1) / ((r : ℝ) * (|C| + 1) + 1)) ^ 2 := by
    intro i
    have h3 := (norm_le_pi_norm (((r : ℝ) * (|C| + 1) + 1) • x.1) i).trans h1
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hD] at h3
    have h4 : |x.1 i| ≤ (|C| + 1) / ((r : ℝ) * (|C| + 1) + 1) := by
      rw [le_div_iff₀ hD]
      have := le_abs_self C
      nlinarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h5 : ∑ i, x.1 i ^ 2 ≤ (r : ℝ) * ((|C| + 1) / ((r : ℝ) * (|C| + 1) + 1)) ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => x.1 i ^ 2) _ fun i _ => h2 i
    simpa using this
  have h6 : (r : ℝ) * ((|C| + 1) / ((r : ℝ) * (|C| + 1) + 1)) ^ 2 < 1 := by
    rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hD 2)]
    have hr : (0 : ℝ) ≤ (r : ℝ) * ((r : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos r with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ r := by exact_mod_cast h
        nlinarith
    nlinarith [mul_nonneg hr (sq_nonneg (|C| + 1)),
      mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hB.le]
  exact lt_of_le_of_lt h5 h6

end TangSimplex

end Scale

section Family

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ}

/-- A finite family of simplices of framed tangles with the same intervals and pairwise disjoint
manifolds has exactly one union: a simplex with these intervals whose manifold is the union of
the manifolds of the family and whose framing restricts to the framing of each member. -/
theorem TangSimplex.existsUnique_iUnion {m : ℕ} (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (σ : Fin m → TangSimplex r e n k l) (hI : ∀ j, (σ j).I = I)
    (hd : ∀ i j, i ≠ j → Disjoint (σ i).M (σ j).M) :
    ∃! ρ : TangSimplex r e n k l, ρ.I = I ∧ ρ.M = ⋃ j, (σ j).M ∧
      ∀ j s v (hv : v ∈ fibre (σ j).M s) (hv' : v ∈ fibre ρ.M s) t,
        (ρ.framing s).toFun ⟨v, hv'⟩ t = ((σ j).framing s).toFun ⟨v, hv⟩ t := by
  have hex : ∃ ρ : TangSimplex r e n k l, ρ.I = I ∧ ρ.M = ⋃ j, (σ j).M ∧
      ∀ j s v (hv : v ∈ fibre (σ j).M s) (hv' : v ∈ fibre ρ.M s) t,
        (ρ.framing s).toFun ⟨v, hv'⟩ t = ((σ j).framing s).toFun ⟨v, hv⟩ t := by
    induction m with
    | zero =>
      refine ⟨TangSimplex.empty r I, rfl, ?_, fun j => j.elim0⟩
      change (∅ : Set (Total r (e + n) l)) = _
      rw [Set.iUnion_of_empty]
    | succ m ih =>
      obtain ⟨ρ', h1, h2, h3⟩ := ih (fun j => σ j.castSucc) (fun j => hI _)
        fun i j hij => hd _ _ fun h => hij (Fin.castSucc_injective m h)
      have hI' : (σ (Fin.last m)).I = ρ'.I := (hI _).trans h1.symm
      have hd' : Disjoint ρ'.M (σ (Fin.last m)).M := by
        rw [h2, Set.disjoint_iUnion_left]
        exact fun j => hd _ _ (Fin.castSucc_lt_last j).ne
      refine ⟨ρ'.union (σ (Fin.last m)) hI' hd', h1, ?_, ?_⟩
      · change ρ'.M ∪ (σ (Fin.last m)).M = _
        rw [h2]
        ext x
        simp only [Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro (⟨j, hj⟩ | h)
          · exact ⟨j.castSucc, hj⟩
          · exact ⟨Fin.last m, h⟩
        · rintro ⟨j, hj⟩
          induction j using Fin.lastCases with
          | last => exact Or.inr hj
          | cast j => exact Or.inl ⟨j, hj⟩
      · intro j
        induction j using Fin.lastCases with
        | last =>
          exact fun s v hv hv' t => TangSimplex.union_toFun_right ρ' _ hI' hd' s v hv hv' t
        | cast j =>
          intro s v hv hv' t
          have hv'' : v ∈ fibre ρ'.M s := by
            change (_ : Total r (e + n) l) ∈ ρ'.M
            rw [h2]
            exact Set.mem_iUnion.2 ⟨j, hv⟩
          rw [TangSimplex.union_toFun_left ρ' _ hI' hd' s v hv'' hv' t]
          exact h3 j s v hv hv'' t
  obtain ⟨ρ, h1, h2, h3⟩ := hex
  refine ⟨ρ, ⟨h1, h2, h3⟩, ?_⟩
  rintro ρ' ⟨h1', h2', h3'⟩
  refine TangSimplex.ext_framing (PBordSimplex.ext (h1'.trans h1.symm) (h2'.trans h2.symm))
    fun s v hv hv' t => ?_
  have hv₀ : ((fun i => v (Sum.inl i), fun j => v (Sum.inr j), s) : Total r (e + n) l) ∈
      ⋃ j, (σ j).M := h2' ▸ hv
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hv₀
  rw [h3' j s v hj hv t, h3 j s v hj hv' t]

end Family

end HigherTangle
