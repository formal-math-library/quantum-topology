/-
The faces of a band in a closed 4-manifold.
-/
import Canon.Lemmas.Supplements.FilledBordism.Band
import Canon.Lemmas.Supplements.FilledBordism.SegmentInclusion
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.FurtherNotions.ClosedCells
import Canon.Lemmas.FurtherNotions.FilledBordism.Faces

/-!
# The faces of a band

A band is the part of a closed 4-manifold where a function `f` is not negative and a function `u`
lies between two heights.  Its faces are hypersurfaces: the levels of `u`, and the coloured
boundary, where `f` vanishes.

## Main results

* `Supplements.exists_basis_graph`: positive bases along a hypersurface.
* `Supplements.IsBand.isFace`: a hypersurface that is a level is a face.
* `Supplements.IsBand.exists_basis_of_preservesAt`: positive bases are sent to positive frames.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FurtherNotions
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-- Multiples of the first vector of a basis may be added to the others, keeping the orientation. -/
theorem exists_basis_shear {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (B : Basis (Fin (n + 1)) ℝ V) (c : Fin n → ℝ) :
    ∃ B' : Basis (Fin (n + 1)) ℝ V, B'.orientation = B.orientation ∧ B' 0 = B 0 ∧
      ∀ i : Fin n, B' i.succ = B i.succ + c i • B 0 := by
  let f : V →ₗ[ℝ] ℝ := B.constr ℝ (Fin.cons 0 c)
  have hf0 : f (B 0) = 0 := B.constr_basis ℝ _ 0
  have hfs : ∀ i : Fin n, f (B i.succ) = c i := fun i => B.constr_basis ℝ _ i.succ
  refine ⟨B.map (LinearEquiv.transvection hf0), ?_, ?_, fun i => ?_⟩
  · have : FiniteDimensional ℝ V := B.finiteDimensional_of_finite
    rw [Basis.orientation_map, Orientation.map_eq_iff_det_pos _ _ (finrank_eq_card_basis B).symm,
      LinearEquiv.transvection.coe_toLinearMap, LinearMap.transvection.det, hf0]
    norm_num
  · rw [Basis.map_apply, LinearEquiv.transvection.apply, hf0, zero_smul, add_zero]
  · rw [Basis.map_apply, LinearEquiv.transvection.apply, hfs]

section Graph

variable {n : ℕ} {F H H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {J : ModelWithCorners ℝ F H} {S N : Type} [TopologicalSpace S] [ChartedSpace H' S]
  [IsManifold I ∞ S] [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]

/-- Let `S` be the graph of the function `ζ` in the coordinates `μ` of a manifold.  A vector along
which the first coordinate decreases, followed by a positive basis of `S`, is a positive basis. -/
theorem exists_basis_graph (hF : finrank ℝ F = n + 1) {oS : Manifold.Orientation I S}
    {o : Manifold.Orientation J N} {μ : ℝ × S → N} {ζ : S → ℝ} {x : S}
    (hζ : MDifferentiableAt I 𝓘(ℝ, ℝ) ζ x)
    (hμ : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) J μ (ζ x, x))
    (h : ((-Manifold.lineOrientation).prod oS).PreservesAt o μ (ζ x, x))
    (b : Basis (Fin n) ℝ (TangentSpace I x))
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oS.toFun x) :
    ∃ B : Basis (Fin (n + 1)) ℝ (TangentSpace J (μ (ζ x, x))),
      (B.reindex (finCongr hF.symm)).orientation = o.toFun (μ (ζ x, x)) ∧
      B 0 = mfderiv (𝓘(ℝ, ℝ).prod I) J μ (ζ x, x) ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∧
      ∀ i : Fin n, B i.succ = mfderiv I J (fun x => μ (ζ x, x)) x (b i) := by
  obtain ⟨B₁, hB₁, h0, hs⟩ := exists_basis_cons oS (ζ x, x) b hb
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) ζ x
  obtain ⟨B₂, hB₂, h0', hs'⟩ := exists_basis_shear B₁ fun i => -D (b i)
  obtain ⟨c, hc, hBc⟩ := h.exists_basis ((finrank_real_prod_euclideanSpace n).trans hF.symm)
    (B₂.reindex (finCongr (finrank_real_prod_euclideanSpace n).symm))
    (by rw [Basis.orientation_reindex, hB₂, ← Basis.orientation_reindex, hB₁])
  have hcB : ∀ i, c.reindex (finCongr hF) i =
      mfderiv (𝓘(ℝ, ℝ).prod I) J μ (ζ x, x) (B₂ i) := fun i => by
    refine (Basis.reindex_apply _ _ _).trans ((hBc (Fin.cast
      (finrank_real_prod_euclideanSpace n).symm i)).symm.trans (congrArg _ ?_))
    exact Basis.reindex_apply _ _ _
  have hγ : HasMFDerivAt I (𝓘(ℝ, ℝ).prod I) (fun x => (ζ x, x)) x
      (D.prod (ContinuousLinearMap.id ℝ _)) := hζ.hasMFDerivAt.prodMk (hasMFDerivAt_id x)
  have hd : HasMFDerivAt I J (fun x => μ (ζ x, x)) x _ := HasMFDerivAt.comp x hμ.hasMFDerivAt hγ
  refine ⟨c.reindex (finCongr hF), ?_, (hcB 0).trans (congrArg _ (h0'.trans h0)),
    fun i => (hcB i.succ).trans ?_⟩
  · rw [← hc]
    congr 1
    exact Basis.eq_of_apply_eq fun i => by
      rw [Basis.reindex_apply, Basis.reindex_apply]
      rfl
  · refine Eq.trans (congrArg _ ?_) (congrArg (fun A => A (b i)) hd.mfderiv).symm
    rw [hs', hs, h0]
    refine Prod.ext ?_ ?_
    · show (0 : ℝ) + -D (b i) * -1 = D (b i)
      ring
    · exact (congrArg (b i + ·) (smul_zero (-D (b i)))).trans (add_zero _)

end Graph

section Band

variable {X P : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {φ : P → OrthonormalFrameB 4 E} {F H : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] {hF : finrank ℝ F = 4}
  {G G' : Set (GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0)} {o : Manifold.Orientation J N} {r : ℕ}
  {v : N → Fin r → ℝ} {u : N → ℝ} {a b a' b' : ℝ}

/-- At every point of a band some positive basis is a frame. -/
theorem IsBand.exists_basis (h : IsBand hF φ G o v u a b) {x : N}
    (h0 : 0 ≤ extendZero r (v x) 0) (hx : u x ∈ Ioo a b) :
    ∃ B : Basis (Fin 4) ℝ (TangentSpace J x),
      (B.reindex (finCongr hF.symm)).orientation = o.toFun x ∧ ∃ q : P, ∀ i,
        ((Total.toInf ((bandMap v u x).1, (bandMap v u x).2, ExtSimplex.vertex 0),
          extendZeroProd r 4 (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x (B i))),
        (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ G := by
  let L : F →ₗ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin 4) := (euclid r 4).toLinearMap.comp
    (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x).toLinearMap
  have hL : Function.Injective L := (euclid r 4).injective.comp (h.injective_mfderiv x)
  obtain ⟨B, hB, horth⟩ := exists_basis_orientation_eq hF hL hF (o.toFun x)
  exact ⟨B, hB, h.exists_frame x h0 hx B hB horth⟩

/-- The part of a band over a smaller open interval is a band. -/
theorem IsBand.mono (h : IsBand hF φ G o v u a b) (ha : a ≤ a') (hb : b' ≤ b) (hG : G' ⊆ G)
    (hG' : ∀ z ∈ G, z ∈ G' ↔ z.1.1.2.1 3 ∈ Ioo a' b') : IsBand hF φ G' o v u a' b' where
  contMDiff := h.contMDiff
  injective := h.injective
  injective_mfderiv := h.injective_mfderiv
  support_eq := by
    have hu : ∀ x, (bandMap v u x).2 3 = u x := fun x =>
      Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) 3 (u x)
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hxz⟩ := h.support_eq.subset ⟨z, hG hz, rfl⟩
      refine ⟨x, ⟨hx.1, ?_⟩, hxz⟩
      have h1 := (hG' z (hG hz)).1 hz
      have h2 : u x = z.1.1.2.1 3 :=
        (hu x).symm.trans (congrArg (fun y : TotalInf 4 0 => y.2.1 3) hxz)
      exact h2 ▸ h1
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := h.support_eq.ge
        ⟨x, ⟨hx.1, ⟨ha.trans_lt hx.2.1, hx.2.2.trans_le hb⟩⟩, rfl⟩
      refine ⟨z, (hG' z hz).2 ?_, hzx⟩
      have h2 : u x = z.1.1.2.1 3 :=
        (hu x).symm.trans (congrArg (fun y : TotalInf 4 0 => y.2.1 3) hzx.symm)
      exact h2 ▸ hx.2
  exists_frame x h0 hx B hB horth := by
    obtain ⟨q, hq⟩ := h.exists_frame x h0 ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩ B hB horth
    refine ⟨q, fun i => (hG' _ (hq i)).2 ?_⟩
    exact (congrArg (· ∈ Ioo a' b')
      (Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) 3 (u x))).mpr hx

end Band

section Cell

variable {X P : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  {φ : P → OrthonormalFrameB 4 E} {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} {N : Type} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N] {hF : finrank ℝ F = 4} {o : Manifold.Orientation J N}
  {r : ℕ} {v : N → Fin r → ℝ} {u : N → ℝ} {a b c d : ℝ}

/-- The image of a band under a map in the last direction is the part over the intervals that the
map selects. -/
theorem IsBand.map {K K' : Fin 1 → SimplexCategory} (ψ : K ⟶ K')
    {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 K'))) _⦋0⦌} (h : IsBand hF φ (p.1.2 0) o v u a b)
    (hI : ∀ i : Fin 3, (p.1.1 i.castSucc).a 0 (ExtSimplex.vertex 0) < 0 ∧
      0 < (p.1.1 i.castSucc).b (Fin.last _) (ExtSimplex.vertex 0))
    (ha : a ≤ (p.1.1 3).a ((ψ 0).toOrderHom 0) (ExtSimplex.vertex 0))
    (hb : (p.1.1 3).b ((ψ 0).toOrderHom (Fin.last _)) (ExtSimplex.vertex 0) ≤ b) :
    IsBand hF φ (((((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
      (loopIndexMap 3 ψ).op).app (op ⦋0⦌) p).1.2 0) o v u
        ((p.1.1 3).a ((ψ 0).toOrderHom 0) (ExtSimplex.vertex 0))
        ((p.1.1 3).b ((ψ 0).toOrderHom (Fin.last _)) (ExtSimplex.vertex 0)) := by
  refine h.mono ha hb inter_subset_left fun z hz => ?_
  obtain ⟨y, -, hy⟩ := h.support_eq.subset ⟨z, hz, rfl⟩
  have h0 : ∀ i : Fin 3, z.1.1.2.1 i.castSucc = 0 := fun i =>
    (congrArg (fun y : TotalInf 4 0 => y.2.1 i.castSucc) hy).symm.trans
      (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) (Fin.castSucc_lt_last i).ne (u y))
  have hs : z.1.1.2.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  constructor
  · intro hz'
    have h3 := hz'.2 3
    rw [hs] at h3
    exact h3
  · intro ht
    refine ⟨hz, fun i => ?_⟩
    rw [hs]
    induction i using Fin.lastCases with
    | last => exact ht
    | cast i =>
      rw [h0]
      fin_cases i <;> exact hI _

variable [TopologicalSpace P] [MulAction (Matrix.rotationGroup 4) P]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {K : Fin 1 → SimplexCategory} {C : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 K))) _⦋0⦌} {s₀ t₀ : ℝ}
  (hC : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
    K).app (op ⦋0⦌) C = p)
  (hc : FurtherNotions.height p 0 s₀ = c) (hd : FurtherNotions.height p (Fin.last _) t₀ = d)
  (h : IsBand hF φ (p.1.2 0) o v u a b) (hac : a < c) (hdb : d < b)

include hC hc hd

/-- The positive frames in terms of the cell and of the two heights. -/
private theorem mem_frames_iff {w : Ambient × (Fin 4 → Ambient)} :
    w ∈ positiveFrames hφ C s₀ t₀ ↔ w.1.2 3 ∈ Icc c d ∧
      ∃ q : P, ∀ i, (((w.1.1, w.1.2, ExtSimplex.vertex 0), w.2 i),
        (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0 := by
  subst hc hd
  exact mem_positiveFrames_iff hC

include h hac hdb

/-- The points of the oriented manifold of a band are those of the band between the two heights. -/
theorem IsBand.fst_image_positiveFrames :
    Prod.fst '' positiveFrames hφ C s₀ t₀ =
      (fun x => FurtherNotions.extend (bandMap v u x)) ''
        {x | 0 ≤ extendZero r (v x) 0 ∧ u x ∈ Icc c d} := by
  have hu : ∀ x, (bandMap v u x).2 3 = u x := fun x =>
    Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) 3 (u x)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw, q, hq⟩ := (mem_frames_iff hC hc hd).1 hw
    obtain ⟨x, hx, hxw⟩ := h.support_eq.subset ⟨_, hq 0, rfl⟩
    have h2 : u x = w.1.2 3 :=
      (hu x).symm.trans (congrArg (fun y : TotalInf 4 0 => y.2.1 3) hxw)
    exact ⟨x, ⟨hx.1, h2 ▸ hw⟩, congrArg (fun y : TotalInf 4 0 => (y.1, y.2.1)) hxw⟩
  · rintro _ ⟨x, ⟨h0, hx⟩, rfl⟩
    obtain ⟨B, -, q, hq⟩ := h.exists_basis h0 ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
    exact ⟨(_, _), (mem_frames_iff hC hc hd).2
      ⟨(congrArg (· ∈ Icc c d) (hu x)).mpr hx, q, hq⟩, rfl⟩

/-- A hypersurface of a band is a face if a coordinate is constant on it and if it is a graph over
this coordinate. -/
theorem IsBand.isFace {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 3) S]
    [IsManifold (𝓡∂ 3) ∞ S] {oS : Manifold.Orientation (𝓡∂ 3) S} {μ : ℝ × S → N} {ζ : S → ℝ}
    {A : Set Ambient} {f : Ambient → ℝ} {L : (Fin r → ℝ) × (Fin 4 → ℝ) →L[ℝ] ℝ} {s : ℝ}
    (hf : ∀ y, f (FurtherNotions.extend y) = L y) (hζ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ζ)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) J ∞ μ)
    (hμo : ∀ x, ((-Manifold.lineOrientation).prod oS).PreservesAt o μ (ζ x, x))
    (hi : Function.Injective fun x => μ (ζ x, x))
    (hr : (range fun x => μ (ζ x, x)) = {y | 0 ≤ extendZero r (v y) 0 ∧ u y ∈ Icc c d ∧
      FurtherNotions.extend (bandMap v u y) ∈ A})
    (hs : ∀ x, L (bandMap v u (μ (ζ x, x))) = s)
    (hL : ∀ x, HasDerivAt (fun t => L (bandMap v u (μ (t, x)))) 1 (ζ x)) :
    IsFace (positiveFrames hφ C s₀ t₀) A f oS fun x => bandMap v u (μ (ζ x, x)) := by
  let g : S → N := fun x => μ (ζ x, x)
  have hg : ContMDiff (𝓡∂ 3) J ∞ g := hμ.comp (hζ.prodMk contMDiff_id)
  refine ⟨h.contMDiff.comp hg, h.injective.comp hi, ?_, fun x => ?_⟩
  · rw [h.fst_image_positiveFrames hC hc hd hac hdb]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨h0, hx, hA⟩ := hr.subset ⟨x, rfl⟩
      exact ⟨hA, _, ⟨h0, hx⟩, rfl⟩
    · rintro _ ⟨hA, y, ⟨h0, hy⟩, rfl⟩
      obtain ⟨x, hx⟩ := hr.ge ⟨h0, hy, hA⟩
      exact ⟨x, congrArg (fun y => FurtherNotions.extend (bandMap v u y)) hx⟩
  · obtain ⟨h0, hx, -⟩ := hr.subset ⟨x, rfl⟩
    have hgraph := exists_basis_graph hF (hζ.mdifferentiableAt (x := x) (by simp))
      (hμ.mdifferentiableAt (by simp)) (hμo x)
    -- the differentials
    let D : F →L[ℝ] (Fin r → ℝ) × (Fin 4 → ℝ) :=
      mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) (g x)
    let D' : EuclideanSpace ℝ (Fin 3) →L[ℝ] F := mfderiv (𝓡∂ 3) J g x
    have hD : ∀ w, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u ∘ g) x w =
        D (D' w) := fun w => mfderiv_comp_apply x (h.contMDiff.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) w
    have hD' : Function.Injective D' := by
      obtain ⟨b, hb, -⟩ := exists_basis_orientation_eq (V := EuclideanSpace ℝ (Fin 3))
        finrank_euclideanSpace_fin (L := LinearMap.id) Function.injective_id
        finrank_euclideanSpace_fin (oS.toFun x)
      obtain ⟨B, -, -, hB⟩ := hgraph b hb
      let B₀ : Basis (Fin 4) ℝ F := B
      let R : F →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := B₀.constr ℝ (Fin.cons 0 b)
      have hR : R.comp D'.toLinearMap = LinearMap.id := b.ext fun i =>
        (congrArg R (hB i).symm).trans (B₀.constr_basis ℝ _ i.succ)
      exact Function.LeftInverse.injective (g := R) fun w => LinearMap.congr_fun hR w
    -- a positive basis with an orthonormal image
    obtain ⟨b, hb, horth⟩ := exists_basis_orientation_eq (V := EuclideanSpace ℝ (Fin 3))
      finrank_euclideanSpace_fin (L := (euclid r 4).toLinearMap.comp (D.comp D').toLinearMap)
      ((euclid r 4).injective.comp ((h.injective_mfderiv (g x)).comp hD'))
      finrank_euclideanSpace_fin (oS.toFun x)
    obtain ⟨B, hB, hB0, hBs⟩ := hgraph b hb
    obtain ⟨B', c', a', hc', hB', h0', hs', horth'⟩ := exists_basis_orthonormal
      (g := (euclid r 4).toLinearMap.comp D.toLinearMap)
      ((euclid r 4).injective.comp (h.injective_mfderiv (g x))) B
      ((congrArg (Orthonormal ℝ) (funext fun i => congrArg (fun w => euclid r 4 (D w))
        (hBs i))).mpr horth)
    obtain ⟨q, hq⟩ := h.exists_frame (g x) h0 ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩ B'
      ((Basis.orientation_reindex B' _).trans ((congrArg _ hB').trans
        ((Basis.orientation_reindex B _).symm.trans hB))) horth'
    refine ⟨b.reindex (finCongr finrank_euclideanSpace_fin.symm), FurtherNotions.extend (D (B' 0)), hb,
      ?_, (mem_frames_iff hC hc hd).2 ⟨?_, q, fun i => ?_⟩⟩
    · let Λ : F →L[ℝ] ℝ := L.comp D
      let B₀ : Basis (Fin 4) ℝ F := B
      let T : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] F :=
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) J μ (ζ x, x)
      have hΛ : HasMFDerivAt J 𝓘(ℝ, ℝ) (fun y => L (bandMap v u y)) (g x) Λ :=
        L.hasFDerivAt.hasMFDerivAt.comp (g x)
          (h.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 : ∀ i : Fin 3, Λ (B₀ i.succ) = 0 := fun i => by
        have h4 : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => L (bandMap v u (g x))) x (Λ.comp D') :=
          hΛ.comp x (hg.mdifferentiableAt (by simp)).hasMFDerivAt
        have h5 : (fun x => L (bandMap v u (g x))) = fun _ => s := funext hs
        rw [h5] at h4
        have h6 := h4.mfderiv.symm.trans mfderiv_const
        exact (congrArg Λ (hBs i)).trans (congrArg (fun A => A (b i)) h6)
      have h3 : Λ (B₀ 0) = -1 := by
        have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (fun t : ℝ => (t, x)) (ζ x)
            (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 3))) :=
          (hasMFDerivAt_id (ζ x)).prodMk (hasMFDerivAt_const x (ζ x))
        have h5 : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun t : ℝ => μ (t, x)) (ζ x)
            (T.comp (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) :=
          (hμ.mdifferentiableAt (x := (ζ x, x)) (by simp)).hasMFDerivAt.comp (ζ x) h4
        have h5 := HasMFDerivAt.comp (ζ x) hΛ h5
        have h5 : HasFDerivAt (fun t : ℝ => L (bandMap v u (μ (t, x))))
            (Λ.comp (T.comp (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 3))))) (ζ x) :=
          hasMFDerivAt_iff_hasFDerivAt.1 h5
        have h6 : Λ (T (1, 0)) = 1 := h5.hasDerivAt.unique (hL x)
        have h7 : ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) = -(1, 0) := by simp
        rw [← h6, ← map_neg, ← map_neg, ← h7]
        exact congrArg Λ hB0
      have h4 : Λ (c' • (B₀ 0 - ∑ i, a' i • B₀ i.succ)) = -c' := by
        simp [h2, h3]
      exact (hf _).trans_lt ((congrArg Λ h0').trans_lt (h4.trans_lt (neg_lt_zero.2 hc')))
    · exact (congrArg (· ∈ Icc c d)
        (Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) 3 (u (g x)))).mpr hx
    · refine (congrArg (fun w : Ambient => ((Total.toInf ((bandMap v u (g x)).1,
        (bandMap v u (g x)).2, ExtSimplex.vertex 0), w),
          (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0)
        ?_).mp (hq i)
      induction i using Fin.cases with
      | zero => rfl
      | succ k =>
        refine congrArg FurtherNotions.extend ((congrArg D ((hs' k).trans (hBs k))).trans
          ((hD (b k)).symm.trans (congrArg _ ?_)))
        exact (Basis.reindex_apply b (finCongr finrank_euclideanSpace_fin.symm)
          (Fin.cast finrank_euclideanSpace_fin.symm k)).symm

/-- Where a map to a band keeps the orientation, some positive basis is sent to a positive frame. -/
theorem IsBand.exists_basis_of_preservesAt {E' H' V : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace V]
    [ChartedSpace H' V] [IsManifold I 1 V] {oV : Manifold.Orientation I V} {e : V → N} {x : V}
    (hfin : finrank ℝ E' = 4) (he : MDifferentiableAt I J e x) (ho : oV.PreservesAt o e x)
    (h0 : 0 ≤ extendZero r (v (e x)) 0) (hu : u (e x) ∈ Icc c d) :
    ∃ (B : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace I x)) (hfin : finrank ℝ E' = 4),
      B.orientation = oV.toFun x ∧ (FurtherNotions.extend (bandMap v u (e x)),
        fun i : Fin 4 => FurtherNotions.extend (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ))
          (fun x => bandMap v u (e x)) x (B (Fin.cast hfin.symm i)))) ∈
            positiveFrames hφ C s₀ t₀ := by
  obtain ⟨B, hB, q, hq⟩ := h.exists_basis h0 ⟨hac.trans_le hu.1, hu.2.trans_lt hdb⟩
  obtain ⟨b, hb, hbB⟩ := Supplements.exists_basis_of_preservesAt ho (hfin.trans hF.symm) _ hB
  refine ⟨b, hfin, hb, (mem_frames_iff hC hc hd).2 ⟨(congrArg (· ∈ Icc c d)
    (Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) 3 (u (e x)))).mpr hu, q, fun i => ?_⟩⟩
  refine (congrArg (fun w : (Fin r → ℝ) × (Fin 4 → ℝ) => ((Total.toInf ((bandMap v u (e x)).1,
    (bandMap v u (e x)).2, ExtSimplex.vertex 0), FurtherNotions.extend w),
      (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0)
    ?_).mp (hq i)
  refine Eq.trans (congrArg _ ?_) (mfderiv_comp_apply x (h.contMDiff.mdifferentiableAt (by simp))
    he (b (Fin.cast hfin.symm i))).symm
  refine Eq.trans ?_ (hbB _).symm
  exact (Basis.reindex_apply B (finCongr hF.symm) (Fin.cast hF.symm i)).symm

end Cell

end Supplements
