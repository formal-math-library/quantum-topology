/-
The part of a closed 4-manifold between two heights as a bordism with coloured boundary.
-/
import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.ColouredBoundaryCell
import Canon.Lemmas.FusionFieldTheory.Closed.FamilyBordism
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FurtherNotions.FilledBordism.EmbeddedStructure
import Canon.Lemmas.FurtherNotions.FilledBordism.Intervals

/-!
# Bands in a closed 4-manifold

Two functions `f` and `u` on a closed oriented 4-manifold `N` cut out the part where `f` is not
negative and `u` lies between two heights.  If `f` and `u` have no critical points where it matters,
this part is a bordism with coloured boundary, and a closed cell.

## Main definitions and results

* `Supplements.IsBand`: a bordism with coloured boundary is the part of `N` in the half-space and
  between two heights.
* `Supplements.exists_isBand`: two functions give such a bordism.
-/

open Bundle Module Set Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FurtherNotions
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

variable {X P : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} {N : Type} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold J ∞ N]

/-- The map to `ℝ^r × ℝ⁴` given by a map `v` to `ℝ^r` and a height `u` in the last direction. -/
def bandMap {r : ℕ} (v : N → Fin r → ℝ) (u : N → ℝ) (x : N) : (Fin r → ℝ) × (Fin 4 → ℝ) :=
  (v x, Pi.single 3 (u x))

/-- The graph `G` of a bordism with coloured boundary is that of the part of the oriented 4-manifold
`N` where the first coordinate is not negative and the height `u` lies between `a` and `b`.  The
structure sends every positive basis with an orthonormal image to a frame of the classifying
pair. -/
structure IsBand (hF : finrank ℝ F = 4) (φ : P → OrthonormalFrameB 4 E)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0)) (o : Manifold.Orientation J N) {r : ℕ}
    (v : N → Fin r → ℝ) (u : N → ℝ) (a b : ℝ) : Prop where
  contMDiff : ContMDiff J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) ∞ (bandMap v u)
  injective : Function.Injective (bandMap v u)
  injective_mfderiv x :
    Function.Injective (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x)
  support_eq : GraphInf.support (EuclideanSpace ℝ (Fin 4)) E G =
    (fun x => Total.toInf ((bandMap v u x).1, (bandMap v u x).2, ExtSimplex.vertex 0)) ''
      {x | 0 ≤ extendZero r (v x) 0 ∧ u x ∈ Ioo a b}
  exists_frame x : 0 ≤ extendZero r (v x) 0 → u x ∈ Ioo a b →
    ∀ B : Basis (Fin 4) ℝ (TangentSpace J x),
    (B.reindex (finCongr hF.symm)).orientation = o.toFun x →
    Orthonormal ℝ (fun i => euclid r 4
      (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x (B i))) →
    ∃ q : P, ∀ i, ((Total.toInf ((bandMap v u x).1, (bandMap v u x).2, ExtSimplex.vertex 0),
        extendZeroProd r 4 (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x (B i))),
      (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ G

section Embedding

variable {r : ℕ} {v : N → Fin r → ℝ} {u : N → ℝ}

omit [IsManifold J ∞ N] in
/-- The map to `ℝ^r × ℝ⁴` is smooth if `v` and `u` are. -/
theorem contMDiff_bandMap (hv : ContMDiff J 𝓘(ℝ, Fin r → ℝ) ∞ v) (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) ∞ (bandMap v u) :=
  hv.prodMk_space ((ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 3).contMDiff.comp hu)

omit [IsManifold J ∞ N] in
/-- The differential of the map to `ℝ^r × ℝ⁴`. -/
theorem mfderiv_bandMap (hv : ContMDiff J 𝓘(ℝ, Fin r → ℝ) ∞ v) (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (x : N) (w : TangentSpace J x) :
    mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x w =
      (mfderiv J 𝓘(ℝ, Fin r → ℝ) v x w, Pi.single 3 (mfderiv J 𝓘(ℝ, ℝ) u x w : ℝ)) := by
  have h1 := (hv.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h2 := (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 3).hasMFDerivAt.comp x
    (hu.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h : HasMFDerivAt J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x _ :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  rw [h.mfderiv]
  rfl

/-- **Every smooth function on a compact manifold is the first coordinate of an embedding.** -/
theorem exists_embedding_extendZero_eq [FiniteDimensional ℝ F] [T2Space N] [CompactSpace N]
    {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) :
    ∃ (r : ℕ) (v : N → Fin r → ℝ), ContMDiff J 𝓘(ℝ, Fin r → ℝ) ∞ v ∧ Function.Injective v ∧
      (∀ x, Function.Injective (mfderiv J 𝓘(ℝ, Fin r → ℝ) v x)) ∧
      (∀ x, extendZero r (v x) 0 = f x) ∧
      ∀ x w, extendZero r (mfderiv J 𝓘(ℝ, Fin r → ℝ) v x w) 0 = mfderiv J 𝓘(ℝ, ℝ) f x w := by
  obtain ⟨r, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := J) (M := N)
  let Λ : ℝ × EuclideanSpace ℝ (Fin r) →L[ℝ] Fin (r + 1) → ℝ :=
    ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin r)))
      fun k => (EuclideanSpace.proj k).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin r))))
  let v : N → Fin (r + 1) → ℝ := fun x => Λ (f x, e x)
  have hv : ContMDiff J 𝓘(ℝ, Fin (r + 1) → ℝ) ∞ v := Λ.contMDiff.comp (hf.prodMk_space he)
  have h0 : ∀ w : Fin (r + 1) → ℝ, extendZero (r + 1) w 0 = w 0 := fun w =>
    dif_pos (Nat.succ_pos r)
  have hL : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
      (L : (Fin (r + 1) → ℝ) →L[ℝ] F') (x : N) (w : TangentSpace J x),
      mfderiv J 𝓘(ℝ, F') (L ∘ v) x w = L (mfderiv J 𝓘(ℝ, Fin (r + 1) → ℝ) v x w) := by
    intro F' _ _ L x w
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (hv.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, L.fderiv]
    rfl
  refine ⟨r + 1, v, hv, fun x y hxy => hemb.injective ?_, fun x w w' hww' => ?_, fun x => h0 _,
    fun x w => (h0 _).trans (hL (ContinuousLinearMap.proj 0) x w).symm⟩
  · ext k
    exact congrFun hxy k.succ
  · have h1 := hL ((EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin r => ContinuousLinearMap.proj k.succ)) x
    exact hde x ((h1 w).trans ((congrArg _ hww').trans (h1 w').symm))

/-- A point of the last axis lies in the box if its height is between the outer ends of the
intervals. -/
theorem mem_boxFamily_aroundZeroSteps {K : Fin 4 → ℕ} (hK : ∀ i, K i ≠ 0) (t : ℝ)
    (s : ExtSimplex 0) : ((Pi.single 3 t : Fin 4 → ℝ), s) ∈
      boxFamily (fun i => aroundZeroSteps (K i)) ↔ t ∈ Ioo (-2) 2 := by
  have hb : ∀ i, (aroundZeroSteps (K i)).b (Fin.last (K i)) s = 2 := fun i =>
    if_neg fun h => hK i (congrArg Fin.val h)
  have h3 : (Pi.single 3 t : Fin 4 → ℝ) 3 = t := Pi.single_eq_same (M := fun _ => ℝ) 3 t
  constructor
  · intro h
    exact ⟨(h 3).1.trans_eq h3, (h3.symm.trans_lt (h 3).2).trans_eq (hb 3)⟩
  · intro h i
    by_cases hi : i = 3
    · subst hi
      exact ⟨h.1.trans_eq h3.symm, (h3.trans_lt h.2).trans_eq (hb 3).symm⟩
    · have h0 : (Pi.single 3 t : Fin 4 → ℝ) i = 0 := Pi.single_eq_of_ne (M := fun _ => ℝ) hi t
      exact ⟨(neg_lt_zero.2 two_pos).trans_eq h0.symm,
        (h0.trans_lt two_pos).trans_eq (hb i).symm⟩

/-- A point of the last axis lies over an interval only in the last direction, where its height is
between `1` and `2` up to sign. -/
theorem eq_three_and_abs_mem_Icc_of_le {k : ℕ} {t : ℝ} {s : ExtSimplex 0} {i : Fin 4}
    {j : Fin (k + 1)}
    (h1 : (aroundZeroSteps k).a j s ≤ (Pi.single 3 t : Fin 4 → ℝ) i)
    (h2 : (Pi.single 3 t : Fin 4 → ℝ) i ≤ (aroundZeroSteps k).b j s) :
    i = 3 ∧ |t| ∈ Icc 1 2 := by
  by_cases hi : i = 3
  · subst hi
    rw [Pi.single_eq_same] at h1 h2
    refine ⟨rfl, ?_⟩
    by_cases hj : j = 0
    · simp only [aroundZeroSteps, hj, if_true] at h1 h2
      rw [abs_of_nonpos (by linarith)]
      constructor <;> linarith
    · simp only [aroundZeroSteps, hj, if_false] at h1 h2
      rw [abs_of_nonneg (by linarith)]
      exact ⟨h1, h2⟩
  · rw [Pi.single_eq_of_ne hi] at h1 h2
    by_cases hj : j = 0
    · simp only [aroundZeroSteps, hj, if_true] at h2
      linarith
    · simp only [aroundZeroSteps, hj, if_false] at h1
      linarith

/-- The part of a closed 4-manifold between two heights is a bordism, if the height has no critical
points at the cuts. -/
theorem exists_pBordSimplex_bandMap [FiniteDimensional ℝ F] [T2Space N] [CompactSpace N]
    [BoundarylessManifold J N] (hF : finrank ℝ F = 4) (hv : ContMDiff J 𝓘(ℝ, Fin r → ℝ) ∞ v)
    (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (hinj : Function.Injective v)
    (hd : ∀ x, Function.Injective (mfderiv J 𝓘(ℝ, Fin r → ℝ) v x))
    (h1 : ∀ x, |u x| ∈ Icc 1 2 → ∃ w : TangentSpace J x, mfderiv J 𝓘(ℝ, ℝ) u x w ≠ (0 : ℝ))
    {K : Fin 4 → ℕ} (hK : ∀ i, K i ≠ 0) :
    ∃ τ : PBordSimplex r 4 4 K 0, τ.I = (fun _ => aroundZeroSteps _) ∧
      τ.M = (fun x => ((bandMap v u x).1, (bandMap v u x).2, ExtSimplex.vertex 0)) ''
        {x | u x ∈ Ioo (-2) 2} := by
  have hbm := contMDiff_bandMap hv hu
  let e : (Fin 0 → ℝ) × N → Ambient r 4 0 := fun q =>
    (familyPoint (fun _ => bandMap v u) q).toAmbient
  have he : Continuous e := (continuous_fst.comp (hbm.continuous.comp continuous_snd)).prodMk
    ((continuous_snd.comp (hbm.continuous.comp continuous_snd)).prodMk
      (contDiff_timePoint.continuous.comp continuous_fst))
  have hemb : IsClosedEmbedding e := he.isClosedEmbedding fun q q' h =>
    Prod.ext (Subsingleton.elim _ _) (hinj (congrArg (fun z : Ambient r 4 0 => z.1) h))
  obtain ⟨τ, hI, hM, -⟩ := FusionFieldTheory.exists_pBordSimplex_of_isClosedEmbedding hF
    (fun i => aroundZeroSteps (K i)) (fun _ : Fin 0 → ℝ => bandMap v u)
    (hbm.comp contMDiff_snd) hemb (fun _ x w w' h => hd x (congrArg Prod.fst
      ((mfderiv_bandMap hv hu x w).symm.trans (h.trans (mfderiv_bandMap hv hu x w')))))
      (isCompact_range (continuous_fst.comp (hbm.continuous.comp continuous_snd))).isBounded
      (fun q hq => ((J.isInteriorPoint_iff_not_isBoundaryPoint q.2).1
        BoundarylessManifold.isInteriorPoint hq).elim) fun t x _ i j hi hi' w => by
    obtain ⟨rfl, hx⟩ := eq_three_and_abs_mem_Icc_of_le hi hi'
    obtain ⟨c, hc⟩ := h1 x hx
    let A : TangentSpace J x →L[ℝ] ℝ := mfderiv J 𝓘(ℝ, ℝ) u x
    refine ⟨(w 3 / A c) • c, fun i' hi' => ?_⟩
    obtain rfl : i' = 3 := le_antisymm (Fin.le_last i') hi'
    rw [mfderiv_bandMap hv hu]
    exact (Pi.single_eq_same (M := fun _ => ℝ) 3 (A ((w 3 / A c) • c))).trans
      ((A.map_smul _ _).trans (div_mul_cancel₀ _ hc))
  refine ⟨τ, hI, hM.trans ?_⟩
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, (mem_boxFamily_aroundZeroSteps hK _ _).1 hq,
      Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(0, x), (mem_boxFamily_aroundZeroSteps hK _ _).2 hx,
      Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))⟩

end Embedding

section Existence

variable [TopologicalSpace X] [TopologicalSpace P] [MulAction (Matrix.rotationGroup 4) P]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace} [FiniteDimensional ℝ F] [T2Space N]
  [CompactSpace N] [BoundarylessManifold J N]

/-- The part of a closed oriented 4-manifold between two heights is a structured bordism, if the
height has no critical points at the cuts. -/
theorem exists_strSimplex_bandMap (hF : finrank ℝ F = 4)
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
      Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
    (o : Manifold.Orientation J N) {r : ℕ} {v : N → Fin r → ℝ} {u : N → ℝ}
    (hv : ContMDiff J 𝓘(ℝ, Fin r → ℝ) ∞ v) (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (hinj : Function.Injective v)
    (hd : ∀ x, Function.Injective (mfderiv J 𝓘(ℝ, Fin r → ℝ) v x))
    (h1 : ∀ x, |u x| ∈ Icc 1 2 → ∃ w : TangentSpace J x, mfderiv J 𝓘(ℝ, ℝ) u x w ≠ (0 : ℝ))
    {K : Fin 4 → ℕ} (hK : ∀ i, K i ≠ 0) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 4)) E r 4 4 K 0, σ.I = (fun _ => aroundZeroSteps _) ∧
      σ.M = (fun x => ((bandMap v u x).1, (bandMap v u x).2, ExtSimplex.vertex 0)) ''
        {x | u x ∈ Ioo (-2) 2} ∧
      (∀ x, u x ∈ Ioo (-2) 2 → ∀ w : TangentSpace J x, ∃ e,
        ((Total.toInf ((bandMap v u x).1, (bandMap v u x).2, ExtSimplex.vertex 0),
          extendZeroProd r 4 (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x w)), e) ∈
            σ.graphInf) ∧
      ∀ x, u x ∈ Ioo (-2) 2 → ∀ B : Basis (Fin 4) ℝ (TangentSpace J x),
        (B.reindex (finCongr hF.symm)).orientation = o.toFun x →
        Orthonormal ℝ (fun i => euclid r 4
          (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x (B i))) →
        ∃ q : P, ∀ i, ((Total.toInf ((bandMap v u x).1, (bandMap v u x).2, ExtSimplex.vertex 0),
            extendZeroProd r 4 (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x (B i))),
          (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈
            σ.graphInf := by
  obtain ⟨τ, hI, hM⟩ := exists_pBordSimplex_bandMap hF hv hu hinj hd h1 hK
  have hbm := contMDiff_bandMap hv hu
  let U : TopologicalSpace.Opens N := ⟨{x | u x ∈ Ioo (-2) 2}, isOpen_Ioo.preimage hu.continuous⟩
  let j : U → (Fin r → ℝ) × (Fin 4 → ℝ) := fun x => bandMap v u x
  have hj : ContMDiff J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) ∞ j := hbm.comp contMDiff_subtype_val
  have hjd : ∀ x : U, mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x =
      mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (bandMap v u) x := fun x => by
    have h := mfderiv_comp (I := J) (I' := J) (I'' := 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ))) x
      (g := bandMap v u) (f := (Subtype.val : U → N)) (hbm.mdifferentiableAt (by simp))
      (contMDiff_subtype_val (n := 1) |>.mdifferentiableAt one_ne_zero)
    rw [Manifold.mfderiv_opens_subtype_val] at h
    exact h
  have hM' : τ.M = range fun x => ((j x).1, (j x).2, ExtSimplex.vertex 0) := by
    rw [hM, image_eq_range]
    rfl
  obtain ⟨σ, hσ, hfr⟩ := exists_strSimplex_of_isEmbedding hF hφ (o.restrictOpens U) hj
    ((hbm.continuous.isClosedEmbedding fun x y h => hinj (congrArg Prod.fst h)).isEmbedding.comp
      IsEmbedding.subtypeVal) (fun x => by
        rw [hjd]
        exact fun w w' h => hd x (congrArg Prod.fst
          ((mfderiv_bandMap hv hu x w).symm.trans (h.trans (mfderiv_bandMap hv hu x w'))))) τ hM'
  subst hσ
  have hmem : ∀ x : U, ((j x).1, (j x).2, ExtSimplex.vertex 0) ∈ σ.M := fun x =>
    hM'.ge (mem_range_self x)
  refine ⟨σ, hI, hM, fun x hx w => ?_, fun x hx B hB horth => ?_⟩
  · have h := σ.toPBordSimplex.mfderiv_mem_verticalSpace hmem (w := ⟨x, hx⟩)
      (hj.mdifferentiableAt (by simp)) w
    rw [hjd ⟨x, hx⟩] at h
    exact ⟨_, ⟨⟨(_, _), hmem ⟨x, hx⟩, h⟩, rfl⟩⟩
  · have h := hfr ⟨x, hx⟩ B hB
    rw [hjd ⟨x, hx⟩] at h
    exact h horth

/-- **Two functions on a closed oriented 4-manifold give a bordism with coloured boundary.**  The
coloured boundary is where `f` vanishes, and the heights `u` are cut at the intervals `[-2, -1]` and
`[1, 2]`. -/
theorem exists_isBand (hF : finrank ℝ F = 4)
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
      Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
    (o : Manifold.Orientation J N) {f u : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (h0 : ∀ x, f x = 0 → ∃ v : TangentSpace J x, mfderiv J 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ))
    (h1 : ∀ x, |u x| ∈ Icc 1 2 → ∃ v : TangentSpace J x, mfderiv J 𝓘(ℝ, ℝ) u x v ≠ (0 : ℝ))
    (h01 : ∀ x, f x = 0 → |u x| ∈ Icc 1 2 → ∃ v : TangentSpace J x,
      mfderiv J 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) ∧ mfderiv J 𝓘(ℝ, ℝ) u x v = (0 : ℝ)) :
    ∃ (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
        (op (loopIndex 3 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌) (r : ℕ)
      (v : N → Fin r → ℝ), p.1.1 = (fun _ => aroundZeroSteps _) ∧
        IsBand hF φ (p.1.2 0) o v u (-2) 2 ∧ (∀ x, extendZero r (v x) 0 = f x) ∧
          closedCells.HasUnitFaces 3 (n := 1)
            (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) _ p := by
  obtain ⟨r, v, hv, hinj, hd, hv0, hd0⟩ := exists_embedding_extendZero_eq hf
  obtain ⟨σ, hσI, hσM, hvec, hfr⟩ := exists_strSimplex_bandMap hF hφ o hv hu hinj hd h1
    (K := fun i => (loopIndex 3 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) i).len)
    (fun i => by fin_cases i <;> exact one_ne_zero)
  have hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 4)) E σ.graphInf =
      (fun x => Total.toInf ((bandMap v u x).1, (bandMap v u x).2, ExtSimplex.vertex 0)) ''
        {x | u x ∈ Ioo (-2) 2} := by
    rw [GraphInf.support, σ.image_graphInf, hσM, image_image]
  have hpt : ∀ z ∈ σ.graphInf, ∃ x, u x ∈ Ioo (-2) 2 ∧
      Total.toInf ((bandMap v u x).1, (bandMap v u x).2, ExtSimplex.vertex 0) = z.1.1 :=
    fun z hz => hsupp.subset ⟨z, hz, rfl⟩
  have hf0 : ∀ z : GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0, ∀ x, z.1.1.1 0 = 0 →
      Total.toInf ((bandMap v u x).1, (bandMap v u x).2, ExtSimplex.vertex 0) = z.1.1 →
        f x = 0 := fun z x hz0 hxz =>
    (hv0 x).symm.trans ((congrArg (fun y : TotalInf 4 0 => y.1 0) hxz).trans hz0)
  have hder : ∀ x w, extendZero r (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ))
      (bandMap v u) x w).1 0 = mfderiv J 𝓘(ℝ, ℝ) f x w := fun x w =>
    (congrArg (fun y : (Fin r → ℝ) × (Fin 4 → ℝ) => extendZero r y.1 0)
      (mfderiv_bandMap hv hu x w)).trans (hd0 x w)
  have htr : GraphInf.IsTransverse σ.I σ.graphInf := by
    refine ⟨fun z hz hz0 => ?_, fun i j z hz hz0 ha hb => ?_⟩
    · obtain ⟨x, hx, hxz⟩ := hpt z hz
      obtain ⟨w, hw⟩ := h0 x (hf0 z x hz0 hxz)
      obtain ⟨e, he⟩ := hvec x hx w
      exact ⟨_, he, hxz, fun h => hw ((hder x w).symm.trans h)⟩
    · obtain ⟨x, hx, hxz⟩ := hpt z hz
      rw [hσI, ← hxz] at ha hb
      obtain ⟨rfl, hux⟩ := eq_three_and_abs_mem_Icc_of_le (i := i) (t := u x)
        (s := ExtSimplex.vertex 0) ha hb
      obtain ⟨w, hw, hw0⟩ := h01 x (hf0 z x hz0 hxz) hux
      obtain ⟨e, he⟩ := hvec x hx w
      refine ⟨_, he, hxz, fun h => hw ((hder x w).symm.trans h), fun i' _ => ?_⟩
      refine (congrArg (fun y : (Fin r → ℝ) × (Fin 4 → ℝ) => y.2 i')
        (mfderiv_bandMap hv hu x w)).trans ?_
      exact congrFun ((congrArg (Pi.single (M := fun _ : Fin 4 => ℝ) 3) hw0).trans
        (Pi.single_zero 3)) i'
  let q : StableStrTuple (EuclideanSpace ℝ (Fin 4)) E 4 4 1
      (fun i => (loopIndex 3 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) i).len) 0 :=
    ⟨(σ.I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩,
      fun β β' hβ => absurd (Subsingleton.elim (α := Fin 1) β β') hβ⟩
  refine ⟨⟨(σ.I, fun _ => σ.graphInf ∩ GraphInf.halfSpace _ E 4 0), q, rfl, fun _ => htr,
    fun _ => rfl⟩, r, v, hσI, ⟨contMDiff_bandMap hv hu, fun x y h => hinj (congrArg Prod.fst h),
    fun x w w' h => hd x (congrArg Prod.fst
      ((mfderiv_bandMap hv hu x w).symm.trans (h.trans (mfderiv_bandMap hv hu x w')))), ?_,
      fun x hx0 hx B hB horth => ?_⟩, hv0, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      obtain ⟨x, hx, hxz⟩ := hpt z hz
      exact ⟨x, ⟨hz0.trans_eq (congrArg (fun y : TotalInf 4 0 => y.1 0) hxz).symm, hx⟩, hxz⟩
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hsupp.ge ⟨x, hx, rfl⟩
      exact ⟨z, ⟨hz, hx0.trans_eq (congrArg (fun y : TotalInf 4 0 => y.1 0) hzx).symm⟩, hzx⟩
  · obtain ⟨q', hq'⟩ := hfr x hx B hB horth
    exact ⟨q', fun i => ⟨hq' i, hx0⟩⟩
  · refine closedCells.hasUnitFaces_of_haveSameFaces 3 (n := 1)
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) _ _ _
      (PBordStrBdryGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 4)) E 4 3 _ _
        fun L ψ i hi hψ => ?_)
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨x, -, hxz⟩ := hpt z hz.1.1
    have hbox := hz.2 i
    rw [← hxz] at hbox
    have ha : (σ.I i).a ((ψ i).toOrderHom 0) (ExtSimplex.vertex 0) ≤
      (Pi.single 3 (u x) : Fin 4 → ℝ) i := hbox.1.le
    have hb : (Pi.single 3 (u x) : Fin 4 → ℝ) i ≤
        (σ.I i).b ((ψ i).toOrderHom 0) (ExtSimplex.vertex 0) := hbox.2.le.trans_eq
      (congrArg (fun t => (σ.I i).b t (ExtSimplex.vertex 0)) (hψ (Fin.last _) 0))
    rw [hσI] at ha hb
    exact hi.ne (congrArg Fin.val (eq_three_and_abs_mem_Icc_of_le ha hb).1)

end Existence

end Supplements

end
