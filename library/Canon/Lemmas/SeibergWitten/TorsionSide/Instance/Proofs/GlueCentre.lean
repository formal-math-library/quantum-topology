/-
Gluings along automorphisms of tori carry centres to centres.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.CollarImage
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Gluing
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CapCentre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Centre
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.PositiveFrame
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.OutwardShift
import Canon.Lemmas.Topology.TorusHom

/-!
# Centres under linear gluings

A frame of the glued manifold is adapted to its ends and to the seams.  It pulls back to a frame
of the first factor adapted to all of its ends.  On the second factor the coordinate along a seam
is reversed, so there the pulled back frame is turned by a half turn about its first field near
the seams.  The two centres read off them differ from that of the glued manifold by the terms of
the seams, and such a term is even as the automorphism of the torus has odd determinant.  So the
sum of the images of centres is a centre, whatever the number of seams.

## Main results

* `SeibergWitten.TorsionSide.TorusGluing.exists_isCentre_add`: one pair of centres.
* `SeibergWitten.TorsionSide.TorusGluing.isCentre_inclH_add`: every pair.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Manifold Module SingularHomology

noncomputable section

namespace SeibergWitten

namespace Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {Φ Φ' : (Fin 3 → ℝ) → M}
  {L L' : AddSubgroup (Fin 3 → ℝ)} {w : ℝ} {φ : (Fin 3 → ℝ) →L[ℝ] ℝ}

/-- A frame adapted to a collar is, after a half turn about its first field, adapted to the collar
with the coordinate across and the second coordinate reversed, by the opposite angle. -/
theorem IsAdaptedFrame.reverse (h : IsAdaptedFrame I Φ L w e φ) (hΦ : IsTorusCollar I Φ L w)
    {F : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} (hF : ∀ y, F y = ![y 0, -y 1, -y 2])
    (hΦ' : ∀ y, Φ (F y) = Φ' y) (hL' : ∀ l ∈ L', F l ∈ L) :
    IsAdaptedFrame I Φ' L' w (fun j x => (![1, -1, -1] : Fin 3 → ℝ) j • e j x)
      (-(φ.comp F)) := by
  refine ⟨?_, fun l hl => ?_, fun y hy j => ?_⟩
  · rw [neg_apply, ContinuousLinearMap.comp_apply,
      show F (Pi.single 2 1) = -Pi.single 2 1 by rw [hF]; funext c; fin_cases c <;> simp,
      map_neg, h.angle_across, neg_zero, neg_zero]
  · obtain ⟨n, hn⟩ := h.angle_period _ (hL' l hl)
    exact ⟨-n, by rw [neg_apply, ContinuousLinearMap.comp_apply, hn]; push_cast; ring⟩
  · have hFy : F y ∈ slab w := by simpa [mem_slab, hF] using hy
    have hd : ∀ k : Fin 3, (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ' y (Pi.single k 1) : E) =
        (![1, -1, -1] : Fin 3 → ℝ) k •
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (F y) (Pi.single k 1) : E) := fun k => by
      rw [show Φ' = Φ ∘ F from (funext hΦ').symm,
        mfderiv_comp y ((hΦ.contMDiffAt hFy).mdifferentiableAt (by simp))
          F.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, F.fderiv]
      show mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (F y) (F (Pi.single k 1)) = _
      rw [show F (Pi.single k 1) = (![1, -1, -1] : Fin 3 → ℝ) k • Pi.single k 1 by
        rw [hF]; funext c; fin_cases k <;> fin_cases c <;> simp]
      exact map_smul (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (F y)) _ _
    show (![1, -1, -1] : Fin 3 → ℝ) j • (e j (Φ' y) : E) = _
    rw [← hΦ' y, h.apply_eq _ hFy j]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => congrArg
      (axisRotation ((-(φ.comp F)) y) j k • ·) (hd k).symm)
    simp only [neg_apply, ContinuousLinearMap.comp_apply, axisRotation_eq]
    fin_cases j <;> simp [Fin.sum_univ_three]

end Cylinder

namespace TorsionSide

open Cylinder

/-- The ends of a manifold, split into some given ones and the others. -/
private theorem exists_endSplit (E : TorusManifold) {r : ℕ} (slot : Fin r ↪ Fin E.numEnds) :
    ∃ s : Fin r ⊕ {i // i ∉ range slot} ≃ Fin E.numEnds,
      (∀ k, s (Sum.inl k) = slot k) ∧ ∀ i, s (Sum.inr i) = i.1 := by
  classical
  exact ⟨(Equiv.sumCongr (Equiv.ofInjective _ slot.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ range slot)), fun k => rfl, fun i => rfl⟩

/-- The monomial map of a matrix on the circles of the torus. -/
theorem map_monomialMap_torusLoop (A : Matrix (Fin 2) (Fin 2) ℤ) (c : Fin 2) :
    integralH1.map (Torus.monomialMap A) (torusLoop c) =
      A 0 c • torusLoop 0 + A 1 c • torusLoop 1 := by
  have key : ∀ (γ : C(Circle, Torus)) (a b : ℤ), (∀ z, γ z = (z ^ a, z ^ b)) →
      integralH1.map γ integralH1.circleGenerator = a • torusLoop 0 + b • torusLoop 1 := by
    intro γ a b hγ
    rw [← integralH1.map_fst_add_map_snd (integralH1.map γ integralH1.circleGenerator),
      ← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
      show ((FundamentalGroup.sliceLeft (1 : Circle)).comp ContinuousMap.fst).comp γ =
          (⟨fun z => (z, 1), by fun_prop⟩ : C(Circle, Torus)).comp (Circle.zpowMap a) from
        ContinuousMap.ext fun z => Prod.ext (show (γ z).1 = z ^ a by rw [hγ]) rfl,
      show ((FundamentalGroup.sliceRight (1 : Circle)).comp ContinuousMap.snd).comp γ =
          (⟨fun z => (1, z), by fun_prop⟩ : C(Circle, Torus)).comp (Circle.zpowMap b) from
        ContinuousMap.ext fun z => Prod.ext rfl (show (γ z).2 = z ^ b by rw [hγ]),
      integralH1.map_comp_apply, integralH1.map_comp_apply,
      integralH1.map_zpowMap_circleGenerator, integralH1.map_zpowMap_circleGenerator, map_zsmul,
      map_zsmul]
    rfl
  fin_cases c <;>
  · simp only [torusLoop, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
    rw [← integralH1.map_comp_apply]
    exact key _ _ _ fun z => by simp [Torus.monomialMap_apply]

/-- The coordinates of the second factor on a seam. -/
private theorem exists_seamCoordinates {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : Odd A.det) {σ : ℝ}
    (hσ : σ ≠ 0) :
    ∃ B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), ∀ y, B y = ![A 0 0 * (σ * y 0) - A 0 1 * y 1,
      A 1 0 * (σ * y 0) - A 1 1 * y 1, y 2] := by
  have hd : (A 0 0 : ℝ) * σ * -(A 1 1 : ℝ) - A 1 0 * σ * -(A 0 1 : ℝ) ≠ 0 := by
    rw [show (A 0 0 : ℝ) * σ * -(A 1 1 : ℝ) - A 1 0 * σ * -(A 0 1 : ℝ) =
      -σ * (A.det : ℤ) by rw [Matrix.det_fin_two]; push_cast; ring]
    refine mul_ne_zero (neg_ne_zero.2 hσ) (Int.cast_ne_zero.2 fun h0 => ?_)
    simp [h0] at hA
  obtain ⟨T, hT0, hT1, hT2, -, -⟩ := exists_planeEquiv ![(A 0 0 : ℝ) * σ, A 1 0 * σ, 0]
    ![-(A 0 1 : ℝ), -(A 1 1 : ℝ), 0] (by simp) (by simp) (by simpa using hd)
  refine ⟨T, fun y => ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' y]
  funext c
  fin_cases c <;> simp [Fin.sum_univ_three, hT0, hT1, hT2] <;> ring

namespace TorusManifold

variable (E : TorusManifold) {r : ℕ} (slot : Fin r ↪ Fin E.numEnds)

/-- Some matrices of half turns: reversing near some ends, trivial near the others. -/
private theorem exists_halfTurn :
    ∃ G : E.carrier → Matrix (Fin 3) (Fin 3) ℝ, (∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => G x a b) ∧
      (∀ x, (G x).det = 1) ∧
      (∀ k p, -(1 / 2) ≤ p.2 →
        G (E.torusEnd (slot k) p) = Matrix.diagonal ![1, -1, -1]) ∧
      ∀ i ∉ range slot, ∀ p, G (E.torusEnd i p) = 1 := by
  classical
  let s : E.carrier → ℝ := fun x => ∑ k : Fin r,
    extend (E.torusEnd (slot k)) (fun p => Real.smoothTransition (p.2 + 3 / 2)) 0 x
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s := contMDiff_finsetSum fun k _ => by
    refine contMDiff_extend_zero_of_isClosed_image (E.isLocalDiffeomorph_torusEnd _)
      (E.isOpenEmbedding_torusEnd _).injective
      (Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_snd.add contMDiff_const))
      (E.isClosed_image_torusEnd_Ici _ (-(3 / 2))) fun p hp => ?_
    exact Real.smoothTransition.zero_of_nonpos (by
      simp only [mem_ofPred_eq, not_le] at hp
      linarith)
  refine ⟨fun x => !![1, 0, 0; 0, Real.cos (Real.pi * s x), Real.sin (Real.pi * s x);
      0, -Real.sin (Real.pi * s x), Real.cos (Real.pi * s x)], fun a b => ?_, fun x => ?_,
    fun k p hp => ?_, fun i hi p => ?_⟩
  · have hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => Real.cos (Real.pi * s x) :=
      Real.contDiff_cos.contMDiff.comp (contMDiff_const.mul hs)
    have hsn : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => Real.sin (Real.pi * s x) :=
      Real.contDiff_sin.contMDiff.comp (contMDiff_const.mul hs)
    fin_cases a <;> fin_cases b <;> simp <;>
      first | exact contMDiff_const | exact hc | exact hsn | exact hsn.neg
  · simp [Matrix.det_fin_three, ← sq]
  · have hsx : s (E.torusEnd (slot k) p) = 1 := by
      simp only [s]
      rw [Finset.sum_eq_single k, (E.isOpenEmbedding_torusEnd _).injective.extend_apply,
        Real.smoothTransition.one_of_one_le (by linarith)]
      · intro l _ hl
        exact extend_apply' _ _ _ fun h =>
          disjoint_left.1 (E.disjoint_torusEnd fun e => hl (slot.injective e)) h (mem_range_self p)
      · exact fun h => absurd (Finset.mem_univ k) h
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hsx]
  · have hsx : s (E.torusEnd i p) = 0 := Finset.sum_eq_zero fun k _ =>
      extend_apply' _ _ _ fun h =>
        disjoint_left.1 (E.disjoint_torusEnd fun e => hi ⟨k, e⟩) h (mem_range_self p)
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hsx]

end TorusManifold

namespace TorusGluing

variable {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)

/-- The circles of a seam of the first factor in those of the second. -/
theorem inclH₁_slot_torusLoop {k : Fin f.numSeams} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : ∀ q, f.seamMap k q = Torus.monomialMap A q) (c : Fin 2) :
    f.inclH₁ (E₁.classMap (integralH1.map (E₁.torus (f.slot₁ k)) (torusLoop c))) =
      A 0 c • f.inclH₂ (E₂.classMap (integralH1.map (E₂.torus (f.slot₂ k)) (torusLoop 0))) +
        A 1 c • f.inclH₂ (E₂.classMap (integralH1.map (E₂.torus (f.slot₂ k)) (torusLoop 1))) := by
  have hfun : f.incl₁.comp (E₁.torus (f.slot₁ k)) =
      (f.incl₂.comp (E₂.torus (f.slot₂ k))).comp (Torus.monomialMap A) :=
    ContinuousMap.ext fun q => by
      show f.incl₁ (E₁.torusEnd _ (q, 0)) = f.incl₂ (E₂.torusEnd _ (Torus.monomialMap A q, 0))
      rw [f.incl_seam, neg_zero, hA]
  simp only [inclH₁, inclH₂, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply]
  rw [hfun, integralH1.map_comp_apply, map_monomialMap_torusLoop, map_add, map_zsmul, map_zsmul,
    map_add, map_zsmul, map_zsmul]

/-- **A pair of centres.**  Some centres of the factors add up to a centre. -/
theorem exists_isCentre_add (hf : f.IsLinear) [ConnectedSpace M.carrier] :
    ∃ (m₁ : E₁.H) (m₂ : E₂.H), E₁.IsCentre m₁ ∧ E₂.IsCentre m₂ ∧
      M.IsCentre (f.inclH₁ m₁ + f.inclH₂ m₂) := by
  classical
  obtain ⟨e₀, he₀, ho₀⟩ := M.exists_positiveFrame
  obtain ⟨s₁, hs₁, hs₁'⟩ := exists_endSplit E₁ f.slot₁
  obtain ⟨s₂, hs₂, hs₂'⟩ := exists_endSplit E₂ f.slot₂
  choose A hA hAodd using fun k => Torus.exists_eq_monomialMap_of_map_mul
    ⟨f.seamMap k, (f.seamMap k).continuous⟩ (f.seamMap k).injective (hf k)
  have hA' : ∀ k q, f.seamMap k q = Torus.monomialMap (A k) q := fun k q =>
    DFunLike.congr_fun (hA k) q
  -- coordinates of the ends and of the seams
  choose σM TM hσM hTM hTMpos using fun j : Fin M.numEnds =>
    exists_flip_positive he₀ (fun ℓ => M.isTorusCollar_endCollar j ℓ)
  choose σ T hσ hT hTpos using fun k : Fin f.numSeams => exists_flip_positive he₀ fun ℓ =>
    (E₁.isTorusCollar_endCollar (f.slot₁ k) ℓ).comp_injective f.isLocalDiffeomorph_incl₁
      f.isOpenEmbedding_incl₁.injective
  have hσ0 : ∀ k, (σ k : ℝ) ≠ 0 := fun k => by rcases hσ k with h | h <;> simp [h]
  choose B hB using fun k => exists_seamCoordinates (hAodd k) (hσ0 k)
  let F : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 1, -ContinuousLinearMap.proj 2]
  have hF : ∀ y, F y = ![y 0, -y 1, -y 2] := fun y => funext fun c => by
    fin_cases c <;> simp [F]
  have hFF : ∀ y, F (F y) = y := fun y => by
    simp only [hF]
    funext c
    fin_cases c <;> simp
  have hT2 : ∀ k y, T k y 2 = y 2 := fun k y => by simp [hT]
  have hB2 : ∀ k y, B k y 2 = y 2 := fun k y => by simp [hB]
  have hTM2 : ∀ j y, TM j y 2 = y 2 := fun j y => by simp [hTM]
  have hseam : ∀ k y, f.incl₁ (E₁.endMap (f.slot₁ k) (T k) (F y)) =
      f.incl₂ (E₂.endMap (f.slot₂ k) (B k) y) := fun k y => by
    show f.incl₁ (E₁.torusEnd _ (torusCover _)) = f.incl₂ (E₂.torusEnd _ (torusCover _))
    simp only [hT, hB, hF, torusCover]
    rw [f.incl_seam, hA', Torus.monomialMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, neg_neg, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    congr 6 <;> ring
  -- one frame adapted to all middles
  let Ψ : Fin f.numSeams ⊕ Fin M.numEnds → (Fin 3 → ℝ) → M.carrier :=
    Sum.elim (fun k => f.incl₁ ∘ E₁.endMap (f.slot₁ k) (T k)) fun j => M.endMap j (TM j)
  let LL : Fin f.numSeams ⊕ Fin M.numEnds → AddSubgroup (Fin 3 → ℝ) :=
    Sum.elim (fun k => torusPeriods.map ((T k).symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ)))
      fun j => torusPeriods.map ((TM j).symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))
  have hΨ : ∀ o ℓ, IsTorusCollar (𝓡 3) (Ψ o) (LL o) ℓ := fun o ℓ => by
    cases o with
    | inl k =>
      exact (E₁.isTorusCollar_endMap (f.slot₁ k) _ (hT2 k) ℓ).comp_injective
        f.isLocalDiffeomorph_incl₁ f.isOpenEmbedding_incl₁.injective
    | inr j => exact M.isTorusCollar_endMap j _ (hTM2 j) ℓ
  have hrange : ∀ (P : TorusManifold) i (C : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)),
      range (P.endMap i C) ⊆ range (P.torusEnd i) := fun P i C =>
    (range_comp_subset_range _ (P.endCollar i)).trans (P.range_endCollar i).subset
  have hdis : ∀ k j, Disjoint (range (f.incl₁ ∘ E₁.endMap (f.slot₁ k) (T k)))
      (range (M.endMap j (TM j))) := fun k j => by
    rw [Set.disjoint_left]
    rintro _ ⟨y, rfl⟩ hy
    obtain ⟨x, hx⟩ := hrange M j _ hy
    obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j
    · rw [← f.incl₁_torusEnd i x] at hx
      exact Set.disjoint_left.1 (E₁.disjoint_torusEnd fun e => i.2 ⟨k, e.symm⟩) (mem_range_self x)
        ⟨_, (f.isOpenEmbedding_incl₁.injective hx).symm⟩
    · rw [← f.incl₂_torusEnd i x, show (f.incl₁ ∘ E₁.endMap (f.slot₁ k) (T k)) y =
        f.incl₂ (E₂.torusEnd _ (_, -_)) from f.incl_seam k _ _] at hx
      exact Set.disjoint_left.1 (E₂.disjoint_torusEnd fun e => i.2 ⟨k, e.symm⟩) (mem_range_self x)
        ⟨_, (f.isOpenEmbedding_incl₂.injective hx).symm⟩
  obtain ⟨e₁, he₁, hpos₁, -, had⟩ := exists_isAdaptedFrame (Φ := Ψ) (L := LL)
    (fun _ => one_pos) (fun o => hΨ o 1) (fun o o' hoo => by
      refine Disjoint.mono (image_subset_range _ _) (image_subset_range _ _) ?_
      match o, o' with
      | .inl k, .inl k' =>
        refine (disjoint_image_of_injective f.isOpenEmbedding_incl₁.injective
          (E₁.disjoint_torusEnd fun e => hoo (congrArg Sum.inl (f.slot₁.injective e)))).mono ?_ ?_
          <;> exact le_of_eq_of_le (range_comp f.incl₁ _) (image_mono (hrange E₁ _ _))
      | .inl k, .inr j => exact hdis k j
      | .inr j, .inl k => exact (hdis k j).symm
      | .inr j, .inr j' =>
        exact (M.disjoint_torusEnd fun hj => hoo (congrArg Sum.inr hj)).mono (hrange M j _)
          (hrange M j' _))
    he₀ (fun o y _ => by
      cases o with
      | inl k => exact hTpos k y
      | inr j => exact hTMpos j y)
  choose φ hφ using had
  have ho₁ : ∀ x, ((he₁.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x := fun x =>
    (orientation_eq_of_det_frameMatrix_pos _ he₀ he₁ (hpos₁ x)).trans (ho₀ x)
  -- a centre of a manifold whose frame is adapted to the middles of its ends
  have hcentre : ∀ (P : TorusManifold) (e : Fin 3 → P.Field)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x) →
      ∀ (C : Fin P.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)), (∀ i y, C i y 2 = y 2) →
      ∀ ψ : Fin P.numEnds → (Fin 3 → ℝ) →L[ℝ] ℝ,
      (∀ i, IsAdaptedFrame (𝓡 3) (P.endMap i (C i))
        (torusPeriods.map ((C i).symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ))) (1 / 2) e (ψ i)) →
      ∀ N : Fin P.numEnds → Fin 2 → ℤ,
      (∀ i (a : Fin 2), ψ i ((C i).symm (Pi.single a.castSucc 1)) = N i a * (2 * Real.pi)) →
        P.IsCentre (P.capClass N) := by
    intro P e he ho C hC ψ hψ N hN
    obtain ⟨e', he', hpos, -, hframe⟩ := exists_isAdaptedFrame_extend
      (Ψ := fun i => P.endMap i (C i)) (fun i ℓ => P.isTorusCollar_endMap i _ (hC i) ℓ)
      (fun i i' hi => (P.disjoint_torusEnd hi).mono (hrange P i _) (hrange P i' _))
      (fun i => P.isClosed_image_endMap i (hC i)) he hψ
    exact P.isCentre_capClass he' (fun x =>
      (orientation_eq_of_det_frameMatrix_pos _ he he' (hpos x)).trans (ho x)) hC
      (fun i => (hψ i).angle_across) (fun i => hN i 0) (fun i => hN i 1) hframe
  have hmem : ∀ a : Fin 2, (Pi.single a.castSucc 1 : Fin 3 → ℝ) ∈ torusPeriods := fun a => by
    refine mem_torusPeriods.2 ⟨Pi.single a 1, ?_⟩
    funext c
    fin_cases a <;> fin_cases c <;> simp
  -- the glued manifold
  choose NM hNM using fun j (a : Fin 2) =>
    (hφ (Sum.inr j)).angle_period _ ⟨_, hmem a, rfl⟩
  have hcM : M.IsCentre (M.capClass NM) :=
    hcentre M e₁ he₁ ho₁ TM hTM2 (fun j => φ (Sum.inr j)) (fun j => hφ (Sum.inr j)) NM hNM
  -- the frame of the first factor
  choose N₁ hN₁ using fun k (a : Fin 2) =>
    (hφ (Sum.inl k)).angle_period _ ⟨_, hmem a, rfl⟩
  obtain ⟨g₁, hg₁, hmap₁⟩ := exists_scaledPullbackFrame f.isLocalDiffeomorph_incl₁ he₁
    (a := fun _ _ => (1 : ℝ)) (fun _ => contMDiff_const) (fun _ _ => one_ne_zero)
  simp only [one_smul] at hmap₁
  have hog₁ : ∀ x, ((hg₁.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = E₁.orientation.toFun x := fun x =>
    orientation_of_scaledPullback f.preserves_incl₁ he₁ ho₁ hg₁ (a := fun _ => (1 : ℝ)) (by simp)
      fun i => by rw [one_smul]; exact hmap₁ x i
  let C₁ := fun i => Sum.elim T (fun l => TM (f.endEquiv (Sum.inl l))) (s₁.symm i)
  let φ₁ := fun i =>
    Sum.elim (fun k => φ (Sum.inl k)) (fun l => φ (Sum.inr (f.endEquiv (Sum.inl l)))) (s₁.symm i)
  let M₁ := fun i => Sum.elim N₁ (fun l => NM (f.endEquiv (Sum.inl l))) (s₁.symm i)
  have hC₁ : ∀ i y, C₁ i y 2 = y 2 := fun i y => by
    obtain ⟨k | l, rfl⟩ := s₁.surjective i <;> simp [C₁, hT, hTM]
  have hc₁ : E₁.IsCentre (E₁.capClass M₁) := by
    refine hcentre E₁ g₁ hg₁ hog₁ C₁ hC₁ φ₁ (fun i => ?_) M₁ fun i a => ?_
    · refine IsAdaptedFrame.of_comp ?_ (E₁.isTorusCollar_endMap i _ (hC₁ i) _)
        f.isLocalDiffeomorph_incl₁ hmap₁
      obtain ⟨k | l, rfl⟩ := s₁.surjective i
      · simp only [C₁, φ₁, Equiv.symm_apply_apply, Sum.elim_inl]
        rw [hs₁]
        exact hφ (Sum.inl k)
      · simp only [C₁, φ₁, Equiv.symm_apply_apply, Sum.elim_inr]
        rw [hs₁']
        rw [show f.incl₁ ∘ E₁.endMap l.1 (TM (f.endEquiv (Sum.inl l))) =
          M.endMap (f.endEquiv (Sum.inl l)) (TM (f.endEquiv (Sum.inl l))) from
            funext fun y => f.incl₁_torusEnd l _]
        exact hφ (Sum.inr _)
    · obtain ⟨k | l, rfl⟩ := s₁.surjective i
      · simp only [C₁, φ₁, M₁, Equiv.symm_apply_apply, Sum.elim_inl]
        exact hN₁ k a
      · simp only [C₁, φ₁, M₁, Equiv.symm_apply_apply, Sum.elim_inr]
        exact hNM _ a
  -- the frame of the second factor, turned near the seams
  obtain ⟨g, hg, hmap⟩ := exists_scaledPullbackFrame f.isLocalDiffeomorph_incl₂ he₁
    (a := fun _ _ => (1 : ℝ)) (fun _ => contMDiff_const) (fun _ _ => one_ne_zero)
  simp only [one_smul] at hmap
  have hog : ∀ x, ((hg.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = E₂.orientation.toFun x := fun x =>
    orientation_of_scaledPullback f.preserves_incl₂ he₁ ho₁ hg (a := fun _ => (1 : ℝ)) (by simp)
      fun i => by rw [one_smul]; exact hmap x i
  obtain ⟨G, hGs, hGd, hGin, hGout⟩ := E₂.exists_halfTurn f.slot₂
  let g₂ : Fin 3 → E₂.Field := fun a x => ∑ b, G x a b • g b x
  have hg₂ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g₂ univ :=
    isLocalFrameOn_sum_smul hg hGs fun x => by simp [hGd x]
  have hog₂ : ∀ x, ((hg₂.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = E₂.orientation.toFun x := fun x =>
    (orientation_eq_of_det_frameMatrix_pos _ hg hg₂ (by
      rw [frameMatrix_eq_of_forall_eq_sum_smul hg (A := G x) fun _ => rfl, hGd x]
      exact one_pos)).trans (hog x)
  have hperiod : ∀ k, ∀ l ∈ torusPeriods.map ((B k).symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ)),
      F l ∈ LL (Sum.inl k) := fun k l hl => by
    have hB' := E₂.isTorusCollar_endMap (f.slot₂ k) _ (hB2 k) 1
    have hl2 : l 2 = 0 := hB'.horizontal l hl
    have h0 : (0 : Fin 3 → ℝ) ∈ slab 1 := by simp [mem_slab]
    have hls : l ∈ slab 1 := by simp [mem_slab, hl2]
    have heq : E₂.endMap (f.slot₂ k) (B k) 0 = E₂.endMap (f.slot₂ k) (B k) l :=
      (hB'.eq_iff 0 h0 l hls).2 (by simpa using hl)
    have hFl : F l ∈ slab 1 := by simp [mem_slab, hF, hl2]
    have h := ((hΨ (Sum.inl k) 1).eq_iff (F 0) (by simpa using h0) (F l) hFl).1 (by
      show f.incl₁ _ = f.incl₁ _
      rw [hseam, hseam, heq])
    simpa using h
  choose N₂ hN₂ using fun k (a : Fin 2) =>
    ((hφ (Sum.inl k)).reverse (hΨ (Sum.inl k) _) hF (hseam k) (hperiod k)).angle_period
      ((B k).symm (Pi.single a.castSucc 1)) ⟨_, hmem a, rfl⟩
  let C₂ := fun i => Sum.elim B (fun l => TM (f.endEquiv (Sum.inr l))) (s₂.symm i)
  let φ₂ := fun i => Sum.elim (fun k => -((φ (Sum.inl k)).comp F))
    (fun l => φ (Sum.inr (f.endEquiv (Sum.inr l)))) (s₂.symm i)
  let M₂ := fun i => Sum.elim N₂ (fun l => NM (f.endEquiv (Sum.inr l))) (s₂.symm i)
  have hC₂ : ∀ i y, C₂ i y 2 = y 2 := fun i y => by
    obtain ⟨k | l, rfl⟩ := s₂.surjective i <;> simp [C₂, hB, hTM]
  have hc₂ : E₂.IsCentre (E₂.capClass M₂) := by
    refine hcentre E₂ g₂ hg₂ hog₂ C₂ hC₂ φ₂ (fun i => ?_) M₂ fun i a => ?_
    · obtain ⟨k | l, rfl⟩ := s₂.surjective i
      · simp only [C₂, φ₂, Equiv.symm_apply_apply, Sum.elim_inl]
        rw [hs₂]
        have h := IsAdaptedFrame.of_comp (g := f.incl₂)
          (e' := fun a x => (![1, -1, -1] : Fin 3 → ℝ) a • g a x)
          ((hφ (Sum.inl k)).reverse (hΨ (Sum.inl k) _) hF (hseam k) (hperiod k))
          (E₂.isTorusCollar_endMap (f.slot₂ k) _ (hB2 k) _) f.isLocalDiffeomorph_incl₂
          fun x a => by rw [map_smul, hmap]
        refine ⟨h.angle_across, h.angle_period, fun y hy a => ?_⟩
        refine Eq.trans ?_ (h.apply_eq y hy a)
        have hy' : -(1 / 2) ≤ (torusCover (B k y)).2 := by
          show -(1 / 2) ≤ B k y 2
          rw [hB2]
          rw [mem_slab] at hy
          linarith [(abs_lt.1 hy).1]
        simp only [g₂, TorusManifold.endMap, TorusManifold.endCollar, hGin k _ hy']
        simp [Matrix.diagonal]
        rfl
      · simp only [C₂, φ₂, Equiv.symm_apply_apply, Sum.elim_inr]
        rw [hs₂']
        have h := IsAdaptedFrame.of_comp (g := f.incl₂) (e' := g)
          (show IsAdaptedFrame (𝓡 3) (f.incl₂ ∘ E₂.endMap l.1 (TM (f.endEquiv (Sum.inr l))))
              _ (1 / 2) e₁ _ by
            rw [show f.incl₂ ∘ E₂.endMap l.1 (TM (f.endEquiv (Sum.inr l))) =
              M.endMap (f.endEquiv (Sum.inr l)) (TM (f.endEquiv (Sum.inr l))) from
                funext fun y => f.incl₂_torusEnd l _]
            exact hφ (Sum.inr _))
          (E₂.isTorusCollar_endMap l.1 _ (hTM2 _) _) f.isLocalDiffeomorph_incl₂ hmap
        refine ⟨h.angle_across, h.angle_period, fun y hy a => ?_⟩
        refine Eq.trans ?_ (h.apply_eq y hy a)
        simp only [g₂, TorusManifold.endMap, TorusManifold.endCollar, hGout l.1 l.2]
        simp [Matrix.one_apply]
    · obtain ⟨k | l, rfl⟩ := s₂.surjective i
      · simp only [C₂, φ₂, M₂, Equiv.symm_apply_apply, Sum.elim_inl]
        exact hN₂ k a
      · simp only [C₂, φ₂, M₂, Equiv.symm_apply_apply, Sum.elim_inr]
        exact hNM _ a
  -- the turns on the two sides of a seam
  have hturns : ∀ k (a : Fin 2), N₁ k a = -(A k 0 a * N₂ k 0 + A k 1 a * N₂ k 1) := fun k a => by
    set p := (T k).symm (Pi.single a.castSucc 1) with hp
    have hTp : T k p = Pi.single a.castSucc 1 := (T k).apply_symm_apply _
    have hp' : F p = (A k 0 a : ℝ) • (B k).symm (Pi.single 0 1) +
        (A k 1 a : ℝ) • (B k).symm (Pi.single 1 1) := by
      apply (B k).injective
      rw [map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply, hB, hF]
      rw [hT] at hTp
      have e0 := congrFun hTp 0
      have e1 := congrFun hTp 1
      have e2 := congrFun hTp 2
      funext c
      fin_cases a <;> fin_cases c <;> simp at e0 e1 e2 ⊢ <;> simp [e0, e1, e2]
    have h0 : -(φ (Sum.inl k)) (F ((B k).symm (Pi.single 0 1))) = N₂ k 0 * (2 * Real.pi) := hN₂ k 0
    have h1 : -(φ (Sum.inl k)) (F ((B k).symm (Pi.single 1 1))) = N₂ k 1 * (2 * Real.pi) := hN₂ k 1
    have h : φ (Sum.inl k) p = N₁ k a * (2 * Real.pi) := hN₁ k a
    rw [← hFF p, hp', map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, neg_eq_iff_eq_neg.1 h0, neg_eq_iff_eq_neg.1 h1] at h
    have h' : (N₁ k a : ℝ) = -(A k 0 a * N₂ k 0 + A k 1 a * N₂ k 1) :=
      mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
    exact_mod_cast h'
  choose t ht using hAodd
  set c₂ := fun k a =>
    f.inclH₂ (E₂.classMap (integralH1.map (E₂.torus (f.slot₂ k)) (torusLoop a)))
  let w := fun k =>
    (N₂ k 1 * (-t k - A k 0 1 * A k 1 0) - A k 0 0 * A k 0 1 * N₂ k 0) • c₂ k 0 +
      (N₂ k 0 * (-t k - A k 0 1 * A k 1 0) - A k 1 0 * A k 1 1 * N₂ k 1) • c₂ k 1
  refine ⟨_, _, hc₁, hc₂, ?_⟩
  have hkey : f.inclH₁ (E₁.capClass M₁) + f.inclH₂ (E₂.capClass M₂) =
      M.capClass NM + 2 • ∑ k, w k := by
    have ht₁ : ∀ (l : {i // i ∉ range f.slot₁}) (a : Fin 2),
        f.inclH₁ (E₁.classMap (integralH1.map (E₁.torus l.1) (torusLoop a))) =
          M.classMap (integralH1.map (M.torus (f.endEquiv (Sum.inl l))) (torusLoop a)) :=
      fun l a => by
        rw [inclH₁, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply,
          show f.incl₁.comp (E₁.torus l.1) = M.torus (f.endEquiv (Sum.inl l)) from
            ContinuousMap.ext fun _ => f.incl₁_torusEnd l _]
    have ht₂ : ∀ (l : {i // i ∉ range f.slot₂}) (a : Fin 2),
        f.inclH₂ (E₂.classMap (integralH1.map (E₂.torus l.1) (torusLoop a))) =
          M.classMap (integralH1.map (M.torus (f.endEquiv (Sum.inr l))) (torusLoop a)) :=
      fun l a => by
        rw [inclH₂, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply,
          show f.incl₂.comp (E₂.torus l.1) = M.torus (f.endEquiv (Sum.inr l)) from
            ContinuousMap.ext fun _ => f.incl₂_torusEnd l _]
    simp only [TorusManifold.capClass, map_sum, map_add, map_zsmul]
    rw [← s₁.sum_comp, ← s₂.sum_comp, ← f.endEquiv.sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.smul_sum]
    simp only [M₁, M₂, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    simp only [hs₁, hs₁', hs₂, hs₂', ht₁, ht₂, f.inclH₁_slot_torusLoop (hA' _)]
    rw [add_add_add_comm, ← Finset.sum_add_distrib, add_comm]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    have hd : A k 0 0 * A k 1 1 - A k 0 1 * A k 1 0 = 2 * t k + 1 := by
      rw [← Matrix.det_fin_two]; exact ht k
    rw [two_nsmul]
    simp only [w, c₂, hturns]
    match_scalars
    · linear_combination (-(N₂ k 1)) * hd
    · linear_combination (-(N₂ k 0)) * hd
  rw [hkey]
  intro n b d u hu j
  exact hcM.add_two_nsmul _ b d u hu j

/-- **Linear gluings carry centres to centres**, whatever the number of seams, when the centres
of each factor differ by even classes. -/
theorem isCentre_inclH_add (hf : f.IsLinear) [ConnectedSpace M.carrier] {m₁ : E₁.H} {m₂ : E₂.H}
    (h₁ : E₁.IsCentre m₁) (h₂ : E₂.IsCentre m₂)
    (heven₁ : ∀ m : E₁.H, E₁.IsCentre m → ∃ s : E₁.H, m₁ = m + 2 • s)
    (heven₂ : ∀ m : E₂.H, E₂.IsCentre m → ∃ s : E₂.H, m₂ = m + 2 • s) :
    M.IsCentre (f.inclH₁ m₁ + f.inclH₂ m₂) := by
  obtain ⟨m, m', hm, hm', hM⟩ := f.exists_isCentre_add hf
  obtain ⟨s, rfl⟩ := heven₁ m hm
  obtain ⟨s', rfl⟩ := heven₂ m' hm'
  rw [map_add, map_nsmul, map_add, map_nsmul, add_add_add_comm, ← nsmul_add]
  intro n b d u hu j
  exact hM.add_two_nsmul _ b d u hu j

/-- Where the factors have data, linear gluings carry centres to centres. -/
theorem isCentre_inclH_add_of_data (hf : f.IsLinear) [ConnectedSpace M.carrier] {n₁ n₂ : ℕ}
    {b₁ : Basis (Fin n₁) ℤ E₁.H} (d₁ : E₁.Data b₁) {b₂ : Basis (Fin n₂) ℤ E₂.H} (d₂ : E₂.Data b₂)
    {m₁ : E₁.H} {m₂ : E₂.H} (h₁ : E₁.IsCentre m₁) (h₂ : E₂.IsCentre m₂) :
    M.IsCentre (f.inclH₁ m₁ + f.inclH₂ m₂) :=
  f.isCentre_inclH_add hf h₁ h₂ (fun _ hm => hm.exists_eq_add_two_nsmul d₁ h₁)
    fun _ hm => hm.exists_eq_add_two_nsmul d₂ h₂

end TorusGluing

end TorsionSide

end SeibergWitten

end
