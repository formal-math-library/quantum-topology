import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.ProductSubspace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementPaths
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.SlabPiece
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.StraightSlab

/-!
# An element with thickenings at its ends is the family of a straight slab

The part of an element between a time in its first and a time in its last interval, where it is a
product, is a bordism; its inclusion is straight along the collars, and continuing it by products
gives the element back. So an element whose ends are thickenings is a straight slab.

## Main definitions

* `Canon.Bordism.slabBordism`, `Canon.Bordism.slabEmbedding`: the slab and its inclusion.

## Main results

* `Canon.Bordism.slabBordism_isStraight`, `Canon.Bordism.elementFamily_slabBordism`.
* `Canon.Bordism.exists_isStraightSlab_of_isThickening`: an element whose ends are thickenings is
  a straight slab.
* `Canon.Bordism.exists_isEmbeddedBordism_of_vertexMap`: so it embeds a bordism between them.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {k k' k'' : Fin 1 → ℕ} {M N : ClosedManifold d}
  {v : BordismFamilyOfDim (d + 1) 1 1 k (SimplexCategory.mk 0).len}
  {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ} {c₀ c₁ δ : ℝ}

/-- The zero-dimensional simplex is a point. -/
local instance : Subsingleton (TopologicalSimplex (SimplexCategory.mk 0).len) :=
  inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))

/-- Where a restriction of an element is a thickening, the element is the product. -/
theorem IsThickening.mem_part_iff_of_reindex {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)}
    (h : IsThickening (v.reindex some g (𝟙 _)) M e₀) {p : Point 1 0}
    (hp : p.1.2 0 ∈ Ioo ((v.intervals 0).lo (g 0 0) (stdSimplex.vertex 0))
      ((v.intervals 0).hi (g 0 (Fin.last (k' 0))) (stdSimplex.vertex 0))) :
    p ∈ v.part 0 ↔ p.1.1 ∈ range e₀ := by
  refine BordismFamilyOfDim.IsProductOver.mem_part_iff_of_reindex (A := range e₀)
    (fun β ↦ by rw [Subsingleton.elim β 0]; exact h.2) ?_
  rwa [Subsingleton.elim p.2 (stdSimplex.vertex 0)]

/-- A thickening at a face containing the first interval gives a band on that interval. -/
theorem IsThickening.isProductBand_in {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)}
    (h : IsThickening (v.reindex some g (𝟙 _)) M e₀) (hg : g 0 0 = 0) (hδ : 0 < δ)
    (hlo : (v.intervals 0).lo 0 (stdSimplex.vertex 0) < c₀)
    (hhi : c₀ + δ ≤ (v.intervals 0).hi (g 0 (Fin.last (k' 0))) (stdSimplex.vertex 0)) :
    IsProductBand v e₀ c₀ 1 δ where
  pos := hδ
  mul_self := one_mul 1
  exists_embedding := h.1
  time_mem s hs := by
    have := (v.intervals 0).monotone_hi (stdSimplex.vertex 0) (Fin.le_last (g 0 (Fin.last (k' 0))))
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  mem_part_iff p hp hlt := h.mem_part_iff_of_reindex <| by
    rw [hg]
    exact ⟨((BordismFamilyOfDim.mem_box_iff v).1 hp).1, by linarith⟩

/-- A thickening at a face containing the last interval gives a band on that interval. -/
theorem IsThickening.isProductBand_out {g : ∀ i, Fin (k'' i + 1) →o Fin (k i + 1)}
    (h : IsThickening (v.reindex some g (𝟙 _)) N e₁)
    (hg : g 0 (Fin.last (k'' 0)) = Fin.last (k 0)) (hδ : 0 < δ)
    (hlo : (v.intervals 0).lo (g 0 0) (stdSimplex.vertex 0) ≤ c₁ - δ)
    (hhi : c₁ < (v.intervals 0).hi (Fin.last (k 0)) (stdSimplex.vertex 0)) :
    IsProductBand v e₁ c₁ (-1) δ where
  pos := hδ
  mul_self := by norm_num
  exists_embedding := h.1
  time_mem s hs := by
    have := (v.intervals 0).monotone_lo (stdSimplex.vertex 0) (Fin.zero_le (g 0 0))
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  mem_part_iff p hp hlt := h.mem_part_iff_of_reindex <| by
    rw [hg]
    exact ⟨by linarith, ((BordismFamilyOfDim.mem_box_iff v).1 hp).2⟩

/-- The slab of an element between two bands, with straight collars. -/
@[reducible]
def slabBordism (h₀ : IsProductBand v e₀ c₀ 1 δ) (h₁ : IsProductBand v e₁ c₁ (-1) δ)
    (hc : c₀ + δ ≤ c₁ - δ) : UnorientedBordism M N :=
  (h₀.slabPiece h₁ hc).toUnorientedBordism

variable (h₀ : IsProductBand v e₀ c₀ 1 δ) (h₁ : IsProductBand v e₁ c₁ (-1) δ)
  (hc : c₀ + δ ≤ c₁ - δ)

/-- The place of a point of the slab in `ℝ^N × ℝ`. -/
def slabPlace (w : (slabBordism h₀ h₁ hc).carrier) : (Fin v.memberBound → ℝ) × (Fin 1 → ℝ) :=
  v.surfaceVal ((h₀.slabPiece h₁ hc).val w)

/-- The inclusion of the slab in `ℝ^∞ × ℝ`. -/
def slabEmbedding (w : (slabBordism h₀ h₁ hc).carrier) : (ℕ → ℝ) × ℝ :=
  (extendByZero (slabPlace h₀ h₁ hc w).1, (slabPlace h₀ h₁ hc w).2 0)

/-- The place of a point of the slab is smooth. -/
theorem contMDiff_slabPlace :
    ContMDiff (collarModel d) 𝓘(ℝ, (Fin v.memberBound → ℝ) × (Fin 1 → ℝ)) ∞
      (slabPlace h₀ h₁ hc) :=
  v.contMDiff_surfaceVal.comp (h₀.slabPiece h₁ hc).contMDiff_val

/-- The place is injective on the slab. -/
theorem injective_slabPlace : Injective (slabPlace h₀ h₁ hc) :=
  v.isEmbedding_surfaceVal.injective.comp (h₀.slabPiece h₁ hc).val_injective

/-- The slab lies between the times of the two bands. -/
theorem slabPlace_mem (w : (slabBordism h₀ h₁ hc).carrier) :
    (slabPlace h₀ h₁ hc w).2 0 ∈ Icc c₀ c₁ :=
  (h₀.slabPiece h₁ hc).val_mem w

/-- Along the incoming collar the place runs straight from the lower band. -/
theorem slabPlace_inCollar (p : M.Collar) :
    slabPlace h₀ h₁ hc ((slabBordism h₀ h₁ hc).inCollar p) =
      ((fun j : Fin v.memberBound ↦ e₀ p.1 j), collarTime c₀ 1 δ p.2) :=
  h₀.surfaceVal_collar p

/-- Along the outgoing collar the place runs straight from the upper band. -/
theorem slabPlace_outCollar (p : N.Collar) :
    slabPlace h₀ h₁ hc ((slabBordism h₀ h₁ hc).outCollar p) =
      ((fun j : Fin v.memberBound ↦ e₁ p.1 j), collarTime c₁ (-1) δ p.2) :=
  h₁.surfaceVal_collar p

/-- The place has injective differential on the slab. -/
theorem injective_mfderiv_slabPlace (w : (slabBordism h₀ h₁ hc).carrier) :
    Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin v.memberBound → ℝ) × (Fin 1 → ℝ))
      (slabPlace h₀ h₁ hc) w) := by
  set P := h₀.slabPiece h₁ hc
  have key : ∀ {Z : ClosedManifold d} (c : Z.Collar → (slabBordism h₀ h₁ hc).carrier),
      IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c → ∀ p,
      Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin v.memberBound → ℝ) × (Fin 1 → ℝ))
        (slabPlace h₀ h₁ hc ∘ c) p) →
      Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin v.memberBound → ℝ) × (Fin 1 → ℝ))
        (slabPlace h₀ h₁ hc) (c p)) := fun c hcl p hp ↦ by
    rw [mfderiv_comp p ((contMDiff_slabPlace h₀ h₁ hc _).mdifferentiableAt (by simp))
      ((hcl p).mdifferentiableAt (by simp))] at hp
    exact Injective.of_comp_right hp
      ((hcl p).mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨(u | p) | p, rfl⟩ := P.surjective_cover w
  · have hv := P.isLocalDiffeomorphAt_val (q := P.innerIncl u) u.2
    show Injective (mfderiv (collarModel d) _ (v.surfaceVal ∘ P.val) (P.innerIncl u))
    rw [mfderiv_comp _ ((v.contMDiff_surfaceVal _).mdifferentiableAt (by simp))
      (hv.mdifferentiableAt (by simp))]
    exact (v.injective_mfderiv_surfaceVal _).comp
      (hv.mfderivToContinuousLinearEquiv (by simp)).injective
  · exact key P.inIncl P.isLocalDiffeomorph_inIncl p (h₀.injective_mfderiv_surfaceVal_collar p)
  · exact key P.outIncl P.isLocalDiffeomorph_outIncl p (h₁.injective_mfderiv_surfaceVal_collar p)

/-- The inclusion of the slab is immersed in the coordinates of the member. -/
theorem isImmersedIn_slabEmbedding :
    IsImmersedIn (slabBordism h₀ h₁ hc) v.memberBound (slabEmbedding h₀ h₁ hc) := by
  let L : (Fin v.memberBound → ℝ) × (Fin 1 → ℝ) →L[ℝ] (Fin v.memberBound → ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _))
  have hL : Injective L := fun a b hab ↦ Prod.ext (congrArg Prod.fst hab :)
    (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact (congrArg Prod.snd hab :))
  have heq : truncate v.memberBound ∘ slabEmbedding h₀ h₁ hc = L ∘ slabPlace h₀ h₁ hc :=
    funext fun w ↦ Prod.ext (funext fun j ↦ by simp [truncate, slabEmbedding, extendByZero, L])
      rfl
  refine ⟨fun w j hj ↦ dif_neg (not_lt.2 hj), ?_, fun w ↦ ?_⟩
  · rw [heq]
    exact L.contDiff.contMDiff.comp (contMDiff_slabPlace h₀ h₁ hc)
  · rw [heq, (L.hasFDerivAt.hasMFDerivAt.comp w
      ((contMDiff_slabPlace h₀ h₁ hc w).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    exact hL.comp (injective_mfderiv_slabPlace h₀ h₁ hc w)

/-- A point at a time in the slab lies in the element exactly if it lies on the slab. -/
theorem mem_range_slabEmbedding_iff {p : Point 1 0} (hp : p.1.2 0 ∈ Icc c₀ c₁) :
    (p.1.1, p.1.2 0) ∈ range (slabEmbedding h₀ h₁ hc) ↔ p ∈ v.part 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have h := v.surfaceVal_mem ((h₀.slabPiece h₁ hc).val w)
    convert h using 1
    refine Prod.ext (Prod.ext ?_ (funext fun i ↦ ?_)) (Subsingleton.elim _ _)
    · exact (congrArg Prod.fst hw).symm
    · rw [Subsingleton.elim i 0]
      exact (congrArg Prod.snd hw).symm
  · intro hpv
    set x := projLinear 1 v.memberBound p.1
    have hx : inclPoint v.memberBound (x, stdSimplex.vertex 0) = p := by
      rw [← Subsingleton.elim p.2 (stdSimplex.vertex 0)]
      exact inclPoint_projLinear fun j hj ↦ v.eq_zero_of_memberBound_le hpv hj
    obtain ⟨z, hz⟩ : x ∈ range v.surfaceVal := by
      rw [v.range_surfaceVal, v.mem_memberSubmanifold, hx]
      exact hpv
    have hzt : (v.surfaceVal z).2 0 ∈ Icc c₀ c₁ := by rw [hz]; exact hp
    exact ⟨⟨z, hzt⟩, Prod.ext ((congrArg
      (fun y : (Fin v.memberBound → ℝ) × (Fin 1 → ℝ) ↦ extendByZero y.1) hz).trans
      (congrArg (fun q : Point 1 0 ↦ q.1.1) hx)) (congrFun (congrArg Prod.snd hz) 0)⟩

/-- The slab runs straight along its collars. -/
theorem slabBordism_isStraight :
    IsStraight (slabBordism h₀ h₁ hc) e₀ e₁ c₀ c₁ (δ / 8) (slabEmbedding h₀ h₁ hc) := by
  have hδ := h₀.pos
  have hin : ∀ p : M.Collar, halfLineCoord p.2 < δ / 8 →
      slabEmbedding h₀ h₁ hc ((slabBordism h₀ h₁ hc).inCollar p) =
        (e₀ p.1, c₀ + halfLineCoord p.2) := fun p hp ↦ by
    rw [slabEmbedding, slabPlace_inCollar]
    simp [h₀.extendByZero_coords, collarTime, shrinkCoord_of_le hδ hp.le]
  have hout : ∀ p : N.Collar, halfLineCoord p.2 < δ / 8 →
      slabEmbedding h₀ h₁ hc ((slabBordism h₀ h₁ hc).outCollar p) =
        (e₁ p.1, c₁ - halfLineCoord p.2) := fun p hp ↦ by
    rw [slabEmbedding, slabPlace_outCollar]
    simp [h₁.extendByZero_coords, collarTime, shrinkCoord_of_le hδ hp.le, sub_eq_add_neg]
  have hmem : ∀ w, (((slabEmbedding h₀ h₁ hc w).1, fun _ ↦ (slabEmbedding h₀ h₁ hc w).2),
      stdSimplex.vertex 0) ∈ v.part 0 := fun w ↦
    (mem_range_slabEmbedding_iff h₀ h₁ hc
      (p := (((slabEmbedding h₀ h₁ hc w).1, fun _ ↦ (slabEmbedding h₀ h₁ hc w).2),
        stdSimplex.vertex 0)) (slabPlace_mem h₀ h₁ hc w)).1 ⟨w, rfl⟩
  refine { exists_immersed := ⟨_, isImmersedIn_slabEmbedding h₀ h₁ hc⟩
           injective := fun a b hab ↦ injective_slabPlace h₀ h₁ hc
             (Prod.ext (extendByZero_injective (congrArg Prod.fst hab :))
               (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact (congrArg Prod.snd hab :)))
           pos := by linarith
           separated := by linarith
           apply_in := fun x ↦ by simpa using hin (x, 0) (by simp; linarith)
           apply_out := fun y ↦ by simpa using hout (y, 0) (by simp; linarith)
           time_mem := slabPlace_mem h₀ h₁ hc
           product_in := fun x t ht ↦ ?_
           product_out := fun y t ht ↦ ?_
           slice_in := fun w hw ↦ ?_
           slice_out := fun w hw ↦ ?_
           straight_in := hin
           straight_out := hout }
  · refine ⟨_, (hin (x, halfLineMk (t - c₀)) ?_).trans ?_⟩
    · simp only [halfLineCoord_mk, max_eq_left (sub_nonneg.2 ht.1)]
      linarith [ht.2]
    · simp [max_eq_left (sub_nonneg.2 ht.1)]
  · refine ⟨_, (hout (y, halfLineMk (c₁ - t)) ?_).trans ?_⟩
    · simp only [halfLineCoord_mk, max_eq_left (sub_nonneg.2 ht.2)]
      linarith [ht.1]
    · simp [max_eq_left (sub_nonneg.2 ht.2)]
  · exact (h₀.mem_part_iff _ ((v.isBordismFamily 0).mem_box _ (hmem w))
      (show 1 * ((slabEmbedding h₀ h₁ hc w).2 - c₀) < δ by linarith)).1 (hmem w)
  · exact (h₁.mem_part_iff _ ((v.isBordismFamily 0).mem_box _ (hmem w))
      (show -1 * ((slabEmbedding h₀ h₁ hc w).2 - c₁) < δ by linarith)).1 (hmem w)

/-- With the grid of the element the slab is element data. -/
theorem isElementData_slabBordism :
    IsElementData (slabBordism h₀ h₁ hc) v.intervals (fun _ ↦ e₀) (fun _ ↦ e₁) (fun _ ↦ c₀)
      (fun _ ↦ c₁) (δ / 8) fun _ ↦ slabEmbedding h₀ h₁ hc where
  isSimplexFamily := isSimplexFamily_const (isImmersedIn_slabEmbedding h₀ h₁ hc)
  continuous_start := continuous_const
  continuous_stop := continuous_const
  isProductEnded _ := (slabBordism_isStraight h₀ h₁ hc).toIsProductEnded
  submersive s w j hj ha hb := by
    rw [Subsingleton.elim s (stdSimplex.vertex 0)] at hj
    set P := h₀.slabPiece h₁ hc
    set z := P.val w
    have ht : (v.surfaceVal z).2 0 ∈ Ioo c₀ c₁ := by
      have hpos := h₀.pos
      exact ⟨by linarith [show c₀ + δ / 8 ≤ (v.surfaceVal z).2 0 from ha],
        by linarith [show (v.surfaceVal z).2 0 ≤ c₁ - δ / 8 from hb]⟩
    have hinner : z ∈ P.inner := ⟨P.val_mem w, fun hz ↦ hz.elim
      (fun hz ↦ ht.1.ne' (h₀.mem_zeroSection_iff.1 hz))
      fun hz ↦ ht.2.ne (h₁.mem_zeroSection_iff.1 hz)⟩
    set q := v.surfaceEquiv.symm z
    set y := inclPoint v.memberBound (v.surfaceVal z, stdSimplex.vertex 0)
    obtain ⟨u, hu, hu'⟩ := (v.isBordismFamily 0).submersive y (v.surfaceVal_mem z) 0 j hj
      fun _ ↦ 1
    rw [verticalTangent_inclPoint fun p hp i hi ↦ v.eq_zero_of_memberBound_le hp hi] at hu
    obtain ⟨u₀, hu₀, rfl⟩ := hu
    obtain ⟨a, ha'⟩ := v.memberSubmanifold.exists_tangentMap_eq (p := q) (w := u₀) hu₀
    obtain ⟨a', rfl⟩ := (v.surfaceEquiv.symm.mfderivToContinuousLinearEquiv
      (by simp) z).surjective a
    have hval := P.isLocalDiffeomorphAt_val (q := w) hinner
    obtain ⟨a'', rfl⟩ := (hval.mfderivToContinuousLinearEquiv (by simp)).surjective a'
    intro h0
    let T : (Fin v.memberBound → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
    have hd := (T.hasFDerivAt.hasMFDerivAt.comp w
      (((v.memberSubmanifold.contMDiff_incl q).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
        (((v.surfaceEquiv.symm.contMDiff z).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
          (hval.mdifferentiableAt (by simp)).hasMFDerivAt))).mfderiv
    have h1 : T u₀ = 0 := by
      rw [← ha']
      exact (DFunLike.congr_fun hd a'').symm.trans (DFunLike.congr_fun h0 a'')
    exact zero_ne_one (h1.symm.trans (hu' 0 le_rfl))

/-- Continued by products and cut to its grid, the slab gives the element back. -/
theorem elementFamily_slabBordism : elementFamily (isElementData_slabBordism h₀ h₁ hc) = v := by
  have hpe := (slabBordism_isStraight h₀ h₁ hc).toIsProductEnded
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  obtain rfl : β = 0 := Subsingleton.elim _ _
  rw [elementFamily_part, mem_ofPred_eq]
  refine ⟨fun ⟨hb, hp⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rcases lt_or_ge (p.1.2 0) c₀ with hlo | hlo
    · exact (h₀.mem_part_iff p hb (by linarith [h₀.pos])).2
        ((hpe.mem_extendedImage_in (p := (p.1.1, p.1.2 0)) (by linarith [hpe.pos])).1 hp)
    rcases lt_or_ge c₁ (p.1.2 0) with hhi | hhi
    · exact (h₁.mem_part_iff p hb (by linarith [h₁.pos])).2
        ((hpe.mem_extendedImage_out (p := (p.1.1, p.1.2 0)) (by linarith [hpe.pos])).1 hp)
    rcases hp with (hp | ⟨hp, hp'⟩) | ⟨hp, hp'⟩
    · exact (mem_range_slabEmbedding_iff h₀ h₁ hc ⟨hlo, hhi⟩).1 hp
    · exact (h₀.mem_part_iff p hb (by linarith [h₀.pos, mem_Iic.1 hp'])).2 hp
    · exact (h₁.mem_part_iff p hb (by linarith [h₁.pos, mem_Ici.1 hp'])).2 hp
  · have hb := (v.isBordismFamily 0).mem_box p hp
    refine ⟨hb, ?_⟩
    rcases lt_or_ge (p.1.2 0) c₀ with hlo | hlo
    · exact (hpe.mem_extendedImage_in (p := (p.1.1, p.1.2 0)) (by linarith [hpe.pos])).2
        ((h₀.mem_part_iff p hb (by linarith [h₀.pos])).1 hp)
    rcases lt_or_ge c₁ (p.1.2 0) with hhi | hhi
    · exact (hpe.mem_extendedImage_out (p := (p.1.1, p.1.2 0)) (by linarith [hpe.pos])).2
        ((h₁.mem_part_iff p hb (by linarith [h₁.pos])).1 hp)
    exact Or.inl (Or.inl ((mem_range_slabEmbedding_iff h₀ h₁ hc ⟨hlo, hhi⟩).2 hp))

omit h₀ h₁ hc

/-- An element whose restrictions to faces at the first and the last interval are thickenings is
a straight slab of the bordism between its third points. -/
theorem exists_isStraightSlab_of_isThickening {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)}
    {g' : ∀ i, Fin (k'' i + 1) →o Fin (k i + 1)}
    (hin : IsThickening (v.reindex some g (𝟙 _)) M e₀) (hg : g 0 0 = 0)
    (hout : IsThickening (v.reindex some g' (𝟙 _)) N e₁)
    (hg' : g' 0 (Fin.last (k'' 0)) = Fin.last (k 0)) :
    ∃ W : UnorientedBordism M N, IsStraightSlab v W e₀ e₁ := by
  set I := v.intervals 0
  set s : TopologicalSimplex 0 := stdSimplex.vertex 0
  set a := g 0 (Fin.last (k' 0))
  set b := g' 0 0
  have h00 := I.lo_lt_hi 0 s
  have hLL := I.lo_lt_hi (Fin.last (k 0)) s
  have hlo := I.monotone_lo s (Fin.zero_le (Fin.last (k 0)))
  have hhi := I.monotone_hi s (Fin.zero_le (Fin.last (k 0)))
  have ha := I.monotone_hi s (Fin.zero_le a)
  have hb := I.monotone_lo s (Fin.le_last b)
  simp only at hlo hhi ha hb
  set δ := min ((I.hi 0 s - I.lo 0 s) / 6)
    ((I.hi (Fin.last (k 0)) s - I.lo (Fin.last (k 0)) s) / 6)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ₀ : δ ≤ _ := min_le_left _ _
  have hδ₁ : δ ≤ _ := min_le_right _ _
  have h₀ : IsProductBand v e₀ ((2 * I.lo 0 s + I.hi 0 s) / 3) 1 δ :=
    hin.isProductBand_in hg hδ (by linarith) (by linarith)
  have h₁ : IsProductBand v e₁
      ((I.lo (Fin.last (k 0)) s + 2 * I.hi (Fin.last (k 0)) s) / 3) (-1) δ :=
    hout.isProductBand_out hg' hδ (by linarith) (by linarith)
  exact ⟨slabBordism h₀ h₁ (by linarith), _, _, isElementData_slabBordism h₀ h₁ _,
    slabBordism_isStraight h₀ h₁ _, elementFamily_slabBordism h₀ h₁ _⟩

/-- An element at `⦋1⦌` whose two vertices are thickenings embeds a bordism between their
manifolds. -/
theorem exists_isEmbeddedBordism_of_vertexMap
    {σ : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌}
    (t₀ : IsThickening ((SimplicialSpace.vertexMap _ ⦋1⦌ 0).app (op ⦋0⦌) σ) M e₀)
    (t₁ : IsThickening ((SimplicialSpace.vertexMap _ ⦋1⦌ 1).app (op ⦋0⦌) σ) N e₁) :
    ∃ W : UnorientedBordism M N, IsEmbeddedBordism σ W e₀ e₁ := by
  obtain ⟨W, hW⟩ := exists_isStraightSlab_of_isThickening (d := d) (k := stepIndex ⦋1⦌)
    (k' := stepIndex ⦋0⦌) (k'' := stepIndex ⦋0⦌) (v := σ)
    (g := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (g' := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    t₀ rfl t₁ rfl
  exact ⟨W, hW.isEmbeddedBordism⟩

end Canon.Bordism
