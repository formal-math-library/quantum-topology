/-
A framed link with a part in a coordinate ball.
-/
import Canon.Lemmas.Skein.Fibred.BallOfLeftInverse
import Canon.Lemmas.Skein.Kauffman.DiamondLoop
import Canon.Lemmas.Skein.OpensSpectator
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# A framed link with a part in a coordinate ball

Let `U` be an open subset of `ℝ³` and `κ : ℝ³ → U` a smooth map with a differentiable left
inverse, so that `κ` is a diffeomorphism of `ℝ³` onto an open subset of `U`.  If the part of a
framed link `K` of `U` in the range of `κ` is closed, it is a sublink, and since the skein
module of `ℝ³` is spanned by the class of the empty link, the class of `K` is a multiple of the
class of the rest of `K`.

## Main results

* `Skein.FramedLink.exists_image_eq_of_leftInverse`: a closed part of a framed link in the range
  of `κ` is the image of a framed link of `ℝ³`.
* `Skein.SkeinModule.exists_smul_mk_of_leftInverse`: `[K] = c [S]` for the rest `S` of `K`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- **A part of a framed link in a coordinate ball.**  Let `κ` be a smooth map from `ℝ³` to a
three-manifold which has a left inverse differentiable at the points of its image.  If the part
of the framed link `K` in the range of `κ` is closed, it is the image under `κ` of a framed link
of `ℝ³`, and the range of `κ` is open. -/
theorem FramedLink.exists_image_eq_of_leftInverse {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {κ : EuclideanSpace ℝ (Fin 3) → M}
    (hκ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ κ) {g : M → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ q, MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (κ q))
    (hgκ : ∀ q, g (κ q) = q) (K : FramedLink (𝓡 3) M) [T2Space M]
    (hclosed : IsClosed ((K : Set M) ∩ range κ)) :
    IsOpen (range κ) ∧ ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      κ '' (L : Set (EuclideanSpace ℝ (Fin 3))) = (K : Set M) ∩ range κ := by
  have hinj : Function.Injective κ := Function.LeftInverse.injective hgκ
  have hbij : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) κ q) :=
    fun q => Fibred.bijective_mfderiv_of_leftInverse rfl
      (hκ.mdifferentiableAt (by simp)) (hg q) hgκ
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ κ := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hκ y) (hbij x)
  have hopen : IsOpen (range κ) := hloc.isOpenMap.isOpen_range
  refine ⟨hopen, ?_⟩
  -- the part of `K` in the range is a framed link
  have hKc : IsClosed (K : Set M) := K.isCompact_coe.isClosed
  obtain ⟨Lin, hLin⟩ := K.exists_diff_of_isOpen (W := ((K : Set M) ∩ range κ)ᶜ)
    (C := (K : Set M) \ range κ) hclosed.isOpen_compl (hKc.sdiff hopen) (by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, not_and]
      tauto)
  have hLin' : (Lin : Set M) = (K : Set M) ∩ range κ := by
    rw [hLin]
    ext x
    simp only [mem_sdiff, mem_inter_iff, not_and, not_not]
    tauto
  obtain ⟨n, b, hb, hLb⟩ := Lin.exists_bands
  have hLb' : (Lin : Set M) = bandSet b := hLb
  -- its bands are bands of the range of `κ`, an open submanifold diffeomorphic to `ℝ³`
  let V : TopologicalSpace.Opens M := ⟨range κ, hopen⟩
  obtain ⟨b', hb', hbb'⟩ := hb.exists_opens (U := V) fun i s t ht => by
    have h : b i (s, t) ∈ (Lin : Set M) := hLb' ▸ ⟨i, s, t, ht, rfl⟩
    rw [hLin'] at h
    exact h.2
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (J := 𝓡 3) (n := ∞) (j := κ) (V := ⊤) (U := V) (fun x _ => hloc x) hinj.injOn (by
      show κ '' univ = range κ
      exact image_univ)
  have hΨ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun i p => Φ.symm (b' i p)) := by
    refine hb'.comp_of_injOn Φ.symm.contMDiff Φ.symm.injective.injOn (fun x _ => ?_)
      (fun x _ => ?_)
    · exact injective_mfderiv_of_leftInverse (Φ.symm.contMDiff.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp)) fun y => Φ.apply_symm_apply y
    · exact (isInteriorPoint_opens_iff _).2 BoundarylessManifold.isInteriorPoint
  have hΨ' := hΨ.subtype_val
  refine ⟨⟨bandSet fun i p => ((Φ.symm (b' i p) : (⊤ : TopologicalSpace.Opens _)) :
    EuclideanSpace ℝ (Fin 3)), n, _, hΨ', rfl⟩, ?_⟩
  show κ '' bandSet (fun i p => ((Φ.symm (b' i p) : (⊤ : TopologicalSpace.Opens _)) :
    EuclideanSpace ℝ (Fin 3))) = _
  rw [← hLin', hLb', ← bandSet_comp, ← image_val_bandSet hbb', ← bandSet_comp]
  congr 1
  funext i p
  show κ (Φ.symm (b' i p)) = (b' i p : M)
  rw [← hΦ, Φ.apply_symm_apply]

namespace SkeinModule

/-- **A framed link with a part in a coordinate ball.**  Let `U` be an open subset of `ℝ³` and
`κ : ℝ³ → U` a smooth map which has a left inverse differentiable at the points of its image.
If the part of the framed link `K` of `U` in the range of `κ` is closed and the framed link `S`
is the rest of `K`, then the class of `K` in the skein module of `U` is a multiple of the class
of `S`. -/
theorem exists_smul_mk_of_leftInverse (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (R : Type*) [CommRing R] (A : Rˣ) {κ : EuclideanSpace ℝ (Fin 3) → U}
    (hκ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ κ) {g : U → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ q, MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (κ q))
    (hgκ : ∀ q, g (κ q) = q) {K S : FramedLink (𝓡 3) U}
    (hclosed : IsClosed ((K : Set U) ∩ range κ)) (hS : (S : Set U) = (K : Set U) \ range κ) :
    ∃ c : R, mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K =
      c • mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A S := by
  obtain ⟨τ, hτ, hball⟩ := Fibred.exists_isOrientedBall_of_leftInverse
    ((Manifold.Orientation.euclidean 3).restrictOpens U) (by simp) hκ hg hgκ
  have hττ : τ * τ = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 hτ with h | h <;> rw [h] <;> norm_num
  -- the reflection `(x, y, z) ↦ (x, τ y, z)` is a smooth involution
  have hrefl : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => !₂[q 0, τ * q 1, q 2] := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hinv : ∀ q : EuclideanSpace ℝ (Fin 3),
      (!₂[(!₂[q 0, τ * q 1, q 2] : EuclideanSpace ℝ (Fin 3)) 0,
        τ * (!₂[q 0, τ * q 1, q 2] : EuclideanSpace ℝ (Fin 3)) 1,
        (!₂[q 0, τ * q 1, q 2] : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) = q := by
    intro q
    ext i
    fin_cases i
    · simp
    · simp [← mul_assoc, hττ]
    · simp
  have hrange : range (fun q : EuclideanSpace ℝ (Fin 3) => κ !₂[q 0, τ * q 1, q 2]) = range κ := by
    refine Subset.antisymm (range_subset_iff.2 fun q => mem_range_self _) ?_
    rintro _ ⟨q, rfl⟩
    refine ⟨!₂[q 0, τ * q 1, q 2], ?_⟩
    show κ _ = κ q
    rw [hinv]
  have hgj : ∀ q : EuclideanSpace ℝ (Fin 3),
      (!₂[g (κ !₂[q 0, τ * q 1, q 2]) 0, τ * g (κ !₂[q 0, τ * q 1, q 2]) 1,
        g (κ !₂[q 0, τ * q 1, q 2]) 2] : EuclideanSpace ℝ (Fin 3)) = q := fun q => by
    simp only [hgκ]
    exact hinv q
  have hinj : Function.Injective fun q : EuclideanSpace ℝ (Fin 3) => κ !₂[q 0, τ * q 1, q 2] :=
    fun x y hxy => by
      have h := congrArg
        (fun u : U => (!₂[g u 0, τ * g u 1, g u 2] : EuclideanSpace ℝ (Fin 3))) hxy
      simp only [hgj] at h
      exact h
  obtain ⟨-, L, hL⟩ := K.exists_image_eq_of_leftInverse hball.1
    (g := fun u : U => (!₂[g u 0, τ * g u 1, g u 2] : EuclideanSpace ℝ (Fin 3)))
    (fun q => (hrefl.contMDiff.mdifferentiableAt (by simp)).comp _ (hg _)) hgj
    (by rw [hrange]; exact hclosed)
  rw [hrange] at hL
  have hdisj : Disjoint (range fun q : EuclideanSpace ℝ (Fin 3) => κ !₂[q 0, τ * q 1, q 2])
      (S : Set U) := by
    rw [hrange, hS]
    exact disjoint_sdiff_right
  have h1 := unionRight_mk_of_coe_eq (R := R) (A := A) hball.1 hinj hball.2.1 hdisj (L := L)
    (K := K) (by rw [hL, hS, inter_union_sdiff])
  have h2 := unionRight_mk_of_coe_eq (R := R) (A := A) hball.1 hinj hball.2.1 hdisj (L := ∅)
    (K := S) (by rw [FramedLink.coe_empty, image_empty, empty_union])
  refine ⟨L.bracket A, ?_⟩
  rw [← h1, mk_eq_bracket_smul A L, map_smul, h2]

/-! ### Coordinate boxes -/

end SkeinModule

/-- The map of `ℝ³` onto the open box with the corners `lo` and `hi`, coordinate by
coordinate an arc tangent. -/
def boxMap (lo hi : Fin 3 → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => (lo i + hi i) / 2 + (hi i - lo i) / Real.pi * Real.arctan (q i)

/-- The inverse of `Skein.boxMap` on the open box, coordinate by coordinate a tangent. -/
def boxInv (lo hi : Fin 3 → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => Real.tan (Real.pi * (p i - (lo i + hi i) / 2) / (hi i - lo i))

/-- The map onto the open box is smooth. -/
theorem contDiff_boxMap (lo hi : Fin 3 → ℝ) : ContDiff ℝ ∞ (boxMap lo hi) := by
  refine contDiff_euclidean.2 fun i => ?_
  exact contDiff_const.add (contDiff_const.mul
    (Real.contDiff_arctan.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff))

/-- The values of the map onto the open box lie in the open box. -/
theorem boxMap_mem {lo hi : Fin 3 → ℝ} (h : ∀ i, lo i < hi i) (q : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : lo i < boxMap lo hi q i ∧ boxMap lo hi q i < hi i := by
  have h1 := Real.neg_pi_div_two_lt_arctan (q i)
  have h2 := Real.arctan_lt_pi_div_two (q i)
  have hd : 0 < (hi i - lo i) / Real.pi := div_pos (sub_pos.2 (h i)) Real.pi_pos
  have e : (hi i - lo i) / Real.pi * (Real.pi / 2) = (hi i - lo i) / 2 := by
    field_simp
  have h3 := mul_lt_mul_of_pos_left h1 hd
  have h4 := mul_lt_mul_of_pos_left h2 hd
  rw [mul_neg, e] at h3
  rw [e] at h4
  show lo i < (lo i + hi i) / 2 + (hi i - lo i) / Real.pi * Real.arctan (q i) ∧
    (lo i + hi i) / 2 + (hi i - lo i) / Real.pi * Real.arctan (q i) < hi i
  constructor <;> linarith

/-- The tangent map inverts the map onto the open box. -/
theorem boxInv_boxMap {lo hi : Fin 3 → ℝ} (h : ∀ i, lo i < hi i)
    (q : EuclideanSpace ℝ (Fin 3)) : boxInv lo hi (boxMap lo hi q) = q := by
  ext i
  show Real.tan (Real.pi * ((lo i + hi i) / 2 + (hi i - lo i) / Real.pi * Real.arctan (q i) -
    (lo i + hi i) / 2) / (hi i - lo i)) = q i
  have hd : hi i - lo i ≠ 0 := (sub_pos.2 (h i)).ne'
  have e : Real.pi * ((lo i + hi i) / 2 + (hi i - lo i) / Real.pi * Real.arctan (q i) -
      (lo i + hi i) / 2) / (hi i - lo i) = Real.arctan (q i) := by
    field_simp
    ring
  rw [e, Real.tan_arctan]

/-- The map onto the open box inverts the tangent map on the open box. -/
theorem boxMap_boxInv {lo hi : Fin 3 → ℝ} (h : ∀ i, lo i < hi i)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ∀ i, lo i < p i ∧ p i < hi i) :
    boxMap lo hi (boxInv lo hi p) = p := by
  ext i
  show (lo i + hi i) / 2 + (hi i - lo i) / Real.pi *
    Real.arctan (Real.tan (Real.pi * (p i - (lo i + hi i) / 2) / (hi i - lo i))) = p i
  have hd : 0 < hi i - lo i := sub_pos.2 (h i)
  have h1 : -(Real.pi / 2) < Real.pi * (p i - (lo i + hi i) / 2) / (hi i - lo i) := by
    rw [lt_div_iff₀ hd]
    nlinarith [Real.pi_pos, (hp i).1]
  have h2 : Real.pi * (p i - (lo i + hi i) / 2) / (hi i - lo i) < Real.pi / 2 := by
    rw [div_lt_iff₀ hd]
    nlinarith [Real.pi_pos, (hp i).2]
  rw [Real.arctan_tan h1 h2]
  field_simp
  ring

/-- The tangent map is smooth at the points of the open box. -/
theorem contDiffAt_boxInv {lo hi : Fin 3 → ℝ} (h : ∀ i, lo i < hi i)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ∀ i, lo i < p i ∧ p i < hi i) :
    ContDiffAt ℝ ∞ (boxInv lo hi) p := by
  refine contDiffAt_euclidean.2 fun i => ?_
  have hd : 0 < hi i - lo i := sub_pos.2 (h i)
  have h1 : -(Real.pi / 2) < Real.pi * (p i - (lo i + hi i) / 2) / (hi i - lo i) := by
    rw [lt_div_iff₀ hd]
    nlinarith [Real.pi_pos, (hp i).1]
  have h2 : Real.pi * (p i - (lo i + hi i) / 2) / (hi i - lo i) < Real.pi / 2 := by
    rw [div_lt_iff₀ hd]
    nlinarith [Real.pi_pos, (hp i).2]
  have h3 : ContDiffAt ℝ ∞ Real.tan (Real.pi * (p i - (lo i + hi i) / 2) / (hi i - lo i)) :=
    Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne'
  have h4 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
      Real.pi * (x i - (lo i + hi i) / 2) / (hi i - lo i)) p :=
    ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)).div_const
      _).contDiffAt
  exact h3.comp p h4

namespace SkeinModule

/-- **A framed link with a part in a coordinate box.**  Let `U` be an open subset of `ℝ³` and
`χ` a chart of a part of `U`: a map smooth on the open box `B` with the corners `lo` and `hi`,
with values in `U` and in an open set `D` on which a smooth map `ξ` with `ξ (χ p) = p` is given.
If the part of the framed link `K` of `U` in `χ '' B` is closed and the framed link `S` is the
rest of `K`, then the class of `K` in the skein module of `U` is a multiple of the class of
`S`. -/
theorem exists_smul_mk_of_chart_box (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (R : Type*) [CommRing R] (A : Rˣ) {lo hi : Fin 3 → ℝ} (hbox : ∀ i, lo i < hi i)
    {χ ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsOpen D)
    (hχ : ContDiffOn ℝ ∞ χ {p | ∀ i, lo i < p i ∧ p i < hi i}) (hξ : ContDiffOn ℝ ∞ ξ D)
    (hχD : MapsTo χ {p | ∀ i, lo i < p i ∧ p i < hi i} D)
    (hχU : MapsTo χ {p | ∀ i, lo i < p i ∧ p i < hi i} (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hξχ : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 3) | ∀ i, lo i < p i ∧ p i < hi i}, ξ (χ p) = p)
    {K S : FramedLink (𝓡 3) U}
    (hclosed : IsClosed (Subtype.val '' (K : Set U) ∩ χ '' {p | ∀ i, lo i < p i ∧ p i < hi i}))
    (hS : Subtype.val '' (S : Set U) =
      Subtype.val '' (K : Set U) \ χ '' {p | ∀ i, lo i < p i ∧ p i < hi i}) :
    ∃ c : R, mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K =
      c • mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A S := by
  have hB : ∀ q, boxMap lo hi q ∈ {p : EuclideanSpace ℝ (Fin 3) | ∀ i, lo i < p i ∧ p i < hi i} :=
    fun q i => boxMap_mem hbox q i
  have hκs : ContDiff ℝ ∞ fun q => χ (boxMap lo hi q) :=
    contDiffOn_univ.1 (hχ.comp (contDiff_boxMap lo hi).contDiffOn fun q _ => hB q)
  have hκ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
      (fun q => (⟨χ (boxMap lo hi q), hχU (hB q)⟩ : U)) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 hκs.contMDiff
  have hrange : Subtype.val '' range (fun q => (⟨χ (boxMap lo hi q), hχU (hB q)⟩ : U)) =
      χ '' {p | ∀ i, lo i < p i ∧ p i < hi i} := by
    ext x
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨_, hB q, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨boxInv lo hi p, rfl⟩, by
        show χ (boxMap lo hi (boxInv lo hi p)) = χ p
        rw [boxMap_boxInv hbox hp]⟩
  have hmem : ∀ x : U, x ∈ range (fun q => (⟨χ (boxMap lo hi q), hχU (hB q)⟩ : U)) ↔
      (x : EuclideanSpace ℝ (Fin 3)) ∈ χ '' {p | ∀ i, lo i < p i ∧ p i < hi i} := fun x => by
    rw [← hrange]
    exact (Subtype.val_injective.mem_set_image).symm
  refine exists_smul_mk_of_leftInverse U R A hκ (g := fun u => boxInv lo hi (ξ u)) (fun q => ?_)
    (fun q => ?_) ?_ ?_
  · have h1 : ContDiffAt ℝ ∞ ξ (χ (boxMap lo hi q)) :=
      hξ.contDiffAt (hD.mem_nhds (hχD (hB q)))
    have h2 : ContDiffAt ℝ ∞ (boxInv lo hi) (ξ (χ (boxMap lo hi q))) := by
      rw [hξχ _ (hB q)]
      exact contDiffAt_boxInv hbox (hB q)
    have h3 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun x => boxInv lo hi (ξ x)) (χ (boxMap lo hi q)) :=
      ((h2.comp _ h1).differentiableAt (by simp)).mdifferentiableAt
    have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((fun x => boxInv lo hi (ξ x)) ∘ (Subtype.val : U → EuclideanSpace ℝ (Fin 3)))
        (⟨χ (boxMap lo hi q), hχU (hB q)⟩ : U) :=
      MDifferentiableAt.comp (⟨χ (boxMap lo hi q), hχU (hB q)⟩ : U) h3
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    exact h4
  · show boxInv lo hi (ξ (χ (boxMap lo hi q))) = q
    rw [hξχ _ (hB q), boxInv_boxMap hbox]
  · have h : (K : Set U) ∩ range (fun q => (⟨χ (boxMap lo hi q), hχU (hB q)⟩ : U)) =
        Subtype.val ⁻¹' (Subtype.val '' (K : Set U) ∩
          χ '' {p | ∀ i, lo i < p i ∧ p i < hi i}) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, hmem x, Subtype.val_injective.mem_set_image]
    rw [h]
    exact hclosed.preimage continuous_subtype_val
  · ext x
    rw [← Subtype.val_injective.mem_set_image, hS, mem_sdiff, mem_sdiff, hmem x,
      Subtype.val_injective.mem_set_image]

end SkeinModule

end Skein
