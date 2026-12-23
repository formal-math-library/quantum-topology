/-
The inversion in the unit sphere reverses the local orientations of Euclidean space.
-/
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The inversion reverses orientation in local homology

Let `ν` be a locally consistent family of classes `ν_x` of `H_n(ℝⁿ | x; R)`, for instance an
orientation of `ℝⁿ`, `n > 0`, and let `ι x = x / ‖x‖²` be the inversion in the unit sphere.  A
class of the punctured space `ℝⁿ ∖ 0` at `x` which the inclusion carries to `ν_x` is carried by
`ι` to `-ν_(ι x)`.

The proof compares `ι` near `±e₀`, which it fixes, with the reflection in the hyperplane through
that point orthogonal to it: the two maps are joined by a straight homotopy which keeps the other
points of a small ball away from the fixed point.  The reflection reverses `ν`, and the sign is
constant on each of the two half-spaces `0 < ± x₀`, whose union is dense.

## Main results

* `AlgebraicTopology.homologyAlong.map_eq_iff_of_homotopy`: maps joined by a homotopy which keeps
  the other points away from the image of a point carry a class at that point to the same value
  of a family.
* `AlgebraicTopology.IsLocallyConsistent.map_conj_reflect`: the reflections in the hyperplanes
  `x₀ = c` reverse a locally consistent family of `ℝⁿ`.
* `AlgebraicTopology.IsLocallyConsistent.map_inversion`: so does the inversion.
-/

open Set Metric Topology DoubleModels EuclideanGeometry

universe v

namespace AlgebraicTopology

variable {R : Type v} [CommRing R]

section Homotopy

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Let `f` and `g` be injective maps with `f x = g x` which are joined by a homotopy under which
no other point ever goes to `f x`.  They carry a class at `x` to the value of a family at the
image point simultaneously. -/
theorem homologyAlong.map_eq_iff_of_homotopy {i : ℕ}
    (ν : ∀ y : Y, homologyAlong R ({y} : Set Y) i) (f g : X → Y) (hf : Continuous f)
    (hfi : Function.Injective f) (hg : Continuous g) (hgi : Function.Injective g) {x : X}
    (hfg : f x = g x) (H : C(X × unitInterval, Y)) (h0 : ∀ p, H (p, 0) = f p)
    (h1 : ∀ p, H (p, 1) = g p) (hH : ∀ p, p ≠ x → ∀ t, H (p, t) ≠ f x)
    (α : homologyAlong R ({x} : Set X) i) :
    (homologyAlong.map R f hf hfi x i).hom α = ν (f x) ↔
      (homologyAlong.map R g hg hgi x i).hom α = ν (g x) := by
  have key : ∀ (y y' : Y) (_ : y = y') (hy : MapsTo (⟨f, hf⟩ : C(X, Y)) ({x} : Set X)ᶜ {y}ᶜ)
      (hy' : MapsTo (⟨g, hg⟩ : C(X, Y)) ({x} : Set X)ᶜ {y'}ᶜ)
      (_ : ∀ p ∈ ({x} : Set X)ᶜ, ∀ t, H (p, t) ∈ ({y} : Set Y)ᶜ),
      (relativeHomology.map R (⟨f, hf⟩ : C(X, Y)) (subset_univ ({x} : Set X)ᶜ)
          (subset_univ ({y} : Set Y)ᶜ) (mapsTo_univ _ _) hy i).hom α = ν y ↔
        (relativeHomology.map R (⟨g, hg⟩ : C(X, Y)) (subset_univ ({x} : Set X)ᶜ)
          (subset_univ ({y'} : Set Y)ᶜ) (mapsTo_univ _ _) hy' i).hom α = ν y' := by
    rintro y y' rfl hy hy' hH'
    rw [relativeHomology.map_eq_of_homotopy R hy hy' H h0 h1 hH' i]
  exact key _ _ hfg _ _ fun p hp t => hH p hp t

end Homotopy

variable {n : ℕ} [NeZero n]
  {ν : ∀ x : EuclideanSpace ℝ (Fin n), homologyAlong R ({x} : Set (EuclideanSpace ℝ (Fin n))) n}

/-- The reflection in the hyperplane through `a` parallel to `x₀ = 0`, conjugate to the
reflection by the translation by `a`, reverses every locally consistent family of `ℝⁿ`. -/
theorem IsLocallyConsistent.map_conj_reflect (hν : IsLocallyConsistent R n ν)
    (a : EuclideanSpace ℝ (Fin n)) (hc : Continuous fun x => a + reflect n (-a + x))
    (hi : Function.Injective fun x => a + reflect n (-a + x)) (x : EuclideanSpace ℝ (Fin n)) :
    (homologyAlong.map R _ hc hi x n).hom (ν x) = -ν (a + reflect n (-a + x)) := by
  set T : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := Homeomorph.addLeft a with hT
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_map_eq (R := R) T T.isOpenEmbedding ν
  have hμc : IsLocallyConsistent R n μ := hν.of_map_eq T T.isOpenEmbedding hμ
  obtain ⟨w, rfl⟩ := T.surjective x
  have hr := hμc.map_reflect w
  have e : ((fun x => a + reflect n (-a + x)) ∘ T : EuclideanSpace ℝ (Fin n) → _) =
      T ∘ reflect n := by
    funext y
    simp [hT]
  have h1 := congrArg (homologyAlong.map R T T.continuous T.injective (reflect n w) n).hom hr
  rw [map_neg, hμ (reflect n w), homologyAlong.map_map] at h1
  rw [← hμ w, homologyAlong.map_map R T T.continuous T.injective _ hc hi w n (μ w)]
  have key : ∀ (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (_ : f = g)
      (hf : Continuous f) (hfi : Function.Injective f) (hg : Continuous g)
      (hgi : Function.Injective g),
      (homologyAlong.map R g hg hgi w n).hom (μ w) = -ν (g w) →
        (homologyAlong.map R f hf hfi w n).hom (μ w) = -ν (f w) := by
    rintro f g rfl _ _ _ _ h
    exact h
  exact key _ _ e _ _ _ _ h1

/-- The derivative at `u = ± e₀` of the inversion in the unit sphere is the reflection in the
hyperplane `x₀ = 0`, which is the reflection in the hyperplane orthogonal to `u`. -/
theorem hasFDerivAt_inversion_axis {s : ℝ} (hs : |s| = 1) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u = EuclideanSpace.single 0 s) :
    (∀ v, reflect n v = (ℝ ∙ u)ᗮ.reflection v) ∧
      HasFDerivAt (inversion (0 : EuclideanSpace ℝ (Fin n)) 1)
        ((ℝ ∙ u)ᗮ.reflection : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u := by
  have hun : ‖u‖ = 1 := by rw [hu, PiLp.norm_single, Real.norm_eq_abs, hs]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hun
    exact zero_ne_one hun
  refine ⟨fun v => ?_, ?_⟩
  · rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hun]
    have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    ext i
    by_cases hi : i = 0
    · subst hi
      simp [hu, EuclideanSpace.inner_single_left, reflect_apply_zero]
      linear_combination (2 * v 0) * hss
    · simp [hu, EuclideanSpace.inner_single_left, reflect_apply_of_ne n v hi, hi]
  · have h := hasFDerivAt_inversion (R := 1) hu0 (c := (0 : EuclideanSpace ℝ (Fin n)))
    rw [dist_zero_right, hun, sub_zero] at h
    simpa using h

/-- The inversion in the unit sphere, on an open set `V` missing the centre, near the point
`u = ± e₀` of the sphere: it carries the class of `V` over `ν_u` to `-ν_u`. -/
theorem IsLocallyConsistent.map_inversion_axis (hν : IsLocallyConsistent R n ν) {s : ℝ}
    (hs : |s| = 1) {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (b : V)
    (hb : b.1 = EuclideanSpace.single 0 s)
    (hc : Continuous fun v : V => inversion (0 : EuclideanSpace ℝ (Fin n)) 1 v.1)
    (hi : Function.Injective fun v : V => inversion (0 : EuclideanSpace ℝ (Fin n)) 1 v.1)
    (α : homologyAlong R ({b} : Set V) n)
    (hα : (homologyAlong.map R (Subtype.val : V → EuclideanSpace ℝ (Fin n)) continuous_subtype_val
      Subtype.val_injective b n).hom α = ν b.1) :
    (homologyAlong.map R _ hc hi b n).hom α = -ν (inversion 0 1 b.1) := by
  obtain ⟨u, hmem⟩ := b
  change u = _ at hb
  change _ = -ν (inversion 0 1 u)
  rename' hb => hu
  have hun : ‖u‖ = 1 := by rw [hu, PiLp.norm_single, Real.norm_eq_abs, hs]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hun
    exact zero_ne_one hun
  have hιu : inversion (0 : EuclideanSpace ℝ (Fin n)) 1 u = u :=
    inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 hun)
  obtain ⟨hL, hd⟩ := hasFDerivAt_inversion_axis hs hu
  obtain ⟨ε₁, hε₁, hd₁⟩ := Metric.eventually_nhds_iff.1
    (hd.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨ε₂, hε₂, hV₂⟩ := Metric.isOpen_iff.1 hV u hmem
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  obtain ⟨r, hr⟩ : ∃ r, r = min ε₁ ε₂ := ⟨_, rfl⟩
  let B : Set V := Subtype.val ⁻¹' ball u r
  have hB : IsOpen B := isOpen_ball.preimage continuous_subtype_val
  have hbB : (⟨u, hmem⟩ : V) ∈ B := mem_preimage.2 (mem_ball_self (hr ▸ hε))
  let b : B := ⟨⟨u, hmem⟩, hbB⟩
  obtain ⟨β, rfl⟩ := (homologyAlong.bijective_map R (Subtype.val : B → V)
    hB.isOpenEmbedding_subtypeVal b n).2 α
  replace hα := (homologyAlong.map_map R (Subtype.val : B → V) continuous_subtype_val
    Subtype.val_injective (Subtype.val : V → EuclideanSpace ℝ (Fin n)) continuous_subtype_val
    Subtype.val_injective b n β).symm.trans hα
  refine (homologyAlong.map_map R (Subtype.val : B → V) continuous_subtype_val
    Subtype.val_injective _ hc hi b n β).trans ?_
  -- the reflection in the hyperplane through `u`
  let a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => u + reflect n (-u + x)
  have hac : Continuous a :=
    continuous_const.add ((continuous_reflect n).comp (continuous_const.add continuous_id))
  have hai : Function.Injective a := fun x y h =>
    add_left_cancel (reflect_injective n (add_left_cancel h))
  have hau : a u = u := by
    have : reflect n (0 : EuclideanSpace ℝ (Fin n)) = 0 := by rw [hL, map_zero]
    simp [a, this]
  let p : B → EuclideanSpace ℝ (Fin n) := fun q => q.1.1
  have hp : Continuous p := continuous_subtype_val.comp continuous_subtype_val
  have hpi : Function.Injective p := Subtype.val_injective.comp Subtype.val_injective
  have hap : (homologyAlong.map R (a ∘ p) (hac.comp hp) (hai.comp hpi) b n).hom β = -ν (a u) := by
    rw [← homologyAlong.map_map R p hp hpi a hac hai]
    exact (congrArg _ hα).trans (hν.map_conj_reflect u hac hai u)
  let H : C(B × unitInterval, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun q => (1 - (q.2 : ℝ)) • inversion 0 1 (p q.1) + (q.2 : ℝ) • a (p q.1),
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        ((hc.comp continuous_subtype_val).comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).smul ((hac.comp hp).comp continuous_fst))⟩
  obtain ⟨f, hf⟩ : ∃ f : B → EuclideanSpace ℝ (Fin n),
      f = (fun v : V => inversion (0 : EuclideanSpace ℝ (Fin n)) 1 v.1) ∘ Subtype.val := ⟨_, rfl⟩
  have hfb : f b = u := by rw [hf]; exact hιu
  have hfp : ∀ q, f q = inversion 0 1 (p q) := fun q => by rw [hf]; rfl
  have hfc : Continuous f := hf ▸ hc.comp continuous_subtype_val
  have hfi : Function.Injective f := hf ▸ hi.comp Subtype.val_injective
  have hab : (a ∘ p) b = u := hau
  have h0 : ∀ q, H (q, 0) = f q := fun q => by rw [hfp]; simp [H]
  have h1 : ∀ q, H (q, 1) = (a ∘ p) q := fun q => by simp [H]
  suffices hH : ∀ q, q ≠ b → ∀ t, H (q, t) ≠ f b by
    have h := (homologyAlong.map_eq_iff_of_homotopy (fun y => -ν y) f (a ∘ p) hfc hfi
      (hac.comp hp) (hai.comp hpi) (hfb.trans hab.symm) H h0 h1 hH β).2 hap
    subst hf
    exact h
  intro q hq t hHq
  rw [hfb] at hHq
  have hqu : p q ≠ u := fun h => hq (hpi h)
  have hlt : dist (p q) u < ε₁ := lt_of_lt_of_le (mem_ball.1 (mem_preimage.1 q.2)) (hr ▸ min_le_left _ _)
  have hrem := hd₁ hlt
  rw [hιu] at hrem
  set L := ((ℝ ∙ u)ᗮ.reflection :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) with hLdef
  have hnorm : ‖L (p q - u)‖ = ‖p q - u‖ :=
    ((ℝ ∙ u)ᗮ.reflection).norm_map (p q - u)
  have haq : a (p q) = u + L (p q - u) := by
    simp only [a, hL, neg_add_eq_sub]
    rfl
  have hzero : L (p q - u) + (1 - (t : ℝ)) • (inversion 0 1 (p q) - u - L (p q - u)) = 0 := by
    have h : (1 - (t : ℝ)) • inversion 0 1 (p q) + (t : ℝ) • a (p q) = u := hHq
    rw [haq] at h
    rw [← sub_eq_zero] at h
    refine Eq.trans ?_ h
    module
  have h1 : ‖L (p q - u)‖ ≤ ‖inversion 0 1 (p q) - u - L (p q - u)‖ := by
    have h := congrArg norm (eq_neg_of_add_eq_zero_left hzero)
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)] at h
    exact h.trans_le
      ((mul_le_mul_of_nonneg_right (sub_le_self 1 t.2.1) (norm_nonneg _)).trans (one_mul _).le)
  rw [hnorm] at h1
  have h2 : 0 < ‖p q - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hqu)
  linarith

/-- **The inversion reverses local orientations.**  A class of the punctured space `ℝⁿ ∖ 0` at
`x` which the inclusion carries to the value at `x` of a locally consistent family `ν` of `ℝⁿ` is
carried by the inversion in the unit sphere to the negative of the value at `ι x`. -/
theorem IsLocallyConsistent.map_inversion (hν : IsLocallyConsistent R n ν)
    (hc : Continuous fun v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) =>
      inversion (0 : EuclideanSpace ℝ (Fin n)) 1 v.1)
    (hi : Function.Injective fun v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) =>
      inversion (0 : EuclideanSpace ℝ (Fin n)) 1 v.1)
    (v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) (α : homologyAlong R ({v} : Set _) n)
    (hα : (homologyAlong.map R Subtype.val continuous_subtype_val Subtype.val_injective v n).hom α =
      ν v.1) :
    (homologyAlong.map R _ hc hi v n).hom α = -ν (inversion 0 1 v.1) := by
  let W : Set (EuclideanSpace ℝ (Fin n)) := {0}ᶜ
  let f : W → (EuclideanSpace ℝ (Fin n)) := fun w => inversion (0 : (EuclideanSpace ℝ (Fin n))) 1 w.1
  have hW : IsOpen W := isOpen_compl_singleton
  have hval : IsOpenEmbedding (Subtype.val : W → (EuclideanSpace ℝ (Fin n))) := hW.isOpenEmbedding_subtypeVal
  have hfW : ∀ w : W, f w ∈ W := fun w h =>
    w.2 ((inversion_eq_center' (R := 1)).1 h |>.resolve_right one_ne_zero)
  let σ : W ≃ₜ W :=
    { toFun := fun w => ⟨f w, hfW w⟩
      invFun := fun w => ⟨f w, hfW w⟩
      left_inv := fun w => Subtype.ext (inversion_inversion 0 one_ne_zero w.1)
      right_inv := fun w => Subtype.ext (inversion_inversion 0 one_ne_zero w.1)
      continuous_toFun := hc.subtype_mk _
      continuous_invFun := hc.subtype_mk _ }
  have hf : IsOpenEmbedding f := hval.comp σ.isOpenEmbedding
  obtain ⟨κ, hκ⟩ := homologyAlong.exists_map_eq (R := R) (Subtype.val : W → (EuclideanSpace ℝ (Fin n))) hval ν
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_map_eq (R := R) f hf fun y => -ν y
  have hκc : IsLocallyConsistent R n κ := hν.of_map_eq _ hval hκ
  have hμc : IsLocallyConsistent R n μ := hν.neg.of_map_eq f hf hμ
  suffices h : ∀ w : W, κ w = μ w by
    rw [show α = κ v from (homologyAlong.bijective_map R _ hval v n).1 (hα.trans (hκ v).symm), h v]
    exact hμ v
  have hchart : ∀ w : W, ∃ e : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin n)), w ∈ e.source := fun w => by
    have : Nonempty W := ⟨w⟩
    exact ⟨hval.toOpenPartialHomeomorph _, mem_univ w⟩
  -- on the two half-spaces
  have hhalf : ∀ s : ℝ, |s| = 1 → ∀ w : W, 0 < s * w.1 0 → κ w = μ w := by
    intro s hs w hw
    set V : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < s * y 0} with hVdef
    have hV : IsOpen V :=
      isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
    have hVW : ∀ y ∈ V, y ∈ W := fun y hy h => by
      rw [show y = 0 from h] at hy
      simp [hVdef] at hy
    let j : V → W := fun y => ⟨y.1, hVW y.1 y.2⟩
    have hj : IsOpenEmbedding j := by
      refine IsOpenEmbedding.of_comp j hval ?_
      exact hV.isOpenEmbedding_subtypeVal
    have hVconv : Convex ℝ V :=
      convex_halfSpace_gt (f := fun y : (EuclideanSpace ℝ (Fin n)) => s * y 0)
        ⟨fun y z => by simp [mul_add], fun c y => by simp [mul_left_comm]⟩ 0
    have : PreconnectedSpace V := Subtype.preconnectedSpace hVconv.isPreconnected
    obtain ⟨κ', hκ'⟩ := homologyAlong.exists_map_eq (R := R) j hj κ
    obtain ⟨μ', hμ'⟩ := homologyAlong.exists_map_eq (R := R) j hj μ
    have hchart' : ∀ y : V, ∃ e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin n)), y ∈ e.source := fun y => by
      have : Nonempty V := ⟨y⟩
      exact ⟨hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, mem_univ y⟩
    have hu : EuclideanSpace.single 0 s ∈ V := by
      change 0 < s * (EuclideanSpace.single (0 : Fin n) s : (EuclideanSpace ℝ (Fin n))) 0
      rw [PiLp.single_apply, if_pos rfl, ← abs_mul_abs_self s, hs]
      norm_num
    have hpt : κ' ⟨_, hu⟩ = μ' ⟨_, hu⟩ := by
      apply (homologyAlong.bijective_map R (f ∘ j) (hf.comp hj) ⟨_, hu⟩ n).1
      rw [← homologyAlong.map_map R j hj.continuous hj.injective f hf.continuous hf.injective _ n
        (μ' _), hμ', hμ]
      refine IsLocallyConsistent.map_inversion_axis hν hs hV ⟨_, hu⟩ rfl _ _ (κ' ⟨_, hu⟩) ?_
      have h := congrArg (homologyAlong.map R Subtype.val continuous_subtype_val
        Subtype.val_injective (j ⟨_, hu⟩) n).hom (hκ' ⟨_, hu⟩)
      rw [hκ, homologyAlong.map_map] at h
      exact h
    have hall := IsLocallyConsistent.eq_of_eq hchart' (hκc.of_map_eq j hj hκ')
      (hμc.of_map_eq j hj hμ') hpt ⟨w.1, hw⟩
    have h := congrArg (homologyAlong.map R j hj.continuous hj.injective (⟨w.1, hw⟩ : V) n).hom hall
    rwa [hκ', hμ'] at h
  have hD : Dense {w : W | w.1 0 ≠ 0} := by
    refine (Dense.preimage ?_ hval.isOpenMap : Dense (Subtype.val ⁻¹' {y : (EuclideanSpace ℝ (Fin n)) | y 0 ≠ 0}))
    exact (dense_compl_singleton (0 : ℝ)).preimage
      ((ContinuousLinearMap.isOpenMap (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) 0))
        fun r => ⟨EuclideanSpace.single 0 r, by simp⟩)
  refine fun w => IsLocallyConsistent.eq_of_eqOn_dense hchart hκc hμc hD (fun y hy => ?_) w
  rcases lt_or_gt_of_ne hy with h | h
  · exact hhalf (-1) (by norm_num) y (by linarith)
  · exact hhalf 1 (by norm_num) y (by linarith)

end AlgebraicTopology
