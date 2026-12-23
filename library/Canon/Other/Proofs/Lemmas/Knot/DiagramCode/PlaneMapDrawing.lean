import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Reparam

/-!
# Drawings under affine maps of the plane

An affine map of the plane that keeps the orientation, acting on space with the heights kept,
carries a link to a link drawn by the same code, the strands at the same parameters.

## Main definitions

* `Canon.planeAffinePoint`: the map of space.
* `Canon.Link.planeImage`: the image of a link.
* `Canon.LinkDiagram.Drawing.planeImage`: the drawing on the image.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The map of space over the affine map `x ↦ A x + v` of the plane, keeping heights. -/
def planeAffinePoint (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (v : ℝ × ℝ) (q : E3) : E3 :=
  !₂[(A (q 0, q 1)).1 + v.1, (A (q 0, q 1)).2 + v.2, q 2]

variable {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} {v : ℝ × ℝ} {d : ℝ}

/-- A map that multiplies areas by a positive number is injective. -/
lemma injective_of_planeCross_eq (hd : 0 < d)
    (hA : ∀ x y, Link.planeCross (A x) (A y) = d * Link.planeCross x y) : Function.Injective A := by
  intro x y h
  have hz : A (x - y) = 0 := by rw [map_sub, h, sub_self]
  have h1 := hA (x - y) (-(x - y).2, (x - y).1)
  rw [hz] at h1
  simp [Link.planeCross, hd.ne'] at h1
  have e1 : x.1 - y.1 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
  have e2 : x.2 - y.2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
  exact Prod.ext (sub_eq_zero.1 e1) (sub_eq_zero.1 e2)

/-- The map of space is smooth. -/
lemma contDiff_planeAffinePoint : ContDiff ℝ ∞ (planeAffinePoint A v) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [planeAffinePoint] <;> fun_prop

/-- The map of space is injective. -/
lemma injective_planeAffinePoint (hd : 0 < d)
    (hA : ∀ x y, Link.planeCross (A x) (A y) = d * Link.planeCross x y) :
    Function.Injective (planeAffinePoint A v) := by
  intro p q h
  have h0 := congrArg (fun z : E3 => z 0) h
  have h1 := congrArg (fun z : E3 => z 1) h
  have h2 := congrArg (fun z : E3 => z 2) h
  simp [planeAffinePoint] at h0 h1 h2
  have h01 := injective_of_planeCross_eq hd hA (Prod.ext h0 h1)
  ext k
  fin_cases k
  exacts [congrArg Prod.fst h01, congrArg Prod.snd h01, h2]

/-- The velocity of a mapped curve. -/
lemma deriv_planeAffinePoint {γ : ℝ → E3} (hγ : Differentiable ℝ γ) (t : ℝ) :
    deriv (fun t => planeAffinePoint A v (γ t)) t =
      planeAffinePoint A 0 (deriv γ t) := by
  have hk : ∀ k : Fin 3, HasDerivAt (fun t => γ t k) (deriv γ t k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt
  have hA' := A.hasFDerivAt.comp_hasDerivAt t ((hk 0).prodMk (hk 1))
  refine HasDerivAt.deriv ?_
  have h := ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hA').add_const
    v.1).prodMk ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hA').add_const
      v.2).prodMk (hk 2)))
  let G : ℝ × ℝ × ℝ →L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))])
  have hG : ∀ z, G z = !₂[z.1, z.2.1, z.2.2] := fun z => by
    ext k
    fin_cases k <;> simp [G]
  refine ((G.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [Function.comp_apply, hG]
    rfl
  · rw [hG]
    simp [planeAffinePoint]

namespace Link

variable (L : Link) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (v : ℝ × ℝ) (hd : 0 < d)
  (hA : ∀ x y, Link.planeCross (A x) (A y) = d * Link.planeCross x y)

/-- The image of a link under an orientation-preserving affine map of the plane. -/
def planeImage : Link where
  numComponents := L.numComponents
  curve i t := planeAffinePoint A v (L.curve i t)
  smooth i := contDiff_planeAffinePoint.comp (L.smooth i)
  periodic i t := by simp only [L.periodic i t]
  deriv_ne_zero i t h0 := by
    rw [deriv_planeAffinePoint ((L.smooth i).differentiable (by simp))] at h0
    refine L.deriv_ne_zero i t (injective_planeAffinePoint (v := 0) hd hA (h0.trans ?_))
    ext k
    fin_cases k <;> simp [planeAffinePoint, Prod.mk_zero_zero]
  eq_imp i j s t h := L.eq_imp i j s t (injective_planeAffinePoint hd hA h)

/-- The shadow of the image. -/
lemma shadow_planeImage (i : Fin L.numComponents) (t : ℝ) :
    (L.planeImage A v hd hA).shadow i t = A (L.shadow i t) + v := by
  simp [Link.shadow, planeImage, planeAffinePoint]
  rfl

/-- The velocity of the shadow of the image. -/
lemma deriv_shadow_planeImage (i : Fin L.numComponents) (t : ℝ) :
    deriv ((L.planeImage A v hd hA).shadow i) t = A (deriv (L.shadow i) t) := by
  refine ((L.planeImage A v hd hA).deriv_shadow i t).trans ?_
  rw [L.deriv_shadow i t]
  simp only [planeImage, deriv_planeAffinePoint ((L.smooth i).differentiable (by simp))]
  simp [planeAffinePoint]

/-- The image has the same double points. -/
lemma isDoublePoint_planeImage (p : Fin L.numComponents × ℝ) :
    (L.planeImage A v hd hA).IsDoublePoint p ↔ L.IsDoublePoint p := by
  simp only [IsDoublePoint]
  refine exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => ?_
  erw [shadow_planeImage, shadow_planeImage, add_left_inj,
    (injective_of_planeCross_eq hd hA).eq_iff]

/-- The image is in general position. -/
lemma isGeneric_planeImage (hg : L.IsGeneric) : (L.planeImage A v hd hA).IsGeneric := by
  have hs : ∀ p q : Fin L.numComponents × ℝ,
      (L.planeImage A v hd hA).shadow p.1 p.2 = (L.planeImage A v hd hA).shadow q.1 q.2 ↔
        L.shadow p.1 p.2 = L.shadow q.1 q.2 := fun p q => by
    rw [shadow_planeImage, shadow_planeImage, add_left_inj,
      (injective_of_planeCross_eq hd hA).eq_iff]
  refine ⟨fun i t h => hg.immersed i t ?_,
    fun p q r hp hq hr h₁ h₂ => hg.double p q r hp hq hr ((hs p q).1 h₁) ((hs p r).1 h₂),
    fun p q hp hq hne h => ?_⟩
  · erw [deriv_shadow_planeImage] at h
    exact injective_of_planeCross_eq hd hA (h.trans (map_zero A).symm)
  · have := hg.transverse p q hp hq hne ((hs p q).1 h)
    erw [deriv_shadow_planeImage, deriv_shadow_planeImage]
    show Link.planeCross _ _ ≠ 0
    rw [hA]
    exact mul_ne_zero hd.ne' this

end Link

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link}

/-- The same drawing on the image of the link. -/
def planeImage (W : D.Drawing L) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (v : ℝ × ℝ) (hd : 0 < d)
    (hA : ∀ x y, Link.planeCross (A x) (A y) = d * Link.planeCross x y) :
    D.Drawing (L.planeImage A v hd hA) where
  generic := L.isGeneric_planeImage A v hd hA W.generic
  strand := W.strand
  injective := W.injective
  mem_range p := (W.mem_range p).trans
    (and_congr_right fun _ => (L.isDoublePoint_planeImage A v hd hA p).symm)
  meets c := by
    rw [Link.shadow_planeImage, Link.shadow_planeImage, W.meets c]
  higher c := by
    simpa [Link.planeImage, planeAffinePoint] using W.higher c
  positive c := by
    rw [W.positive c, Link.deriv_shadow_planeImage, Link.deriv_shadow_planeImage, hA,
      mul_pos_iff_of_pos_left hd]
  next c b := by
    obtain ⟨c', b', he, h₁, δ, hδ, hδ₁, hk, hno⟩ := W.next c b
    exact ⟨c', b', he, h₁, δ, hδ, hδ₁, hk, fun u hu h =>
      hno u hu ((L.isDoublePoint_planeImage A v hd hA _).1 h)⟩
  free := W.free
  freeCircle := W.freeCircle

end LinkDiagram.Drawing

end Canon

end
