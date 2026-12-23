/-
Evaluations of coloured framed links are weighted sums over diagrams of the link.
-/
import Canon.Bridge.Proofs.Surgery.TubeRadii
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorFraming
import Canon.Published3.ReshetikhinTuraev.ColouredLink
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Closure
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.PresentationValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Value

/-!
# Evaluations of coloured framed links as weighted sums

The evaluation of a framed link in the 3-sphere whose components carry combinations of simple
objects is read from closed braids.  The proofs read it from diagrams in which every component is
run in the other direction, so a colour becomes the combination of the dual objects.

## Main results

* `Published3.Links.ColouredLink.isColourEvaluation_iff`: the evaluation is the weighted sum of the
  link in the dual colours.
* `Published3.Links.ColouredLink.linkSum_eq_pairSum`: the weighted sum of a link with some
  components in the Kirby colour.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon (SimpleClass SpatialFramedLink RibbonCategory IsFusionCategory)
open Canon.SlicedTangle (NoCoupon)
open Canon.GrothendieckRing (dualClass dualClass_dualClass dualClass_eq_iff)
open HandleCalculus (SpatialModel weightedSum linkSum linkSum_eq pairSum)
open TensorCat (otherTwist otherSimpleClassEquiv)
open scoped Manifold ContDiff

namespace Published3.Links.ColouredLink

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

/-- Running all components of a diagram in the other direction replaces the colours by the dual
ones. -/
private theorem weightedSum_redirect_true {m : ℕ} (W : Fin m → SimpleClass C → k)
    (d : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) :
    weightedSum (fun i s => W i (dualClass k s)) (d.redirect _root_.id fun _ => true) =
      weightedSum W d := by
  let t : SimpleClass C ≃ SimpleClass C :=
    ⟨dualClass k, dualClass k, dualClass_dualClass k, dualClass_dualClass k⟩
  rw [weightedSum, weightedSum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => t) _ _ fun f => congrArg (_ * ·) ?_
  have e : ∀ i, Nonempty ((t (f i)).rep ≅ ((f i).repᘁ : C)) := fun i =>
    ((dualClass_eq_iff k (f i) _).1 rfl).map Iso.symm
  exact congrArg _ (Canon.SlicedTangle.eval_redirect_of_iso _root_.id (fun _ => true)
    (fun i => (e i).some) d)

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {x : Fin m → TensorCat.SimpleClass C → k} {F : k}

/-- The sum over the colourings of a closed braid is the weighted sum of the framed link in the dual
colours. -/
private theorem sum_colouredTrace_eq_linkSum {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {e : Fin m ≃ ReshetikhinTuraev.Component w} [Fintype (TensorCat.SimpleClass C)]
    [Limits.HasBiproduct fun a : TensorCat.SimpleClass C => a.out]
    (h : Braid.IsFramedClosure w L e) :
    ∑ c : Fin m → TensorCat.SimpleClass C, (∏ i, x i (c i)) *
        TensorCat.endScalar k (ReshetikhinTuraev.braidClosureValue.colouredTrace (otherTwist C)
          (fun a : TensorCat.SimpleClass C => a.out) w (c ∘ e.symm)) =
      linkSum (fun i s => x i (otherSimpleClassEquiv (dualClass k s))) L := by
  obtain ⟨L₀, v, hvf, g, hL₀, hg, heg, hnum⟩ := h.exists_isLabelledClosure
  let G : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hvf⟩
  have hG : SpatialModel L G (Equiv.refl (Fin m)) := by
    refine ⟨?_, fun i => (hnum i).symm⟩
    rw [show Knot.Link.ofPeriodOne G.toLink (Equiv.refl (Fin m)) = L₀ from
      Knot.Link.ofPeriodOne_toPeriodOne L₀]
    exact hL₀
  obtain ⟨dg, hdg⟩ := (G.reverseComponents fun _ => true).exists_isNumberedDiagram
  have hdg' : Canon.SlicedTangle.IsNumberedDiagram (F := G) (dg.redirect _root_.id fun _ => true) :=
    HandleCalculus.isNumberedDiagram_congr
      ((G.reverseComponents_reverseComponents (fun _ => true) fun _ => true).trans
        ((congrArg G.reverseComponents (funext fun _ => Bool.xor_self true)).trans
          G.reverseComponents_false))
      HEq.rfl
      (hdg.redirect fun _ => true)
  refine Eq.trans ?_ ((weightedSum_redirect_true
    (fun i s => x i (otherSimpleClassEquiv s)) dg).symm.trans
    (linkSum_eq (fun i s => x i (otherSimpleClassEquiv (dualClass k s))) hG hdg').symm)
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => otherSimpleClassEquiv.symm) _ _ fun f =>
    congrArg (_ * ·) ?_
  rw [HandleCalculus.colouredTrace_eq_eval (otherTwist C) (fun _ => rfl)
    (fun a : TensorCat.SimpleClass C => a.out) w (f ∘ e.symm) hg (fun i => (f i).out)
    (fun p => eqToIso (congrArg (fun i => (f i).out) ((e.symm_apply_apply _).symm.trans
      (congrArg e.symm (heg p))))) dg hdg]
  exact (TensorCat.otherEndScalar_eq k _).symm

/-- **The evaluation of a coloured framed link is its weighted sum in the dual colours.** -/
theorem isColourEvaluation_iff :
    Published3.ReshetikhinTuraev.IsColourEvaluation k (otherTwist C) L x F ↔
      F = linkSum (fun i s => x i (otherSimpleClassEquiv (dualClass k s))) L := by
  classical
  constructor
  · rintro ⟨n, w, e, _, _, h, rfl⟩
    exact sum_colouredTrace_eq_linkSum h
  · rintro rfl
    obtain ⟨n, w, e, h⟩ := HandleCalculus.exists_isFramedClosure L
    have hf : Finite (TensorCat.SimpleClass C) := Finite.of_equiv _ otherSimpleClassEquiv
    let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
    have := Abelian.hasFiniteBiproducts (C := C)
    have : Limits.HasBiproduct fun a : TensorCat.SimpleClass C => a.out := inferInstance
    exact ⟨n, w, Equiv.ofBijective e h.bijective, inferInstance, inferInstance, h,
      (sum_colouredTrace_eq_linkSum (e := Equiv.ofBijective e h.bijective) h).symm⟩

section Join

variable {F K : SpatialFramedLink} (hap : K.IsApart F)
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (F.numComponents + K.numComponents)}

/-- The numbers of the two parts in the other order. -/
private def parts : Fin (F.numComponents + K.numComponents) ≃ Fin (K.join F hap).numComponents :=
  @finAddFlip F.numComponents K.numComponents

private theorem parts_left (i : Fin F.numComponents) :
    parts hap (Fin.castAdd K.numComponents i) = Fin.natAdd K.numComponents i :=
  finAddFlip_apply_castAdd i _

private theorem parts_right (j : Fin K.numComponents) :
    parts hap (Fin.natAdd F.numComponents j) = Fin.castAdd F.numComponents j :=
  finAddFlip_apply_natAdd j _

/-- Two links in space with the components and the framings of the two parts of a link of the
3-sphere are a model of it. -/
private theorem spatialModel_join
    {Ks : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (F.numComponents + K.numComponents)}
    (hiso : L.toLink.IsotopicB Ks.toSphere)
    (hF : ∀ i t, F.curve i ((2 * Real.pi)⁻¹ * t) = Ks (Fin.castAdd _ i) t)
    (hK : ∀ j t, K.curve j ((2 * Real.pi)⁻¹ * t) = Ks (Fin.natAdd _ j) t)
    (hfF : ∀ i, L.framing (Fin.castAdd _ i) = F.framingNumber i)
    (hfK : ∀ j, L.framing (Fin.natAdd _ j) = K.framingNumber j) :
    SpatialModel L (K.join F hap) (parts hap) := by
  refine ⟨?_, fun i => ?_⟩
  · have h : Knot.Link.ofPeriodOne (K.join F hap).toLink (parts hap) = Ks :=
        Knot.Link.ext fun i t => by
      show (K.join F hap).curve (parts hap i) ((2 * Real.pi)⁻¹ * t) = Ks i t
      induction i using Fin.addCases with
      | left i => rw [parts_left, SpatialFramedLink.join_curve_right, hF]
      | right j => rw [parts_right, SpatialFramedLink.join_curve_left, hK]
    rw [h]
    exact hiso
  · induction i using Fin.addCases with
    | left i =>
      rw [parts_left, hfF]
      exact SpatialFramedLink.framingNumber_eq_of_curve_eq
        (fun t => (congrFun (SpatialFramedLink.join_curve_right hap i) t).symm)
        fun t => (congrFun (SpatialFramedLink.join_framing_right hap i) t).symm
    | right j =>
      rw [parts_right, hfK]
      exact SpatialFramedLink.framingNumber_eq_of_curve_eq
        (fun t => (congrFun (SpatialFramedLink.join_curve_left hap j) t).symm)
        fun t => (congrFun (SpatialFramedLink.join_framing_left hap j) t).symm

/-- The weighted sum of a link whose first components have the Kirby colour, read on two links in
space. -/
private theorem linkSum_eq_pairSum_of_spatialModel
    (hL : SpatialModel L (K.join F hap) (parts hap))
    (x : Fin K.numComponents → TensorCat.SimpleClass C → k) :
    linkSum (fun i s => Fin.addCases (motive := fun _ => TensorCat.SimpleClass C → k)
        (fun _ a => TensorCat.ribbonScalarDim k (otherTwist C) a.out) x i
        (otherSimpleClassEquiv (dualClass k s))) L =
      pairSum k F K fun j s => x j (otherSimpleClassEquiv (dualClass k s)) := by
  obtain ⟨d, hd⟩ := (K.join F hap).exists_isNumberedDiagram
  rw [linkSum_eq _ hL hd, HandleCalculus.pairSum_eq_weightedSum _ hap hd]
  refine congrArg (fun W => weightedSum W d) (funext fun i => funext fun s => ?_)
  obtain ⟨i, rfl⟩ := (parts hap).surjective i
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left, parts_left, Fin.append_right]
    exact (TensorCat.qdim_eq_ribbonScalarDim k (TensorCat.isRibbon_otherTwist C) _).symm.trans
      (Canon.qdim_dualClass s)
  | right j =>
    rw [Fin.addCases_right, parts_right, Fin.append_left]

end Join

variable {l : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + l)}
  {Ks : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + l)}

/-- The two parts of a tube in space do not meet. -/
theorem isApart_sublink (S : Knot.Tube Ks) :
    (S.sublink (Fin.natAddEmb m)).toSpatial.IsApart (S.sublink (Fin.castAddEmb l)).toSpatial :=
  fun j i s t e => by
    have h := congrArg Fin.val (Ks.injective (i := Fin.natAdd m j) (j := Fin.castAdd l i) e).1
    have hi : (i : ℕ) < m := i.isLt
    change m + (j : ℕ) = (i : ℕ) at h
    omega

/-- **The weighted sum of a link whose first components have the Kirby colour** is the number of
these components, read on a tube in space, with the others beside them. -/
theorem linkSum_eq_pairSum (S : Knot.Tube Ks) (hiso : L.toLink.IsotopicB Ks.toSphere)
    (hfr : ∀ i, (S.corePair i).linkingNumber 0 1 = L.framing i)
    (x : Fin l → TensorCat.SimpleClass C → k) :
    linkSum (fun i s => Fin.addCases (motive := fun _ => TensorCat.SimpleClass C → k)
        (fun _ a => TensorCat.ribbonScalarDim k (otherTwist C) a.out) x i
        (otherSimpleClassEquiv (dualClass k s))) L =
      pairSum k (S.sublink (Fin.castAddEmb l)).toSpatial (S.sublink (Fin.natAddEmb m)).toSpatial
        fun (j : Fin l) s => x j (otherSimpleClassEquiv (dualClass k s)) := by
  have h2 : ∀ t, 2 * Real.pi * ((2 * Real.pi)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity)
  exact linkSum_eq_pairSum_of_spatialModel (isApart_sublink S) (spatialModel_join
    (isApart_sublink S) (Ks := Ks) hiso (fun i t => congrArg (Ks (Fin.castAdd l i)) (h2 t))
    (fun j t => congrArg (Ks (Fin.natAdd m j)) (h2 t))
    (fun i => (hfr _).symm.trans ((S.sublink (Fin.castAddEmb l)).framingNumber_toSpatial i).symm)
    fun j => (hfr _).symm.trans ((S.sublink (Fin.natAddEmb m)).framingNumber_toSpatial j).symm) x

end Published3.Links.ColouredLink

end
