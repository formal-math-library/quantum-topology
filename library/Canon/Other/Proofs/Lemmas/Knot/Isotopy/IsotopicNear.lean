import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.SameImage
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Knots that differ near a set

Two knots are isotopic near a set when in every open neighbourhood of the set an ambient isotopy
carries one onto the other and ends as the identity outside the neighbourhood. Such knots have
one type, and a family of knots that stands still off the set joins knots that are isotopic
near it.

## Main definitions

* `Canon.Knot.IsotopicNear`

## Main results

* `Canon.Knot.IsotopicNear.of_family`, `Canon.Knot.IsotopicNear.of_diffeomorph`
* `Canon.Knot.IsotopicNear.type_eq`, `Canon.Knot.IsotopicNear.move`
-/

noncomputable section

open Set Function
open scoped ContDiff Manifold

namespace Canon.Knot

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- In every open neighbourhood of `A` an ambient isotopy, the identity at its end outside the
neighbourhood, carries `K` onto `L` with its direction. -/
def IsotopicNear (A : Set E) (K L : Knot) : Prop :=
  ∀ O, IsOpen O → A ⊆ O → ∃ (ψ : AmbientIsotopy) (g : CircleReparam),
    (∀ x ∉ O, ψ.toFun 1 x = x) ∧ ∀ t, ψ.toFun 1 (K.curve t) = L.curve (g.toFun t)

variable {A B : Set E} {K L M : Knot}

namespace IsotopicNear

theorem type_eq (h : IsotopicNear A K L) : K.type = L.type :=
  let ⟨ψ, g, _, e⟩ := h univ isOpen_univ (subset_univ _)
  type_eq_of_ambientIsotopy ψ g e

theorem of_curve_eq (h : K.curve = L.curve) : IsotopicNear A K L := fun _ _ _ =>
  ⟨.refl, .id, fun _ _ => rfl, fun t => congrFun h t⟩

theorem refl (K : Knot) : IsotopicNear A K K := of_curve_eq rfl

/-- Knots that differ by a reparametrisation are isotopic near every set. -/
theorem of_reparam (g : CircleReparam) (h : ∀ t, K.curve t = L.curve (g.toFun t)) :
    IsotopicNear A K L := fun _ _ _ => ⟨.refl, g, fun _ _ => rfl, h⟩

/-- Knots with one image and, at one common point, one direction. -/
theorem of_range_eq (h : range K.curve = range L.curve) {s₀ t₀ : ℝ}
    (hst : K.curve s₀ = L.curve t₀) (hray : SameRay ℝ (deriv K.curve s₀) (deriv L.curve t₀)) :
    IsotopicNear A K L :=
  let ⟨g, hg⟩ := exists_reparam_eq_of_range_eq h hst hray
  of_reparam g hg

theorem symm (h : IsotopicNear A K L) : IsotopicNear A L K := fun O hO hA =>
  let ⟨ψ, g, hfix, e⟩ := h O hO hA
  ⟨ψ.symm, g.symm,
    fun x hx => by
      show ψ.invFun 1 x = x
      conv_lhs => rw [← hfix x hx]
      exact ψ.left_inv 1 x,
    fun t => by
      show ψ.invFun 1 (L.curve t) = K.curve (g.toOrderIso.symm t)
      conv_lhs => rw [← g.toFun_symm t, ← e]
      exact ψ.left_inv 1 _⟩

theorem trans (h : IsotopicNear A K L) (h' : IsotopicNear A L M) : IsotopicNear A K M :=
  fun O hO hA =>
    let ⟨φ, f, hφ, e⟩ := h O hO hA
    let ⟨ψ, g, hψ, e'⟩ := h' O hO hA
    ⟨φ.trans ψ, f.trans g,
      fun x hx => by
        show ψ.toFun 1 (φ.toFun 1 x) = x
        rw [hφ x hx, hψ x hx],
      fun t => by
        show ψ.toFun 1 (φ.toFun 1 (K.curve t)) = M.curve (g.toFun (f.toFun t))
        rw [e, e']⟩

theorem mono (h : IsotopicNear A K L) (hAB : A ⊆ B) : IsotopicNear B K L :=
  fun O hO hB => h O hO (hAB.trans hB)

/-- Knots carried by the end of an isotopy are isotopic near the carried set. -/
theorem move (h : IsotopicNear A K L) (κ : AmbientIsotopy) {K' L' : Knot}
    (hK : ∀ t, K'.curve t = κ.toFun 1 (K.curve t))
    (hL : ∀ t, L'.curve t = κ.toFun 1 (L.curve t))
    (hB : κ.toFun 1 '' A ⊆ B) : IsotopicNear B K' L' := fun O hO hBO => by
  obtain ⟨ψ, g, hfix, e⟩ := h (κ.toFun 1 ⁻¹' O)
    (hO.preimage (κ.smooth.comp (contDiff_const.prodMk contDiff_id)).continuous)
    (image_subset_iff.1 (hB.trans hBO))
  refine ⟨κ.symm.trans (ψ.trans κ), g, fun x hx => ?_, fun t => ?_⟩
  · show κ.toFun 1 (ψ.toFun 1 (κ.invFun 1 x)) = x
    rw [hfix _ fun hm => hx (κ.right_inv 1 x ▸ hm), κ.right_inv]
  · show κ.toFun 1 (ψ.toFun 1 (κ.invFun 1 (K'.curve t))) = L'.curve (g.toFun t)
    rw [hK, κ.left_inv, e, hL]

/-- An ambient isotopy that ends at the identity off `A` carries a knot to one that is isotopic
to it near `A`. -/
theorem move_self (K : Knot) {κ : AmbientIsotopy} (hκ : ∀ x ∉ A, κ.toFun 1 x = x) :
    IsotopicNear A K (K.move κ) := fun _ _ hA =>
  ⟨κ, .id, fun x hx => hκ x fun hm => hx (hA hm), fun _ => rfl⟩

/-- A smooth family of knots that stands still wherever it is off the closed set `A`. -/
theorem of_family {H : ℝ → ℝ → E} (hH : ContDiff ℝ ∞ (uncurry H)) {a b : ℝ}
    (hfam : ∀ u ∈ uIcc a b, ∃ K' : Knot, K'.curve = H u) (hA : IsClosed A)
    (hstat : ∀ u ∈ uIcc a b, ∀ t, H u t ∉ A → ∀ v, H v t = H u t)
    (hK : K.curve = H a) (hL : L.curve = H b) : IsotopicNear A K L := fun O hO hAO => by
  obtain ⟨ψ, hψ, hfix⟩ := Link.exists_ambientIsotopy_of_family_fixing (n := 1)
    (H := fun _ => H) (fun _ => hH) (a := a) (b := b)
    (fun u hu => by
      obtain ⟨K', hK'⟩ := hfam u hu
      exact ⟨K'.1, (finCongr (K'.2 : K'.1.numComponents = 1)).symm,
        fun i => (K'.curve_apply _).trans hK'⟩)
    hO.isClosed_compl hA.isOpen_compl (compl_subset_compl.2 hAO) fun _ u hu t => hstat u hu t
  exact ⟨ψ, .id, fun x hx => hfix x hx, fun t => by
    rw [hK, hL]
    exact hψ 0 t⟩

/-- A diffeomorphism that preserves orientation and, for each open neighbourhood of `A`, may be
chosen the identity outside it. -/
theorem of_diffeomorph (h : ∀ O, IsOpen O → A ⊆ O → ∃ Φ : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E,
      0 < (fderiv ℝ Φ 0).det ∧ (∀ x ∉ O, Φ x = x) ∧ ∀ t, Φ (K.curve t) = L.curve t) :
    IsotopicNear A K L := fun O hO hAO => by
  obtain ⟨Φ, hdet, hfix, e⟩ := h O hO hAO
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eq_of_det_pos (contMDiff_iff_contDiff.1 Φ.contMDiff)
    (contMDiff_iff_contDiff.1 Φ.symm.contMDiff) Φ.symm_apply_apply Φ.apply_symm_apply hdet
  exact ⟨ψ, .id, fun x hx => by rw [hψ, hfix x hx], fun t => by rw [hψ]; exact e t⟩

end IsotopicNear

end Canon.Knot
