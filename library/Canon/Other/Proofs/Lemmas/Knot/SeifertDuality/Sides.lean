import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Complement
import Canon.Other.Proofs.Lemmas.Topology.FirstHomologyBasePoint

/-!
# Classes pushed to the two sides of a Seifert surface

The homology of a Seifert surface maps to that of its complement by the push-offs along and
against the normal, at any base points.

## Main results

* `Canon.SeifertSurface.eventually_linkingVector_sideClass`: in a basis with linking matrix `S`
  the two maps have the linking numbers `S` and `Sᵀ`.
-/

noncomputable section

open Matrix Filter Set Topology

namespace Canon

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- The complement of a Seifert surface as a path connected space. -/
theorem pathConnectedSpace_compl : PathConnectedSpace ↥F.carrierᶜ :=
  isPathConnected_iff_pathConnectedSpace.1 F.isPathConnected_compl

/-- The inclusion of the complement of the surface in the complement of the link. -/
def toLinkComplement : C(↥F.carrierᶜ, ↥L.complement) :=
  ⟨fun y => ⟨y, fun h => y.2 (F.image_subset h)⟩, continuous_subtype_val.subtype_mk _⟩

/-- A class of the surface pushed by the amount `ε` into the complement, at any base point. -/
def sideClass (ε : ℝ) (h : ∀ p ∈ F.carrier, F.pushOff ε p ∉ F.carrier) (x : F.carrier)
    (y : ↥F.carrierᶜ) :
    AbelianizedFundamentalGroup F.carrier x →+ AbelianizedFundamentalGroup ↥F.carrierᶜ y :=
  (AbelianizedFundamentalGroup.conj (haveI := F.pathConnectedSpace_compl
    PathConnectedSpace.somePath (F.side ε h x) y)).toAddMonoidHom.comp
    (AbelianizedFundamentalGroup.map (F.side ε h) x)

/-- The pushed class may be moved to the base point along any path. -/
theorem sideClass_eq {ε : ℝ} (h : ∀ p ∈ F.carrier, F.pushOff ε p ∉ F.carrier) {x : F.carrier}
    {y : ↥F.carrierᶜ} (a : Path (F.side ε h x) y) (c : AbelianizedFundamentalGroup F.carrier x) :
    F.sideClass ε h x y c =
      AbelianizedFundamentalGroup.conj a (AbelianizedFundamentalGroup.map (F.side ε h) x c) :=
  DFunLike.congr_fun (AbelianizedFundamentalGroup.conj_eq _ a) _

/-- The pushed class does not depend on the base point on the surface. -/
theorem sideClass_conj {ε : ℝ} (h : ∀ p ∈ F.carrier, F.pushOff ε p ∉ F.carrier) {x x' : F.carrier}
    (b : Path x x') (y : ↥F.carrierᶜ) (c : AbelianizedFundamentalGroup F.carrier x) :
    F.sideClass ε h x' y (AbelianizedFundamentalGroup.conj b c) = F.sideClass ε h x y c := by
  have := F.pathConnectedSpace_compl
  set a := PathConnectedSpace.somePath (F.side ε h x') y
  rw [F.sideClass_eq h a, F.sideClass_eq h ((b.map (F.side ε h).continuous).trans a),
    AbelianizedFundamentalGroup.map_conj]
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _
    (Additive.toMul (AbelianizedFundamentalGroup.map (F.side ε h) x c))
  rw [show AbelianizedFundamentalGroup.map (F.side ε h) x c = abelianizedClass g from
      congrArg Additive.ofMul hg.symm,
    AbelianizedFundamentalGroup.conj_homologyClass, AbelianizedFundamentalGroup.conj_homologyClass,
    AbelianizedFundamentalGroup.conj_homologyClass]
  refine congrArg abelianizedClass ?_
  obtain ⟨p, rfl⟩ : ∃ p : Path (F.side ε h x) (F.side ε h x),
      FundamentalGroup.fromPath (.mk p) = g := Quotient.inductionOn g fun p => ⟨p, rfl⟩
  show (Path.Homotopic.Quotient.mk a).symm.trans ((((Path.Homotopic.Quotient.mk
      (b.map (F.side ε h).continuous)).symm.trans ((Path.Homotopic.Quotient.mk p).trans
        (Path.Homotopic.Quotient.mk (b.map (F.side ε h).continuous))))).trans
          (Path.Homotopic.Quotient.mk a)) =
    (Path.Homotopic.Quotient.mk ((b.map (F.side ε h).continuous).trans a)).symm.trans
      ((Path.Homotopic.Quotient.mk p).trans
        (Path.Homotopic.Quotient.mk ((b.map (F.side ε h).continuous).trans a)))
  rw [← Path.Homotopic.Quotient.mk_symm ((b.map (F.side ε h).continuous).trans a), Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]

variable {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ∀ i, ContDiff ℝ 1 (γ i))
  (hp : ∀ i, Function.Periodic (γ i) 1) (hm : ∀ i t, γ i t ∈ F.carrier)

/-- The linking vector of a changed base point is unchanged. -/
theorem linkingVector_conjHom {y z : ↥F.carrierᶜ} (a : Path y z)
    (c : AbelianizedFundamentalGroup ↥F.carrierᶜ y) :
    F.linkingVector hc hp hm z (AbelianizedFundamentalGroup.conj a c) =
      F.linkingVector hc hp hm y c := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul c)
  obtain rfl : abelianizedClass g = c := congrArg Additive.ofMul hg
  exact F.linkingVector_conj hc hp hm a g

/-- For loops `γ i` from one point of the surface with linking matrix `S` and all small `s`, the
class `∑ c i • [γ i]` pushed to the two sides has the linking numbers `S c` and `Sᵀ c`. -/
theorem eventually_linkingVector_sideClass {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : F.HasLinkingMatrix γ S) {x : F.carrier} (h0 : ∀ i, γ i 0 = x) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ (hpos : ∀ p ∈ F.carrier, F.pushOff s p ∉ F.carrier)
      (hneg : ∀ p ∈ F.carrier, F.pushOff (-s) p ∉ F.carrier), ∀ (y : ↥F.carrierᶜ) (c : Fin n → ℤ),
      F.linkingVector hc hp hm y (F.sideClass s hpos x y
          (∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i))) = S *ᵥ c ∧
      F.linkingVector hc hp hm y (F.sideClass (-s) hneg x y
          (∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i))) = Sᵀ *ᵥ c := by
  filter_upwards [F.eventually_linkingVector_side hc hp hm hS h0] with s ⟨hpos, hneg, h⟩
  have := F.pathConnectedSpace_compl
  refine ⟨hpos, hneg, fun y c => ?_⟩
  rw [F.sideClass_eq hpos (PathConnectedSpace.somePath _ y),
    F.sideClass_eq hneg (PathConnectedSpace.somePath _ y), F.linkingVector_conjHom hc hp hm,
    F.linkingVector_conjHom hc hp hm]
  exact h c

end SeifertSurface

end Canon
