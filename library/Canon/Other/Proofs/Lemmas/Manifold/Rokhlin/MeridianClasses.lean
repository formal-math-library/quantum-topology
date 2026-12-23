import Canon.Other.Proofs.Lemmas.Manifold.LinkingClass
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TransportedKnot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.LinkingClass
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct

/-!
# Classes modulo two on the complement of a link, by their values on disc circles of tubes

A homomorphism to `ℤ/2` on the first homology of the complement of a link in space is known from
its values on the circles of the discs of a family of tubes, and these values are arbitrary.

## Main results

* `Canon.Link.IsOpenTubeFamily.apply_eq_sum_linkingNumber`
* `Canon.Link.IsOpenTubeFamily.hom_ext_discCircle`
* `Canon.Link.IsOpenTubeFamily.exists_hom_discCircle`
-/

noncomputable section

open Set Function
open scoped Real

namespace Canon.Link.IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The circle of the unit disc at the start of a tube, in the complement of the link. -/
def discCircle (h : L.IsOpenTubeFamily τ) (j : Fin L.numComponents) : C(Circle, ↥L.complement) :=
  ⟨fun z => ⟨τ j (0, (z : ℂ)), h.apply_notMem_image 0 (Circle.coe_ne_zero z)⟩,
    ((h.smooth j).continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

lemma discCircle_exp (h : L.IsOpenTubeFamily τ) (j : Fin L.numComponents) (t : ℝ) :
    ((h.discCircle j (Circle.exp (2 * π * t))).1) = τ j (0, unitPoint t) := rfl

/-- The value of a class modulo two on a smooth loop is the sum of its values on the disc circles
times the linking numbers of the loop. -/
theorem apply_eq_sum_linkingNumber (h : L.IsOpenTubeFamily τ)
    (α : singularHomology 1 ↥L.complement →+ ZMod 2) (c : C(Circle, ↥L.complement))
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ i, AreDisjointLoops γ (L.curve i))
    (hc : ∀ t, (c (Circle.exp (2 * π * t))).1 = γ t) :
    α (closedCurveClass c) =
      ∑ i, α (closedCurveClass (h.discCircle i)) * (Canon.linkingNumber (hγ i) : ZMod 2) := by
  classical
  obtain ⟨k, hk⟩ := L.exists_eq_sum_linkingNumber α
  have hd : ∀ j, α (closedCurveClass (h.discCircle j)) = k j := fun j => by
    rw [closedCurveClass_eq_loopHomologyClass,
      hk _ _ (h.areDisjointLoops_tubeMeridian j) (h.discCircle_exp j), Finset.sum_eq_single j]
    · rw [h.intCast_linkingNumber_tubeMeridian, if_pos rfl, mul_one]
    · intro i _ hij
      rw [h.intCast_linkingNumber_tubeMeridian, if_neg hij, mul_zero]
    · simp
  rw [closedCurveClass_eq_loopHomologyClass, hk c γ hγ hc]
  simp only [hd]

/-- A class modulo two is known from its values on the disc circles. -/
theorem hom_ext_discCircle (h : L.IsOpenTubeFamily τ)
    {α α' : singularHomology 1 ↥L.complement →+ ZMod 2}
    (he : ∀ j, α (closedCurveClass (h.discCircle j)) = α' (closedCurveClass (h.discCircle j))) :
    α = α' := by
  rw [← sub_eq_zero]
  set χ := α - α'
  have hχ : ∀ j, χ (closedCurveClass (h.discCircle j)) = 0 := fun j => by
    rw [AddMonoidHom.sub_apply, he, sub_self]
  have := isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥L.complement)
  let φ : FundamentalGroup ↥L.complement x →* Multiplicative (ZMod 2) :=
    { toFun := fun g => Multiplicative.ofAdd (χ (hurewiczHom x (abelianizedClass g)))
      map_one' := by
        rw [show abelianizedClass (1 : FundamentalGroup ↥L.complement x) = 0 from
          congrArg Additive.ofMul (map_one _), map_zero, map_zero]
        rfl
      map_mul' := fun a b => by
        rw [Hurewicz.abelianizedClass_mul, map_add, map_add]
        rfl }
  obtain ⟨k, hk⟩ := L.exists_eq_prod_zpow_angleHom x φ
  have hk' : ∀ g, (φ g).toAdd = ∑ i, ((L.angleHom (L.complementMap x)
      (FundamentalGroup.map L.complementMap x g)).toAdd i : ZMod 2) * (k i).toAdd := fun g => by
    rw [hk, toAdd_prod]
    simp only [toAdd_zpow, zsmul_eq_mul]
  -- the coefficients are the values on the disc circles
  have hzero : ∀ j, (k j).toAdd = 0 := fun j => by
    let c := h.discCircle j
    let l : Path (c 1) (c 1) := circlePath.map c.continuous
    let a := PathConnectedSpace.somePath x (c 1)
    let g : FundamentalGroup ↥L.complement x :=
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((a.trans l).trans a.symm))
    have hg : (φ g).toAdd = 0 := by
      show χ (hurewiczHom x (abelianizedClass g)) = 0
      rw [hurewiczHom_conj]
      have := hχ j
      rw [closedCurveClass_eq_loopHomologyClass] at this
      exact this
    have hangle : L.angleHom (L.complementMap x) (FundamentalGroup.map L.complementMap x g) =
        L.angleHom (L.complementMap (c 1)) (FundamentalGroup.map L.complementMap (c 1)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) := by
      refine Eq.trans ?_ (angleHom_trans_conj L (a.map L.complementMap.continuous)
        (l.map L.complementMap.continuous))
      refine congrArg _ (congrArg (fun p => FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk p)) ?_)
      show ((a.trans l).trans a.symm).map L.complementMap.continuous = _
      rw [Path.map_trans, Path.map_trans, Path.map_symm]
    have hl := L.isLinkingHom_angleHom (c 1) _ (h.areDisjointLoops_tubeMeridian j) l
      fun t => h.discCircle_exp j t
    rw [hk', hangle, Finset.sum_eq_single j] at hg
    · rwa [hl, h.intCast_linkingNumber_tubeMeridian, if_pos rfl, one_mul] at hg
    · intro i _ hij
      rw [hl, h.intCast_linkingNumber_tubeMeridian, if_neg hij, zero_mul]
    · simp
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨a, rfl⟩ := (EulerSpider.bijective_hurewiczHom (x := x)).2 z
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  show (φ g).toAdd = 0
  simp [hk', hzero]

/-- Values on the disc circles are those of a class modulo two. -/
theorem exists_hom_discCircle (h : L.IsOpenTubeFamily τ) (a : Fin L.numComponents → ZMod 2) :
    ∃ α : singularHomology 1 ↥L.complement →+ ZMod 2,
      ∀ j, α (closedCurveClass (h.discCircle j)) = a j := by
  classical
  choose χ hχ using L.exists_hom_linkingNumber
  refine ⟨∑ i, (AddMonoidHom.mul (a i)).comp ((Int.castAddHom (ZMod 2)).comp ((χ i).comp
    (singularHomologyMap 1 L.complementMap))), fun j => ?_⟩
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_comp, comp_apply,
    closedCurveClass_eq_loopHomologyClass, singularHomologyMap_loopHomologyClass]
  have hi : ∀ i, (Int.castAddHom (ZMod 2)) (χ i (loopHomologyClass
      (L.complementMap.comp (h.discCircle j)))) = if i = j then 1 else 0 := fun i => by
    rw [hχ i _ _ (h.areDisjointLoops_tubeMeridian j i) (h.discCircle_exp j)]
    exact h.intCast_linkingNumber_tubeMeridian j i
  simp only [hi]
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [if_neg hij, map_zero])
    (fun hj => absurd (Finset.mem_univ j) hj), if_pos rfl]
  exact mul_one _

end Canon.Link.IsOpenTubeFamily

end
