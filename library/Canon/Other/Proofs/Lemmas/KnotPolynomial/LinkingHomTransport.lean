import Canon.Other.Proofs.Lemmas.Knot.LinkingIsotopy
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Linking homomorphisms under isotopy

An ambient isotopy that carries the components of a link onto those of another carries the
complement onto the complement, and the linking numbers of every loop with the components along.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- The images of a continuously differentiable curve under an ambient isotopy move with
continuous velocity. -/
lemma AmbientIsotopy.continuous_deriv_comp (ψ : AmbientIsotopy)
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ 1 f) :
    Continuous fun p : ℝ × ℝ => deriv (fun t => ψ.toFun p.1 (f t)) p.2 := by
  have h : (fun p : ℝ × ℝ => deriv (fun t => ψ.toFun p.1 (f t)) p.2) =
      fun p => fderiv ℝ (Function.uncurry ψ.toFun) (p.1, f p.2) (0, deriv f p.2) := by
    funext p
    exact ((ψ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (p.1, f t)) p.2 ((hasDerivAt_const p.2 p.1).prodMk
        (hf.differentiable one_ne_zero p.2).hasDerivAt)).deriv
  rw [h]
  exact ((ψ.smooth.continuous_fderiv (by simp)).comp
    (continuous_fst.prodMk (hf.continuous.comp continuous_snd))).clm_apply
      (continuous_const.prodMk ((hf.continuous_deriv le_rfl).comp continuous_snd))

namespace Link

variable {L L' : Link} (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy)
  (g : Fin L.numComponents → CircleReparam)
  (H : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((g i).toFun t))

/-- The homeomorphism of complements given by an isotopy of links. -/
def complementHomeomorph : ↥L.complement ≃ₜ ↥L'.complement where
  toFun x := ⟨ψ.toFun 1 x, fun h => by
    rw [← image_eq_of_isotopy e ψ g H] at h
    obtain ⟨y, hy, hyx⟩ := h
    have := congrArg (ψ.invFun 1) hyx
    rw [ψ.left_inv, ψ.left_inv] at this
    exact x.2 (this ▸ hy)⟩
  invFun y := ⟨ψ.invFun 1 y, fun h => y.2 <| by
    rw [← image_eq_of_isotopy e ψ g H]
    exact ⟨_, h, ψ.right_inv 1 y⟩⟩
  left_inv x := Subtype.ext (ψ.left_inv 1 x)
  right_inv y := Subtype.ext (ψ.right_inv 1 y)
  continuous_toFun := ((ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).continuous.comp
    continuous_subtype_val).subtype_mk _

include e ψ g H in
/-- An isotopy of links carries along the linking numbers of a loop with the components. -/
lemma linkingNumber_isotopy_loop {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (i : Fin L.numComponents) (hγ : AreDisjointLoops γ (L.curve i))
    (hoff : ∀ t, γ t ∉ L.image)
    (hγ' : AreDisjointLoops (fun t => ψ.toFun 1 (γ t)) (L'.curve (e i))) :
    Canon.linkingNumber hγ' = Canon.linkingNumber hγ := by
  have hs : ∀ u, ContDiff ℝ ∞ (ψ.toFun u) := fun u =>
    ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hA : ContDiff ℝ ∞ (Function.uncurry fun u t => ψ.toFun u (L.curve i t)) :=
    ψ.smooth.comp (contDiff_fst.prodMk ((L.smooth i).comp contDiff_snd))
  have hB : ContDiff ℝ ∞
      (Function.uncurry fun u t => L'.curve (e i) (((g i).path u).toFun t)) :=
    (L'.smooth _).comp (g i).contDiff_path
  have hdA : ∀ u, AreDisjointLoops (fun t => ψ.toFun u (γ t))
      fun t => ψ.toFun u (L.curve i t) := fun u =>
    ⟨((hs u).of_le (by simp)).comp hγ.contDiff_left,
      (hA.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      hγ.periodic_left.comp _, (L.periodic i).comp _,
      fun s t he => hγ.apply_ne s t (by simpa [ψ.left_inv] using congrArg (ψ.invFun u) he)⟩
  have hdB : ∀ u, AreDisjointLoops (fun t => ψ.toFun 1 (γ t))
      fun t => L'.curve (e i) (((g i).path u).toFun t) := fun u =>
    ⟨((hs 1).of_le (by simp)).comp hγ.contDiff_left,
      (hB.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      hγ.periodic_left.comp _, periodic_comp_circleReparam (L'.periodic _) _,
      fun s t he => by
        have h : ψ.toFun 1 (γ s) ∈ L'.image := mem_iUnion.2 ⟨e i, _, he.symm⟩
        rw [← image_eq_of_isotopy e ψ g H] at h
        obtain ⟨y, hy, hye⟩ := h
        refine hoff s ?_
        rwa [show γ s = y by simpa [ψ.left_inv] using congrArg (ψ.invFun 1) hye.symm]⟩
  have h1 := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun u t => ψ.toFun u (γ t)) (Δ := fun u t => ψ.toFun u (L.curve i t))
    (ψ.smooth.continuous.comp (continuous_fst.prodMk (hγ.contDiff_left.continuous.comp
      continuous_snd))) (ψ.continuous_deriv_comp hγ.contDiff_left)
    hA.continuous (contDiff_deriv_snd hA).continuous hdA 0 1
  have h2 := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun _ t => ψ.toFun 1 (γ t)) (Δ := fun u t => L'.curve (e i) (((g i).path u).toFun t))
    (((hs 1).continuous.comp hγ.contDiff_left.continuous).comp continuous_snd)
    (((((hs 1).of_le (by simp)).comp hγ.contDiff_left).continuous_deriv le_rfl).comp
      continuous_snd)
    hB.continuous (contDiff_deriv_snd hB).continuous hdB 0 1
  simp only [ψ.map_zero, H] at h1
  simp only [CircleReparam.path, Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero,
    sub_self, one_mul, zero_mul, add_zero, zero_add] at h2
  apply Int.cast_injective (α := ℝ)
  simp only [linkingNumber_cast]
  exact h2.trans h1.symm

/-- An isotopy of links carries the linking homomorphism along. -/
theorem IsLinkingHom.apply_isotopy {x : ↥L.complement}
    {φ : knotGroup L.sphereImage (L.complementMap x) →* Multiplicative (Fin L.numComponents → ℤ)}
    {φ' : knotGroup L'.sphereImage (L'.complementMap (complementHomeomorph e ψ g H x)) →*
      Multiplicative (Fin L'.numComponents → ℤ)}
    (hφ : L.IsLinkingHom x φ) (hφ' : L'.IsLinkingHom (complementHomeomorph e ψ g H x) φ')
    (a : FundamentalGroup ↥L.complement x) (i : Fin L.numComponents) :
    (φ' (FundamentalGroup.map L'.complementMap _
        (FundamentalGroup.map (complementHomeomorph e ψ g H : C(↥L.complement, ↥L'.complement)) x
          a))).toAdd (e i) =
      (φ (FundamentalGroup.map L.complementMap x a)).toAdd i := by
  obtain ⟨γ, hγ, p, hp, hpa⟩ :=
    L.exists_contDiff_loop_class x (FundamentalGroup.map L.complementMap x a)
  obtain rfl := (L.bijective_map_complementMap x).1 hpa
  have hoff : ∀ t, γ t ∉ L.image := fun t h => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
    exact (hγ j).apply_ne t s hs.symm
  have hγ' : ∀ j, AreDisjointLoops (fun t => ψ.toFun 1 (γ t)) (L'.curve j) := fun j =>
    ⟨((ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).comp
        (hγ i).contDiff_left,
      (L'.smooth j).of_le (by simp), (hγ i).periodic_left.comp _, L'.periodic j,
      fun s t he => by
        have h : ψ.toFun 1 (γ s) ∈ L'.image := mem_iUnion.2 ⟨j, t, he.symm⟩
        rw [← image_eq_of_isotopy e ψ g H] at h
        obtain ⟨y, hy, hye⟩ := h
        refine hoff s ?_
        rwa [show γ s = y by simpa [ψ.left_inv] using congrArg (ψ.invFun 1) hye.symm]⟩
  rw [hφ γ hγ p hp i, ← linkingNumber_isotopy_loop e ψ g H i (hγ i) hoff (hγ' (e i))]
  exact hφ' _ hγ' (p.map (complementHomeomorph e ψ g H).continuous)
    (fun t => congrArg (ψ.toFun 1) (hp t)) (e i)

end Link

end Canon
