/-
Basic properties of oriented mapping tori of diffeomorphisms.
-/
import Canon.Manifold3.MappingTorus
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Transport

/-!
# Oriented mapping tori: first properties

For a map `q : S × ℝ → M` that presents the oriented manifold `M` as the mapping torus of a
diffeomorphism `f` of the oriented manifold `S` (`Manifold3.IsMappingTorusMap`), and for the
relation `Manifold3.IsMappingTorus` that such a map exists:

* the fibres of `q` are the orbits of `(x, t) ↦ (f x, t + 1)`;
* uniqueness: two presentations differ by an orientation-preserving diffeomorphism of the
  targets, and conversely a presentation followed by such a diffeomorphism is a presentation;
* `f` preserves the orientation of `S`;
* reversing the real line gives a presentation of the mapping torus of the inverse of `f`, with
  the opposite orientation of `M`; reversing the orientations of `S` and `M` changes nothing;
* `M` is compact when `S` is;
* the product `S × Circle` is the mapping torus of the identity of `S`.
-/

open scoped Manifold ContDiff Topology
open Module Real

noncomputable section

namespace Manifold3

/-- Translations of the real line preserve its standard orientation. -/
theorem preservesAt_realLine_add (s t : ℝ) :
    realLine.PreservesAt realLine (fun r : ℝ => r + s) t :=
  Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
    ((hasDerivAt_id t).add_const s) one_pos _

/-- The reflection `t ↦ -t` of the real line reverses its standard orientation. -/
theorem preservesAt_neg_realLine_neg (t : ℝ) :
    realLine.PreservesAt (-realLine) (fun r : ℝ => -r) t :=
  Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg
    (hasDerivAt_neg t) (by norm_num) _

variable {E₂ H₂ E H E' H' : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S] [IsManifold J ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {oS : Manifold.Orientation J S} {f : S ≃ₘ^∞⟮J, J⟯ S} {oM : Manifold.Orientation I M}
  {oM' : Manifold.Orientation I' M'} {q : S × ℝ → M} {q' : S × ℝ → M'}

/-- A map `q : S × ℝ → M` exhibits `M` as the oriented mapping torus of `f` exactly when it
presents the topological mapping torus of `f` (it is a quotient map whose fibres are the orbits
of the integers), is a smooth local diffeomorphism and preserves orientation. -/
theorem isMappingTorusMap_iff :
    IsMappingTorusMap oS f oM q ↔ MappingTorusB.IsPresentation f.toHomeomorph q ∧
      IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ q ∧ (oS.prod realLine).Preserves oM q :=
  and_congr_left' MappingTorusB.isPresentation_iff_exists_homeomorph.symm

namespace IsMappingTorusMap

/-- The map is a quotient map whose fibres are the orbits of the integers. -/
theorem isPresentation (h : IsMappingTorusMap oS f oM q) :
    MappingTorusB.IsPresentation f.toHomeomorph q :=
  (isMappingTorusMap_iff.1 h).1

/-- The map is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph (h : IsMappingTorusMap oS f oM q) :
    IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ q :=
  h.2.1

/-- The map carries the product orientation to the orientation of the target. -/
theorem preserves (h : IsMappingTorusMap oS f oM q) : (oS.prod realLine).Preserves oM q :=
  h.2.2

/-- The map is onto. -/
theorem surjective (h : IsMappingTorusMap oS f oM q) : Function.Surjective q :=
  h.isPresentation.surjective

/-- The map is differentiable. -/
theorem mdifferentiableAt (h : IsMappingTorusMap oS f oM q) (a : S × ℝ) :
    MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) I q a :=
  (h.isLocalDiffeomorph.contMDiff a).mdifferentiableAt (by simp)

/-- Two points have the same image exactly when they lie in one orbit of the integers. -/
theorem apply_eq_iff (h : IsMappingTorusMap oS f oM q) {a b : S × ℝ} :
    q a = q b ↔ ∃ n : ℤ, b = ((f.toHomeomorph ^ n) a.1, a.2 + n) :=
  h.isPresentation.apply_eq_iff.trans (MappingTorusB.sameOrbit_iff _ a b)

/-- The gluing: `(f x, t + 1)` and `(x, t)` have the same image. -/
theorem apply_apply_add_one (h : IsMappingTorusMap oS f oM q) (x : S) (t : ℝ) :
    q (f x, t + 1) = q (x, t) :=
  h.isPresentation.apply_apply_add_one x t

/-- Two presentations of the mapping torus of the same diffeomorphism differ by an
orientation-preserving diffeomorphism of the targets. -/
theorem exists_diffeomorph (h : IsMappingTorusMap oS f oM q)
    (h' : IsMappingTorusMap oS f oM' q') :
    ∃ d : M ≃ₘ^∞⟮I, I'⟯ M', d ∘ q = q' ∧ oM.Preserves oM' d := by
  let d₀ : M ≃ₜ M' := h.isPresentation.homeomorph h'.isPresentation
  have hd₀ : ∀ a, d₀ (q a) = q' a := h.isPresentation.homeomorph_apply h'.isPresentation
  have hd₀' : ∀ a, d₀.symm (q' a) = q a := fun a => by
    rw [Homeomorph.symm_apply_eq, hd₀]
  have hcomp : (d₀ : M → M') ∘ q = q' := funext hd₀
  have hcomp' : (d₀.symm : M' → M) ∘ q' = q := funext hd₀'
  have hs : ContMDiff I I' ∞ d₀ := by
    rw [← h.isLocalDiffeomorph.contMDiff_comp_iff h.surjective, hcomp]
    exact h'.isLocalDiffeomorph.contMDiff
  have hs' : ContMDiff I' I ∞ d₀.symm := by
    rw [← h'.isLocalDiffeomorph.contMDiff_comp_iff h'.surjective, hcomp']
    exact h.isLocalDiffeomorph.contMDiff
  refine ⟨⟨d₀.toEquiv, hs, hs'⟩, hcomp, fun m => ?_⟩
  obtain ⟨a, rfl⟩ := h.surjective m
  have h1 : (oS.prod realLine).PreservesAt oM' ((d₀ : M → M') ∘ q) a := by
    rw [hcomp]
    exact h'.preserves a
  exact Manifold.Orientation.PreservesAt.of_comp_right (h.preserves a) h1
    ((hs (q a)).mdifferentiableAt (by simp)) (h.mdifferentiableAt a)

/-- A presentation followed by an orientation-preserving diffeomorphism is a presentation. -/
theorem comp_diffeomorph (h : IsMappingTorusMap oS f oM q) (d : M ≃ₘ^∞⟮I, I'⟯ M')
    (hd : oM.Preserves oM' d) : IsMappingTorusMap oS f oM' (d ∘ q) := by
  refine isMappingTorusMap_iff.2 ⟨h.isPresentation.homeomorph_comp d.toHomeomorph, fun a => ?_,
    fun a => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (K := I') (P := M') (h.isLocalDiffeomorph a)
      (d.isLocalDiffeomorph (q a))
  · exact Manifold.Orientation.PreservesAt.comp (hd (q a)) (h.preserves a)
      (d.mdifferentiable (by simp) _) (h.mdifferentiableAt a)

/-- A diffeomorphism whose mapping torus has an orientation compatible with the product
orientation of `S × ℝ` preserves the orientation of `S`. -/
theorem preserves_self (h : IsMappingTorusMap oS f oM q) : oS.Preserves oS f := by
  intro x
  have hfd : MDifferentiableAt J J f x := f.mdifferentiable (by simp) x
  have htd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + 1) (0 : ℝ) :=
    ((hasDerivAt_id (0 : ℝ)).add_const 1).differentiableAt.mdifferentiableAt
  have hσd : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ))
      (Prod.map f fun r : ℝ => r + 1) (x, (0 : ℝ)) := hfd.prodMap htd
  have hcomp : q ∘ Prod.map f (fun r : ℝ => r + 1) = q :=
    funext fun a => h.apply_apply_add_one a.1 a.2
  have h1 : (oS.prod realLine).PreservesAt oM (q ∘ Prod.map f fun r : ℝ => r + 1)
      (x, (0 : ℝ)) := by
    rw [hcomp]
    exact h.preserves _
  have h2 : (oS.prod realLine).PreservesAt (oS.prod realLine) (Prod.map f fun r : ℝ => r + 1)
      (x, (0 : ℝ)) :=
    Manifold.Orientation.PreservesAt.of_comp_left (h.preserves _) h1 (h.mdifferentiableAt _) hσd
  exact Manifold.Orientation.PreservesAt.fst_of_prodMap (p := (x, (0 : ℝ))) h2
    (preservesAt_realLine_add 1 0)
    (IsLocalDiffeomorphAt.bijective_mfderiv (f.isLocalDiffeomorph x) (by simp)) hfd htd

/-- Reversing the direction of the real line turns a presentation of the mapping torus of `f`
into a presentation of the mapping torus of the inverse of `f`, with the opposite orientation
of the target. -/
theorem symm (h : IsMappingTorusMap oS f oM q) :
    IsMappingTorusMap oS f.symm (-oM) (fun a => q (a.1, -a.2)) := by
  let ρ : (S × ℝ) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), J.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) :=
    (Diffeomorph.refl J S ∞).prodCongr (ContinuousLinearEquiv.neg ℝ).toDiffeomorph
  have hq : (fun a : S × ℝ => q (a.1, -a.2)) = q ∘ ρ := rfl
  refine isMappingTorusMap_iff.2 ⟨h.isPresentation.inv, ?_, fun a => ?_⟩
  · rw [hq]
    exact fun a => IsLocalDiffeomorphAt.comp (K := I) (P := M) (ρ.isLocalDiffeomorph a)
      (h.isLocalDiffeomorph (ρ a))
  · rw [hq]
    have h1 : (oS.prod realLine).PreservesAt (-(oS.prod realLine)) ρ a := by
      have h2 : (oS.prod realLine).PreservesAt (oS.prod (-realLine))
          (Prod.map (id : S → S) fun r : ℝ => -r) a :=
        Manifold.Orientation.PreservesAt.prodMap (oS.preservesAt_id a.1)
          (preservesAt_neg_realLine_neg a.2) mdifferentiableAt_id
          (hasDerivAt_neg a.2).differentiableAt.mdifferentiableAt
      rw [Manifold.Orientation.prod_neg] at h2
      exact h2
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preserves (ρ a))) h1
      (h.mdifferentiableAt (ρ a)) (ρ.mdifferentiable (by simp) a)

/-- Reversing the orientations of the fibre and of the total space does not change the
presentations of a mapping torus. -/
theorem neg_iff : IsMappingTorusMap (-oS) f (-oM) q ↔ IsMappingTorusMap oS f oM q := by
  unfold IsMappingTorusMap
  rw [Manifold.Orientation.neg_prod, Manifold.Orientation.preserves_neg_neg_iff]

/-- The mapping torus of a diffeomorphism of a compact manifold is compact. -/
theorem compactSpace [CompactSpace S] (h : IsMappingTorusMap oS f oM q) : CompactSpace M :=
  h.isPresentation.compactSpace

end IsMappingTorusMap

namespace IsMappingTorus

/-- Uniqueness: two oriented manifolds that are mapping tori of the same diffeomorphism are
related by an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph (h : IsMappingTorus oS f oM) (h' : IsMappingTorus oS f oM') :
    ∃ d : M ≃ₘ^∞⟮I, I'⟯ M', oM.Preserves oM' d := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  obtain ⟨d, -, hd⟩ := hq.exists_diffeomorph hq'
  exact ⟨d, hd⟩

/-- Being the mapping torus of `f` is invariant under orientation-preserving
diffeomorphisms. -/
theorem of_diffeomorph (h : IsMappingTorus oS f oM) (d : M ≃ₘ^∞⟮I, I'⟯ M')
    (hd : oM.Preserves oM' d) : IsMappingTorus oS f oM' := by
  obtain ⟨q, hq⟩ := h
  exact ⟨d ∘ q, hq.comp_diffeomorph d hd⟩

/-- The oriented manifolds that are mapping tori of `f` are exactly those related to a given
one by an orientation-preserving diffeomorphism. -/
theorem iff_exists_diffeomorph (h : IsMappingTorus oS f oM) :
    IsMappingTorus oS f oM' ↔ ∃ d : M ≃ₘ^∞⟮I, I'⟯ M', oM.Preserves oM' d :=
  ⟨fun h' => h.exists_diffeomorph h', fun ⟨d, hd⟩ => h.of_diffeomorph d hd⟩

/-- Only diffeomorphisms that preserve the orientation of `S` have an oriented mapping
torus. -/
theorem preserves_self (h : IsMappingTorus oS f oM) : oS.Preserves oS f := by
  obtain ⟨q, hq⟩ := h
  exact hq.preserves_self

/-- The mapping torus of a diffeomorphism of a compact manifold is compact. -/
theorem compactSpace [CompactSpace S] (h : IsMappingTorus oS f oM) : CompactSpace M := by
  obtain ⟨q, hq⟩ := h
  exact hq.compactSpace

end IsMappingTorus

/-- The mapping torus of the inverse of `f` is the mapping torus of `f` with the opposite
orientation. -/
theorem isMappingTorus_symm_iff : IsMappingTorus oS f.symm oM ↔ IsMappingTorus oS f (-oM) := by
  constructor
  · rintro ⟨q, hq⟩
    have h := hq.symm
    have hf : f.symm.symm = f := Diffeomorph.ext fun _ => rfl
    rw [hf] at h
    exact ⟨_, h⟩
  · rintro ⟨q, hq⟩
    have h := hq.symm
    rw [Manifold.Orientation.neg_neg] at h
    exact ⟨_, h⟩

/-- Reversing the orientation of the fibre reverses the orientation of the mapping torus. -/
theorem isMappingTorus_neg_iff : IsMappingTorus (-oS) f oM ↔ IsMappingTorus oS f (-oM) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, IsMappingTorusMap.neg_iff.1 ?_⟩
    rw [Manifold.Orientation.neg_neg]
    exact hq
  · rintro ⟨q, hq⟩
    have h := IsMappingTorusMap.neg_iff.2 hq
    rw [Manifold.Orientation.neg_neg] at h
    exact ⟨q, h⟩

/-- For `c > 0` the map `t ↦ exp (i c t)` preserves orientation from the real line with its
standard orientation to the circle, for every orientation of the circle for which
`t ↦ exp (i t)` does. -/
theorem preservesAt_realLine_circleExp_mul {oC : Manifold.Orientation (𝓡 1) Circle}
    (hC : realLine.Preserves oC Circle.exp) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    realLine.PreservesAt oC (fun s : ℝ => Circle.exp (c * s)) t := by
  have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 : realLine.PreservesAt realLine (fun s : ℝ => c * s) t :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos h1 hc _
  exact Manifold.Orientation.PreservesAt.comp (f := fun s : ℝ => c * s) (hC (c * t)) h2
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
    h1.differentiableAt.mdifferentiableAt

/-- The product `S × Circle` is the mapping torus of the identity of `S`, through the map
`(x, t) ↦ (x, exp (2πit))`.  Here the circle carries an orientation for which `t ↦ exp (it)`
preserves orientation: the counterclockwise one. -/
theorem isMappingTorusMap_prod_circle (oS : Manifold.Orientation J S)
    {oC : Manifold.Orientation (𝓡 1) Circle} (hC : realLine.Preserves oC Circle.exp) :
    IsMappingTorusMap oS (Diffeomorph.refl J S ∞) (oS.prod oC)
      (fun a : S × ℝ => (a.1, Circle.exp (2 * π * a.2))) := by
  rw [isMappingTorusMap_iff]
  refine ⟨MappingTorusB.isPresentation_prod_circle S, ?_, fun a => ?_⟩
  · exact (Diffeomorph.refl J S ∞).isLocalDiffeomorph.prodMap
      (Manifold.isLocalDiffeomorph_circleExp_mul (by positivity))
  · have h2π : (0 : ℝ) < 2 * π := by positivity
    exact Manifold.Orientation.PreservesAt.prodMap (f := id)
      (g := fun s : ℝ => Circle.exp (2 * π * s))
      (Manifold.Orientation.preservesAt_id oS a.1)
      (preservesAt_realLine_circleExp_mul hC h2π a.2) mdifferentiableAt_id
      (((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).comp a.2
        ((differentiableAt_id.const_mul (2 * π)).mdifferentiableAt))

end Manifold3
