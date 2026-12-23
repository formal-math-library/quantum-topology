/-
Annuli in the solid torus are parallel into the boundary.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Parallel.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Parallel.SolidTorusFilling

/-!
# Annuli in the solid torus are parallel into the boundary

Among finitely many disjoint thickened annuli in the solid torus with cores that are not
null-homotopic, one is parallel into the boundary torus by a product that misses the others: the
innermost side is a solid torus in which the core of its annulus goes round once.

Route: the side is recognised as a solid torus from its torus boundary and null meridian.

## Main results

* `Manifold3.SeifertIsotopy.IsAnnulusSide.exists_product`
* `Manifold3.SeifertIsotopy.exists_innermost_product`
* `Manifold3.SeifertIsotopy.exists_isBoundaryParallelRel`
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

open Canon

/-- **A side of an annulus is a product** between the annulus and the part of the boundary torus
in the side, along which the height goes to the second coordinate of given levels. -/
theorem IsAnnulusSide.exists_product {c : C((Circle × I) × ℝ, SolidTorus)} {W : Set SolidTorus}
    {w : ℤ} (h : IsAnnulusSide c W w) (Ψ : Torus ≃ₜ Torus) (μ : Bool → Circle ≃ₜ Circle)
    (hΨμ : ∀ b z, Ψ (h.endPoint b z 0) = (μ b z, if b then Circle.exp Real.pi else 1))
    (hΨW : ∀ x, SolidTorus.boundaryMap x ∈ W ↔ 0 ≤ ((Ψ x).2 : ℂ).im) :
    ∃ f : (Circle × I) × I → SolidTorus, IsEmbedding f ∧ range f = W ∧
      (∀ a, f (a, 0) = c (a, 0)) ∧
      (∀ a t, ‖((f (a, t)).2 : ℂ)‖ = 1 ↔ a.2 = 0 ∨ a.2 = 1 ∨ t = 1) ∧
      ∀ a t, a.2 = 0 ∨ a.2 = 1 ∨ t = 1 → ∃ x : Torus, f (a, t) = SolidTorus.boundaryMap x ∧
        (Ψ x).2 = Circle.exp (Real.pi * upperHeight (a.2, t)) := by
  obtain ⟨D, B, hD, hBi, hBr, hbot, hup, hnull⟩ := h.exists_boundaryParam Ψ μ hΨμ hΨW
  obtain ⟨hW, hWb⟩ := h.isTopologicalManifoldWithBoundary
  have : CompactSpace W := isCompact_iff_compactSpace.1 h.isCompact
  have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.1 h.isPreconnected
  let ι : W → Circle × ℂ := fun y => ((y : SolidTorus).1, ((y : SolidTorus).2 : ℂ))
  have hinc : IsEmbedding fun p : SolidTorus => ((p.1, (p.2 : ℂ)) : Circle × ℂ) :=
    IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hι : IsEmbedding ι := hinc.comp IsEmbedding.subtypeVal
  have hopen : ∀ U : Set W, IsOpen U → U ⊆ (manifoldBoundary 3 W)ᶜ → IsOpen (ι '' U) := by
    intro U hU hUb
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨O, hO, hOV⟩ := hinc.isInducing.isOpen_iff.1 (hV.inter h.isOpen_diff)
    have hball : IsOpen {q : Circle × ℂ | ‖q.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    convert hO.inter hball using 1
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' := fun hc => hUb hy ((hWb y).2 hc)
      have hm : (y : SolidTorus) ∈ V ∩ (W \ range fun a => c (a, 0)) :=
        ⟨hy, y.2, fun ⟨a, ha⟩ => hy' (Or.inl ⟨a, ha.symm⟩)⟩
      refine ⟨hOV.ge hm, ?_⟩
      · exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (y : SolidTorus).2.2)
          fun hn => hy' (Or.inr hn)
    · rintro ⟨hqO, (hq : ‖q.2‖ < 1)⟩
      have hp : ((q.1, ⟨q.2, mem_closedBall_zero_iff.2 hq.le⟩) : SolidTorus) ∈
          V ∩ (W \ range fun a => c (a, 0)) := hOV.le hqO
      exact ⟨⟨_, hp.2.1⟩, hp.1, rfl⟩
  obtain ⟨F, hF⟩ := exists_homeomorph_solidTorus_of_torusBoundary Smoothing.handleStraightens
    hι hW hopen B hBi hBr hnull
  let G : (Circle × I) × I ≃ₜ W := ((Homeomorph.prodAssoc Circle I I).trans
    ((Homeomorph.refl Circle).prodCongr D.symm)).trans F
  have hside : ∀ ζ : Circle, ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1) ∨ (p.2 = 0 ∨ p.2 = 1) →
      ∃ z, D (SolidTorus.boundaryMap (ζ, z)).2 = p ∧ G ((ζ, p.1), p.2) = B (ζ, z) :=
    fun ζ p hp => by
    have hn : ‖(D.symm p : ℂ)‖ = 1 := (hD _).2 (by rwa [D.apply_symm_apply])
    refine ⟨⟨D.symm p, mem_sphere_zero_iff_norm.2 hn⟩, D.apply_symm_apply p, ?_⟩
    rw [← hF]
    rfl
  have hupper : ∀ a t, a.2 = 0 ∨ a.2 = 1 ∨ t = 1 → ∃ x : Torus,
      (G (a, t) : SolidTorus) = SolidTorus.boundaryMap x ∧
        (Ψ x).2 = Circle.exp (Real.pi * upperHeight (a.2, t)) := fun a t hu => by
    obtain ⟨z, hz, hG⟩ := hside a.1 (a.2, t) (by
      rcases hu with e | e | e
      exacts [Or.inl (Or.inl e), Or.inl (Or.inr e), Or.inr (Or.inr e)])
    obtain ⟨x, hx, hx2⟩ := hup a.1 z (by rw [hz]; exact hu)
    exact ⟨x, (congrArg Subtype.val hG :).trans hx, by rw [hx2, hz]⟩
  refine ⟨fun x => G x, IsEmbedding.subtypeVal.comp G.isEmbedding,
    by rw [show (fun x => (G x : SolidTorus)) = Subtype.val ∘ G from rfl, range_comp,
      G.surjective.range_eq, image_univ, Subtype.range_coe], fun a => ?_, fun a t => ⟨fun hn => ?_,
      fun hu => ?_⟩, fun a t hu => ?_⟩
  · obtain ⟨z, hz, hG⟩ := hside a.1 (a.2, 0) (Or.inr (Or.inl rfl))
    show (G ((a.1, a.2), 0) : SolidTorus) = _
    rw [hG, hbot a.1 z (by rw [hz]), hz]
  · have hb : G (a, t) ∈ manifoldBoundary 3 W := (hWb _).2 (Or.inr hn)
    rw [← hBr] at hb
    obtain ⟨⟨ζ, z⟩, hz⟩ := hb
    obtain ⟨-, h2⟩ : a.1 = ζ ∧ D (SolidTorus.boundaryMap (ζ, z)).2 = (a.2, t) := by
      rw [← hF] at hz
      obtain ⟨e1, e2⟩ := Prod.mk.inj (F.injective hz)
      exact ⟨e1.symm, by rw [show (SolidTorus.boundaryMap (ζ, z)).2 = D.symm (a.2, t) from e2,
        D.apply_symm_apply]⟩
    rcases (hD (SolidTorus.boundaryMap (ζ, z)).2).1 (Circle.norm_coe z) with (e | e) | (e | e) <;>
      simp only [h2] at e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · have hc : (G (a, t) : SolidTorus) = c ((ζ, a.2), 0) := by
        rw [← hz, hbot ζ z (by rw [h2]; exact e), h2]
      have hn' : ‖((G (a, t) : SolidTorus).2 : ℂ)‖ = 1 := hn
      rw [hc] at hn'
      rcases (h.norm_band_eq_one_iff _ _ _).1 hn' with e' | e'
      exacts [Or.inl e', Or.inr (Or.inl e')]
    · exact Or.inr (Or.inr e)
  · obtain ⟨x, hx, -⟩ := hupper a t hu
    show ‖((G (a, t) : SolidTorus).2 : ℂ)‖ = 1
    rw [hx]
    exact Circle.norm_coe _
  · exact hupper a t hu

variable {ι : Type*} [Finite ι] [Nonempty ι]

/-- **An innermost product**: one of finitely many disjoint annuli with cores that are not
null-homotopic bounds with the boundary torus a product that is open off the annulus and misses the
others. -/
theorem exists_innermost_product (c : ι → C((Circle × I) × ℝ, SolidTorus))
    (hc : ∀ i, IsOpenEmbedding (c i))
    (hn : ∀ i, ¬ (⟨fun z => c i ((z, 0), 0), by fun_prop⟩ : C(Circle, SolidTorus)).Nullhomotopic)
    (hdisj : ∀ i j, i ≠ j → ∀ a b, c i (a, 0) ≠ c j (b, 0)) :
    ∃ (i : ι) (f : (Circle × I) × I → SolidTorus), IsEmbedding f ∧
      (∀ a, f (a, 0) = c i (a, 0)) ∧
      (∀ a t, ‖((f (a, t)).2 : ℂ)‖ = 1 ↔ a.2 = 0 ∨ a.2 = 1 ∨ t = 1) ∧
      IsOpen (range f \ range fun a => c i (a, 0)) ∧
      ∀ j, j ≠ i → ∀ a x, f x ≠ c j (a, 0) := by
  obtain ⟨i, d, W, w, hd, hside, hoff⟩ := exists_isAnnulusSide c hc hn hdisj
  obtain ⟨Ψ, μ, hΨμ, hΨW⟩ := hside.exists_torusLevels
  obtain ⟨f, hf, hfr, hf0, hfb, -⟩ := hside.exists_product Ψ μ hΨμ hΨW
  exact ⟨i, f, hf, fun a => (hf0 a).trans (hd a), hfb,
    by simpa only [hfr, hd] using hside.isOpen_diff,
    fun j hj a x hx => hoff j hj a (hx ▸ hfr ▸ mem_range_self x)⟩

omit [Finite ι] [Nonempty ι] in
/-- **An annulus with a core that is not null-homotopic is parallel into the boundary** of the
solid torus. -/
theorem exists_isBoundaryParallelRel (c : C((Circle × I) × ℝ, SolidTorus))
    (hc : IsOpenEmbedding c)
    (hn : ¬ (⟨fun z => c ((z, 0), 0), by fun_prop⟩ : C(Circle, SolidTorus)).Nullhomotopic) :
    IsBoundaryParallelRel (range SolidTorus.boundaryMap) (range fun a => c (a, 0)) := by
  obtain ⟨-, f, hf, hf0, hfb, -, -⟩ := exists_innermost_product (fun _ : Unit => c) (fun _ => hc)
    (fun _ => hn) fun i j hij => absurd (Subsingleton.elim i j) hij
  have he : IsEmbedding fun a : Circle × I => c (a, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let e := he.toHomeomorph
  have hbd : ∀ p : SolidTorus, ‖(p.2 : ℂ)‖ = 1 → p ∈ range SolidTorus.boundaryMap := fun p hp =>
    ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩), Prod.ext rfl (Subtype.ext rfl)⟩
  refine ⟨fun x => f (e.symm x.1, x.2), hf.comp (e.symm.isEmbedding.prodMap IsEmbedding.id),
    fun s => (hf0 _).trans (congrArg Subtype.val (e.apply_symm_apply s) :),
    fun s => hbd _ ((hfb _ _).2 (Or.inr (Or.inr rfl))), fun s hs t => hbd _ ?_⟩
  obtain ⟨p, hp⟩ := hs
  have h0 : ‖((f (e.symm s, 0)).2 : ℂ)‖ = 1 := by
    rw [hf0, show c (e.symm s, 0) = s from congrArg Subtype.val (e.apply_symm_apply s), ← hp]
    exact Circle.norm_coe _
  rcases (hfb _ _).1 h0 with e1 | e1 | e1
  exacts [(hfb _ _).2 (Or.inl e1), (hfb _ _).2 (Or.inr (Or.inl e1)), absurd e1 (by simp)]

end Manifold3.SeifertIsotopy

end
