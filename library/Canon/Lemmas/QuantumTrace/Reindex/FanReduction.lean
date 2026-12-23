/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.CapExtraction
import Canon.Lemmas.QuantumTrace.Reindex.CollarAt
import Canon.Lemmas.QuantumTrace.Reindex.DefectGluing
import Canon.Lemmas.QuantumTrace.Reindex.FanGluing
import Canon.Lemmas.QuantumTrace.Reindex.Links

/-!
# The relabelling defect and a triangle glued to a boundary edge

Let `lam` and `lam'` be two smooth ideal triangulations of an oriented surface `S`, the faces,
sides and edges of the second being those of the first re-indexed.  The relabelling defect
`Skein.IsQuantumTrace.relabelDefect` of a quantum trace at a stated tangle is the difference
between the value of the trace for `lam'` and the relabelled value for `lam`.

Glue a triangle along its side `0` to a boundary edge of `S`, and triangulate the surface `Sp`
so obtained by `lam` resp. `lam'` and the triangle.  A tangle of `S` is continued across the
glued edge by a fan of corner arcs of the triangle, and the State Sum Property expresses the
defect of the continued tangle through the defects of the given tangle with all states on the
glued edge, the coefficients being the values of the trace of the triangle on the fans.  As
these values separate the states, the defect on `S` vanishes as soon as it vanishes on `Sp`.

## Main statements

* `Skein.ChekhovFock.relabel_symm_relabel`: relabelling forth and back is the identity.
* `Skein.IsQuantumTrace.exists_isTangleParam_fan_relabelDefect`: the defect of a tangle
  continued by a fan, as a sum over the states on the glued edge.
* `Skein.IsQuantumTrace.relabelDefect_eq_zero_of_gluing_triangle`: if the defect vanishes at
  the tangles of `Sp` that have an end over each of the two free sides of the triangle, then it
  vanishes at the tangles of `S`, with as many arcs, that have two ends over the glued edge.
-/

open scoped Manifold ContDiff TensorProduct
open Set MulOpposite Function

noncomputable section

universe u v t

namespace Skein

namespace ChekhovFock

variable {R : Type*} [CommRing R] {F F' E E' : Type*} [Fintype F] [Fintype F'] (w : Rˣ)
  (side : F → Fin 3 → E) (side' : F' → Fin 3 → E')

/-- Relabelling through a bijection of the edges and then through its inverse is the
identity. -/
theorem relabel_symm_relabel (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (h : ∀ f k, side' (τ f) (k + r f) = σ (side f k)) (x : ChekhovFock R w side) :
    relabel w side' side σ.symm τ.symm (fun f => -r (τ.symm f)) (relabelSide_symm side side' h)
      (relabel w side side' σ τ r h x) = x := by
  have h'' : ∀ f k, side ((Equiv.refl F) f) (k + (0 : F → Fin 3) f) =
      (σ.trans σ.symm) (side f k) := fun f k => by simp
  rw [relabel_relabel w side side' side σ τ r h σ.symm τ.symm _ _ (Equiv.refl F) 0 h'',
    relabel_congr w side side (Equiv.self_trans_symm σ) (Equiv.refl F) (Equiv.refl F) 0 0 h''
      (fun f k => by simp)]
  exact relabel_refl w side _ _ _ x

end ChekhovFock

namespace IsQuantumTrace

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S T₂ Sp : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T₂] [ChartedSpace (EuclideanHalfSpace 2) T₂]
  [IsManifold (𝓡∂ 2) ∞ T₂] [TopologicalSpace Sp] [ChartedSpace (EuclideanHalfSpace 2) Sp]
  [IsManifold (𝓡∂ 2) ∞ Sp] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₂ : Manifold.Orientation (𝓡∂ 2) T₂} {o' : Manifold.Orientation (𝓡∂ 2) Sp}
  {F F' F₂ F₂' Fp Fp' : Type v} {E E' E₂ E₂' Ep Ep' : Type t}
  [Fintype F] [Fintype F'] [Fintype F₂] [Fintype F₂'] [Fintype Fp] [Fintype Fp']
  [Subsingleton F₂]
  {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
  {tri : IdealTriangulation T₂ F₂ E₂} {tri' : IdealTriangulation T₂ F₂' E₂'}
  {lamp : IdealTriangulation Sp Fp Ep} {lamp' : IdealTriangulation Sp Fp' Ep'}

/-- **The defect of a tangle with a fan glued to it.**  Let `(Sp, lamp)` be glued from
`(S, lam)` and a triangle `(T₂, tri)`, along the side `0` of the triangle, and `(Sp, lamp')`
from `(S, lam')` and `(T₂, tri')` by the same maps, the relabelling defect of `(tri, tri')`
vanishing.  For a tangle of `S` whose ends over the glued edge have pairwise different base
points, the glued tangles of `Surface.IdealTriangulation.Gluing.exists_isTangleParam_fan`
satisfy: the embedding of the second gluing sends the defect of the glued tangle, with the
states `s` at the ends of the fan, to the sum over the states `t` of the glued ends of the
defects of the tangle, tensor the relabelled fan values. -/
theorem exists_isTangleParam_fan_relabelDefect (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (h₂ : tri.IsSmooth (𝓡∂ 2) o₂) (h₂' : tri'.IsSmooth (𝓡∂ 2) o₂)
    (σ₂ : E₂ ≃ E₂') (τ₂ : F₂ ≃ F₂') (r₂ : F₂ → Fin 3)
    (hside₂ : ∀ f k, tri'.side (τ₂ f) (k + r₂ f) = σ₂ (tri.side f k))
    (f₂ : F₂) (hinj : Injective (tri.side f₂))
    (hTri : ∀ L, relabelDefect Tr h₂ h₂' σ₂ τ₂ r₂ hside₂ L = 0)
    (hp : lamp.IsSmooth (𝓡∂ 2) o') (hp' : lamp'.IsSmooth (𝓡∂ 2) o')
    (σp : Ep ≃ Ep') (τp : Fp ≃ Fp') (rp : Fp → Fin 3)
    (hsidep : ∀ f k, lamp'.side (τp f) (k + rp f) = σp (lamp.side f k))
    (G : Gluing lam tri lamp) (G' : Gluing lam' tri' lamp')
    (hm₁ : G'.map₁ = G.map₁) (hm₂ : G'.map₂ = G.map₂)
    (hs₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (ho₁ : o.Preserves o' G.map₁)
    (hs₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂) (ho₂ : o₂.Preserves o' G.map₂)
    (hσ₁ : ∀ a, σp (G.edgeMap₁ a) = G'.edgeMap₁ (σ a))
    (hσ₂ : ∀ a, σp (G.edgeMap₂ a) = G'.edgeMap₂ (σ₂ a))
    (hedge : G.edge₂ = tri.side f₂ 0)
    {n m N : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hpar : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {ends : Fin N → Fin m × Bool} (hi : Injective ends)
    (hr : ∀ q : Fin m × Bool,
      (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet G.edge₁ ↔ q ∈ range ends)
    (hdist : Injective fun i => (a (ends i).1 (endParam (ends i).2, 0)).1) (hN : 0 < N) :
    ∃ (i₀ : Fin N) (ord : List (Fin N)), ord.Perm (List.finRange N) ∧
      ∀ q : ℝ, q ∈ Ioo (0 : ℝ) 1 → ∀ hstar : ℝ,
      ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → Sp × ℝ) (a' : Fin m' → ℝ × ℝ → Sp × ℝ)
        (hpar' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary Sp) c' a')
        (f : Fin m' × Bool → (Fin m × Bool) ⊕ Fin N),
        m' = m ∧ Injective f ∧ (∀ p, Sum.inl p ∈ range f ↔ p ∉ range ends) ∧
        (∀ i, Sum.inr i ∈ range f) ∧
        (∀ e' p, f e' = Sum.inl p → a' e'.1 (endParam e'.2, 0) =
          (G.map₁ (a p.1 (endParam p.2, 0)).1, (a p.1 (endParam p.2, 0)).2)) ∧
        (∀ e', f e' = Sum.inr i₀ → ∃ x, tri.IsSidePoint f₂ 1 q x ∧
          a' e'.1 (endParam e'.2, 0) = (G.map₂ x, hstar)) ∧
        (∀ e' i, f e' = Sum.inr i → i ≠ i₀ →
          (a' e'.1 (endParam e'.2, 0)).1 ∈ lamp.edgeSet (G.edgeMap₂ (tri.side f₂ 2)) ∧
          (a' e'.1 (endParam e'.2, 0)).2 = (a (ends i).1 (endParam (ends i).2, 0)).2) ∧
        ∀ (st : Fin m → Bool → ℤˣ) (s : Fin N → ℤˣ),
          G'.chekhovFockHom w (relabelDefect Tr hp hp' σp τp rp hsidep
              (StatedTangle.ofParam hpar' fun k e =>
                Sum.elim (fun p => st p.1 p.2) s (f (k, e)))) =
            ∑ t : Fin N → ℤˣ,
              relabelDefect Tr h h' σ τ r hside (StatedTangle.ofParam hpar (restate st ends t))
                ⊗ₜ[R] ChekhovFock.relabel w tri.side tri'.side σ₂ τ₂ r₂ hside₂
                  (fanValue (R := R) w tri.side f₂ 0 (fun i => decide (i = i₀)) ord t s) := by
  obtain ⟨i₀, ord, hord, H⟩ := G.exists_isTangleParam_fan h₂ hp hs₁ hs₂ ho₁ ho₂ f₂ hinj hedge
    hpar hi hr hdist hN
  refine ⟨i₀, ord, hord, fun q hq hstar => ?_⟩
  obtain ⟨n', m', c', a', hpar', f, hm, hf, hfl, hfr, he₁, he₂, he₃, Hst⟩ := H q hq hstar
  refine ⟨n', m', c', a', hpar', f, hm, hf, hfl, hfr, he₁, he₂, he₃, fun st s => ?_⟩
  obtain ⟨hK, Φ, hsum, hval⟩ := Hst st s
  have hinv : ∀ {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {F₀ : Type v}
      {E₀ : Type t} [Fintype F₀] {lam₀ : IdealTriangulation S₀ F₀ E₀}
      (h₀ : lam₀.IsSmooth (𝓡∂ 2) o₀) (T T' : StatedSurfaceTangle (𝓡∂ 2) S₀),
      T.IsotopicB T' →
      (Tr S₀ o₀ F₀ E₀ lam₀ h₀ (op (CoarseStatedSkein.mk o₀ R _ T)) :
          ChekhovFock R w lam₀.side) =
        (Tr S₀ o₀ F₀ E₀ lam₀ h₀ (op (CoarseStatedSkein.mk o₀ R _ T')) :
          ChekhovFock R w lam₀.side) := by
    intro S₀ _ _ _ o₀ F₀ E₀ _ lam₀ h₀ T T' hTT'
    have e : CoarseStatedSkein.mk o₀ R (w⁻¹ ^ 2) T = CoarseStatedSkein.mk o₀ R (w⁻¹ ^ 2) T' :=
      TangleSkein.mk_eq_of_isotopicB _ _ _ _ _ hTT'
    rw [e]
  have key := chekhovFockHom_relabelDefect hTr h h' h₂ h₂' hp hp' G G' hm₁ hm₂ hs₁ ho₁ hs₂ ho₂
    σ τ r hside σ₂ τ₂ r₂ hside₂ σp τp rp hsidep hσ₁ hσ₂ _ hK
    (fun t : Fin N → ℤˣ => StatedTangle.ofParam hpar (restate st ends t)) Φ
    (hsum (R := R) _ _ (hinv h) (hinv h₂)) (hsum (R := R) _ _ (hinv h') (hinv h₂'))
    (fun t => hTri (Φ t))
  rw [key]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [← hval hTr t]
  exact relabelDefect_eq_zero_iff.1 (hTri (Φ t))

/-- **The ear reduction.**  Let `(Sp, lamp)` be glued from `(S, lam)` and a triangle
`(T₂, tri)`, along the side `0` of the triangle, and `(Sp, lamp')` from `(S, lam')` and
`(T₂, tri')` by the same maps, the relabelling defect of `(tri, tri')` vanishing.  If the
relabelling defect of `(lamp, lamp')` vanishes at every tangle of `Sp` with `m` arcs which has
an end over each of the two free sides of the triangle, then the relabelling defect of
`(lam, lam')` vanishes at every tangle of `S` with `m` arcs which has two ends over the glued
edge. -/
theorem relabelDefect_eq_zero_of_gluing_triangle (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (σ : E ≃ E') (τ : F ≃ F') (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (h₂ : tri.IsSmooth (𝓡∂ 2) o₂) (h₂' : tri'.IsSmooth (𝓡∂ 2) o₂)
    (σ₂ : E₂ ≃ E₂') (τ₂ : F₂ ≃ F₂') (r₂ : F₂ → Fin 3)
    (hside₂ : ∀ f k, tri'.side (τ₂ f) (k + r₂ f) = σ₂ (tri.side f k))
    (f₂ : F₂) (hinj : Injective (tri.side f₂))
    (hTri : ∀ L, relabelDefect Tr h₂ h₂' σ₂ τ₂ r₂ hside₂ L = 0)
    (hp : lamp.IsSmooth (𝓡∂ 2) o') (hp' : lamp'.IsSmooth (𝓡∂ 2) o')
    (σp : Ep ≃ Ep') (τp : Fp ≃ Fp') (rp : Fp → Fin 3)
    (hsidep : ∀ f k, lamp'.side (τp f) (k + rp f) = σp (lamp.side f k))
    (G : Gluing lam tri lamp) (G' : Gluing lam' tri' lamp')
    (hm₁ : G'.map₁ = G.map₁) (hm₂ : G'.map₂ = G.map₂)
    (hs₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (ho₁ : o.Preserves o' G.map₁)
    (hs₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂) (ho₂ : o₂.Preserves o' G.map₂)
    (hσ₁ : ∀ a, σp (G.edgeMap₁ a) = G'.edgeMap₁ (σ a))
    (hσ₂ : ∀ a, σp (G.edgeMap₂ a) = G'.edgeMap₂ (σ₂ a))
    (hedge : G.edge₂ = tri.side f₂ 0)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hpar : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (st : Fin m → Bool → ℤˣ)
    (hends : ∃ q₁ q₂ : Fin m × Bool, q₁ ≠ q₂ ∧
      (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet G.edge₁ ∧
      (a q₂.1 (endParam q₂.2, 0)).1 ∈ lam.edgeSet G.edge₁)
    (hnext : ∀ {n' : ℕ} {c' : Fin n' → ℝ × ℝ → Sp × ℝ} {a' : Fin m → ℝ × ℝ → Sp × ℝ}
      (hpar' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary Sp) c' a') (st' : Fin m → Bool → ℤˣ),
      (∃ q₁ q₂ : Fin m × Bool,
        (a' q₁.1 (endParam q₁.2, 0)).1 ∈ lamp.edgeSet (G.edgeMap₂ (tri.side f₂ 1)) ∧
        (a' q₂.1 (endParam q₂.2, 0)).1 ∈ lamp.edgeSet (G.edgeMap₂ (tri.side f₂ 2))) →
      relabelDefect Tr hp hp' σp τp rp hsidep (StatedTangle.ofParam hpar' st') = 0) :
    relabelDefect Tr h h' σ τ r hside (StatedTangle.ofParam hpar st) = 0 := by
  classical
  have := lam.t2Space
  obtain ⟨n₀, c₀, a₀, hpar₀, hiso, hedge₀, -, hinj₀⟩ := hpar.exists_isotopicB_injective_ends h
  rw [relabelDefect_eq_of_isotopicB h h' σ τ r hside (hiso st)]
  -- the ends over the glued edge
  set P : Fin m × Bool → Prop := fun p =>
    (a₀ p.1 (endParam p.2, 0)).1 ∈ lam.edgeSet G.edge₁ with hP
  set N : ℕ := Fintype.card {p // P p} with hNdef
  set ends : Fin N → Fin m × Bool := fun i => ((Fintype.equivFin {p // P p}).symm i).1
    with hendsdef
  have hi : Injective ends := Subtype.val_injective.comp (Fintype.equivFin _).symm.injective
  have hr : ∀ q : Fin m × Bool,
      (a₀ q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet G.edge₁ ↔ q ∈ range ends := by
    intro q
    constructor
    · intro hq
      exact ⟨Fintype.equivFin {p // P p} ⟨q, hq⟩, by simp [hendsdef]⟩
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin {p // P p}).symm i).2
  have hdist : Injective fun i => (a₀ (ends i).1 (endParam (ends i).2, 0)).1 := hinj₀.comp hi
  obtain ⟨q₁, q₂, hq, hq₁, hq₂⟩ := hends
  obtain ⟨j₁, hj₁⟩ := (hr q₁).1 ((hedge₀ q₁ _).2 hq₁)
  obtain ⟨j₂, hj₂⟩ := (hr q₂).1 ((hedge₀ q₂ _).2 hq₂)
  have hj : j₁ ≠ j₂ := fun e => hq (by rw [← hj₁, ← hj₂, e])
  have hN : 0 < N := j₁.pos
  obtain ⟨i₀, ord, hord, H⟩ := exists_isTangleParam_fan_relabelDefect hTr h h' σ τ r hside h₂ h₂'
    σ₂ τ₂ r₂ hside₂ f₂ hinj hTri hp hp' σp τp rp hsidep G G' hm₁ hm₂ hs₁ ho₁ hs₂ ho₂ hσ₁ hσ₂
    hedge hpar₀ hi hr hdist hN
  obtain ⟨n', m', c', a', hpar', f, hm, -, -, hfr, -, he₂, he₃, Hst⟩ :=
    H (1 / 2) ⟨by norm_num, by norm_num⟩ 0
  subst hm
  -- an end of the fan other than the end `i₀`
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin N, i₁ ≠ i₀ := by
    by_cases hji : j₁ = i₀
    · exact ⟨j₂, fun e => hj (hji.trans e.symm)⟩
    · exact ⟨j₁, hji⟩
  have hzero : ∀ s : Fin N → ℤˣ, relabelDefect Tr hp hp' σp τp rp hsidep
      (StatedTangle.ofParam hpar' fun k e => Sum.elim (fun p => st p.1 p.2) s (f (k, e))) = 0 := by
    intro s
    refine hnext hpar' _ ?_
    obtain ⟨e₀, he₀⟩ := hfr i₀
    obtain ⟨e₁, he₁⟩ := hfr i₁
    obtain ⟨x, hx, hxe⟩ := he₂ e₀ he₀
    refine ⟨e₀, e₁, ?_, (he₃ e₁ i₁ he₁ hi₁).1⟩
    rw [hxe]
    obtain ⟨y, hy2, -, rfl⟩ := hx
    rw [G.map₂_faceMap, ← G.side_faceMap₂]
    exact lamp.faceMap_mem_edgeSet hy2
  -- the state matrix of the fan is injective
  have hX := eq_zero_of_forall_sum_tmul_fanValue w tri.side f₂ hinj 0
    (fun i => decide (i = i₀)) hord
    (fun t => relabelDefect Tr h h' σ τ r hside (StatedTangle.ofParam hpar₀ (restate st ends t)))
    (fun s => ?_) (fun i => st (ends i).1 (ends i).2)
  · rw [restate_self st hi] at hX
    exact hX
  · have e := Hst st s
    rw [hzero s, map_zero] at e
    have e' := congrArg (TensorProduct.map LinearMap.id
      (ChekhovFock.relabel w tri'.side tri.side σ₂.symm τ₂.symm (fun f => -r₂ (τ₂.symm f))
        (ChekhovFock.relabelSide_symm tri.side tri'.side hside₂)).toLinearMap) e.symm
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      ChekhovFock.relabel_symm_relabel, map_zero] at e'
    exact e'

end IsQuantumTrace

end Skein
