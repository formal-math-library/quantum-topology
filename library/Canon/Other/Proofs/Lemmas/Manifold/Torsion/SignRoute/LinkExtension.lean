import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CoreExtension

/-!
# Extending combinations of linking values over a core

Let the complement of a subcomplex be that of a link. A combination of the linking values of two
components on segments between barycentres extends over a circle of the subcomplex that is the
axis of a tube holding its star, when the combination vanishes on the meridian of the tube, and
the extension winds round the circle as often as the combination links the longitude.

## Main results

* `Canon.SmoothTriangulation.exists_linkExtension`
-/

noncomputable section

open Set Topology Finset AffineMap
open scoped Manifold unitInterval Real

namespace Canon.SmoothTriangulation

open BasedChainComplex (weighted)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] (T : SmoothTriangulation 3 M)

open Classical in
/-- A combination `g i + k * g j` of linking values that is zero on the meridian `δm` of a tube
about a circle of a subcomplex extends over the circle with the value on the longitude `δl` as
winding. -/
theorem exists_linkExtension [Fintype {s // s ∈ T.complex.faces}]
    {d : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℤ}
    (hsub : ∀ r s, d r s ≠ 0 → r.1 ⊆ s.1)
    (hedge : ∀ (t : {s // s ∈ T.complex.faces}) v w, v < w → t.1 = {v, w} →
      (∀ x : {s // s ∈ T.complex.faces}, x.1 = {w} → d x t = 1) ∧
        ∀ x : {s // s ∈ T.complex.faces}, x.1 = {v} → d x t = -1)
    {C Qb : Finset (Fin T.numVertices)} (hQC : Qb ⊆ C) {L : Link}
    (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) {Φ : C(ℝ × ℂ, M)}
    (hper : ∀ (p : ℝ × ℂ) (k : ℤ), Φ (p.1 + k, p.2) = Φ p) (hopen : IsOpenMap Φ)
    (hinj : ∀ p q, Φ p = Φ q → q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hoffC : ∀ p : ℝ × ℂ, p.2 ≠ 0 → Φ p ∉ T.simplex C)
    (hcore : range (fun t : ℝ => Φ (t, 0)) = T.simplex Qb)
    (hstar : ∀ s : {s // s ∈ T.complex.faces}, (∃ v ∈ s.1, v ∈ Qb) →
      T.simplex s.1 ⊆ range Φ)
    (i j : Fin L.numComponents) {δl δm : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hli : AreDisjointLoops δl (L.curve i)) (hlj : AreDisjointLoops δl (L.curve j))
    (hmi : AreDisjointLoops δm (L.curve i)) (hmj : AreDisjointLoops δm (L.curve j))
    (hδl : ∀ (t : I) (hx : Φ ((t : ℝ), 1) ∈ (T.simplex C)ᶜ),
      (e.symm ⟨_, hx⟩ : SphereThree) = toSphereThree (δl t))
    (hδm : ∀ (t : I) (hx : Φ (0, Complex.exp (2 * π * t * Complex.I)) ∈ (T.simplex C)ᶜ),
      (e.symm ⟨_, hx⟩ : SphereThree) = toSphereThree (δm t))
    {k : ℤ} (hk : Canon.linkingNumber hmi + k * Canon.linkingNumber hmj = 0)
    (g : Fin L.numComponents → {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℝ)
    (hg : ∀ l, ∀ r s : {s // s ∈ T.complex.faces}, r.1 ⊆ s.1 → ¬r.1 ⊆ C →
      ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
        (x : M) = T.homeo ⟨simplexBarycentre s.1, mem_iUnion₂.2 ⟨s.1, s.2,
          (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces s.2).1).1⟩⟩ →
        (y : M) = T.homeo ⟨simplexBarycentre r.1, mem_iUnion₂.2 ⟨r.1, r.2,
          (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces r.2).1).1⟩⟩ →
        (∀ t : I, (γ t : M) ∈ T.simplex s.1) →
          g l r s = (L.linkingCocycle l (Hurewicz.pathSimplex (γ.map e.symm.continuous)) : ℝ)) :
    ∃ (u : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → ℝ)
      (φ E : {s // s ∈ T.complex.faces} → ℝ),
      (∀ t : {s // s ∈ T.complex.faces}, ¬t.1 ⊆ C → E t = 0) ∧
      (∀ x t t' s : {s // s ∈ T.complex.faces}, x.1.card = 1 → x.1 ⊆ Qb → d x t ≠ 0 →
        d t s ≠ 0 → d x t' ≠ 0 → d t' s ≠ 0 → u x t + u t s = u x t' + u t' s) ∧
      (∀ x t s : {s // s ∈ T.complex.faces}, x.1 ⊆ Qb → d x t ≠ 0 → ¬t.1 ⊆ C → d t s ≠ 0 →
        g i t s + (k : ℝ) * g j t s = u t s + (φ s - φ t)) ∧
      (∀ t : {s // s ∈ T.complex.faces}, ¬(t.1.card = 2 ∧ t.1 ⊆ Qb) → E t = 0) ∧
      (∀ (t : {s // s ∈ T.complex.faces}) v w, v < w → t.1 = {v, w} → t.1 ⊆ Qb → ∀ θ : C(I, ℝ),
        (∀ (a : I) (z : geometricRealization T.complex), (z : Fin T.numVertices → ℝ) =
          lineMap (Pi.single v 1 : Fin T.numVertices → ℝ)
            (Pi.single w 1 : Fin T.numVertices → ℝ) (a : ℝ) → Φ (θ a, 0) = T.homeo z) →
          E t = if θ 0 < θ 1 then 1 else -1) ∧
      ∑ x with x.1.card = 1 ∧ x.1 ⊆ Qb, ∑ t : {s // s ∈ T.complex.faces} with t.1.card = 2,
        weighted d u x t * E t =
          ((Canon.linkingNumber hli + k * Canon.linkingNumber hlj : ℤ) : ℝ) := by
  refine exists_coreExtension (face := fun s : {s // s ∈ T.complex.faces} => s.1)
    (P := geometricRealization T.complex) Subtype.val_injective
    (fun s => (T.complex.isRelLowerSet_faces s.2).1)
    (fun s t hts ht => ⟨⟨t, (T.complex.isRelLowerSet_faces s.2).2 hts ht⟩, rfl⟩)
    hsub hedge (biUnion_eq_iUnion _ fun s _ => closedSimplex s)
    ⟨fun y => T.homeo y, T.homeo.continuous⟩
    T.homeo.injective hQC hper hopen hinj hoffC hcore
    (fun s hs y hy => hstar s hs ⟨y, hy, rfl⟩)
    (fun x y γ => ((L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
      k * L.linkingCocycle j (Hurewicz.pathSimplex (γ.map e.symm.continuous)) : ℤ) : ℝ))
    (fun x y z p q => ?_) (fun x y p q hpq => ?_) (fun x y γ hγ => ?_) (fun x y γ hγ => ?_)
    (fun r s => g i r s + (k : ℝ) * g j r s) fun r s _ hrs hr x y γ hγ => ?_
  · have key := fun l => (congrArg (fun r => L.linkingCocycle l (Hurewicz.pathSimplex r))
      (Path.map_trans p q e.symm.continuous)).trans (L.linkingCocycle_trans l _ _)
    refine (congrArg₂ (fun a b : ℤ => ((a + k * b : ℤ) : ℝ)) (key i) (key j)).trans ?_
    push_cast
    ring
  · have hmap : (p.map e.symm.continuous).Homotopic (q.map e.symm.continuous) :=
      hpq.map (e.symm : C(↥(T.simplex C)ᶜ, ↥(L.sphereImage)ᶜ))
    simp only [L.linkingCocycle_homotopic _ hmap]
  · have hp : ∀ t : I, (γ.map e.symm.continuous t : SphereThree) = toSphereThree (δl t) :=
      fun t => (congrArg (fun z => (e.symm z : SphereThree)) (Subtype.ext (hγ t) :
        γ t = ⟨Φ ((t : ℝ), 1), hγ t ▸ (γ t).2⟩)).trans (hδl t _)
    rw [L.linkingCocycle_pathSimplex_eq_linkingNumber i _ hli hp,
      L.linkingCocycle_pathSimplex_eq_linkingNumber j _ hlj hp]
  · have hp : ∀ t : I, (γ.map e.symm.continuous t : SphereThree) = toSphereThree (δm t) :=
      fun t => (congrArg (fun z => (e.symm z : SphereThree)) (Subtype.ext (hγ t) :
        γ t = ⟨Φ (0, Complex.exp (2 * π * t * Complex.I)), hγ t ▸ (γ t).2⟩)).trans (hδm t _)
    rw [L.linkingCocycle_pathSimplex_eq_linkingNumber i _ hmi hp,
      L.linkingCocycle_pathSimplex_eq_linkingNumber j _ hmj hp, hk, Int.cast_zero]
  · have hends : ∀ (t : I), (γ t : M) ∈ T.simplex s.1 := fun t => by
      obtain ⟨z, hz, hzγ⟩ := hγ t
      refine ⟨z, ?_, hzγ.symm⟩
      show (z : Fin T.numVertices → ℝ) ∈ closedSimplex s.1
      rw [hz]
      have hcv : Convex ℝ (closedSimplex s.1) := fun a ha b hb p q hp hq hpq =>
        ⟨convex_stdSimplex ℝ _ ha.1 hb.1 hp hq hpq, fun v hv => by simp [ha.2 v hv, hb.2 v hv]⟩
      exact hcv.lineMap_mem
        (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces s.2).1).1
        (closedSimplex_mono hrs
          (simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces r.2).1).1) t.2
    have hx : ∀ (t : I) (c : Fin T.numVertices → ℝ) (hc : c ∈ geometricRealization T.complex),
        c = lineMap (simplexBarycentre s.1) (simplexBarycentre r.1) (t : ℝ) →
          (γ t : M) = T.homeo ⟨c, hc⟩ := fun t c hc hct => by
      obtain ⟨z, hz, hzγ⟩ := hγ t
      rw [hzγ]
      exact congrArg T.homeo (Subtype.ext (hz.trans hct.symm))
    rw [hg i r s hrs hr x y γ ((congrArg Subtype.val γ.source.symm).trans (hx 0 _ _ (by simp)))
      ((congrArg Subtype.val γ.target.symm).trans (hx 1 _ _ (by simp))) hends,
      hg j r s hrs hr x y γ ((congrArg Subtype.val γ.source.symm).trans (hx 0 _ _ (by simp)))
      ((congrArg Subtype.val γ.target.symm).trans (hx 1 _ _ (by simp))) hends]
    push_cast
    rfl

end Canon.SmoothTriangulation

end
