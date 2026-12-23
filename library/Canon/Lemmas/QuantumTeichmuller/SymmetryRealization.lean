/-
Every symmetry of the Farey set of a triangulated surface is induced by a homeomorphism of the
surface.
-/
import Canon.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.LiftRigid

/-!
# Symmetries of the Farey set are induced by homeomorphisms of the surface

A symmetry of the Farey set of a surface `S` is a bijection `φ` of the cusps of the universal
cover `p : E → S` which preserves the cyclic order and normalises the action of the fundamental
group `G` (`FareySet.orderNormalizer`).  This file shows that, when the surface carries an ideal
triangulation `T`, every symmetry comes from the surface: there are a homeomorphism `Φ` of `S`
and a homeomorphism `Φ'` of `E` over it which carries the cusp `c` to the cusp `φ c` and
conjugates the deck transformations as `φ` does, and `Φ` maps the edges and the faces of the
triangulation of `S` under `T` onto those of the triangulation under `φ • T`.

The proof compares two ways in which the universal cover carries the labelled pairs of `T`: as
they stand, and through `φ • T` after the cusps are renamed by `φ` and the group acts on `E`
through the automorphism that `φ` induces.

## Main statements

* `FareySet.IdealTriangulation.exists_homeomorph_of_orderNormalizer_of_isCornerMap`: a symmetry
  `φ` of the Farey set is induced by a homeomorphism of the surface which maps a given
  triangulation under `T` onto a given triangulation under `φ • T`.
* `FareySet.IdealTriangulation.exists_homeomorph_of_orderNormalizer`: a symmetry of the Farey
  set is induced by a homeomorphism of the surface.
-/

open Surface Filter Topology

namespace FareySet

/-- A copy of the space `E`, on which the group `G` acts through an endomorphism `κ` of `G`. -/
def TwistedCover {G : Type*} [Group G] (E : Type*) (_κ : G →* G) : Type _ :=
  E

namespace TwistedCover

variable {G : Type*} [Group G] {E : Type*} (κ : G →* G)

/-- The copy carries the topology of `E`. -/
instance [TopologicalSpace E] : TopologicalSpace (TwistedCover E κ) :=
  ‹TopologicalSpace E›

/-- The copy of a simply connected space is simply connected. -/
instance [TopologicalSpace E] [SimplyConnectedSpace E] : SimplyConnectedSpace (TwistedCover E κ) :=
  ‹SimplyConnectedSpace E›

/-- The group acts on the copy through `κ`: an element `g` acts as `κ g` acts on `E`. -/
instance [MulAction G E] : MulAction G (TwistedCover E κ) :=
  MulAction.compHom E κ

end TwistedCover

namespace IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*}

/-- **A symmetry of the Farey set is induced by a homeomorphism which carries a triangulation to
its image.**  Let `T` be an ideal triangulation of the surface `S`, recorded in the universal
cover `p : E → S` with the cusps `cusp`, and let `φ` be a symmetry of the Farey set.  Let `T` be
the lift of the ideal triangulation `T₀` of `S` through the map `π` of corners, and `φ • T` the
lift of `T₀'` through `π'`, with lifts of the faces under all corners.  Then there are
homeomorphisms `Φ` of `S` and `Φ'` of `E` with `p ∘ Φ' = Φ ∘ p`, such that `Φ'` conjugates the
deck transformations as `φ` does (if `φ (g • x) = g' • φ x` for all cusps `x`, then
`Φ' (g • e) = g' • Φ' e` for all points `e`), `Φ'` carries the cusp `c` to the cusp `φ c` (the
image of the filter `cusp c` meets the filter `cusp (φ c)`), and `Φ` maps the edge of index `i`
of `T₀` onto the edge of index `i` of `T₀'` and the face of `T₀` under a corner `(v, x, y)` onto
the face of `T₀'` under the corner `(φ v, φ x, φ y)`. -/
theorem exists_homeomorph_of_orderNormalizer_of_isCornerMap (T : IdealTriangulation G p cusp ι)
    (φ : orderNormalizer G C) {n n' : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {T₀' : Surface.IdealTriangulation S (Fin n') ι} {π : C × C × C → Fin n × Fin 3}
    {π' : C × C × C → Fin n' × Fin 3} (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (hπ' : IsCornerMap G (φ • T).label T₀'.side π')
    (hL' : HasFaceLifts p cusp (φ • T).label T₀' π') :
    ∃ (Φ : S ≃ₜ S) (Φ' : E ≃ₜ E), (∀ e, p (Φ' e) = Φ (p e)) ∧
      (∀ g g' : G, (∀ x : C, (φ : Equiv.Perm C) (g • x) = g' • (φ : Equiv.Perm C) x) →
        ∀ e : E, Φ' (g • e) = g' • Φ' e) ∧
      (∀ c : C, (Filter.map Φ' (cusp c) ⊓ cusp ((φ : Equiv.Perm C) c)).NeBot) ∧
      (∀ i : ι, Φ '' T₀.edgeSet i = T₀'.edgeSet i) ∧
      ∀ v x y : C, IsCorner T.label v x y → Φ '' T₀.faceSet (π (v, x, y)).1 =
        T₀'.faceSet (π' ((φ : Equiv.Perm C) v, (φ : Equiv.Perm C) x, (φ : Equiv.Perm C) y)).1 := by
  have := T.isFareyAction
  -- the group acts faithfully on the cusps
  have hfaith : ∀ g h : G, (∀ x : C, g • x = h • x) → g = h := by
    intro g h hgh
    obtain ⟨a, b, -, hab, -, -⟩ := T.exists_three
    have h1 : h⁻¹ * g = 1 := T.eq_one_of_smul_eq _ a b hab
      (by rw [mul_smul, hgh, inv_smul_smul]) (by rw [mul_smul, hgh, inv_smul_smul])
    exact (inv_mul_eq_one.mp h1).symm
  -- the automorphism of the group induced by the symmetry
  choose κ hκ using φ.2.2.1
  have hκ' : ∀ (g : G) (y : C), κ g • y = (φ : Equiv.Perm C) (g • (φ : Equiv.Perm C).symm y) :=
    fun g y => by rw [hκ, Equiv.apply_symm_apply]
  have hκ1 : κ 1 = 1 := hfaith _ _ fun y => by rw [hκ', one_smul, one_smul, Equiv.apply_symm_apply]
  have hκmul : ∀ g h : G, κ (g * h) = κ g * κ h := fun g h => hfaith _ _ fun y => by
    rw [hκ' (g * h), mul_smul, hκ, hκ, Equiv.apply_symm_apply, mul_smul]
  have hκinj : Function.Injective κ := fun g h hgh => hfaith _ _ fun x => by
    apply (φ : Equiv.Perm C).injective
    rw [hκ, hκ, hgh]
  have hκsurj : Function.Surjective κ := fun g' => by
    obtain ⟨g, hg⟩ := φ.2.2.2 g'
    exact ⟨g, hfaith _ _ fun y => by rw [hκ', hg, Equiv.apply_symm_apply]⟩
  let κhom : G →* G := ⟨⟨κ, hκ1⟩, hκmul⟩
  -- the universal cover with the group acting through this automorphism and the cusps renamed
  have hp' : IsQuotientCoveringMap (E := TwistedCover E κhom) p G :=
    { toIsQuotientMap := T.isQuotientCoveringMap.toIsQuotientMap
      toContinuousConstSMul := ⟨fun g => T.isQuotientCoveringMap.continuous_const_smul (κ g)⟩
      apply_eq_iff_mem_orbit := by
        intro e₁ e₂
        constructor
        · intro h
          obtain ⟨g', hg'⟩ :=
            (T.isQuotientCoveringMap.apply_eq_iff_mem_orbit (e₁ := e₁) (e₂ := e₂)).mp h
          obtain ⟨g, rfl⟩ := hκsurj g'
          exact ⟨g, hg'⟩
        · rintro ⟨g, hg⟩
          exact (T.isQuotientCoveringMap.apply_eq_iff_mem_orbit (e₁ := e₁) (e₂ := e₂)).mpr
            ⟨κ g, hg⟩
      disjoint := fun e => by
        obtain ⟨U, hU, hd⟩ := T.isQuotientCoveringMap.disjoint e
        exact ⟨U, hU, fun g hg => hκinj ((hd (κ g) hg).trans hκ1.symm)⟩ }
  have hdis' : ∀ c d : C, c ≠ d →
      Disjoint (cusp ((φ : Equiv.Perm C) c)) (cusp ((φ : Equiv.Perm C) d)) :=
    fun c d hcd => T.disjoint_cusp _ _ ((φ : Equiv.Perm C).injective.ne hcd)
  have hsmul' : ∀ (g : G) (c : C), Filter.map (fun e : TwistedCover E κhom => g • e)
      (cusp ((φ : Equiv.Perm C) c)) = cusp ((φ : Equiv.Perm C) (g • c)) :=
    fun g c => (T.map_smul_cusp (κ g) _).trans (by rw [hκ])
  -- the corners of `φ • T` are the images of the corners of `T`
  have hB : ∀ s : Sym2 C, (φ • T).label (Sym2.map (φ : Equiv.Perm C) s) = T.label s :=
    fun s => by rw [smul_label, orderNormalizer.map_inv_map]
  have hcor : ∀ v x y : C, IsCorner T.label v x y ↔ IsCorner (φ • T).label
      ((φ : Equiv.Perm C) v) ((φ : Equiv.Perm C) x) ((φ : Equiv.Perm C) y) :=
    fun v x y => by
      simp only [IsCorner, ← hB, Sym2.map_mk, orderNormalizer.sbtw_apply_iff]
  obtain ⟨Φ, Φ', hpΦ, hsmulΦ, hedge, hface⟩ := exists_homeomorph_lift_of_corner_maps
    (E' := TwistedCover E κhom) (p' := p) (cusp' := fun c => cusp ((φ : Equiv.Perm C) c))
    T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp hp' hdis' hsmul'
    T.label_smul T.label_eq_none_of_isDiag T.not_crosses T.finite_crosses T.exists_crosses T₀ T₀'
    π (fun c => π' ((φ : Equiv.Perm C) c.1, (φ : Equiv.Perm C) c.2.1, (φ : Equiv.Perm C) c.2.2))
    hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff hL
    (fun v x y h => by
      rw [← hB, Sym2.map_mk]
      exact hπ'.label_eq _ _ _ ((hcor v x y).1 h))
    (fun v x y h => hπ'.rotate _ _ _ ((hcor v x y).1 h))
    (fun c => by
      obtain ⟨v, x, y, h, hc⟩ := hπ'.surj c
      refine ⟨(φ : Equiv.Perm C).symm v, (φ : Equiv.Perm C).symm x, (φ : Equiv.Perm C).symm y,
        (hcor _ _ _).2 ?_, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using h
      · simpa only [Equiv.apply_symm_apply] using hc)
    (fun v x y v' x' y' h h' => by
      rw [hπ'.eq_iff _ _ _ _ _ _ ((hcor v x y).1 h) ((hcor v' x' y').1 h')]
      constructor
      · rintro ⟨g', hg'⟩
        obtain ⟨g, rfl⟩ := hκsurj g'
        refine ⟨g, ?_⟩
        simp only [Prod.smul_mk, Prod.mk.injEq, ← hκ] at hg' ⊢
        exact ⟨(φ : Equiv.Perm C).injective hg'.1, (φ : Equiv.Perm C).injective hg'.2.1,
          (φ : Equiv.Perm C).injective hg'.2.2⟩
      · rintro ⟨g, hg⟩
        refine ⟨κ g, ?_⟩
        simp only [Prod.smul_mk, Prod.mk.injEq, ← hκ] at hg ⊢
        exact ⟨congrArg _ hg.1, congrArg _ hg.2.1, congrArg _ hg.2.2⟩)
    (fun v x y h => hL' _ _ _ ((hcor v x y).1 h))
  refine ⟨Φ, Φ', hpΦ, fun g g' hg e => ?_, fun c => ?_, hedge, fun v x y h => (hface v x y h).1⟩
  · have e1 : g' = κ g := hfaith _ _ fun y => by
      rw [hκ', ← Equiv.apply_symm_apply (φ : Equiv.Perm C) y, ← hg, Equiv.symm_apply_apply]
    rw [e1]
    exact hsmulΦ g e
  · -- a lift of a face with a vertex at `c` runs into `cusp c`, and its image into `cusp (φ c)`
    have key : ∀ (L : idealTriangle → E) (j : Fin 3),
        Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ))) (cusp c) →
        Tendsto (fun z => Φ' (L z))
          (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ)))
          (cusp ((φ : Equiv.Perm C) c)) →
        (Filter.map Φ' (cusp c) ⊓ cusp ((φ : Equiv.Perm C) c)).NeBot := by
      intro L j hL hL'
      have := neBot_comap_coord j
      refine NeBot.mono (f := Filter.map (fun z => Φ' (L z))
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ)))) inferInstance
        (le_inf ?_ hL')
      exact (Filter.map_map (f := comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ)))
        (m := L) (m' := Φ')).symm.le.trans (Filter.map_mono hL)
    obtain ⟨v, x, y, hvxy, hc⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three c
    obtain ⟨L, hLc, hLp, t1, t2, t3⟩ := hL v x y hvxy
    obtain ⟨t1', t2', t3'⟩ := (hface v x y hvxy).2 L hLc hLp t1 t2
    rcases hc with rfl | rfl | rfl
    · exact key L _ t1 t1'
    · exact key L _ t2 t2'
    · exact key L _ t3 t3'

/-- **Every symmetry of the Farey set is induced by a homeomorphism of the surface.**  Let `T`
be an ideal triangulation of the surface `S`, recorded in the universal cover `p : E → S` with
the cusps `cusp`, and let `φ` be a symmetry of the Farey set.  Then there are homeomorphisms `Φ`
of `S` and `Φ'` of `E` with `p ∘ Φ' = Φ ∘ p`, such that `Φ'` carries the cusp `c` to the cusp
`φ c`, for every `c` (the image of the filter `cusp c` meets the filter `cusp (φ c)`), and
conjugates the deck transformations as `φ` does: if `φ (g • x) = g' • φ x` for all cusps `x`,
then `Φ' (g • e) = g' • Φ' e` for all points `e` of `E`. -/
theorem exists_homeomorph_of_orderNormalizer (T : IdealTriangulation G p cusp ι)
    (φ : orderNormalizer G C) :
    ∃ (Φ : S ≃ₜ S) (Φ' : E ≃ₜ E), (∀ e, p (Φ' e) = Φ (p e)) ∧
      (∀ g g' : G, (∀ x : C, (φ : Equiv.Perm C) (g • x) = g' • (φ : Equiv.Perm C) x) →
        ∀ e : E, Φ' (g • e) = g' • Φ' e) ∧
      ∀ c : C, (Filter.map Φ' (cusp c) ⊓ cusp ((φ : Equiv.Perm C) c)).NeBot := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  obtain ⟨n', T₀', π', k1, k2, k3, k4, k5⟩ := (φ • T).exists_surface
  obtain ⟨Φ, Φ', a, b, c, -, -⟩ := T.exists_homeomorph_of_orderNormalizer_of_isCornerMap φ
    ⟨h1, h2, h3, h4⟩ h5 ⟨k1, k2, k3, k4⟩ k5
  exact ⟨Φ, Φ', a, b, c⟩

end IdealTriangulation

end FareySet
