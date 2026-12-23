import Canon.Lemmas.Supergeometry.DomainProduct

/-!
# The coordinates `(r t, θ)` on `S × ℝ^{1|1}`

For a superdomain `S` of dimension `p|q` the last coordinates `(t, θ)` of the superdomain
`S × ℝ^{1|1}` and the coordinates `(r t, θ)`, for a real number `r` that is not zero, have the same
universal property.

## Main results

* `Supermanifold.isOpenEmbedding_scaled`, `Supermanifold.existsUnique_hom_scaled`.
-/

open TopologicalSpace Set Topology

noncomputable section

theorem SuperCommAlgebra.LineIsometry.map_one_apply {A B : SuperCommAlgebra} (f : Hom A B)
    (m : LinePoint B) : ((1 : LineIsometry A).map f).apply m = m := by
  refine LinePoint.ext ?_ ?_ <;>
    simp [apply, map, translation, sign, OddIsometry.map]

namespace Supermanifold

open SuperCommAlgebra (LinePoint)

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {V : Opens (EuclideanSpace ℝ (Fin (p + 1)))}

/-- The coordinates `(r t, θ)`, where `t` and `θ` are the last coordinates. -/
def scaledCoords (q : ℕ) (V : Opens (EuclideanSpace ℝ (Fin (p + 1)))) (r : ℝ) :
    LinePoint ((superDomain (p + 1) (q + 1) V).functions ⊤) where
  time := r • evenCoordinate (Fin.last p)
  odd := oddCoordinate (Fin.last q)
  parity_time := by rw [map_smul, parity_evenCoordinate]
  parity_odd := parity_oddCoordinate _

variable {r : ℝ}

variable (r) in
/-- The position of a point in `S × ℝ` in these coordinates. -/
def scaledPosition (h : ∀ x ∈ V, initial x ∈ W)
    (y : (⊤ : Opens (superDomain (p + 1) (q + 1) V).space)) : (superDomain p q W).space × ℝ :=
  ((domainProj q h).toContinuousMap y.1,
    (superDomain (p + 1) (q + 1) V).evalAt y (scaledCoords q V r).time)

theorem scaledPosition_apply (h : ∀ x ∈ V, initial x ∈ W)
    (y : (⊤ : Opens (superDomain (p + 1) (q + 1) V).space)) :
    scaledPosition r h y = (domainProj q h y.1, r * y.1.1 (Fin.last p)) :=
  Prod.ext rfl ((map_smul _ _ _).trans (congrArg (r * ·) (evalAt_evenCoordinate y _)))

theorem isOpenEmbedding_scaled (h : ∀ x ∈ V, initial x ∈ W) (hr : r ≠ 0) :
    IsOpenEmbedding (scaledPosition (q := q) r h) := by
  rw [show scaledPosition (q := q) r h = _ from funext (scaledPosition_apply h)]
  exact ((Homeomorph.refl _).prodCongr (Homeomorph.mulLeft₀ r hr)).isOpenEmbedding.comp
    ((isOpenEmbedding_domainProj (q := q) h).comp (⊤ : Opens V).2.isOpenEmbedding_subtypeVal)

theorem surjective_scaledPosition (hr : r ≠ 0) : Function.Surjective
    (scaledPosition (p := p) (q := q) (W := ⊤) (V := ⊤) r fun _ _ => trivial) := fun x => by
  have e := (initialLast p).apply_symm_apply (x.1.1, r⁻¹ * x.2)
  refine ⟨⟨⟨_, trivial⟩, trivial⟩, (scaledPosition_apply _ _).trans (Prod.ext (Subtype.ext
    ((domainProj_apply _ _).trans (congrArg Prod.fst e))) ?_)⟩
  exact (congrArg (r * ·) (congrArg Prod.snd e)).trans (mul_inv_cancel_left₀ hr _)

theorem existsUnique_hom_scaled (h : ∀ x ∈ V, initial x ∈ W) (hr : r ≠ 0) {T : Supermanifold.{0}}
    (f : Hom T (superDomain p q W)) (m : LinePoint (T.functions ⊤)) (hm : ∀ t : (⊤ : Opens T.space),
      (f.toContinuousMap t.1, T.evalAt t m.time) ∈ range (scaledPosition (q := q) r h)) :
    ∃! g : Hom T (superDomain (p + 1) (q + 1) V), (∀ t, g.toContinuousMap t ∈ (⊤ : Opens V)) ∧
      (domainProj q h).comp g = f ∧
        (scaledCoords q V r).map (g.pullback ⊤) = m.map (T.restrict le_top) := by
  have hs (g : Hom T (superDomain (p + 1) (q + 1) V)) : g.onGlobal (evenCoordinate (Fin.last p)) =
      r⁻¹ • m.time ↔ g.onGlobal (scaledCoords q V r).time = m.time := by
    rw [eq_inv_smul_iff₀ hr]
    exact Eq.congr_left (map_smul _ _ _).symm
  obtain ⟨g, ⟨h₁, h₂, h₃⟩, hu⟩ := existsUnique_hom_domainProj h f
    ⟨r⁻¹ • m.time, m.odd, by rw [map_smul, m.parity_time], m.parity_odd⟩ fun t => by
      obtain ⟨x, hx⟩ := hm t
      rw [scaledPosition_apply] at hx
      have hx' : r * x.1.1 (Fin.last p) = T.evalAt t m.time := congrArg Prod.snd hx
      exact ⟨x.1, congrArg Prod.fst hx, by
        rw [map_smul, ← hx', smul_eq_mul, inv_mul_cancel_left₀ hr]⟩
  exact ⟨g, ⟨fun _ => trivial, h₁, LinePoint.ext (g.onGlobal_eq_iff.1 ((hs g).1 h₂))
    (g.onGlobal_eq_iff.1 h₃)⟩, fun g' ⟨_, h₁', e⟩ =>
      hu g' ⟨h₁', (hs g').2 (g'.onGlobal_eq_iff.2 (congrArg LinePoint.time e)),
        g'.onGlobal_eq_iff.2 (congrArg LinePoint.odd e)⟩⟩

end Supermanifold

end
