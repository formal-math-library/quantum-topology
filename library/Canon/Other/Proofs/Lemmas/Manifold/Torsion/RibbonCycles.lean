import Canon.Other.Proofs.Lemmas.Manifold.Torsion.PushField

/-!
# Ribbon cycles about the cores of a subdivision along flags

Let the vertices of a subdivision along flags be split into those on a core, the middle ones on
faces that meet the core, and the others. A ribbon cycle is a piecewise affine loop of weights on
the core together with weights off it, of which a fixed share stays off a set of middle vertices
closed upwards. For small `lam` it gives a loop in the punctured collar of the core.

## Main definitions

* `Canon.SmoothTriangulation.middleVertices`;
* `Canon.SmoothTriangulation.RibbonCycle`, `Canon.SmoothTriangulation.RibbonCycle.loop`.

## Main results

* `Canon.SmoothTriangulation.RibbonCycle.continuous_loop`.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {T T' : SmoothTriangulation n M}

/-- The vertices of a subdivision on faces that meet `C` and do not lie in it. -/
def middleVertices (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (C : Finset (Fin T.numVertices)) : Finset (Fin T'.numVertices) :=
  Finset.univ.filter fun v => ¬F v ⊆ C ∧ (F v ∩ C).Nonempty

/-- A ribbon cycle: a set `side` of middle vertices closed upwards, weights `coreWeight` on the
core and `outerWeight` off it along a period, and a division of the period into affine pieces. -/
structure RibbonCycle (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (C : Finset (Fin T.numVertices)) (δ : ℝ) where
  /-- The vertices on one side. -/
  side : Finset (Fin T'.numVertices)
  /-- The weights on the core. -/
  coreWeight : ℝ → Fin T'.numVertices → ℝ
  /-- The weights off the core. -/
  outerWeight : ℝ → Fin T'.numVertices → ℝ
  /-- The number of pieces. -/
  numPieces : ℕ
  /-- The ends of the pieces. -/
  breaks : Fin (numPieces + 1) → ℝ
  /-- The simplex of a piece. -/
  piece : Fin numPieces → Finset (Fin T'.numVertices)
  side_subset : side ⊆ middleVertices F C
  mem_side_of_subset : ∀ v ∈ side, ∀ w ∈ middleVertices F C, F v ⊆ F w → w ∈ side
  card_side_inter_le : ∀ s ∈ T'.complex.faces, (side ∩ s).card ≤ 2
  continuous_coreWeight : Continuous coreWeight
  continuous_outerWeight : Continuous outerWeight
  periodic_coreWeight : Periodic coreWeight 1
  periodic_outerWeight : Periodic outerWeight 1
  exists_face : ∀ t, ∃ s ∈ T'.complex.faces,
    coreWeight t ∈ closedSimplex s ∧ outerWeight t ∈ closedSimplex s
  coreWeight_off : ∀ t v, ¬F v ⊆ C → coreWeight t v = 0
  outerWeight_core : ∀ t v, F v ⊆ C → outerWeight t v = 0
  sum_outerWeight : ∀ t, ∑ v ∈ middleVertices F C \ side, outerWeight t v = δ
  strictMono_breaks : StrictMono breaks
  breaks_zero : breaks 0 = 0
  breaks_last : breaks (Fin.last numPieces) = 1
  three_le : 3 ≤ numPieces
  piece_mem : ∀ k, piece k ∈ T'.complex.faces ∧ (piece k).card = 4
  injective_piece : Injective piece
  mapsTo_piece : ∀ k : Fin numPieces, ∀ t ∈ Icc (breaks k.castSucc) (breaks k.succ),
    coreWeight t ∈ closedSimplex (piece k) ∧ outerWeight t ∈ closedSimplex (piece k)
  affine_piece : ∀ k : Fin numPieces, ∀ θ ∈ Icc (0 : ℝ) 1,
    coreWeight ((1 - θ) * breaks k.castSucc + θ * breaks k.succ) =
        (1 - θ) • coreWeight (breaks k.castSucc) + θ • coreWeight (breaks k.succ) ∧
      outerWeight ((1 - θ) * breaks k.castSucc + θ * breaks k.succ) =
        (1 - θ) • outerWeight (breaks k.castSucc) + θ • outerWeight (breaks k.succ)
  ne_piece : ∀ k : Fin numPieces,
    (coreWeight (breaks k.castSucc), outerWeight (breaks k.castSucc)) ≠
      (coreWeight (breaks k.succ), outerWeight (breaks k.succ))
  injOn : InjOn (fun t => (coreWeight t, outerWeight t)) (Ico 0 1)

variable {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)} {δ : ℝ}

/-- The coordinates of the loop of a ribbon cycle at the distance `lam` from the core. -/
def RibbonCycle.curve (R : RibbonCycle F C δ) (lam : ℝ) (t : ℝ) : Fin T'.numVertices → ℝ :=
  (1 - lam) • R.coreWeight t + lam • R.outerWeight t

theorem RibbonCycle.continuous_curve (R : RibbonCycle F C δ) (lam : ℝ) :
    Continuous (R.curve lam) :=
  Continuous.add (R.continuous_coreWeight.const_smul (1 - lam))
    (R.continuous_outerWeight.const_smul lam)

theorem RibbonCycle.curve_periodic (R : RibbonCycle F C δ) (lam : ℝ) :
    Periodic (R.curve lam) 1 := fun t => by
  rw [curve, curve, R.periodic_coreWeight, R.periodic_outerWeight]

theorem RibbonCycle.curve_mem (R : RibbonCycle F C δ) {lam : ℝ} (h : lam ∈ Icc (0 : ℝ) 1)
    (t : ℝ) : R.curve lam t ∈ geometricRealization T'.complex := by
  obtain ⟨s, hs, hk, ho⟩ := R.exists_face t
  exact mem_iUnion₂.2 ⟨s, hs, ⟨convex_stdSimplex ℝ _ hk.1 ho.1 (sub_nonneg.2 h.2) h.1
    (sub_add_cancel 1 lam), fun v hv => by simp [curve, hk.2 v hv, ho.2 v hv]⟩⟩

variable [Nonempty M]

/-- The loop of a ribbon cycle at the distance `lam` from the core. -/
def RibbonCycle.loop (R : RibbonCycle F C δ) (lam : ℝ) (t : ℝ) : M :=
  T'.extend (R.curve lam t)

/-- The loop of a ribbon cycle is continuous. -/
theorem RibbonCycle.continuous_loop (R : RibbonCycle F C δ) {lam : ℝ}
    (h : lam ∈ Icc (0 : ℝ) 1) : Continuous (R.loop lam) := by
  have e : R.loop lam = fun t => T'.homeo ⟨R.curve lam t, R.curve_mem h t⟩ :=
    funext fun t => T'.toTriangulation.extend_apply ⟨R.curve lam t, R.curve_mem h t⟩
  rw [e]
  exact T'.homeo.continuous.comp ((R.continuous_curve lam).subtype_mk _)

end Canon.SmoothTriangulation

end
