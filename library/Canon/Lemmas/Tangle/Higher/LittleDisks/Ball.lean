import Canon.Tangle.Higher.Tang

/-!
# Framed tangles over the unit ball

In a framed tangle in `ℝ^m × ℝ^k` cut in all directions the first `m` directions only separate
tangles.  The tangles whose first `m` coordinates lie in the open unit ball are closed under the
structure maps.

## Main definitions

* `HigherTangle.TangSimplex.InBall`: the families of tangles over the open unit ball.
* `HigherTangle.ballTang m k`: their multi-simplicial space, and `HigherTangle.ballTangι m k`:
  its inclusion in that of all tangles.
-/

open CategoryTheory Opposite

namespace HigherTangle

open HigherBord

variable {m k l l' : ℕ} {K K' : Fin (m + k) → ℕ}

/-- All members of the family lie over the open unit ball in the first `m` coordinates. -/
def TangSimplex.InBall (σ : TangSimplex 0 m k K l) : Prop :=
  ∀ x ∈ σ.M, WithLp.toLp 2 (fun i => x.2.1 (Fin.castAdd k i)) ∈
    Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1

/-- Pullbacks of families over the ball lie over the ball. -/
theorem TangSimplex.InBall.spatial {σ : TangSimplex 0 m k K l} (h : σ.InBall)
    (φ : Fin (l' + 1) → Fin (l + 1)) : (σ.spatial φ).InBall :=
  fun x hx => h (Total.map φ x) hx

/-- Parts of families over the ball lie over the ball. -/
theorem TangSimplex.InBall.reindex {σ : TangSimplex 0 m k K l} (h : σ.InBall)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) : (σ.reindex g).InBall :=
  fun x hx => h x hx.1

/-- The multi-simplicial space of framed tangles over the open unit ball. -/
noncomputable def ballTang (m k : ℕ) : (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => {σ : TangSimplex 0 m k (fun i => (K.unop i).len) L.unop.len // σ.InBall}
      map := fun φ => TypeCat.ofHom fun σ => ⟨σ.1.spatial φ.unop.toOrderHom, σ.2.spatial _⟩
      map_id := fun L => by
        ext σ : 3
        exact Subtype.ext σ.1.spatial_id
      map_comp := fun φ ψ => by
        ext σ : 3
        exact Subtype.ext (σ.1.spatial_comp ψ.unop.toOrderHom φ.unop.toOrderHom) }
  map g :=
    { app := fun L => TypeCat.ofHom fun σ =>
        ⟨σ.1.reindex fun i => (g.unop i).toOrderHom, σ.2.reindex _⟩
      naturality := fun L L' φ => by
        ext σ : 3
        exact Subtype.ext (σ.1.spatial_reindex φ.unop.toOrderHom
          fun i => (g.unop i).toOrderHom).symm }
  map_id K := by
    ext L σ : 4
    exact Subtype.ext σ.1.reindex_id
  map_comp g h := by
    ext L σ : 4
    exact Subtype.ext (σ.1.reindex_comp (fun i => (g.unop i).toOrderHom)
      fun i => (h.unop i).toOrderHom).symm

/-- The inclusion of the tangles over the ball in all tangles. -/
noncomputable def ballTangι (m k : ℕ) : ballTang m k ⟶ Tang 0 m k where
  app K := { app := fun L => TypeCat.ofHom Subtype.val }

end HigherTangle
