/-
The vertices fixed by reflections, as sets over the boundary.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.FoldKernel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Reflection

/-!
# The fixed sets of reflections

Let the fundamental group of a double act on a tree and let an involution of the tree be twisted
by the flip.  A path class to the seam gives a crossing, and with the involution a reflection of
the tree.  Its fixed vertices form sets over the seam, moved by loops and constant along paths in
the seam; they are nonempty when no reflection inverts an edge, and convex.

## Main definitions

* `LowDimensionalTopology.Chambers.TreeFlip`: the involution of the tree.
* `LowDimensionalTopology.Chambers.TreeFlip.mirror`: the reflection of a path class to the seam.
* `LowDimensionalTopology.Chambers.TreeFlip.fixedSets`: its fixed vertices, as sets over the boundary.

## Main results

* `LowDimensionalTopology.Chambers.TreeFlip.mirror_mirror`: a reflection is an involution.
* `LowDimensionalTopology.Chambers.TreeFlip.fixedSets_isConvex`: the fixed sets are nonempty and convex.
-/

noncomputable section

open Set Topology SimpleGraph
open Canon (Labelling manifoldBoundary)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M) (a₀ : D.seam)
  {V : Type*} [MulAction (FundamentalGroup M (D.base a₀)) V]

/-- An involution of a tree twisted by the flip. -/
structure TreeFlip (T : SimpleGraph V) where
  /-- The map. -/
  map : V → V
  /-- It is an involution. -/
  map_map : ∀ v, map (map v) = v
  /-- The flip twists it. -/
  map_smul : ∀ g v, map (g • v) = D.flipHom a₀ g • map v
  /-- It keeps adjacency. -/
  map_adj : ∀ u v, T.Adj u v → T.Adj (map u) (map v)

variable {D a₀} {T : SimpleGraph V}

namespace TreeFlip

variable (φ : TreeFlip D a₀ T)

/-- The reflection of a path class to the seam. -/
def mirror {a : D.seam} (q : Quotient (a₀ : X) (a : X)) (v : V) : V :=
  D.crossing a₀ (a := a) (q.map (D.copy false)) • φ.map v

/-- A reflection is an involution. -/
theorem mirror_mirror {a : D.seam} (q : Quotient (a₀ : X) (a : X)) (v : V) :
    φ.mirror q (φ.mirror q v) = v := by
  rw [mirror, mirror, φ.map_smul, φ.map_map, ← mul_smul, D.crossing_mul_flipHom, one_smul]

/-- A loop of the first copy in front conjugates the reflection. -/
theorem mirror_trans_loop {a : D.seam} (g : FundamentalGroup X (a₀ : X))
    (q : Quotient (a₀ : X) (a : X)) (v : V) :
    φ.mirror (g.toPath.trans q) (FundamentalGroup.map (D.copy false) a₀ g⁻¹ • v) =
      FundamentalGroup.map (D.copy false) a₀ g⁻¹ • φ.mirror q v := by
  have h : D.crossing a₀ (a := a) ((g.toPath.trans q).map (D.copy false)) =
      (FundamentalGroup.map (D.copy false) a₀ g)⁻¹ * D.crossing a₀ (a := a) (q.map (D.copy false)) *
        D.flipHom a₀ (FundamentalGroup.map (D.copy false) a₀ g) := by
    rw [map_trans_quotient]
    exact D.crossing_trans_loop a₀ _ _
  rw [mirror, mirror, h, φ.map_smul, map_inv, map_inv, mul_smul, mul_smul, smul_inv_smul]

/-- A path in the seam after it keeps the reflection. -/
theorem mirror_trans_seam {a b : D.seam} (q : Quotient (a₀ : X) (a : X))
    (η : Path (a : X) (b : X)) (hη : ∀ t, η t ∈ D.seam) (v : V) :
    φ.mirror (q.trans (qmk η)) v = φ.mirror q v := by
  unfold mirror
  congr 1
  have hfix : ((qmk η).map (D.copy false)).map D.flip =
      ((qmk η).map (D.copy false)).cast (D.flip_seam a) (D.flip_seam b) := by
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t =>
      D.flip_eq_self_iff.2 (mem_image_of_mem _ (hη t))))
  have h : D.flipTo a₀ (a := b) ((q.trans (qmk η)).map (D.copy false)) =
      (D.flipTo a₀ (a := a) (q.map (D.copy false))).trans ((qmk η).map (D.copy false)) := by
    rw [map_trans_quotient, Doubling.flipTo, map_trans_quotient, hfix,
      trans_cast (D.flip_seam a₀).symm (D.flip_seam a).symm (D.flip_seam b).symm,
      Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  unfold Doubling.crossing
  rw [h, map_trans_quotient]
  refine congrArg FundamentalGroup.fromPath ?_
  generalize (qmk η).map (D.copy false) = E, D.flipTo a₀ (a := a) (q.map (D.copy false)) = A
  generalize q.map (D.copy false) = B
  induction B using Path.Homotopic.Quotient.ind with | mk B => ?_
  induction E using Path.Homotopic.Quotient.ind with | mk E => ?_
  rw [show ((qmk B).trans (qmk E)).symm = (qmk E).symm.trans (qmk B).symm by
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]]
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (qmk E),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- A reflection keeps adjacency. -/
theorem mirror_adj (hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M (D.base a₀)) T)
    {a : D.seam} (q : Quotient (a₀ : X) (a : X)) {u v : V} (h : T.Adj u v) :
    T.Adj (φ.mirror q u) (φ.mirror q v) :=
  hadj _ (φ.map_adj u v h)

variable [MulAction (FundamentalGroup X (a₀ : X)) V]

/-- The fixed vertices of the reflections, as sets over the boundary. -/
def fixedSets (hseam : D.seam = manifoldBoundary 3 X)
    (hcopy : ∀ (g : FundamentalGroup X (a₀ : X)) (v : V),
      g • v = FundamentalGroup.map (D.copy false) a₀ g • v) :
    BoundarySets (a₀ : X) V where
  toFun x hx q := {v | φ.mirror (a := ⟨x, hseam ▸ hx⟩) q v = v}
  map_loop x hx g q := by
    ext w
    simp only [mem_ofPred_eq, mem_image, hcopy]
    refine ⟨fun h => ⟨FundamentalGroup.map (D.copy false) a₀ g • w, ?_, ?_⟩, ?_⟩
    · have h' := φ.mirror_trans_loop (a := ⟨x, hseam ▸ hx⟩) g q
        (FundamentalGroup.map (D.copy false) a₀ g • w)
      rw [map_inv, inv_smul_smul] at h'
      exact smul_eq_iff_eq_inv_smul _ |>.2 (h.symm.trans h') |>.symm
    · rw [map_inv, inv_smul_smul]
    · rintro ⟨v, hv, rfl⟩
      exact (φ.mirror_trans_loop (a := ⟨x, hseam ▸ hx⟩) g q v).trans (congrArg _ hv)
  map_path x y hx hy p η hη := by
    ext w
    simp only [mem_ofPred_eq]
    rw [φ.mirror_trans_seam (a := ⟨x, hseam ▸ hx⟩) (b := ⟨y, hseam ▸ hy⟩) p η
      (fun t => hseam.symm.le (hη t))]

/-- The fixed sets of reflections are nonempty, when no reflection inverts an edge, and convex. -/
theorem fixedSets_isConvex (hT : T.IsTree)
    (hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M (D.base a₀)) T)
    (hinv : ∀ (a : D.seam) (q : Quotient (a₀ : X) (a : X)) (u : V), ¬ T.Adj u (φ.mirror q u))
    (hseam : D.seam = manifoldBoundary 3 X)
    (hcopy : ∀ (g : FundamentalGroup X (a₀ : X)) (v : V),
      g • v = FundamentalGroup.map (D.copy false) a₀ g • v) :
    (φ.fixedSets hseam hcopy).IsConvex T where
  nonempty x hx p := by
    let f : T →g T := ⟨φ.mirror (a := ⟨x, hseam ▸ hx⟩) p,
      fun h => φ.mirror_adj hadj (a := ⟨x, hseam ▸ hx⟩) p h⟩
    obtain ⟨v, hv⟩ | ⟨u, hu⟩ :=
      exists_fixed_or_inverted hT f (φ.mirror_mirror (a := ⟨x, hseam ▸ hx⟩) p)
    · exact ⟨v, hv⟩
    · exact absurd hu (hinv ⟨x, hseam ▸ hx⟩ p u)
  between x hx p u hu v hv w hw := by
    have hle : ∀ r s : V, T.dist (φ.mirror (a := ⟨x, hseam ▸ hx⟩) p r)
        (φ.mirror (a := ⟨x, hseam ▸ hx⟩) p s) ≤ T.dist r s := fun r s => by
      obtain ⟨W, hW⟩ := hT.connected.exists_walk_length_eq_dist r s
      let f : T →g T := ⟨φ.mirror (a := ⟨x, hseam ▸ hx⟩) p,
        fun h => φ.mirror_adj hadj (a := ⟨x, hseam ▸ hx⟩) p h⟩
      exact (dist_le (W.map f)).trans (by rw [Walk.length_map, hW])
    have h1 := hle u w
    have h2 := hle w v
    rw [show φ.mirror (a := ⟨x, hseam ▸ hx⟩) p u = u from hu] at h1
    rw [show φ.mirror (a := ⟨x, hseam ▸ hx⟩) p v = v from hv] at h2
    have h3 := hT.connected.dist_triangle (u := u) (v := φ.mirror (a := ⟨x, hseam ▸ hx⟩) p w)
      (w := v)
    have hw' : T.dist u w + T.dist w v = T.dist u v := hw
    exact Splitting.Between.eq_of_dist_eq hT (y := φ.mirror (a := ⟨x, hseam ▸ hx⟩) p w) (z := w)
      (show _ + _ = _ by omega) hw (by omega)

end TreeFlip

end LowDimensionalTopology.Chambers

end
