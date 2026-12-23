/-
Restrictions of the bicollar of a level along orientation-preserving local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollar

/-!
# Restrictions of the bicollar of a level

A bicollar `β : ℝ × L → F` of a level of a function on an oriented surface
(`Surface.LevelCollar`) is pulled back along an injective orientation-preserving local
diffeomorphism `ψ : N → L` of closed oriented one-manifolds: the map `(s, y) ↦ β (s, ψ y)` is
again, for `|s| < δ`, an injective local diffeomorphism whose two half collars preserve and
reverse orientation.  This is used for a parametrisation of one component of the level by the
circle, and for the inclusion of an open and closed part of the level, for instance of the
circles which cut off the punctures of the surface.

## Main results

* `Surface.LevelCollar.isLocalDiffeomorphAt_comp`, `Surface.LevelCollar.injOn_comp`,
  `Surface.LevelCollar.preservesAt_comp`, `Surface.LevelCollar.preservesAt_comp_neg`: the
  bicollar pulled back along an injective orientation-preserving local diffeomorphism.
* `Surface.LevelCollar.isLocalDiffeomorphAt_comp_neg`, `Surface.LevelCollar.injOn_comp_neg`: the
  same for the reflected bicollar `(s, y) ↦ β (-s, ψ y)`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace Surface.LevelCollar

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ} {c : ℝ}
  (D : LevelCollar o f c) {N : BordismB.ClosedOrientedManifold 1} {ψ : N.carrier → D.L.carrier}

/-- The bicollar of a level, pulled back along a local diffeomorphism `ψ` of one-manifolds, is a
local diffeomorphism where `|s| < δ`. -/
theorem isLocalDiffeomorphAt_comp (hψ : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ ψ)
    (p : ℝ × N.carrier) (hp : |p.1| < D.δ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞
      (fun q : ℝ × N.carrier => D.β (q.1, ψ q.2)) p := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (Prod.map (id : ℝ → ℝ) ψ) (p.1, p.2) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
      (hψ p.2)
  exact h1.comp (𝓡∂ 2) F (D.isLocalDiffeomorphAt_β (p.1, ψ p.2) hp)

/-- The bicollar of a level, pulled back along an injective map `ψ`, is injective where
`|s| < δ`. -/
theorem injOn_comp {N' : Type*} {ψ : N' → D.L.carrier} (hψ : Injective ψ) :
    InjOn (fun q : ℝ × N' => D.β (q.1, ψ q.2)) {q | |q.1| < D.δ} := by
  intro p hp q hq hpq
  have h := D.injOn_β (show (p.1, ψ p.2) ∈ {q : ℝ × D.L.carrier | |q.1| < D.δ} from hp)
    (show (q.1, ψ q.2) ∈ {q : ℝ × D.L.carrier | |q.1| < D.δ} from hq) hpq
  exact Prod.ext (Prod.mk.inj h).1 (hψ (Prod.mk.inj h).2)

/-- The reflected bicollar `(s, y) ↦ β (-s, ψ y)` of a level, pulled back along a local
diffeomorphism `ψ` of one-manifolds, is a local diffeomorphism where `|s| < δ`. -/
theorem isLocalDiffeomorphAt_comp_neg (hψ : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ ψ)
    (p : ℝ × N.carrier) (hp : |p.1| < D.δ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞
      (fun q : ℝ × N.carrier => D.β (-q.1, ψ q.2)) p := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (Prod.map (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph ψ) (p.1, p.2) :=
    IsLocalDiffeomorphAt.prodMap
      ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph p.1) (hψ p.2)
  exact h1.comp (𝓡∂ 2) F (D.isLocalDiffeomorphAt_β (-p.1, ψ p.2) (by rwa [abs_neg]))

/-- The reflected bicollar `(s, y) ↦ β (-s, ψ y)` of a level, pulled back along an injective
map `ψ`, is injective where `|s| < δ`. -/
theorem injOn_comp_neg {N' : Type*} {ψ : N' → D.L.carrier} (hψ : Injective ψ) :
    InjOn (fun q : ℝ × N' => D.β (-q.1, ψ q.2)) {q | |q.1| < D.δ} := by
  intro p hp q hq hpq
  have hp' : |-p.1| < D.δ := by rwa [abs_neg]
  have hq' : |-q.1| < D.δ := by rwa [abs_neg]
  have h := D.injOn_β (show (-p.1, ψ p.2) ∈ {q : ℝ × D.L.carrier | |q.1| < D.δ} from hp')
    (show (-q.1, ψ q.2) ∈ {q : ℝ × D.L.carrier | |q.1| < D.δ} from hq') hpq
  exact Prod.ext (neg_injective (Prod.mk.inj h).1) (hψ (Prod.mk.inj h).2)

/-- The product of the identity of the half-line with an orientation-preserving local
diffeomorphism of one-manifolds preserves the product orientations and is differentiable. -/
theorem preservesAt_prodMap_id (hψ : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ ψ)
    (hψo : N.orientation.Preserves D.L.orientation ψ) (p : EuclideanHalfSpace 1 × N.carrier) :
    (BordismB.halfLine.prod N.orientation).PreservesAt
        (BordismB.halfLine.prod D.L.orientation)
        (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) ψ) p ∧
      MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1))
        (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) ψ) p := by
  have hd : MDifferentiableAt (𝓡 1) (𝓡 1) ψ p.2 := (hψ p.2).mdifferentiableAt (by simp)
  have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) ψ) (p.1, p.2) :=
    IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1) (hψ p.2)
  exact ⟨Manifold.Orientation.PreservesAt.prodMap (BordismB.halfLine.preservesAt_id p.1)
    (hψo p.2) mdifferentiableAt_id hd, h1.mdifferentiableAt (by simp)⟩

/-- The half collar `(t, y) ↦ β (t, ψ y)`, `0 ≤ t < δ`, of the bicollar of a level pulled back
along an orientation-preserving local diffeomorphism `ψ` preserves orientation. -/
theorem preservesAt_comp (hψ : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ ψ)
    (hψo : N.orientation.Preserves D.L.orientation ψ) (p : EuclideanHalfSpace 1 × N.carrier)
    (hp : p.1.1 0 < D.δ) :
    (BordismB.halfLine.prod N.orientation).PreservesAt o
      (fun q : EuclideanHalfSpace 1 × N.carrier => D.β (q.1.1 0, ψ q.2)) p := by
  obtain ⟨h1, h2⟩ := D.preservesAt_prodMap_id hψ hψo p
  have hcoord : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun q : EuclideanHalfSpace 1 × D.L.carrier => (q.1.1 0, q.2)) :=
    (contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
  have habs : |p.1.1 0| < D.δ := by
    rw [abs_of_nonneg (show (0 : ℝ) ≤ p.1.1 0 from halfLineCoord_nonneg p.1)]
    exact hp
  have h3 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2)
      (fun q : EuclideanHalfSpace 1 × D.L.carrier => D.β (q.1.1 0, q.2))
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) ψ p) :=
    ((D.isLocalDiffeomorphAt_β (p.1.1 0, ψ p.2) habs).contMDiffAt.comp
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) ψ p)
      (hcoord _)).mdifferentiableAt (by simp)
  exact Manifold.Orientation.PreservesAt.comp
    (g := fun q : EuclideanHalfSpace 1 × D.L.carrier => D.β (q.1.1 0, q.2))
    (D.preservesAt_β (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) ψ p) hp)
    h1 h3 h2

/-- The reflected half collar `(t, y) ↦ β (-t, ψ y)`, `0 ≤ t < δ`, of the bicollar of a level
pulled back along an orientation-preserving local diffeomorphism `ψ` reverses orientation. -/
theorem preservesAt_comp_neg (hψ : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ ψ)
    (hψo : N.orientation.Preserves D.L.orientation ψ) (p : EuclideanHalfSpace 1 × N.carrier)
    (hp : p.1.1 0 < D.δ) :
    (BordismB.halfLine.prod N.orientation).PreservesAt (-o)
      (fun q : EuclideanHalfSpace 1 × N.carrier => D.β (-(q.1.1 0), ψ q.2)) p := by
  obtain ⟨h1, h2⟩ := D.preservesAt_prodMap_id hψ hψo p
  have hcoord : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (fun q : EuclideanHalfSpace 1 × D.L.carrier => (-(q.1.1 0), q.2)) :=
    (contDiff_neg.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk
      contMDiff_snd
  have habs : |-(p.1.1 0)| < D.δ := by
    rw [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ p.1.1 0 from halfLineCoord_nonneg p.1)]
    exact hp
  have h3 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2)
      (fun q : EuclideanHalfSpace 1 × D.L.carrier => D.β (-(q.1.1 0), q.2))
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) ψ p) :=
    ((D.isLocalDiffeomorphAt_β (-(p.1.1 0), ψ p.2) habs).contMDiffAt.comp
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) ψ p)
      (hcoord _)).mdifferentiableAt (by simp)
  exact Manifold.Orientation.PreservesAt.comp
    (g := fun q : EuclideanHalfSpace 1 × D.L.carrier => D.β (-(q.1.1 0), q.2))
    (D.preservesAt_β_neg (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) ψ p) hp)
    h1 h3 h2

end Surface.LevelCollar
