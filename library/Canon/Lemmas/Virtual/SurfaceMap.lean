/-
Links in thickened surfaces that correspond under a map of the surfaces.
-/
import Canon.Virtual.SurfaceLink
import Canon.Lemmas.Virtual.PositivePair
import Canon.Lemmas.Virtual.ThickenedCrossings
import Canon.Lemmas.GaussDiagram.Symmetry
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Manifold.Orientation.Euclidean

/-!
# Links in thickened surfaces that correspond under a map of the surfaces  Let `P` and `Q` be links in thickened surfaces with the same number of
components, `h : P.n = Q.n`, and let `g` be a map from the surface of `P` to the surface of `Q`
such that `g × id` carries every component of the link of `P` to the component of the link of `Q`
with the same label:

`Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2)`.

This is the situation of a diffeomorphism of product form, and of a destabilisation along a
vertical annulus, where `g` is defined away from the cutting curve.  If `g` is injective on the
projection of the link of `P` and preserves orientation at its points, then the projections of the
two links have the same crossings with the same signs:

* `Virtual.SurfaceLink.isRegular_of_map`: if the projection of `P` is regular, so is that of `Q`;
* `Virtual.SurfaceLink.crossing_cast_iff_of_map`: the crossings correspond, with the same upper
  and lower branch;
* `Virtual.SurfaceLink.positivePair_cast_iff_of_map`: the signs of corresponding crossings agree;
* `Virtual.SurfaceLink.gaussDiagram_of_map`: a Gauss diagram of `P` is a Gauss diagram of `Q`.

The lemmas with `proj` in their names assume only that `g` carries the projection of the link of
`P` to that of `Q`, so that the heights may change.  If the order of the heights over every double
point is reversed, the upper and the lower branch of every crossing change places
(`Virtual.SurfaceLink.crossing_cast_iff_of_flip`), the sign of every crossing changes
(`Virtual.SurfaceLink.positivePair_iff_not_swap`), and the mirror image of a Gauss diagram of `P`
is a Gauss diagram of `Q` (`Virtual.SurfaceLink.gaussDiagram_of_flip`).

The last section compares with plane diagrams.  If `φ` is a map from the plane to the surface of
`P` which carries a plane diagram `D` to the projection of the link of `P`, injectively and
preserving orientation, and the overcrossing branch at every double point of `D` is the higher
one, then `P` and `D` have the same Gauss diagrams
(`Virtual.SurfaceLink.gaussDiagram_iff_of_planeDiagram`).

The statements on signs and on Gauss diagrams are written out: a pair of tangent vectors is
positive when some alternating form of top degree which represents the orientation is positive on
it, and a Gauss diagram records the crossings in the sense of the header of
`Canon.Lemmas.GaussDiagram.Crossings`.
-/

open scoped Manifold
open Module

namespace Virtual

/-- A map between oriented manifolds of positive dimension which preserves orientation at a point
is differentiable at that point: otherwise its differential there would be zero, not an
isomorphism. -/
theorem mdifferentiableAt_of_preservesAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {f : M → M'} {x : M} (hf : o.PreservesAt o' f x) : MDifferentiableAt I I' f x := by
  by_contra hnd
  obtain ⟨A, hA, -⟩ := hf
  have h0 : mfderiv I I' f x = 0 := mfderiv_zero_of_not_mdifferentiableAt hnd
  have hE : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  refine hv (A.injective ?_)
  rw [hA v, h0, map_zero]
  rfl

/-- A map which preserves orientation at a point carries positive pairs to positive pairs there:
the pair of the images of two tangent vectors under the differential is positive for the
orientation of the target exactly when the pair is positive for the orientation of the source.
Positivity is spelled out: some alternating form of top degree which represents the orientation
is positive on the tuple that starts with the first vector and continues with the second. -/
theorem positivePair_mfderiv_iff_of_preservesAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {f : M → M'} {x : M} (hf : o.PreservesAt o' f x) (u v : TangentSpace I x) :
    (∃ (ω : TangentSpace I' (f x) [⋀^Fin (finrank ℝ E')]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        o'.toFun (f x) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then mfderiv I I' f x u else mfderiv I I' f x v) ↔
      ∃ (ω : TangentSpace I x [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        o.toFun x = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then u else v := by
  obtain ⟨A, hA, hor⟩ := hf
  rw [← hA u, ← hA v, ← hor]
  exact (positivePair_reindex_iff _ _ _ _).trans (positivePair_map_iff A _ _ _)

/-- For the standard orientation of the plane, a pair of vectors `(u, v)` is positive exactly when
its determinant `u₀ v₁ - u₁ v₀` is positive. -/
theorem positivePair_euclidean_iff (x : EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    (∃ (ω : TangentSpace (𝓡 2) x [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ)
        (hω : ω ≠ 0), (Manifold.Orientation.euclidean 2).toFun x = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then u else v) ↔
      0 < Diagram.planeDet u v := by
  have h1 := positivePair_reindex_iff (V := EuclideanSpace ℝ (Fin 2))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation u v
  have h2 := positivePair_basis_orientation_iff (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis u v
  have h3 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![u, v] = Diagram.planeDet u v := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, Diagram.planeDet]
    ring
  rw [← h3, ← h2]
  exact h1

namespace SurfaceLink

variable {P Q : SurfaceLink} {h : P.n = Q.n} {g : P.S → Q.S}

/-- If `g × id` carries the link of `P` to the link of `Q`, then `g` carries the projection of the
link of `P` to the projection of the link of `Q`. -/
theorem proj_cast_of_map
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    (i : Fin P.n) (t : ℝ) : Q.proj (Fin.cast h i) t = g (P.proj i t) :=
  congrArg Prod.fst (hl i t)

/-- If `g × id` carries the link of `P` to the link of `Q`, then corresponding points of the two
links have the same height. -/
theorem height_cast_of_map
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    (i : Fin P.n) (t : ℝ) : Q.height (Fin.cast h i) t = P.height i t :=
  congrArg (fun p : Q.S × unitInterval => (p.2 : ℝ)) (hl i t)

/-- If `g` carries the projection of the link of `P` to the projection of the link of `Q` and is
differentiable at a point of the projection of `P`, then the tangent vector of the projection of
`Q` at the corresponding point is the image, under the differential of `g`, of the tangent vector
of the projection of `P`. -/
theorem tangent_cast_of_proj (hproj : ∀ i t, Q.proj (Fin.cast h i) t = g (P.proj i t))
    (i : Fin P.n) (t : ℝ) (hg : MDifferentiableAt P.model Q.model g (P.proj i t)) :
    Q.tangent (Fin.cast h i) t = mfderiv P.model Q.model g (P.proj i t) (P.tangent i t) := by
  have hfun : Q.proj (Fin.cast h i) = g ∘ P.proj i := funext fun t => hproj i t
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ) P.model (P.proj i) t :=
    ((contMDiff_shadow P.link i).mdifferentiable hn) t
  unfold tangent
  rw [hfun, mfderiv_comp t hg hp]
  rfl

/-- The differential of a map of surfaces, applied to a vector of the model space, depends only
on the base point. -/
theorem mfderiv_congr_point {x y : P.S} (hxy : x = y) (u : P.E) :
    (mfderiv P.model Q.model g x u : Q.E) = mfderiv P.model Q.model g y u := by
  subst hxy
  rfl

/-- Let `g` carry the projection of the link of `P` to the projection of the link of `Q`, where
`g` is injective on the projection of the link of `P` and preserves orientation at its points, and
let two points of the link of `P` over the same point of the surface have the same height exactly
when the corresponding points of the link of `Q` do.  If the projection of the link of `P` is
regular, then so is the projection of the link of `Q`. -/
theorem isRegular_of_proj
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (ho : ∀ i t, P.orientation.PreservesAt Q.orientation g (P.proj i t))
    (hproj : ∀ i t, Q.proj (Fin.cast h i) t = g (P.proj i t))
    (hheq : ∀ i j s t, P.proj i s = P.proj j t →
      (Q.height (Fin.cast h i) s = Q.height (Fin.cast h j) t ↔ P.height i s = P.height j t))
    (hP : P.IsRegular) : Q.IsRegular := by
  have hE : Nontrivial P.E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [P.finrank_eq]
    exact Nat.zero_lt_two)
  have hcast : ∀ i' : Fin Q.n, ∃ i : Fin P.n, i' = Fin.cast h i := fun i' =>
    ⟨Fin.cast h.symm i', by simp⟩
  have htan : ∀ i t, Q.tangent (Fin.cast h i) t =
      mfderiv P.model Q.model g (P.proj i t) (P.tangent i t) := fun i t =>
    tangent_cast_of_proj hproj i t (mdifferentiableAt_of_preservesAt (ho i t))
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · intro i' t
    obtain ⟨i, rfl⟩ := hcast i'
    obtain ⟨A, hA, -⟩ := ho i t
    rw [htan, ← hA]
    exact fun h0 => h1 i t (A.injective (h0.trans (map_zero A).symm))
  · intro i' j' k' s t u hij hjk
    obtain ⟨i, rfl⟩ := hcast i'
    obtain ⟨j, rfl⟩ := hcast j'
    obtain ⟨k, rfl⟩ := hcast k'
    rw [hproj, hproj] at hij hjk
    have hij' : P.proj i s = P.proj j t := hinj _ _ _ _ hij
    have hjk' : P.proj j t = P.proj k u := hinj _ _ _ _ hjk
    rw [hheq i j s t hij', hheq j k t u hjk', hheq i k s u (hij'.trans hjk')]
    exact h2 i j k s t u hij' hjk'
  · intro i' j' s t hij hne
    obtain ⟨i, rfl⟩ := hcast i'
    obtain ⟨j, rfl⟩ := hcast j'
    rw [hproj, hproj] at hij
    have hx : P.proj i s = P.proj j t := hinj _ _ _ _ hij
    have hli := h3 i j s t hx fun heq => hne ((hheq i j s t hx).mpr heq)
    obtain ⟨A, hA, -⟩ := ho i s
    have h4 : (![Q.tangent (Fin.cast h i) s, Q.tangent (Fin.cast h j) t] : Fin 2 → Q.E) =
        (A : TangentSpace P.model (P.proj i s) →ₗ[ℝ] TangentSpace Q.model (g (P.proj i s))) ∘
          ![P.tangent i s, P.tangent j t] := by
      funext k
      fin_cases k
      · exact (htan i s).trans (hA _).symm
      · exact (htan j t).trans ((mfderiv_congr_point hx.symm _).trans (hA _).symm)
    have h5 := hli.map' (A : TangentSpace P.model (P.proj i s) →ₗ[ℝ]
      TangentSpace Q.model (g (P.proj i s))) A.ker
    rw [← h4] at h5
    exact h5

/-- Let `g × id` carry the link of `P` to the link of `Q`, where `g` is injective on the
projection of the link of `P` and preserves orientation at its points.  If the projection of the
link of `P` is regular, then so is the projection of the link of `Q`. -/
theorem isRegular_of_map
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (ho : ∀ i t, P.orientation.PreservesAt Q.orientation g (P.proj i t))
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    (hP : P.IsRegular) : Q.IsRegular :=
  isRegular_of_proj hinj ho (proj_cast_of_map hl)
    (fun i j s t _ => by rw [height_cast_of_map hl, height_cast_of_map hl]) hP

/-- Let `g × id` carry the link of `P` to the link of `Q`, where `g` is injective on the
projection of the link of `P`.  Then two points of the link of `Q` form a crossing, the first one
above the second, exactly when the corresponding points of the link of `P` do. -/
theorem crossing_cast_iff_of_map
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    (i : Fin P.n) (s : ℝ) (j : Fin P.n) (t : ℝ) :
    (Q.proj (Fin.cast h i) s = Q.proj (Fin.cast h j) t ∧
        Q.height (Fin.cast h j) t < Q.height (Fin.cast h i) s) ↔
      (P.proj i s = P.proj j t ∧ P.height j t < P.height i s) := by
  rw [proj_cast_of_map hl, proj_cast_of_map hl, height_cast_of_map hl, height_cast_of_map hl]
  exact and_congr_left fun _ => ⟨hinj i j s t, congrArg g⟩

/-- Let `g` carry the projection of the link of `P` to the projection of the link of `Q`, where
`g` is injective on the projection of the link of `P`, and let the order of the heights be
reversed: of two points of the link of `P` over the same point of the surface, the first is below
the second exactly when the corresponding first point of the link of `Q` is above the second.  Then
two points of the link of `Q` form a crossing, the first one above the second, exactly when the
corresponding points of the link of `P` form a crossing, the second one above the first. -/
theorem crossing_cast_iff_of_flip
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (hproj : ∀ i t, Q.proj (Fin.cast h i) t = g (P.proj i t))
    (hflip : ∀ i j s t, P.proj i s = P.proj j t →
      (Q.height (Fin.cast h j) t < Q.height (Fin.cast h i) s ↔ P.height i s < P.height j t))
    (i : Fin P.n) (s : ℝ) (j : Fin P.n) (t : ℝ) :
    (Q.proj (Fin.cast h i) s = Q.proj (Fin.cast h j) t ∧
        Q.height (Fin.cast h j) t < Q.height (Fin.cast h i) s) ↔
      (P.proj j t = P.proj i s ∧ P.height i s < P.height j t) := by
  rw [hproj, hproj]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : P.proj i s = P.proj j t := hinj i j s t h1
    exact ⟨hx.symm, (hflip i j s t hx).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨congrArg g h1.symm, (hflip i j s t h1.symm).mpr h2⟩

/-- Whether a pair of vectors of the model space is positive for the orientation of the surface at
a point depends only on the point.  Positivity is spelled out: some alternating form of top degree
which represents the orientation is positive on the pair. -/
theorem positivePair_congr_point {x y : Q.S} (hxy : x = y) (u v : Q.E) :
    (∃ (ω : TangentSpace Q.model x [⋀^Fin (finrank ℝ Q.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        Q.orientation.toFun x = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then u else v) ↔
      ∃ (ω : TangentSpace Q.model y [⋀^Fin (finrank ℝ Q.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        Q.orientation.toFun y = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then u else v := by
  subst hxy
  rfl

/-- Let `g` carry the projection of the link of `P` to the projection of the link of `Q`, where
`g` preserves orientation at the points of the projection of the link of `P`.  At two points of
the link of `P` over the same point of the surface, the pair of projected tangent vectors is
positive for the orientation of the surface of `P` exactly when the pair of projected tangent
vectors at the corresponding points of the link of `Q` is positive for the orientation of the
surface of `Q`. -/
theorem positivePair_cast_iff_of_proj
    (ho : ∀ i t, P.orientation.PreservesAt Q.orientation g (P.proj i t))
    (hproj : ∀ i t, Q.proj (Fin.cast h i) t = g (P.proj i t))
    {i j : Fin P.n} {s t : ℝ} (hx : P.proj i s = P.proj j t) :
    (∃ (ω : TangentSpace Q.model (Q.proj (Fin.cast h i) s) [⋀^Fin (finrank ℝ Q.E)]→ₗ[ℝ] ℝ)
        (hω : ω ≠ 0), Q.orientation.toFun (Q.proj (Fin.cast h i) s) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then Q.tangent (Fin.cast h i) s
            else Q.tangent (Fin.cast h j) t) ↔
      ∃ (ω : TangentSpace P.model (P.proj i s) [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        P.orientation.toFun (P.proj i s) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then P.tangent i s else P.tangent j t := by
  have hE : Nontrivial P.E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [P.finrank_eq]
    exact Nat.zero_lt_two)
  have htan : ∀ i t, Q.tangent (Fin.cast h i) t =
      mfderiv P.model Q.model g (P.proj i t) (P.tangent i t) := fun i t =>
    tangent_cast_of_proj hproj i t (mdifferentiableAt_of_preservesAt (ho i t))
  obtain ⟨A, hA, hor⟩ := ho i s
  have h1 : (Q.tangent (Fin.cast h i) s : Q.E) = A (P.tangent i s) :=
    (htan i s).trans (hA _).symm
  have h2 : (Q.tangent (Fin.cast h j) t : Q.E) = A (P.tangent j t) :=
    (htan j t).trans ((mfderiv_congr_point hx.symm _).trans (hA _).symm)
  refine (positivePair_congr_point (hproj i s) _ _).trans ?_
  rw [h1, h2, ← hor]
  exact (positivePair_reindex_iff _ _ _ _).trans (positivePair_map_iff A _ _ _)

/-- Let `g × id` carry the link of `P` to the link of `Q`, where `g` preserves orientation at the
points of the projection of the link of `P`.  At two points of the link of `P` over the same point
of the surface, the pair of projected tangent vectors is positive for the orientation of the
surface of `P` exactly when the pair of projected tangent vectors at the corresponding points of
the link of `Q` is positive for the orientation of the surface of `Q`.  So corresponding crossings
have the same sign. -/
theorem positivePair_cast_iff_of_map
    (ho : ∀ i t, P.orientation.PreservesAt Q.orientation g (P.proj i t))
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    {i j : Fin P.n} {s t : ℝ} (hx : P.proj i s = P.proj j t) :
    (∃ (ω : TangentSpace Q.model (Q.proj (Fin.cast h i) s) [⋀^Fin (finrank ℝ Q.E)]→ₗ[ℝ] ℝ)
        (hω : ω ≠ 0), Q.orientation.toFun (Q.proj (Fin.cast h i) s) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then Q.tangent (Fin.cast h i) s
            else Q.tangent (Fin.cast h j) t) ↔
      ∃ (ω : TangentSpace P.model (P.proj i s) [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        P.orientation.toFun (P.proj i s) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then P.tangent i s else P.tangent j t :=
  positivePair_cast_iff_of_proj ho (proj_cast_of_map hl) hx

/-- At a crossing of a regular projection exactly one of the two orders of the branches is a
positive pair: for two points of the link at different heights over the same point of the surface,
the pair of projected tangent vectors (first, second) is positive for the orientation of the
surface exactly when the pair (second, first) is not. -/
theorem positivePair_iff_not_swap (hP : P.IsRegular) {i j : Fin P.n} {s t : ℝ}
    (hx : P.proj i s = P.proj j t) (hne : P.height i s ≠ P.height j t) :
    (∃ (ω : TangentSpace P.model (P.proj i s) [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        P.orientation.toFun (P.proj i s) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then P.tangent i s else P.tangent j t) ↔
      ¬ ∃ (ω : TangentSpace P.model (P.proj j t) [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        P.orientation.toFun (P.proj j t) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then P.tangent j t else P.tangent i s := by
  have hli := hP.2.2 i j s t hx hne
  rw [← positivePair_congr_point (Q := P) hx (P.tangent j t) (P.tangent i s)]
  constructor
  · exact not_positivePair_swap P.finrank_eq _ _ _
  · intro hn
    exact (positivePair_or_swap P.finrank_eq P.finrank_eq _ _ _ hli).resolve_right hn

/-- A map of surfaces which carries one link to the other keeps the Gauss diagram, written out.
Let `g × id` carry each component of the link of `P` to the component of the link of `Q` with the
same label, where `g` is injective on the projection of the link of `P` and preserves orientation
at its points.  Suppose that the projection of `P` is regular and that `G` records its crossings:
each arrow runs from the higher to the lower of two points of the link over one point of the
surface, with sign `1` exactly when the projected tangent vectors at the higher and at the lower
point form a positive pair.  Then the same holds for `Q` and the diagram `G`, transported along
`h : P.n = Q.n`. -/
theorem gaussDiagram_of_map (h : P.n = Q.n) (g : P.S → Q.S)
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (ho : ∀ i t, P.orientation.PreservesAt Q.orientation g (P.proj i t))
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    (G : GaussDiagramB P.n)
    (hG : P.IsRegular ∧
      ∃ (ends : Fin P.n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
        (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
          (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
          (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
          (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
            (P.proj i (θ (a, false)) = P.proj j (θ (a, true)) ∧
                P.height j (θ (a, true)) < P.height i (θ (a, false))) ∧
              (G.sign a = 1 ↔
                ∃ (ω : TangentSpace P.model (P.proj i (θ (a, false)))
                    [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
                  P.orientation.toFun (P.proj i (θ (a, false))) = rayOfNeZero ℝ ω hω ∧
                    0 < ω fun k => if (k : ℕ) = 0 then P.tangent i (θ (a, false))
                      else P.tangent j (θ (a, true)))) ∧
          ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
            (P.proj i s = P.proj j t ∧ P.height j t < P.height i s) →
            ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) :
    Q.IsRegular ∧
      ∃ (ends : Fin Q.n → List (Fin (h ▸ G).arrows × Bool)) (θ : Fin (h ▸ G).arrows × Bool → ℝ),
        (∀ i, (h ▸ G).circle i = (ends i : Cycle (Fin (h ▸ G).arrows × Bool))) ∧
          (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
          (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
          (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
            (Q.proj i (θ (a, false)) = Q.proj j (θ (a, true)) ∧
                Q.height j (θ (a, true)) < Q.height i (θ (a, false))) ∧
              ((h ▸ G).sign a = 1 ↔
                ∃ (ω : TangentSpace Q.model (Q.proj i (θ (a, false)))
                    [⋀^Fin (finrank ℝ Q.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
                  Q.orientation.toFun (Q.proj i (θ (a, false))) = rayOfNeZero ℝ ω hω ∧
                    0 < ω fun k => if (k : ℕ) = 0 then Q.tangent i (θ (a, false))
                      else Q.tangent j (θ (a, true)))) ∧
          ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
            (Q.proj i s = Q.proj j t ∧ Q.height j t < Q.height i s) →
            ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t :=
  ⟨isRegular_of_map hinj ho hl hG.1,
    GaussDiagramB.exists_cast_of_crossings h
      (cross := fun i s j t => P.proj i s = P.proj j t ∧ P.height j t < P.height i s)
      (pos := fun i s j t =>
        ∃ (ω : TangentSpace P.model (P.proj i s) [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
          P.orientation.toFun (P.proj i s) = rayOfNeZero ℝ ω hω ∧
            0 < ω fun k => if (k : ℕ) = 0 then P.tangent i s else P.tangent j t)
      (cross' := fun i s j t => Q.proj i s = Q.proj j t ∧ Q.height j t < Q.height i s)
      (pos' := fun i s j t =>
        ∃ (ω : TangentSpace Q.model (Q.proj i s) [⋀^Fin (finrank ℝ Q.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
          Q.orientation.toFun (Q.proj i s) = rayOfNeZero ℝ ω hω ∧
            0 < ω fun k => if (k : ℕ) = 0 then Q.tangent i s else Q.tangent j t)
      (crossing_cast_iff_of_map hinj hl)
      (fun _ _ _ _ hc => positivePair_cast_iff_of_map ho hl hc.1) G hG.2⟩

/-- Exchanging the heights mirrors the Gauss diagram, written out.  Let `g` carry the projection
of each component of the link of `P` to the projection of the component of the link of `Q` with
the same label, where `g` is injective on the projection of the link of `P` and preserves
orientation at its points, and let the order of the heights be reversed: of two points of the link
of `P` over the same point of the surface, the first is below the second exactly when the
corresponding first point of the link of `Q` is above the second.  Suppose that the projection of
`P` is regular and that `G` records its crossings, as in
`Virtual.SurfaceLink.gaussDiagram_of_map`.  Then the projection of `Q` is regular and the mirror
image of `G`, in which every arrow is reversed and every sign is changed, records its crossings. -/
theorem gaussDiagram_of_flip (h : P.n = Q.n) (g : P.S → Q.S)
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (ho : ∀ i t, P.orientation.PreservesAt Q.orientation g (P.proj i t))
    (hproj : ∀ i t, Q.proj (Fin.cast h i) t = g (P.proj i t))
    (hflip : ∀ i j s t, P.proj i s = P.proj j t →
      (Q.height (Fin.cast h j) t < Q.height (Fin.cast h i) s ↔ P.height i s < P.height j t))
    (G : GaussDiagramB P.n)
    (hG : P.IsRegular ∧
      ∃ (ends : Fin P.n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
        (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
          (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
          (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
          (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
            (P.proj i (θ (a, false)) = P.proj j (θ (a, true)) ∧
                P.height j (θ (a, true)) < P.height i (θ (a, false))) ∧
              (G.sign a = 1 ↔
                ∃ (ω : TangentSpace P.model (P.proj i (θ (a, false)))
                    [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
                  P.orientation.toFun (P.proj i (θ (a, false))) = rayOfNeZero ℝ ω hω ∧
                    0 < ω fun k => if (k : ℕ) = 0 then P.tangent i (θ (a, false))
                      else P.tangent j (θ (a, true)))) ∧
          ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
            (P.proj i s = P.proj j t ∧ P.height j t < P.height i s) →
            ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) :
    Q.IsRegular ∧
      ∃ (ends : Fin Q.n → List (Fin (h ▸ G.mirror).arrows × Bool))
        (θ : Fin (h ▸ G.mirror).arrows × Bool → ℝ),
        (∀ i, (h ▸ G.mirror).circle i = (ends i : Cycle (Fin (h ▸ G.mirror).arrows × Bool))) ∧
          (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
          (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
          (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
            (Q.proj i (θ (a, false)) = Q.proj j (θ (a, true)) ∧
                Q.height j (θ (a, true)) < Q.height i (θ (a, false))) ∧
              ((h ▸ G.mirror).sign a = 1 ↔
                ∃ (ω : TangentSpace Q.model (Q.proj i (θ (a, false)))
                    [⋀^Fin (finrank ℝ Q.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
                  Q.orientation.toFun (Q.proj i (θ (a, false))) = rayOfNeZero ℝ ω hω ∧
                    0 < ω fun k => if (k : ℕ) = 0 then Q.tangent i (θ (a, false))
                      else Q.tangent j (θ (a, true)))) ∧
          ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
            (Q.proj i s = Q.proj j t ∧ Q.height j t < Q.height i s) →
            ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t := by
  have hheq : ∀ i j s t, P.proj i s = P.proj j t →
      (Q.height (Fin.cast h i) s = Q.height (Fin.cast h j) t ↔ P.height i s = P.height j t) := by
    intro i j s t hx
    have h1 := hflip i j s t hx
    have h2 := hflip j i t s hx.symm
    constructor
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (h1.mpr hlt) (by rw [heq]; exact lt_irrefl _)
      · exact absurd (h2.mpr hgt) (by rw [heq]; exact lt_irrefl _)
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd (h2.mp hlt) (by rw [heq]; exact lt_irrefl _)
      · exact absurd (h1.mp hgt) (by rw [heq]; exact lt_irrefl _)
  refine ⟨isRegular_of_proj hinj ho hproj hheq hG.1, ?_⟩
  have hm := GaussDiagramB.exists_mirror_of_crossings
    (cross := fun i s j t => P.proj i s = P.proj j t ∧ P.height j t < P.height i s)
    (pos := fun i s j t =>
      ∃ (ω : TangentSpace P.model (P.proj i s) [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        P.orientation.toFun (P.proj i s) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then P.tangent i s else P.tangent j t)
    (cross' := fun i s j t => P.proj j t = P.proj i s ∧ P.height i s < P.height j t)
    (pos' := fun i s j t =>
      ¬ ∃ (ω : TangentSpace P.model (P.proj j t) [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        P.orientation.toFun (P.proj j t) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then P.tangent j t else P.tangent i s)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl) G hG.2
  exact GaussDiagramB.exists_cast_of_crossings h
    (cross := fun i s j t => P.proj j t = P.proj i s ∧ P.height i s < P.height j t)
    (pos := fun i s j t =>
      ¬ ∃ (ω : TangentSpace P.model (P.proj j t) [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        P.orientation.toFun (P.proj j t) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then P.tangent j t else P.tangent i s)
    (cross' := fun i s j t => Q.proj i s = Q.proj j t ∧ Q.height j t < Q.height i s)
    (pos' := fun i s j t =>
      ∃ (ω : TangentSpace Q.model (Q.proj i s) [⋀^Fin (finrank ℝ Q.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        Q.orientation.toFun (Q.proj i s) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then Q.tangent i s else Q.tangent j t)
    (crossing_cast_iff_of_flip hinj hproj hflip)
    (fun i s j t hc => (positivePair_cast_iff_of_proj ho hproj hc.1.symm).trans
      (positivePair_iff_not_swap hG.1 hc.1.symm (ne_of_lt hc.2)))
    G.mirror hm

section PlaneDiagram

variable {n : ℕ} {D : Diagram.PlaneDiagram n} {P : SurfaceLink} {h : n = P.n}
  {φ : EuclideanSpace ℝ (Fin 2) → P.S}

/-- If `φ` carries the plane diagram `D` to the projection of the link of `P` and is differentiable
at a point of `D`, then the tangent vector of the projection of `P` is the image, under the
differential of `φ`, of the velocity of `D`. -/
theorem tangent_cast_of_planeDiagram (hproj : ∀ i t, P.proj (Fin.cast h i) t = φ (D i t))
    (i : Fin n) (t : ℝ) (hφ : MDifferentiableAt (𝓡 2) P.model φ (D i t)) :
    P.tangent (Fin.cast h i) t = mfderiv (𝓡 2) P.model φ (D i t) (deriv (D i) t) := by
  have hfun : P.proj (Fin.cast h i) = φ ∘ D i := funext fun t => hproj i t
  have hd : DifferentiableAt ℝ (D i) t :=
    ((D.contDiff i).differentiable (by simp)).differentiableAt
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (D i) t := hd.mdifferentiableAt
  unfold tangent
  rw [hfun, mfderiv_comp t hφ hp]
  have key : (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D i) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      deriv (D i) t := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D i) t = fderiv ℝ (D i) t := mfderiv_eq_fderiv
    rw [h1]
    exact fderiv_apply_one_eq_deriv (f := D i) (x := t)
  exact congrArg (mfderiv (𝓡 2) P.model φ (D i t)) key

/-- Two parameter points that are the same point of the circles give the same point of the link,
hence the same height. -/
theorem height_eq_of_sameParam {i j : Fin n} {s t : ℝ} (hsp : Diagram.SameParam i j s t) :
    P.height (Fin.cast h i) s = P.height (Fin.cast h j) t := by
  obtain ⟨rfl, k, hk⟩ := hsp
  have h1 : P.link (Fin.cast h i) s = P.link (Fin.cast h i) t :=
    link_eq_of_sameParam P.link ⟨rfl, k, hk⟩
  exact congrArg (fun p : P.S × unitInterval => (p.2 : ℝ)) h1

/-- Let `φ` carry the plane diagram `D` to the projection of the link of `P`, injectively on `D`,
and let the overcrossing branch at every double point of `D` be the branch whose point of the link
is higher.  Then two points of the link of `P` form a crossing, the first one above the second,
exactly when the corresponding parameter points of `D` form a crossing, the first one on the
overcrossing and the second one on the undercrossing branch. -/
theorem crossing_cast_iff_of_planeDiagram
    (hinj : ∀ i j s t, φ (D i s) = φ (D j t) → D i s = D j t)
    (hproj : ∀ i t, P.proj (Fin.cast h i) t = φ (D i t))
    (hover : ∀ i j s t, D i s = D j t → ¬ Diagram.SameParam i j s t →
      (D.IsOver i s ↔ P.height (Fin.cast h j) t < P.height (Fin.cast h i) s))
    (i : Fin n) (s : ℝ) (j : Fin n) (t : ℝ) :
    (P.proj (Fin.cast h i) s = P.proj (Fin.cast h j) t ∧
        P.height (Fin.cast h j) t < P.height (Fin.cast h i) s) ↔
      (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) := by
  rw [hproj, hproj]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : D i s = D j t := hinj i j s t h1
    have hne : ¬ Diagram.SameParam i j s t := fun hsp =>
      absurd h2 (by rw [height_eq_of_sameParam hsp]; exact lt_irrefl _)
    have ho : D.IsOver i s := (hover i j s t hx hne).mpr h2
    exact ⟨hx, ho, (D.isOver_xor hx hne).mp ho⟩
  · rintro ⟨hx, ho, hu⟩
    exact ⟨congrArg φ hx, (hover i j s t hx (D.not_sameParam_of_over ho hu)).mp ho⟩

/-- Let `φ` carry the plane diagram `D` to the projection of the link of `P` and preserve
orientation at the points of `D`, from the standard orientation of the plane to the orientation of
the surface.  At a crossing of `D`, the pair of projected tangent vectors of `P` at the
overcrossing and at the undercrossing point is positive exactly when the local writhe of `D` at
the crossing is `1`. -/
theorem positivePair_cast_iff_of_planeDiagram
    (ho : ∀ i t, (Manifold.Orientation.euclidean 2).PreservesAt P.orientation φ (D i t))
    (hproj : ∀ i t, P.proj (Fin.cast h i) t = φ (D i t))
    {i j : Fin n} {s t : ℝ} (hx : D i s = D j t) (hov : D.IsOver i s) (hun : ¬ D.IsOver j t) :
    (∃ (ω : TangentSpace P.model (P.proj (Fin.cast h i) s) [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ)
        (hω : ω ≠ 0), P.orientation.toFun (P.proj (Fin.cast h i) s) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then P.tangent (Fin.cast h i) s
            else P.tangent (Fin.cast h j) t) ↔
      D.localWrithe (D i s) = 1 := by
  have htan : ∀ i t, P.tangent (Fin.cast h i) t =
      mfderiv (𝓡 2) P.model φ (D i t) (deriv (D i) t) := fun i t =>
    tangent_cast_of_planeDiagram hproj i t (mdifferentiableAt_of_preservesAt (ho i t))
  have h1 : (P.tangent (Fin.cast h i) s : P.E) =
      mfderiv (𝓡 2) P.model φ (D i s) (deriv (D i) s) := htan i s
  have h2 : (P.tangent (Fin.cast h j) t : P.E) =
      mfderiv (𝓡 2) P.model φ (D i s) (deriv (D j) t) := by
    rw [htan j t, hx]
  refine (positivePair_congr_point (hproj i s) _ _).trans ?_
  rw [h1, h2]
  refine (positivePair_mfderiv_iff_of_preservesAt (ho i s) _ _).trans ?_
  refine (positivePair_euclidean_iff (D i s) (deriv (D i) s) (deriv (D j) t)).trans ?_
  rw [D.localWrithe_of_over hx (D.not_sameParam_of_over hov hun) hov]
  constructor
  · intro hpos
    rw [if_pos hpos]
  · intro h1
    by_contra hneg
    rw [if_neg hneg] at h1
    exact absurd h1 (by decide)

/-- If `φ` carries the plane diagram `D` to the projection of the link of `P`, injectively on `D`
and preserving orientation at the points of `D`, then the projection of the link of `P` is
regular: a plane diagram is generic. -/
theorem isRegular_of_planeDiagram
    (hinj : ∀ i j s t, φ (D i s) = φ (D j t) → D i s = D j t)
    (ho : ∀ i t, (Manifold.Orientation.euclidean 2).PreservesAt P.orientation φ (D i t))
    (hproj : ∀ i t, P.proj (Fin.cast h i) t = φ (D i t)) : P.IsRegular := by
  have hcast : ∀ i' : Fin P.n, ∃ i : Fin n, i' = Fin.cast h i := fun i' =>
    ⟨Fin.cast h.symm i', by simp⟩
  have htan : ∀ i t, P.tangent (Fin.cast h i) t =
      mfderiv (𝓡 2) P.model φ (D i t) (deriv (D i) t) := fun i t =>
    tangent_cast_of_planeDiagram hproj i t (mdifferentiableAt_of_preservesAt (ho i t))
  refine ⟨?_, ?_, ?_⟩
  · intro i' t
    obtain ⟨i, rfl⟩ := hcast i'
    obtain ⟨A, hA, -⟩ := ho i t
    rw [htan, ← hA]
    exact fun h0 => D.deriv_ne_zero i t (A.injective (h0.trans (map_zero A).symm))
  · intro i' j' k' s t u hij hjk
    obtain ⟨i, rfl⟩ := hcast i'
    obtain ⟨j, rfl⟩ := hcast j'
    obtain ⟨k, rfl⟩ := hcast k'
    rw [hproj, hproj] at hij hjk
    rcases D.no_triple (hinj _ _ _ _ hij) (hinj _ _ _ _ hjk) with hsp | hsp | hsp
    · exact Or.inl (height_eq_of_sameParam hsp)
    · exact Or.inr (Or.inl (height_eq_of_sameParam hsp))
    · exact Or.inr (Or.inr (height_eq_of_sameParam hsp))
  · intro i' j' s t hij hne
    obtain ⟨i, rfl⟩ := hcast i'
    obtain ⟨j, rfl⟩ := hcast j'
    rw [hproj, hproj] at hij
    have hx : D i s = D j t := hinj _ _ _ _ hij
    have hli := D.transversal hx fun hsp => hne (height_eq_of_sameParam hsp)
    obtain ⟨A, hA, -⟩ := ho i s
    have h4 : (![P.tangent (Fin.cast h i) s, P.tangent (Fin.cast h j) t] : Fin 2 → P.E) =
        (A : TangentSpace (𝓡 2) (D i s) →ₗ[ℝ] TangentSpace P.model (φ (D i s))) ∘
          ![deriv (D i) s, deriv (D j) t] := by
      funext k
      fin_cases k
      · exact (htan i s).trans (hA _).symm
      · have h5 : (P.tangent (Fin.cast h j) t : P.E) =
            mfderiv (𝓡 2) P.model φ (D i s) (deriv (D j) t) := by
          rw [htan j t, hx]
        exact h5.trans (hA _).symm
    have h5 := hli.map' (A : TangentSpace (𝓡 2) (D i s) →ₗ[ℝ]
      TangentSpace P.model (φ (D i s))) A.ker
    have h6 : LinearIndependent ℝ
        (![P.tangent (Fin.cast h i) s, P.tangent (Fin.cast h j) t] : Fin 2 → P.E) := by
      rw [h4]
      exact h5
    exact h6

/-- A link in a thickened surface that lies over a plane diagram has the Gauss diagrams of the
plane diagram, written out.  Let `φ` be a map from the plane to the surface of `P` which carries
each component of the plane diagram `D` to the projection of the component of the link of `P`
with the same label, is injective on `D`, and preserves orientation at the points of `D`, from the
standard orientation of the plane to the orientation of the surface; and let the overcrossing
branch at every double point of `D` be the branch whose point of the link is higher.  Then the
projection of `P` is regular and a Gauss diagram records its crossings, each arrow running from
the higher to the lower point with sign `1` exactly for a positive pair of projected tangent
vectors, if and only if it records the crossings of `D`, each arrow running from the overcrossing
to the undercrossing with sign `1` exactly at the crossings of local writhe `1`. -/
theorem gaussDiagram_iff_of_planeDiagram (D : Diagram.PlaneDiagram n) (P : SurfaceLink)
    (h : n = P.n) (φ : EuclideanSpace ℝ (Fin 2) → P.S)
    (hinj : ∀ i j s t, φ (D i s) = φ (D j t) → D i s = D j t)
    (ho : ∀ i t, (Manifold.Orientation.euclidean 2).PreservesAt P.orientation φ (D i t))
    (hproj : ∀ i t, P.proj (Fin.cast h i) t = φ (D i t))
    (hover : ∀ i j s t, D i s = D j t → ¬ Diagram.SameParam i j s t →
      (D.IsOver i s ↔ P.height (Fin.cast h j) t < P.height (Fin.cast h i) s))
    (G : GaussDiagramB n) :
    (P.IsRegular ∧
      ∃ (ends : Fin P.n → List (Fin (h ▸ G).arrows × Bool)) (θ : Fin (h ▸ G).arrows × Bool → ℝ),
        (∀ i, (h ▸ G).circle i = (ends i : Cycle (Fin (h ▸ G).arrows × Bool))) ∧
          (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
          (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
          (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
            (P.proj i (θ (a, false)) = P.proj j (θ (a, true)) ∧
                P.height j (θ (a, true)) < P.height i (θ (a, false))) ∧
              ((h ▸ G).sign a = 1 ↔
                ∃ (ω : TangentSpace P.model (P.proj i (θ (a, false)))
                    [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
                  P.orientation.toFun (P.proj i (θ (a, false))) = rayOfNeZero ℝ ω hω ∧
                    0 < ω fun k => if (k : ℕ) = 0 then P.tangent i (θ (a, false))
                      else P.tangent j (θ (a, true)))) ∧
          ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
            (P.proj i s = P.proj j t ∧ P.height j t < P.height i s) →
            ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) ↔
      ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
        (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
          (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
          (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
          (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
            (D i (θ (a, false)) = D j (θ (a, true)) ∧ D.IsOver i (θ (a, false)) ∧
                ¬ D.IsOver j (θ (a, true))) ∧
              (G.sign a = 1 ↔ D.localWrithe (D i (θ (a, false))) = 1)) ∧
          ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
            (D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t) →
            ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t := by
  have key := GaussDiagramB.exists_cast_of_crossings_iff h
    (cross := fun i s j t => D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t)
    (pos := fun i s _ _ => D.localWrithe (D i s) = 1)
    (cross' := fun i s j t => P.proj i s = P.proj j t ∧ P.height j t < P.height i s)
    (pos' := fun i s j t =>
      ∃ (ω : TangentSpace P.model (P.proj i s) [⋀^Fin (finrank ℝ P.E)]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        P.orientation.toFun (P.proj i s) = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then P.tangent i s else P.tangent j t)
    (crossing_cast_iff_of_planeDiagram hinj hproj hover)
    (fun _ _ _ _ hcr => positivePair_cast_iff_of_planeDiagram ho hproj hcr.1 hcr.2.1 hcr.2.2) G
  exact ⟨fun hP => key.mpr hP.2, fun hD => ⟨isRegular_of_planeDiagram hinj ho hproj, key.mp hD⟩⟩

end PlaneDiagram

end SurfaceLink

end Virtual
