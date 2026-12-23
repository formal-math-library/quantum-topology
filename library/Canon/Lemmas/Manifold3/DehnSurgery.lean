/-
First properties of Dehn surgery along tubes: the surgery curves, coprimality of the coefficients,
the trivial surgery, independence of the sign of a coefficient pair.
-/
import Canon.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.TubeFilling
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Manifold3.DehnFillingBoundary

/-!
# Lemmas on Dehn surgery

Let `T : Knot.Tube L` be a tubular neighbourhood of a link in a 3-manifold `M`.

* `Manifold3.tubeCurve_exp`: the surgery curve at `e^{iθ}` is `T i (q θ, e^{i p θ})`; it lies on
  the boundary torus, in the exterior, and is continuous; for `1/0` it is the meridian and for
  `0/1` the parallel of the tube.
* `Manifold3.injective_tubeCurve_iff`: the surgery curve is simple exactly if `p`, `q` are
  coprime; `Manifold3.IsDehnSurgery.isCoprime`: surgery needs coprime coefficients.
* `Manifold3.isDehnSurgery_iff`: the relation with the surgery curves written out;
  `Manifold3.IsDehnSurgery.exists_via`, `Manifold3.IsDehnSurgeryVia.isDehnSurgery`,
  `Manifold3.isDehnSurgery_iff_exists_via`: the relation in terms of gluing maps;
  `Manifold3.IsDehnSurgery.isTopologicalManifold_exterior`: it needs the exterior of the link to
  be a 3-manifold.
* `Manifold3.isDehnSurgery_one_zero`: the surgery with all coefficients `1/0` gives back `M`.
* `Manifold3.IsDehnSurgery.of_neg`: the pairs `(p, q)` and `(-p, -q)` give the same surgery.
* `Manifold3.exists_isDehnSurgery_iff`: in a second countable Hausdorff manifold the surgery
  exists exactly for coprime coefficients.

The exterior of the link is a 3-manifold with boundary when `M` is Hausdorff and second countable
(`Knot.Tube.isTopologicalManifold_exterior`); the statements that produce a surgery assume this.

The facts about the curves themselves are proved in `Canon.Lemmas.Knot.TubeSlope` and
`Canon.Lemmas.Manifold3.TubeFilling`, which do not depend on the definition of Dehn surgery.
-/

open scoped Manifold
open Set Metric

universe u

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The surgery curve at `e^{iθ}` is the point `T i (q θ, e^{i p θ})`, whatever the real number
`θ`: the choice of the angle in the definition of `tubeCurve` does not matter. -/
theorem tubeCurve_exp (T : Knot.Tube L) (i : Fin n) (p q : ℤ) (θ : ℝ) :
    tubeCurve T i p q (Circle.exp θ) =
      T i (q * θ, Complex.exp ((p * θ : ℝ) * Complex.I)) :=
  T.slope_exp i p q θ

/-- The surgery curve starts at the point `T i (0, 1)` of the boundary torus. -/
theorem tubeCurve_one (T : Knot.Tube L) (i : Fin n) (p q : ℤ) :
    tubeCurve T i p q 1 = T i (0, 1) := by
  simp [tubeCurve]

/-- The surgery curve lies on the boundary torus. -/
theorem tubeCurve_mem_boundaryTorus (T : Knot.Tube L) (i : Fin n) (p q : ℤ) (u : Circle) :
    tubeCurve T i p q u ∈ T.boundaryTorus i :=
  T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩

/-- The surgery curve lies in the exterior of the link. -/
theorem tubeCurve_mem_exterior (T : Knot.Tube L) (i : Fin n) (p q : ℤ) (u : Circle) :
    tubeCurve T i p q u ∈ T.exterior :=
  T.boundaryTorus_subset_exterior i (tubeCurve_mem_boundaryTorus T i p q u)

/-- The surgery curve is continuous. -/
theorem continuous_tubeCurve (T : Knot.Tube L) (i : Fin n) (p q : ℤ) :
    Continuous (tubeCurve T i p q) :=
  T.continuous_slope i p q

/-- The surgery curve of coefficient `1/0` is the meridian of the tube. -/
theorem tubeCurve_one_zero_exp (T : Knot.Tube L) (i : Fin n) (θ : ℝ) :
    tubeCurve T i 1 0 (Circle.exp θ) = T.meridian i 0 θ := by
  rw [tubeCurve_exp]
  simp [Knot.Tube.meridian]

/-- The surgery curve of coefficient `0/1` is the parallel of the tube. -/
theorem tubeCurve_zero_one_exp (T : Knot.Tube L) (i : Fin n) (θ : ℝ) :
    tubeCurve T i 0 1 (Circle.exp θ) = T.parallel i 0 θ := by
  rw [tubeCurve_exp]
  simp [Knot.Tube.parallel]

/-- Reversing the direction of the surgery curve amounts to changing the signs of both
coefficients. -/
theorem tubeCurve_neg (T : Knot.Tube L) (i : Fin n) (p q : ℤ) (u : Circle) :
    tubeCurve T i (-p) (-q) u = tubeCurve T i p q u⁻¹ :=
  T.slope_neg i p q u

/-- The surgery curve is a simple closed curve exactly if the two coefficients are coprime. -/
theorem injective_tubeCurve_iff (T : Knot.Tube L) (i : Fin n) (p q : ℤ) :
    Function.Injective (tubeCurve T i p q) ↔ IsCoprime p q :=
  T.injective_slope_iff i p q

/-- The surgery curves, as curves in the exterior: the curves of the definition of
`IsDehnSurgery` exist and are unique. -/
theorem existsUnique_tubeCurve (T : Knot.Tube L) (p q : Fin n → ℤ) :
    ∃! c : Fin n → Circle → T.exterior, ∀ i u, (c i u : M) = tubeCurve T i (p i) (q i) u := by
  refine ⟨fun i u => ⟨tubeCurve T i (p i) (q i) u, tubeCurve_mem_exterior T i (p i) (q i) u⟩,
    fun i u => rfl, fun c hc => ?_⟩
  funext i u
  exact Subtype.ext (hc i u)

/-- Dehn surgery, with the surgery curves written out as curves in the exterior. -/
theorem isDehnSurgery_iff (T : Knot.Tube L) (p q : Fin n → ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T p q W ↔
      IsDehnFilling T.exterior (fun i => Subtype.val ⁻¹' T.boundaryTorus i)
        (fun i u => ⟨tubeCurve T i (p i) (q i) u, tubeCurve_mem_exterior T i (p i) (q i) u⟩)
        W := by
  constructor
  · rintro ⟨c, hc, h⟩
    have : c = fun i u =>
        ⟨tubeCurve T i (p i) (q i) u, tubeCurve_mem_exterior T i (p i) (q i) u⟩ := by
      funext i u
      exact Subtype.ext (hc i u)
    rwa [this] at h
  · intro h
    exact ⟨_, fun i u => rfl, h⟩

/-- The result of a Dehn surgery comes with gluing maps: some maps of the exterior and of solid
tori into `W` exhibit it as the result of the surgery. -/
theorem IsDehnSurgery.exists_via {T : Knot.Tube L} {p q : Fin n → ℤ} {W : Type*}
    [TopologicalSpace W] (h : IsDehnSurgery T p q W) :
    ∃ j g, IsDehnSurgeryVia T p q (W := W) j g := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨j, g, h⟩ := h.exists_gluing
  exact ⟨j, g, c, hc, h⟩

/-- The exterior of a link on which a Dehn surgery is possible is a 3-manifold with boundary. -/
theorem IsDehnSurgery.isTopologicalManifold_exterior {T : Knot.Tube L} {p q : Fin n → ℤ}
    {W : Type*} [TopologicalSpace W] (h : IsDehnSurgery T p q W) :
    TopManifold.IsTopologicalManifold 3 T.exterior := by
  obtain ⟨c, -, h⟩ := h
  exact h.isTopologicalManifold

/-- Gluing maps of a Dehn surgery exhibit their target as the result of the surgery, as soon as
the exterior of the link is a 3-manifold with boundary: the boundary tori of the tube are then
components of its boundary. -/
theorem IsDehnSurgeryVia.isDehnSurgery_of_isTopologicalManifold {T : Knot.Tube L}
    {p q : Fin n → ℤ} {W : Type*} [TopologicalSpace W] {j : T.exterior → W}
    {g : Fin n → closedBall (0 : ℂ) 1 × Circle → W} (h : IsDehnSurgeryVia T p q j g)
    (hN : TopManifold.IsTopologicalManifold 3 T.exterior) : IsDehnSurgery T p q W := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, h.isDehnFilling_of_subset_boundary hN fun _ _ hy => T.mem_boundary_exterior hy⟩

/-- In a second countable Hausdorff manifold, gluing maps of a Dehn surgery exhibit their target
as the result of the surgery: the exterior of the link is a 3-manifold and the boundary tori of
the tube are components of its boundary. -/
theorem IsDehnSurgeryVia.isDehnSurgery [T2Space M] [SecondCountableTopology M] {T : Knot.Tube L}
    {p q : Fin n → ℤ} {W : Type*} [TopologicalSpace W] {j : T.exterior → W}
    {g : Fin n → closedBall (0 : ℂ) 1 × Circle → W} (h : IsDehnSurgeryVia T p q j g) :
    IsDehnSurgery T p q W :=
  h.isDehnSurgery_of_isTopologicalManifold T.isTopologicalManifold_exterior

/-- Dehn surgery in terms of gluing maps: in a second countable Hausdorff manifold, `W` is the
result of the surgery exactly if some maps of the exterior and of solid tori into `W` exhibit it
as such. -/
theorem isDehnSurgery_iff_exists_via [T2Space M] [SecondCountableTopology M] (T : Knot.Tube L)
    (p q : Fin n → ℤ) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T p q W ↔ ∃ j g, IsDehnSurgeryVia T p q (W := W) j g :=
  ⟨fun h => h.exists_via, fun ⟨_, _, h⟩ => h.isDehnSurgery⟩

/-- Dehn surgery is only possible with coprime coefficients `p i`, `q i`: otherwise the surgery
curve is not a simple closed curve. -/
theorem IsDehnSurgery.isCoprime {T : Knot.Tube L} {p q : Fin n → ℤ} {W : Type*}
    [TopologicalSpace W] (h : IsDehnSurgery T p q W) (i : Fin n) : IsCoprime (p i) (q i) := by
  obtain ⟨c, hc, -, -, j, g, -, hg, -, -, -, -, hm⟩ := h
  refine (injective_tubeCurve_iff T i (p i) (q i)).1 fun u v huv => ?_
  have h1 : c i u = c i v := Subtype.ext (by rw [hc, hc, huv])
  have h2 : g i (solidTorusMeridian u) = g i (solidTorusMeridian v) := by rw [hm, hm, h1]
  have h3 : solidTorusMeridian u = solidTorusMeridian v := (hg i).injective h2
  exact Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h3)

/-- The trivial surgery: in a second countable Hausdorff manifold, Dehn surgery with all
coefficients `1/0`, which glues each solid torus back with its meridian on the meridian of the
tube, gives back the manifold itself. -/
theorem isDehnSurgery_one_zero [T2Space M] [SecondCountableTopology M] (T : Knot.Tube L) :
    IsDehnSurgery T (fun _ => 1) (fun _ => 0) M :=
  (isDehnSurgery_iff T _ _ M).2 (T.isDehnFilling_meridian _ fun i u => by simp [tubeCurve])

/-- A surgery coefficient is a slope, a curve without direction: changing the signs of both
`p i` and `q i`, for some of the components, does not change the result of the surgery. -/
theorem IsDehnSurgery.of_neg {T : Knot.Tube L} {p q p' q' : Fin n → ℤ} {W : Type*}
    [TopologicalSpace W] (h : IsDehnSurgery T p q W)
    (hpq : ∀ i, (p' i = p i ∧ q' i = q i) ∨ (p' i = -p i ∧ q' i = -q i)) :
    IsDehnSurgery T p' q' W := by
  rw [isDehnSurgery_iff] at h ⊢
  refine h.of_inv_curve fun i => ?_
  rcases hpq i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    funext u
    exact Subtype.ext (show tubeCurve T i (p' i) (q' i) u = tubeCurve T i (p i) (q i) u by
      rw [h1, h2])
  · right
    funext u
    exact Subtype.ext (show tubeCurve T i (p' i) (q' i) u = tubeCurve T i (p i) (q i) u⁻¹ by
      rw [h1, h2, tubeCurve_neg])

/-- Existence of Dehn surgery: in a second countable Hausdorff manifold, for coprime coefficients
`p i`, `q i`, some space is obtained by the Dehn surgery on the link with these coefficients. -/
theorem exists_isDehnSurgery {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [SecondCountableTopology M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) {p q : Fin n → ℤ} (h : ∀ i, IsCoprime (p i) (q i)) :
    ∃ (W : Type u) (_ : TopologicalSpace W), IsDehnSurgery T p q W := by
  obtain ⟨W, tW, hW⟩ := T.exists_isDehnFilling_slope h
  exact ⟨W, tW, (isDehnSurgery_iff T p q W).2 (hW _ fun i u => rfl)⟩

/-- In a second countable Hausdorff manifold, the Dehn surgery on a link with coefficients
`p i / q i` exists exactly if each `p i` is coprime to `q i`. -/
theorem exists_isDehnSurgery_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [SecondCountableTopology M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) (p q : Fin n → ℤ) :
    (∃ (W : Type u) (_ : TopologicalSpace W), IsDehnSurgery T p q W) ↔
      ∀ i, IsCoprime (p i) (q i) :=
  ⟨fun ⟨_, _, hW⟩ i => hW.isCoprime i, exists_isDehnSurgery T⟩

end Manifold3
