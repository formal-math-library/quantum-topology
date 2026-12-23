/-
Systems of orientations for the triangles of the data of a triple diagram.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FloerTheory.TriangleSystems.Existence
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# Systems for the data of a triple diagram

Three families of circles of a diagram have systems of orientations for the tamed paths of their
pairs and one for the triangles of all tamed families.  With data for polygons they have systems for
the nearly symmetric paths and one for the triangles of all families over the triangle with given
paths at the vertices.  The degree of first corners can be made zero at one of them.

## Main definitions and results

* `StatementNotions.HaveTamedTriangles`, `StatementNotions.HaveTriangles`: systems of the pairs that
  have one for triangles.
* `StatementNotions.exists_tamed_systems`, `StatementNotions.exists_systems_of_data`: the systems.
-/

open scoped Manifold ContDiff
open FarFloer.ContactIndependence FloerTheory.TriangleSystems FloerAnalysis HeegaardFloer Set
open FarFloer.Signs
  (IsTamedTriangleFamily restrictPaths isTamedTriangleFamily_of_isTriangleFamily)
open FloerAnalysis.Orientation (IsTamedPath isTamedPath_of_isNearlySymmetricPathFor)

noncomputable section

namespace StatementNotions

section Restrict

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac 𝒥ab' 𝒥bc' 𝒥ac' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab' Tα Tβ} {obc : CoherentOrientation 𝒥bc' Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac' Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 𝒦' : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G G' : Set ↥(Tα ∩ Tβ)}

section Fewer

variable (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦' G') (hab : 𝒥ab ⊆ 𝒥ab')
  (hbc : 𝒥bc ⊆ 𝒥bc') (hac : 𝒥ac ⊆ 𝒥ac') (h𝒦 : 𝒦 ⊆ 𝒦') (hG : ∀ x ∈ G, o.degree x = 0)

/-- A system for triangles on fewer paths and families, for every set of first corners of degree
zero. -/
def restrictTriangles : TriangleOrientation (restrictPaths oab hab) (restrictPaths obc hbc)
    (restrictPaths oac hac) Jab Jbc Jac 𝒦 G :=
  have h := o.exists_isTriangleDegree.choose_spec
  have hcorner (x a) (h : o.toTriangleDeterminantOrientation.HasCornerLaw obc Jab Jbc Jac x a) :
      (o.toTriangleDeterminantOrientation.restrict h𝒦).HasCornerLaw (restrictPaths obc hbc) Jab Jbc
        Jac x a :=
    fun _ _ _ ψ φ K r r' b b' R hJ hK => h ψ φ K r r' b b' R (hbc hJ) (h𝒦 hK)
  .ofDegree (o.toTriangleDeterminantOrientation.restrict h𝒦)
    { of_framing := h.of_framing
      incoming := fun _ _ _ _ φ ψ K r' r b' b R hJ hK =>
        h.incoming φ ψ K r' r b' b R (hab hJ) (h𝒦 hK)
      outgoing := fun _ _ _ _ ψ φ K r r' b b' R hJ hK =>
        h.outgoing ψ φ K r r' b b' R (hac hJ) (h𝒦 hK)
      corner := fun x => hcorner x _ (h.corner x) }
    fun x hx => hcorner x 0 (hG x hx ▸ o.hasCornerLaw x)

include h𝒦 hG in
/-- A system for triangles is one on fewer paths and families. -/
theorem nonempty_triangleOrientation_restrict :
    Nonempty (TriangleOrientation (restrictPaths oab hab) (restrictPaths obc hbc)
      (restrictPaths oac hac) Jab Jbc Jac 𝒦 G) :=
  ⟨restrictTriangles o hab hbc hac h𝒦 hG⟩

/-- **The signed counts** of its families are the same. -/
theorem signedCount_restrictTriangles {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hK : K ∈ 𝒦)
    (P : TriangleClass Tα Tβ Tγ (x : X) y v → Prop) :
    (restrictTriangles o hab hbc hac h𝒦 hG).signedCount K x y v P = o.signedCount K x y v P := by
  classical
  have h : ∀ (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) u ε,
      (restrictTriangles o hab hbc hac h𝒦 hG).HasTriangleSign K ψ u ε ↔
        o.HasTriangleSign K ψ u ε := fun _ _ _ => and_congr_left fun _ => iff_of_true hK (h𝒦 hK)
  exact finsum_congr fun ψ => congrArg (fun F : _ → ℤ => if P ψ then
    ∑ᶠ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ, F u else 0) (funext fun u =>
      if_congr (h ψ u 1) rfl (if_congr (h ψ u (-1)) rfl rfl))

end Fewer

end Restrict

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}

/-- Systems of the three pairs that have one for the triangles of all tamed families, at all tamed
paths of the vertices and of degree zero at a given first corner. -/
def HaveTamedTriangles
    (oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
    (obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
    (oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))) :
    Prop :=
  ∀ Jab, IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) Jab →
    ∀ Jbc, IsTamedPath (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) Jbc →
      ∀ (Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
        (G : Set (N.Generator i j)), G.Subsingleton →
          Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac {K | IsTamedTriangleFamily
            (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) K}
            G)

/-- Systems of the three pairs that have one for triangles, at all nearly symmetric paths of the
vertices and of degree zero at a given first corner. -/
def HaveTriangles
    (oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
    (obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
    (oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))) :
    Prop :=
  ∀ Jab ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric,
    ∀ Jbc ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric,
      ∀ (Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))
        (G : Set (N.Generator i j)), G.Subsingleton →
          Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac (triangleFamilies
            (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) Δ.marked Δ.nearDiagonal
            Δ.metric Jab Jbc Jac) G)

/-- The nearly symmetric paths of the data are tamed for each pair. -/
theorem isTamedPath_of_mem (h : i ≠ j)
    {J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hJ : J ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric) :
    IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) J := by
  obtain ⟨-, -, -, hdiag, -, hV, hg⟩ := (Δ.pairData i j h).isData
  exact isTamedPath_of_isNearlySymmetricPathFor hdiag hg (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j)
    (fun k => (N.curve_isSmoothEmbedding i k).contMDiff.comp contMDiff_circleExp)
    (fun k => (N.curve_isSmoothEmbedding j k).contMDiff.comp contMDiff_circleExp) hV hJ

variable (N) in
/-- **Systems for a triple**, for all tamed paths and families. -/
theorem exists_tamed_systems (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    ∃ (oab : CoherentOrientation
          {J | IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) J}
          (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
      (obc : CoherentOrientation
          {J | IsTamedPath (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) J}
          (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
      (oac : CoherentOrientation
          {J | IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)) J}
          (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))),
      HaveTamedTriangles oab obc oac := by
  have hang : ∀ m k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => N.curve m k (Circle.exp θ) :=
    fun m k => (N.curve_isSmoothEmbedding m k).contMDiff.comp contMDiff_circleExp
  obtain ⟨oab, obc, oac, h⟩ := exists_systems N.d_pos (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) (N.transverse i j hij)
    (N.transverse j l hjl) (N.transverse i l hil) (hang i) (hang j) (hang l)
    (N.no_triple_point i j l hij hjl hil)
  refine ⟨oab, obc, oac, fun Jab hJab Jbc hJbc Jac G hG => ?_⟩
  obtain ⟨⟨o⟩, hpar⟩ := h Jab Jbc Jac hJab
  obtain ⟨g, hg⟩ := hpar hJbc
  rcases hG.eq_empty_or_singleton with rfl | ⟨q, rfl⟩
  · exact ⟨o⟩
  · obtain ⟨a, ha⟩ := o.exists_isTriangleDegree
    have h := isTriangleDegree_add ha hg (δ := fun _ => a q) fun _ _ _ _ _ _ _ => rfl
    refine ⟨.ofDegree _ h fun x hx => ?_⟩
    obtain rfl := mem_singleton_iff.1 hx
    exact CharTwo.add_self_eq_zero (a x) ▸ h.corner x

/-- **Systems for the data of a triple**, for sets of tamed paths of the three pairs. -/
theorem exists_systems_of_data (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : ∀ J ∈ 𝒥ab, IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) J)
    (hbc : ∀ J ∈ 𝒥bc, IsTamedPath (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) J)
    (hac : ∀ J ∈ 𝒥ac, IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)) J) :
    ∃ (oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
      (obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
      (oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))),
      HaveTriangles Δ oab obc oac := by
  have hang : ∀ m k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => N.curve m k (Circle.exp θ) :=
    fun m k => (N.curve_isSmoothEmbedding m k).contMDiff.comp contMDiff_circleExp
  obtain ⟨oab, obc, oac, h⟩ := exists_tamed_systems N hij hjl hil
  refine ⟨restrictPaths oab hab, restrictPaths obc hbc, restrictPaths oac hac,
    fun Jab hJab Jbc hJbc Jac G hG => ?_⟩
  obtain ⟨o⟩ := h Jab (isTamedPath_of_mem Δ hij hJab) Jbc (isTamedPath_of_mem Δ hjl hJbc) Jac G hG
  exact nonempty_triangleOrientation_restrict o _ _ _ (fun K hK =>
    isTamedTriangleFamily_of_isTriangleFamily (N.isCurveFamily_curve i) (N.isCurveFamily_curve j)
      (N.isCurveFamily_curve l) (hang i) (hang j) (hang l) hK.choose_spec) o.degree_eq_zero

end StatementNotions

end
