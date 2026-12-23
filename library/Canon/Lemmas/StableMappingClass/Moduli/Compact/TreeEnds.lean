/-
The bodies and the ends of a cluster tree of branch values.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.ClusterEdge

/-!
# The ends of a cluster tree

The bodies of a cluster tree of branch values are compact surfaces with ends.  An end is at
infinity of a body other than the largest, or at a child with two or more points, or else it is a
cap: at infinity of the largest body or at a child with one point.  The ends of the first two
sorts are to be joined in pairs by necks, the caps filled by discs.

## Main definitions

* `StableMappingClass.Moduli.ClusterBodies`: compact surfaces for all bodies, with their maps.
* `StableMappingClass.Moduli.ClusterBodies.IsUpperEnd`,
  `StableMappingClass.Moduli.ClusterBodies.IsLowerEnd`: the two sides of the necks.
* `StableMappingClass.Moduli.ClusterBodies.IsTreePieces`: necks and discs at one member.

## Main results

* `StableMappingClass.Moduli.IsBranchedFamily.nonempty_clusterBodies`
-/

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {α : Type*} {g n m : ℕ}

/-- The clusters with two or more points. -/
abbrev Cluster.Body (l : Ultrafilter α) (z : Fin m → α → ℂ) : Type :=
  {S : Finset (Fin m) // Cluster.IsCluster l z S ∧ 1 < S.card}

open Cluster

/-- A compact surface for every body of the cluster tree of a branched family, with its ends,
function and maps. -/
structure ClusterBodies (D : α → StableNodalCurve g n) (f : ∀ a, (D a).carrier → ℂ)
    (P : ∀ a, Finset (D a).carrier) (z : Fin m → α → ℂ) (d : ℕ) (l : Ultrafilter α) (δ : ℝ) where
  /-- The surface of a body. -/
  carrier : Body l z → Type
  /-- The topology of the surface. -/
  [topologicalSpace : ∀ S, TopologicalSpace (carrier S)]
  /-- The charts of the surface. -/
  [chartedSpace : ∀ S, ChartedSpace ℂ (carrier S)]
  [riemannSurface : ∀ S, RiemannSurface (carrier S)]
  [compactSpace : ∀ S, CompactSpace (carrier S)]
  /-- Its function. -/
  fn : ∀ S, carrier S → ℂ
  /-- The number of its ends. -/
  size : Body l z → ℕ
  /-- The labels of its ends. -/
  label : ∀ S : Body l z, Fin (size S) → Option (children l z S.1)
  /-- The degrees of its ends. -/
  deg : ∀ S : Body l z, Fin (size S) → ℕ
  /-- The coordinates at its ends. -/
  chart : ∀ S : Body l z, Fin (size S) → OpenPartialHomeomorph (carrier S) ℂ
  /-- Its maps into the family. -/
  map : ∀ (S : Body l z) (a : α), carrier S → offFinset (P a)
  /-- The degrees are between one and the number of sheets. -/
  deg_mem : ∀ S b, 0 < deg S b ∧ deg S b ≤ d
  /-- The coordinates are charts onto the unit disc. -/
  chart_mem : ∀ S b, chart S b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (carrier S) ∧
    (chart S b).target = ball 0 1
  /-- The discs of the ends are disjoint. -/
  chart_disjoint : ∀ S, Pairwise (Disjoint on fun b => (chart S b).source)
  /-- Off the centres the function is regular. -/
  fn_regular : ∀ S, ∀ x, x ∉ range (fun b => (chart S b).symm 0) →
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fn S) x
  /-- In the discs it is the parameter of the end. -/
  fn_chart : ∀ S b, ∀ u ∈ ring 0 1, fn S ((chart S b).symm u) =
    endValue (childPoint l z S.1) (fun _ => δ) (1 / δ) (label S b) (u ^ deg S b)
  /-- Every label has all the sheets. -/
  sum_deg : ∀ S c, ∑ b with label S b = c, deg S b = d
  /-- Eventually the maps are almost conformal maps of bodies. -/
  eventually_map : ∀ S, ∀ ε > (0 : ℝ), ∀ᶠ a in l,
    IsBodyMap (X := carrier S) (E := offFinset (P a)) (childCenter l z S.1 a) δ (1 / δ)
      (bodyRadius d) d (label S) (deg S) (chart S)
      (fun x => Cluster.coord z S.1 a (f a x)) (map S a) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun x => (map S a x : (D a).carrier))
      {x | ∀ b, x ∉ (chart S b).symm '' closedBall 0 (1 / 4)} ∧
    HasDilatationLE (fun x => (map S a x : (D a).carrier))
      {x | ∀ b, x ∉ (chart S b).symm '' closedBall 0 (1 / 4)} ε ∧
    (fun x => (map S a x : (D a).carrier)) '' (⋃ b, (chart S b).source)ᶜ =
      {y | y ∉ P a ∧ f a y ∈ body l z δ S.1 a}

variable {D : α → StableNodalCurve g n} {f : ∀ a, (D a).carrier → ℂ}
  {P : ∀ a, Finset (D a).carrier} {z : Fin m → α → ℂ} {d : ℕ} {l : Ultrafilter α} {δ : ℝ}

instance (B : ClusterBodies D f P z d l δ) (S : Body l z) : TopologicalSpace (B.carrier S) :=
  B.topologicalSpace S

instance (B : ClusterBodies D f P z d l δ) (S : Body l z) : ChartedSpace ℂ (B.carrier S) :=
  B.chartedSpace S

instance (B : ClusterBodies D f P z d l δ) (S : Body l z) : RiemannSurface (B.carrier S) :=
  B.riemannSurface S

instance (B : ClusterBodies D f P z d l δ) (S : Body l z) : CompactSpace (B.carrier S) :=
  B.compactSpace S

/-- A branched family has surfaces for all bodies of its cluster tree. -/
theorem IsBranchedFamily.nonempty_clusterBodies (hf : IsBranchedFamily D f P z d)
    (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a) (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖) :
    Nonempty (ClusterBodies D f P z d l δ) := by
  choose X tX cX rX hX φ M o k e h hk he hed hφ hφe hsum hev using
    fun S : Body l z => hf.exists_clusterBody l hz hδ hδ' hsep S.2.1 S.2.2
  exact ⟨{ carrier := X, topologicalSpace := tX, chartedSpace := cX, riemannSurface := rX
           compactSpace := hX, fn := φ, size := M, label := o, deg := k, chart := e, map := h
           deg_mem := hk, chart_mem := he, chart_disjoint := hed, fn_regular := hφ
           fn_chart := hφe, sum_deg := hsum, eventually_map := hev }⟩

namespace ClusterBodies

variable (B : ClusterBodies D f P z d l δ)

/-- The ends of all bodies. -/
abbrev End : Type := Σ S : Body l z, Fin (B.size S)

/-- An end at a child with two or more points. -/
def IsUpperEnd (s : B.End) : Prop :=
  ∃ T, B.label s.1 s.2 = some T ∧ 1 < T.1.card

/-- An end at infinity of a body other than the largest. -/
def IsLowerEnd (s : B.End) : Prop :=
  B.label s.1 s.2 = none ∧ s.1.1 ≠ Finset.univ

/-- The inner radius of the neck at an upper end, in its coordinate. -/
def endModulus (s : B.End) (a : α) : ℝ :=
  (B.label s.1 s.2).elim 0 fun T =>
    neckModulus z δ s.1.1 T.1 a ^ ((B.deg s.1 s.2 : ℝ)⁻¹)

/-- Where the piece at an end is parametrised: an annulus at an upper end, else the disc. -/
def endDomain (s : B.End) (a : α) : Set ℂ :=
  {u | u ∈ ball (0 : ℂ) 1 ∧ (B.IsUpperEnd s → B.endModulus s a < ‖u‖)}

/-- At `a` the parametrised pieces `Γ` at the upper ends and the caps are disjoint, avoid the
parts over the bodies and fill what is left of the curve; the maps of the bodies read each in the
coordinate of its end and, turned by `η`, that of the neck of `π c` at the lower end `c`; the
marks are centres of caps. -/
structure IsTreePieces (π : {s // B.IsLowerEnd s} ≃ {s // B.IsUpperEnd s})
    (η : {s // B.IsLowerEnd s} → ℂ) (mk : Fin n → B.End) (a : α)
    (Γ : B.End → ℂ → (D a).carrier) : Prop where
  /-- The two sides of a neck have one degree and differ by a root of unity of that order. -/
  deg_eq : ∀ c, B.deg (π c).1.1 (π c).1.2 = B.deg c.1.1 c.1.2 ∧ η c ^ B.deg c.1.1 c.1.2 = 1
  /-- The pieces are parametrised by local diffeomorphisms. -/
  regular : ∀ s, ¬B.IsLowerEnd s → ∀ u ∈ B.endDomain s a,
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Γ s) u
  /-- The parametrisations are injective. -/
  injOn : ∀ s, ¬B.IsLowerEnd s → InjOn (Γ s) (B.endDomain s a)
  /-- The pieces are disjoint. -/
  disjoint : ∀ s s', ¬B.IsLowerEnd s → ¬B.IsLowerEnd s' → s ≠ s' →
    Disjoint (Γ s '' B.endDomain s a) (Γ s' '' B.endDomain s' a)
  /-- They avoid the parts over the bodies. -/
  notMem_body : ∀ s, ¬B.IsLowerEnd s → ∀ u ∈ B.endDomain s a, ∀ S : Body l z,
    Γ s u ∈ P a ∨ f a (Γ s u) ∉ body l z δ S.1 a
  /-- With the parts over the bodies they fill the curve. -/
  cover : ∀ y, (∃ S : Body l z, y ∉ P a ∧ f a y ∈ body l z δ S.1 a) ∨
    ∃ s, ¬B.IsLowerEnd s ∧ y ∈ Γ s '' B.endDomain s a
  /-- The maps read the pieces at their ends. -/
  map_eq : ∀ s, ¬B.IsLowerEnd s → ∀ u ∈ ring (1 / 4) 1,
    (B.map s.1 a ((B.chart s.1 s.2).symm u) : (D a).carrier) = Γ s u
  /-- They read the necks at the lower ends. -/
  map_eq_lower : ∀ c, ∀ w ∈ ring (1 / 4) 1,
    (B.map c.1.1 a ((B.chart c.1.1 c.1.2).symm w) : (D a).carrier) =
      Γ (π c).1 ((B.endModulus (π c).1 a : ℂ) / (η c * w))
  /-- The marks are centres of caps. -/
  mark_eq : ∀ i, ¬B.IsUpperEnd (mk i) ∧ ¬B.IsLowerEnd (mk i) ∧ Γ (mk i) 0 = (D a).mark i

end ClusterBodies

end StableMappingClass.Moduli
