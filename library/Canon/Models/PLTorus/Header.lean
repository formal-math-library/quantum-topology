import Canon.Models.LagrangianTorus.Base
import Canon.Topology.ThreeManifold.Lagrangian.IntersectionLaw
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion


open FirstHomology Geometry Geometry.SimplicialComplex LagrangianTorusModel

noncomputable section

namespace PLTorusModel

section Law

variable {X : Type} [TopologicalSpace X] (P : PLManifold 2 X)

def segPth (s : Finset (EuclideanSpace ℝ (Fin P.N))) (hs : s ∈ P.complex.faces)
    (x y : EuclideanSpace ℝ (Fin P.N)) (hx : x ∈ convexHull ℝ (s : Set _))
    (hy : y ∈ convexHull ℝ (s : Set _)) : Pth X :=
  have hm : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → AffineMap.lineMap x y t ∈ P.complex.space :=
    fun t ht => P.complex.convexHull_subset_space hs ((convex_convexHull ℝ _).lineMap_mem hx hy ht)
  ⟨_, _, { toFun := fun t => P.homeo ⟨AffineMap.lineMap x y (t : ℝ), hm t t.2⟩
           continuous_toFun := P.homeo.continuous.comp (Continuous.subtype_mk
             ((AffineMap.lineMap_continuous).comp continuous_subtype_val) _)
           source' := by simp only [Set.Icc.coe_zero, AffineMap.lineMap_apply_zero]; rfl
           target' := by simp only [Set.Icc.coe_one, AffineMap.lineMap_apply_one]; rfl }⟩

def Edge : Type := {pq : EuclideanSpace ℝ (Fin P.N) × EuclideanSpace ℝ (Fin P.N) //
  ∃ s ∈ P.complex.faces, s.card = 2 ∧ pq.1 ∈ s ∧ pq.2 ∈ s ∧ pq.1 ≠ pq.2}

def DualEdge : Type := {tt : Finset (EuclideanSpace ℝ (Fin P.N)) × Finset _ //
  tt.1 ∈ P.complex.faces ∧ tt.2 ∈ P.complex.faces ∧ tt.1.card = 3 ∧ tt.2.card = 3 ∧
    (tt.1 ∩ tt.2).card = 2}

def bary (s : Finset (EuclideanSpace ℝ (Fin P.N))) : EuclideanSpace ℝ (Fin P.N) :=
  s.centerMass (fun _ => (1 : ℝ)) id

lemma bary_mem {s t : Finset (EuclideanSpace ℝ (Fin P.N))} (h : s ⊆ t) (hs : s.Nonempty) :
    bary P s ∈ convexHull ℝ (t : Set _) :=
  convexHull_mono (by exact_mod_cast h) (s.centerMass_id_mem_convexHull (fun _ _ => zero_le_one)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hs.card_pos))

def edgePth (e : Edge P) : Pth X :=
  segPth P _ e.2.choose_spec.1 _ _ (subset_convexHull ℝ _ e.2.choose_spec.2.2.1)
    (subset_convexHull ℝ _ e.2.choose_spec.2.2.2.1)

def dualChain (f : DualEdge P) : Pth X →₀ ℝ :=
  have h0 : (f.1.1 ∩ f.1.2).Nonempty := Finset.card_pos.1 (by rw [f.2.2.2.2.2]; norm_num)
  have h1 : f.1.1.Nonempty := Finset.card_pos.1 (by rw [f.2.2.2.1]; norm_num)
  have h2 : f.1.2.Nonempty := Finset.card_pos.1 (by rw [f.2.2.2.2.1]; norm_num)
  Finsupp.single (segPth P _ f.2.1 _ _ (bary_mem P subset_rfl h1)
      (bary_mem P Finset.inter_subset_left h0)) 1 +
    Finsupp.single (segPth P _ f.2.2.1 _ _ (bary_mem P Finset.inter_subset_right h0)
      (bary_mem P subset_rfl h2)) 1

def edgeSing (c : Edge P →₀ ℝ) : Pth X →₀ ℝ := Finsupp.mapDomain (edgePth P) c

def dualSing (d : DualEdge P →₀ ℝ) : Pth X →₀ ℝ := d.sum fun f r => r • dualChain P f

variable (o : P.complex.Orientation 2)

open scoped Classical in
def crossSign (e : Edge P) (f : DualEdge P) : ℝ :=
  if f.1.1 ∩ f.1.2 = {e.1.1, e.1.2} then
    ∑ a ∈ f.1.2 \ {e.1.1, e.1.2}, (o.toFun ![e.1.1, e.1.2, a] : ℝ) else 0

def crossing (c : Edge P →₀ ℝ) (d : DualEdge P →₀ ℝ) : ℝ :=
  c.sum fun e r => d.sum fun f s => r * s * crossSign P o e f

def IsPLIntersectionForm (ω : LinearMap.BilinForm ℝ (realH1 X)) : Prop :=
  ∀ (c : Edge P →₀ ℝ) (hc : edgeSing P c ∈ Zc ℝ X)
    (d : DualEdge P →₀ ℝ) (hd : dualSing P d ∈ Zc ℝ X),
    ω (Singular.kap ℝ X ⟨_, hc⟩) (Singular.kap ℝ X ⟨_, hd⟩) = crossing P o c d

def edgeBdry (c : Edge P →₀ ℝ) : EuclideanSpace ℝ (Fin P.N) →₀ ℝ :=
  c.sum fun e r => Finsupp.single e.1.2 r - Finsupp.single e.1.1 r

def dualBdry (d : DualEdge P →₀ ℝ) : Finset (EuclideanSpace ℝ (Fin P.N)) →₀ ℝ :=
  d.sum fun f r => Finsupp.single f.1.2 r - Finsupp.single f.1.1 r

open scoped Classical in
def IsTriangleBoundary (t : Finset (EuclideanSpace ℝ (Fin P.N))) (c : Edge P →₀ ℝ) : Prop :=
  ∀ e : Edge P, c e =
    if e.1.1 ∈ t ∧ e.1.2 ∈ t ∧ ∃ a ∈ t, o.toFun ![e.1.1, e.1.2, a] = 1 then 1 else 0

open scoped Classical in
def IsVertexLoop (v : EuclideanSpace ℝ (Fin P.N)) (d : DualEdge P →₀ ℝ) : Prop :=
  ∀ f : DualEdge P, d f =
    if v ∈ f.1.1 ∩ f.1.2 ∧ ∃ q ∈ f.1.1 ∩ f.1.2, ∃ a ∈ f.1.2, o.toFun ![v, q, a] = 1 then 1 else 0

end Law

def EdgeCycleGoal : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (P : PLManifold 2 X) (c : Edge P →₀ ℝ),
    edgeSing P c ∈ Zc ℝ X ↔ edgeBdry P c = 0

def DualCycleGoal : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (P : PLManifold 2 X) (d : DualEdge P →₀ ℝ),
    dualSing P d ∈ Zc ℝ X ↔ dualBdry P d = 0

def TriangleVanishGoal : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (P : PLManifold 2 X) (o : P.complex.Orientation 2)
    (t : Finset (EuclideanSpace ℝ (Fin P.N))), t ∈ P.complex.faces → t.card = 3 →
    ∀ c, IsTriangleBoundary P o t c → ∀ d, dualSing P d ∈ Zc ℝ X → crossing P o c d = 0

def VertexVanishGoal : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (P : PLManifold 2 X) (o : P.complex.Orientation 2)
    (v : EuclideanSpace ℝ (Fin P.N)),
    (∀ s ∈ P.complex.faces, v ∈ s → s.card = 2 →
      {t | t ∈ P.complex.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) →
    ∀ d, IsVertexLoop P o v d → ∀ c, edgeSing P c ∈ Zc ℝ X → crossing P o c d = 0

def PolygonSphereGoal (k : ℕ) : Prop :=
  ∀ (N : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin N)) (_ : Function.Injective v)
    (hind : AffineIndependent ℝ (Subtype.val : (⋃ s ∈
      ((AbstractSimplicialComplex.ofSimpleGraph
        (SimpleGraph.cycleGraph k)).toPreAbstractSimplicialComplex.map v).faces,
        (s : Set (EuclideanSpace ℝ (Fin N)))) → EuclideanSpace ℝ (Fin N))),
    (SimplicialComplex.ofAffineIndependent _ hind).IsCombinatorialSphere 1

abbrev Circ : Type := {x : Fin 3 → ℝ // x ∈ stdSimplex ℝ (Fin 3) ∧ ∃ i, x i = 0}

def IsAngle (θ : Circ ≃ₜ T) : Prop :=
  ∀ (j : Fin 3) (t : ℝ) (x : Circ), t ∈ Set.Icc (0 : ℝ) 1 →
    x.1 = AffineMap.lineMap (Pi.single j 1 : Fin 3 → ℝ) (Pi.single (j + 1) 1) t →
    θ x = (((((j : ℕ) : ℝ) + t) / 3 : ℝ) : T)

def CircleGoal : Prop := ∃ θ : Circ ≃ₜ T, IsAngle θ


abbrev Vtx : Type := Fin 3 × Fin 3

def lowTri (v : Vtx) : Finset Vtx := {v, (v.1 + 1, v.2), (v.1 + 1, v.2 + 1)}

def upTri (v : Vtx) : Finset Vtx := {v, (v.1, v.2 + 1), (v.1 + 1, v.2 + 1)}

def hEdge (v : Vtx) : Finset Vtx := {v, (v.1 + 1, v.2)}

def vEdge (v : Vtx) : Finset Vtx := {v, (v.1, v.2 + 1)}

def dEdge (v : Vtx) : Finset Vtx := {v, (v.1 + 1, v.2 + 1)}

def triangles : Finset (Finset Vtx) := Finset.univ.image lowTri ∪ Finset.univ.image upTri

def edges : Finset (Finset Vtx) :=
  Finset.univ.image hEdge ∪ Finset.univ.image vEdge ∪ Finset.univ.image dEdge

def faceTable : Finset (Finset Vtx) :=
  Finset.univ.image (fun v : Vtx => ({v} : Finset Vtx)) ∪ edges ∪ triangles

def linkTable (v : Vtx) : Finset (Finset Vtx) :=
  faceTable.filter fun u => v ∉ u ∧ insert v u ∈ faceTable

def hexagon (v : Vtx) : Fin 6 → Vtx :=
  ![(v.1 + 1, v.2), (v.1 + 1, v.2 + 1), (v.1, v.2 + 1), (v.1 - 1, v.2), (v.1 - 1, v.2 - 1),
    (v.1, v.2 - 1)]

theorem card_triangles : triangles.card = 18 := by decide

theorem card_edges : edges.card = 27 := by decide

theorem euler : (Fintype.card Vtx : ℤ) - edges.card + triangles.card = 0 := by decide

theorem card_faces : (∀ t ∈ triangles, t.card = 3) ∧ ∀ e ∈ edges, e.card = 2 := by
  decide +kernel

theorem faceTable_down : ∀ u ∈ faceTable, ∀ w ∈ u.powerset, w.Nonempty → w ∈ faceTable := by
  decide +kernel

theorem edge_two_triangles : ∀ e ∈ edges, (triangles.filter (e ⊆ ·)).card = 2 := by
  decide +kernel

theorem hexagon_injective (v : Vtx) : Function.Injective (hexagon v) := by
  revert v; decide +kernel

theorem linkTable_eq (v : Vtx) : linkTable v = Finset.univ.image (fun k => {hexagon v k}) ∪
    Finset.univ.image (fun k => {hexagon v k, hexagon v (k + 1)}) := by
  revert v; decide +kernel


abbrev E9 : Type := EuclideanSpace ℝ (Fin 9)

def vtx (v : Vtx) : E9 := EuclideanSpace.single (finProdFinEquiv v) 1

open scoped Classical in
def staircaseFaces : Set (Finset E9) :=
  (fun u => u.image vtx) '' (faceTable : Set (Finset Vtx))

def marg1 (x : E9) : Fin 3 → ℝ := fun i => ∑ j, x.ofLp (finProdFinEquiv ((i, j) : Vtx))

def marg2 (x : E9) : Fin 3 → ℝ := fun j => ∑ i, x.ofLp (finProdFinEquiv ((i, j) : Vtx))

def IsMarginal {K : SimplicialComplex ℝ E9} (h : K.space ≃ₜ Circ × Circ) : Prop :=
  ∀ x, (h x).1.1 = marg1 x ∧ (h x).2.1 = marg2 x

open scoped Classical in
def IsStaircaseOrientation {K : SimplicialComplex ℝ E9} (o : K.Orientation 2) : Prop :=
  ∀ v : Vtx, o.toFun ![vtx v, vtx (v.1 + 1, v.2), vtx (v.1 + 1, v.2 + 1)] = 1 ∧
    o.toFun ![vtx v, vtx (v.1 + 1, v.2 + 1), vtx (v.1, v.2 + 1)] = 1

def StaircaseComplexGoal : Prop := ∃ K : SimplicialComplex ℝ E9, K.faces = staircaseFaces

open scoped Classical in
def StaircaseManifoldGoal : Prop :=
  ∀ K : SimplicialComplex ℝ E9, K.faces = staircaseFaces →
    K.IsCombinatorialManifold 2 ∧ (K.boundary 2).faces = ∅

def StaircaseHomeoGoal : Prop :=
  ∀ K : SimplicialComplex ℝ E9, K.faces = staircaseFaces →
    ∃ h : K.space ≃ₜ Circ × Circ, IsMarginal h

open scoped Classical in
def StaircaseOrientationGoal : Prop :=
  ∀ K : SimplicialComplex ℝ E9, K.faces = staircaseFaces →
    ∃ o : K.Orientation 2, IsStaircaseOrientation o

open scoped Classical in
def TableGoal : Prop :=
  ∀ K : SimplicialComplex ℝ E9, K.faces = staircaseFaces →
    (∀ p q : E9, (∃ s ∈ K.faces, s.card = 2 ∧ p ∈ s ∧ q ∈ s ∧ p ≠ q) ↔
      ∃ u w : Vtx, ({u, w} : Finset Vtx) ∈ edges ∧ u ≠ w ∧ p = vtx u ∧ q = vtx w) ∧
    ∀ t t' : Finset E9,
      (t ∈ K.faces ∧ t' ∈ K.faces ∧ t.card = 3 ∧ t'.card = 3 ∧ (t ∩ t').card = 2) ↔
      ∃ u ∈ triangles, ∃ u' ∈ triangles, (u ∩ u').card = 2 ∧ t = u.image vtx ∧
        t' = u'.image vtx

def WindingGoal : Prop :=
  ∀ (z : Pth torus2 →₀ ℝ) (hz : z ∈ Zc ℝ torus2) (lift : Pth torus2 → C(unitInterval, ℝ × ℝ)),
    (∀ γ t, ((((lift γ t).1 : ℝ) : T), (((lift γ t).2 : ℝ) : T)) = (γ.2.2 t : T × T)) →
    Singular.kap ℝ torus2 ⟨z, hz⟩ =
      (z.sum fun γ r => r * ((lift γ 1).1 - (lift γ 0).1)) • meridian +
        (z.sum fun γ r => r * ((lift γ 1).2 - (lift γ 0).2)) • longitude

open scoped Classical in
def plTorus (K : SimplicialComplex ℝ E9) (hK : K.IsCombinatorialManifold 2)
    (h : K.space ≃ₜ Circ × Circ) (θ : Circ ≃ₜ T) : PLManifold 2 torus2 where
  N := 9
  complex := K
  isCombinatorialManifoldWithBoundary := ⟨hK.1, fun v hv => Or.inl (hK.2 v hv)⟩
  homeo := h.trans (θ.prodCongr θ)

open scoped Classical in
def TorusLawGoal : Prop :=
  ∀ (K : SimplicialComplex ℝ E9), K.faces = staircaseFaces →
    ∀ (hK : K.IsCombinatorialManifold 2) (h : K.space ≃ₜ Circ × Circ), IsMarginal h →
    ∀ (θ : Circ ≃ₜ T), IsAngle θ → ∀ (o : K.Orientation 2), IsStaircaseOrientation o →
    IsPLIntersectionForm (plTorus K hK h θ) o torusH1Form


theorem meridianLine_maximal_isotropic :
    Maximal (fun V : Submodule ℝ (realH1 torus2) => ∀ x ∈ V, ∀ y ∈ V, torusH1Form x y = 0)
      meridianLine := by
  have hiso : ∀ x ∈ meridianLine, ∀ y ∈ meridianLine, torusH1Form x y = 0 := by
    intro x hx y hy
    rw [← orthogonal_meridianLine] at hy
    exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hy) x hx
  refine ⟨hiso, fun V hV hle v hv => ?_⟩
  rw [← orthogonal_meridianLine]
  exact LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => hV n (hle hn) v hv

theorem refl_clauses :
    (∀ x y, torusH1Form (realH1MapHomeomorph (Homeomorph.refl torus2) x)
      (realH1MapHomeomorph (Homeomorph.refl torus2) y) = torusH1Form x y) ∧
    meridianLine.map (realH1MapHomeomorph (Homeomorph.refl torus2)) = meridianLine ∧
    torusH1Form (realH1MapHomeomorph (Homeomorph.refl torus2).symm meridian)
      (realH1MapHomeomorph (Homeomorph.refl torus2).symm longitude) = 1 := by
  rw [Homeomorph.refl_symm, realH1MapHomeomorph_refl, Submodule.map_id]
  exact ⟨fun x y => rfl, rfl, torusH1Form_meridian_longitude⟩

def ManifoldArm : Prop := PolygonSphereGoal 6 → StaircaseManifoldGoal

def LawArm : Prop :=
  EdgeCycleGoal → DualCycleGoal → TriangleVanishGoal → VertexVanishGoal → WindingGoal →
    TableGoal → TorusLawGoal

end PLTorusModel
