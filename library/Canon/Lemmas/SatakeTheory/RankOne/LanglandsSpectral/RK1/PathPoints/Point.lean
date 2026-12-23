import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.PathPoints.Algebra
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.PathPoints.Near

/-!
# Points over the algebra of paths

A graph of reduced algebras with points of a separated scheme at the vertices, agreeing along the
edges, has a point over its algebra of paths: near each vertex it is the point there.  Its values
at the vertices are the given points and along an edge it is constant.

## Main results

* `LanglandsSpectral.exists_pathPoint`: the point, with its values.
-/

universe u

open CategoryTheory Opposite

noncomputable section

open AlgebraicGeometry

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

variable (G : AlgGraph k)

/-- The algebra of paths as an object. -/
def pathObj : CommAlgCat.{u} k :=
  CommAlgCat.of k G.pathAlgebra

/-- The value at a vertex as a map. -/
def toVertex (v : G.vertices) : pathObj G ⟶ G.vertexAlg v :=
  CommAlgCat.ofHom (G.vertexProj v)

/-- The polynomial along an edge as a map. -/
def toEdge (e : G.edges) : pathObj G ⟶ CommAlgCat.of k (Polynomial (G.edgeAlg e)) :=
  CommAlgCat.ofHom (G.edgeProj e)

/-- The constant paths along an edge. -/
abbrev constantPaths (e : G.edges) :
    G.edgeAlg e ⟶ CommAlgCat.of k (Polynomial (G.edgeAlg e)) :=
  CommAlgCat.ofHom (Polynomial.CAlgHom : G.edgeAlg e →ₐ[k] Polynomial (G.edgeAlg e))

/-- Along an edge the value at zero is that at the source. -/
theorem toVertex_src (e : G.edges) : toVertex G (G.src e) ≫ G.srcHom e =
    toEdge G e ≫ CommAlgCat.ofHom (AlgGraph.valueAt (k := k) (0 : G.edgeAlg e)) :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => (G.valueAt_zero_edgeProj e x).symm)

/-- Along an edge the value at one is that at the target. -/
theorem toVertex_tgt (e : G.edges) : toVertex G (G.tgt e) ≫ G.tgtHom e =
    toEdge G e ≫ CommAlgCat.ofHom (AlgGraph.valueAt (k := k) (1 : G.edgeAlg e)) :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => (G.valueAt_one_edgeProj e x).symm)

/-- The restriction of the functions at a vertex to where its bump is invertible. -/
def IsNear (v : G.vertices) {N : CommAlgCat.{u} k} (t : pathObj G ⟶ N) (f : G.vertexAlg v ⟶ N) :
    Prop :=
  IsUnit (t.hom (G.bump v 1)) ∧ ∀ x, f.hom x * t.hom (G.bump v 1) = t.hom (G.bump v x)

variable {G} {p : ∀ v, AlgPoint X (G.vertexAlg v)} {N S : CommAlgCat.{u} k} {t : pathObj G ⟶ N}
  {v : G.vertices} {f : G.vertexAlg v ⟶ N}

/-- Where a bump is invertible and zero, points agree. -/
theorem IsNear.eq_of_eq_zero (h : IsNear G v t f) {m : N ⟶ S} (h₀ : (t ≫ m).hom (G.bump v 1) = 0)
    (q q' : AlgPoint X S) : q = q' := by
  have hu : IsUnit ((t ≫ m).hom (G.bump v 1)) := h.1.map m.hom
  rw [h₀, isUnit_zero_iff] at hu
  have := subsingleton_of_zero_eq_one hu
  exact eq_of_subsingleton _ _

/-- Near a vertex, at a vertex. -/
theorem IsNear.map_vertex (h : IsNear G v t f) {w : G.vertices} {m : N ⟶ S}
    (l : G.vertexAlg w ⟶ S) (hm : t ≫ m = toVertex G w ≫ l) :
    ((p v).map f).map m = (p w).map l := by
  have hl : ∀ x, (t ≫ m).hom (G.bump v x) = l.hom (G.atVertex v x w) := fun x => by
    rw [hm]
    exact congrArg l.hom (G.vertexProj_bump w v x)
  obtain rfl | hw := eq_or_ne w v
  · rw [AlgPoint.map_map, comp_eq_of_isUnit h.1 h.2 m l fun x => ?_]
    rw [hl, hl, ← map_mul]
    simp
  · exact h.eq_of_eq_zero ((hl 1).trans
      ((congrArg l.hom (Pi.single_eq_of_ne hw _)).trans (map_zero l.hom))) _ _

/-- Near a vertex, along an edge. -/
theorem IsNear.map_edge (h : IsNear G v t f)
    (hp : ∀ e, (p (G.src e)).map (G.srcHom e) = (p (G.tgt e)).map (G.tgtHom e)) {e : G.edges}
    {m : N ⟶ S} (l : CommAlgCat.of k (Polynomial (G.edgeAlg e)) ⟶ S)
    (hm : t ≫ m = toEdge G e ≫ l) :
    ((p v).map f).map m = ((p (G.src e)).map (G.srcHom e)).map (constantPaths G e ≫ l) := by
  have hl : ∀ x, (t ≫ m).hom (G.bump v x) =
      l.hom ((1 - Polynomial.X) *
          Polynomial.C ((G.srcHom e).hom (G.atVertex v x (G.src e))) +
        Polynomial.X * Polynomial.C ((G.tgtHom e).hom (G.atVertex v x (G.tgt e)))) := fun x => by
    rw [hm]
    exact congrArg l.hom (G.edgeProj_bump v e x)
  obtain h₁ | h₁ := eq_or_ne (G.src e) v
  · subst h₁
    rw [AlgPoint.map_map, comp_eq_of_isUnit h.1 h.2 m (G.srcHom e ≫ constantPaths G e ≫ l)
      fun x => ?_, ← AlgPoint.map_map]
    rw [hl, hl]
    refine Eq.trans ?_ (mul_comm _ _)
    change _ = _ * l.hom (Polynomial.C ((G.srcHom e).hom x))
    rw [← map_mul]
    simp [(G.src_ne_tgt e).symm]
  obtain h₂ | h₂ := eq_or_ne (G.tgt e) v
  · subst h₂
    rw [hp, AlgPoint.map_map, comp_eq_of_isUnit h.1 h.2 m (G.tgtHom e ≫ constantPaths G e ≫ l)
      fun x => ?_, ← AlgPoint.map_map]
    rw [hl, hl]
    refine Eq.trans ?_ (mul_comm _ _)
    change _ = _ * l.hom (Polynomial.C ((G.tgtHom e).hom x))
    rw [← map_mul]
    simp [G.src_ne_tgt e]
  exact h.eq_of_eq_zero ((hl 1).trans (by simp [h₁, h₂])) _ _

/-- Polynomials over a reduced algebra form a reduced algebra. -/
theorem isReduced_edgePolynomials {e : G.edges} (h : _root_.IsReduced (G.edgeAlg e)) :
    _root_.IsReduced (CommAlgCat.of k (Polynomial (G.edgeAlg e))) :=
  ⟨fun _ hx => Polynomial.ext fun n => h.eq_zero _ (Polynomial.isNilpotent_iff.1 hx n)⟩

/-- Points that near each vertex are the point there agree near two vertices. -/
theorem map_near_eq (hB : ∀ e, _root_.IsReduced (G.edgeAlg e))
    (hA : ∀ v, _root_.IsReduced (G.vertexAlg v))
    (hp : ∀ e, (p (G.src e)).map (G.srcHom e) = (p (G.tgt e)).map (G.tgtHom e))
    {N' : CommAlgCat.{u} k} {t' : pathObj G ⟶ N'} {w : G.vertices} {f' : G.vertexAlg w ⟶ N'}
    (h : IsNear G v t f) (h' : IsNear G w t' f') {x : pathObj G} {m : N ⟶ nearObj x}
    {m' : N' ⟶ nearObj x} (hm : t ≫ m = toNear x) (hm' : t' ≫ m' = toNear x) :
    ((p v).map f).map m = ((p w).map f').map m' := by
  refine eq_of_near (E := Sum.elim G.vertexAlg fun e => CommAlgCat.of k (Polynomial (G.edgeAlg e)))
    (Sum.rec hA fun e => isReduced_edgePolynomials (hB e)) (Sum.rec (toVertex G) (toEdge G))
    (fun r hr => G.ext_proj (fun a => (hr (.inl a)).trans (map_zero _).symm)
      fun e => (hr (.inr e)).trans (map_zero _).symm) fun i n hn => ?_
  have hv : t ≫ m ≫ n = toNear x ≫ n := by rw [← Category.assoc, hm]
  have hw : t' ≫ m' ≫ n = toNear x ≫ n := by rw [← Category.assoc, hm']
  refine (AlgPoint.map_map _ m n).trans (Eq.trans ?_ (AlgPoint.map_map _ m' n).symm)
  match i with
  | .inl a => exact (h.map_vertex _ (hv.trans hn)).trans (h'.map_vertex _ (hw.trans hn)).symm
  | .inr e => exact (h.map_edge hp _ (hv.trans hn)).trans (h'.map_edge hp _ (hw.trans hn)).symm

/-- **The point over the algebra of paths.** -/
theorem exists_pathPoint (p : ∀ v, AlgPoint X (G.vertexAlg v))
    (hB : ∀ e, _root_.IsReduced (G.edgeAlg e)) (hA : ∀ v, _root_.IsReduced (G.vertexAlg v))
    (hp : ∀ e, (p (G.src e)).map (G.srcHom e) = (p (G.tgt e)).map (G.tgtHom e)) :
    ∃ P : AlgPoint X (pathObj G),
      (∀ v, P.map (toVertex G v) = p v) ∧
      ∀ e, P.map (toEdge G e) =
        ((p (G.src e)).map (G.srcHom e)).map (constantPaths G e) := by
  have hf : ∀ v, ∃ f, IsNear G v (toNear (A := pathObj G) (G.bump v 1)) f := fun v =>
    (exists_hom_of_isUnit (A := pathObj G) (V := G.vertexAlg v) (b := G.bump v)
      (t := toNear (A := pathObj G) (G.bump v 1)) (isUnit_toNear _) (G.bump_add v) (G.bump_mul v)
      (G.bump_algebraMap v)).imp fun _ h => ⟨isUnit_toNear _, h⟩
  choose f hf using hf
  obtain ⟨P, hP⟩ := exists_point_of_near (A := pathObj G) (fun v => G.bump v 1)
    ((Ideal.eq_top_iff_one _).2 (G.sum_bump ▸ sum_mem fun v _ => Ideal.subset_span ⟨v, rfl⟩))
    (fun v => (p v).map (f v)) fun v w _ _ hm hm' => map_near_eq hB hA hp (hf v) (hf w) hm hm'
  refine ⟨P, fun v => ?_, fun e => ?_⟩
  · obtain ⟨m, hm⟩ := exists_toNear_comp (x := (G.bump v 1 : pathObj G)) (toVertex G v) (by
      refine (congrArg IsUnit ?_).mpr isUnit_one
      exact (G.vertexProj_bump v v 1).trans (by simp))
    refine (congrArg P.map hm.symm).trans ((AlgPoint.map_map _ _ _).symm.trans ?_)
    rw [hP]
    exact ((hf v).map_vertex _ (hm.trans (Category.comp_id _).symm)).trans (p v).map_id
  · let g : Bool → CommAlgCat.of k (Polynomial (G.edgeAlg e)) := fun i =>
      cond i Polynomial.X (1 - Polynomial.X)
    refine eq_of_jointly_injective (fun i => toNear (g i)) (fun a ha => ?_) fun i => ?_
    · have := isReduced_edgePolynomials (hB e)
      have h₁ : a * Polynomial.X = 0 := mul_eq_zero_of_toNear (ha true)
      have h₂ : a * (1 - Polynomial.X) = 0 := mul_eq_zero_of_toNear (ha false)
      exact (mul_one a).symm.trans (by linear_combination h₁ + h₂)
    · have hg : (toEdge G e).hom (G.bump (cond i (G.tgt e) (G.src e)) 1) = g i := by
        refine (G.edgeProj_bump _ e 1).trans ?_
        cases i <;> simp [g, G.src_ne_tgt e, (G.src_ne_tgt e).symm]
      obtain ⟨m, hm⟩ := exists_toNear_comp
        (x := (G.bump (cond i (G.tgt e) (G.src e)) 1 : pathObj G)) (toEdge G e ≫ toNear (g i))
        ((congrArg (fun y => IsUnit ((toNear (g i)).hom y)) hg).mpr (isUnit_toNear (g i)))
      refine (AlgPoint.map_map P _ _).trans ((congrArg P.map hm.symm).trans
        ((AlgPoint.map_map _ _ _).symm.trans ?_))
      rw [hP]
      exact ((hf _).map_edge hp _ hm).trans (AlgPoint.map_map _ _ _).symm

end SatakeTheory.RankOne.LanglandsSpectral

end
