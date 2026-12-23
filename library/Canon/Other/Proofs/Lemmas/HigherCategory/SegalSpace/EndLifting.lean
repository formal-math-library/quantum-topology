import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.PathConjugation
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Classes between objects of given subspaces by moving the ends of edges

Suppose that, up to deformations of the spaces of edges and of objects, each end of an edge of a
simplicial space can be moved along paths with the other end kept, and that subspaces of objects
`S 0`, `S 1` are preserved by the deformations. Then a class between objects of `S 0` and `S 1` is
the class of an edge with ends there conjugated by classes of paths inside, and two such edges
with classes agreeing up to such paths are joined by edges whose ends run inside.

## Main definitions

* `PathGroupoid.pathsIn`: the classes of the edges in a subspace.
* `SimplicialSpace.EndLifting`: moving one end, the other being kept.
* `SimplicialSpace.EndLifting.Preserves`: the deformations preserve subspaces of objects.
* `SimplicialSpace.EndLifting.conj`: moving the other end, by involutions exchanging the ends.

## Main results

* `SimplicialSpace.exists_edgeClass_conj_pathsIn`
* `SimplicialSpace.eqvGen_isEdgeIn_of_edgeClass_comm`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Canon

namespace PathGroupoid

variable {Z : SSet.{0}}

/-- A map out of an interval at the interval itself. -/
theorem yonedaEquiv_symm_objMk₁ (z : Z _⦋1⦌) :
    (SSet.yonedaEquiv.symm z).app _ (SSet.stdSimplex.objMk₁ 1) = z := by
  have : (SSet.stdSimplex.objMk₁.{0} (n := 1) 1 : (Δ[1] : SSet.{0}) _⦋1⦌) =
      SSet.yonedaEquiv (𝟙 Δ[1]) := by
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext i; fin_cases i <;> rfl
  rw [this, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- A simplex of a product with an interval. -/
abbrev pair {A : SSet.{0}} {l : SimplexCategoryᵒᵖ} (a : A.obj l) (t : (Δ[1] : SSet.{0}).obj l) :
    (A ⊗ Δ[1] : SSet).obj l :=
  (a, t)

variable [SSet.KanComplex Z]

/-- A relation between four classes depends only on the four underlying simplices. -/
theorem square_congr {a b c d a' b' c' d' : Z _⦋0⦌} {p : SSet.Edge a b} {q : SSet.Edge b d}
    {s : SSet.Edge a c} {t : SSet.Edge c d} {p' : SSet.Edge a' b'} {q' : SSet.Edge b' d'}
    {s' : SSet.Edge a' c'} {t' : SSet.Edge c' d'} (h : cls p ≫ cls q = cls s ≫ cls t)
    (hp : p.edge = p'.edge) (hq : q.edge = q'.edge) (hs : s.edge = s'.edge)
    (ht : t.edge = t'.edge) : cls p' ≫ cls q' = cls s' ≫ cls t' := by
  obtain rfl : a = a' := by rw [← p.src_eq, ← p'.src_eq, hp]
  obtain rfl : b = b' := by rw [← p.tgt_eq, ← p'.tgt_eq, hp]
  obtain rfl : d = d' := by rw [← q.tgt_eq, ← q'.tgt_eq, hq]
  obtain rfl : c = c' := by rw [← s.tgt_eq, ← s'.tgt_eq, hs]
  obtain rfl : p = p' := SSet.Edge.ext hp
  obtain rfl : q = q' := SSet.Edge.ext hq
  obtain rfl : s = s' := SSet.Edge.ext hs
  obtain rfl : t = t' := SSet.Edge.ext ht
  exact h

/-- The morphisms of the path groupoid which are classes of edges in a subspace. -/
def pathsIn (S : Z.Subcomplex) : MorphismProperty (PathGroupoid Z) :=
  fun a b f ↦ ∃ e : SSet.Edge a.pt b.pt, e.edge ∈ S.obj _ ∧ cls e = f

variable {S : Z.Subcomplex}

theorem pathsIn_cls {x y : Z _⦋0⦌} {e : SSet.Edge x y} (h : e.edge ∈ S.obj _) :
    pathsIn S (cls e) :=
  ⟨e, h, rfl⟩

/-- Both ends of a path in a subspace lie in it. -/
theorem pathsIn.mem {a b : PathGroupoid Z} {f : a ⟶ b} (h : pathsIn S f) :
    a.pt ∈ S.obj _ ∧ b.pt ∈ S.obj _ := by
  obtain ⟨e, he, -⟩ := h
  exact ⟨e.src_eq ▸ S.map (SimplexCategory.δ 1).op he, e.tgt_eq ▸ S.map (SimplexCategory.δ 0).op he⟩

/-- Whether the class of an edge lies in a subspace depends only on its simplex. -/
theorem pathsIn_congr {x y x' y' : Z _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (he : e.edge = e'.edge) (h : pathsIn S (cls e)) : pathsIn S (cls e') := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, he]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, he]
  obtain rfl : e = e' := SSet.Edge.ext he
  exact h

variable [SSet.KanComplex S.toSSet]

theorem pathsIn.comp {a b c : PathGroupoid Z} {f : a ⟶ b} {g : b ⟶ c} (hf : pathsIn S f)
    (hg : pathsIn S g) : pathsIn S (f ≫ g) := by
  obtain ⟨e, he, rfl⟩ := id hf
  obtain ⟨e', he', rfl⟩ := id hg
  let E : SSet.Edge (X := S.toSSet) ⟨a.pt, hf.mem.1⟩ ⟨b.pt, hf.mem.2⟩ :=
    SSet.Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  let E' : SSet.Edge (X := S.toSSet) ⟨b.pt, hf.mem.2⟩ ⟨c.pt, hg.mem.2⟩ :=
    SSet.Edge.mk ⟨e'.edge, he'⟩ (Subtype.ext e'.src_eq) (Subtype.ext e'.tgt_eq)
  obtain ⟨D, hD⟩ := cls_surjective (cls E ≫ cls E')
  have h := triangle_map S.ι hD.symm
  exact ⟨D.map S.ι, D.edge.2, (triangle_congr (a' := e) (b' := e') h rfl rfl rfl).symm⟩

theorem pathsIn.inv {a b : PathGroupoid Z} {f : a ⟶ b} (hf : pathsIn S f) :
    pathsIn S (CategoryTheory.inv f) := by
  obtain ⟨e, he, rfl⟩ := id hf
  let E : SSet.Edge (X := S.toSSet) ⟨a.pt, hf.mem.1⟩ ⟨b.pt, hf.mem.2⟩ :=
    SSet.Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  obtain ⟨D, hD, -⟩ := exists_symm E
  refine ⟨D.map S.ι, D.edge.2, IsIso.eq_inv_of_hom_inv_id ?_⟩
  exact (triangle_congr (a' := e) (b' := D.map S.ι) (c' := SSet.Edge.id a.pt)
    (triangle_map S.ι (hD.trans (cls_id _).symm)) rfl rfl
    (congrArg SSet.Edge.edge (SSet.Edge.map_id _ _))).trans (cls_id _)

end PathGroupoid

namespace SimplicialSpace

open PathGroupoid HomotopyCategory

variable {X : SimplicialSpace}

/-- Deformations of the spaces of edges and of objects, commuting with the end `i`, after which
every family of paths of the end `i` lifts from a prescribed start with the end `j` kept. -/
structure EndLifting (X : SimplicialSpace) (i j : Fin 2) where
  /-- The deformation of the space of edges. -/
  edgeHomotopy : (X _⦋1⦌) ⊗ Δ[1] ⟶ X _⦋1⦌
  /-- The deformation of the space of objects. -/
  objHomotopy : (X _⦋0⦌) ⊗ Δ[1] ⟶ X _⦋0⦌
  ι₀_edgeHomotopy : SSet.ι₀ ≫ edgeHomotopy = 𝟙 _
  ι₀_objHomotopy : SSet.ι₀ ≫ objHomotopy = 𝟙 _
  comm : (X.vertexMap ⦋1⦌ i) ▷ Δ[1] ≫ objHomotopy = edgeHomotopy ≫ X.vertexMap ⦋1⦌ i
  exists_lift : ∀ (l : ℕ) (x : Δ[l] ⟶ X _⦋1⦌) (γ : Δ[l] ⊗ Δ[1] ⟶ X _⦋0⦌),
    SSet.ι₀ ≫ γ = x ≫ X.vertexMap ⦋1⦌ i →
      ∃ P : Δ[l] ⊗ Δ[1] ⟶ X _⦋1⦌, SSet.ι₀ ≫ P = x ≫ SSet.ι₁ ≫ edgeHomotopy ∧
        P ≫ X.vertexMap ⦋1⦌ i = γ ≫ SSet.ι₁ ≫ objHomotopy ∧
        P ≫ X.vertexMap ⦋1⦌ j = fst _ _ ≫ x ≫ SSet.ι₁ ≫ edgeHomotopy ≫ X.vertexMap ⦋1⦌ j

/-- Two edges are joined by an edge whose ends run inside given subspaces of objects. -/
def IsEdgeIn (S : Fin 2 → (X _⦋0⦌).Subcomplex) (σ τ : (X _⦋1⦌) _⦋0⦌) : Prop :=
  ∃ r : SSet.Edge σ τ, ∀ k, (r.map (X.vertexMap ⦋1⦌ k)).edge ∈ (S k).obj _

variable {i j : Fin 2}

/-- The deformations preserve subspaces of objects, at the end moved and at the end kept. -/
structure EndLifting.Preserves (L : EndLifting X i j) (S : Fin 2 → (X _⦋0⦌).Subcomplex) :
    Prop where
  obj_mem : ∀ {l} (z : (X _⦋0⦌).obj l) (t : (Δ[1] : SSet.{0}).obj l),
    z ∈ (S i).obj l → L.objHomotopy.app l (z, t) ∈ (S i).obj l
  edge_mem : ∀ {l} (z : (X _⦋1⦌).obj l) (t : (Δ[1] : SSet.{0}).obj l),
    (X.vertexMap ⦋1⦌ j).app l z ∈ (S j).obj l →
      (X.vertexMap ⦋1⦌ j).app l (L.edgeHomotopy.app l (z, t)) ∈ (S j).obj l

namespace EndLifting

section Conj

variable {e : X _⦋1⦌ ⟶ X _⦋1⦌} {o : X _⦋0⦌ ⟶ X _⦋0⦌} (he : e ≫ e = 𝟙 _) (ho : o ≫ o = 𝟙 _)
  (hei : e ≫ X.vertexMap ⦋1⦌ i = X.vertexMap ⦋1⦌ j ≫ o)

include he ho hei in
theorem comp_vertexMap_conj : e ≫ X.vertexMap ⦋1⦌ j = X.vertexMap ⦋1⦌ i ≫ o := by
  have h := congrArg (fun q ↦ e ≫ q ≫ o) hei
  simpa [reassoc_of% he, ho] using h.symm

/-- Moving the other end, by involutions of edges and objects exchanging the two ends. -/
def conj (L : EndLifting X i j) : EndLifting X j i where
  edgeHomotopy := e ▷ Δ[1] ≫ L.edgeHomotopy ≫ e
  objHomotopy := o ▷ Δ[1] ≫ L.objHomotopy ≫ o
  ι₀_edgeHomotopy := by
    rw [SSet.ι₀_comp_assoc, reassoc_of% L.ι₀_edgeHomotopy, he]
  ι₀_objHomotopy := by
    rw [SSet.ι₀_comp_assoc, reassoc_of% L.ι₀_objHomotopy, ho]
  comm := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc, ← hei,
      MonoidalCategory.comp_whiskerRight_assoc, reassoc_of% L.comm, Category.assoc,
      Category.assoc, comp_vertexMap_conj he ho hei]
  exists_lift l x γ h := by
    obtain ⟨P, h₀, h₁, h₂⟩ := L.exists_lift l (x ≫ e) (γ ≫ o) (by
      rw [reassoc_of% h, Category.assoc, hei])
    refine ⟨P ≫ e, ?_, ?_, ?_⟩
    · rw [reassoc_of% h₀, SSet.ι₁_comp_assoc]
    · rw [Category.assoc, comp_vertexMap_conj he ho hei, reassoc_of% h₁, SSet.ι₁_comp_assoc]
    · rw [Category.assoc, hei, reassoc_of% h₂]
      simp only [Category.assoc]
      rw [hei, SSet.ι₁_comp_assoc]

theorem Preserves.conj {L : EndLifting X i j} {S T : Fin 2 → (X _⦋0⦌).Subcomplex}
    (hL : L.Preserves T) (hi : S i = T j) (hj : S j = T i)
    (hT : ∀ k {l} (z : (X _⦋0⦌).obj l), z ∈ (T k).obj l → o.app l z ∈ (T k).obj l) :
    (EndLifting.conj he ho hei L).Preserves S where
  obj_mem z t hz := by
    rw [hj] at hz ⊢
    exact hT i _ (hL.obj_mem _ t (hT i z hz))
  edge_mem z t hz := by
    have hji := comp_vertexMap_conj he ho hei
    rw [hi] at hz ⊢
    have key : ∀ {l} (y : (X _⦋1⦌).obj l), (X.vertexMap ⦋1⦌ i).app l (e.app l y) =
        o.app l ((X.vertexMap ⦋1⦌ j).app l y) := fun y ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app hei _) y
    refine (key _).symm ▸ hT j _ (hL.edge_mem _ t ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hji _) z).symm ▸ hT j _ hz

end Conj

variable (L : EndLifting X i j)

/-- The track of an edge of `X` under the deformation. -/
noncomputable def track (σ : (X _⦋1⦌) _⦋0⦌) :
    SSet.Edge σ ((SSet.ι₁ ≫ L.edgeHomotopy).app _ σ) :=
  (homotopyEdge L.edgeHomotopy σ).ofEq
    (ConcreteCategory.congr_hom (NatTrans.congr_app L.ι₀_edgeHomotopy _) σ) rfl

theorem track_map_edge (σ : (X _⦋1⦌) _⦋0⦌) :
    ((L.track σ).map (X.vertexMap ⦋1⦌ i)).edge =
      (homotopyEdge L.objHomotopy ((X.vertexMap ⦋1⦌ i).app _ σ)).edge := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app L.comm _) _).symm.trans ?_
  refine congrArg (L.objHomotopy.app _) (Prod.ext ?_ rfl)
  exact NatTrans.naturality_apply (X.vertexMap ⦋1⦌ i) (SimplexCategory.σ (0 : Fin 1)).op σ

variable {S : Fin 2 → (X _⦋0⦌).Subcomplex} {L} (hL : L.Preserves S)

include hL in
theorem track_mem_left {σ : (X _⦋1⦌) _⦋0⦌} (h : (X.vertexMap ⦋1⦌ i).app _ σ ∈ (S i).obj _) :
    ((L.track σ).map (X.vertexMap ⦋1⦌ i)).edge ∈ (S i).obj _ :=
  (L.track_map_edge σ).symm ▸ hL.obj_mem _ _ ((S i).map (SimplexCategory.σ 0).op h)

include hL in
theorem track_mem_right {σ : (X _⦋1⦌) _⦋0⦌} (h : (X.vertexMap ⦋1⦌ j).app _ σ ∈ (S j).obj _) :
    ((L.track σ).map (X.vertexMap ⦋1⦌ j)).edge ∈ (S j).obj _ := by
  refine hL.edge_mem _ _ ?_
  rw [show (X.vertexMap ⦋1⦌ j).app _ ((X _⦋1⦌).σ 0 σ) = (X _⦋0⦌).σ 0 _ from
    NatTrans.naturality_apply (X.vertexMap ⦋1⦌ j) (SimplexCategory.σ 0).op σ]
  exact (S j).map (SimplexCategory.σ 0).op h

variable [∀ a, SSet.KanComplex (X.obj a)] [∀ k, SSet.KanComplex (S k).toSSet]

include hL in
/-- The end `i` of an edge moves along a path to a vertex of `S i`, up to a path inside. -/
theorem exists_move {σ : (X _⦋1⦌) _⦋0⦌} {y : (X _⦋0⦌) _⦋0⦌}
    (g : PathGroupoid.vertex ((X.vertexMap ⦋1⦌ i).app _ σ) ⟶ PathGroupoid.vertex y)
    (hy : y ∈ (S i).obj _) :
    ∃ (σ' : (X _⦋1⦌) _⦋0⦌) (r : SSet.Edge σ σ')
      (w : PathGroupoid.vertex y ⟶ PathGroupoid.vertex ((X.vertexMap ⦋1⦌ i).app _ σ')),
      pathsIn (S i) w ∧ cls (r.map (X.vertexMap ⦋1⦌ i)) = g ≫ w ∧
      ((X.vertexMap ⦋1⦌ j).app _ σ ∈ (S j).obj _ →
        pathsIn (S j) (cls (r.map (X.vertexMap ⦋1⦌ j)))) := by
  obtain ⟨e, rfl⟩ := cls_surjective g
  let x : (Δ[0] : SSet.{0}) ⟶ X _⦋1⦌ := SSet.yonedaEquiv.symm σ
  obtain ⟨P, hP₀, hPi, hPj⟩ := L.exists_lift 0 x (edgePath e) (by
    rw [edgePath_zero, ← yonedaEquiv_symm_vertex]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  let a : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  have hx : x.app _ a = σ :=
    (SSet.yonedaEquiv_comp (𝟙 _) x).symm.trans (by
      rw [Category.id_comp]; exact Equiv.apply_symm_apply _ σ)
  have hxσ : x.app _ ((Δ[0] : SSet.{0}).σ 0 a) = (X _⦋1⦌).σ 0 σ :=
    (NatTrans.naturality_apply x (SimplexCategory.σ 0).op a).trans (congrArg _ hx)
  let σ' := (SSet.ι₁ ≫ P).app (op ⦋0⦌) a
  let p : SSet.Edge ((SSet.ι₁ ≫ L.edgeHomotopy).app _ σ) σ' :=
    (homotopyEdge P a).ofEq ((ConcreteCategory.congr_hom (NatTrans.congr_app hP₀ _) a).trans
      (congrArg ((SSet.ι₁ ≫ L.edgeHomotopy).app _) hx)) rfl
  obtain ⟨r, hr⟩ := cls_surjective (cls (L.track σ) ≫ cls p)
  let w : SSet.Edge y ((X.vertexMap ⦋1⦌ i).app _ σ') :=
    (homotopyEdge L.objHomotopy y).ofEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app L.ι₀_objHomotopy _) y) (by
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hPi _)
          (SSet.ι₁.app (op ⦋0⦌) a)).symm
        refine congrArg ((SSet.ι₁ ≫ L.objHomotopy).app _) ?_
        refine Eq.trans ?_ (ConcreteCategory.congr_hom
          (NatTrans.congr_app (edgePath_one e) (op ⦋0⦌)) a).symm
        exact ((SSet.yonedaEquiv_comp (𝟙 _) _).symm.trans
          (by rw [Category.id_comp]; exact Equiv.apply_symm_apply _ y)).symm)
  refine ⟨σ', r, cls w, pathsIn_cls (hL.obj_mem _ _ ((S i).map (SimplexCategory.σ 0).op hy)),
    ?_, fun h ↦ ?_⟩
  · refine (triangle_map (X.vertexMap ⦋1⦌ i) hr.symm).symm.trans ?_
    refine (square_congr (homotopyEdge_natural L.objHomotopy e) (p' := e) (q' := w) ?_ rfl
      (L.track_map_edge σ).symm ?_).symm
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app L.ι₀_objHomotopy _) e.edge
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hPi (op ⦋1⦌))
        (pair ((Δ[0] : SSet.{0}).σ 0 a) (SSet.stdSimplex.objMk₁ 1))).symm
      exact congrArg ((SSet.ι₁ ≫ L.objHomotopy).app _) (yonedaEquiv_symm_objMk₁ e.edge).symm
  · rw [← triangle_map (X.vertexMap ⦋1⦌ j) hr.symm]
    refine (pathsIn_cls (track_mem_right hL h)).comp (pathsIn_cls ?_)
    refine Eq.subst (motive := fun z ↦ z ∈ (S j).obj _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app hPj (op ⦋1⦌)) 
        (pair ((Δ[0] : SSet.{0}).σ 0 a) (SSet.stdSimplex.objMk₁ 1))).symm ?_
    refine hL.edge_mem _ _ ?_
    show (X.vertexMap ⦋1⦌ j).app _ (x.app _ ((Δ[0] : SSet.{0}).σ 0 a)) ∈ _
    rw [hxσ, show (X.vertexMap ⦋1⦌ j).app _ ((X _⦋1⦌).σ 0 σ) = (X _⦋0⦌).σ 0 _ from
      NatTrans.naturality_apply (X.vertexMap ⦋1⦌ j) (SimplexCategory.σ 0).op σ]
    exact (S j).map (SimplexCategory.σ 0).op h

include hL in
/-- An edge of edges whose ends are homotopic to paths inside becomes, after edges running
inside, one whose end `i` runs inside, the end `j` staying so. -/
theorem exists_slide (hij : i ≠ j) {σ τ : (X _⦋1⦌) _⦋0⦌} (e : SSet.Edge σ τ)
    (hi : pathsIn (S i) (cls (e.map (X.vertexMap ⦋1⦌ i))))
    (hj : pathsIn (S j) (cls (e.map (X.vertexMap ⦋1⦌ j)))) :
    ∃ (σ' τ' : (X _⦋1⦌) _⦋0⦌) (r : SSet.Edge σ' τ'), Relation.EqvGen (IsEdgeIn S) σ σ' ∧
      Relation.EqvGen (IsEdgeIn S) τ τ' ∧ (r.map (X.vertexMap ⦋1⦌ i)).edge ∈ (S i).obj _ ∧
      pathsIn (S j) (cls (r.map (X.vertexMap ⦋1⦌ j))) ∧
      ((e.map (X.vertexMap ⦋1⦌ j)).edge ∈ (S j).obj _ →
        (r.map (X.vertexMap ⦋1⦌ j)).edge ∈ (S j).obj _) := by
  have hall : ∀ {k : Fin 2}, k = i ∨ k = j := fun {k} ↦ by omega
  obtain ⟨s, hs, hse⟩ := id hi
  obtain ⟨H, hb, ht, hl, hr⟩ := exists_square (e.map (X.vertexMap ⦋1⦌ i)) s (SSet.Edge.id _)
    (SSet.Edge.id _) (by rw [cls_id, Category.comp_id, cls_id, Category.id_comp, hse])
  let x : (Δ[1] : SSet.{0}) ⟶ X _⦋1⦌ := SSet.yonedaEquiv.symm e.edge
  obtain ⟨P, hP₀, hPi, hPj⟩ := L.exists_lift 1 x H (by
    rw [hb]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl)
  let d : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objMk₁ 1
  have hxd : x.app _ d = e.edge := yonedaEquiv_symm_objMk₁ e.edge
  let a : Fin 2 → (Δ[1] : SSet.{0}) _⦋0⦌ := fun k ↦ (Δ[1] : SSet.{0}).δ k d
  let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  have ha : ∀ k : Fin 2, (Δ[1] : SSet.{0}).σ 0 (a k) =
      (SSet.stdSimplex.δ k).app _ ((Δ[0] : SSet.{0}).σ 0 pt) := fun k ↦ by
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext q; fin_cases k <;> fin_cases q <;> rfl
  have hxa : ∀ k : Fin 2, x.app _ (a k) = (X _⦋1⦌).δ k e.edge := fun k ↦
    (NatTrans.naturality_apply x (SimplexCategory.δ k).op d).trans (congrArg _ hxd)
  let r : SSet.Edge ((SSet.ι₁ ≫ P).app _ (a 1)) ((SSet.ι₁ ≫ P).app _ (a 0)) :=
    (SSet.Edge.mk d rfl rfl).map (SSet.ι₁ ≫ P)
  have hedge : (r.map (X.vertexMap ⦋1⦌ j)).edge =
      (e.map (SSet.ι₁ ≫ L.edgeHomotopy ≫ X.vertexMap ⦋1⦌ j)).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hPj _) (SSet.ι₁.app (op ⦋1⦌) d)).trans
      (congrArg ((SSet.ι₁ ≫ L.edgeHomotopy ≫ X.vertexMap ⦋1⦌ j).app _) hxd)
  -- both vertical sides run inside
  have side : ∀ (k : Fin 2) (u : (X _⦋1⦌) _⦋0⦌), (X _⦋1⦌).δ k e.edge = u →
      (X.vertexMap ⦋1⦌ i).app _ u ∈ (S i).obj _ → (X.vertexMap ⦋1⦌ j).app _ u ∈ (S j).obj _ →
      (∀ c, H.app _ ((SSet.stdSimplex.δ k).app _ ((Δ[0] : SSet.{0}).σ 0 pt), c) =
        (SSet.yonedaEquiv.symm (SSet.Edge.id ((X.vertexMap ⦋1⦌ i).app _ u)).edge).app _ c) →
      Relation.EqvGen (IsEdgeIn S) u ((SSet.ι₁ ≫ P).app _ (a k)) := by
    intro k u hu hui huj hH
    let p : SSet.Edge ((SSet.ι₁ ≫ L.edgeHomotopy).app _ u) ((SSet.ι₁ ≫ P).app _ (a k)) :=
      (homotopyEdge P (a k)).ofEq ((ConcreteCategory.congr_hom (NatTrans.congr_app hP₀ _) _).trans
        (congrArg ((SSet.ι₁ ≫ L.edgeHomotopy).app _) ((hxa k).trans hu))) rfl
    refine .trans _ _ _ (.rel _ _ ⟨L.track u, fun m ↦ ?_⟩) (.rel _ _ ⟨p, fun m ↦ ?_⟩)
    · rcases hall (k := m) with rfl | rfl
      exacts [track_mem_left hL hui, track_mem_right hL huj]
    · rcases hall (k := m) with rfl | rfl
      · refine Eq.subst (motive := fun z ↦ z ∈ (S m).obj _) (ConcreteCategory.congr_hom
          (NatTrans.congr_app hPi (op ⦋1⦌))
            (pair ((Δ[1] : SSet.{0}).σ 0 (a k)) (SSet.stdSimplex.objMk₁ 1))).symm ?_
        refine hL.obj_mem _ _ ?_
        show H.app _ ((Δ[1] : SSet.{0}).σ 0 (a k), SSet.stdSimplex.objMk₁ 1) ∈ _
        rw [ha, hH, yonedaEquiv_symm_objMk₁]
        exact (S m).map (SimplexCategory.σ 0).op hui
      · refine Eq.subst (motive := fun z ↦ z ∈ (S m).obj _) (ConcreteCategory.congr_hom
          (NatTrans.congr_app hPj (op ⦋1⦌))
            (pair ((Δ[1] : SSet.{0}).σ 0 (a k)) (SSet.stdSimplex.objMk₁ 1))).symm ?_
        refine hL.edge_mem _ _ ?_
        show (X.vertexMap ⦋1⦌ m).app _ (x.app _ ((Δ[1] : SSet.{0}).σ 0 (a k))) ∈ _
        rw [show x.app _ ((Δ[1] : SSet.{0}).σ 0 (a k)) = (X _⦋1⦌).σ 0 u from
            (NatTrans.naturality_apply x (SimplexCategory.σ 0).op (a k)).trans
              (congrArg _ ((hxa k).trans hu)),
          show (X.vertexMap ⦋1⦌ m).app _ ((X _⦋1⦌).σ 0 u) = (X _⦋0⦌).σ 0 _ from
            NatTrans.naturality_apply (X.vertexMap ⦋1⦌ m) (SimplexCategory.σ 0).op u]
        exact (S m).map (SimplexCategory.σ 0).op huj
  refine ⟨_, _, r, side 1 σ e.src_eq hi.mem.1 hj.mem.1 fun c ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋1⦌))
        (pair ((Δ[0] : SSet.{0}).σ 0 pt) c),
    side 0 τ e.tgt_eq hi.mem.2 hj.mem.2 fun c ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋1⦌))
        (pair ((Δ[0] : SSet.{0}).σ 0 pt) c), ?_, ?_, fun h ↦ ?_⟩
  · refine Eq.subst (motive := fun z ↦ z ∈ (S i).obj _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app hPi _) (SSet.ι₁.app (op ⦋1⦌) d)).symm ?_
    refine hL.obj_mem _ _ ?_
    show (SSet.ι₁ ≫ H).app _ d ∈ _
    rw [ht, yonedaEquiv_symm_objMk₁]
    exact hs
  · refine pathsIn_congr hedge.symm ?_
    let G := L.edgeHomotopy ≫ X.vertexMap ⦋1⦌ j
    have hsq := homotopyEdge_natural G e
    have h₁ : pathsIn (S j) (cls (e.map (SSet.ι₀ ≫ G))) := pathsIn_congr
      (congrArg ((X.vertexMap ⦋1⦌ j).app _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app L.ι₀_edgeHomotopy _) e.edge).symm) hj
    have h₂ : pathsIn (S j) (cls (homotopyEdge G τ)) := pathsIn_cls (track_mem_right hL hj.mem.2)
    have h₃ : pathsIn (S j) (cls (homotopyEdge G σ)) := pathsIn_cls (track_mem_right hL hj.mem.1)
    rw [← IsIso.inv_hom_id_assoc (cls (homotopyEdge G σ)) (cls (e.map (SSet.ι₁ ≫ G))), ← hsq]
    exact h₃.inv.comp (h₁.comp h₂)
  · rw [hedge]
    exact hL.edge_mem _ _ h

end EndLifting

variable [∀ a, SSet.KanComplex (X.obj a)] {S : Fin 2 → (X _⦋0⦌).Subcomplex}
  [∀ k, SSet.KanComplex (S k).toSSet]
  (hX : X.IsSegalSpace) {L₁ : EndLifting X 1 0} (hL₁ : L₁.Preserves S)
  {L₀ : EndLifting X 0 1} (hL₀ : L₀.Preserves S)

include hL₁ hL₀ in
/-- A class between objects of `S 0` and `S 1` is the class of an edge with ends there,
conjugated by classes of paths inside. -/
theorem exists_edgeClass_conj_pathsIn {x y : (X _⦋0⦌) _⦋0⦌} (hx : x ∈ (S 0).obj _)
    (hy : y ∈ (S 1).obj _) (c : (⟨x⟩ : HomotopyCategory X hX) ⟶ ⟨y⟩) :
    ∃ (σ : (X _⦋1⦌) _⦋0⦌)
      (g₀ : PathGroupoid.vertex x ⟶ PathGroupoid.vertex ((X.vertexMap ⦋1⦌ 0).app _ σ))
      (g₁ : PathGroupoid.vertex y ⟶ PathGroupoid.vertex ((X.vertexMap ⦋1⦌ 1).app _ σ)),
      pathsIn (S 0) g₀ ∧ pathsIn (S 1) g₁ ∧
      c ≫ (ofPaths hX).map g₁ = (ofPaths hX).map g₀ ≫ edgeClass hX σ := by
  obtain ⟨σ, g₀, g₁, hc⟩ := exists_edgeClass_conj hX c
  obtain ⟨σ', r, w₁, hw₁, hr₁, -⟩ := EndLifting.exists_move hL₁ (inv g₁) hy
  obtain ⟨σ'', r', w₀, hw₀, hr₀, hr'⟩ := EndLifting.exists_move hL₀
    (inv (g₀ ≫ cls (r.map (X.vertexMap ⦋1⦌ 0)))) hx
  refine ⟨σ'', w₀, w₁ ≫ cls (r'.map (X.vertexMap ⦋1⦌ 1)), hw₀,
    hw₁.comp (hr' hw₁.mem.2), ?_⟩
  have e₁ := imageEdge_comp_pathHom hX (𝟙 X) r
  have e₂ := imageEdge_comp_pathHom hX (𝟙 X) r'
  have k₁ : w₁ = g₁ ≫ cls (r.map (X.vertexMap ⦋1⦌ 1)) := by rw [hr₁, IsIso.hom_inv_id_assoc]
  have k₀ : w₀ = g₀ ≫ cls (r.map (X.vertexMap ⦋1⦌ 0)) ≫ cls (r'.map (X.vertexMap ⦋1⦌ 0)) := by
    rw [hr₀, ← Category.assoc g₀, IsIso.hom_inv_id_assoc]
  rw [k₁, k₀]
  simp only [Functor.map_comp, Category.assoc]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg
    ((ofPaths hX).map (cls (r.map (X.vertexMap ⦋1⦌ 0))) ≫ ·) e₂).trans (Category.assoc _ _ _).symm)

include hL₁ hL₀ in
/-- Edges with ends in `S 0` and `S 1` whose classes agree up to paths inside are joined by edges
whose ends run inside. -/
theorem eqvGen_isEdgeIn_of_edgeClass_comm {σ τ : (X _⦋1⦌) _⦋0⦌}
    (g : ∀ k, PathGroupoid.vertex ((X.vertexMap ⦋1⦌ k).app _ σ) ⟶
      PathGroupoid.vertex ((X.vertexMap ⦋1⦌ k).app _ τ))
    (hg : ∀ k, pathsIn (S k) (g k))
    (h : edgeClass hX σ ≫ (ofPaths hX).map (g 1) = (ofPaths hX).map (g 0) ≫ edgeClass hX τ) :
    Relation.EqvGen (IsEdgeIn S) σ τ := by
  obtain ⟨e, he⟩ := (edgeClass_comm_iff hX g).1 h
  obtain ⟨σ', τ', r, hσ, hτ, hr₁, hr₀, -⟩ := EndLifting.exists_slide hL₁ (by decide) e
    (he 1 ▸ hg 1) (he 0 ▸ hg 0)
  obtain ⟨σ'', τ'', r', hσ', hτ', hr₀', -, hr₁'⟩ := EndLifting.exists_slide hL₀ (by decide) r
    hr₀ (pathsIn_cls hr₁)
  refine (hσ.trans _ _ _ hσ').trans _ _ _ (Relation.EqvGen.trans _ _ _ (.rel _ _ ⟨r', ?_⟩)
    (hτ.trans _ _ _ hτ').symm)
  exact Fin.forall_fin_two.2 ⟨hr₀', hr₁' hr₁⟩

end SimplicialSpace

end Canon
