/-
Isomorphisms of graphs of groups with marked vertices as matrices at the darts.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Iso.Basic
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.GluedEnds
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers

/-!
# Graphs of groups with marked vertices

A marked graph of groups identifies its vertex groups with marked vertices, numbers the darts by
ends of their vertices and gives the matrices of the gluings.  An isomorphism of two of them acts
at the darts by matrices that satisfy the equations of the gluings, and vertex isomorphisms that
act at the darts by such matrices make an isomorphism.

## Main definitions

* `LowDimensionalTopology.GraphSystems.MarkedGraph`, with `vertexMap` of an isomorphism.
* `LowDimensionalTopology.GraphSystems.MarkedGraph.isoOfExact`.

## Main results

* `LowDimensionalTopology.GraphSystems.MarkedGraph.exists_matrices`.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace LowDimensionalTopology.GraphSystems

universe u

variable {K K' : Type u} [Group K] [Group K'] {V V' D D' : Type}

/-- A graph of groups with marked vertices and the matrices of its gluings. -/
structure MarkedGraph (Γ : GraphGroup K V D) (G : V → Type u) [∀ v, Group (G v)] where
  /-- The marked vertices. -/
  vertex : ∀ v, MarkedVertex (G v)
  /-- The groups of the vertices are those of the graph. -/
  equiv : ∀ v, G v ≃* Γ.grp v
  /-- The number of the end of a dart. -/
  num : D → ℕ
  /-- Darts have different numbers. -/
  num_injective : Function.Injective num
  /-- It is an end of the vertex at the start. -/
  num_mem : ∀ d, num d ∈ (vertex (Γ.src d)).ends
  /-- The matrix of the gluing. -/
  mat : D → Matrix (Fin 2) (Fin 2) ℤ
  /-- The end marks the subgroup of the dart. -/
  range_mark : ∀ d, (((vertex (Γ.src d)).mark (num d)).map
    ((Γ.grp _).subtype.comp (equiv _).toMonoidHom)).range = Γ.edge d
  /-- The marking is injective. -/
  injective_mark : ∀ d, ((vertex (Γ.src d)).mark (num d)).Injective
  /-- The gluing is the map of the matrix. -/
  glued : ∀ d, MarkedEnd.IsGlued (Γ.tr d)
    (((vertex (Γ.src d)).mark (num d)).map ((Γ.grp _).subtype.comp (equiv _).toMonoidHom))
    (((vertex (Γ.tgt d)).mark (num (Γ.rev d))).map
      ((Γ.grp _).subtype.comp (equiv _).toMonoidHom)) (mat d)

namespace MarkedGraph

variable {Γ : GraphGroup K V D} {Γ' : GraphGroup K' V' D'} {G : V → Type u} {G' : V' → Type u}
  [∀ v, Group (G v)] [∀ v, Group (G' v)] (X : MarkedGraph Γ G) (X' : MarkedGraph Γ' G')

/-- The group of a vertex in the ambient group. -/
abbrev incl (v : V) : G v →* K := (Γ.grp v).subtype.comp (X.equiv v).toMonoidHom

/-- The inclusion is injective. -/
theorem injective_incl (v : V) : Function.Injective (X.incl v) :=
  Subtype.val_injective.comp (X.equiv v).injective

/-- The end of a dart is a marking of its subgroup. -/
theorem mem_range_mark {d : D} {v : V} (h : Γ.src d = v) (y : G v) :
    y ∈ ((X.vertex v).mark (X.num d)).range ↔ X.incl v y ∈ Γ.edge d := by
  subst h
  rw [← X.range_mark, MarkedEnd.range_map]
  exact (Subgroup.mem_map_iff_mem (X.injective_incl _)).symm

/-- The end of a dart is injectively marked. -/
theorem injective_mark_at {d : D} {v : V} (h : Γ.src d = v) :
    ((X.vertex v).mark (X.num d)).Injective := by
  subst h
  exact X.injective_mark d

/-- The gluing of a dart, at named ends. -/
theorem glued_at {d e : D} {v w : V} (h : Γ.src d = v) (he : Γ.rev d = e) (h' : Γ.src e = w) :
    MarkedEnd.IsGlued (Γ.tr d) (((X.vertex v).mark (X.num d)).map (X.incl v))
      (((X.vertex w).mark (X.num e)).map (X.incl w)) (X.mat d) := by
  subst h he h'
  exact X.glued d

/-- The matrices of opposite darts are inverse. -/
theorem mat_rev_mul (d : D) : X.mat (Γ.rev d) * X.mat d = 1 := by
  refine MarkedEnd.IsGlued.mul_eq_one ?_ (X.glued d) (X.glued_at rfl (Γ.rev_rev d) rfl)
    fun z hz => Γ.tr_rev d z ?_
  · rcases hm : (X.vertex (Γ.src d)).mark (X.num d) with m | m <;>
      have hinj := hm ▸ X.injective_mark d <;> exact (X.injective_incl _).comp hinj
  · rwa [← X.range_mark]

/-- An isomorphism of the graphs on the marked vertices. -/
def vertexMap (I : GraphGroup.Iso Γ Γ') (v : V) : G v ≃* G' (I.vertexEquiv v) :=
  (X.equiv v).trans ((I.grpEquiv v).trans (X'.equiv _).symm)

/-- The map on the marked vertices in the ambient group. -/
theorem incl_vertexMap (I : GraphGroup.Iso Γ Γ') (v : V) (y : G v) :
    X'.incl _ (X.vertexMap X' I v y) = (I.grpEquiv v (X.equiv v y) : K') := by
  simp [vertexMap, incl]

/-- **An isomorphism acts at the darts by matrices with the equations of the gluings.** -/
theorem exists_matrices (I : GraphGroup.Iso Γ Γ') : ∃ M : D → Matrix (Fin 2) (Fin 2) ℤ,
    (∀ d, ((X.vertex _).mark (X.num d)).ActsBy (X.vertexMap X' I (Γ.src d)).toMonoidHom
      ((X'.vertex _).mark (X'.num (I.dartEquiv d))) (M d)) ∧
    ∀ d, X'.mat (I.dartEquiv d) * M d = M (Γ.rev d) * X.mat d := by
  let c : ∀ d, G' (I.vertexEquiv (Γ.src d)) := fun d => (X'.equiv _).symm (I.conjAt d)
  have hc : ∀ d, X'.incl _ (c d) = I.conj d := fun d => by simp [c, incl, GraphGroup.Iso.conjAt]
  have hy : ∀ d (y : G (Γ.src d)),
      X'.incl _ ((c d)⁻¹ * X.vertexMap X' I _ y * c d) =
        (I.conj d)⁻¹ * (I.grpEquiv _ (X.equiv _ y) : K') * I.conj d := fun d y => by
    rw [map_mul, map_mul, map_inv, hc, incl_vertexMap]
  choose M hM using fun d => MarkedEnd.exists_actsAt
    (ψ := (X.vertexMap X' I (Γ.src d)).toMonoidHom) (X.vertexMap X' I _).injective
    (X.injective_mark d) (X'.injective_mark_at (I.src_eq d)) (c d) fun z => by
      obtain ⟨y, rfl⟩ := (X.vertexMap X' I (Γ.src d)).surjective z
      rw [X'.mem_range_mark (I.src_eq d), hy, ← I.edge_iff d]
      exact (Subgroup.mem_map_iff_mem (X.vertexMap X' I _).injective).trans
        (X.mem_range_mark rfl y)
  refine ⟨M, fun d => (hM d).actsBy, fun d => ?_⟩
  refine MarkedEnd.glue_eq (hM d) (hM (Γ.rev d)) (X.glued d)
    (X'.glued_at (I.src_eq d) (I.rev_eq d) (I.src_eq (Γ.rev d))) (X'.injective_incl _)
    (X'.injective_mark_at (I.src_eq _)) fun z hz z₂ hz₂ => ?_
  have ha : (X.equiv _ z : K) ∈ Γ.edge d := (X.mem_range_mark rfl z).1 hz
  have h := I.tr_eq d _ ha
  rw [show (⟨_, Γ.tr_mem_grp ha⟩ : Γ.grp (Γ.tgt d)) = X.equiv _ z₂ from Subtype.ext hz₂] at h
  simp only [MulEquiv.coe_toMonoidHom]
  rw [incl_vertexMap, hc, hy]
  exact h

variable {X X'} {π : V ≃ V'} {σ : D ≃ D'}

/-- **Exact actions with the equations of the gluings make an isomorphism.** -/
def isoOfExact (hsrc : ∀ d, Γ'.src (σ d) = π (Γ.src d)) (hrev : ∀ d, Γ'.rev (σ d) = σ (Γ.rev d))
    (ψ : ∀ v, G v ≃* G' (π v)) (M : D → Matrix (Fin 2) (Fin 2) ℤ) (c : ∀ d, G' (π (Γ.src d)))
    (hact : ∀ d, ((X.vertex _).mark (X.num d)).ActsExactly (ψ (Γ.src d)).toMonoidHom (c d)
      ((X'.vertex _).mark (X'.num (σ d))) (M d))
    (heq : ∀ d, X'.mat (σ d) * M d = M (Γ.rev d) * X.mat d) : GraphGroup.Iso Γ Γ' where
  vertexEquiv := π
  dartEquiv := σ
  src_eq := hsrc
  rev_eq := hrev
  grpEquiv v := (X.equiv v).symm.trans ((ψ v).trans (X'.equiv _))
  conj d := X'.incl _ (c d)
  conj_mem d := (X'.equiv _ (c d)).2
  edge_iff d a := by
    obtain ⟨y, rfl⟩ := (X.equiv _).surjective a
    rw [show (X.equiv _ y : K) = X.incl _ y from rfl, ← X.mem_range_mark rfl,
      (hact d).actsAt.mem_iff (ψ _).injective, X'.mem_range_mark (hsrc d)]
    simp [incl]
  tr_eq d a ha := by
    obtain ⟨y, hy⟩ := (X.equiv _).surjective ⟨a, Γ.edge_le d ha⟩
    obtain ⟨z, hz⟩ := (X.equiv _).surjective ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩
    have hya : X.incl _ y = a := congrArg Subtype.val hy
    have h := MarkedEnd.transport (ι₂' := X'.incl _) (hact d) (hact (Γ.rev d)) (X.glued d)
      (X'.glued_at (hsrc d) (hrev d) (hsrc (Γ.rev d))) (X.injective_incl _) (heq d)
      ((X.mem_range_mark rfl y).2 (hya ▸ ha)) (z₂ := z)
      (by rw [hya]; exact (congrArg Subtype.val hz).symm)
    rw [← hy, ← hz]
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rw [map_mul (X'.incl (π (Γ.src d))), map_mul, map_inv] at h
    exact h

/-- The isomorphism is the given one on the marked vertices. -/
theorem vertexMap_isoOfExact (hsrc : ∀ d, Γ'.src (σ d) = π (Γ.src d))
    (hrev : ∀ d, Γ'.rev (σ d) = σ (Γ.rev d))
    (ψ : ∀ v, G v ≃* G' (π v)) (M : D → Matrix (Fin 2) (Fin 2) ℤ) (c : ∀ d, G' (π (Γ.src d)))
    (hact : ∀ d, ((X.vertex _).mark (X.num d)).ActsExactly (ψ (Γ.src d)).toMonoidHom (c d)
      ((X'.vertex _).mark (X'.num (σ d))) (M d))
    (heq : ∀ d, X'.mat (σ d) * M d = M (Γ.rev d) * X.mat d) (v : V) :
    X.vertexMap X' (isoOfExact hsrc hrev ψ M c hact heq) v = ψ v :=
  MulEquiv.ext fun y => by
    show (X'.equiv _).symm (X'.equiv _ (ψ v ((X.equiv v).symm (X.equiv v y)))) = _
    rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    rfl

end MarkedGraph

end LowDimensionalTopology.GraphSystems
