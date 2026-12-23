/-
The group of a code is the group of a graph of groups that it marks.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Basic
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Action

/-!
# Markings of graphs of groups by codes

A marking numbers the vertices and the pairs of opposite darts, identifies the vertex groups with
the groups of the listed presentations, takes the listed pairs of an edge to generators of the
subgroup of its dart and their images, and the first edges to the spanning tree.

## Main definitions

* `LowDimensionalTopology.GraphCode.Marking`.

## Main results

* `LowDimensionalTopology.GraphCode.Marking.exists_mulEquiv`: the presented group of the code is the group
  of the graph.
-/

open NormalSurfaces.Conjugacy (GenWord)

namespace LowDimensionalTopology.GraphCode

universe u

variable {K : Type u} [Group K] {V D : Type}

/-- A code marks a graph of groups. -/
structure Marking (c : GraphCode) (Γ : GraphGroup K V D) where
  /-- The numbering of the vertices. -/
  vertexEquiv : Fin c.numVertices ≃ V
  /-- The vertex groups. -/
  grpEquiv : ∀ v : Fin c.numVertices, listedGroup (c.vertex v) ≃* Γ.grp (vertexEquiv v)
  /-- The numbering of the darts, the marked direction first. -/
  dartEquiv : Fin c.numEdges × Bool ≃ D
  /-- Opposite darts have the same number. -/
  rev_dartEquiv : ∀ k b, Γ.rev (dartEquiv (k, b)) = dartEquiv (k, !b)
  /-- The first end of an edge. -/
  fstEnd : Fin c.numEdges → Fin c.numVertices
  /-- The second end of an edge. -/
  sndEnd : Fin c.numEdges → Fin c.numVertices
  /-- The first end is the listed one. -/
  fstEnd_eq : ∀ k : Fin c.numEdges, (c.edge k).1.1 = fstEnd k
  /-- The second end is the listed one. -/
  sndEnd_eq : ∀ k : Fin c.numEdges, (c.edge k).1.2 = sndEnd k
  /-- A dart starts at the first end. -/
  src_dartEquiv : ∀ k, Γ.src (dartEquiv (k, true)) = vertexEquiv (fstEnd k)
  /-- It ends at the second. -/
  tgt_dartEquiv : ∀ k, Γ.tgt (dartEquiv (k, true)) = vertexEquiv (sndEnd k)
  /-- The first words generate the subgroup of the dart. -/
  edge_eq : ∀ k : Fin c.numEdges, Γ.edge (dartEquiv (k, true)) = Subgroup.closure
    {a | ∃ q ∈ (c.edge k).2, a = (grpEquiv (fstEnd k) (listedVal _ q.1) : K)}
  /-- The gluing takes them to the second words. -/
  tr_eq : ∀ k : Fin c.numEdges, ∀ q ∈ (c.edge k).2,
    Γ.tr (dartEquiv (k, true)) (grpEquiv (fstEnd k) (listedVal _ q.1) : K) =
      (grpEquiv (sndEnd k) (listedVal _ q.2) : K)
  /-- The tree of the graph is that of the code. -/
  exists_parent_iff : ∀ d, (∃ v h, Γ.parent v h = d) ↔
    ∃ k : Fin c.numEdges, (k : ℕ) + 1 < c.numVertices ∧ d = dartEquiv (k, true)

/-- **The group of a code is that of the marked graph**, the vertices and edges going to their
marks. -/
theorem Marking.exists_mulEquiv {c : GraphCode} {Γ : GraphGroup K V D} (M : Marking c Γ)
    (hwf : c.isWellFormed = true) :
    ∃ Φ : listedGroup c.presentation ≃* Γ.Group,
      (∀ v x, Φ (c.incl v x) = Γ.vert (M.vertexEquiv v) (M.grpEquiv v x)) ∧
        ∀ k : Fin c.numEdges, Φ (c.edgeVal k) = Γ.dart (M.dartEquiv (k, true)) := by
  -- from the code
  let t : ℕ → Γ.Group := fun k =>
    if h : k < c.numEdges then Γ.dart (M.dartEquiv (⟨k, h⟩, true)) else 1
  have htk : ∀ k : Fin c.numEdges, t k = Γ.dart (M.dartEquiv (k, true)) := fun k => dif_pos k.2
  obtain ⟨F, hFv, hFe⟩ := exists_hom (c := c)
    (fun v => (Γ.vert (M.vertexEquiv v)).comp (M.grpEquiv v).toMonoidHom) t
    (fun k hk ht => by
      obtain ⟨v, h, hv⟩ := (M.exists_parent_iff _).2 ⟨⟨k, hk⟩, ht, rfl⟩
      rw [show t k = _ from htk ⟨k, hk⟩, ← hv, Γ.dart_parent])
    hwf (fun k hk u v hu hv q hq => by
      have hu' : u = M.fstEnd ⟨k, hk⟩ := Fin.ext (hu.symm.trans (M.fstEnd_eq ⟨k, hk⟩))
      have hv' : v = M.sndEnd ⟨k, hk⟩ := Fin.ext (hv.symm.trans (M.sndEnd_eq ⟨k, hk⟩))
      subst hu' hv'
      have ha : (M.grpEquiv (M.fstEnd ⟨k, hk⟩) (listedVal _ q.1) : K) ∈
          Γ.edge (M.dartEquiv (⟨k, hk⟩, true)) := by
        rw [M.edge_eq]
        exact Subgroup.subset_closure ⟨q, hq, rfl⟩
      have h := Γ.vert_mul_dart ha
      rw [show t k = _ from htk ⟨k, hk⟩]
      refine Eq.trans ?_ (h.trans ?_)
      · exact congrArg (· * _) (GraphGroup.vert_congr (M.src_dartEquiv _).symm rfl)
      · exact congrArg (_ * ·) (GraphGroup.vert_congr (M.tgt_dartEquiv _) (M.tr_eq ⟨k, hk⟩ q hq)))
  -- to the code
  let ρ : (Σ v, Γ.grp v) ⊕ D → listedGroup c.presentation
    | .inl x => c.incl (M.vertexEquiv.symm x.1) ((M.grpEquiv (M.vertexEquiv.symm x.1)).symm
        ⟨x.2, by rw [Equiv.apply_symm_apply]; exact x.2.2⟩)
    | .inr d => bif (M.dartEquiv.symm d).2 then c.edgeVal (M.dartEquiv.symm d).1
        else (c.edgeVal (M.dartEquiv.symm d).1)⁻¹
  have hρv : ∀ v a, ρ (.inl ⟨M.vertexEquiv v, a⟩) = c.incl v ((M.grpEquiv v).symm a) := by
    intro v a
    simp only [ρ]
    generalize_proofs ha
    revert ha
    rw [Equiv.symm_apply_apply]
    exact fun _ => rfl
  have hρv' : ∀ w (a : Γ.grp w) v, w = M.vertexEquiv v → ∀ x : listedGroup (c.vertex v),
      (a : K) = M.grpEquiv v x → ρ (.inl ⟨w, a⟩) = c.incl v x := by
    intro w a v hw x hax
    subst hw
    rw [hρv, show a = M.grpEquiv v x from Subtype.ext hax, MulEquiv.symm_apply_apply]
  have hρd : ∀ k b, ρ (.inr (M.dartEquiv (k, b))) =
      bif b then c.edgeVal k else (c.edgeVal k)⁻¹ := fun k b => by simp [ρ]
  -- the relation of a marked dart
  have hedge : ∀ (k : Fin c.numEdges) (a : K), a ∈ Γ.edge (M.dartEquiv (k, true)) →
      ∃ x y, (a = (M.grpEquiv (M.fstEnd k) x : K)) ∧
        (Γ.tr (M.dartEquiv (k, true)) a = (M.grpEquiv (M.sndEnd k) y : K)) ∧
        c.incl (M.fstEnd k) x * c.edgeVal k = c.edgeVal k * c.incl (M.sndEnd k) y := by
    intro k a ha
    have ha' := ha
    rw [M.edge_eq] at ha
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      obtain ⟨q, hq, rfl⟩ := h
      exact ⟨_, _, rfl, M.tr_eq k q hq, incl_mul_edgeVal k.2 (M.fstEnd_eq k) (M.sndEnd_eq k) hq⟩
    | one => exact ⟨1, 1, by simp, by simp, by simp⟩
    | mul a a' h h' ih ih' =>
      rw [← M.edge_eq] at h h'
      obtain ⟨x, y, hx, hy, hxy⟩ := ih h
      obtain ⟨x', y', hx', hy', hxy'⟩ := ih' h'
      refine ⟨x * x', y * y', by simp [hx, hx'], ?_, ?_⟩
      · rw [Γ.tr_mul _ _ h _ h', hy, hy']
        simp
      · rw [map_mul, map_mul, mul_assoc, hxy', ← mul_assoc, hxy, mul_assoc]
    | inv a h ih =>
      rw [← M.edge_eq] at h
      obtain ⟨x, y, hx, hy, hxy⟩ := ih h
      refine ⟨x⁻¹, y⁻¹, by simp [hx], ?_, ?_⟩
      · have h1 := Γ.tr_mul _ _ h _ (inv_mem h)
        rw [mul_inv_cancel, Γ.tr_one, hy] at h1
        rw [eq_inv_of_mul_eq_one_right h1.symm]
        simp
      · rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hxy, mul_inv_cancel_right]
  have hrel : ∀ r ∈ Γ.relations, FreeGroup.lift ρ r = 1 := by
    rintro r (((⟨v, a, b, rfl⟩ | ⟨d, rfl⟩) | ⟨d, a, ha, rfl⟩) | ⟨v, h, rfl⟩)
    · obtain ⟨v, rfl⟩ := M.vertexEquiv.surjective v
      simp [hρv, map_mul]
    · obtain ⟨⟨k, b⟩, rfl⟩ := M.dartEquiv.surjective d
      simp only [map_mul, FreeGroup.lift_apply_of, M.rev_dartEquiv, hρd]
      cases b <;> simp
    · obtain ⟨⟨k, b⟩, rfl⟩ := M.dartEquiv.surjective d
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hρd, mul_inv_eq_one]
      cases b
      · have hb := Γ.tr_mem _ a ha
        simp only [M.rev_dartEquiv, Bool.not_false] at hb
        obtain ⟨x, y, hx, hy, hxy⟩ := hedge k _ hb
        have hback := Γ.tr_rev _ a ha
        rw [M.rev_dartEquiv, Bool.not_false, hy] at hback
        rw [hρv' _ _ (M.sndEnd k) (by rw [← M.tgt_dartEquiv, GraphGroup.tgt, M.rev_dartEquiv]; rfl)
            y hback.symm,
          hρv' _ _ (M.fstEnd k) (by rw [← M.src_dartEquiv, GraphGroup.tgt, M.rev_dartEquiv]; rfl)
            x hx, cond_false, mul_inv_eq_iff_eq_mul, mul_assoc, hxy, inv_mul_cancel_left]
      · obtain ⟨x, y, hx, hy, hxy⟩ := hedge k a ha
        rw [hρv' _ _ _ (M.src_dartEquiv k) x hx, hρv' _ _ _ (M.tgt_dartEquiv k) y hy, cond_true,
          hxy]
    · obtain ⟨k, hk, hd⟩ := (M.exists_parent_iff _).1 ⟨v, h, rfl⟩
      rw [FreeGroup.lift_apply_of, hd, hρd, cond_true, edgeVal_eq_one k.2 hk]
  let G : Γ.Group →* listedGroup c.presentation := PresentedGroup.toGroup hrel
  have hGv : ∀ v a, G (Γ.vert v a) = ρ (.inl ⟨v, a⟩) := fun v a => PresentedGroup.toGroup.of hrel
  have hGd : ∀ d, G (Γ.dart d) = ρ (.inr d) := fun d => PresentedGroup.toGroup.of hrel
  have hF : ∀ v x, F (c.incl v x) = Γ.vert (M.vertexEquiv v) (M.grpEquiv v x) :=
    fun v x => DFunLike.congr_fun (hFv v) x
  have hFd : ∀ k : Fin c.numEdges, F (c.edgeVal k) = Γ.dart (M.dartEquiv (k, true)) :=
    fun k => (hFe k k.2).trans (htk k)
  refine ⟨F.toMulEquiv G (hom_ext (fun v => MonoidHom.ext fun x => ?_) fun k hk => ?_)
    (PresentedGroup.ext fun y => ?_), hF, hFd⟩
  · change G (F (c.incl v x)) = c.incl v x
    rw [hF, hGv, hρv, MulEquiv.symm_apply_apply]
  · change G (F (c.edgeVal k)) = c.edgeVal k
    rw [show F (c.edgeVal k) = _ from hFd ⟨k, hk⟩, hGd, hρd]
    rfl
  · rcases y with ⟨w, a⟩ | d
    · obtain ⟨v, rfl⟩ := M.vertexEquiv.surjective w
      change F (G (Γ.vert _ a)) = Γ.vert _ a
      rw [hGv, hρv, hF, MulEquiv.apply_symm_apply]
    · obtain ⟨⟨k, b⟩, rfl⟩ := M.dartEquiv.surjective d
      change F (G (Γ.dart _)) = Γ.dart _
      rw [hGd, hρd]
      cases b
      · rw [cond_false, map_inv, hFd, ← Γ.dart_rev, M.rev_dartEquiv]
        rfl
      · exact hFd k

end LowDimensionalTopology.GraphCode
