/-
The cones of members over an edge of families.
-/
import Canon.Lemmas.StratifiedFactorization.StarBasics
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.Lemmas.Topology.Conical.FamilyMarked

/-!
# The cone over a member of the target of an edge of families

An edge of families of singular manifolds gives, for each member of its target, the cone of
the embeddings of the members of the source sent to it.  The edge is exhaustive when all these
cones are decompositions, as they are for disjoint unions.

## Main definitions and results

* `BManifold.edgeCone e j` and `BManifold.IsExhaustiveEdge e`.
* `BManifold.member_mark_edgeCone`: the members of the marked simplices over the edge form the
  cone.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory SSet Topology
  InfinityCat CoherentNerve

noncomputable section

namespace BManifold

open SetBelowChain

variable (e : snglrTensorNerve _⦋1⦌)

/-- The morphism of families of an edge. -/
def edgeHom : e.obj ⟨⟨0⟩⟩ ⟶ e.obj ⟨⟨1⟩⟩ :=
  (CoherentNerve.underlying e).map (edgePath _ _ (show (0 : Fin 2) ≤ 1 by decide))

/-- The members of the source sent to a member of the target. -/
def ConeSource (j : Fin (e.obj ⟨⟨1⟩⟩).card) : Type 1 :=
  ULift.{1} {i : Fin (e.obj ⟨⟨0⟩⟩).card // SnglrFam.HomSimplex.index (edgeHom e) i = some j}

variable {e} {j : Fin (e.obj ⟨⟨1⟩⟩).card}

/-- The end of the edge at a member of the cone. -/
def coneEnd (p : SetBelowChain (ConeSource e j) 0) : Fin 2 :=
  match p with
  | Sum.inl _ => 0
  | Sum.inr _ => 1

theorem monotone_coneEnd : Monotone (coneEnd : SetBelowChain (ConeSource e j) 0 → Fin 2) :=
  fun p q h => match p, q, h with
  | Sum.inl _, Sum.inl _, _ => le_rfl
  | Sum.inl _, Sum.inr _, _ => Fin.zero_le _
  | Sum.inr _, Sum.inl _, h => h.elim
  | Sum.inr _, Sum.inr _, _ => le_rfl

variable (e j) in
/-- The marked family at a member of the cone. -/
def coneObj (p : SetBelowChain (ConeSource e j) 0) : SnglrFamPt :=
  match p with
  | Sum.inl i => ⟨e.obj ⟨⟨0⟩⟩, i.down.1⟩
  | Sum.inr _ => ⟨e.obj ⟨⟨1⟩⟩, j⟩

variable (e j) in
/-- The morphism of marked families between members of the cone. -/
def coneHom (p q : SetBelowChain (ConeSource e j) 0) (h : p ≤ q) :
    coneObj e j p ⟶ coneObj e j q :=
  match p, q, h with
  | Sum.inl _, Sum.inl _, h => eqToHom (congrArg (fun k => coneObj e j (Sum.inl k)) h)
  | Sum.inl i, Sum.inr _, _ => ⟨edgeHom e, i.down.2⟩
  | Sum.inr _, Sum.inl _, h => h.elim
  | Sum.inr _, Sum.inr _, _ => 𝟙 _

variable (e j) in
/-- The cone as a diagram of marked families. -/
def coneMarked : SetBelowChain (ConeSource e j) 0 ⥤ SnglrFamPt where
  obj := coneObj e j
  map {p q} h := coneHom e j p q (leOfHom h)
  map_id p := by
    cases p <;> rfl
  map_comp {p q r} h h' := by
    have hpq := leOfHom h
    have hqr := leOfHom h'
    match p, q, r, hpq, hqr with
    | Sum.inl i, Sum.inl i', Sum.inl i'', hpq, hqr =>
      obtain rfl : i = i' := hpq
      exact (Category.id_comp _).symm
    | Sum.inl i, Sum.inl i', Sum.inr _, hpq, _ =>
      obtain rfl : i = i' := hpq
      exact (Category.id_comp _).symm
    | Sum.inl _, Sum.inr _, Sum.inr _, _, _ => exact (Category.comp_id _).symm
    | Sum.inr _, Sum.inr _, Sum.inr _, _, _ => exact (Category.comp_id _).symm
    | Sum.inl _, Sum.inr _, Sum.inl _, _, hqr => exact hqr.elim
    | Sum.inr _, Sum.inr _, Sum.inl _, _, hqr => exact hqr.elim
    | Sum.inr _, Sum.inl _, _, hpq, _ => exact hpq.elim

variable (e j) in
/-- The cone of the members sent to `j`. -/
def edgeCone : SetBelowChain (ConeSource e j) 0 ⥤ SnglrInfty :=
  coneMarked e j ⋙ CoherentNerve.underlying SnglrFamPt.member

variable (e) in
/-- Over every member of the target the members sent to it form a decomposition. -/
def IsExhaustiveEdge : Prop :=
  ∀ j, IsDecomposition (edgeCone e j)

/-- The cone forgets to the edge. -/
theorem coneMarked_forget :
    coneMarked e j ⋙ CoherentNerve.underlying SnglrFamPt.forget =
      monotone_coneEnd.functor ⋙ ComposableArrows.mk₁ (edgeHom e) := by
  refine CategoryTheory.Functor.hext (fun p => by cases p <;> rfl) fun p q h => ?_
  have hpq := leOfHom h
  rw [Subsingleton.elim h (homOfLE hpq)]
  match p, q, hpq with
  | Sum.inl i, Sum.inl i', hpq =>
    obtain rfl : i = i' := hpq
    exact heq_of_eq (((coneMarked e j ⋙ CoherentNerve.underlying SnglrFamPt.forget).map_id _).trans
      ((monotone_coneEnd.functor ⋙ ComposableArrows.mk₁ (edgeHom e)).map_id (Sum.inl i)).symm)
  | Sum.inl i, Sum.inr k, hik => exact heq_of_eq (Equiv.symm_apply_apply _ _ :)
  | Sum.inr _, Sum.inl _, hpq => exact hpq.elim
  | Sum.inr k, Sum.inr k', _ =>
    obtain rfl : k = k' := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    exact heq_of_eq (((coneMarked e j ⋙ CoherentNerve.underlying SnglrFamPt.forget).map_id _).trans
      ((monotone_coneEnd.functor ⋙ ComposableArrows.mk₁ (edgeHom e)).map_id (Sum.inr k)).symm)

/-- A marked simplex with the families of the edge at the ends of the members of a simplex of
the cone, marked at these members, has the values of the cone as members. -/
theorem member_mark_edgeCone {d : SimplexCategoryᵒᵖ}
    (x : (nerve (SetBelowChain (ConeSource e j) 0)).obj d) (μ : snglrMarkedNerve.obj d)
    (hμ : snglrMarkedNerve.forget.app d μ = snglrTensorNerve.map
      (Quiver.Hom.op (show d.unop ⟶ ⦋1⦌ from SimplexCategory.Hom.mk
        ((⟨coneEnd, monotone_coneEnd⟩ : SetBelowChain (ConeSource e j) 0 →o Fin 2).comp
          ⟨x.obj, fun _ _ h => leOfHom (x.map (homOfLE h))⟩))) e)
    (hidx : ∀ a, (μ.obj ⟨⟨a⟩⟩).idx.1 = (coneObj e j (x.obj a)).idx.1) :
    snglrMarkedNerve.member.app d μ = (coneMap (edgeCone e j)).app d x := by
  let y : ComposableArrows SnglrFamPt d.unop.len := x ⋙ coneMarked e j
  have he : e = (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (edgeHom e)) :=
    CoherentNerve.eq_ofOrderFunctor_mk₁ e
  have hy : μ = (CoherentNerve.ofNerve SnglrFamPt).app d y := by
    refine SnglrFamPt.eq_of_forget_eq ?_ fun a => hidx a.down
    refine hμ.trans (Eq.trans ?_ (BManifold.forget_ofNerve (n := d) y).symm)
    refine (congrArg (snglrTensorNerve.map _) he).trans ?_
    refine (NatTrans.naturality_apply (CoherentNerve.ofNerve SnglrFam) _ _).symm.trans
      (congrArg ((CoherentNerve.ofNerve SnglrFam).app d) ?_)
    change _ = x ⋙ (coneMarked e j ⋙ CoherentNerve.underlying SnglrFamPt.forget)
    rw [coneMarked_forget]
    rfl
  rw [hy]
  exact BManifold.member_ofNerve (n := d) y

end BManifold
