/-
The members of a simplex of families of singular manifolds over a pointed set, as marked simplices.
-/
import Canon.Lemmas.Topology.Conical.FamilyFibre
import Canon.Lemmas.Topology.Conical.FamilyVertices

/-!
# The marks of a simplex of families over a pointed set

A simplex of families over `⟨m⟩` has one marking for each of its `m` members, and these are all
its markings.  The marked member is that of the simplex of members, and markings commute with
the simplicial operators.

## Main results

* `Topology.SnglrFam.markAt`, `Topology.SnglrFam.forget_markAt`, `Topology.SnglrFam.map_markAt`
* `Topology.SnglrFam.existsUnique_markAt`
* `Topology.SnglrFam.member_markAt_memberSimplex`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set InfinityCat

noncomputable section

namespace Topology.SnglrFam

variable {m : ℕ} {d : SimplexCategoryᵒᵖ} {σ : snglrTensorNerve.obj d}

/-- The marking of the member of index `i` of a simplex over `⟨m⟩`. -/
def markAt (hσ : IsOverPt m σ) (i : Fin m) : snglrMarkedNerve.obj d where
  obj a := ⟨σ.obj a, Fin.cast (hσ.card a.as).symm i⟩
  map a b :=
    { app := fun e => TypeCat.ofHom fun v => ⟨(σ.map a b).app e v,
        hσ.index a.as b.as e v _⟩
      naturality := fun e e' θ => by
        refine ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_
        exact NatTrans.naturality_apply (σ.map a b) θ v }
  map_id a := by
    ext e v
    refine Subtype.ext ?_
    exact ConcreteCategory.congr_hom (congr_app (σ.map_id a) e) v
  map_comp a b c := by
    ext e v
    refine Subtype.ext ?_
    exact ConcreteCategory.congr_hom (congr_app (σ.map_comp a b c) e) v

theorem forget_markAt (hσ : IsOverPt m σ) (i : Fin m) :
    snglrMarkedNerve.forget.app d (markAt hσ i) = σ := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
  refine (Category.comp_id _).trans ?_
  ext e v
  rfl

theorem markAt_obj (hσ : IsOverPt m σ) (i : Fin m) (a) :
    (markAt hσ i).obj a = ⟨σ.obj a, Fin.cast (hσ.card a.as).symm i⟩ :=
  rfl

theorem markAt_congr {σ' : snglrTensorNerve.obj d} (h : σ = σ') (hσ : IsOverPt m σ)
    (hσ' : IsOverPt m σ') (i : Fin m) : markAt hσ i = markAt hσ' i := by
  subst h
  rfl

/-- Markings commute with simplicial operators. -/
theorem map_markAt {k : SimplexCategoryᵒᵖ} (θ : d ⟶ k) (hσ : IsOverPt m σ)
    (hσ' : IsOverPt m (snglrTensorNerve.map θ σ)) (i : Fin m) :
    snglrMarkedNerve.map θ (markAt hσ i) = markAt hσ' i := by
  refine marked_ext (fun v => rfl) ?_
  rw [forget_markAt, NatTrans.naturality_apply snglrMarkedNerve.forget θ, forget_markAt]

/-- The index at the first vertex of a simplex with a chosen member. -/
abbrev firstVertex (d : SimplexCategoryᵒᵖ) :
    SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))) :=
  ⟨⟨0⟩⟩

/-- Different members have different markings. -/
theorem markAt_injective (hσ : IsOverPt m σ) : Function.Injective (markAt hσ) := fun i j h => by
  have h' := congrArg (fun S : snglrMarkedNerve.obj d => EnrichedFunctor.obj S (firstVertex d)) h
  exact Fin.cast_injective _ (eq_of_heq (Sigma.mk.inj_iff.1 h').2)

/-- The markings of a simplex over `⟨m⟩` are those of its members. -/
theorem existsUnique_markAt (hσ : IsOverPt m σ) (S : snglrMarkedNerve.obj d)
    (h : snglrMarkedNerve.forget.app d S = σ) : ∃! i, markAt hσ i = S := by
  subst h
  let i₀ : Fin m := Fin.cast (hσ.card (firstVertex d).as) (S.obj (firstVertex d)).idx
  refine ⟨i₀, marked_ext (fun v => ?_) (forget_markAt _ _), fun j hj => ?_⟩
  · have hab : (firstVertex d).as ≤ v.as := Fin.zero_le v.as.down
    let w := CoherentNerve.Chains.edge _ _ hab (op ⦋0⦌)
    have h₁ := hσ.index _ v.as (op ⦋0⦌) w (S.obj (firstVertex d)).idx
    have h₂ := ((S.map (firstVertex d) v).app (op ⦋0⦌) w).2
    have h₃ := Option.some_injective _ (h₂.symm.trans h₁)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg Fin.val h₃).symm))
  · have h' := congrArg
      (fun T : snglrMarkedNerve.obj d => EnrichedFunctor.obj T (firstVertex d)) hj
    have h'' := eq_of_heq (Sigma.mk.inj_iff.1 h').2
    exact Fin.ext (congrArg Fin.val h'' :)

/-- The embeddings of the simplex of members are those of the members. -/
theorem map_memberSimplex (hσ : IsOverPt m σ) (i : Fin m) (a b : ULift.{0} (Fin (d.unop.len + 1)))
    (e : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj e) (j l : Fin 1)
    (h : HomSimplex.index (((memberSimplex hσ i).map ⟨a⟩ ⟨b⟩).app e v) j = some l)
    (u : (Fin e.unop.len → ℝ) × ((σ.obj ⟨a⟩).mem (Fin.cast (hσ.card a).symm i)).space.carrier) :
    (HomSimplex.map (((memberSimplex hσ i).map ⟨a⟩ ⟨b⟩).app e v) j l h).1 u =
      (HomSimplex.map ((σ.map ⟨a⟩ ⟨b⟩).app e v) (Fin.cast (hσ.card a).symm i)
        (Fin.cast (hσ.card b).symm i) (hσ.index a b e v _)).1 u := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain rfl : l = 0 := Subsingleton.elim _ _
  let ia := Fin.cast (hσ.card a).symm i
  let ib := Fin.cast (hσ.card b).symm i
  let f := memberInclAt (σ.obj ⟨a⟩) ia e
  let w : HomSimplex (σ.obj ⟨a⟩) (σ.obj ⟨b⟩) e := (σ.map ⟨a⟩ ⟨b⟩).app e v
  let g := memberHomAt (σ.obj ⟨b⟩) ib e
  have he : ((memberSimplex hσ i).map ⟨a⟩ ⟨b⟩).app e v = compSimplex f (compSimplex w g) := by
    show CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl _ ia) e)
      (CoherentNerve.sComp ((σ.map ⟨a⟩ ⟨b⟩).app e v) (CoherentNerve.constSimplex
        (memberHom _ ib) e)) = _
    rw [constSimplex_memberIncl, constSimplex_memberHom]
    rfl
  have hg : (compSimplex w g).index ia = some (0 : Fin 1) := by
    change (w.index ia).bind (memberIndex _ ib) = _
    rw [hσ.index a b e v]
    exact memberIndex_self _ _
  rw [map_congr (f := ((memberSimplex hσ i).map ⟨a⟩ ⟨b⟩).app e v) he h
    ((congrFun (congrArg HomSimplex.index he) _).symm.trans h)]
  change (compMap f (compSimplex w g) (0 : Fin 1) (0 : Fin 1) hg).1 u = _
  refine (congrFun (congrArg Subtype.val
    (compMap_eq f (compSimplex w g) (i := (0 : Fin 1)) (l := (0 : Fin 1)) hg rfl hg)) u).trans ?_
  exact map_comp_memberHomAt ib w ia (0 : Fin 1) (hσ.index a b e v ia) hg (u.1, u.2)

/-- The marked member is that of the simplex of members. -/
theorem member_markAt_memberSimplex (hσ : IsOverPt m σ) (i : Fin m) :
    snglrMarkedNerve.member.app d (markAt (σ := memberSimplex hσ i)
        (isOverPt_memberSimplex hσ i) 0) =
      snglrMarkedNerve.member.app d (markAt hσ i) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
  refine (Category.comp_id _).trans ?_
  ext e v
  refine Subtype.ext (funext fun u => ?_)
  exact map_memberSimplex hσ i a.as b.as e v (0 : Fin 1) (0 : Fin 1)
    ((isOverPt_memberSimplex hσ i).index a.as b.as e v _) u

end Topology.SnglrFam

end
