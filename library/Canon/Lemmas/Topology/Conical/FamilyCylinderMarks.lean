/-
The marks of the cylinder from a simplex of families to one of its simplices of members.
-/
import Canon.Lemmas.Topology.Conical.FamilyMarks

/-!
# The marks of the cylinder to a member

The cylinder from a simplex of families over `⟨m⟩` to the simplex of members of index `i` has at
each vertex the family or the member.  A marking of it follows one member of the simplex of
families, with the same marked simplex of manifolds.

## Main results

* `Topology.SnglrFam.cylIdx`, `Topology.SnglrFam.IsUnmark`
* `Topology.SnglrFam.exists_isUnmark`
* `Topology.SnglrFam.IsUnmark.member_eq`, `Topology.SnglrFam.IsUnmark.map`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set InfinityCat

noncomputable section

namespace Topology.SnglrFam

/-- The member of a family that a member of the cylinder is. -/
def cylIdx (ε : Fin 2) (x : SnglrFam) (j : Fin x.card) (k : Fin (cylObj ε x j).card) :
    Fin x.card :=
  match ε, k with
  | 0, k => k
  | 1, _ => j

/-- A marked morphism of the cylinder follows a marked morphism of families and has its
embedding. -/
theorem cyl_map_sigma {y z : SnglrFam} {e : SimplexCategoryᵒᵖ} (w : (sHom y z).obj e)
    (ε ε' : Fin 2) (jy : Fin y.card) (jz : Fin z.card) (ky : Fin (cylObj ε y jy).card)
    (kz : Fin (cylObj ε' z jz).card)
    (h : HomSimplex.index (CoherentNerve.sComp (CoherentNerve.constSimplex (cylIncl ε y jy) e)
      (CoherentNerve.sComp w (CoherentNerve.constSimplex (cylProj ε' z jz) e))) ky = some kz) :
    ∃ h' : HomSimplex.index w (cylIdx ε y jy ky) = some (cylIdx ε' z jz kz),
      (⟨_, _, HomSimplex.map (CoherentNerve.sComp
          (CoherentNerve.constSimplex (cylIncl ε y jy) e)
          (CoherentNerve.sComp w (CoherentNerve.constSimplex (cylProj ε' z jz) e))) ky kz h⟩ :
        Σ A A' : SnglrInfty, (embeddingSpace A.space A'.space).obj e) =
      ⟨_, _, HomSimplex.map w (cylIdx ε y jy ky) (cylIdx ε' z jz kz) h'⟩ := by
  have hincl : CoherentNerve.constSimplex (memberIncl y jy) e = memberInclAt y jy e :=
    constSimplex_memberIncl y jy e
  have hproj : CoherentNerve.constSimplex (memberHom z jz) e = memberHomAt z jz e :=
    constSimplex_memberHom z jz e
  let v : HomSimplex y z e := w
  fin_cases ε <;> fin_cases ε'
  · have he : CoherentNerve.sComp (CoherentNerve.constSimplex (𝟙 y) e)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (𝟙 z) e)) = w := by
      rw [CoherentNerve.constSimplex_id, CoherentNerve.constSimplex_id, CoherentNerve.sId_comp,
        CoherentNerve.sComp_id]
    exact ⟨(congrFun (congrArg HomSimplex.index he) ky).symm.trans h,
      congrArg (fun q => (⟨_, _, q⟩ : Σ A A' : SnglrInfty,
        (embeddingSpace A.space A'.space).obj e)) (map_congr he h _)⟩
  · have he : CoherentNerve.sComp (CoherentNerve.constSimplex (𝟙 y) e)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom z jz) e)) =
          compSimplex v (memberHomAt z jz e) := by
      rw [CoherentNerve.constSimplex_id, CoherentNerve.sId_comp, hproj]
      rfl
    have h₁ : (compSimplex v (memberHomAt z jz e)).index ky = some kz :=
      (congrFun (congrArg HomSimplex.index he) ky).symm.trans h
    obtain ⟨l, hl, hl'⟩ := exists_of_bind_eq h₁
    obtain rfl : l = jz := Option.some_injective _ (eq_of_memberIndex_eq_some z jz hl')
    obtain rfl : kz = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨hl, congrArg (fun q => (⟨_, _, q⟩ : Σ A A' : SnglrInfty,
      (embeddingSpace A.space A'.space).obj e))
      ((map_congr he h h₁).trans (Subtype.ext (funext fun u => ?_)))⟩
    exact map_comp_memberHomAt l v ky (0 : Fin 1) hl h₁ u
  · have he : CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl y jy) e)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (𝟙 z) e)) =
          compSimplex (memberInclAt y jy e) v := by
      rw [CoherentNerve.constSimplex_id, CoherentNerve.sComp_id, hincl]
      rfl
    obtain rfl : ky = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have h₁ : v.index jy = some kz := (congrFun (congrArg HomSimplex.index he) _).symm.trans h
    refine ⟨h₁, congrArg (fun q => (⟨_, _, q⟩ : Σ A A' : SnglrInfty,
      (embeddingSpace A.space A'.space).obj e)) ((map_congr he h h₁).trans ?_)⟩
    exact compMap_eq (memberInclAt y jy e) v (i := (0 : Fin 1)) (l := kz) h₁ rfl h₁
  · have he : CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl y jy) e)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom z jz) e)) =
          compSimplex (memberInclAt y jy e) (compSimplex v (memberHomAt z jz e)) := by
      rw [hincl, hproj]
      rfl
    obtain rfl : ky = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : kz = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have h₁ : (compSimplex v (memberHomAt z jz e)).index jy = some (0 : Fin 1) :=
      (congrFun (congrArg HomSimplex.index he) _).symm.trans h
    obtain ⟨l, hl, hl'⟩ := exists_of_bind_eq h₁
    obtain rfl : l = jz := Option.some_injective _ (eq_of_memberIndex_eq_some z jz hl')
    refine ⟨hl, congrArg (fun q => (⟨_, _, q⟩ : Σ A A' : SnglrInfty,
      (embeddingSpace A.space A'.space).obj e))
      ((map_congr he h h₁).trans (Subtype.ext (funext fun u => ?_)))⟩
    refine (congrFun (congrArg Subtype.val (compMap_eq (memberInclAt y jy e)
      (compSimplex v (memberHomAt z l e)) (i := (0 : Fin 1)) (l := (0 : Fin 1))
      h₁ rfl h₁)) u).trans ?_
    exact map_comp_memberHomAt l v jy (0 : Fin 1) hl h₁ (u.1, u.2)

variable {m : ℕ} {d : SimplexCategoryᵒᵖ} {σ : snglrTensorNerve.obj d}

/-- The marking `S` of the cylinder follows the member of index `j`. -/
def IsUnmark (hσ : IsOverPt m σ) (i : Fin m)
    (t : ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2) (S : snglrMarkedNerve.obj d) (j : Fin m) :
    Prop :=
  ∀ v, ∃ k : Fin (cylObj (t v) (σ.obj ⟨v⟩) (Fin.cast (hσ.card v).symm i)).card,
    S.obj ⟨v⟩ = ⟨_, k⟩ ∧ cylIdx (t v) (σ.obj ⟨v⟩) _ k = Fin.cast (hσ.card v).symm j

/-- A marking of the cylinder follows one member, with the same marked simplex. -/
theorem exists_isUnmark (hσ : IsOverPt m σ) (i : Fin m)
    (t : ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2) (S : snglrMarkedNerve.obj d)
    (h : snglrMarkedNerve.forget.app d S = (cylData hσ i t).functor) :
    ∃ j, IsUnmark hσ i t S j ∧
      snglrMarkedNerve.member.app d S = snglrMarkedNerve.member.app d (markAt hσ j) := by
  obtain ⟨o, mp, p₁, p₂⟩ := S
  let T := EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))))
    SnglrFam
  let C : T := (cylData hσ i t).functor
  have hT : @Eq T _ C := h
  have hfam : ∀ v, ∃ k, o ⟨v⟩ = ⟨cylObj (t v) (σ.obj ⟨v⟩) (Fin.cast (hσ.card v).symm i), k⟩ :=
    fun v => by
      have hv : (o ⟨v⟩).fam = cylObj (t v) (σ.obj ⟨v⟩) (Fin.cast (hσ.card v).symm i) :=
        congrArg (fun F : T => F.obj ⟨v⟩) hT
      rcases ho : o ⟨v⟩ with ⟨F, k⟩
      rw [ho] at hv
      obtain rfl := hv
      exact ⟨k, rfl⟩
  choose κ hκ using hfam
  obtain rfl : o = fun v => ⟨_, κ v.as⟩ := funext fun v => hκ v.as
  have hmap := congr_arg_heq (fun F : T => F.map) hT
  have hm := congrFun₂ (eq_of_heq hmap)
  have key : ∀ (a b : ULift.{0} (Fin (d.unop.len + 1))) (e : SimplexCategoryᵒᵖ)
      (v : (CoherentNerve.Chains a b).obj e),
      ∃ hc : HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app e v) (cylIdx (t a) _ _ (κ a)) =
          some (cylIdx (t b) _ _ (κ b)),
        (⟨_, _, HomSimplex.map ((mp ⟨a⟩ ⟨b⟩).app e v).1 (κ a) (κ b)
            ((mp ⟨a⟩ ⟨b⟩).app e v).2⟩ :
          Σ A A' : SnglrInfty, (embeddingSpace A.space A'.space).obj e) =
        ⟨_, _, HomSimplex.map ((σ.map ⟨a⟩ ⟨b⟩).app e v) _ _ hc⟩ := by
    intro a b e v
    have he : ((mp ⟨a⟩ ⟨b⟩).app e v).1 = (C.map ⟨a⟩ ⟨b⟩).app e v :=
      (ConcreteCategory.congr_hom (congr_app (hm ⟨a⟩ ⟨b⟩) e) v :)
    have hidx := ((mp ⟨a⟩ ⟨b⟩).app e v).2
    obtain ⟨hc, hmap⟩ := cyl_map_sigma ((σ.map ⟨a⟩ ⟨b⟩).app e v) (t a) (t b) _ _ (κ a) (κ b)
      ((congrFun (congrArg HomSimplex.index he) _).symm.trans hidx)
    refine ⟨hc, Eq.trans ?_ hmap⟩
    exact congrArg (fun q => (⟨_, _, q⟩ : Σ A A' : SnglrInfty,
      (embeddingSpace A.space A'.space).obj e)) (map_congr he hidx _)
  let j : Fin m := Fin.cast (hσ.card (firstVertex d).as)
    (cylIdx (t (firstVertex d).as) _ _ (κ (firstVertex d).as))
  have hj : ∀ v, cylIdx (t v) _ _ (κ v) = Fin.cast (hσ.card v).symm j := fun v => by
    have hab : (firstVertex d).as ≤ v := Fin.zero_le v.down
    obtain ⟨hc, -⟩ := key _ v (op ⦋0⦌) (CoherentNerve.Chains.edge _ _ hab (op ⦋0⦌))
    have h₁ := Option.some_injective _ (hc.symm.trans (hσ.index _ v _ _ _))
    exact h₁.trans (Fin.ext rfl)
  refine ⟨j, fun v => ⟨κ v, rfl, hj v⟩,
    CoherentNerve.enrichedFunctor_ext_of_sigma fun a b e v => ?_⟩
  obtain ⟨hc, hmap⟩ := key a.as b.as e v
  refine hmap.trans ?_
  have hmark : ∀ {p q p' q'} (hp : p = p') (hq : q = q')
      (h₁ : HomSimplex.index ((σ.map a b).app e v) p = some q)
      (h₂ : HomSimplex.index ((σ.map a b).app e v) p' = some q'),
      (⟨_, _, HomSimplex.map ((σ.map a b).app e v) p q h₁⟩ :
        Σ A A' : SnglrInfty, (embeddingSpace A.space A'.space).obj e) =
      ⟨_, _, HomSimplex.map ((σ.map a b).app e v) p' q' h₂⟩ := by
    intro p q p' q' hp hq h₁ h₂
    subst hp hq
    rfl
  exact hmark (hj a.as) (hj b.as) hc _

theorem IsUnmark.eq {hσ : IsOverPt m σ} {i : Fin m} {t} {S : snglrMarkedNerve.obj d} {j j' : Fin m}
    (h : IsUnmark hσ i t S j) (h' : IsUnmark hσ i t S j') : j = j' := by
  obtain ⟨k, hk, hj⟩ := h (firstVertex d).as
  obtain ⟨k', hk', hj'⟩ := h' (firstVertex d).as
  obtain rfl : k = k' := eq_of_heq (Sigma.mk.inj_iff.1 (hk.symm.trans hk')).2
  exact Fin.cast_injective _ (hj.symm.trans hj')

/-- The member that a marking follows is that of its marked simplex. -/
theorem IsUnmark.member_eq {hσ : IsOverPt m σ} {i : Fin m} {t} {S : snglrMarkedNerve.obj d}
    {j : Fin m} (hj : IsUnmark hσ i t S j)
    (h : snglrMarkedNerve.forget.app d S = (cylData hσ i t).functor) :
    snglrMarkedNerve.member.app d S = snglrMarkedNerve.member.app d (markAt hσ j) := by
  obtain ⟨j', hj', he⟩ := exists_isUnmark hσ i t S h
  rw [hj.eq hj', he]

/-- Following a member commutes with simplicial operators. -/
theorem IsUnmark.map {hσ : IsOverPt m σ} {i : Fin m} {t} {S : snglrMarkedNerve.obj d} {j : Fin m}
    (hj : IsUnmark hσ i t S j) {k : SimplexCategoryᵒᵖ} (θ : d ⟶ k)
    (hσ' : IsOverPt m (snglrTensorNerve.map θ σ)) :
    IsUnmark hσ' i (t.comp θ.unop.toOrderHom.uliftMap) (snglrMarkedNerve.map θ S) j :=
  fun v => hj (θ.unop.toOrderHom.uliftMap v)

/-- On a constant cylinder at the families a marking follows the member that it marks. -/
theorem IsUnmark.markAt_eq {hσ : IsOverPt m σ} {i : Fin m} {S : snglrMarkedNerve.obj d}
    {j : Fin m} (hj : IsUnmark hσ i (OrderHom.const _ 0) S j)
    (h : snglrMarkedNerve.forget.app d S = σ) : markAt hσ j = S := by
  refine marked_ext (fun v => ?_) ((forget_markAt _ _).trans h.symm)
  obtain ⟨k, hk, hkj⟩ := hj v.as
  refine Eq.trans ?_ hk.symm
  exact congrArg (Sigma.mk (σ.obj v)) hkj.symm

/-- On a constant cylinder at a member every marking follows that member. -/
theorem IsUnmark.eq_const_one {hσ : IsOverPt m σ} {i : Fin m} {S : snglrMarkedNerve.obj d}
    {j : Fin m} (hj : IsUnmark hσ i (OrderHom.const _ 1) S j) : j = i := by
  obtain ⟨k, -, hkj⟩ := hj (firstVertex d).as
  exact (Fin.cast_injective _ hkj).symm

end Topology.SnglrFam

end
