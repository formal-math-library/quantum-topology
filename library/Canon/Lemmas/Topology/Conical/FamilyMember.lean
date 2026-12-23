/-
The members of finite families of singular manifolds as retracts of the families.
-/
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.Topology.Conical.FamilyLift

/-!
# The members of a family of singular manifolds

The one-member family of a member of a family is a retract of the family, by the morphism that
keeps the member and discards the others and the morphism that includes it.  Simplices of
morphisms are determined by their composites with the morphisms to the members of the target,
and simplices of embeddings of members give one of the families.

## Main results

* `Topology.SnglrFam.memberHom`, `Topology.SnglrFam.memberIncl`: the retraction and inclusion.
* `Topology.SnglrFam.isStrictlyCoCartesian_memberHom`: the retraction is strictly coCartesian.
* `Topology.SnglrFam.sComp_memberHom_absorb`, `Topology.SnglrFam.sHom_ext_memberHom`,
  `Topology.SnglrFam.exists_sHom_of_members`.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set InfinityCat

noncomputable section

namespace Topology.SnglrFam

variable (X : SnglrFam) (j : Fin X.card)

/-- The indices of the morphism to a member. -/
def memberIndex (i : Fin X.card) : Option (Fin (single (X.mem j)).card) :=
  if i = j then some (0 : Fin 1) else none

theorem memberIndex_self : memberIndex X j j = some (0 : Fin 1) := if_pos rfl

theorem memberIndex_of_ne {i : Fin X.card} (h : i ≠ j) : memberIndex X j i = none := if_neg h

theorem eq_of_memberIndex_eq_some {i : Fin X.card} {l : Fin (single (X.mem j)).card}
    (h : memberIndex X j i = some l) : some i = some j := by
  by_cases hi : i = j
  · exact congrArg some hi
  · exact absurd ((memberIndex_of_ne X j hi).symm.trans h) (by simp)

/-- The simplex of morphisms to a member. -/
def memberHomAt (n : SimplexCategoryᵒᵖ) : HomSimplex X (single (X.mem j)) n :=
  ⟨⟨memberIndex X j, fun i _ h => idMap X n i j (eq_of_memberIndex_eq_some X j h)⟩,
    fun _ _ _ h h' hne => absurd (Option.some_injective _ ((eq_of_memberIndex_eq_some X j h).trans
      (eq_of_memberIndex_eq_some X j h').symm)) hne⟩

/-- The morphism from a family to the one-member family of a member. -/
def memberHom : X ⟶ single (X.mem j) :=
  memberHomAt X j _

/-- The simplex of inclusions of a member. -/
def memberInclAt (n : SimplexCategoryᵒᵖ) : HomSimplex (single (X.mem j)) X n :=
  ⟨⟨fun _ => some j, fun _ l h => idMap X n j l h⟩,
    fun i i' _ _ _ hne => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩

/-- The inclusion of the one-member family of a member. -/
def memberIncl : single (X.mem j) ⟶ X :=
  memberInclAt X j _

theorem idMap_apply (n : SimplexCategoryᵒᵖ) (i : Fin X.card) (h : some i = some i)
    (z : (Fin n.unop.len → ℝ) × (X.mem i).space.carrier) :
    (idMap X n i i h).1 z = z.2 :=
  rfl

theorem constSimplex_memberHom (n : SimplexCategoryᵒᵖ) :
    CoherentNerve.constSimplex (memberHom X j) n = memberHomAt X j n := by
  rw [constSimplex_eq]
  refine HomSimplex.ext' rfl fun i l e e' => Subtype.ext (funext fun z => ?_)
  obtain rfl : i = j := Option.some_injective _ (eq_of_memberIndex_eq_some X j e)
  rfl

theorem constSimplex_memberIncl (n : SimplexCategoryᵒᵖ) :
    CoherentNerve.constSimplex (memberIncl X j) n = memberInclAt X j n := by
  rw [constSimplex_eq]
  refine HomSimplex.ext' rfl fun i l e e' => Subtype.ext (funext fun z => ?_)
  obtain rfl : j = l := Option.some_injective _ e'
  rfl

/-- The member is a retract at every level. -/
theorem compSimplex_memberInclAt_memberHomAt (n : SimplexCategoryᵒᵖ) :
    compSimplex (memberInclAt X j n) (memberHomAt X j n) = idSimplex (single (X.mem j)) n := by
  refine HomSimplex.ext' (funext fun i => ?_) fun i l e e' => Subtype.ext (funext fun z => ?_)
  · change (some j).bind (memberIndex X j) = some i
    rw [Option.bind_some, memberIndex_self]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  · obtain rfl : i = l := Subsingleton.elim (α := Fin 1) _ _
    change (compMap (memberInclAt X j n) (memberHomAt X j n) i i e).1 z = _
    rw [compMap_eq (memberInclAt X j n) (memberHomAt X j n) e
      (rfl : (memberInclAt X j n).index i = some j) ((memberIndex_self X j).trans
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _)))]
    rfl

/-- The member is a retract of the family. -/
theorem memberIncl_comp_memberHom : memberIncl X j ≫ memberHom X j = 𝟙 _ :=
  compSimplex_memberInclAt_memberHomAt X j _

variable {X}

/-- Equal simplices of morphisms have equal maps of members. -/
theorem map_congr {Y : SnglrFam} {n : SimplexCategoryᵒᵖ} {f g : HomSimplex X Y n} (h : f = g)
    {i : Fin X.card} {l : Fin Y.card} (e : f.index i = some l) (e' : g.index i = some l) :
    f.map i l e = g.map i l e' := by
  subst h
  rfl

/-- A simplex followed by the morphism to a member: its maps. -/
theorem map_comp_memberHomAt {W : SnglrFam} {n : SimplexCategoryᵒᵖ} (w : HomSimplex W X n)
    (i : Fin W.card) (l : Fin (single (X.mem j)).card) (hw : w.index i = some j)
    (e : (compSimplex w (memberHomAt X j n)).index i = some l)
    (z : (Fin n.unop.len → ℝ) × (W.mem i).space.carrier) :
    (compMap w (memberHomAt X j n) i l e).1 z = (w.map i j hw).1 z := by
  rw [compMap_eq w _ e hw ((memberIndex_self X j).trans
    (congrArg some (Subsingleton.elim (α := Fin 1) _ _)))]
  rfl

/-- The idempotent of a member is absorbed by a simplex of morphisms followed by the morphism to
a member, when only that member of the source goes to this member of the target. -/
theorem sComp_memberHom_absorb {y z : SnglrFam} {d : SimplexCategoryᵒᵖ}
    (w : (sHom y z).obj d) (jy : Fin y.card) (jz : Fin z.card)
    (hw : ∀ i, HomSimplex.index w i = some jz ↔ i = jy) :
    CoherentNerve.sComp (CoherentNerve.constSimplex (memberHom y jy ≫ memberIncl y jy) d)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom z jz) d)) =
      CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom z jz) d) := by
  rw [← CoherentNerve.sComp_constSimplex, constSimplex_memberHom, constSimplex_memberHom,
    constSimplex_memberIncl]
  change compSimplex (compSimplex (memberHomAt y jy d) (memberInclAt y jy d))
    (compSimplex (show HomSimplex y z d from w) (memberHomAt z jz d)) =
      compSimplex (show HomSimplex y z d from w) (memberHomAt z jz d)
  generalize hw' : (show HomSimplex y z d from w) = v
  replace hw : ∀ i, v.index i = some jz ↔ i = jy := hw' ▸ hw
  have hidx : ∀ i, i ≠ jy → (v.index i).bind (memberIndex z jz) = none := fun i hi => by
    rcases hk : v.index i with _ | k
    · rfl
    · exact memberIndex_of_ne z jz fun h => hi ((hw i).1 (hk.trans (congrArg some h)))
  refine HomSimplex.ext' (funext fun i => ?_) fun i l e e' => Subtype.ext (funext fun u => ?_)
  · change (((memberIndex y jy i).bind fun _ => some jy).bind fun k =>
      (v.index k).bind (memberIndex z jz)) = (v.index i).bind (memberIndex z jz)
    by_cases hi : i = jy
    · subst hi
      rw [memberIndex_self]
      rfl
    · rw [memberIndex_of_ne y jy hi, hidx i hi]
      rfl
  · obtain rfl : i = jy := by
      by_contra hi
      exact absurd ((hidx i hi).symm.trans e') (by simp)
    have hv : v.index i = some jz := (hw i).2 rfl
    have h1 : (compSimplex (memberHomAt y i d) (memberInclAt y i d)).index i = some i := by
      change (memberIndex y i i).bind (fun _ => some i) = some i
      rw [memberIndex_self]
      rfl
    change (compMap (compSimplex (memberHomAt y i d) (memberInclAt y i d))
      (compSimplex v (memberHomAt z jz d)) i l e).1 u =
        (compMap v (memberHomAt z jz d) i l e').1 u
    rw [compMap_eq (compSimplex (memberHomAt y i d) (memberInclAt y i d))
      (compSimplex v (memberHomAt z jz d)) e h1 e']
    change (compMap v (memberHomAt z jz d) i l e').1
      (u.1, (compMap (memberHomAt y i d) (memberInclAt y i d) i i h1).1 u) = _
    rw [compMap_eq (memberHomAt y i d) (memberInclAt y i d) h1 (memberIndex_self y i) rfl]
    rfl

/-- A simplex of morphisms is determined by its composites with the morphisms to the members
of the target. -/
theorem sHom_ext_memberHom {x y : SnglrFam} {d : SimplexCategoryᵒᵖ}
    (w w' : (sHom x y).obj d)
    (h : ∀ j : Fin y.card,
      CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom y j) d) =
        CoherentNerve.sComp w' (CoherentNerve.constSimplex (memberHom y j) d)) : w = w' := by
  have h' : ∀ j, compSimplex (show HomSimplex x y d from w) (memberHomAt y j d) =
      compSimplex (show HomSimplex x y d from w') (memberHomAt y j d) := fun j => by
    rw [← constSimplex_memberHom]
    exact h j
  have key : ∀ (a b : HomSimplex x y d), (∀ j, compSimplex a (memberHomAt y j d) =
      compSimplex b (memberHomAt y j d)) → ∀ i k, a.index i = some k → b.index i = some k := by
    intro a b hab i k hk
    have h1 : (b.index i).bind (memberIndex y k) = some (0 : Fin 1) := by
      refine (congrFun (congrArg HomSimplex.index (hab k)) i).symm.trans ?_
      change (a.index i).bind (memberIndex y k) = _
      rw [hk, Option.bind_some, memberIndex_self]
    obtain ⟨k', hb, hk'⟩ := Option.bind_eq_some_iff.1 h1
    rw [hb]
    exact (eq_of_memberIndex_eq_some y k hk')
  refine HomSimplex.ext' (funext fun i => ?_) fun i k e e' => Subtype.ext (funext fun u => ?_)
  · rcases hk : HomSimplex.index w i with _ | k
    · rcases hk' : HomSimplex.index w' i with _ | k'
      · rfl
      · exact absurd (hk.symm.trans (key _ _ (fun j => (h' j).symm) i k' hk')) (by simp)
    · exact (key _ _ h' i k hk).symm
  · have e₁ : (compSimplex (show HomSimplex x y d from w) (memberHomAt y k d)).index i =
        some (0 : Fin 1) := by
      change (HomSimplex.index w i).bind (memberIndex y k) = _
      rw [e, Option.bind_some, memberIndex_self]
    have e₂ : (compSimplex (show HomSimplex x y d from w') (memberHomAt y k d)).index i =
        some (0 : Fin 1) := (congrFun (congrArg HomSimplex.index (h' k)) i).symm.trans e₁
    exact (map_comp_memberHomAt k _ i (0 : Fin 1) e e₁ u).symm.trans
      ((congrFun (congrArg Subtype.val (map_congr (h' k) e₁ e₂)) u).trans
        (map_comp_memberHomAt k _ i (0 : Fin 1) e' e₂ u))

variable (X) in
/-- The morphism to a member is strictly coCartesian over pointed finite sets. -/
theorem isStrictlyCoCartesian_memberHom :
    CoherentNerve.IsStrictlyCoCartesian indexFunctor (memberHom X j) := by
  intro Z β d w hw
  rw [over_iff] at hw
  refine ⟨CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl X j) d) w, ⟨?_, ?_⟩, ?_⟩
  · rw [over_iff, constSimplex_memberIncl]
    funext i
    change (some j).bind (HomSimplex.index w) = β i
    rw [Option.bind_some, hw]
    change (memberIndex X j j).bind β = β i
    rw [memberIndex_self]
    exact congrArg β (Subsingleton.elim (α := Fin 1) (0 : Fin 1) i)
  · rw [constSimplex_memberIncl, constSimplex_memberHom]
    change compSimplex (memberHomAt X j d)
      (compSimplex (memberInclAt X j d) (show HomSimplex X Z d from w)) = _
    generalize hv : (show HomSimplex X Z d from w) = v
    have hvi : ∀ i, v.index i = (memberIndex X j i).bind β := fun i => hv ▸ congrFun hw i
    refine HomSimplex.ext' (funext fun i => ?_) fun i l e e' => Subtype.ext (funext fun u => ?_)
    · change (memberIndex X j i).bind (fun _ => (some j).bind v.index) = v.index i
      by_cases hi : i = j
      · subst hi
        rw [memberIndex_self]
        rfl
      · rw [hvi i, memberIndex_of_ne X j hi]
        rfl
    · obtain rfl : i = j := by
        by_contra hi
        rw [hvi i, memberIndex_of_ne X j hi] at e'
        exact Option.some_ne_none l e'.symm
      have h2 : (compSimplex (memberInclAt X i d) v).index (0 : Fin 1) = some l := e'
      change (compMap (memberHomAt X i d) (compSimplex (memberInclAt X i d) v) i l e).1 u = _
      rw [compMap_eq (memberHomAt X i d) (compSimplex (memberInclAt X i d) v) e
        (memberIndex_self X i) h2]
      change (compMap (memberInclAt X i d) v (0 : Fin 1) l h2).1 (u.1, u.2) = _
      rw [compMap_eq (memberInclAt X i d) v h2 (rfl : (memberInclAt X i d).index (0 : Fin 1) = some i) e']
      rfl
  · rintro y ⟨-, hy⟩
    rw [← hy, ← CoherentNerve.sComp_assoc, CoherentNerve.sComp_constSimplex,
      memberIncl_comp_memberHom, CoherentNerve.constSimplex_id, CoherentNerve.sId_comp]

/-- The family with given members. -/
abbrev ofFn {m : ℕ} (M : Fin m → SnglrInfty) : SnglrFam :=
  ⟨m, M⟩

/-- Simplices between one-member families over the identity assemble to a simplex between the
families over the identity. -/
theorem exists_sHom_of_members {m : ℕ} {d : SimplexCategoryᵒᵖ} (M N : Fin m → SnglrInfty)
    (W : ∀ i, (sHom (single (M i)) (single (N i))).obj d)
    (hW : ∀ i j, HomSimplex.index (W i) j = some j) :
    ∃ E : (sHom (ofFn M) (ofFn N)).obj d, (∀ i, HomSimplex.index E i = some i) ∧
      ∀ i, CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (ofFn M) i) d)
        (CoherentNerve.sComp E (CoherentNerve.constSimplex (memberHom (ofFn N) i) d)) = W i := by
  let E : HomSimplex (ofFn M) (ofFn N) d :=
    ⟨⟨fun i => some i, fun i l h => (Option.some_injective _ h) ▸
        HomSimplex.map (W i) (0 : Fin 1) (0 : Fin 1) (hW i (0 : Fin 1))⟩,
      fun i i' _ h h' hne => absurd (Option.some_injective _ (h.trans h'.symm)) hne⟩
  refine ⟨E, fun _ => rfl, fun i => ?_⟩
  rw [constSimplex_memberIncl, constSimplex_memberHom]
  change compSimplex (memberInclAt (ofFn M) i d) (compSimplex E (memberHomAt (ofFn N) i d)) = _
  refine HomSimplex.ext' (funext fun j => ?_) fun j l e e' => Subtype.ext (funext fun u => ?_)
  · change (some i).bind (fun k => (some k).bind (memberIndex (ofFn N) i)) = _
    rw [Option.bind_some, Option.bind_some, memberIndex_self, hW]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have h2 : (compSimplex E (memberHomAt (ofFn N) i d)).index i = some (0 : Fin 1) :=
      memberIndex_self (ofFn N) i
    change (compMap (memberInclAt (ofFn M) i d) (compSimplex E (memberHomAt (ofFn N) i d))
      (0 : Fin 1) (0 : Fin 1) e).1 u = _
    rw [compMap_eq (memberInclAt (ofFn M) i d) (compSimplex E (memberHomAt (ofFn N) i d)) e
      (rfl : (memberInclAt (ofFn M) i d).index (0 : Fin 1) = some i) h2]
    change (compMap E (memberHomAt (ofFn N) i d) i (0 : Fin 1) h2).1 (u.1, u.2) = _
    refine (map_comp_memberHomAt (X := ofFn N) i E i (0 : Fin 1) rfl h2 (u.1, u.2)).trans ?_
    rfl

end Topology.SnglrFam
