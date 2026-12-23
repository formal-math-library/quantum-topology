import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceCriterion
import Canon.Lemmas.Tangle.Higher.Colimit.SequenceCocone
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# Placing tuples of bordisms in the colimit of tangles

Tuples of framed bordisms embedded in `ℝ^r × ℝ^k` that are placed as tangles at the stage `k + r`,
naturally in the simplex and compatibly with stabilisation, give one map from the tuples to the
colimit; a moved family of the same shape shows that it is a right inverse up to homotopy of the
comparison with framed bordisms.

## Main definitions and results

* `HigherTangle.Bridge.IsBoundedTuple r p`: the tuples embedded in `ℝ^r × ℝ^k`.
* `HigherTangle.Bridge.exists_map_of_filtration`: gluing maps along an increasing filtration.
* `HigherTangle.Bridge.exists_placeMap`: the map and the homotopy.
-/

open CategoryTheory Limits Simplicial Opposite

namespace HigherTangle.Bridge

open HigherBord HigherCat

section Filtration

universe u

variable {S W : SSet.{u}} (B : ℕ → ∀ L, S.obj L → Prop)
  (hex : ∀ L x, ∃ r, B r L x) (hsucc : ∀ r L x, B r L x → B (r + 1) L x)
  (hmap : ∀ r {L L'} (f : L ⟶ L') x, B r L x → B r L' (S.map f x))

include hsucc

/-- The values on the members of a filtration that agree with the next ones agree. -/
theorem filtration_value_eq {L} {Y : Sort*} (P : ∀ r x, B r L x → Y)
    (hP : ∀ r x h, P (r + 1) x (hsucc r L x h) = P r x h) {r r' : ℕ} (x : S.obj L) (h : B r L x)
    (h' : B r' L x) : P r x h = P r' x h' := by
  have key : ∀ r r' : ℕ, r ≤ r' → ∀ (h : B r L x) (h' : B r' L x), P r x h = P r' x h' := by
    intro r r' hr h h'
    induction r', hr using Nat.le_induction with
    | base => rfl
    | succ r' hrr' ih =>
      have hm : B r' L x := by
        clear ih h'
        induction r', hrr' using Nat.le_induction with
        | base => exact h
        | succ r' _ ih => exact hsucc r' L x ih
      exact (ih hm).trans (hP r' x hm).symm
  exact (le_total r r').elim (fun e => key r r' e h h') fun e => (key r' r e h' h).symm

include hex hmap

/-- Maps on the members of a filtration, compatible with the inclusions and natural, are the
restrictions of one map. -/
theorem exists_map_of_filtration (P : ∀ r L x, B r L x → W.obj L)
    (hP : ∀ r L x h, P (r + 1) L x (hsucc r L x h) = P r L x h)
    (hn : ∀ r {L L'} (f : L ⟶ L') x h, W.map f (P r L x h) = P r L' (S.map f x) (hmap r f x h)) :
    ∃ g : S ⟶ W, ∀ r L x h, g.app L x = P r L x h := by
  refine ⟨{ app := fun L => TypeCat.ofHom fun x => P _ L x (hex L x).choose_spec,
            naturality := fun L L' f => ConcreteCategory.hom_ext _ _ fun x => ?_ },
    fun r L x h => filtration_value_eq B hsucc (fun r => P r L) (fun r => hP r L) x _ h⟩
  exact (filtration_value_eq B hsucc (fun r => P r L') (fun r => hP r L') _ _
    (hmap _ f x (hex L x).choose_spec)).trans (hn _ f x _).symm

/-- Natural families on the members of a filtration from one map to another give equal homotopy
classes. -/
theorem mk_eq_of_filtration {u v : S ⟶ W}
    (H : ∀ r L x, B r L x → (Fin (L.unop.len + 1) → ℝ) → W.obj L)
    (hH : ∀ r L x h c, H (r + 1) L x (hsucc r L x h) c = H r L x h c)
    (hn : ∀ r {L L'} (f : L ⟶ L') x h c,
      W.map f (H r L x h c) = H r L' (S.map f x) (hmap r f x h) (c ∘ f.unop.toOrderHom))
    (h₀ : ∀ r L x h, H r L x h (fun _ => 0) = u.app L x)
    (h₁ : ∀ r L x h, H r L x h (fun _ => 1) = v.app L x) :
    HomotopyClass.mk u = HomotopyClass.mk v := by
  let H' : ∀ L, S.obj L → (Fin (L.unop.len + 1) → ℝ) → W.obj L :=
    fun L x c => H _ L x (hex L x).choose_spec c
  have hn' : ∀ {L L'} (f : L ⟶ L') (x : S.obj L) (c : Fin (L.unop.len + 1) → ℝ),
      W.map f (H' L x c) = H' L' (S.map f x) (c ∘ f.unop.toOrderHom) := fun f x c =>
    (hn _ f x _ c).trans (congrFun (filtration_value_eq B hsucc (fun r => H r _)
      (fun r x h => funext (hH r _ x h)) _ (hmap _ f x (hex _ x).choose_spec)
        (hex _ (S.map f x)).choose_spec) (c ∘ f.unop.toOrderHom))
  exact HomotopyClass.mk_eq_of_homotopy
    { h := cylinderMap H' hn'
      h₀ := ι₀_cylinderMap _ _ (fun L x => h₀ _ L x _)
      h₁ := ι₁_cylinderMap _ _ (fun L x => h₁ _ L x _)
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

end Filtration

section Tuples

variable {k n l l' : ℕ} {a : Fin k → ℕ}

/-- A tuple of framed bordisms embedded in `ℝ^r × ℝ^k`. -/
def IsBoundedTuple (r : ℕ)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k n a l) : Prop :=
  ∀ β, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) r k k a l,
    σ.I = p.1.1 ∧ σ.graphInf = p.1.2 β

variable {r : ℕ} {p : StableStrTuple (EuclideanSpace ℝ (Fin k))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k n a l}

/-- The bound can be increased. -/
theorem IsBoundedTuple.succ (h : IsBoundedTuple r p) : IsBoundedTuple (r + 1) p := fun β => by
  obtain ⟨σ, hI, hG⟩ := h β
  obtain ⟨τ, hI', hG'⟩ := σ.exists_graphInf_eq (Nat.le_succ r)
  exact ⟨τ, hI'.trans hI, hG'.trans hG⟩

/-- The bound is kept by the spatial maps. -/
theorem IsBoundedTuple.spatial (h : IsBoundedTuple r p) (f : Fin (l' + 1) → Fin (l + 1)) :
    IsBoundedTuple r (p.spatial f) := fun β => by
  obtain ⟨σ, hI, hG⟩ := h β
  refine ⟨σ.spatial f, ?_, ?_⟩
  · change (fun i => (σ.I i).spatial f) = _
    rw [hI]
    rfl
  · rw [σ.graphInf_spatial f, hG]
    rfl

end Tuples

section Levels

variable {m k : ℕ} (K₀ : Fin (m + k) → SimplexCategory)

/-- The multi-index of the stage `j`. -/
abbrev stageIndex (j : ℕ) : Fin (m + j + k) → SimplexCategory :=
  (insertIndexIter m k j).obj K₀

/-- The index of the tuples does not depend on the stage. -/
theorem deloopIndex_insertIndexIter : ∀ j,
    (deloopIndex (m + j) k).obj (op (stageIndex K₀ j)) = (deloopIndex m k).obj (op K₀)
  | 0 => rfl
  | j + 1 =>
    (Functor.congr_obj (insertIndex_comp_deloopIndex (m + j) k) (op (stageIndex K₀ j))).trans
      (deloopIndex_insertIndexIter j)

/-- The tuples at the level of the stage `j`. -/
noncomputable abbrev stageTuples (j : ℕ) : SSet.{0} :=
  (underlyingEm (m + j) (PBordFrGamma k k)).obj (op (stageIndex K₀ j))

/-- The tuples at the stage `i` read at the stage `j`. -/
noncomputable def stageTransport (i j : ℕ) : stageTuples K₀ i ⟶ stageTuples K₀ j :=
  (Functor.uncurry.obj (PBordFrGamma k k)).map (eqToHom
    ((deloopIndex_insertIndexIter K₀ i).trans (deloopIndex_insertIndexIter K₀ j).symm))

/-- The tuples of the level read at the stage `j`. -/
noncomputable def toStageTuples (j : ℕ) :
    (tangSequenceCocone m k).pt.obj ((1 : Fin 2), op K₀) ⟶ stageTuples K₀ j :=
  (Functor.uncurry.obj (PBordFrGamma k k)).map (eqToHom (deloopIndex_insertIndexIter K₀ j).symm)

/-- The transports compose. -/
theorem toStageTuples_transport (i j : ℕ) :
    toStageTuples K₀ i ≫ stageTransport K₀ i j = toStageTuples K₀ j := by
  rw [toStageTuples, toStageTuples, stageTransport]
  exact ((Functor.uncurry.obj (PBordFrGamma k k)).map_comp _ _).symm.trans
    (congrArg _ (eqToHom_trans _ _))

/-- The cocone at a stage is the map to framed bordisms, read at the level. -/
theorem tangSequenceCocone_app_toStageTuples (j : ℕ) :
    ((tangSequenceCocone m k).ι.app j).app ((1 : Fin 2), op K₀) ≫ toStageTuples K₀ j =
      (Tang.toBord (m + j) k).app (op (stageIndex K₀ j)) := by
  erw [tangSequenceCocone_app, toStageTuples, eqToHom_map, Category.assoc, eqToHom_trans]
  refine Eq.trans ?_ (Category.comp_id _)
  exact congrArg₂ (· ≫ ·) (Tang.toBordPointed_app (m + j) k (op (stageIndex K₀ j))).2 rfl

/-- Boundedness does not see the transports. -/
theorem isBoundedTuple_map_eqToHom {X Y : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ} (h : X = Y)
    {L : SimplexCategoryᵒᵖ} {r : ℕ}
    (p : ((Functor.uncurry.obj (PBordFrGamma k k)).obj X).obj L) (hp : IsBoundedTuple r p) :
    IsBoundedTuple r (((Functor.uncurry.obj (PBordFrGamma k k)).map (eqToHom h)).app L p) := by
  subst h
  rwa [eqToHom_refl, CategoryTheory.Functor.map_id]

/-- **Right inverse from a placing and a move.**  Tangles placed at the stage `k + r` for the
tuples bounded by `r`, compatibly, give a map to the colimit; a compatible natural move from such a
tuple to the bordisms of its tangle shows that the comparison after this map is homotopic to the
identity. -/
theorem exists_placeMap {c : Cocone (tangSequence m k)} (hc : IsColimit c)
    (place : ∀ r L (p : (stageTuples K₀ (k + r)).obj L), IsBoundedTuple r p →
      ((Tang 0 (m + (k + r)) k).obj (op (stageIndex K₀ (k + r)))).obj L)
    (place_succ : ∀ r L p (h : IsBoundedTuple r p),
      ((Tang.stabilisationDelooped (m + (k + r)) k).app (op (stageIndex K₀ (k + r)))).app L
          (place r L p h) =
        place (r + 1) L ((stageTransport K₀ (k + r) (k + (r + 1))).app L p)
          (isBoundedTuple_map_eqToHom _ p h.succ))
    (place_map : ∀ r {L L'} (f : L ⟶ L') p (h : IsBoundedTuple r p),
      ((Tang 0 (m + (k + r)) k).obj (op (stageIndex K₀ (k + r)))).map f (place r L p h) =
        place r L' ((stageTuples K₀ (k + r)).map f p) (h.spatial f.unop.toOrderHom))
    (move : ∀ r L (p : (stageTuples K₀ (k + r)).obj L), IsBoundedTuple r p →
      (Fin (L.unop.len + 1) → ℝ) → (stageTuples K₀ (k + r)).obj L)
    (move_succ : ∀ r L p (h : IsBoundedTuple r p) t,
      (stageTransport K₀ (k + r) (k + (r + 1))).app L (move r L p h t) =
        move (r + 1) L ((stageTransport K₀ (k + r) (k + (r + 1))).app L p)
          (isBoundedTuple_map_eqToHom _ p h.succ) t)
    (move_map : ∀ r {L L'} (f : L ⟶ L') p (h : IsBoundedTuple r p) t,
      (stageTuples K₀ (k + r)).map f (move r L p h t) =
        move r L' ((stageTuples K₀ (k + r)).map f p) (h.spatial f.unop.toOrderHom)
          (t ∘ f.unop.toOrderHom))
    (move_zero : ∀ r L p (h : IsBoundedTuple r p), move r L p h (fun _ => 0) = p)
    (move_one : ∀ r L p (h : IsBoundedTuple r p), move r L p h (fun _ => 1) =
      ((Tang.toBord (m + (k + r)) k).app (op (stageIndex K₀ (k + r)))).app L (place r L p h)) :
    ∃ g : (tangSequenceCocone m k).pt.obj ((1 : Fin 2), op K₀) ⟶ c.pt.obj ((1 : Fin 2), op K₀),
      HomotopyClass.mk (g ≫ (hc.desc (tangSequenceCocone m k)).app ((1 : Fin 2), op K₀)) =
          HomotopyClass.mk (𝟙 _) ∧
        ∀ r L x (h : IsBoundedTuple r ((toStageTuples K₀ (k + r)).app L x)),
          g.app L x = ((c.ι.app (k + r)).app ((1 : Fin 2), op K₀)).app L
            (place r L ((toStageTuples K₀ (k + r)).app L x) h) := by
  let S := (tangSequenceCocone m k).pt.obj ((1 : Fin 2), op K₀)
  let B : ℕ → ∀ L, S.obj L → Prop :=
    fun r L x => IsBoundedTuple r ((toStageTuples K₀ (k + r)).app L x)
  have htr : ∀ i j L (x : S.obj L),
      (stageTransport K₀ i j).app L ((toStageTuples K₀ i).app L x) =
        (toStageTuples K₀ j).app L x := fun i j L x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (toStageTuples_transport K₀ i j) L) x
  have hex : ∀ L x, ∃ r, B r L x := fun L x => by
    obtain ⟨r, hr⟩ := x.2.1
    exact ⟨r, isBoundedTuple_map_eqToHom _ x hr⟩
  have hsucc : ∀ r L x, B r L x → B (r + 1) L x := fun r L x h => by
    have e := isBoundedTuple_map_eqToHom
      ((deloopIndex_insertIndexIter K₀ (k + r)).trans
        (deloopIndex_insertIndexIter K₀ (k + (r + 1))).symm) _ h.succ
    exact (congrArg (IsBoundedTuple (r + 1)) (htr (k + r) (k + (r + 1)) L x)).mp e
  have hmap : ∀ r {L L'} (f : L ⟶ L') x, B r L x → B r L' (S.map f x) := fun r L L' f x h => by
    have e := NatTrans.naturality_apply (toStageTuples K₀ (k + r)) f x
    exact (congrArg (IsBoundedTuple r) e).mpr (h.spatial f.unop.toOrderHom)
  -- the map
  have hw : ∀ j L y, ((c.ι.app (j + 1)).app ((1 : Fin 2), op K₀)).app L
      (((Tang.stabilisationDelooped (m + j) k).app (op (stageIndex K₀ j))).app L y) =
        ((c.ι.app j).app ((1 : Fin 2), op K₀)).app L y := fun j L y => by
    have h := congr_app (c.w (homOfLE (Nat.le_succ j))) ((1 : Fin 2), op K₀)
    simp only [tangSequence, Functor.ofSequence_map_homOfLE_succ] at h
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h L) y)
    exact congrArg (((c.ι.app (j + 1)).app ((1 : Fin 2), op K₀)).app L) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Tang.stabilisationPointed_app (m + j) k
        (op (stageIndex K₀ j))).2.symm L) y)
  have congrP : ∀ r L {p q} (e : p = q) hp hq, place r L p hp = place r L q hq := by
    rintro r L p _ rfl hp hq
    rfl
  have congrM : ∀ r L {p q} (e : p = q) hp hq t, move r L p hp t = move r L q hq t := by
    rintro r L p _ rfl hp hq t
    rfl
  obtain ⟨g, hg⟩ := exists_map_of_filtration (W := c.pt.obj ((1 : Fin 2), op K₀)) B hex hsucc hmap
    (fun r L x h => ((c.ι.app (k + r)).app ((1 : Fin 2), op K₀)).app L (place r L _ h))
    (fun r L x h => by
      refine Eq.trans ?_ (hw (k + r) L _)
      refine congrArg (((c.ι.app (k + r + 1)).app ((1 : Fin 2), op K₀)).app L) ?_
      exact (congrP _ L (htr (k + r) (k + (r + 1)) L x).symm _ _).trans
        (place_succ r L _ h).symm)
    fun r L L' f x h => by
      refine (NatTrans.naturality_apply ((c.ι.app (k + r)).app ((1 : Fin 2), op K₀)) f _).symm.trans
        (congrArg (((c.ι.app (k + r)).app ((1 : Fin 2), op K₀)).app L') ?_)
      exact (place_map r f _ h).trans
        (congrP r L' (NatTrans.naturality_apply (toStageTuples K₀ (k + r)) f x).symm _ _)
  refine ⟨g, Eq.symm ?_, hg⟩
  -- the homotopy
  have : ∀ j, IsIso (toStageTuples K₀ j) := fun j =>
    ((Functor.uncurry.obj (PBordFrGamma k k)).mapIso
      (eqToIso (deloopIndex_insertIndexIter K₀ j).symm)).isIso_hom
  refine mk_eq_of_filtration B hex hsucc hmap
    (fun r L x h t => (inv (toStageTuples K₀ (k + r))).app L (move r L _ h t)) ?_ ?_ ?_ ?_
  · intro r L x h t
    have e : stageTransport K₀ (k + r) (k + (r + 1)) ≫ inv (toStageTuples K₀ (k + (r + 1))) =
        inv (toStageTuples K₀ (k + r)) := by
      rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp, toStageTuples_transport]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app e L) _)
    exact congrArg ((inv (toStageTuples K₀ (k + (r + 1)))).app L)
      ((congrM _ L (htr (k + r) (k + (r + 1)) L x).symm _ _ t).trans (move_succ r L _ h t).symm)
  · intro r L L' f x h t
    refine (NatTrans.naturality_apply (inv (toStageTuples K₀ (k + r))) f _).symm.trans
      (congrArg ((inv (toStageTuples K₀ (k + r))).app L') ?_)
    exact (move_map r f _ h t).trans
      (congrM r L' (NatTrans.naturality_apply (toStageTuples K₀ (k + r)) f x).symm _ _ _)
  · intro r L x h
    refine (congrArg _ (move_zero r L _ h)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.hom_inv_id (toStageTuples K₀ (k + r))) L) x
  · intro r L x h
    have e : (Tang.toBord (m + (k + r)) k).app (op (stageIndex K₀ (k + r))) ≫
        inv (toStageTuples K₀ (k + r)) =
          (c.ι.app (k + r) ≫ hc.desc (tangSequenceCocone m k)).app ((1 : Fin 2), op K₀) := by
      rw [hc.fac]
      exact (IsIso.comp_inv_eq _).2 (tangSequenceCocone_app_toStageTuples K₀ (k + r)).symm
    refine (congrArg _ (move_one r L _ h)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app e L) _).trans ?_
    exact congrArg (((hc.desc (tangSequenceCocone m k)).app ((1 : Fin 2), op K₀)).app L)
      (hg r L x h).symm

end Levels

end HigherTangle.Bridge
