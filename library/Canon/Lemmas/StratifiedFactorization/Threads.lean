/-
The members over a simplex of families as cones of threads.
-/
import Canon.Lemmas.StratifiedFactorization.EdgeCone
import Canon.Lemmas.StratifiedFactorization.MembersExtension

/-!
# Threads of members over a simplex of families

A thread of a simplex of families is a choice of a member at each of its vertices after the
first, carried to each other by the index maps.  The members sent to it at the first vertex form,
with it, a set below a chain.  Every marked member over the simplex that meets all vertices after
the first lies in exactly one of these, in exactly one way.

## Main definitions and results

* `BManifold.Thread s` and `BManifold.threadMap s t`.
* `BManifold.exists_threadMap_eq`, `BManifold.threadMap_injective`.
* `BManifold.bottom_threadMember`: the bottom of a thread is the cone of the first edge.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SimplicialCategory
  SSet Topology InfinityCat CoherentNerve

noncomputable section

namespace BManifold

open SetBelowChain

variable {m : ℕ} (s : snglrTensorNerve _⦋m + 1⦌)

/-- The vertices `0` and `1`. -/
def firstTwo (m : ℕ) : ⦋1⦌ ⟶ ⦋m + 1⦌ :=
  SimplexCategory.Hom.mk ⟨![0, (0 : Fin (m + 1)).succ],
    Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact Fin.zero_le _⟩

/-- The first edge. -/
def firstEdge : snglrTensorNerve _⦋1⦌ :=
  snglrTensorNerve.map (firstTwo m).op s

/-- The index map between two vertices. -/
def vertexIndex (a b : Fin (m + 1 + 1)) (h : a ≤ b) :
    Fin (s.obj ⟨⟨a⟩⟩).card → Option (Fin (s.obj ⟨⟨b⟩⟩).card) :=
  SnglrFam.indexBetween s ⟨a⟩ ⟨b⟩ h

/-- The morphism of the first edge has the index map between the first two vertices. -/
theorem index_edgeHom_firstEdge :
    SnglrFam.HomSimplex.index (edgeHom (firstEdge s)) =
      vertexIndex s 0 (0 : Fin (m + 1)).succ (Fin.zero_le _) := by
  have hab : (⟨0⟩ : ULift.{0} (Fin 2)) ≤ ⟨1⟩ := Fin.zero_le (1 : Fin 2)
  refine Eq.trans ?_ (SnglrFam.indexBetween_comap s (firstTwo m).toOrderHom.uliftMap hab)
  refine Eq.trans ?_ (SnglrFam.index_app_eq_indexBetween (firstEdge s) hab _
    (homEquiv' _ _ (edgePath _ _ hab)))
  have e : ∀ (X Y : SnglrFam) (x : (sHom X Y).obj (op ⦋0⦌)),
      SnglrFam.HomSimplex.index ((homEquiv' X Y).symm x) = SnglrFam.HomSimplex.index x :=
    fun X Y x => congrArg SnglrFam.HomSimplex.index
      ((SSet.unitHomEquiv (sHom X Y)).apply_symm_apply x)
  refine Eq.trans ?_ (e _ _ _)
  exact congrArg SnglrFam.HomSimplex.index (underlying_map (firstEdge s) (edgePath _ _ hab))

/-- A thread: members of the vertices after the first, carried to each other. -/
def Thread : Type :=
  {c : ∀ l : Fin (m + 1), Fin (s.obj ⟨⟨l.succ⟩⟩).card //
    ∀ (l l' : Fin (m + 1)) (h : l ≤ l'),
      vertexIndex s l.succ l'.succ (Fin.succ_le_succ_iff.2 h) (c l) = some (c l')}

variable {s}

/-- The members of the first vertex sent into a thread. -/
abbrev ThreadSource (t : Thread s) : Type 1 :=
  ConeSource (firstEdge s) (t.1 0)

variable {t : Thread s}

instance : Finite (ThreadSource t) :=
  inferInstanceAs (Finite (ULift _))

/-- The vertex of a member of a thread. -/
def threadLevel (p : SetBelowChain (ThreadSource t) m) : Fin (m + 1 + 1) :=
  match p with
  | Sum.inl _ => 0
  | Sum.inr l => l.down.succ

/-- A member of a thread as a member. -/
def threadItem (p : SetBelowChain (ThreadSource t) m) :
    Fin (s.obj ⟨⟨threadLevel p⟩⟩).card :=
  match p with
  | Sum.inl i => i.down.1
  | Sum.inr l => t.1 l.down

theorem monotone_threadLevel :
    Monotone (threadLevel : SetBelowChain (ThreadSource t) m → _) :=
  fun p q h => match p, q, h with
  | Sum.inl _, Sum.inl _, _ => le_refl (0 : Fin (m + 1 + 1))
  | Sum.inl _, Sum.inr _, _ => Fin.zero_le _
  | Sum.inr _, Sum.inl _, h => h.elim
  | Sum.inr _, Sum.inr _, h => Fin.succ_le_succ_iff.2 h

theorem vertexIndex_self (a : Fin (m + 1 + 1)) (h : a ≤ a) (i : Fin (s.obj ⟨⟨a⟩⟩).card) :
    vertexIndex s a a h i = some i :=
  SnglrFam.indexBetween_self s ⟨a⟩ h i

theorem vertexIndex_trans {a b c : Fin (m + 1 + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (i : Fin (s.obj ⟨⟨a⟩⟩).card) :
    vertexIndex s a c (hab.trans hbc) i =
      (vertexIndex s a b hab i).bind (vertexIndex s b c hbc) :=
  SnglrFam.indexBetween_trans s (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) hab hbc i

/-- The members of a thread are carried to each other. -/
theorem vertexIndex_threadItem {p q : SetBelowChain (ThreadSource t) m} (h : p ≤ q) :
    vertexIndex s (threadLevel p) (threadLevel q) (monotone_threadLevel h) (threadItem p) =
      some (threadItem q) :=
  match p, q, h with
  | Sum.inl i, Sum.inl i', h => by
    obtain rfl : i = i' := h
    exact vertexIndex_self _ _ _
  | Sum.inl i, Sum.inr l, _ => by
    refine (vertexIndex_trans (Fin.zero_le (0 : Fin (m + 1)).succ)
      (Fin.succ_le_succ_iff.2 (Fin.zero_le l.down)) i.down.1).trans ?_
    rw [show vertexIndex s 0 (0 : Fin (m + 1)).succ (Fin.zero_le _) i.down.1 = some (t.1 0) from
      (congrFun (index_edgeHom_firstEdge s).symm i.down.1).trans i.down.2]
    exact t.2 0 l.down (Fin.zero_le _)
  | Sum.inr _, Sum.inl _, h => h.elim
  | Sum.inr l, Sum.inr l', h => t.2 l.down l'.down h

variable (s) in
/-- The map to families of the simplex. -/
abbrev simplexMap' : (Δ[m + 1] : SSet.{1}) ⟶ snglrTensorNerve :=
  SSet.yonedaEquiv.symm s

variable (s) in
/-- The marked members over the simplex. -/
abbrev threadSpace : ((Δ[m + 1] : SSet.{1}) ⊗ snglrMarkedNerve).Subcomplex :=
  markedOver snglrMarkedNerve.forget (simplexMap' s)

variable {d d' : SimplexCategoryᵒᵖ}

/-- The vertices under a simplex of a thread. -/
def levels (x : (nerve (SetBelowChain (ThreadSource t) m)).obj d) :
    d.unop ⟶ ⦋m + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun a => threadLevel (x.obj a),
    fun _ _ h => monotone_threadLevel (leOfHom (x.map (homOfLE h)))⟩

theorem isCompatible_threadItem (x : (nerve (SetBelowChain (ThreadSource t) m)).obj d) :
    SnglrFamPt.IsCompatible (snglrTensorNerve.map (levels x).op s)
      fun a => threadItem (x.obj a.down) := by
  intro a b h
  have e : SnglrFam.indexBetween (snglrTensorNerve.map (levels x).op s) a b h =
      vertexIndex s (threadLevel (x.obj a.down)) (threadLevel (x.obj b.down))
        (monotone_threadLevel (leOfHom (x.map (homOfLE h)))) :=
    SnglrFam.indexBetween_comap s (levels x).toOrderHom.uliftMap h
  exact (congrFun e _).trans (vertexIndex_threadItem (p := x.obj a.down) (q := x.obj b.down)
    (leOfHom (x.map (homOfLE h))))

/-- The marked member of a simplex of a thread. -/
def threadPoint (x : (nerve (SetBelowChain (ThreadSource t) m)).obj d) :
    (threadSpace s : SSet.{1}).obj d :=
  ⟨(SSet.stdSimplex.objEquiv.symm (levels x),
    SnglrFamPt.mark _ (isCompatible_threadItem x)), rfl⟩

/-- Marked members over the simplex are equal when their vertices and members agree. -/
theorem threadSpace_ext {w w' : (threadSpace s : SSet.{1}).obj d} (h : w.1.1 = w'.1.1)
    (h' : ∀ a, (w.1.2.obj ⟨a⟩).idx.1 = (w'.1.2.obj ⟨a⟩).idx.1) : w = w' := by
  refine Subtype.ext (Prod.ext h (SnglrFamPt.eq_of_forget_eq ?_ h'))
  exact w.2.trans ((congrArg (fun θ => (simplexMap' s).app d θ) h).trans w'.2.symm)

variable (s t) in
/-- A thread as marked members over the simplex. -/
def threadMap : nerve (SetBelowChain (ThreadSource t) m) ⟶ (threadSpace s : SSet.{1}) where
  app d := ↾fun x => threadPoint x
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine threadSpace_ext ?_ fun a => rfl
    exact SSet.stdSimplex.objEquiv.injective rfl

variable (s t) in
/-- The members of a thread. -/
def threadMember : nerve (SetBelowChain (ThreadSource t) m) ⟶ snglrNerve :=
  threadMap s t ≫ Subcomplex.ι _ ≫ snd _ _ ≫ snglrMarkedNerve.member

/-- The bottom of a thread is the cone of the first edge. -/
theorem bottom_threadMember :
    mapNerve bottom monotone_bottom ≫ threadMember s t =
      coneMap (edgeCone (firstEdge s) (t.1 0)) := by
  apply NatTrans.ext
  funext d
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine member_mark_edgeCone x _ ?_ fun a => ?_
  · change snglrTensorNerve.map (levels _).op s = _
    refine Eq.trans ?_ (Functor.map_comp_apply snglrTensorNerve (firstTwo m).op _ s)
    rw [← op_comp]
    refine congrArg (fun g : d.unop ⟶ ⦋m + 1⦌ => snglrTensorNerve.map g.op s) ?_
    ext a : 3
    change threadLevel (bottom (x.obj a)) = ![0, (0 : Fin (m + 1)).succ] (coneEnd (x.obj a))
    cases x.obj a <;> rfl
  · change (threadItem (bottom (x.obj a))).1 = (coneObj _ _ (x.obj a)).idx.1
    cases x.obj a <;> rfl

variable (w : (threadSpace s : SSet.{1}).obj d)

/-- The vertex of the simplex under a vertex of a marked member. -/
def pointLevel (a : Fin (d.unop.len + 1)) : Fin (m + 1 + 1) :=
  (SSet.stdSimplex.objEquiv w.1.1).toOrderHom a

theorem monotone_pointLevel : Monotone (pointLevel w) :=
  (SSet.stdSimplex.objEquiv w.1.1).toOrderHom.monotone

theorem card_point (a : Fin (d.unop.len + 1)) :
    (w.1.2.obj ⟨⟨a⟩⟩).fam.card = (s.obj ⟨⟨pointLevel w a⟩⟩).card :=
  congrArg (fun G : EnrichedFunctor SSet.{0}
    (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1)))) SnglrFam => (G.obj ⟨⟨a⟩⟩).card) w.2

/-- A vertex of a marked member as a member. -/
def pointItem (a : Fin (d.unop.len + 1)) : Fin (s.obj ⟨⟨pointLevel w a⟩⟩).card :=
  Fin.cast (card_point w a) (w.1.2.obj ⟨⟨a⟩⟩).idx

theorem vertexIndex_pointItem {a b : Fin (d.unop.len + 1)} (h : a ≤ b) :
    vertexIndex s (pointLevel w a) (pointLevel w b) (monotone_pointLevel w h) (pointItem w a) =
      some (pointItem w b) := by
  have key : ∀ (σ : EnrichedFunctor SSet.{0}
      (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1)))) SnglrFam)
      (e : w.1.2.comp SSet SnglrFamPt.forget = σ),
      SnglrFam.indexBetween σ ⟨a⟩ ⟨b⟩ h
        (Fin.cast (congrArg (fun G : EnrichedFunctor SSet.{0}
    (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1)))) SnglrFam => (G.obj ⟨⟨a⟩⟩).card) e)
          (w.1.2.obj ⟨⟨a⟩⟩).idx) =
        some (Fin.cast
          (congrArg (fun G : EnrichedFunctor SSet.{0}
            (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1)))) SnglrFam => (G.obj ⟨⟨b⟩⟩).card) e)
          (w.1.2.obj ⟨⟨b⟩⟩).idx) := by
    rintro _ rfl
    exact SnglrFamPt.isCompatible_idx w.1.2 ⟨a⟩ ⟨b⟩ h
  refine Eq.trans ?_ (key _ w.2)
  exact (congrFun (SnglrFam.indexBetween_comap s
    (SSet.stdSimplex.objEquiv w.1.1).toOrderHom.uliftMap (a := ⟨a⟩) (b := ⟨b⟩) h) _).symm

theorem vertexIndex_of_eq {a b : Fin (d.unop.len + 1)} (hab : a ≤ b) {L L' : Fin (m + 1 + 1)}
    (e : pointLevel w a = L) (e' : pointLevel w b = L') (hLL : L ≤ L')
    (i : Fin (s.obj ⟨⟨L⟩⟩).card) (i' : Fin (s.obj ⟨⟨L'⟩⟩).card)
    (hi : i.1 = (pointItem w a).1) (hi' : i'.1 = (pointItem w b).1) :
    vertexIndex s L L' hLL i = some i' := by
  subst e e'
  obtain rfl := Fin.ext hi
  obtain rfl := Fin.ext hi'
  exact vertexIndex_pointItem w hab

/-- Vertices of a marked member over one vertex carry the same member. -/
theorem pointItem_val_eq {a b : Fin (d.unop.len + 1)} (h : pointLevel w a = pointLevel w b) :
    (pointItem w a).1 = (pointItem w b).1 := by
  wlog hab : a ≤ b generalizing a b with H
  · exact (H h.symm (le_of_not_ge hab)).symm
  have h' := vertexIndex_of_eq w hab rfl h.symm le_rfl (pointItem w a)
    (Fin.cast (by rw [h]) (pointItem w b)) rfl rfl
  rw [vertexIndex_self] at h'
  exact congrArg Fin.val (Option.some_injective _ h')

/-- A marked member meeting all vertices after the first lies in a thread. -/
theorem exists_threadMap_eq
    (h : w.1.1 ∉ (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{1}).Subcomplex).obj d) :
    ∃ (t : Thread s) (x : (nerve (SetBelowChain (ThreadSource t) m)).obj d),
      (threadMap s t).app d x = w := by
  have hsurj : ∀ l : Fin (m + 1), ∃ a, pointLevel w a = l.succ := by
    intro l
    by_contra hl
    refine h ?_
    obtain ⟨⟨d⟩⟩ := d
    exact (mem_horn_iff_notMem_range _ _).2 ⟨l.succ, Fin.succ_ne_zero l, fun ⟨a, ha⟩ => hl ⟨a, ha⟩⟩
  choose at_ hat using hsurj
  let c : ∀ l : Fin (m + 1), Fin (s.obj ⟨⟨l.succ⟩⟩).card :=
    fun l => Fin.cast (by rw [hat l]) (pointItem w (at_ l))
  let t : Thread s := ⟨c, fun l l' hll => by
    rcases eq_or_lt_of_le hll with rfl | hlt
    · exact vertexIndex_self _ _ _
    · refine vertexIndex_of_eq w (a := at_ l) (b := at_ l') ?_ (hat l) (hat l') _ _ _ rfl rfl
      by_contra hba
      have h₁ := monotone_pointLevel w (le_of_not_ge hba)
      rw [hat, hat, Fin.succ_le_succ_iff] at h₁
      exact absurd h₁ (not_le.2 hlt)⟩
  have hsrc : ∀ a, pointLevel w a = 0 →
      ∀ (i : Fin (s.obj ⟨⟨0⟩⟩).card), i.1 = (pointItem w a).1 →
        SnglrFam.HomSimplex.index (edgeHom (firstEdge s)) i = some (c 0) := by
    intro a ha i hi
    refine (congrFun (index_edgeHom_firstEdge s) i).trans ?_
    refine vertexIndex_of_eq w (a := a) (b := at_ 0) ?_ ha (hat 0) _ _ _ hi rfl
    by_contra hba
    have h₁ := monotone_pointLevel w (le_of_not_ge hba)
    rw [hat, ha] at h₁
    exact absurd h₁ (not_le.2 (Fin.succ_pos _))
  let p : Fin (d.unop.len + 1) → SetBelowChain (ThreadSource t) m := fun a =>
    if ha : pointLevel w a = 0 then
      src ⟨⟨Fin.cast (by rw [ha]; rfl) (pointItem w a), hsrc a ha _ rfl⟩⟩
    else level ((pointLevel w a).pred ha)
  have hp : Monotone p := by
    intro a b hab
    have hl := monotone_pointLevel w hab
    dsimp only [p]
    by_cases ha : pointLevel w a = 0
    · rw [dif_pos ha]
      by_cases hb : pointLevel w b = 0
      · rw [dif_pos hb]
        refine (congrArg src (ULift.ext _ _ (Subtype.ext (Fin.ext ?_)))).le
        exact pointItem_val_eq w (ha.trans hb.symm)
      · rw [dif_neg hb]
        exact src_le_level _ _
    · have hb : pointLevel w b ≠ 0 := fun e => ha (le_antisymm (hl.trans e.le) (Fin.zero_le _))
      rw [dif_neg ha, dif_neg hb]
      exact level_le_level (Fin.pred_le_pred_iff.2 hl)
  have hlev : ∀ a, threadLevel (p a) = pointLevel w a ∧
      (threadItem (p a)).1 = (pointItem w a).1 := by
    intro a
    suffices ∀ q, q = p a → threadLevel q = pointLevel w a ∧
        (threadItem q).1 = (pointItem w a).1 from this _ rfl
    intro q hq
    dsimp only [p] at hq
    by_cases ha : pointLevel w a = 0
    · rw [dif_pos ha] at hq
      subst hq
      exact ⟨ha.symm, rfl⟩
    · rw [dif_neg ha] at hq
      subst hq
      exact ⟨Fin.succ_pred _ ha, pointItem_val_eq w ((hat _).trans (Fin.succ_pred _ ha))⟩
  refine ⟨t, hp.functor, threadSpace_ext ?_ fun a => (hlev a.down).2⟩
  refine SSet.stdSimplex.objEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
  ext a : 3
  exact (hlev a).1

/-- A marked member meeting all vertices after the first lies in one thread in one way. -/
theorem threadMap_injective
    (h : w.1.1 ∉ (Λ[m + 1, 0] : (Δ[m + 1] : SSet.{1}).Subcomplex).obj d) {t' : Thread s}
    (x : (nerve (SetBelowChain (ThreadSource t) m)).obj d)
    (x' : (nerve (SetBelowChain (ThreadSource t') m)).obj d)
    (hx : (threadMap s t).app d x = w) (hx' : (threadMap s t').app d x' = w) :
    ∃ e : t = t', e ▸ x = x' := by
  have hlev : ∀ a, threadLevel (x.obj a) = threadLevel (x'.obj a) ∧
      (threadItem (x.obj a)).1 = (threadItem (x'.obj a)).1 := fun a =>
    ⟨congrArg (fun u : (threadSpace s : SSet.{1}).obj d =>
        (SSet.stdSimplex.objEquiv u.1.1).toOrderHom a) (hx.trans hx'.symm),
      congrArg (fun u : (threadSpace s : SSet.{1}).obj d => (u.1.2.obj ⟨⟨a⟩⟩).idx.1)
        (hx.trans hx'.symm)⟩
  have ht : t = t' := by
    refine Subtype.ext (funext fun l => Fin.ext ?_)
    obtain ⟨a, ha⟩ : ∃ a, threadLevel (x.obj a) = l.succ := by
      by_contra hl
      refine h ?_
      rw [← hx]
      obtain ⟨⟨d⟩⟩ := d
      exact (mem_horn_iff_notMem_range _ _).2
        ⟨l.succ, Fin.succ_ne_zero l, fun ⟨a, ha⟩ => hl ⟨a, ha⟩⟩
    obtain ⟨e₁, e₂⟩ := hlev a
    generalize x.obj a = q at ha e₁ e₂
    generalize x'.obj a = q' at e₁ e₂
    match q, q' with
    | Sum.inl _, _ => exact absurd ha (Fin.succ_ne_zero l).symm
    | Sum.inr k, Sum.inl _ => exact absurd e₁ (Fin.succ_ne_zero _)
    | Sum.inr k, Sum.inr k' =>
      obtain rfl := Fin.succ_injective _ ha
      obtain rfl : k = k' := ULift.ext _ _ (Fin.succ_injective _ e₁)
      exact e₂
  subst ht
  refine ⟨rfl, SetBelowChain.nerve_ext fun a => ?_⟩
  obtain ⟨e₁, e₂⟩ := hlev a
  change x.obj a = x'.obj a
  generalize x.obj a = q at e₁ e₂ ⊢
  generalize x'.obj a = q' at e₁ e₂ ⊢
  match q, q' with
  | Sum.inl i, Sum.inl i' => exact congrArg src (ULift.ext _ _ (Subtype.ext (Fin.ext e₂)))
  | Sum.inl _, Sum.inr _ => exact absurd e₁ (Fin.succ_ne_zero _).symm
  | Sum.inr _, Sum.inl _ => exact absurd e₁ (Fin.succ_ne_zero _)
  | Sum.inr k, Sum.inr k' => exact congrArg Sum.inr (ULift.ext _ _ (Fin.succ_injective _ e₁))

end BManifold
