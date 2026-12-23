import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Switching several crossings of a diagram

`switchSet D T` switches the crossings in `T`. Switching sets of crossings one after the other
adds them up, planarity is kept, and switching commutes with the oriented smoothing of any other
crossing.
-/

open Finset

namespace Canon

section Closure

variable {α : Type*} [Fintype α] [DecidableEq α] {f g f' g' : α → α} {x : α}

/-- A closure depends only on the two maps on it. -/
lemma closureUnder_eq_of_eqOn (h : ∀ y ∈ closureUnder f g x, f' y = f y ∧ g' y = g y) :
    closureUnder f' g' x = closureUnder f g x := by
  set step := fun S : Finset α => S ∪ S.image f ∪ S.image g
  have mono : Monotone fun k => step^[k] {x} := monotone_nat_of_le_succ fun k => by
    simp only [Function.iterate_succ_apply']
    exact subset_union_left.trans subset_union_left
  have key : ∀ k ≤ Fintype.card α,
      (fun S : Finset α => S ∪ S.image f' ∪ S.image g')^[k] {x} = step^[k] {x} := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have hmem : ∀ y ∈ step^[k] {x}, f' y = f y ∧ g' y = g y := fun y hy =>
        h y (mono (by omega : k ≤ Fintype.card α) hy)
      show _ ∪ _ ∪ _ = _ ∪ _ ∪ _
      rw [image_congr fun y hy => (hmem y hy).1, image_congr fun y hy => (hmem y hy).2]
  exact key _ le_rfl

end Closure

namespace UnorientedDiagram

variable (D : UnorientedDiagram) {k : Fin D.numCrossings → Fin 4}

/-- Turning back stays at the same crossing. -/
lemma rotateSlots_symm_fst (x : Fin D.numCrossings × Fin 4) :
    ((D.rotateSlots k).symm x).1 = x.1 := rfl

/-- A crossing without turn keeps its slots. -/
lemma rotateSlots_of_eq_zero {x : Fin D.numCrossings × Fin 4} (h : k x.1 = 0) :
    D.rotateSlots k x = x := by
  obtain ⟨d, s⟩ := x
  simp [rotateSlots, h]

/-- A crossing without turn keeps its slots when turning back. -/
lemma rotateSlots_symm_of_eq_zero {x : Fin D.numCrossings × Fin 4} (h : k x.1 = 0) :
    (D.rotateSlots k).symm x = x := by
  rw [Equiv.symm_apply_eq, D.rotateSlots_of_eq_zero h]

/-- A code is planar exactly when it is planar after rotating the slots of its crossings. -/
theorem isPlanar_rotate_iff (D : UnorientedDiagram) (k : Fin D.numCrossings → Fin 4) :
    (D.rotate k).IsPlanar ↔ D.IsPlanar := by
  have hedge : ∀ x, D.rotateSlots k ((D.rotate k).edge x) = D.edge (D.rotateSlots k x) :=
    fun x => (D.rotateSlots k).apply_symm_apply _
  have hturn : ∀ x, D.rotateSlots k ((D.rotate k).turn x) = D.turn (D.rotateSlots k x) := fun x =>
    Prod.ext rfl (by simp only [rotateSlots, turn, Equiv.coe_fn_mk]; exact add_right_comm _ _ _)
  have hF : (D.rotate k).numFaces = D.numFaces :=
    numClassesUnder_congr (α := Fin D.numCrossings × Fin 4) (D.rotateSlots k)
      (fun x => (hturn _).trans (congrArg D.turn (hedge x))) fun _ => rfl
  have hP : numClassesUnder (D.rotate k).edge (D.rotate k).turn = numClassesUnder D.edge D.turn :=
    numClassesUnder_congr (α := Fin D.numCrossings × Fin 4) (D.rotateSlots k) hedge hturn
  show (D.rotate k).numFaces = D.numCrossings + 2 * _ ↔ _
  rw [hF, hP]
  rfl

/-- Rotating the slots keeps planarity. -/
theorem IsPlanar.rotate {D : UnorientedDiagram} (hD : D.IsPlanar) (k : Fin D.numCrossings → Fin 4) :
    (D.rotate k).IsPlanar :=
  (D.isPlanar_rotate_iff k).2 hD

variable {c : Fin D.numCrossings} (b : Bool)

/-- Rotating away from `c` commutes with following runs through `c`. -/
lemma bypass_rotate (hc : k c = 0) (x : Fin D.numCrossings × Fin 4) :
    (D.rotate k).bypass c b x = (D.rotateSlots k).symm (D.bypass c b (D.rotateSlots k x)) := by
  set y := D.rotateSlots k x
  have fix : ∀ z : Fin D.numCrossings × Fin 4, z.1 = c → (D.rotateSlots k).symm z = z ∧
      (D.rotateSlots k) z = z := fun z hz =>
    ⟨D.rotateSlots_symm_of_eq_zero (hz ▸ hc), D.rotateSlots_of_eq_zero (hz ▸ hc)⟩
  show (if ((D.rotateSlots k).symm (D.edge y)).1 ≠ c then (D.rotateSlots k).symm (D.edge y) else
    if ((D.rotateSlots k).symm (D.edge (D.rotateSlots k (D.arcPartner b
      ((D.rotateSlots k).symm (D.edge y)))))).1 ≠ c
    then (D.rotateSlots k).symm (D.edge (D.rotateSlots k (D.arcPartner b
      ((D.rotateSlots k).symm (D.edge y)))))
    else (D.rotateSlots k).symm (D.edge (D.rotateSlots k (D.arcPartner b
      ((D.rotateSlots k).symm (D.edge (D.rotateSlots k (D.arcPartner b
        ((D.rotateSlots k).symm (D.edge y)))))))))) = _
  by_cases h₁ : (D.edge y).1 = c
  swap
  · simp [bypass, rotateSlots_symm_fst, h₁]
  have hp : (D.arcPartner b (D.edge y)).1 = c := h₁
  rw [(fix _ h₁).1, (fix _ hp).2]
  by_cases h₂ : (D.edge (D.arcPartner b (D.edge y))).1 = c
  swap
  · simp [bypass, rotateSlots_symm_fst, h₁, h₂]
  have hp₂ : (D.arcPartner b (D.edge (D.arcPartner b (D.edge y)))).1 = c := h₂
  rw [(fix _ h₂).1, (fix _ hp₂).2]
  simp [bypass, h₁, h₂]

/-- Rotating away from `c` keeps the loops at `c`. -/
lemma loopsAt_rotate (hc : k c = 0) : (D.rotate k).loopsAt c b = D.loopsAt c b := by
  let e : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
    fun x => (D.rotateSlots k).symm (D.edge (D.rotateSlots k x))
  have he : e.Injective := (D.rotateSlots k).symm.injective.comp
    (D.edge.injective.comp (D.rotateSlots k).injective)
  have hg := Function.Involutive.injective (D.arcPartner_arcPartner b)
  -- on a class that lies at `c` the two edge maps agree
  have agree : ∀ y : Fin D.numCrossings × Fin 4, y.1 = c → (e y).1 = (D.edge y).1 ∧
      ((D.edge y).1 = c → e y = D.edge y) := fun y hy => by
    simp only [e]
    rw [D.rotateSlots_of_eq_zero (x := y) (hy ▸ hc)]
    exact ⟨rfl, fun h => D.rotateSlots_symm_of_eq_zero (h ▸ hc)⟩
  have closed : ∀ {f : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}, f.Injective →
      ∀ {x y}, y ∈ closureUnder f (D.arcPartner b) x → f y ∈ closureUnder f (D.arcPartner b) x :=
    fun hf _ _ hy => (mem_closureUnder_iff hf hg).2 (Relation.EqvGen.trans _ _ _
      ((mem_closureUnder_iff hf hg).1 hy) (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  show ((univ.image (closureUnder e (D.arcPartner b))).filter fun S => ∀ x ∈ S, x.1 = c).card =
    ((univ.image (closureUnder D.edge (D.arcPartner b))).filter fun S => ∀ x ∈ S, x.1 = c).card
  congr 1
  ext S
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, rfl⟩, h⟩
    refine ⟨⟨x, closureUnder_eq_of_eqOn fun y hy => ⟨?_, rfl⟩⟩, h⟩
    exact ((agree y (h y hy)).2 ((agree y (h y hy)).1.symm.trans (h _ (closed he hy)))).symm
  · rintro ⟨⟨x, rfl⟩, h⟩
    refine ⟨⟨x, closureUnder_eq_of_eqOn fun y hy => ⟨?_, rfl⟩⟩, h⟩
    exact (agree y (h y hy)).2 (h _ (closed D.edge.injective hy))

/-- Codes with the same edges and as many free circles are equal. -/
lemma mk_congr {n m m' : ℕ} {e e' : Equiv.Perm (Fin n × Fin 4)} {h₁ h₂ h₁' h₂'}
    (hm : m = m') (he : e = e') :
    (⟨n, m, e, h₁, h₂⟩ : UnorientedDiagram) = ⟨n, m', e', h₁', h₂'⟩ := by
  subst hm he
  rfl

/-- The crossings' turns seen in the numbering of the diagram smoothed at `c`. -/
def smoothTurn (c : Fin D.numCrossings) (k : Fin D.numCrossings → Fin 4)
    (i : Fin (D.numCrossings - 1)) : Fin 4 :=
  k ((skipEquiv c).symm i)

/-- Rotating away from `c` commutes with the smoothings at `c`. -/
theorem smooth_rotate (hc : k c = 0) :
    (D.rotate k).smooth c b = (D.smooth c b).rotate (D.smoothTurn c k) := by
  refine mk_congr (congrArg (D.numFreeCircles + ·) (D.loopsAt_rotate b hc)) (Equiv.ext fun y => ?_)
  obtain ⟨⟨⟨d, s⟩, hd⟩, rfl⟩ := (D.slotsAway c).surjective y
  have hrot : ∀ z : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c},
      (D.smooth c b).rotateSlots (D.smoothTurn c k) (D.slotsAway c z) =
        D.slotsAway c ⟨D.rotateSlots k z.1, z.2⟩ := by
    rintro ⟨⟨d, s⟩, hd⟩
    show (skipEquiv c ⟨d, hd⟩, s + k ((skipEquiv c).symm (skipEquiv c ⟨d, hd⟩))) =
      (skipEquiv c ⟨d, hd⟩, s + k d)
    rw [Equiv.symm_apply_apply]
  apply ((D.smooth c b).rotateSlots (D.smoothTurn c k)).injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  show (D.smooth c b).rotateSlots (D.smoothTurn c k) (D.slotsAway c ((D.rotate k).bypassPerm c b
      ((D.slotsAway c).symm (D.slotsAway c ⟨(d, s), hd⟩)))) =
    (D.smooth c b).edge ((D.smooth c b).rotateSlots (D.smoothTurn c k)
      (D.slotsAway c ⟨(d, s), hd⟩))
  erw [Equiv.symm_apply_apply]
  erw [hrot, hrot]
  show D.slotsAway c _ = D.slotsAway c (D.bypassPerm c b ((D.slotsAway c).symm (D.slotsAway c _)))
  rw [Equiv.symm_apply_apply]
  refine congrArg (D.slotsAway c) (Subtype.ext ?_)
  show D.rotateSlots k ((D.rotate k).bypass c b _) = _
  erw [D.bypass_rotate _ hc, Equiv.apply_symm_apply]
  rfl

/-- Two rotations make one. -/
theorem rotate_rotate (D : UnorientedDiagram) (k k' : Fin D.numCrossings → Fin 4) :
    (D.rotate k).rotate k' = D.rotate fun d => k' d + k d := by
  have hk : ∀ z, D.rotateSlots k ((D.rotate k).rotateSlots k' z) =
      D.rotateSlots (fun d => k' d + k d) z := by
    rintro ⟨d, s⟩
    exact Prod.ext rfl (add_assoc s _ _)
  refine mk_congr rfl (Equiv.ext fun x => ?_)
  apply (D.rotateSlots fun d => k' d + k d).injective
  refine ((hk _).symm.trans ?_).trans (Equiv.apply_symm_apply _ _).symm
  show D.rotateSlots k (((D.rotate k).rotateSlots k')
    (((D.rotate k).rotateSlots k').symm ((D.rotateSlots k).symm
      (D.edge (D.rotateSlots k ((D.rotate k).rotateSlots k' x)))))) = _
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hk]

/-- Rotations that differ by half turns give the same diagram. -/
theorem isIso_rotate (D : UnorientedDiagram) {k k' : Fin D.numCrossings → Fin 4}
    (h : ∀ d, k' d = k d ∨ k' d = k d + 2) : (D.rotate k).IsIso (D.rotate k') := by
  refine ⟨rfl, Equiv.refl _, fun (d : Fin D.numCrossings) => decide (k' d ≠ k d), ?_⟩
  intro φ x
  have key : ∀ z, D.rotateSlots k' (φ z) = D.rotateSlots k z := by
    rintro ⟨d, s⟩
    change Fin D.numCrossings at d
    refine Prod.ext rfl ?_
    show s + (if decide (k' d ≠ k d) = true then 2 else 0) + k' d = s + k d
    rcases h d with e | e <;> simp only [e, ne_eq, not_true] <;>
      clear h e <;> generalize k d = a <;> revert s a <;> decide
  apply (D.rotateSlots k').injective
  show D.rotateSlots k' (φ ((D.rotateSlots k).symm (D.edge (D.rotateSlots k x)))) =
    D.rotateSlots k' ((D.rotateSlots k').symm (D.edge (D.rotateSlots k' (φ x))))
  erw [key, Equiv.apply_symm_apply, Equiv.apply_symm_apply, key]

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

/-- Diagrams with the same code and signs are equal. -/
lemma ext' {D D' : LinkDiagram} (h : D.toUnorientedDiagram = D'.toUnorientedDiagram)
    (hp : HEq D.isPositive D'.isPositive) : D = D' := by
  cases D
  cases D'
  subst h
  cases hp
  rfl

/-- Diagrams with the same edges, free circles and signs are equal. -/
lemma mk_congr {n m m' : ℕ} {e e' : Equiv.Perm (Fin n × Fin 4)} {h₁ h₂ h₁' h₂'}
    {p p' : Fin n → Bool} {h h'} (hm : m = m') (he : e = e') (hp : p = p') :
    ({ toUnorientedDiagram := ⟨n, m, e, h₁, h₂⟩, isPositive := p, edge_outgoing := h } :
      LinkDiagram) =
    { toUnorientedDiagram := ⟨n, m', e', h₁', h₂'⟩, isPositive := p', edge_outgoing := h' } := by
  subst hm he hp
  rfl

/-- The rotation that switches the crossings in `T`. -/
def switchTurn (T : Finset (Fin D.numCrossings)) (d : Fin D.numCrossings) : Fin 4 :=
  if d ∈ T then (if D.isPositive d then 3 else 1) else 0

/-- The diagram with the crossings in `T` switched. -/
def switchSet (T : Finset (Fin D.numCrossings)) : LinkDiagram where
  toUnorientedDiagram := D.rotate (D.switchTurn T)
  isPositive := fun (d : Fin D.numCrossings) => if d ∈ T then !D.isPositive d else D.isPositive d
  edge_outgoing x := by
    have key : ∀ z : Fin D.numCrossings × Fin 4,
        (![false, (if z.1 ∈ T then !D.isPositive z.1 else D.isPositive z.1), true,
          !(if z.1 ∈ T then !D.isPositive z.1 else D.isPositive z.1)] z.2)
          = D.isOutgoing (D.rotateSlots (D.switchTurn T) z) := by
      rintro ⟨d, s⟩
      simp only [UnorientedDiagram.rotateSlots, switchTurn, isOutgoing, Equiv.coe_fn_mk]
      by_cases h : d ∈ T
      · rcases hp : D.isPositive d <;> fin_cases s <;> simp [h]
      · simp [h]
    simp only [UnorientedDiagram.rotate]
    erw [key, key, Equiv.apply_symm_apply]
    exact D.edge_outgoing _

variable {D} {T : Finset (Fin D.numCrossings)}

/-- The sign changes at the switched crossings and nowhere else. -/
lemma isPositive_switchSet (d : Fin D.numCrossings) :
    (D.switchSet T).isPositive d = if d ∈ T then !D.isPositive d else D.isPositive d := rfl

/-- Switching turns the slots of the code. -/
lemma toUnorientedDiagram_switchSet :
    (D.switchSet T).toUnorientedDiagram = D.rotate (D.switchTurn T) := rfl

/-- Switching keeps planarity. -/
lemma isPlanar_switchSet (hD : D.IsPlanar) : (D.switchSet T).IsPlanar :=
  UnorientedDiagram.IsPlanar.rotate hD _

variable (D)

/-- Switching no crossing changes nothing. -/
lemma switchSet_empty : D.switchSet ∅ = D := by
  refine mk_congr rfl (Equiv.ext fun x => ?_) (funext fun d => by simp)
  have h : ∀ z, D.rotateSlots (D.switchTurn ∅) z = z := fun z =>
    D.rotateSlots_of_eq_zero (by simp [switchTurn])
  simp only [Equiv.trans_apply, h, Equiv.symm_apply_eq]

/-- Switching a single crossing is `switchCrossing`. -/
lemma switchSet_singleton (c : Fin D.numCrossings) : D.switchSet {c} = D.switchCrossing c := by
  have hk : D.switchTurn {c} =
      fun d => if d = c then (if D.isPositive c then 3 else 1) else 0 := funext fun d => by
    by_cases h : d = c <;> simp [switchTurn, h]
  exact mk_congr rfl (by rw [hk]) (funext fun d => by simp)

/-- Switching disjoint sets one after the other switches their union. -/
lemma switchSet_switchSet (T : Finset (Fin D.numCrossings)) (U : Finset (Fin D.numCrossings))
    (hTU : Disjoint T U) : (D.switchSet T).switchSet U = D.switchSet (T ∪ U) := by
  have hk : ∀ z, D.rotateSlots (D.switchTurn T)
      ((D.switchSet T).rotateSlots ((D.switchSet T).switchTurn U) z) =
      D.rotateSlots (D.switchTurn (T ∪ U)) z := by
    rintro ⟨d, s⟩
    change Fin D.numCrossings at d
    show (d, s + (if d ∈ U then (if (D.switchSet T).isPositive d then 3 else 1) else 0) +
      D.switchTurn T d) = (d, s + D.switchTurn (T ∪ U) d)
    have : d ∈ T → d ∉ U := fun h => disjoint_left.1 hTU h
    by_cases hT : d ∈ T <;> by_cases hU : d ∈ U <;> simp_all [switchTurn, isPositive_switchSet]
  refine mk_congr rfl (Equiv.ext fun x => ?_) (funext fun (d : Fin D.numCrossings) => ?_)
  · apply (D.rotateSlots (D.switchTurn (T ∪ U))).injective
    refine ((hk _).symm.trans ?_).trans (Equiv.apply_symm_apply _ _).symm
    show D.rotateSlots (D.switchTurn T) (((D.switchSet T).rotateSlots _)
      ((((D.switchSet T).rotateSlots _).symm) ((D.rotateSlots (D.switchTurn T)).symm
        (D.edge (D.rotateSlots (D.switchTurn T) (((D.switchSet T).rotateSlots _) x)))))) = _
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hk]
  · have : d ∈ T → d ∉ U := fun h => disjoint_left.1 hTU h
    show (if d ∈ U then !(if d ∈ T then !D.isPositive d else D.isPositive d) else
      if d ∈ T then !D.isPositive d else D.isPositive d) =
      if d ∈ T ∪ U then !D.isPositive d else D.isPositive d
    by_cases hT : d ∈ T <;> by_cases hU : d ∈ U <;> simp_all

/-- Switching one further crossing. -/
lemma switchSet_insert {c : Fin D.numCrossings} (hc : c ∉ T) :
    (D.switchSet T).switchCrossing c = D.switchSet (insert c T) := by
  refine ((switchSet_singleton (D.switchSet T) c).symm.trans
    (D.switchSet_switchSet T {c} (by simp [hc]))).trans ?_
  rw [union_comm, ← insert_eq]

/-- The crossings of `T` in the numbering of the diagram smoothed at `c`. -/
def smoothIndices (c : Fin D.numCrossings) (T : Finset (Fin D.numCrossings)) :
    Finset (Fin (D.numCrossings - 1)) :=
  univ.filter fun i => ((skipEquiv c).symm i : Fin D.numCrossings) ∈ T

/-- Membership in the renumbered set of crossings. -/
lemma mem_smoothIndices {c : Fin D.numCrossings} {i : Fin (D.numCrossings - 1)} :
    i ∈ D.smoothIndices c T ↔ ((skipEquiv c).symm i : Fin D.numCrossings) ∈ T := by
  simp [smoothIndices]

/-- Switching crossings other than `c` commutes with the smoothing at `c`. -/
theorem smooth_switchSet {c : Fin D.numCrossings} (hc : c ∉ T) :
    (D.switchSet T).smooth c = (D.smooth c).switchSet (D.smoothIndices c T) := by
  have hk : D.switchTurn T c = 0 := by simp [switchTurn, hc]
  have hp : (D.switchSet T).isPositive c = D.isPositive c := by simp [isPositive_switchSet, hc]
  have hturn : D.toUnorientedDiagram.smoothTurn c (D.switchTurn T) =
      (D.smooth c).switchTurn (D.smoothIndices c T) := funext fun i => by
    show (if ((skipEquiv c).symm i : Fin D.numCrossings) ∈ T then _ else _) =
      if i ∈ D.smoothIndices c T then _ else _
    simp [mem_smoothIndices]
    rfl
  have hU : (D.toUnorientedDiagram.rotate (D.switchTurn T)).smooth c
      (!(D.switchSet T).isPositive c) =
      ((D.smooth c).switchSet (D.smoothIndices c T)).toUnorientedDiagram := by
    rw [hp]
    exact (D.toUnorientedDiagram.smooth_rotate _ hk).trans
      (congrArg (UnorientedDiagram.rotate _) hturn)
  refine ext' hU (heq_of_eq (funext fun (i : Fin (D.numCrossings - 1)) => ?_))
  show (if ((skipEquiv c).symm i : Fin D.numCrossings) ∈ T then _ else _) =
    if i ∈ D.smoothIndices c T then _ else _
  simp [mem_smoothIndices]
  rfl

end LinkDiagram

end Canon
