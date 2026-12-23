import Canon.Other.Proofs.FiniteType.Jacobi.Symmetrization
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Symmetrisation is surjective

By induction on the number of vertices on the last circle: by STU all orders of these vertices
agree up to diagrams with fewer, so a diagram is congruent to the mean of all orders, the
symmetrisation of the diagram cut loose from that circle.

## Main results

* `Canon.FiniteType.JacobiSpace.symmetrization_surjective`
* `Canon.FiniteType.chi_surjective`, `Canon.FiniteType.mixedSymmetrization_surjective`
-/

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

noncomputable section

variable {R : Type*} [CommRing R] {X : Skeleton} {C C' : Type*}

namespace JacobiDiagram

/-- The ends permuted by a permutation of the vertices on one component. -/
def pointsPerm (D : JacobiDiagram X C) (x : X.Component) (π : Equiv.Perm (Fin (D.numPoints x))) :
    Equiv.Perm D.Ends :=
  Equiv.Perm.viaEmbedding π ⟨pointEnd x, fun a b h ↦ by simpa using h⟩

/-- It moves the vertices on the component by the permutation. -/
theorem pointsPerm_pointEnd (D : JacobiDiagram X C) (x : X.Component)
    (π : Equiv.Perm (Fin (D.numPoints x))) (p : Fin (D.numPoints x)) :
    D.pointsPerm x π (pointEnd x p) = pointEnd x (π p) :=
  Equiv.Perm.viaEmbedding_apply π _ p

/-- It fixes all other ends. -/
theorem pointsPerm_of_ne (D : JacobiDiagram X C) (x : X.Component)
    (π : Equiv.Perm (Fin (D.numPoints x))) {a : D.Ends} (h : ∀ p, pointEnd x p ≠ a) :
    D.pointsPerm x π a = a :=
  Equiv.Perm.viaEmbedding_apply_of_notMem π _ a fun ⟨p, hp⟩ ↦ h p hp

/-- The identity permutes nothing. -/
theorem pointsPerm_one (D : JacobiDiagram X C) (x : X.Component) : D.pointsPerm x 1 = 1 := by
  refine Equiv.ext fun a ↦ ?_
  by_cases h : ∃ p, pointEnd x p = a
  · obtain ⟨p, rfl⟩ := h
    rw [pointsPerm_pointEnd]
    rfl
  · rw [pointsPerm_of_ne _ _ _ fun p hp ↦ h ⟨p, hp⟩]
    rfl

/-- It respects composition. -/
theorem pointsPerm_mul (D : JacobiDiagram X C) (x : X.Component)
    (π ρ : Equiv.Perm (Fin (D.numPoints x))) :
    D.pointsPerm x (π * ρ) = D.pointsPerm x π * D.pointsPerm x ρ := by
  refine Equiv.ext fun a ↦ ?_
  by_cases h : ∃ p, pointEnd x p = a
  · obtain ⟨p, rfl⟩ := h
    rw [Equiv.Perm.mul_apply, pointsPerm_pointEnd, pointsPerm_pointEnd, pointsPerm_pointEnd]
    rfl
  · have h' : ∀ p, pointEnd x p ≠ a := fun p hp ↦ h ⟨p, hp⟩
    rw [Equiv.Perm.mul_apply, pointsPerm_of_ne _ _ _ h', pointsPerm_of_ne _ _ _ h',
      pointsPerm_of_ne _ _ _ h']

/-- A transposition of vertices exchanges their ends. -/
theorem pointsPerm_swap (D : JacobiDiagram X C) (x : X.Component) (p q : Fin (D.numPoints x)) :
    D.pointsPerm x (Equiv.swap p q) = Equiv.swap (pointEnd x p) (pointEnd x q) := by
  refine Equiv.ext fun a ↦ ?_
  by_cases h : ∃ r, pointEnd x r = a
  · obtain ⟨r, rfl⟩ := h
    rw [pointsPerm_pointEnd]
    exact (Function.Injective.swap_apply (f := fun r ↦ (pointEnd x r : D.Ends))
      (fun a b h ↦ by simpa using h) p q r).symm
  · have h' : ∀ r, pointEnd x r ≠ a := fun r hr ↦ h ⟨r, hr⟩
    rw [pointsPerm_of_ne _ _ _ h', Equiv.swap_apply_of_ne_of_ne (h' p).symm (h' q).symm]

/-- The univalent ends of a diagram on `X.addCircle`, those on the last circle taken as further
legs. -/
def detachEquiv (T : JacobiDiagram X.addCircle C) :
    (Σ y, Fin (T.numPoints y)) ⊕ Fin T.numLegs ≃
      (Σ y : X.Component, Fin (T.numPoints (attachComponent y))) ⊕
        Fin (T.numLegs + T.numPoints (.inl (Fin.last X.numCircles))) where
  toFun
    | .inl ⟨.inl c, p⟩ =>
      Fin.lastCases (motive := fun c ↦ Fin (T.numPoints (.inl c)) → _)
        (fun p ↦ .inr (Fin.natAdd _ p)) (fun c p ↦ .inl ⟨.inl c, p⟩) c p
    | .inl ⟨.inr i, p⟩ => .inl ⟨.inr i, p⟩
    | .inr j => .inr (Fin.castAdd _ j)
  invFun
    | .inl ⟨y, p⟩ => .inl ⟨attachComponent y, p⟩
    | .inr l => Fin.addCases (fun j ↦ .inr j) (fun p ↦ .inl ⟨.inl (Fin.last _), p⟩) l
  left_inv := by
    rintro (⟨c | i, p⟩ | j)
    · induction c using Fin.lastCases <;> simp [attachComponent]
    · rfl
    · simp
  right_inv := by
    rintro (⟨c | i, p⟩ | l)
    · simp [attachComponent]
    · rfl
    · induction l using Fin.addCases <;> simp

/-- The colours of the legs of the detached diagram. -/
def detachColour (s : Option C' → C) (T : JacobiDiagram X.addCircle C') :
    Fin (T.numLegs + T.numPoints (.inl (Fin.last X.numCircles))) → C :=
  Fin.append (fun j ↦ s (some (T.colour j))) fun _ ↦ s none

/-- The diagram cut loose from the last circle; its vertices there are legs of a new colour. -/
def detach (s : Option C' → C) (T : JacobiDiagram X.addCircle C') : JacobiDiagram X C :=
  T.reboundary (k := fun y ↦ T.numPoints (attachComponent y)) (T.detachColour s)
    T.detachEquiv T.detachEquiv.bijective

variable {s : Option C' → C} {f : C → Option C'} (hs : ∀ o, f (s o) = o)
  (T : JacobiDiagram X.addCircle C')

include hs in
/-- The legs to be attached are those that were vertices on the last circle. -/
theorem mem_attachedLegs_detach
    (l : Fin (T.numLegs + T.numPoints (.inl (Fin.last X.numCircles)))) :
    l ∈ attachedLegs f (T.detachColour s) ↔ T.numLegs ≤ (l : ℕ) := by
  induction l using Fin.addCases with
  | left j => simp [attachedLegs, detachColour, hs]
  | right p => simp [attachedLegs, detachColour, hs]

include hs in
/-- As many legs are attached as the last circle had vertices. -/
theorem card_attachedLegs_detach :
    (attachedLegs f (T.detachColour s)).card = T.numPoints (.inl (Fin.last X.numCircles)) := by
  have : attachedLegs f (T.detachColour s) = Finset.univ.map (Fin.natAddEmb T.numLegs) := by
    ext l
    rw [T.mem_attachedLegs_detach hs]
    induction l using Fin.addCases with
    | left j =>
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.val_castAdd]
      refine ⟨fun h ↦ absurd h (by omega), fun ⟨a, ha⟩ ↦ ?_⟩
      have e : T.numLegs + (a : ℕ) = j := congrArg Fin.val ha
      omega
    | right p =>
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.val_natAdd]
      exact ⟨fun _ ↦ ⟨p, rfl⟩, fun _ ↦ by omega⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The order in which an attachment puts the detached vertices back. -/
def detachPerm (o : Fin (attachedLegs f (T.detachColour s)).card ≃
    attachedLegs f (T.detachColour s)) :
    Equiv.Perm (Fin (T.numPoints (.inl (Fin.last X.numCircles)))) :=
  Equiv.ofBijective (fun p ↦ Fin.cast (T.card_attachedLegs_detach hs)
    (o.symm ⟨Fin.natAdd _ p, by simp [T.mem_attachedLegs_detach hs]⟩))
    (Finite.injective_iff_bijective.1 fun p q h ↦ by
      simpa using (Fin.cast_injective _ h))

/-- Attaching the legs of a detached diagram gives it back with the vertices on the circle in
another order. -/
theorem attachLegs_detach_iso (o : Fin (attachedLegs f (T.detach s).colour).card ≃
      attachedLegs f (T.detach s).colour) :
    Nonempty ((T.rewire (T.pointsPerm (.inl (Fin.last X.numCircles))
      (T.detachPerm hs o))).Iso ((T.detach s).attachLegs f o)) := by
  let x : X.addCircle.Component := .inl (Fin.last X.numCircles)
  let g := T.pointsPerm x (T.detachPerm hs o)
  have hk : T.numPoints = ((T.detach s).attachLegs f o).numPoints := by
    funext y
    rcases y with c | i
    · induction c using Fin.lastCases with
      | last =>
        simp only [attachLegs, reboundary, ofBijection, attachPoints, Sum.elim_inl, Fin.snoc_last]
        exact (T.card_attachedLegs_detach hs).symm
      | cast c => simp [attachLegs, reboundary, ofBijection, attachPoints, detach, attachComponent]
    · rfl
  have hkept : ∀ l, l ∈ keptLegs f (T.detachColour s) ↔ (l : ℕ) < T.numLegs := fun l ↦ by
    induction l using Fin.addCases with
    | left j =>
      rw [keptLegs, Finset.mem_filter]
      simp [detachColour, hs]
    | right p =>
      rw [keptLegs, Finset.mem_filter]
      simp [detachColour, hs]
  let τfun : Fin T.numLegs → Fin ((T.detach s).attachLegs f o).numLegs := fun j ↦
    (Finset.orderIsoOfFin (keptLegs f (T.detach s).colour) rfl).symm
      ⟨Fin.castAdd _ j, (hkept _).2 (by simp)⟩
  have hτ : Function.Bijective τfun := by
    refine ⟨fun i j h ↦ Fin.castAdd_injective _ _
      (congrArg Subtype.val ((OrderIso.injective _) h)), fun l ↦ ?_⟩
    obtain ⟨⟨q, hq⟩, rfl⟩ :=
      (Finset.orderIsoOfFin (keptLegs f (T.detach s).colour) rfl).symm.surjective l
    exact ⟨⟨q, (hkept q).1 hq⟩, rfl⟩
  refine ⟨Iso.ofParamRotate (D := T.rewire g) (D' := (T.detach s).attachLegs f o) (Equiv.refl _)
      (fun _ ↦ 0) hk
    (Equiv.ofBijective τfun hτ) (fun j ↦ ?_) T.mate g g.surjective
    (fun a ↦ Sum.map id (attachEnd (T.detach s).numPoints f (T.detach s).colour o)
        (Sum.map id T.detachEquiv a))
    (fun a ↦ ?_) (fun a ↦ ?_) fun a ↦ ?_⟩
  · show keptColour f (T.detachColour s) (τfun j) = T.colour j
    have e : (Finset.orderIsoOfFin (keptLegs f (T.detachColour s)) rfl (τfun j)).1 =
        Fin.castAdd (T.numPoints x) j :=
      congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
    refine Option.some_injective _ ?_
    simp only [keptColour, Option.some_get, e]
    exact (congrArg f (Fin.append_left _ _ j)).trans (hs _)
  · exact (T.rewire_mate g a).trans rfl
  · exact ((T.detach s).mate_reboundary _ _ _ _).trans
      (congrArg (Sum.map id _) (T.mate_reboundary _ _ _ a))
  · rcases a with ⟨w, i⟩ | ⟨c | i, p⟩ | j
    · rw [show g (.inl (w, i)) = .inl (w, i) from pointsPerm_of_ne _ _ _ fun _ ↦ by simp]
      exact congrArg (fun q ↦ Sum.inl (w, q)) (add_zero i)
    · induction c using Fin.lastCases with
      | last =>
        rw [show g (.inr (.inl ⟨x, p⟩)) = pointEnd x (T.detachPerm hs o p) from
          T.pointsPerm_pointEnd x _ p]
        have hmem : Fin.natAdd T.numLegs p ∈ attachedLegs f (T.detach s).colour :=
          (T.mem_attachedLegs_detach hs (Fin.natAdd T.numLegs p)).2 (by simp)
        have e : T.detachEquiv (.inl ⟨x, p⟩) = .inr (Fin.natAdd T.numLegs p) := by
          simp [detachEquiv, x]
        show Sum.inr (Sum.inl ⟨x, Fin.cast (congrFun hk x) (T.detachPerm hs o p)⟩) =
          Sum.inr (attachEnd (T.detach s).numPoints f (T.detach s).colour o
            (T.detachEquiv (.inl ⟨x, p⟩)))
        rw [e]
        simp only [attachEnd]
        split_ifs with h
        · rfl
        · exact absurd hmem h
      | cast c =>
        rw [show g (.inr (.inl ⟨.inl c.castSucc, p⟩)) = _ from pointsPerm_of_ne _ _ _ fun q ↦ by
          simp [x, (Fin.castSucc_lt_last c).ne']]
        have e : T.detachEquiv (.inl ⟨.inl c.castSucc, p⟩) = .inl ⟨.inl c, p⟩ := by
          simp [detachEquiv]
        show Sum.inr (Sum.inl ⟨_, Fin.cast (congrFun hk _) p⟩) =
          Sum.inr (attachEnd (T.detach s).numPoints f (T.detach s).colour o
            (T.detachEquiv (.inl ⟨.inl c.castSucc, p⟩)))
        rw [e]
        rfl
    · rw [show g (.inr (.inl ⟨.inr i, p⟩)) = _ from pointsPerm_of_ne _ _ _ fun q ↦ by simp [x]]
      rfl
    · rw [show g (.inr (.inr j)) = .inr (.inr j) from pointsPerm_of_ne _ _ _ fun _ ↦ by simp]
      have hnot : Fin.castAdd _ j ∉ attachedLegs f (T.detach s).colour := fun h ↦
        absurd ((T.mem_attachedLegs_detach hs (Fin.castAdd _ j)).1 h) (by simp)
      show Sum.inr (Sum.inr (τfun j)) = Sum.inr (attachEnd (T.detach s).numPoints f
        (T.detach s).colour o (.inr (Fin.castAdd _ j)))
      simp only [attachEnd]
      split_ifs with h
      · exact absurd h hnot
      · rfl

end JacobiDiagram

variable [Algebra ℚ R]

namespace JacobiSpace

/-- The weight of an order is the inverse of the number of orders. -/
theorem orderWeight_mul_card {L : ℕ} (f : C → Option C') (colour : Fin L → C) :
    orderWeight R f colour *
      (Fintype.card (Fin (attachedLegs f colour).card ≃ attachedLegs f colour) : R) = 1 := by
  rw [Fintype.card_equiv (attachedLegs f colour).equivFin.symm, Fintype.card_fin, orderWeight,
    ← map_natCast (algebraMap ℚ R), ← map_mul]
  have : ((attachedLegs f colour).card.factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [one_div, inv_mul_cancel₀ this, map_one]

/-- Symmetrisation is surjective when every new colour and the attached one have a preimage. -/
theorem symmetrization_surjective {f : C → Option C'} (hf : Function.Surjective f) :
    Function.Surjective (symmetrizeLegs R (X := X) f) := by
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  set x : X.addCircle.Component := .inl (Fin.last X.numCircles)
  suffices h : ∀ (m : ℕ) (T : JacobiDiagram X.addCircle C'), T.numPoints x = m →
      cls R T ∈ LinearMap.range (symmetrizeLegs R (X := X) f) by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro v _
    suffices hid : (LinearMap.range (symmetrizeLegs R (X := X) f)).mkQ = 0 from
      (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hid v)
    refine JacobiModule.linearMap_ext fun T hT ↦ ?_
    rw [← cls_of hT]
    exact (Submodule.Quotient.mk_eq_zero _).2 (h _ T rfl)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T hm
    set W := LinearMap.range (symmetrizeLegs R (X := X) f)
    by_cases hT : T.HasNoClosedComponent
    swap
    · rw [cls, classMap_single_of_not hT]
      exact W.zero_mem
    have hswap : ∀ (g : Equiv.Perm T.Ends) (p : ℕ) (hp : p + 1 < T.numPoints x),
        cls R (T.rewire (Equiv.swap (pointEnd x ⟨p, by omega⟩) (pointEnd x ⟨p + 1, hp⟩) * g)) -
          cls R (T.rewire g) ∈ W := fun g p hp ↦ by
      have h := cls_stu (R := R) (T.rewire g) x p hp
      have hmem : cls R ((T.rewire g).mergePoints x p hp) ∈ W :=
        ih ((T.rewire g).numPoints x - 1) (by show T.numPoints x - 1 < m; omega) _
          (by show (if x = x then T.numPoints x - 1 else T.numPoints x) = _; simp; rfl)
      rw [show T.rewire (Equiv.swap (pointEnd x ⟨p, by omega⟩) (pointEnd x ⟨p + 1, hp⟩) * g) =
        (T.rewire g).swapPoints x p hp from rfl]
      rw [h] at hmem
      simpa using W.neg_mem hmem
    have hperm : ∀ π : Equiv.Perm (Fin (T.numPoints x)), ∀ g : Equiv.Perm T.Ends,
        cls R (T.rewire (T.pointsPerm x π * g)) - cls R (T.rewire g) ∈ W := by
      obtain hn | ⟨n, hn⟩ : T.numPoints x = 0 ∨ ∃ n, T.numPoints x = n + 1 :=
        (Nat.eq_zero_or_pos _).imp id fun h ↦ ⟨T.numPoints x - 1, by omega⟩
      · intro π g
        have : π = 1 := Equiv.ext fun p ↦ absurd p.2 (by omega)
        rw [this, T.pointsPerm_one, one_mul, sub_self]
        exact W.zero_mem
      intro π
      have key : ∀ σ : Equiv.Perm (Fin (n + 1)),
          ∀ g : Equiv.Perm T.Ends, cls R (T.rewire
            (T.pointsPerm x ((finCongr hn.symm).permCongr σ) * g)) - cls R (T.rewire g) ∈ W := by
        intro σ
        have hσ : σ ∈ Submonoid.closure
            (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
          rw [Equiv.Perm.mclosure_swap_castSucc_succ]
          trivial
        induction hσ using Submonoid.closure_induction with
        | mem σ hσ =>
          obtain ⟨i, rfl⟩ := hσ
          intro g
          rw [Equiv.permCongr_def, Equiv.trans_assoc]
          have hp : (i : ℕ) + 1 < T.numPoints x := by omega
          convert hswap g i hp using 3
          rw [← T.pointsPerm_swap]
          refine congrArg (fun q ↦ T.rewire (T.pointsPerm x q * g)) ?_
          rw [← Equiv.trans_assoc]
          exact Equiv.symm_trans_swap_trans _ _ (finCongr hn.symm)
        | one =>
          intro g
          rw [show (finCongr hn.symm).permCongr (1 : Equiv.Perm (Fin (n + 1))) = 1 from
            Equiv.ext fun p ↦ by simp, T.pointsPerm_one, one_mul, sub_self]
          exact W.zero_mem
        | mul σ τ _ _ hσ hτ =>
          intro g
          have e : (finCongr hn.symm).permCongr (σ * τ) =
              (finCongr hn.symm).permCongr σ * (finCongr hn.symm).permCongr τ :=
            Equiv.ext fun p ↦ by simp
          rw [e, T.pointsPerm_mul, mul_assoc]
          have := W.add_mem (hσ (T.pointsPerm x ((finCongr hn.symm).permCongr τ) * g)) (hτ g)
          rwa [sub_add_sub_cancel] at this
      intro g
      have hπ : π = (finCongr hn.symm).permCongr ((finCongr hn).permCongr π) :=
        Equiv.ext fun p ↦ by simp
      rw [hπ]
      exact key _ g
    have hD : (T.detach s).HasNoClosedComponent :=
      hT.reboundary (T.detachColour s) T.detachEquiv T.detachEquiv.bijective
    have hval : symmetrizeLegs R f (JacobiModule.mk (T.detach s) hD) ∈ W :=
      LinearMap.mem_range_self _ _
    rw [symmetrizeLegs_mk, attachMean, attachSum] at hval
    set w := orderWeight R f (T.detach s).colour
    have hdiff : w • ∑ o, cls R ((T.detach s).attachLegs f o) - cls R T ∈ W := by
      have hone : cls R T = w • ∑ _ : Fin (attachedLegs f (T.detach s).colour).card ≃
          attachedLegs f (T.detach s).colour, cls R T := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul,
          orderWeight_mul_card, one_smul]
      conv => arg 2; arg 2; rw [hone]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      refine W.smul_mem _ (W.sum_mem fun o _ ↦ ?_)
      rw [← cls_eq_of_iso (R := R) (Classical.choice (T.attachLegs_detach_iso hs o))]
      have := hperm (T.detachPerm hs o) 1
      rwa [mul_one, show T.rewire (1 : Equiv.Perm T.Ends) = T from rfl] at this
    simpa using W.sub_mem hval hdiff

end JacobiSpace

/-- The symmetrisation map `χ : B → C` is surjective. -/
theorem chi_surjective : Function.Surjective (chi R) :=
  JacobiSpace.symmetrization_surjective fun _ ↦ ⟨(), (Subsingleton.elim _ _)⟩

/-- Symmetrisation of one label of mixed diagrams is surjective. -/
theorem mixedSymmetrization_surjective [DecidableEq C] [DecidableEq C'] (e : C ≃ Option C') :
    Function.Surjective (mixedSymmetrization R (X := X) e) := by
  intro v
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ v
  obtain ⟨w, rfl⟩ := JacobiSpace.symmetrization_surjective (R := R) (X := X) e.surjective u
  exact ⟨(linkRelations R).mkQ w, rfl⟩

end

end Canon.FiniteType
