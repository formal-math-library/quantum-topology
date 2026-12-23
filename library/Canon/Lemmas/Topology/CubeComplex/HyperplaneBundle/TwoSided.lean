import Canon.Lemmas.Topology.CubeComplex.HyperplaneBundle.Basic

/-!
# Two-sided hyperplanes and product bundles

The interval bundle over the hyperplanes of a cube complex is a product exactly when no oriented
edge is parallel to its reverse.

## Main results

* `CubeComplex.IsHyperplaneBundle.exists_homeomorph`: over two-sided hyperplanes the bundle is a
  product.
* `CubeComplex.IsHyperplaneBundle.hyperplanesTwoSided`: the converse.
-/

universe u v

open Function Set Topology

noncomputable section

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- Over two-sided hyperplanes the edges have a coherent orientation. -/
theorem HyperplanesTwoSided.exists_orientation (hK : K.HyperplanesTwoSided) : ∃ o : K.End → Bool,
    (∀ a b, K.Parallel a b → o a = o b) ∧ ∀ a, o a.reverse = !o a := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : K.Hyperplane → K.End, ∀ a, K.SameHyperplane a (r (hyperplaneOf a)) :=
    ⟨Quotient.out, fun a => hyperplaneOf_eq_iff.1 (Quotient.out_eq _).symm⟩
  refine ⟨fun a => decide (K.Parallel a (r (hyperplaneOf a))), fun a b hab => ?_, fun a => ?_⟩
  · simp only [hyperplaneOf_eq_iff.2 (Or.inl hab), decide_eq_decide]
    exact ⟨fun h => hab.symm.trans _ _ _ h, fun h => hab.trans _ _ _ h⟩
  · simp only [← hyperplaneOf_eq_iff.2 (sameHyperplane_reverse a), ← decide_not, decide_eq_decide]
    refine ⟨fun h h' => hK a (h'.trans _ _ _ h.symm), fun h => ?_⟩
    have := Parallel.reverse ((hr a).resolve_left h)
    rwa [End.reverse_reverse] at this

namespace IsHyperplaneBundle

variable {N : Type v} [TopologicalSpace N] {ψ : K.MarkedPoint → N} (h : IsHyperplaneBundle ψ)

include h

/-- A point of the bundle determines the interval through it. -/
theorem exists_move_eq {p q : K.MarkedPoint} (hpq : ψ p = ψ q) :
    ∃ b, ∀ t, ψ (p.move t) = ψ (q.move (turn b t)) := by
  obtain ⟨r, -, hp, hq⟩ := eqvGen_isGlued_iff.1 ((h.eq_iff p q).1 hpq)
  obtain ⟨b, -, hb, -⟩ := hp.exists_turn
  obtain ⟨b', -, hb', -⟩ := hq.exists_turn
  refine ⟨xor b' b, fun t => ?_⟩
  rw [h.eq_of_isMarkedFace (hb t), h.eq_of_isMarkedFace (hb' _), turn_xor, turn_turn]

/-- The intervals of the bundle are embedded. -/
theorem injective_move (p : K.MarkedPoint) : Injective fun t => ψ (p.move t) := by
  intro s t hst
  obtain ⟨r, -, hr, hr'⟩ := exists_isReduced p
  obtain ⟨b, -, hb, -⟩ := hr.exists_turn
  have hred : ∀ t, K.IsReduced (r.move t) := fun t j hj => by
    refine (congrArg (fun t : unitInterval => 0 < (t : ℝ) ∧ (t : ℝ) < 1) ?_).mpr (hr' j hj)
    exact update_of_ne hj _ _
  have hst' := h.eq_of_isReduced (hred (turn b s)) (hred (turn b t))
    ((h.eq_of_isMarkedFace (hb s)).symm.trans (hst.trans (h.eq_of_isMarkedFace (hb t))))
  have := congrArg MarkedPoint.height hst'
  rw [MarkedPoint.height_move, MarkedPoint.height_move] at this
  rw [← turn_turn b s, this, turn_turn]

/-- A map on the marked points that is the same in all faces is a map on the bundle. -/
theorem exists_continuousMap {Z : Type*} [TopologicalSpace Z] {f : K.MarkedPoint → Z}
    (hf : ∀ c, Continuous fun x : Cube c.1 => f ⟨c, x⟩)
    (hi : ∀ p q, K.IsMarkedFace p q → f p = f q) : ∃ g : C(N, Z), ∀ p, g (ψ p) = f p := by
  let g : N → Z := fun z => f (surjInv h.isQuotientMap.surjective z)
  have hg : ∀ p, g (ψ p) = f p := fun p => by
    obtain ⟨r, -, hp, hq⟩ := eqvGen_isGlued_iff.1
      ((h.eq_iff _ p).1 (surjInv_eq h.isQuotientMap.surjective (ψ p)))
    exact (hi _ _ hp).trans (hi _ _ hq).symm
  exact ⟨⟨g, h.isQuotientMap.continuous_iff.2 ((continuous_sigma hf).congr fun p => (hg p).symm)⟩,
    hg⟩

/-- Over two-sided hyperplanes the bundle is a product. -/
theorem exists_homeomorph (hK : K.HyperplanesTwoSided) :
    ∃ e : N ≃ₜ (ψ '' {p | p.height = half}) × unitInterval,
      ∀ p, ((e (ψ p)).1 : N) = ψ (p.move half) := by
  obtain ⟨o, ho, hor⟩ := hK.exists_orientation
  have hside : ∀ (p : K.MarkedPoint) b, o (p.side b) = xor b (o (p.side false)) := fun p b => by
    cases b
    · simp
    · rw [Bool.true_xor, ← hor, MarkedPoint.side, MarkedPoint.side, ← side_update]
      exact ho _ _ (parallel_side _ (by simp))
  have hturn : ∀ {p q : K.MarkedPoint}, K.IsMarkedFace p q → ∃ b, p.height = turn b q.height ∧
      (∀ t, ψ (p.move t) = ψ (q.move (turn b t))) ∧
        o (q.side false) = xor b (o (p.side false)) := fun {p q} hpq => by
    obtain ⟨b, hb, hm, hs⟩ := hpq.exists_turn
    exact ⟨b, hb, fun t => h.eq_of_isMarkedFace (hm t), by
      rw [← ho _ _ (hs false), hside, Bool.xor_false]⟩
  have hm : ∀ c : Σ n, K.cell n × Fin n, Continuous fun x : Cube c.1 × unitInterval =>
      ψ (MarkedPoint.move ⟨c, x.1⟩ (turn (o (K.side c.2.1 (fun _ => false) c.2.2)) x.2)) := fun c =>
    (h.continuous_mk c).comp (continuous_fst.update c.2.2 ((continuous_turn _).comp continuous_snd))
  -- the interval through a point, run through in the direction of the orientation
  obtain ⟨g, hg⟩ := h.exists_continuousMap (Z := C(unitInterval, N))
    (f := fun p => ⟨fun t => ψ (p.move (turn (o (p.side false)) t)),
      (hm p.1).comp (Continuous.prodMk_right p.2)⟩)
    (fun c => ContinuousMap.continuous_of_continuous_uncurry _ (hm c)) fun p q hpq => by
      obtain ⟨b, -, hm, ho⟩ := hturn hpq
      ext t
      change ψ (p.move _) = ψ (q.move _)
      rw [hm, ho, turn_xor]
  -- the height with respect to the orientation
  obtain ⟨s, hs⟩ := h.exists_continuousMap (Z := unitInterval)
    (f := fun p => turn (o (p.side false)) p.height)
    (fun c => (continuous_turn (o (K.side c.2.1 (fun _ => false) c.2.2))).comp
      (continuous_apply c.2.2 : Continuous fun x : Cube c.1 => x c.2.2)) fun p q hpq => by
      obtain ⟨b, hb, -, ho⟩ := hturn hpq
      rw [hb, ho, ← turn_xor, Bool.xor_comm]
  have hg' : ∀ p t, g (ψ p) t = ψ (p.move (turn (o (p.side false)) t)) := fun p t =>
    congrFun (congrArg DFunLike.coe (hg p)) t
  have hmid : ∀ p, g (ψ p) half = ψ (p.move half) := fun p => by rw [hg', turn_half]
  have hY : ∀ z, g z half ∈ ψ '' {p | p.height = half} := fun z => by
    obtain ⟨p, rfl⟩ := h.isQuotientMap.surjective z
    exact ⟨p.move half, p.height_move half, (hmid p).symm⟩
  refine ⟨{
    toFun := fun z => (⟨g z half, hY z⟩, s z)
    invFun := fun w => g w.1 w.2
    left_inv := fun z => ?_
    right_inv := ?_
    continuous_toFun := ((g.continuous.eval_const half).subtype_mk hY).prodMk s.continuous
    continuous_invFun := (g.continuous.comp (continuous_subtype_val.comp continuous_fst)).eval
      continuous_snd }, hmid⟩
  · obtain ⟨p, rfl⟩ := h.isQuotientMap.surjective z
    change g (g (ψ p) half) (s (ψ p)) = ψ p
    rw [hmid, hg', hs, MarkedPoint.move_move]
    exact congrArg ψ ((congrArg p.move (turn_turn _ _)).trans p.move_height)
  · rintro ⟨⟨_, p, hp, rfl⟩, t⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · change g (g (ψ p) t) half = ψ p
      rw [hg', hmid, MarkedPoint.move_move, ← show p.height = half from hp, p.move_height]
    · change s (g (ψ p) t) = t
      rw [hg', hs, MarkedPoint.height_move]
      exact turn_turn _ _

/-- The hyperplanes are two-sided when the bundle is a product. -/
theorem hyperplanesTwoSided (e : N ≃ₜ (ψ '' {p | p.height = half}) × unitInterval)
    (he : ∀ p, ((e (ψ p)).1 : N) = ψ (p.move half)) : K.HyperplanesTwoSided := by
  intro a haa
  let f : N → unitInterval := fun z => (e z).2
  have hf : Continuous f := continuous_snd.comp e.continuous
  -- the ends of the intervals of the bundle are the ends of the intervals of the product
  have hend : ∀ p : K.MarkedPoint, p.height = 0 ∨ p.height = 1 →
      f (ψ p) = 0 ∨ f (ψ p) = 1 := fun p hp => by
    let F : unitInterval → unitInterval := fun t => f (ψ (p.move t))
    have hF : Continuous F :=
      hf.comp ((h.continuous_mk p.1).comp (continuous_const.update p.1.2.2 continuous_id))
    have hFi : Injective F := fun s t hst => h.injective_move p <| e.injective <|
      Prod.ext (Subtype.ext (by rw [he, he, MarkedPoint.move_move, MarkedPoint.move_move])) hst
    have hFs : Surjective F := fun s => by
      obtain ⟨q, hq⟩ := h.isQuotientMap.surjective (e.symm ((e (ψ p)).1, s))
      have h1 : e (ψ q) = ((e (ψ p)).1, s) := by rw [hq, e.apply_symm_apply]
      obtain ⟨b, hb⟩ := h.exists_move_eq
        (show ψ (q.move half) = ψ (p.move half) by rw [← he, ← he, h1])
      have h3 := hb q.height
      rw [MarkedPoint.move_move, MarkedPoint.move_move, MarkedPoint.move_height] at h3
      exact ⟨turn b q.height, by simp only [F, f, ← h3, h1]⟩
    obtain ⟨u, hu⟩ := hFs 0
    obtain ⟨v, hv⟩ := hFs 1
    rw [← p.move_height]
    change F p.height = 0 ∨ F p.height = 1
    rcases hF.strictMono_of_inj_boundedOrder' hFi with hm | hm <;> rcases hp with hp | hp <;>
      rw [hp]
    · exact Or.inl (le_antisymm ((hm.monotone unitInterval.nonneg').trans_eq hu)
        unitInterval.nonneg')
    · exact Or.inr (le_antisymm unitInterval.le_one'
        (hv.symm.trans_le (hm.monotone unitInterval.le_one')))
    · exact Or.inr (le_antisymm unitInterval.le_one'
        (hv.symm.trans_le (hm.antitone unitInterval.nonneg')))
    · exact Or.inl (le_antisymm ((hm.antitone unitInterval.le_one').trans_eq hu)
        unitInterval.nonneg')
  have hfa : f (ψ a.point) = f (ψ a.reverse.point) :=
    isPreconnected_connectedComponentIn.constant_of_mapsTo (toFinite {0, 1}).isDiscrete
      hf.continuousOn (fun z hz => by
        obtain ⟨p, hp, rfl⟩ := connectedComponentIn_subset _ _ hz
        exact hend p hp) (mem_connectedComponentIn (point_mem_boundary a))
      (h.mem_connectedComponentIn_iff.2 haa)
  have h1 : a.reverse.point = a.point.move (endPoint !a.2) :=
    congrArg (Sigma.mk _) (funext fun j => by
      rw [Subsingleton.elim j 0]
      exact (update_self (β := fun _ : Fin 1 => unitInterval) 0 (endPoint !a.2) _).symm)
  have h2 : ψ a.point = ψ a.reverse.point := e.injective (Prod.ext (Subtype.ext (by
    rw [he, he, h1, MarkedPoint.move_move])) hfa)
  have h3 : a.point.height = endPoint !a.2 :=
    h.injective_move a.point ((congrArg ψ a.point.move_height).trans (h2.trans (congrArg ψ h1)))
  exact Bool.not_ne_self a.2 (StandardCube.endPoint_injective h3).symm

end IsHyperplaneBundle

end CubeComplex
