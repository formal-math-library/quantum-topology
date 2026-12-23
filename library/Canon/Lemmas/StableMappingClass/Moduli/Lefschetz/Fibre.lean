/-
The fibres of a family of model curves in which nodes open.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.TotalSpace
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Glued

/-!
# The model curves as fibres

The model curve at a parameter maps to the total space over the ball.  Its image is the fibre, and
the only points that are identified are the two branches of a node.

## Main definitions

* `fibrePoint L q b u`: the point of the models over the parameters given by a point of a model
  over `b`.
* `CoverDiscs.fibrePart`, `CoverDiscs.plumbingIncl`: the map of the model curve to the total space.

## Main results

* `CoverDiscs.plumbingIncl_eq_iff`: which points are identified.
* `CoverDiscs.range_plumbingIncl`.
-/

open Set Metric Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section Points

variable {c N n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (L : V ≃L[ℂ] Param c N n)

/-- The point of the models over the parameters given by a point of a model over `b`. -/
def fibrePoint : Cut c N → V → ℂ → V × ℂ
  | .inl _, b, u => (b, u)
  | .inr (k, false), b, u => nodePoint L k b u (nodeSmoothing L k b / u)
  | .inr (k, true), b, u => nodePoint L k b (nodeSmoothing L k b / u) u

variable {L}

/-- The model of a disc does not depend on the smoothing of the nodes. -/
theorem partOf_pieceSource (w : Param c N n) (s : Cut c N) :
    partOf (pieceSource w s) = partOf s := by
  rcases s with j | ⟨k, e⟩ <;> rfl

/-- The point lies over `b` and keeps the radius. -/
theorem fibrePoint_spec {q : Cut c N} {b : V} {u : ℂ} (hu : u ∈ pieceRoom (L b) q) :
    partBase L (partOf q) (fibrePoint L q b u) = b ∧
      partRadius L (partOf q) (fibrePoint L q b u) = pieceRadius (L b) q u := by
  rcases q with j | ⟨k, e⟩
  · exact ⟨rfl, rfl⟩
  · have h : u * (nodeSmoothing L k b / u) = nodeSmoothing L k b := by
      rcases hu with ht | ⟨hu, -⟩
      · rw [show nodeSmoothing L k b = 0 from ht, zero_div, mul_zero]
      · exact mul_div_cancel₀ _ hu
    cases e
    · exact ⟨partBase_nodePoint h, partRadius_nodePoint k b _ _⟩
    · refine ⟨partBase_nodePoint (by rw [mul_comm, h]), (partRadius_nodePoint k b _ _).trans ?_⟩
      rw [add_comm (_ / _)]
      rfl

/-- The point agrees with the gluing maps. -/
theorem fibrePoint_toPiece (b : V) (s : Cut c N) (z : ℂ) :
    fibrePoint L (pieceSource (L b) s) b (toPiece (L b) s z) = toPart L s b z := by
  rcases s with j | ⟨k, _ | _⟩
  · rfl
  · simp [pieceSource, toPiece, fibrePoint, toPart, nodeSmoothing_apply, nodeValue_apply]
  · by_cases ht : ((L b).2.1 k).2 = 0
    · simp [pieceSource, toPiece, fibrePoint, toPart, nodeSmoothing_apply, nodeValue_apply, ht]
    · simp [pieceSource, toPiece, fibrePoint, toPart, nodeSmoothing_apply, nodeValue_apply, ht,
        div_div_cancel₀ ht]

/-- Every point of the models over the parameters comes from a model over its parameter. -/
theorem exists_fibrePoint (p : Part c N) (y : V × ℂ) : ∃ q u, partOf q = p ∧
    u ∈ pieceRoom (L (partBase L p y)) q ∧ fibrePoint L q (partBase L p y) u = y := by
  rcases p with j | k
  · exact ⟨.inl j, y.2, rfl, trivial, rfl⟩
  · have ht := nodeSmoothing_partBase (L := L) k y
    have hy := nodePoint_partBase (L := L) k y
    set b := partBase L (.inr k) y
    by_cases h0 : nodeSmoothing L k y.1 = 0
    · refine ⟨.inr (k, true), y.2, rfl,
        Or.inl (by rw [← nodeSmoothing_apply, ht, h0, zero_mul]), ?_⟩
      rw [h0, zero_mul] at ht
      rw [h0] at hy
      simp only [fibrePoint]
      rwa [ht, zero_div]
    · refine ⟨.inr (k, false), nodeSmoothing L k y.1, rfl, Or.inr ⟨h0, rfl⟩, ?_⟩
      simp only [fibrePoint]
      rwa [ht, mul_div_cancel_left₀ _ h0]

/-- The two coordinates at a node can be read off. -/
theorem nodePoint_eq_iff {k : Fin N} {b : V} {u v u' v' : ℂ} :
    nodePoint L k b u v = nodePoint L k b u' v' ↔ u = u' ∧ v = v' := by
  refine ⟨fun h => ⟨?_, congrArg Prod.snd h⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  simpa using congrArg (fun y : V × ℂ => nodeSmoothing L k y.1) h

/-- **Two points of the models over `b` give the same point only at a node.** -/
theorem fibrePoint_eq_iff {q q' : Cut c N} {b : V} {u u' : ℂ} (hu : u ∈ pieceRoom (L b) q)
    (hu' : u' ∈ pieceRoom (L b) q') (hq : partOf q = partOf q') :
    fibrePoint L q b u = fibrePoint L q' b u' ↔ (q = q' ∧ u = u') ∨
      ∃ k e, q = .inr (k, e) ∧ q' = .inr (k, !e) ∧ ((L b).2.1 k).2 = 0 ∧ u = 0 ∧ u' = 0 := by
  have htrue : ∀ {k u}, u ∈ pieceRoom (L b) (.inr (k, true)) → nodeSmoothing L k b = 0 :=
    fun h => h.resolve_right fun h' => Bool.noConfusion h'.2
  rcases q with j | ⟨k, e⟩ <;> rcases q' with j' | ⟨k', e'⟩ <;>
    simp only [partOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hq
  · subst hq
    simp [fibrePoint]
  · subst hq
    cases e <;> cases e' <;> simp only [fibrePoint, nodePoint_eq_iff]
    · simp +contextual
    · simp [htrue hu', ← nodeSmoothing_apply, eq_comm (a := 0) (b := u')]
    · simp [htrue hu, ← nodeSmoothing_apply, eq_comm (a := 0) (b := u'), and_comm]
    · simp +contextual

/-- The point depends analytically on the point of the model. -/
theorem analyticAt_fibrePoint {q : Cut c N} {b : V} {u : ℂ} (hu : u ∈ pieceRoom (L b) q) :
    AnalyticAt ℂ (fibrePoint L q b) u := by
  rcases q with j | ⟨k, e⟩
  · exact analyticAt_const.prod analyticAt_id
  · have hd : AnalyticAt ℂ (fun u => nodeSmoothing L k b / u) u := by
      rcases hu with ht | ⟨hu, -⟩
      · simp only [show nodeSmoothing L k b = 0 from ht, zero_div]
        exact analyticAt_const
      · exact analyticAt_const.div analyticAt_id hu
    have hp : ∀ {f h : ℂ → ℂ}, AnalyticAt ℂ f u → AnalyticAt ℂ h u →
        AnalyticAt ℂ (fun u => nodePoint L k b (f u) (h u)) u := fun hf hh =>
      (analyticAt_const.add ((hf.sub analyticAt_const).smul analyticAt_const)).prod hh
    cases e
    exacts [hp analyticAt_id hd, hp hd analyticAt_id]

variable (L) in
/-- The coordinate of the model over a parameter, on the models over the parameters. -/
def fibreCoord : Cut c N → V × ℂ →L[ℂ] ℂ
  | .inr (k, false) => (nodeSmoothing L k).comp (ContinuousLinearMap.fst ℂ V ℂ)
  | _ => ContinuousLinearMap.snd ℂ V ℂ

/-- The coordinate recovers the point of the model. -/
@[simp]
theorem fibreCoord_fibrePoint (q : Cut c N) (b : V) (u : ℂ) :
    fibreCoord L q (fibrePoint L q b u) = u := by
  rcases q with j | ⟨k, _ | _⟩
  exacts [rfl, nodeSmoothing_nodePoint k b u (nodeSmoothing L k b / u), rfl]

end Points

namespace CoverDiscs

variable {g n d : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)
  {L : (Fin d → ℂ) ≃L[ℂ] Param F.crit C.nodes n} (hL : ∀ b ∈ unitBall d, ‖L b‖ < 1 / 8)

/-- A point of the models over `b`, among the models over the ball. -/
def fibrePart (b : unitBall d) (y : F.pieces (L b)) : F.parts L :=
  ⟨F.ofPlace (partOf (mem_iUnion.1 y.2).choose) (fibrePoint L (mem_iUnion.1 y.2).choose b
      (y - F.shift (mem_iUnion.1 y.2).choose)), ofPlace_mem_parts (by
    have h := (mem_iUnion.1 y.2).choose_spec
    obtain ⟨e₁, e₂⟩ := fibrePoint_spec h.1
    exact ⟨by rw [e₁]; exact b.2, by rw [e₂]; exact h.2⟩)⟩

include hL in
/-- The point in a given model. -/
theorem fibrePart_eq {b : unitBall d} {y : F.pieces (L b)} {q : Cut F.crit C.nodes}
    (hq : (y : ℂ) - F.shift q ∈ pieceDom (L b) q) :
    (F.fibrePart b y : (Fin d → ℂ) × ℂ) =
      F.ofPlace (partOf q) (fibrePoint L q b (y - F.shift q)) := by
  obtain rfl := piece_unique (hL _ b.2) hq (mem_iUnion.1 y.2).choose_spec
  rfl

/-- The map of the model curve over `b` to the total space. -/
def plumbingIncl (b : unitBall d) (x : F.Carrier (L b) (hL _ b.2)) : (F.plumbing hL).Space :=
  Sum.elim (fun a => (F.plumbing hL).inl (b, a))
    (fun y => (F.plumbing hL).inr (F.fibrePart b y.1)) x.val

/-- The map on the core. -/
theorem plumbingIncl_ofCore (b : unitBall d) (a : F.core) :
    F.plumbingIncl hL b (F.ofCore (L b) (hL _ b.2) a) = (F.plumbing hL).inl (b, a) :=
  rfl

/-- The map on the models. -/
theorem plumbingIncl_ofPiece (b : unitBall d) (y : F.pieces (L b)) :
    F.plumbingIncl hL b (F.ofPiece (L b) (hL _ b.2) y) =
      (F.plumbing hL).inr (F.fibrePart b y) := by
  by_cases hy : y ∈ (F.model (L b) (hL _ b.2)).V
  · rw [ofPiece, (F.model _ _).inr_of_mem hy]
    obtain ⟨s, hs⟩ := (F.model (L b) (hL _ b.2)).τ_mem y hy
    refine (F.plumbing hL).inl_eq_inr_iff.2 ⟨⟨s, hs⟩, Subtype.ext ?_⟩
    have hy' := (F.model (L b) (hL _ b.2)).σ_τ y hy
    set x := (F.model (L b) (hL _ b.2)).τ y
    have hσ := F.gluingMap_eq (L b) (hL _ b.2) hs
    have hq := (F.gluingMap_mem_edge (L b) (hL _ b.2) hs).1
    change F.gluingMap (L b) (hL _ b.2) x = y at hy'
    rw [hy'] at hσ hq
    rw [F.fibrePart_eq hL hq, partOf_pieceSource, hσ, add_sub_cancel_left, fibrePoint_toPiece]
    exact F.partMap_eq hL (x := (b, x)) hs
  · rw [ofPiece, (F.model _ _).inr_of_notMem hy]
    rfl

/-- At a node that is not smoothed the distinguished point of each branch is its centre. -/
theorem specialPiece_keptNode {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) (k : F.keptNode w)
    (e : Bool) : (F.specialPiece w hw (.inr (k.1, e)) : ℂ) = F.shift (.inr (k.1, e)) := by
  cases e <;> simp [specialPiece, specialValue, pieceSource, halfPow, k.2]

/-- Two points of the models over `b` are identified only at a node. -/
theorem fibrePart_eq_iff {b : unitBall d} {y y' : F.pieces (L b)} :
    F.fibrePart b y = F.fibrePart b y' ↔ y = y' ∨ ∃ (k : F.keptNode (L b)) (e : Bool),
      y = F.specialPiece (L b) (hL _ b.2) (.inr (k.1, e)) ∧
        y' = F.specialPiece (L b) (hL _ b.2) (.inr (k.1, !e)) := by
  obtain ⟨q, hq⟩ := mem_iUnion.1 y.2
  obtain ⟨q', hq'⟩ := mem_iUnion.1 y'.2
  constructor
  · intro h
    have h' := congrArg (fun y : F.parts L => (y : (Fin d → ℂ) × ℂ)) h
    simp only [F.fibrePart_eq hL hq, F.fibrePart_eq hL hq'] at h'
    have hmem : ∀ {q : Cut F.crit C.nodes} {u : ℂ}, u ∈ pieceDom (L b) q →
        F.toPlace (partOf q) (F.ofPlace (partOf q) (fibrePoint L q b u)) ∈
          F.partDom L (partOf q) := fun hu => by
      rw [toPlace_ofPlace]
      obtain ⟨e₁, e₂⟩ := fibrePoint_spec hu.1
      exact ⟨by rw [e₁]; exact b.2, by rw [e₂]; exact hu.2⟩
    have hp : partOf q = partOf q' := part_unique hL (hmem hq) (by rw [h']; exact hmem hq')
    have h'' := congrArg (F.toPlace (partOf q)) h'
    rw [toPlace_ofPlace, hp, toPlace_ofPlace] at h''
    rcases (fibrePoint_eq_iff hq.1 hq'.1 hp).1 h'' with ⟨rfl, hu⟩ | ⟨k, e, rfl, rfl, ht, hu, hu'⟩
    · exact Or.inl (Subtype.ext (sub_left_injective hu))
    · refine Or.inr ⟨⟨k, ht⟩, e, Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [F.specialPiece_keptNode (hL _ b.2) ⟨k, ht⟩]
        exact sub_eq_zero.1 hu
      · rw [F.specialPiece_keptNode (hL _ b.2) ⟨k, ht⟩]
        exact sub_eq_zero.1 hu'
  · rintro (rfl | ⟨k, e, rfl, rfl⟩)
    · rfl
    · have h0 : ∀ e, (F.specialPiece (L b) (hL _ b.2) (.inr (k.1, e)) : ℂ) -
          F.shift (.inr (k.1, e)) ∈ pieceDom (L b) (.inr (k.1, e)) := fun e => by
        rw [F.specialPiece_keptNode (hL _ b.2) k, sub_self]
        refine ⟨Or.inl k.2, ?_⟩
        simpa [pieceRadius] using ((Param.norm_node_lt (hL _ b.2) k.1).1).trans (by norm_num)
      refine Subtype.ext ?_
      rw [F.fibrePart_eq hL (h0 e), F.fibrePart_eq hL (h0 !e)]
      refine congrArg (F.ofPlace (.inr k.1)) ((fibrePoint_eq_iff (h0 e).1 (h0 !e).1 rfl).2
        (Or.inr ⟨k.1, e, rfl, rfl, k.2, ?_, ?_⟩)) <;>
      rw [F.specialPiece_keptNode (hL _ b.2) k, sub_self]

/-- A point of the model curve is in a model, or in the core and not glued to a model. -/
theorem exists_ofPiece_or_ofCore {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
    (x : F.Carrier w hw) : (∃ y, F.ofPiece w hw y = x) ∨
      ∃ a : F.core, (∀ s, (a : C.carrier) ∉ F.collar s) ∧ F.ofCore w hw a = x := by
  obtain ⟨a | y, rfl⟩ := (F.model w hw).surjective_proj x
  · by_cases ha : ∃ s, (a : C.carrier) ∈ F.collar s
    · exact Or.inl ⟨_, (F.model w hw).inr_σ ha⟩
    · exact Or.inr ⟨a, not_exists.1 ha, rfl⟩
  · exact Or.inl ⟨y, rfl⟩

/-- **The map of the model curve identifies exactly the two branches of every node.** -/
theorem plumbingIncl_eq_iff (hF : ∃ f P r, F.Normalises f P r) (b : unitBall d)
    (x y : F.Carrier (L b) (hL _ b.2)) : F.plumbingIncl hL b x = F.plumbingIncl hL b y ↔
      (F.curve (L b) hF (hL _ b.2)).toGlued x = (F.curve (L b) hF (hL _ b.2)).toGlued y := by
  refine Iff.trans ?_ toGlued_eq_iff.symm
  constructor
  · intro h
    have hne : ∀ (a : F.core) (y : F.pieces (L b)), (∀ s, (a : C.carrier) ∉ F.collar s) →
        F.plumbingIncl hL b (F.ofCore (L b) (hL _ b.2) a) ≠
          F.plumbingIncl hL b (F.ofPiece (L b) (hL _ b.2) y) := fun a y ha h => by
      rw [plumbingIncl_ofPiece, plumbingIncl_ofCore] at h
      obtain ⟨s, hs⟩ := ((F.plumbing hL).inl_eq_inr_iff.1 h).1
      exact ha s hs
    rcases F.exists_ofPiece_or_ofCore (hL _ b.2) x with ⟨u, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases F.exists_ofPiece_or_ofCore (hL _ b.2) y with ⟨v, rfl⟩ | ⟨a', ha', rfl⟩
    · rw [plumbingIncl_ofPiece, plumbingIncl_ofPiece] at h
      rcases (F.fibrePart_eq_iff hL).1 ((F.plumbing hL).inr_injective h) with rfl | ⟨k, e, rfl, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨(F.keptEquiv (L b)).symm k, ?_⟩
        change s((F.node (L b) (hL _ b.2) _).1, (F.node (L b) (hL _ b.2) _).2) = _
        simp only [node, Equiv.apply_symm_apply]
        cases e
        exacts [rfl, Sym2.eq_swap]
    · exact absurd h.symm (hne a' u ha')
    · exact absurd h (hne a v ha)
    · exact Or.inl (congrArg (F.ofCore (L b) (hL _ b.2))
        (congrArg Prod.snd ((F.plumbing hL).inl_injective h)))
  · rintro (rfl | ⟨l, hl⟩)
    · rfl
    · have h : F.plumbingIncl hL b (F.node (L b) (hL _ b.2) l).1 =
          F.plumbingIncl hL b (F.node (L b) (hL _ b.2) l).2 := by
        simp only [node, specialPoint, plumbingIncl_ofPiece]
        exact congrArg _ ((F.fibrePart_eq_iff hL).2 (Or.inr ⟨_, false, rfl, rfl⟩))
      rcases Sym2.eq_iff.1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h, h.symm]

/-- The image of the model curve is the fibre. -/
theorem range_plumbingIncl (b : unitBall d) :
    range (F.plumbingIncl hL b) = F.plumbingProj hL ⁻¹' {(b : Fin d → ℂ)} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a | y, rfl⟩ := (F.model (L b) (hL _ b.2)).surjective_proj x
    · rfl
    · obtain ⟨q, hq⟩ := mem_iUnion.1 y.2
      obtain ⟨e₁, e₂⟩ := fibrePoint_spec hq.1
      change F.plumbingProj hL (F.plumbingIncl hL b (F.ofPiece (L b) (hL _ b.2) y)) = b
      have hp := F.fibrePart_eq hL hq
      rw [plumbingIncl_ofPiece, plumbingProj_inr, F.partsBase_eq hL (p := partOf q), hp,
        toPlace_ofPlace, e₁]
      rw [hp, toPlace_ofPlace]
      exact ⟨by rw [e₁]; exact b.2, by rw [e₂]; exact hq.2⟩
  · obtain ⟨a | y, rfl⟩ := (F.plumbing hL).surjective_proj x
    · obtain rfl : a.1 = b := Subtype.ext hx
      exact ⟨F.ofCore _ _ a.2, rfl⟩
    · obtain ⟨p, hp⟩ := F.exists_part y
      have hb : partBase L p (F.toPlace p y) = b := by
        rw [← F.partsBase_eq hL hp, ← F.plumbingProj_inr hL]
        exact hx
      obtain ⟨q, u, rfl, hu, he⟩ := exists_fibrePoint (L := L) p (F.toPlace p y)
      rw [hb] at hu he
      have hr := (fibrePoint_spec hu).2
      rw [he] at hr
      have hq : u ∈ pieceDom (L b) q := ⟨hu, hr ▸ hp.2⟩
      refine ⟨F.ofPiece _ _ ⟨F.shift q + u, shift_add_mem hq⟩, ?_⟩
      rw [plumbingIncl_ofPiece]
      refine congrArg (F.plumbing hL).inr (Subtype.ext ?_)
      rw [F.fibrePart_eq hL (q := q) (by simpa using hq), add_sub_cancel_left, he, ofPlace_toPlace]

end CoverDiscs

end StableMappingClass.Moduli
