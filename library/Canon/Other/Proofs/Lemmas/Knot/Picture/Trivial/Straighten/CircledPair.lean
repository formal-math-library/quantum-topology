import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CircleMotion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CrossinglessPair
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.PresentedPair
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FreeCircle

/-!
# Descending arcs beside the same arcs and a circle

Descending arcs, and arcs directed and numbered like them with a descending circle among them,
have codes that come by one list of strips from crossingless codes that join the ends alike, one
of them with a free circle: the circle moves to the middle of the picture, where it meets nothing.

## Main results

* `Canon.Link.IsTangleIn.addFreeCircle`;
* `Canon.Link.CircledArcs.havePresentations_alike`.
-/

noncomputable section

open Set Function

namespace Canon

namespace VirtualTangleDiagram

variable {m : ℕ}

/-- A free circle goes along a strip. -/
private theorem IsStripStep.addFreeCircle {D D' : VirtualTangleDiagram m}
    {B : VirtualTangleDiagram (m + m)} (h : D'.IsStripStep D B) :
    D'.addFreeCircle.IsStripStep D.addFreeCircle B := by
  obtain ⟨hd, hiso⟩ := h
  have hin : (fun i => (ArcCode.stripFamily D.addFreeCircle B i).isInward) =
      fun i => (ArcCode.stripFamily D B i).isInward := funext fun i => by fin_cases i <;> rfl
  refine ⟨hin ▸ hd, hiso.addFreeCircle.trans ?_⟩
  have key : ∀ (s : ∀ i, Fin (ArcCode.attachHoles m i) → Bool)
      (hs : (fun i => (ArcCode.stripFamily D B i).isInward) = s)
      (hd' : (ArcCode.attach m).IsDirected s D'.isInward)
      (h' : ∀ i, (ArcCode.stripFamily D.addFreeCircle B i).isInward = s i),
      VirtualTangleDiagram.IsIso
        ((ArcCode.attach m).orientedFill hd (ArcCode.stripFamily D B) fun _ => rfl).addFreeCircle
        ((ArcCode.attach m).orientedFill hd' (ArcCode.stripFamily D.addFreeCircle B) h') := by
    rintro _ rfl hd' h'
    exact (ArcCode.orientedFill_isIso_addFreeCircle hd (i₀ := 0) rfl fun i hi => by
      fin_cases i
      · exact absurd rfl hi
      · rfl).symm
  exact key _ hin.symm _ fun _ => rfl

/-- A free circle goes along a chain of strips. -/
private theorem IsStripChain.addFreeCircle {D D' : VirtualTangleDiagram m}
    {Bs : List (VirtualTangleDiagram (m + m))} (h : IsStripChain D Bs D') :
    IsStripChain D.addFreeCircle Bs D'.addFreeCircle := by
  induction h with
  | nil h => exact .nil h.addFreeCircle
  | cons h hD₁ _ ih => exact .cons h.addFreeCircle (isPlanar_addFreeCircle.2 hD₁) ih

end VirtualTangleDiagram

namespace Link

variable {L M : Link} {c : ℝ × ℝ} {r : ℝ} {o : Fin L.numComponents}
  {ι : Fin M.numComponents → Fin L.numComponents}

section AddCircle

variable (hall : ∀ i, i = o ∨ ∃ k, ι k = i) (hcurve : ∀ k, L.curve (ι k) = M.curve k)
  (hdisj : ∀ k s u, M.shadow k s ≠ L.shadow o u)
  (hinj : ∀ s u, L.shadow o s = L.shadow o u → ∃ n : ℤ, u = s + n)

private theorem shadow_eq_of_curve_eq {k : Fin M.numComponents} {i : Fin L.numComponents}
    (h : L.curve i = M.curve k) : L.shadow i = M.shadow k :=
  funext fun s => congrArg (fun P : EuclideanSpace ℝ (Fin 3) => (P 0, P 1)) (congrFun h s)

include hall hcurve hdisj hinj in
/-- A link with one more circle, seen as a simple closed curve apart from the others, is in
general position if those are. -/
theorem IsGeneric.of_addCircle (himm : ∀ s, deriv (L.shadow o) s ≠ 0)
    (hM : M.IsGeneric) : L.IsGeneric := by
  have hsh : ∀ k, L.shadow (ι k) = M.shadow k := fun k => shadow_eq_of_curve_eq (hcurve k)
  have hcase : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → p = q ∨
        (∃ k, ι k = p.1) ∧ ∃ k, ι k = q.1 := by
    rintro ⟨i, s⟩ ⟨j, u⟩ hs hu h
    rcases hall i with rfl | ⟨k, rfl⟩ <;> rcases hall j with hj | ⟨l, rfl⟩
    · subst hj
      obtain ⟨n, hn⟩ := hinj s u h
      have h1 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
        constructor <;> linarith [hs.1, hs.2, hu.1, hu.2]
      obtain rfl : n = 0 := by
        have h2 : (-1 : ℤ) < n := by exact_mod_cast h1.1
        have h3 : n < 1 := by exact_mod_cast h1.2
        omega
      exact .inl (Prod.ext rfl (by simpa using hn.symm))
    · exact absurd (h.trans (congrFun (hsh l) u)).symm (hdisj l u s)
    · subst hj
      exact absurd ((congrFun (hsh k) s).symm.trans h) (hdisj k s u)
    · exact .inr ⟨⟨k, rfl⟩, l, rfl⟩
  refine ⟨fun i t => ?_, fun p q v hp hq hv h₁ h₂ => ?_, fun p q hp hq hne h => ?_⟩
  · rcases hall i with rfl | ⟨k, rfl⟩
    · exact himm t
    · exact hsh k ▸ hM.immersed k t
  · rcases hcase p q hp hq h₁ with h | ⟨⟨k, hk⟩, l, hl⟩
    · exact .inl h
    rcases hcase p v hp hv h₂ with h | ⟨-, n, hn⟩
    · exact .inr (.inl h)
    obtain ⟨i, a⟩ := p; obtain ⟨j, b⟩ := q; obtain ⟨j', b'⟩ := v
    dsimp only at hk hl hn h₁ h₂ hp hq hv
    subst hk hl hn
    rw [hsh, hsh] at h₁ h₂
    exact (hM.double (k, a) (l, b) (n, b') hp hq hv h₁ h₂).imp
      (fun h => congrArg (Prod.map ι id) h)
      (Or.imp (fun h => congrArg (Prod.map ι id) h) fun h => congrArg (Prod.map ι id) h)
  · rcases hcase p q hp hq h with h' | ⟨⟨k, hk⟩, l, hl⟩
    · exact absurd h' hne
    obtain ⟨i, a⟩ := p; obtain ⟨j, b⟩ := q
    dsimp only at hk hl h hp hq ⊢
    subst hk hl
    rw [hsh, hsh] at h ⊢
    exact hM.transverse (k, a) (l, b) hp hq (fun e => hne (congrArg (Prod.map ι id) e)) h

include hall hcurve hdisj hinj in
/-- A circle inside the disc, seen as a simple closed curve apart from the other components, is a
free circle of the code. -/
theorem IsTangleIn.addFreeCircle {m : ℕ} {T : VirtualTangleDiagram m}
    {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {rim : Fin m → PictureEnd} {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hne : ∀ k, ι k ≠ o) (hin : ∀ s, L.shadow o s ∈ openRoundDisc c r)
    (hT : M.IsTangleIn c r T point ends rim circle) :
    L.IsTangleIn c r T.addFreeCircle point ends rim (Fin.snoc circle (range (L.curve o))) := by
  have hsh : ∀ k, L.shadow (ι k) = M.shadow k := fun k => shadow_eq_of_curve_eq (hcurve k)
  have hp := hT.isPiece
  have hoP : ∀ x u, L.shadow o u ≠ point x := fun x u => by
    obtain ⟨-, a, -, -, ha, -⟩ :=
      (show M.IsSlotList (point x) (ends x) from hp.isHoleList x)
    rw [← ha]
    exact (hdisj _ _ _).symm
  refine ⟨⟨hp.proper, fun x => ?_, ⟨fun j => ?_, fun i s hs => ?_, hp.isRimList.2.2⟩,
    fun i j s t hs hst => ?_, hp.arc_arc, hp.arc_flag, fun x hx => ?_, ?_, ?_⟩,
    hT.isPositive_eq, hT.isInward_eq⟩
  · obtain ⟨hk, ⟨k, s⟩, ⟨l, u⟩, positive, hu, hw, hz, hcr, hpos, honly, hlist⟩ :=
      (show M.IsSlotList (point x) (ends x) from hp.isHoleList x)
    dsimp only at hu hw hz hcr hpos honly hlist
    refine ⟨hk, (ι k, s), (ι l, u), positive, ?_⟩
    simp only [hsh, hcurve]
    refine ⟨hu, hw, hz, hcr, hpos, fun i t hi => ?_, hlist⟩
    rcases hall i with rfl | ⟨n, rfl⟩
    · exact absurd hi (hoP x t)
    · rw [hcurve]
      exact honly n t (hsh n ▸ hi)
  · obtain ⟨k, s, hs, hne', hflag⟩ := hp.isRimList.1 j
    refine ⟨ι k, s, (congrFun (hcurve k) s).trans hs, ?_⟩
    simp only [radialSpeed, hsh]
    exact ⟨hne', hflag⟩
  · rcases hall i with rfl | ⟨k, rfl⟩
    · exact absurd hs (hin s : _ < r ^ 2).ne
    · obtain ⟨j, hj⟩ := hp.isRimList.2.1 k s (hsh k ▸ hs)
      exact ⟨j, hj.trans (congrFun (hcurve k) s).symm⟩
  · rcases hall i with rfl | ⟨k, rfl⟩ <;> rcases hall j with hj | ⟨l, rfl⟩
    · subst hj
      obtain ⟨n, rfl⟩ := hinj s t hst
      exact ((L.periodic _).int_mul n s).symm.trans (by rw [mul_one])
    · exact absurd (hst.trans (congrFun (hsh l) t)).symm (hdisj l t s)
    · subst hj
      exact absurd ((congrFun (hsh k) s).symm.trans hst) (hdisj k s t)
    · rw [hcurve, hcurve]
      exact hp.simple k l s t (hsh k ▸ hs) (by rw [← hsh, ← hsh]; exact hst)
  · obtain ⟨k, s, δ, hδ, hs, he, hs', he', hmid⟩ := hp.runsThrough x hx
    refine ⟨ι k, s, δ, hδ, ?_⟩
    simp only [hsh, hcurve]
    exact ⟨hs, he, hs', he', hmid⟩
  · refine Fin.snoc_injective_iff.2 ⟨hp.circle_injective, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨k, hk, -⟩ := hp.range_circle.subset ⟨x, rfl⟩
    obtain ⟨s, hs⟩ := (hx.symm.trans hk).subset ⟨0, rfl⟩
    exact hdisj k s 0 (congrArg (fun P : EuclideanSpace ℝ (Fin 3) => (P 0, P 1)) hs)
  · show range (Fin.snoc (α := fun _ => Set (EuclideanSpace ℝ (Fin 3))) circle _) = _
    rw [Fin.range_snoc, hp.range_circle]
    ext X
    constructor
    · rintro (rfl | ⟨k, rfl, hk⟩)
      · refine ⟨o, rfl, fun s => ⟨hin s, fun h => ?_⟩⟩
        obtain ⟨x, hx⟩ := mem_iUnion.1 h
        exact hoP x s hx
      · exact ⟨ι k, congrArg range (hcurve k).symm, fun s => hsh k ▸ hk s⟩
    · rintro ⟨i, rfl, hi⟩
      rcases hall i with rfl | ⟨k, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨k, congrArg range (hcurve k), fun s => hsh k ▸ hi s⟩

end AddCircle

/-- The ends round the rim are those of the link without a component over the open disc. -/
private theorem IsRimList.without {i : Fin L.numComponents} {k : ℕ} {e : Fin k → PictureEnd}
    (hi : ∀ s, L.shadow i s ∈ openRoundDisc c r) (he : L.IsRimList c r e) :
    (L.without i).IsRimList c r e := by
  refine ⟨fun j => ?_, fun l s => he.2.1 (L.withoutIndex i l) s, he.2.2⟩
  obtain ⟨l, s, hs, hne, hflag⟩ := he.1 j
  have hl : l ≠ i := fun h => by
    obtain ⟨θ, -, -, hθ⟩ := he.2.2
    have h1 : L.shadow l s = (c.1 + r * Real.cos (θ j), c.2 + r * Real.sin (θ j)) := by
      rw [← hθ j, ← hs]
      rfl
    have h2 : L.sqDist c l s < r ^ 2 := h ▸ hi s
    rw [sqDist, h1] at h2
    nlinarith [Real.cos_sq_add_sin_sq (θ j)]
  obtain ⟨n, rfl⟩ := L.exists_withoutIndex hl
  exact ⟨n, s, hs, hne, hflag⟩

namespace CircledArcs

variable {L' : Link} {m k : ℕ}

/-- A numbering of the ends in which the two of each arc are neighbours, in their order. -/
private theorem exists_pairing (σ : Fin k ≃ Fin m × Bool) :
    ∃ p : Equiv.Perm (Fin k),
      DescendingArcs.IsUnlinked (fun x => ((p (σ.symm x) : ℕ) : ℝ)) ∧
      ∀ i l, (σ i).1 = (σ l).1 → i < l → p i < p l := by
  obtain rfl : k = m * 2 := by simpa using Fintype.card_congr σ
  let f : Fin m → Bool ≃ Fin 2 := fun j =>
    if σ.symm (j, false) < σ.symm (j, true) then finTwoEquiv.symm
    else finTwoEquiv.symm.trans (Equiv.swap 0 1)
  let p : Equiv.Perm (Fin (m * 2)) :=
    σ.trans (((Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight f)).trans
      ((Equiv.sigmaEquivProd _ _).trans finProdFinEquiv))
  have hp : ∀ x, (p (σ.symm x) : ℕ) = 2 * (x.1 : ℕ) + (f x.1 x.2 : ℕ) := fun x => by
    simp [p, finProdFinEquiv]
    ring
  have hf : ∀ j b, ((f j b : ℕ) : ℝ) ≤ 1 := fun j b => by
    exact_mod_cast Nat.le_of_lt_succ (f j b).isLt
  refine ⟨p, fun j j' hne => ?_, fun i l hj hil => ?_⟩
  · simp only [mem_uIcc, hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h0 : ∀ j b, (0 : ℝ) ≤ (f j b : ℕ) := fun _ _ => Nat.cast_nonneg _
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
      exact iff_of_false
        (by rintro (g | g) <;> linarith [g.1, g.2, hf j false, hf j true, h0 j' false])
        (by rintro (g | g) <;> linarith [g.1, g.2, hf j false, hf j true, h0 j' true])
    · have h1 : ((j' : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      exact iff_of_false
        (by rintro (g | g) <;> linarith [g.1, g.2, h0 j false, h0 j true, hf j' false])
        (by rintro (g | g) <;> linarith [g.1, g.2, h0 j false, h0 j true, hf j' true])
  · obtain ⟨⟨j, b⟩, rfl⟩ := σ.symm.surjective i
    obtain ⟨⟨j', b'⟩, rfl⟩ := σ.symm.surjective l
    simp only [Equiv.apply_symm_apply] at hj
    subst hj
    rw [Fin.lt_def, hp, hp]
    have hcases : b = false ∧ b' = true ∨ b = true ∧ b' = false := by
      cases b <;> cases b'
      exacts [absurd hil (lt_irrefl _), .inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, absurd hil (lt_irrefl _)]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [f, hil, finTwoEquiv]
    · simp [f, hil.not_gt, finTwoEquiv]

open VirtualTangleDiagram in
/-- **Arcs beside the same arcs and a circle.** If the arcs of two links are numbered and directed
alike at the rims, one with a descending circle among them, the codes over the disc have
presentations that are joined alike. -/
theorem havePresentations_alike (A : L.DescendingArcs c r m) (A' : L'.CircledArcs c r m)
    (hL : L.IsGeneric) (hL' : L'.IsGeneric) {T T' : VirtualTangleDiagram k}
    {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
    {point' : Fin T'.numCrossings → ℝ × ℝ} {ends' : Fin T'.numCrossings → Fin 4 → PictureEnd}
    {e e' : Fin k → PictureEnd} {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {circle' : Fin T'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hT : L.IsTangleIn c r T point ends e circle)
    (hT' : L'.IsTangleIn c r T' point' ends' e' circle') (σ : Fin k ≃ Fin m × Bool)
    (hσ : ∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2))
    (hσ' : ∀ i, e' i =
      ((L'.without A'.circle).curve (A'.arcs.comp (σ i).1) (A'.arcs.endParam (σ i)), (σ i).2)) :
    T.HavePresentations AreAlikeJoined T' := by
  obtain ⟨p, hlink, hord⟩ := exists_pairing σ
  have hbelow : ∀ i l, i ≠ l → (p i < p l ↔ l < i) →
      A.legBelow σ i l = A'.arcs.legBelow σ i l := fun i l hne hiff => by
    have hj : (σ i).1 ≠ (σ l).1 := fun h => by
      rcases lt_or_gt_of_ne hne with g | g
      · exact (hiff.1 (hord i l h g)).not_gt g
      · exact ((hiff.2 g).trans (hord l i h.symm g)).false
    simp [DescendingArcs.legBelow, DescendingArcs.legTable, hj]
  have hL₁ : (L'.without A'.circle).IsGeneric := hL'.sublink
  obtain ⟨D₀, D₀', D, D', Bs, hD₀, hD₀', hc₀, hc₀', hf₀, hf₀', hin, hedge, hedge', hBs, hchain,
      hchain', hS, r₁, δ, F₀, e₀, point₁, ends₁, circle₁, hr₁0, hr₁, hF₀, hgen₀, hD', hδ, hδr,
      hclear⟩ :=
    A.exists_straightened_pair A'.arcs hL hL₁ hT.isPiece.isRimList
      (hT'.isPiece.isRimList.without A'.mem_open) σ σ hσ hσ' (fun _ => rfl) p hlink hlink hbelow
  obtain ⟨r₂, F, eF, hr₂0, hr₂, hF, hrest, hsmall, hsimple, himm⟩ :=
    A'.exists_circleMotion hF₀ hr₁0 hr₁ hδ
  set V := F.link (τ := 1) ⟨zero_le_one, le_rfl⟩
  set M := F₀.link (τ := 1) ⟨zero_le_one, le_rfl⟩
  let ι : Fin M.numComponents → Fin V.numComponents := fun i =>
    eF (L'.withoutIndex A'.circle (e₀.symm i))
  have hVsh : ∀ i s, V.shadow i s = F.plane i (1, s) := fun i s =>
    congrFun (CurveFamily.link_shadow _ i) s
  have hcurve : ∀ i, V.curve (ι i) = M.curve i := fun i => funext fun s => by
    obtain ⟨hp, hz⟩ := hrest (e₀.symm i) s
    have hi : e₀ (e₀.symm i) = i := e₀.apply_symm_apply i
    replace hp := hp.trans (congrArg (fun j => F₀.plane j (1, s)) hi)
    replace hz := hz.trans (congrArg (fun j => F₀.height j (1, s)) hi)
    have h1 : V.shadow (ι i) s = M.shadow i s :=
      (hVsh _ s).trans (hp.trans (congrFun (CurveFamily.link_shadow _ i) s).symm)
    ext x
    fin_cases x
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
    · exact ((CurveFamily.link_height _ (ι i) s).trans hz).trans
        (CurveFamily.link_height _ i s).symm
  have hall : ∀ i, i = eF A'.circle ∨ ∃ l, ι l = i := fun i => by
    obtain ⟨i, rfl⟩ := eF.surjective i
    rcases eq_or_ne i A'.circle with rfl | hi
    · exact .inl rfl
    obtain ⟨l, rfl⟩ := L'.exists_withoutIndex hi
    exact .inr ⟨e₀ l, congrArg (fun j => eF (L'.withoutIndex A'.circle j))
      (e₀.symm_apply_apply l)⟩
  have hsmall' : ∀ s, V.shadow (eF A'.circle) s ∈ openRoundDisc c δ := fun s =>
    hVsh _ s ▸ hsmall s
  have hdisj : ∀ i s u, M.shadow i s ≠ V.shadow (eF A'.circle) u := fun i s u he =>
    hclear i s (he ▸ hsmall' u)
  have hinj : ∀ s u, V.shadow (eF A'.circle) s = V.shadow (eF A'.circle) u → ∃ n : ℤ, u = s + n :=
    fun s u he => hsimple s u ((hVsh _ s).symm.trans (he.trans (hVsh _ u)))
  have hgen : V.IsGeneric := IsGeneric.of_addCircle hall hcurve hdisj hinj
    (fun s h => himm s ((CurveFamily.deriv_link_shadow _ _ s).symm.trans h)) hgen₀
  have hV := IsTangleIn.addFreeCircle hall hcurve hdisj hinj
    (fun i h => L'.withoutIndex_ne _ _ (eF.injective h))
    (fun s => lt_trans (hsmall' s) (pow_lt_pow_left₀ hδr hδ.le two_ne_zero)) hD'
  refine ⟨D₀, D₀'.addFreeCircle, D, D'.addFreeCircle, Bs, hD₀, isPlanar_addFreeCircle.2 hD₀',
    hc₀, hc₀', hin, ⟨?_, fun i => ?_⟩, hBs, hchain, hchain'.addFreeCircle, hS.moveEquiv hL hT,
    hF.moveEquiv hL' hr₂0.le hr₂ hgen hT' hV⟩
  · show D₀.numFreeCircles + (D₀'.numFreeCircles + 1) = 1
    rw [hf₀, hf₀']
  · obtain ⟨i, rfl⟩ := p.surjective i
    obtain ⟨⟨j, b⟩, rfl⟩ := σ.symm.surjective i
    show ∃ x, D₀.edge _ = _ ∧ D₀'.edge _ = _
    cases b
    · exact ⟨_, hedge j, hedge' j⟩
    · exact ⟨_, (congrArg D₀.edge (hedge j).symm).trans (D₀.edge_edge _),
        (congrArg D₀'.edge (hedge' j).symm).trans (D₀'.edge_edge _)⟩

end CircledArcs

end Link

end Canon

end
