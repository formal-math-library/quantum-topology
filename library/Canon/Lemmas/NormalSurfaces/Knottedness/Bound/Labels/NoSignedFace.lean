/-
A least labelling has no signed face with parallels above.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Parallel

/-!
# Least labellings without signed faces

Take a property of sets of points that passes to subsets and to the sheet above, and suppose that
the band discs with this property given by signed faces of the flows of a least labelling and of
its others, for both coorientations, have parallels above all their points. Of such faces take one
with fewest points. It is named alike throughout, say all named, and so is the copy above it. If
that copy is named it is again such a face with less room above. If not, exchanging the names of
the face and the copy keeps the numbers of every type and lessens the defect at each frontier side
by one, changing no other. So there is no signed face with the property.

## Main results

* `PatternedComplex.Pattern.IsLabelFace.not`: a face for the others.
* `PatternedComplex.Pattern.IsLabelling.exists_totalDefect_lt`: the exchange.
* `PatternedComplex.Pattern.IsLeastLabelling.not_isLabelFace`: no signed face.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s ℓ : Point P.count → Bool} {p₀ : Point P.count}

/-- The others cut the surface alike. -/
theorem labelCut_not : P.labelCut s (fun q => !ℓ q) = P.labelCut s ℓ :=
  Equiv.ext fun q => by simp only [labelCut, cutPerm_apply, labelFlow_not, neg_eq_zero]

/-- A face for a labelling is one for the others. -/
theorem inLabelFace_not {q : Point P.count} :
    P.InLabelFace s (fun r => !ℓ r) p₀ q ↔ P.InLabelFace s ℓ p₀ q := by
  rw [InLabelFace, labelCut_not]

/-- A face for a labelling has as many points as one for the others. -/
theorem faceSize_not : P.faceSize s (fun r => !ℓ r) p₀ = P.faceSize s ℓ p₀ :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => inLabelFace_not)

/-- A signed face for a labelling is one for the others. -/
theorem IsLabelFace.not (hf : P.IsLabelFace s ℓ p₀) : P.IsLabelFace s (fun q => !ℓ q) p₀ :=
  IsSignedFace.map hf id (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => by rw [show cutPerm P.gluePoint P.gluePoint_gluePoint
      (P.labelFlow s fun q => !ℓ q) = cutPerm P.gluePoint P.gluePoint_gluePoint
      (P.labelFlow s ℓ) from labelCut_not]; rfl)
    (fun _ _ _ _ e => e) (fun _ _ e => e)
    (fun x _ => by rw [id_eq, labelFlow_not, neg_eq_zero]) (fun _ _ _ e => e)
    (hf.sign.symm.imp (fun hn x hx => by rw [id_eq, labelFlow_not]; have := hn x hx; omega)
      fun hp x hx => by rw [id_eq, labelFlow_not]; have := hp x hx; omega)

/-- A labelling or its others has no negative value on a signed face. -/
theorem IsLabelFace.exists_nonneg (hf : P.IsLabelFace s ℓ p₀) :
    ∃ m, (m = ℓ ∨ m = fun q => !ℓ q) ∧ P.IsLabelFace s m p₀ ∧
      (∀ q, P.InLabelFace s m p₀ q → 0 ≤ P.labelFlow s m q) ∧
      P.faceSize s m p₀ = P.faceSize s ℓ p₀ := by
  rcases hf.sign with hp | hn
  · exact ⟨ℓ, .inl rfl, hf, hp, rfl⟩
  · refine ⟨_, .inr rfl, hf.not, fun q hq => ?_, faceSize_not⟩
    have := hn q (inLabelFace_not.1 hq)
    rw [labelFlow_not]
    omega

/-- The points of the copy above a face. -/
private def InUpperCopy (P : C.Pattern) (s ℓ : Point P.count → Bool) (p₀ q : Point P.count) :
    Prop :=
  ∃ a, P.InLabelFace s ℓ p₀ a ∧ P.upperMate s a = q

open Classical in
/-- The names exchanged on a face and on the copy above it. -/
private noncomputable def exchanged (P : C.Pattern) (s ℓ : Point P.count → Bool)
    (p₀ q : Point P.count) : Bool :=
  if P.InLabelFace s ℓ p₀ q ∨ InUpperCopy P s ℓ p₀ q then !ℓ q else ℓ q

/-- The change that a point makes in the names below a gap when it is exchanged. -/
private noncomputable def change (P : C.Pattern) (s ℓ : Point P.count → Bool)
    (p₀ a : Point P.count) (x : Place P.count) : ℤ :=
  open Classical in if P.InLabelFace s ℓ p₀ a ∧ P.upperGap s a = x then -sideSign (s a) else 0

section Exchange

variable {s' : Point P.count → Bool} (hl : P.IsLayer s s' ℓ ℓ p₀ (P.upperMate s))
  (hpar : ∀ q, P.InLabelFace s ℓ p₀ q → P.HasParallelAbove s q)
  (hG : ∀ q, P.InLabelFace s ℓ p₀ q → ℓ q = true)
  (hH : ∀ q, P.InLabelFace s ℓ p₀ q → ℓ (P.upperMate s q) = false)

include hG hH in
/-- The copy is apart from the face. -/
private theorem not_inUpperCopy {q : Point P.count} (hq : P.InLabelFace s ℓ p₀ q) :
    ¬ InUpperCopy P s ℓ p₀ q := fun ⟨a, ha, e⟩ => by
  have h₁ := hH a ha
  rw [e, hG q hq] at h₁
  exact Bool.noConfusion h₁

include hl in
/-- The copy is kept by arcs and flips. -/
private theorem inUpperCopy_arc_flip (q : Point P.count) :
    (InUpperCopy P s ℓ p₀ (P.arc q) ↔ InUpperCopy P s ℓ p₀ q) ∧
      (InUpperCopy P s ℓ p₀ (P.flipPoint q) ↔ InUpperCopy P s ℓ p₀ q) := by
  refine ⟨?_, ?_⟩
  · have : ∀ q, InUpperCopy P s ℓ p₀ q → InUpperCopy P s ℓ p₀ (P.arc q) := fun q ⟨a, ha, e⟩ =>
      ⟨P.arc a, inLabelFace_arc.2 ha, (hl.arc a ha).trans (congrArg P.arc e)⟩
    exact ⟨fun e => by simpa only [P.arc_arc] using this _ e, this q⟩
  · have : ∀ q, InUpperCopy P s ℓ p₀ q →
        InUpperCopy P s ℓ p₀ (P.flipPoint q) := fun q ⟨a, ha, e⟩ =>
      ⟨P.flipPoint a, inLabelFace_flipPoint.2 ha, (hl.flip a ha).trans (congrArg P.flipPoint e)⟩
    exact ⟨fun e => by simpa only [P.flipPoint_flipPoint] using this _ e, this q⟩

include hl hpar hG hH in
/-- The exchange keeps the numbers of the types. -/
private theorem typeNumber_exchanged : P.typeNumber (exchanged P s ℓ p₀) = P.typeNumber ℓ := by
  classical
  set A := P.InLabelFace s ℓ p₀
  set τ := P.upperMate s
  let B : Point P.count → Prop := fun q => ∃ a, A a ∧ τ a = q
  let ℓ' : Point P.count → Bool := exchanged P s ℓ p₀
  have hℓ : ∀ q, ℓ' q = if A q ∨ B q then !ℓ q else ℓ q := fun _ => if_congr Iff.rfl rfl rfl
  have hAB : ∀ q, A q → ¬ B q := fun q hq => not_inUpperCopy hG hH hq
  change P.typeNumber ℓ' = _
  funext d T
  let mv : Point P.count → Point P.count := fun q =>
    if hq : A q then τ q else if hq' : B q then hq'.choose else q
  have hmv : ∀ q, (mv q).1 = q.1 ∧ P.curveType (mv q) = P.curveType q ∧ mv (mv q) = q ∧
      ℓ' (mv q) = ℓ q := by
    intro q
    by_cases hq : A q
    · have hB : B (τ q) := ⟨q, hq, rfl⟩
      have hnA : ¬ A (τ q) := fun e => hAB _ e hB
      have hc := hl.injOn _ _ hB.choose_spec.1 hq hB.choose_spec.2
      simp only [mv, dif_pos hq, dif_neg hnA, dif_pos hB, hc, true_and]
      refine ⟨(hpar q hq).upperMate.1, (hpar q hq).upperMate.2.1, ?_⟩
      simp only [hℓ, if_pos (Or.inr hB : A (τ q) ∨ B (τ q)), hG q hq, hH q hq, Bool.not_false]
    by_cases hq' : B q
    · obtain ⟨hca, hce⟩ := hq'.choose_spec
      have hw := (hpar _ hca).upperMate
      rw [show P.upperMate s hq'.choose = q from hce] at hw
      simp only [mv, dif_neg hq, dif_pos hq', dif_pos hca, hce, true_and]
      refine ⟨hw.1.symm, hw.2.1.symm, ?_⟩
      have h₁ := hH _ hca
      rw [hce] at h₁
      simp only [hℓ, if_pos (Or.inl hca : A hq'.choose ∨ B hq'.choose), hG _ hca, h₁,
        Bool.not_true]
    · have hn : ¬ (A q ∨ B q) := not_or.2 ⟨hq, hq'⟩
      simp [mv, hℓ, hq, hq']
  let e : Equiv.Perm (Fin (P.count d)) := Function.Involutive.toPerm
    (fun i => Fin.cast (congrArg P.count (hmv ⟨d, i⟩).1) (mv ⟨d, i⟩).2) (fun i => by
      have hi : (⟨d, Fin.cast (congrArg P.count (hmv ⟨d, i⟩).1) (mv ⟨d, i⟩).2⟩ :
          Point P.count) = mv ⟨d, i⟩ := Point.ext_val (hmv ⟨d, i⟩).1.symm rfl
      refine Fin.ext ?_
      show (mv ⟨d, _⟩).2.1 = i.1
      rw [hi, (hmv ⟨d, i⟩).2.2.1])
  refine (Finset.card_equiv e fun i => ?_).symm
  have hi : (⟨d, e i⟩ : Point P.count) = mv ⟨d, i⟩ := Point.ext_val (hmv ⟨d, i⟩).1.symm rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, (hmv ⟨d, i⟩).2.1,
    (hmv ⟨d, i⟩).2.2.2]

include hl hpar hG hH in
/-- The exchange changes the names below a gap by the points of the face under it. -/
private theorem copiesBelow_exchanged (x : Place P.count) :
    (P.copiesBelow (P.labelWeight (exchanged P s ℓ p₀)) x : ℤ) -
        P.copiesBelow (P.labelWeight ℓ) x = ∑ a : Point P.count, change P s ℓ p₀ a x := by
  classical
  set A := P.InLabelFace s ℓ p₀
  set τ := P.upperMate s
  let B : Point P.count → Prop := fun q => ∃ a, A a ∧ τ a = q
  let ℓ' : Point P.count → Bool := exchanged P s ℓ p₀
  have hℓ : ∀ q, ℓ' q = if A q ∨ B q then !ℓ q else ℓ q := fun _ => if_congr Iff.rfl rfl rfl
  have hAB : ∀ q, A q → ¬ B q := fun q hq => not_inUpperCopy hG hH hq
  let δ := change P s ℓ p₀
  change (P.copiesBelow (P.labelWeight ℓ') x : ℤ) - P.copiesBelow (P.labelWeight ℓ) x =
    ∑ a, δ a x
  let F : Point P.count → ℤ := fun q => if q.1 = x.1 ∧ q.2.1 < x.2.1 then 1 else 0
  have hsum : ∀ w : Point P.count → ℕ,
      P.copiesBelow w x = ∑ q : Point P.count, F q * (w q : ℤ) := by
    intro w
    rw [Fintype.sum_sigma, Finset.sum_eq_single x.1 (fun d _ hd => Finset.sum_eq_zero
      fun i _ => by simp [F, hd]) fun hn => absurd (Finset.mem_univ _) hn, copiesBelow,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by simp [F]
  rw [hsum, hsum, ← Finset.sum_sub_distrib]
  have hw : ∀ q, F q * (P.labelWeight ℓ' q : ℤ) - F q * P.labelWeight ℓ q =
      (if B q then F q else 0) - if A q then F q else 0 := by
    intro q
    by_cases hq : A q
    · simp [hℓ, labelWeight, hq, hAB q hq, hG q hq]
    by_cases hq' : B q
    · obtain ⟨a, ha, e⟩ := hq'
      have := hH a ha
      rw [e] at this
      simp [hℓ, labelWeight, hq, show B q from ⟨a, ha, e⟩, this]
    · simp [hℓ, labelWeight, hq, hq']
  have hmove : ∑ q : Point P.count, (if B q then F q else 0) =
      ∑ a : Point P.count, if A a then F (τ a) else 0 := by
    rw [← Finset.sum_filter (p := B) (f := F),
      ← Finset.sum_filter (p := A) (f := fun a => F (τ a))]
    exact (Finset.sum_bij (fun a _ => τ a) (fun a ha => Finset.mem_filter.2
      ⟨Finset.mem_univ _, a, (Finset.mem_filter.1 ha).2, rfl⟩)
      (fun a ha b hb e => hl.injOn a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 e)
      (fun q hq => by
        obtain ⟨a, ha, e⟩ := (Finset.mem_filter.1 hq).2
        exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, e⟩) fun _ _ => rfl).symm
  rw [Finset.sum_congr rfl fun q _ => hw q, Finset.sum_sub_distrib, hmove,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : A a
  swap
  · simp [δ, change, A, ha]
  obtain ⟨hd, -, hq⟩ := (hpar a ha).upperMate
  simp only [δ, change, A, ha, if_true, true_and, F, show (τ a).1 = a.1 from hd]
  rcases hq with ⟨hsa, hq⟩ | ⟨hsa, hq⟩
  · replace hq : (τ a).2.1 = a.2.1 + 1 := hq
    have hiff : P.upperGap s a = x ↔ a.1 = x.1 ∧ x.2.1 = a.2.1 + 1 := by
      rw [upperGap_of_up hsa]
      exact ⟨fun e => e ▸ ⟨rfl, by simp [Point.place]⟩,
        fun ⟨e₁, e₂⟩ => Place.ext_val e₁ (by simp [Point.place, e₂])⟩
    simp only [hiff, hsa, sideSign, if_true]
    split_ifs <;> omega
  · replace hq : (τ a).2.1 + 1 = a.2.1 := hq
    have hiff : P.upperGap s a = x ↔ a.1 = x.1 ∧ x.2.1 = a.2.1 := by
      rw [upperGap_of_down hsa]
      exact ⟨fun e => e ▸ ⟨rfl, by simp [gapBefore]⟩,
        fun ⟨e₁, e₂⟩ => Place.ext_val e₁ (by simp [gapBefore, e₂])⟩
    simp only [hiff, hsa, sideSign, Bool.false_eq_true, if_false]
    split_ifs <;> omega

include hl hpar hG hH in
/-- The exchange keeps the number of names on a dart. -/
private theorem copiesOn_exchanged (d : Fin C.size) :
    P.copiesOn (P.labelWeight (exchanged P s ℓ p₀)) d = P.copiesOn (P.labelWeight ℓ) d := by
  classical
  set τ := P.upperMate s
  let δ := change P s ℓ p₀
  have hbelow := copiesBelow_exchanged hl hpar hG hH
  have h₁ := hbelow ⟨d, Fin.last _⟩
  have hlast : ∀ w : Point P.count → ℕ, P.copiesBelow w ⟨d, Fin.last _⟩ = P.copiesOn w d :=
    fun w => by
      rw [copiesBelow, copiesOn]
      exact Finset.sum_congr (Finset.filter_true_of_mem fun i _ => i.2) fun _ _ => rfl
  have hz : ∀ a : Point P.count, δ a ⟨d, Fin.last _⟩ = 0 := fun a => by
    refine if_neg fun ⟨ha, e⟩ => ?_
    obtain ⟨hd, -, hq⟩ := (hpar a ha).upperMate
    have hm := (τ a).2.2
    have hc : P.count (τ a).1 = P.count a.1 := congrArg P.count hd
    have e₁ : a.1 = d := (fst_upperGap a).symm.trans (congrArg Sigma.fst e)
    have hc' : P.count a.1 = P.count d := congrArg P.count e₁
    have := a.2.2
    replace hq : s a = true ∧ (τ a).2.1 = a.2.1 + 1 ∨ s a = false ∧ (τ a).2.1 + 1 = a.2.1 := hq
    rcases hq with ⟨hsa, hq⟩ | ⟨hsa, hq⟩
    · rw [upperGap_of_up hsa] at e
      have : a.2.1 + 1 = P.count d := congrArg (fun y : Place P.count => (y.2 : ℕ)) e
      omega
    · rw [upperGap_of_down hsa] at e
      have : a.2.1 = P.count d := congrArg (fun y : Place P.count => (y.2 : ℕ)) e
      omega
  rw [hlast, hlast, Finset.sum_eq_zero fun a _ => hz a] at h₁
  omega

include hpar hG hH in
/-- At most one point of the face has a gap on its upper side. -/
private theorem eq_of_upperGap_eq_face {a b : Point P.count} (ha : P.InLabelFace s ℓ p₀ a)
    (hb : P.InLabelFace s ℓ p₀ b) (e : P.upperGap s a = P.upperGap s b) : a = b := by
  set τ := P.upperMate s
  have hAB : ∀ q, P.InLabelFace s ℓ p₀ q → ¬ InUpperCopy P s ℓ p₀ q := fun q hq =>
    not_inUpperCopy hG hH hq
  by_contra hne
  obtain ⟨hd, -, hq⟩ := (hpar a ha).upperMate
  have hb₁ : b.1 = (τ a).1 := by rw [hd, ← fst_upperGap (s := s) b, ← e, fst_upperGap]
  have hc : P.count b.1 = P.count a.1 := congrArg P.count (hb₁.trans hd)
  refine hAB b hb ⟨a, ha, (Point.ext_val hb₁ ?_).symm⟩
  have hne' : b.2.1 ≠ a.2.1 := fun e' => hne (Point.ext_val (hd ▸ hb₁).symm e'.symm)
  replace hq : s a = true ∧ (τ a).2.1 = a.2.1 + 1 ∨ s a = false ∧ (τ a).2.1 + 1 = a.2.1 := hq
  rcases hq with ⟨hsa, hq⟩ | ⟨hsa, hq⟩
  · rw [upperGap_of_up hsa] at e
    cases hsb : s b
    · rw [upperGap_of_down hsb] at e
      have : a.2.1 + 1 = b.2.1 := congrArg (fun y : Place P.count => (y.2 : ℕ)) e
      omega
    · rw [upperGap_of_up hsb] at e
      have : a.2.1 + 1 = b.2.1 + 1 := congrArg (fun y : Place P.count => (y.2 : ℕ)) e
      omega
  · rw [upperGap_of_down hsa] at e
    cases hsb : s b
    · rw [upperGap_of_down hsb] at e
      have : a.2.1 = b.2.1 := congrArg (fun y : Place P.count => (y.2 : ℕ)) e
      omega
    · rw [upperGap_of_up hsb] at e
      have : a.2.1 = b.2.1 + 1 := congrArg (fun y : Place P.count => (y.2 : ℕ)) e
      omega

end Exchange

/-- **The exchange**: when all of a face is named and none of its parallel copy above, exchanging
their names gives whole curves with the same numbers in every type and less total defect. -/
theorem IsLabelling.exists_totalDefect_lt (h : P.IsLabelling ℓ) (hs : P.IsCoorientation s)
    (hN : P.IsNormal) (hK : P.HasGapDiscs s) (hf : P.IsLabelFace s ℓ p₀)
    (hpos : ∀ q, P.InLabelFace s ℓ p₀ q → 0 ≤ P.labelFlow s ℓ q) {s' : Point P.count → Bool}
    (hl : P.IsLayer s s' ℓ ℓ p₀ (P.upperMate s))
    (hpar : ∀ q, P.InLabelFace s ℓ p₀ q → P.HasParallelAbove s q)
    (hG : ∀ q, P.InLabelFace s ℓ p₀ q → ℓ q = true)
    (hH : ∀ q, P.InLabelFace s ℓ p₀ q → ℓ (P.upperMate s q) = false) :
    ∃ ℓ', P.IsLabelling ℓ' ∧ P.typeNumber ℓ' = P.typeNumber ℓ ∧
      P.totalDefect ℓ' < P.totalDefect ℓ := by
  classical
  have hA := hN.isArcSystem
  set A := P.InLabelFace s ℓ p₀
  let ℓ' : Point P.count → Bool := exchanged P s ℓ p₀
  have htype : P.typeNumber ℓ' = P.typeNumber ℓ := typeNumber_exchanged hl hpar hG hH
  have hℓ' : P.IsLabelling ℓ' := h.of_typeNumber hN (fun q => by
    simp only [ℓ', exchanged, (inUpperCopy_arc_flip hl q).1, inLabelFace_arc, h.arc]) (fun q => by
    simp only [ℓ', exchanged, (inUpperCopy_arc_flip hl q).2, inLabelFace_flipPoint, h.flip]) htype
  refine ⟨ℓ', hℓ', htype, ?_⟩
  -- the change of the points named below a gap
  let δ : Point P.count → Place P.count → ℤ := fun a x =>
    if A a ∧ P.upperGap s a = x then -sideSign (s a) else 0
  have hbelow : ∀ x, (P.copiesBelow (P.labelWeight ℓ') x : ℤ) -
      P.copiesBelow (P.labelWeight ℓ) x = ∑ a, δ a x := fun x =>
    (copiesBelow_exchanged hl hpar hG hH x).trans
      (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl)
  have hone : ∀ a b, A a → A b → P.upperGap s a = P.upperGap s b → a = b := fun a b ha hb =>
    eq_of_upperGap_eq_face hpar hG hH ha hb
  have hon : ∀ d, P.copiesOn (P.labelWeight ℓ') d = P.copiesOn (P.labelWeight ℓ) d :=
    copiesOn_exchanged hl hpar hG hH
  have hnew : ∀ x : Place P.count, C.kind x.1 = .glued →
      P.labelDefect ℓ' x - P.labelDefect ℓ x =
        ∑ a : Point P.count, δ a x + ∑ a : Point P.count, δ a (P.glueGap x) := by
    intro x _
    have := hbelow x
    have := hbelow (P.glueGap x)
    have := hon x.1
    simp only [labelDefect]
    omega
  -- a gap above the face
  have hat : ∀ a, A a → C.kind a.1 = .glued →
      P.labelDefect ℓ' (P.upperGap s a) =
        P.labelDefect ℓ (P.upperGap s a) -
          (if P.labelFlow s ℓ a = 0 then 0 else sideSign (s a)) := by
    intro a ha hk
    have hkx : C.kind (P.upperGap s a).1 = .glued := by rw [fst_upperGap, hk]
    have hgx : P.glueGap (P.upperGap s a) = P.upperGap s (P.gluePoint a) :=
      (upperGap_gluePoint hs hk).symm
    have := hnew _ hkx
    have h₁ : ∑ b : Point P.count, δ b (P.upperGap s a) = -sideSign (s a) := by
      rw [Finset.sum_eq_single a (fun b _ hba => if_neg fun ⟨hb, e⟩ => hba (hone b a hb ha e))
        fun hn => absurd (Finset.mem_univ _) hn]
      exact if_pos ⟨ha, rfl⟩
    have h₂ : ∑ b : Point P.count, δ b (P.glueGap (P.upperGap s a)) =
        if P.labelFlow s ℓ a = 0 then sideSign (s a) else 0 := by
      by_cases h0 : P.labelFlow s ℓ a = 0
      · have hg : A (P.gluePoint a) := (h.inLabelFace_gluePoint hA hs h0).2 ha
        rw [if_pos h0, hgx, Finset.sum_eq_single (P.gluePoint a)
          (fun b _ hba => if_neg fun ⟨hb, e⟩ => hba (hone b _ hb hg e))
          fun hn => absurd (Finset.mem_univ _) hn]
        refine (if_pos ⟨hg, rfl⟩).trans ?_
        rw [hs.glue a hk, sideSign_not]
        omega
      · rw [if_neg h0]
        refine Finset.sum_eq_zero fun b _ => if_neg fun ⟨hb, e⟩ => h0 ?_
        have hrim : P.IsRim A (P.gluePoint a) := by
          refine (isRim_congr (circleSetoid_right _ _ a)).1
            ⟨⟨a, Setoid.refl' _ _, ha⟩, P.gluePoint a, circleSetoid_right _ _ a, fun hg =>
              h0 ((h.inLabelFace_gluePoint_iff hA hs hpos ha).1 hg)⟩
        have hbg := h.eq_of_upperGap_eq_of_face hA hs hK hpos hrim hb (hgx.symm.trans e.symm)
        exact (h.inLabelFace_gluePoint_iff hA hs hpos ha).1 (show A _ from hbg ▸ hb)
    by_cases h0 : P.labelFlow s ℓ a = 0 <;> simp only [h0, if_true, if_false] at h₂ ⊢ <;> omega
  -- so no gap gets more, and a frontier gap less
  have hlow : ∀ a, A a → C.kind a.1 = .glued →
      (P.labelDefect ℓ' (P.upperGap s a)).natAbs ≤ (P.labelDefect ℓ (P.upperGap s a)).natAbs ∧
      (P.labelFlow s ℓ a ≠ 0 → (P.labelDefect ℓ' (P.upperGap s a)).natAbs <
        (P.labelDefect ℓ (P.upperGap s a)).natAbs) := by
    intro a ha hk
    have h₁ := hat a ha hk
    have h₂ := hpos a ha
    have h₃ : P.labelFlow s ℓ a = sideSign (s a) * P.labelDefect ℓ (P.upperGap s a) := if_pos hk
    by_cases h0 : P.labelFlow s ℓ a = 0
    · rw [if_pos h0] at h₁
      exact ⟨by omega, fun hne => absurd h0 hne⟩
    · rw [if_neg h0] at h₁
      revert h₁ h₃
      simp only [sideSign]
      cases s a <;> simp <;> omega
  have hle : ∀ x : Place P.count, C.kind x.1 = .glued →
      (P.labelDefect ℓ' x).natAbs ≤ (P.labelDefect ℓ x).natAbs := by
    intro x hk
    by_cases hx : ∃ a, A a ∧ P.upperGap s a = x
    · obtain ⟨a, ha, rfl⟩ := hx
      exact (hlow a ha (by rwa [fst_upperGap] at hk)).1
    by_cases hg : ∃ a, A a ∧ P.upperGap s a = P.glueGap x
    · obtain ⟨a, ha, e⟩ := hg
      have hka : C.kind a.1 = .glued := by
        rw [← fst_upperGap (s := s) a, e, fst_glueGap, C.kind_glue, hk]
      rw [← labelDefect_glueGap hℓ' x, ← labelDefect_glueGap h x, ← e]
      exact (hlow a ha hka).1
    have := hnew x hk
    rw [Finset.sum_eq_zero fun a _ => if_neg fun e => hx ⟨a, e⟩,
      Finset.sum_eq_zero fun a _ => if_neg fun e => hg ⟨a, e⟩] at this
    omega
  obtain ⟨a, ha, hne⟩ := hf.exists_ne
  have hka : C.kind a.1 = .glued := by_contra fun hk => hne (labelFlow_eq_zero hk)
  refine Finset.sum_lt_sum (fun x hx => hle x (Finset.mem_filter.1 hx).2)
    ⟨P.upperGap s a, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [fst_upperGap, hka]⟩,
      (hlow a ha hka).2 hne⟩

/-- **A least labelling has no signed face with a property** of sets that passes to subsets and
to the sheets above, when the band discs of such faces of its flows and of those of its others
have parallels above. -/
theorem IsLeastLabelling.not_isLabelFace (h : P.IsLeastLabelling ℓ) (hs : P.IsCoorientation s)
    (hN : P.IsNormal) (hK : P.HasGapDiscs s) (hK' : P.HasGapDiscs fun q => !s q)
    (Φ : (Point P.count → Prop) → Prop) (hmono : ∀ A B, (∀ q, A q → B q) → Φ B → Φ A)
    (hband : ∀ t m p, (t = s ∨ t = fun q => !s q) → (m = ℓ ∨ m = fun q => !ℓ q) →
      P.IsLabelFace t m p → (∀ q, P.InLabelFace t m p q → 0 ≤ P.labelFlow t m q) →
      Φ (P.InLabelFace t m p) → ∀ q, P.InLabelFace t m p q → P.HasParallelAbove t q)
    (hmate : ∀ t m p, (t = s ∨ t = fun q => !s q) → (m = ℓ ∨ m = fun q => !ℓ q) →
      P.IsLabelFace t m p → (∀ q, P.InLabelFace t m p q → 0 ≤ P.labelFlow t m q) →
      Φ (P.InLabelFace t m p) → (∀ q, P.InLabelFace t m p q → P.HasParallelAbove t q) →
      Φ fun q => ∃ a, P.InLabelFace t m p a ∧ P.upperMate t a = q)
    (p₀ : Point P.count) (hp₀ : Φ (P.InLabelFace s ℓ p₀)) : ¬ P.IsLabelFace s ℓ p₀ := by
  classical
  intro hf₀
  have hA := hN.isArcSystem
  have hnot : ∀ {u t v : Point P.count → Bool}, (t = u ∨ t = fun q => !u q) →
      (v = t ∨ v = fun q => !t q) → (v = u ∨ v = fun q => !u q) := by
    intro u t v h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp
  have hcoor : ∀ {t}, (t = s ∨ t = fun q => !s q) → P.IsCoorientation t ∧ P.HasGapDiscs t := by
    rintro t (rfl | rfl)
    exacts [⟨hs, hK⟩, ⟨hs.not, hK'⟩]
  have hlst : ∀ {m}, (m = ℓ ∨ m = fun q => !ℓ q) → P.IsLeastLabelling m := by
    rintro m (rfl | rfl)
    exacts [h, h.not]
  let Size : ℕ → Prop := fun n => ∃ t m p, (t = s ∨ t = fun q => !s q) ∧
    (m = ℓ ∨ m = fun q => !ℓ q) ∧ P.IsLabelFace t m p ∧ Φ (P.InLabelFace t m p) ∧
      P.faceSize t m p = n
  have hex : ∃ n, Size n := ⟨_, s, ℓ, p₀, .inl rfl, .inl rfl, hf₀, hp₀, rfl⟩
  set n₀ := Nat.find hex
  have hmin : ∀ {t m p}, (t = s ∨ t = fun q => !s q) → (m = ℓ ∨ m = fun q => !ℓ q) →
      P.IsLabelFace t m p → Φ (P.InLabelFace t m p) → n₀ ≤ P.faceSize t m p :=
    fun ht hm hf hΦ => Nat.find_le ⟨_, _, _, ht, hm, hf, hΦ, rfl⟩
  -- a copy of a smallest face is named alike
  have hpure : ∀ {t t' m m' p ψ}, (t = s ∨ t = fun q => !s q) →
      (t' = s ∨ t' = fun q => !s q) → (m = ℓ ∨ m = fun q => !ℓ q) →
      (m' = ℓ ∨ m' = fun q => !ℓ q) → P.IsLabelFace t m p →
      (∀ q, P.InLabelFace t m p q → 0 ≤ P.labelFlow t m q) → P.faceSize t m p = n₀ →
      P.IsLayer t t' m m' p ψ → Φ (fun q => ∃ a, P.InLabelFace t m p a ∧ ψ a = q) →
      ∀ q, P.InLabelFace t m p q → m' (ψ q) = m' (ψ p) := by
    intro t t' m m' p ψ ht ht' hm hm' hf hp hsize hl hΦ q hq
    by_contra hne
    obtain ⟨p₁, hf₁, hlt, hsub⟩ := hl.exists_smaller (hlst hm).toIsLabelling
      (hlst hm').toIsLabelling hA (hcoor ht).1 (hcoor ht').1 hf hp hq (Setoid.refl' _ p) hne
    have := hmin ht' hm' hf₁ (hmono _ _ hsub hΦ)
    omega
  -- climbing
  have climb : ∀ k t m p, (t = s ∨ t = fun q => !s q) → (m = ℓ ∨ m = fun q => !ℓ q) →
      P.IsLabelFace t m p → (∀ q, P.InLabelFace t m p q → 0 ≤ P.labelFlow t m q) →
      P.faceSize t m p = n₀ → Φ (P.InLabelFace t m p) →
      (∀ q, P.InLabelFace t m p q → m q = true) →
      P.roomAbove t p = k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t m p ht hm hf hp hsize hΦ hG hk
      have hpar := hband t m p ht hm hf hp hΦ
      have himg := hmate t m p ht hm hf hp hΦ hpar
      obtain ⟨t', ht', he, hl⟩ := (hlst hm).toIsLabelling.exists_isLayer_upperMate
        (hcoor ht).1 hN hpar
      have ht'' := hnot ht ht'
      have hsame := hpure ht ht'' hm hm hf hp hsize hl himg
      cases hb : m (P.upperMate t p)
      · obtain ⟨m', hm', htype, hlt⟩ := (hlst hm).toIsLabelling.exists_totalDefect_lt (hcoor ht).1
          hN (hcoor ht).2 hf hp hl hpar hG fun q hq => (hsame q hq).trans hb
        exact absurd ((hlst hm).least m' hm' htype) (not_le.2 hlt)
      · obtain ⟨hf₁, hset, hp₁, hsz⟩ := hl.isLabelFace_image (hlst hm).toIsLabelling
          (hlst hm).toIsLabelling hA (hcoor ht).1 (hcoor ht'').1 hf hp
          fun q hq => (hsame q hq).trans hb
        refine ih _ (hk ▸ ((hpar p (Setoid.refl' _ p)).upperGap_upperMate
          (he p (Setoid.refl' _ p))).2) t' m _ ht'' hm hf₁ hp₁ (hsz.trans hsize)
          (hmono _ _ (fun q hq => (hset q).1 hq) himg) (fun q hq => ?_) rfl
        obtain ⟨a, ha, rfl⟩ := (hset q).1 hq
        exact (hsame a ha).trans hb
  obtain ⟨t, m, p, ht, hm, hf, hΦ₀, hsize⟩ := Nat.find_spec hex
  obtain ⟨m₁, hm₁, hf₁, hp₁, hsz₁⟩ := hf.exists_nonneg
  have hΦ₁ : Φ (P.InLabelFace t m₁ p) := by
    refine hmono _ _ (fun q hq => ?_) hΦ₀
    rcases hm₁ with rfl | rfl
    exacts [hq, inLabelFace_not.1 hq]
  have hm₁' := hnot hm hm₁
  have hl := IsLabelling.isLayer_id (P := P) (s := t) (ℓ := m₁) p
  have hsame := hpure ht (hnot ht (.inr rfl)) hm₁' (hnot hm₁' (.inr rfl)) hf₁ hp₁
    (hsz₁.trans hsize) hl (hmono _ _ (fun q ⟨a, ha, e⟩ => e ▸ ha) hΦ₁)
  cases hb : m₁ p
  · obtain ⟨hf₂, hset, hp₂, hsz₂⟩ := hl.isLabelFace_image (hlst hm₁').toIsLabelling
      (hlst (hnot hm₁' (.inr rfl))).toIsLabelling hA (hcoor ht).1
      (hcoor (hnot ht (.inr rfl))).1 hf₁ hp₁ fun q hq => by
        have := hsame q hq
        simpa [hb] using this
    refine climb _ (fun q => !t q) (fun q => !m₁ q) (id p) (hnot ht (.inr rfl))
      (hnot hm₁' (.inr rfl)) hf₂ hp₂ ((hsz₂.trans hsz₁).trans hsize)
      (hmono _ _ (fun q hq => let ⟨a, ha, e⟩ := (hset q).1 hq; e ▸ ha) hΦ₁) (fun q hq => ?_) rfl
    obtain ⟨a, ha, rfl⟩ := (hset q).1 hq
    have := hsame a ha
    simpa [hb] using this
  · refine climb _ t m₁ p ht hm₁' hf₁ hp₁ (hsz₁.trans hsize) hΦ₁ (fun q hq => ?_) rfl
    have := hsame q hq
    simpa [hb] using this

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
