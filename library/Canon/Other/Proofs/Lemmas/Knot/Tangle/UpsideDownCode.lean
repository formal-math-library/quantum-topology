import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Reflected
import Canon.Other.Proofs.Lemmas.Knot.Tangle.EdgeLabellings
import Canon.Other.Proofs.Lemmas.Knot.Tangle.UpsideDown

/-!
# The code of a sliced diagram upside down

It is the code reflected in a line, with every strand reversed, crossings numbered from the other
end.
-/

open Matrix

namespace Canon.SlicedTangle

universe u

variable {κ : Type u}

lemma crossingSigns_upsideDown (w : List (Slice κ (NoCoupon κ))) :
    crossingSigns (w.reverse.map Slice.upsideDown) = (crossingSigns w).reverse.map (!·) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx : crossingSigns [x.upsideDown] = (crossingSigns [x]).reverse.map (!·) := by
      obtain ⟨l, g, r⟩ := x
      cases g with
      | coupon box => exact box.elim
      | crossing a b o =>
        obtain ⟨a, p⟩ := a
        obtain ⟨b, q⟩ := b
        cases p <;> cases q <;> cases o <;> rfl
      | _ => rfl
    simp only [crossingSigns, List.reverse_cons, List.map_append, List.flatMap_append,
      List.map_cons, List.map_nil, List.flatMap_cons, List.reverse_append, List.flatMap_nil,
      List.append_nil] at ih hx ⊢
    rw [ih, hx]

lemma firstSlot_swap (a b : TangleEnd κ) (o : Bool) :
    firstSlot b a (!o) = 3 - firstSlot a b o := by
  obtain ⟨_, p⟩ := a
  obtain ⟨_, q⟩ := b
  cases p <;> cases q <;> cases o <;> rfl

/-- Upside down, the matrix of a slice is transposed. -/
lemma transpose_labelMatrix (l r : List (TangleEnd κ)) (g : Generator κ (NoCoupon κ))
    (f : Fin 4 → Bool) :
    (Slice.labelMatrix ⟨l, g, r⟩ f)ᵀ =
      match g with
      | .crossing a b o => crossingMatrix l r b a (firstSlot b a (!o)) fun s => f (2 - s)
      | .cup a => capMatrix l r a
      | .cap a => cupMatrix l r a
      | .coupon box => nomatch box := by
  cases g with
  | coupon box => exact box.elim
  | crossing a b o =>
    funext g h
    show crossingMatrix l r a b _ f h g = crossingMatrix l r b a _ _ g h
    have key : ∀ (k : Fin 4) (j : Fin 2), 2 - (![3, 0] j - (3 - k)) = ![2, 1] j - k ∧
        2 - (![2, 1] j - (3 - k)) = ![3, 0] j - k := by decide
    simp only [crossingMatrix, firstSlot_swap]
    refine if_congr ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁.symm, h₃.trans ?_, h₂.trans ?_⟩,
      fun ⟨h₁, h₂, h₃⟩ => ⟨h₁.symm, h₃.trans ?_, h₂.trans ?_⟩⟩ rfl rfl <;>
      funext j <;> simp [key _ j]
  | cup a =>
    funext g h
    exact if_congr (and_congr_left' eq_comm) rfl rfl
  | cap a =>
    funext g h
    exact if_congr (and_congr_left' eq_comm) rfl rfl

/-- Upside down, the matrix of a word is transposed, the crossings numbered from the other end. -/
theorem wordMatrix_upsideDown : ∀ {t u : List (TangleEnd κ)}
    (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u) (i i' : ℕ)
    (F F' : ℕ → Fin 4 → Bool),
    (∀ j < (crossingSigns w).length, ∀ s,
      F' (i' + j) s = F (i + ((crossingSigns w).length - 1 - j)) (2 - s)) →
    wordMatrix (w.reverse.map Slice.upsideDown) h.upsideDown i' F' = (wordMatrix w h i F)ᵀ
  | t, u, [], h, i, i', F, F', _ => by
    cases h
    exact Matrix.transpose_one.symm
  | t, u, ⟨l, g, r⟩ :: w, h, i, i', F, F', hF => by
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    set x : Slice κ (NoCoupon κ) := ⟨l, g, r⟩ with hx
    have hlen : (crossingSigns (x :: w)).length =
        x.crossingSigns.length + (crossingSigns w).length := by simp [crossingSigns]
    have hud : (crossingSigns (w.reverse.map Slice.upsideDown)).length =
        (crossingSigns w).length := by
      rw [crossingSigns_upsideDown, List.length_map, List.length_reverse]
    show wordMatrix _ _ _ _ = (x.labelMatrix (F i) * _)ᵀ
    rw [Matrix.transpose_mul, ← wordMatrix_upsideDown w h₂ (i + x.crossingSigns.length) i' F F'
      fun j hj s => by rw [hF j (by omega) s, show i + ((crossingSigns (x :: w)).length - 1 - j) =
        i + x.crossingSigns.length + ((crossingSigns w).length - 1 - j) by omega]]
    have hxp : IsPath x.tgt [x.upsideDown] x.src := ⟨x.src_upsideDown, x.tgt_upsideDown⟩
    have hsplit := wordMatrix_append _ _ h₂.upsideDown hxp (h₂.upsideDown.append hxp) i' F'
    have hlist : (x :: w).reverse.map Slice.upsideDown =
        w.reverse.map Slice.upsideDown ++ [x.upsideDown] := by simp
    have hcongr : ∀ {w₁ w₂ : List (Slice κ (NoCoupon κ))} (_ : w₁ = w₂) (h₁ : IsPath u w₁ x.src)
        (h₂' : IsPath u w₂ x.src),
        wordMatrix w₁ h₁ i' F' = wordMatrix w₂ h₂' i' F' := by
      rintro w₁ w₂ rfl h₁ h₂'
      rfl
    rw [hcongr hlist _ (h₂.upsideDown.append hxp), hsplit, hud]
    refine congrArg (_ * ·) ?_
    show _ = (Slice.labelMatrix ⟨l, g, r⟩ (F i))ᵀ
    rw [transpose_labelMatrix]
    cases g with
    | coupon box => exact box.elim
    | crossing a b o =>
      refine (Matrix.mul_one _).trans ?_
      refine congrArg (crossingMatrix l r b a (firstSlot b a (!o))) (funext fun s => ?_)
      have h1 : x.crossingSigns.length = 1 := rfl
      rw [hF _ (by omega) s, show i + ((crossingSigns (x :: w)).length - 1 -
        (crossingSigns w).length) = i by omega]
    | cup a =>
      exact Matrix.mul_one _
    | cap a =>
      exact Matrix.mul_one _

lemma linkDiagram_edge (d : SlicedTangle κ (NoCoupon κ) [] []) :
    let p := (PartialCode.initial ([] : List (TangleEnd κ))).addWord d.slices d.isPath
    ∃ hc : d.linkDiagram.numCrossings = p.1,
      d.linkDiagram.numFreeCircles = p.2.2.1 ∧
      (∀ c, d.linkDiagram.isPositive c = p.2.1 (finCongr hc c)) ∧
      ∀ x, p.2.2.2.1 (Sum.inl (Prod.map (finCongr hc) _root_.id x)) =
        Sum.inl (Prod.map (finCongr hc) _root_.id (d.linkDiagram.edge x)) := by
  intro p
  suffices key : ∀ D : VirtualTangleDiagram _, D = d.code → ∃ hc : D.numCrossings = p.1,
      D.numFreeCircles = p.2.2.1 ∧ (∀ c, D.isPositive c = p.2.1 (finCongr hc c)) ∧
      ∀ x, p.2.2.2.1 (Sum.inl (Prod.map (finCongr hc) _root_.id x)) =
        Sum.inl (Prod.map (finCongr hc) _root_.id (D.toLinkDiagram.edge x)) from key _ rfl
  intro D hD
  unfold code at hD
  split at hD
  rename_i c sgn m σ heq
  have hp : p = ⟨c, sgn, m, σ⟩ := heq
  rw [hp]
  subst hD
  refine ⟨rfl, rfl, fun _ => rfl, fun x => ?_⟩
  rcases hx : σ.1 (Sum.inl x) with y | y | y
  · show σ.1 (Sum.inl x) = _
    rw [hx]
    refine congrArg Sum.inl ?_
    show y = Equiv.sumEmpty _ (Fin 0)
      (Sum.map _root_.id (stripBoundaryEquiv 0 0) (σ.1 (Sum.inl x)))
    rw [hx]
    rfl
  · exact y.elim0
  · exact y.elim0

/-- A code is that of another reflected and reversed, crossings numbered from the other end, when
their signs and weights correspond so. -/
lemma isIso_reflect_reverse {D E : LinkDiagram} (p q : PartialCode ([] : List (TangleEnd κ)) [])
    (hc : D.numCrossings = p.1) (hf : D.numFreeCircles = p.2.2.1)
    (hs : ∀ c, D.isPositive c = p.2.1 (finCongr hc c))
    (he : ∀ x, p.2.2.2.1 (Sum.inl (Prod.map (finCongr hc) _root_.id x)) =
      Sum.inl (Prod.map (finCongr hc) _root_.id (D.edge x)))
    (hc' : E.numCrossings = q.1) (hf' : E.numFreeCircles = q.2.2.1)
    (hs' : ∀ c, E.isPositive c = q.2.1 (finCongr hc' c))
    (he' : ∀ x, q.2.2.2.1 (Sum.inl (Prod.map (finCongr hc') _root_.id x)) =
      Sum.inl (Prod.map (finCongr hc') _root_.id (E.edge x)))
    (sp : List.ofFn p.2.1 = (List.ofFn q.2.1).reverse.map (!·))
    (hw : ∀ F F' : ℕ → Fin 4 → Bool,
      (∀ j < q.1, ∀ s, F' j s = F (q.1 - 1 - j) (2 - s)) → p.weight F' = q.weight F) :
    D.IsIso E.reflect.reverse := by
  obtain ⟨c, sign, n, σ⟩ := p
  obtain ⟨c', sign', n', τ⟩ := q
  change D.numCrossings = c at hc
  change E.numCrossings = c' at hc'
  subst hc hc'
  have hn : D.numCrossings = E.numCrossings := by simpa using congrArg List.length sp
  let ρ : Fin D.numCrossings ≃ Fin E.numCrossings := (finCongr hn).trans Fin.revPerm
  let r : Fin 4 ≃ Fin 4 := Equiv.subLeft 2
  have hρ : ∀ i, (ρ i : ℕ) = E.numCrossings - 1 - i := fun i => by simp [ρ]; omega
  obtain ⟨hfree, hedge⟩ := PartialCode.eq_of_weight_eq
    (⟨D.numCrossings, sign, n, σ⟩ : PartialCode ([] : List (TangleEnd κ)) [])
    ⟨E.numCrossings, sign', n', τ⟩ ρ r fun F F' hF => hw F F' fun j hj s => by
      have := hF ⟨j, hj.trans_eq hn.symm⟩ s
      rw [hρ] at this
      exact this
  refine ⟨hf.trans (hfree.trans hf'.symm), ρ, fun i => ?_, fun x => ?_⟩
  · have h := congrArg (fun l => l[(i : ℕ)]?) sp
    simp only [List.getElem?_map] at h
    rw [List.getElem?_ofFn, dif_pos i.2, List.getElem?_reverse (by simp; omega),
      List.getElem?_ofFn, dif_pos (by simp; omega)] at h
    simp only [Option.map_some, Option.some.injEq] at h
    show (!E.isPositive (ρ i)) = D.isPositive i
    rw [show D.isPositive i = sign i from hs i, show E.isPositive (ρ i) = sign' (ρ i) from hs' _, h]
    refine congrArg (fun i => !sign' i) (Fin.ext ?_)
    simp [hρ]
  · have key := hedge _ _ (he x)
    have hneg : ∀ s : Fin 4, -(s + 2) = 2 - s ∧ -(2 - s) - 2 = s := by decide
    have key' : E.edge (ρ x.1, 2 - x.2) = (ρ (D.edge x).1, 2 - (D.edge x).2) :=
      Sum.inl_injective ((he' (ρ x.1, 2 - x.2)).symm.trans key)
    have hr := E.reflect_edge (ρ x.1, x.2 + 2)
    simp only [Prod.map, _root_.id, (hneg _).1] at hr
    rw [key'] at hr
    refine Eq.trans ?_ (congrArg (fun y => (y.1, y.2 - 2)) hr).symm
    exact Prod.ext rfl (hneg _).2.symm

/-- The diagram of a sliced diagram upside down is that of the sliced diagram reflected in a line
and reversed. -/
theorem linkDiagram_upsideDown_isIso (d : SlicedTangle κ (NoCoupon κ) [] []) :
    d.upsideDown.linkDiagram.IsIso d.linkDiagram.reflect.reverse := by
  obtain ⟨hc, hf, hs, he⟩ := linkDiagram_edge d.upsideDown
  obtain ⟨hc', hf', hs', he'⟩ := linkDiagram_edge d
  refine isIso_reflect_reverse _ _ hc hf hs he hc' hf' hs' he' ?_ fun F F' hF => ?_
  · rw [PartialCode.ofFn_sign_addWord, PartialCode.ofFn_sign_addWord]
    simp only [PartialCode.initial, List.ofFn_zero, List.nil_append]
    exact crossingSigns_upsideDown _
  · have hlen := congrArg List.length
      (PartialCode.ofFn_sign_addWord d.slices d.isPath (PartialCode.initial []))
    simp only [List.length_ofFn, List.length_append] at hlen
    rw [show (PartialCode.initial ([] : List (TangleEnd κ))).1 = 0 from rfl, Nat.zero_add] at hlen
    rw [hlen] at hF
    rw [PartialCode.weight_addWord, PartialCode.weight_addWord, PartialCode.weight_initial,
      PartialCode.weight_initial]
    have hM := wordMatrix_upsideDown d.slices d.isPath 0 0 F F' fun j hj s => by
      simpa using hF j hj s
    funext g
    show ∑ g', _ *
        wordMatrix (d.slices.reverse.map Slice.upsideDown) d.isPath.upsideDown 0 F' g' g =
      ∑ g', _ * wordMatrix d.slices d.isPath 0 F g' g
    simp only [hM, transpose_apply]
    exact Finset.sum_congr rfl fun g' _ => by
      rw [show g' = g from funext fun i => i.elim0]

end Canon.SlicedTangle
