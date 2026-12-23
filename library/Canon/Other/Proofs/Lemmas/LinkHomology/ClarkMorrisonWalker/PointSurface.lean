import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalEdges
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StackLaws
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StrandPoints

/-!
# Disoriented surfaces read on common points

A family of points, each at one or both ends of a surface between states, meets every cell of
both ends. The surface may have one region for each class of a partition of the points, of degree
the sum of weights of the points in the class. Such surfaces stack by joining the partitions and
adding the weights, and are determined up to homeomorphism by these data and their seams.
-/

noncomputable section

open scoped Classical

namespace Canon.BarNatan

open ComponentData

variable {A N : Type*} [DecidableEq A] [DecidableEq N]

/-- Pieces on labels, two of which are equal or disjoint, are glued by adding those on one
label. -/
theorem amalgamate_singletons {X : Multiset (ComponentData N)}
    (hX : ∀ p ∈ X, (∃ n, p.boundary = {n}) ∧ p.dots = 0) :
    amalgamate X = (X.map (·.boundary)).toFinset.val.map fun b =>
      ⟨b, ((X.filter fun p => p.boundary = b).map (·.degree)).sum, 0⟩ := by
  induction X using Multiset.induction with
  | empty => simp [amalgamate]
  | cons p X ih =>
    obtain ⟨⟨n, hn⟩, hd⟩ := hX p (Multiset.mem_cons_self _ _)
    have hX' : ∀ q ∈ X, (∃ n, q.boundary = {n}) ∧ q.dots = 0 := fun q hq =>
      hX q (Multiset.mem_cons_of_mem hq)
    set S := (X.map (·.boundary)).toFinset
    have hmeet : ∀ b ∈ S, ∀ d : ℤ, Meets p (⟨b, d, 0⟩ : ComponentData N) ↔ b = p.boundary := by
      intro b hb d
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hb)
      obtain ⟨m, hm⟩ := (hX' q hq).1
      simp [meets_iff, hn, hm, eq_comm]
    show amalgamate (p ::ₘ X) = _
    rw [amalgamate, Multiset.foldr_cons, ← amalgamate, ih hX']
    simp only [Multiset.map_cons, Multiset.toFinset_cons]
    change insertComponent p (S.val.map _) = (insert p.boundary S).val.map _
    by_cases hmem : p.boundary ∈ S
    · rw [Finset.insert_eq_of_mem hmem, insertComponent_eq_map, Multiset.map_map]
      · refine Multiset.map_congr rfl fun b hb => ?_
        rw [Function.comp_apply]
        by_cases hbp : b = p.boundary
        · rw [if_pos ((hmeet b hb _).2 hbp)]
          subst hbp
          ext1 <;> simp [hd, Multiset.filter_cons_of_pos]
        · rw [if_neg (mt (hmeet b hb _).1 hbp), Multiset.filter_cons_of_neg]
          exact Ne.symm hbp
      · rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_eq_one]
        refine ⟨p.boundary, Finset.ext fun b => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => (hmeet b h.1 _).1 h.2,
          fun h => ⟨h ▸ hmem, (hmeet b (h ▸ hmem) _).2 h⟩⟩
    · have hnone : ∀ r ∈ S.val.map (fun b => (⟨b,
          ((X.filter fun q => q.boundary = b).map (·.degree)).sum, 0⟩ : ComponentData N)),
          ¬Meets p r := fun r hr hm => by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hr
        exact hmem ((hmeet b hb _).1 hm ▸ hb)
      rw [Finset.insert_val, Multiset.ndinsert_of_notMem hmem, Multiset.map_cons,
        insertComponent, Multiset.filter_eq_nil.2 hnone, Multiset.filter_eq_self.2 hnone]
      refine congrArg₂ Multiset.cons ?_ (Multiset.map_congr rfl fun b hb => ?_)
      · have hnil : X.filter (fun q => q.boundary = p.boundary) = 0 :=
          Multiset.filter_eq_nil.2 fun q hq h => hmem
            (Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨q, hq, h⟩))
        ext1 <;> simp [hd, Multiset.filter_cons_of_pos, hnil]
      · rw [Multiset.filter_cons_of_neg]
        exact fun h => hmem (h ▸ hb)

/-- Glued pieces are the fibres of a labelling that is constant on each piece and identifies only
glued atoms. -/
theorem amalgamate_eq_labelComponents [Fintype A] {X : Multiset (ComponentData A)} (M : A → N)
    (deg : N → ℤ) (hcov : ∀ a, ∃ p ∈ X, a ∈ p.boundary)
    (hconst : ∀ p ∈ X, (∃ n, p.boundary.image M = {n}) ∧ p.dots = 0)
    (hglue : ∀ a b, M a = M b → GluedTogether X a b)
    (hdeg : ∀ a, ((X.filter fun p => p.boundary.image M = {M a}).map (·.degree)).sum = deg (M a)) :
    amalgamate X = labelComponents M deg := by
  have hmap := amalgamate_map_of_forall (X := X) M fun Q hQ Q' _ a ha b _ e =>
    (hglue a b e Q hQ).1 ha
  have hsing := amalgamate_singletons (X := X.map (ComponentData.map M)) fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact hconst q hq
  rw [hmap] at hsing
  refine (labelComponents_eq (fun a => countP_amalgamate (hcov a)) (fun Q hQ => ?_)
    fun a => ?_).symm
  · have := Multiset.mem_map_of_mem (ComponentData.map M) hQ
    rw [hsing] at this
    obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 this
    obtain ⟨_, hq', rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hb)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hq'
    obtain ⟨n, hn⟩ := (hconst q hq).1
    have hne : (Q.boundary.image M).Nonempty := by
      rw [show Q.boundary.image M = q.boundary.image M from
        (congrArg ComponentData.boundary e).symm, hn]
      exact Finset.singleton_nonempty n
    exact Finset.image_nonempty.1 hne
  · obtain ⟨Q, hQ, haQ⟩ := exists_mem_amalgamate_iff.2 (hcov a)
    have hfib : Q.boundary = Finset.univ.filter fun c => M c = M a := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hc => ?_, fun hc => (hglue a c hc.symm Q hQ).1 haQ⟩
      have := Multiset.mem_map_of_mem (ComponentData.map M) hQ
      rw [hsing] at this
      obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 this
      obtain ⟨_, hq', rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hb)
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hq'
      obtain ⟨n, hn⟩ := (hconst q hq).1
      have himg : Q.boundary.image M = {n} :=
        ((congrArg ComponentData.boundary e).symm).trans hn
      have h₁ := himg ▸ Finset.mem_image_of_mem M hc
      have h₂ := himg ▸ Finset.mem_image_of_mem M haQ
      exact (Finset.mem_singleton.1 h₁).trans (Finset.mem_singleton.1 h₂).symm
    have himg : Q.boundary.image M = {M a} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image_of_mem M haQ, fun n hn => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hn
        rw [hfib] at hc
        exact (Finset.mem_filter.1 hc).2⟩
    have := Multiset.mem_map_of_mem (ComponentData.map M) hQ
    rw [hsing] at this
    obtain ⟨b, -, e⟩ := Multiset.mem_map.1 this
    have hb : b = {M a} := (congrArg ComponentData.boundary e).trans himg
    have hd : Q.degree = deg (M a) := by
      rw [← hdeg a]
      refine (congrArg ComponentData.degree e).symm.trans ?_
      rw [hb, Multiset.filter_map, Multiset.map_map]
      rfl
    convert hQ using 1
    exact ComponentData.ext hfib.symm hd.symm ((congrArg ComponentData.dots e :) : (0 : ℕ) = Q.dots)

/-- Forgetting atoms keeps fibres, when each fibre keeps an atom. -/
theorem map_comap_labelComponents {A' : Type*} [Fintype A] [Fintype A']
    (f : A' → A) (M : A → N) (deg : N → ℤ) (h : ∀ a, ∃ a', M (f a') = M a) :
    (labelComponents M deg).map (comap f) = labelComponents (M ∘ f) deg := by
  have himg : Finset.univ.image M = Finset.univ.image (M ∘ f) := by
    refine Finset.ext fun n => ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, e⟩ => (h a).imp fun _ ha => ha.trans e, fun ⟨a', e⟩ => ⟨f a', e⟩⟩
  simp only [labelComponents, Multiset.map_map, himg]
  exact Multiset.map_congr rfl fun n _ => by ext1 <;> first | rfl | (ext x; simp)

end Canon.BarNatan

namespace Canon.ClarkMorrisonWalker

open BarNatan Function LinkHomology Sum DisorientedSurface

variable {D D' D'' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {B'' : Finset (Fin D''.numCrossings)}
  {E : Type} [Fintype E]

/-- The point is one of the ends of `e`. -/
def IsEndAt (p : E → Option (MarkedPoint D.toUnorientedDiagram))
    (q : E → Option (MarkedPoint D'.toUnorientedDiagram)) (e : E) : EndPoint D D' → Prop :=
  Sum.elim (fun P => p e = some P) fun Q => q e = some Q

/-- The atom lies at a circle or at a side of a mark on which an end of `e` lies. -/
def IsAtomAt (Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B'))
    (p : E → Option (MarkedPoint D.toUnorientedDiagram))
    (q : E → Option (MarkedPoint D'.toUnorientedDiagram)) (e : E)
    (a : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B') Y.Seam) : Prop :=
  ∃ z c, IsEndAt p q e z ∧ EndLiesOn B B' z c ∧ endAtom B B' Y.seamOf c = a

/-- The weight of a class of points. -/
def classWeight (j : Setoid E) (w : E → ℤ) (K : Quotient j) : ℤ :=
  ∑ e with Quotient.mk j e = K, w e

/-- The surface has a region for each class of points at its ends, of degree the weight of the
class; every seam has an end, and a class without a point at an end is a single point of weight
zero. -/
structure IsPointSurface
    (Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B'))
    (p : E → Option (MarkedPoint D.toUnorientedDiagram))
    (q : E → Option (MarkedPoint D'.toUnorientedDiagram)) (j : Setoid E) (w : E → ℤ) : Prop where
  /-- Every seam has an end. -/
  seamOf_surjective : Surjective Y.seamOf
  /-- Every point of the lower end is used. -/
  exists_lower : ∀ P, ∃ e, p e = some P
  /-- Every point of the upper end is used. -/
  exists_upper : ∀ Q, ∃ e, q e = some Q
  /-- A class of several points has one at an end. -/
  exists_end : ∀ e e', j e e' → e ≠ e' → ∃ x, j e x ∧ (p x ≠ none ∨ q x ≠ none)
  /-- A class without points at the ends has no weight. -/
  weight_eq_zero : ∀ e, (∀ x, j e x → p x = none ∧ q x = none) →
    classWeight j w (Quotient.mk j e) = 0
  /-- The regions are the classes. -/
  exists_label : ∃ L : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B') Y.Seam →
      Quotient j, (∀ e a, IsAtomAt Y p q e a → L a = Quotient.mk j e) ∧
        Y.regions = labelComponents L (classWeight j w)

variable {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
  {p : E → Option (MarkedPoint D.toUnorientedDiagram)}
  {q : E → Option (MarkedPoint D'.toUnorientedDiagram)} {j : Setoid E} {w : E → ℤ}

omit [Fintype E] in
/-- A point at an end has an atom. -/
theorem exists_isAtomAt_of_ne_none {e : E} (h : p e ≠ none ∨ q e ≠ none) :
    ∃ a, IsAtomAt Y p q e a := by
  rcases h with h | h <;> obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 h
  · obtain ⟨c, hc⟩ := exists_liesOn B P
    exact ⟨_, inl P, inl c, hP, hc, rfl⟩
  · obtain ⟨c, hc⟩ := exists_liesOn B' P
    exact ⟨_, inr P, inr c, hP, hc, rfl⟩

namespace IsPointSurface

/-- Every atom is at some point. -/
theorem exists_isAtomAt (h : IsPointSurface Y p q j w)
    (a : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B') Y.Seam) :
    ∃ e, IsAtomAt Y p q e a := by
  have hl : ∀ c, ∃ e, IsAtomAt Y p q e (endAtom B B' Y.seamOf (inl c)) := fun c => by
    obtain ⟨P, hP⟩ := exists_point c
    obtain ⟨e, he⟩ := h.exists_lower P
    exact ⟨e, inl P, inl c, he, hP, rfl⟩
  have hr : ∀ c, ∃ e, IsAtomAt Y p q e (endAtom B B' Y.seamOf (inr c)) := fun c => by
    obtain ⟨P, hP⟩ := exists_point c
    obtain ⟨e, he⟩ := h.exists_upper P
    exact ⟨e, inr P, inr c, he, hP, rfl⟩
  rcases a with c | c | ⟨z, b⟩
  · exact hl (inl c)
  · exact hr (inl c)
  · obtain ⟨m | m, rfl⟩ := h.seamOf_surjective z
    exacts [hl (inr (m, b)), hr (inr (m, b))]

/-- Four times the Euler characteristic is the total weight. -/
theorem four_mul_eulerChar (h : IsPointSurface Y p q j w) : 4 * Y.eulerChar = ∑ e, w e := by
  obtain ⟨L, hL, hreg⟩ := h.exists_label
  rw [DisorientedSurface.four_mul_eulerChar, hreg, labelComponents, Multiset.map_map]
  show ((Finset.univ.image L).val.map fun K => classWeight j w K).sum = _
  rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_fiberwise Finset.univ (Quotient.mk j) w]
  refine Finset.sum_subset (Finset.subset_univ _) fun K _ hK => ?_
  induction K using Quotient.ind with | _ e => ?_
  refine h.weight_eq_zero e fun x hx => ?_
  by_contra hc
  obtain ⟨a, ha⟩ := exists_isAtomAt_of_ne_none (Y := Y) (not_and_or.1 hc)
  exact hK (Finset.mem_image.2
    ⟨a, Finset.mem_univ _, (hL x a ha).trans (Quotient.sound hx).symm⟩)

/-- Such a surface has no dots. -/
theorem isUndotted (h : IsPointSurface Y p q j w) : Y.IsUndotted := by
  obtain ⟨L, -, hreg⟩ := h.exists_label
  intro x hx
  obtain ⟨a, rfl⟩ := mem_labelComponents.1 (hreg ▸ hx)
  rfl

/-- Two surfaces with the same points, classes, weights and ends of seams are homeomorphic. -/
theorem isHomeomorphic
    {Y' : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    {j' : Setoid E} {w' : E → ℤ}
    (h : IsPointSurface Y p q j w) (h' : IsPointSurface Y' p q j' w') (hj : j = j') (hw : w = w')
    (hseam : ∀ m m', Y.seamOf m = Y.seamOf m' ↔ Y'.seamOf m = Y'.seamOf m') :
    Y.IsHomeomorphic Y' := by
  subst hj hw
  let F : Y.Seam → Y'.Seam := fun z => Y'.seamOf (surjInv h.seamOf_surjective z)
  have hF : ∀ m, F (Y.seamOf m) = Y'.seamOf m := fun m =>
    (hseam _ _).1 (surjInv_eq h.seamOf_surjective _)
  have hbij : Bijective F := by
    refine ⟨fun z z' e => ?_, fun z => ?_⟩
    · obtain ⟨m, rfl⟩ := h.seamOf_surjective z
      obtain ⟨m', rfl⟩ := h.seamOf_surjective z'
      rw [hF, hF] at e
      exact (hseam _ _).2 e
    · obtain ⟨m, rfl⟩ := h'.seamOf_surjective z
      exact ⟨_, hF m⟩
  obtain ⟨L, hL, hreg⟩ := h.exists_label
  obtain ⟨L', hL', hreg'⟩ := h'.exists_label
  refine ⟨Equiv.ofBijective F hbij, hF, ?_⟩
  have hm : Bijective (renameSeams (S := disorientedSmoothing D B)
      (T := disorientedSmoothing D' B') (Equiv.ofBijective F hbij)) :=
    bijective_id.sumMap (bijective_id.sumMap (hbij.prodMap bijective_id))
  have hlab : ∀ a, L' (renameSeams (Equiv.ofBijective F hbij) a) = L a := fun a => by
    obtain ⟨e, z, c, hz, hc, rfl⟩ := h.exists_isAtomAt a
    rw [hL e _ ⟨z, c, hz, hc, rfl⟩]
    refine hL' e _ ⟨z, c, hz, hc, ?_⟩
    rcases c with (c | y) | (c | y)
    · rfl
    · exact congrArg (fun z => inr (inr (z, y.2))) (hF (inl y.1)).symm
    · rfl
    · exact congrArg (fun z => inr (inr (z, y.2))) (hF (inr y.1)).symm
  rw [hreg, hreg']
  exact map_labelComponents hm (fun a c => by rw [hlab, hlab]) fun a => by rw [hlab]

section stack

variable {f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
  {g : DisorientedSurface (disorientedSmoothing D' B') (disorientedSmoothing D'' B'')}
  {r : E → Option (MarkedPoint D''.toUnorientedDiagram)} {j' : Setoid E} {w' : E → ℤ}

/-- Surfaces on common points stack by joining classes and adding weights, provided each seam of
the stack has an end, a point outside the middle takes no part in one of the surfaces, and every
class keeps a point at an outer end. -/
theorem stack (hf : IsPointSurface f p q j w) (hg : IsPointSurface g q r j' w')
    (hseam : Surjective (stackedSeamOf f g))
    (hmid : ∀ e, q e = none →
      (p e = none ∧ ∀ e', j e e' → e' = e) ∨ (r e = none ∧ ∀ e', j' e e' → e' = e))
    (hout : ∀ e, q e ≠ none → ∃ e', (j ⊔ j') e e' ∧ (p e' ≠ none ∨ r e' ≠ none)) :
    IsPointSurface (f.stack g) p r (j ⊔ j') (w + w') := by
  obtain ⟨L, hL, hreg⟩ := hf.exists_label
  obtain ⟨L', hL', hreg'⟩ := hg.exists_label
  set J := j ⊔ j'
  let up : Quotient j → Quotient J :=
    Quotient.map' id fun _ _ h => (le_sup_left : j ≤ J) h
  let up' : Quotient j' → Quotient J :=
    Quotient.map' id fun _ _ h => (le_sup_right : j' ≤ J) h
  have hup : ∀ {e a}, IsAtomAt f p q e a → up (L a) = Quotient.mk J e := fun h => by
    rw [hL _ _ h]; rfl
  have hup' : ∀ {e a}, IsAtomAt g q r e a → up' (L' a) = Quotient.mk J e := fun h => by
    rw [hL' _ _ h]; rfl
  -- the two surfaces agree at the middle cells
  have hmidcell : ∀ c, up (L (endAtom B B' f.seamOf (inr c))) =
      up' (L' (endAtom B' B'' g.seamOf (inl c))) := fun c => by
    obtain ⟨P, hP⟩ := exists_point c
    obtain ⟨e, he⟩ := hf.exists_upper P
    rw [hup ⟨inr P, inr c, he, hP, rfl⟩, hup' ⟨inl P, inl c, he, hP, rfl⟩]
  let seamLabel : f.StackedSeam g → Bool → Quotient J := Quot.lift
    (Sum.elim (fun z b => up (L (inr (inr (z, b))))) fun z b => up' (L' (inr (inr (z, b)))))
    (by
      rintro _ _ ⟨m, rfl, rfl⟩
      funext b
      exact hmidcell (inr (m, b)))
  let M : f.StackAtom g → Quotient J :=
    Sum.elim (fun s => up (L (inl s))) (Sum.elim (fun t => up (L (inr (inl t))))
      (Sum.elim (fun u => up' (L' (inr (inl u)))) fun x => seamLabel x.1 x.2))
  have hlow : ∀ a, M (lowerAtom f g a) = up (L a) := by
    rintro (a | a | ⟨z, b⟩) <;> rfl
  have hupp : ∀ a, M (upperAtom f g a) = up' (L' a) := by
    rintro (a | a | ⟨z, b⟩)
    · exact hmidcell (inl a)
    all_goals rfl
  -- the atoms of the stack in the classes of a point
  let At : E → f.StackAtom g → Prop := fun e a =>
    (∃ a₀, L a₀ = Quotient.mk j e ∧ lowerAtom f g a₀ = a) ∨
      ∃ a₀, L' a₀ = Quotient.mk j' e ∧ upperAtom f g a₀ = a
  have hMat : ∀ {e a}, At e a → M a = Quotient.mk J e := by
    rintro e a (⟨a₀, h₀, rfl⟩ | ⟨a₀, h₀, rfl⟩)
    · rw [hlow, h₀]; rfl
    · rw [hupp, h₀]; rfl
  have hAtall : ∀ a, ∃ e, At e a := by
    have l : ∀ a₀, ∃ e, At e (lowerAtom f g a₀) := fun a₀ =>
      (hf.exists_isAtomAt a₀).imp fun _ h => .inl ⟨a₀, hL _ _ h, rfl⟩
    have u : ∀ a₀, ∃ e, At e (upperAtom f g a₀) := fun a₀ =>
      (hg.exists_isAtomAt a₀).imp fun _ h => .inr ⟨a₀, hL' _ _ h, rfl⟩
    rintro (a | a | a | ⟨z, b⟩)
    · exact l (inl a)
    · exact l (inr (inl a))
    · exact u (inr (inl a))
    · induction z using Quot.ind with | mk z => ?_
      rcases z with z | z
      exacts [l (inr (inr (z, b))), u (inr (inr (z, b)))]
  set X := stackPieces f g
  have hlowmem : ∀ k, (⟨{a | L a = L k}, classWeight j w (L k), 0⟩ :
      ComponentData _).map (lowerAtom f g) ∈ X := fun k =>
    Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _
      (hreg ▸ mem_labelComponents.2 ⟨k, rfl⟩)))
  have huppmem : ∀ k, (⟨{a | L' a = L' k}, classWeight j' w' (L' k), 0⟩ :
      ComponentData _).map (upperAtom f g) ∈ X := fun k =>
    Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _
      (hreg' ▸ mem_labelComponents.2 ⟨k, rfl⟩)))
  have glueL : ∀ {a a₁}, L a = L a₁ → GluedTogether X (lowerAtom f g a) (lowerAtom f g a₁) :=
    fun {a a₁} h => .of_mem (hlowmem a₁) (Finset.mem_image_of_mem _ (by simp [h]))
      (Finset.mem_image_of_mem _ (by simp))
  have glueU : ∀ {a a₁}, L' a = L' a₁ → GluedTogether X (upperAtom f g a) (upperAtom f g a₁) :=
    fun {a a₁} h => .of_mem (huppmem a₁) (Finset.mem_image_of_mem _ (by simp [h]))
      (Finset.mem_image_of_mem _ (by simp))
  have gtrans : ∀ {a b c}, GluedTogether X a b → GluedTogether X b c → GluedTogether X a c :=
    fun h h' Q hQ => (h Q hQ).trans (h' Q hQ)
  have gsymm : ∀ {a b}, GluedTogether X a b → GluedTogether X b a :=
    fun h Q hQ => (h Q hQ).symm
  -- the atoms in the classes of one point are glued
  have hcross : ∀ {e a₀ a₁}, L a₀ = Quotient.mk j e → L' a₁ = Quotient.mk j' e →
      GluedTogether X (lowerAtom f g a₀) (upperAtom f g a₁) := by
    intro e a₀ a₁ h₀ h₁
    by_cases hq : q e = none
    · exfalso
      rcases hmid e hq with ⟨hp, halone⟩ | ⟨hr, halone⟩
      · obtain ⟨x, z, c, hz, hc, ha⟩ := hf.exists_isAtomAt a₀
        obtain rfl := halone x (Quotient.exact (h₀.symm.trans (hL _ _ ⟨z, c, hz, hc, ha⟩)))
        rcases z with P | P <;> simp [IsEndAt, hp, hq] at hz
      · obtain ⟨x, z, c, hz, hc, ha⟩ := hg.exists_isAtomAt a₁
        obtain rfl := halone x (Quotient.exact (h₁.symm.trans (hL' _ _ ⟨z, c, hz, hc, ha⟩)))
        rcases z with P | P <;> simp [IsEndAt, hr, hq] at hz
    obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 hq
    obtain ⟨c, hc⟩ := exists_liesOn B' P
    have hm : lowerAtom f g (endAtom B B' f.seamOf (inr c)) =
        upperAtom f g (endAtom B' B'' g.seamOf (inl c)) := by
      rcases c with c | ⟨m, b⟩
      · rfl
      · exact congrArg (fun z => inr (inr (inr (z, b)))) (Quot.sound ⟨m, rfl, rfl⟩)
    refine gtrans (glueL (a₁ := endAtom B B' f.seamOf (inr c)) ?_) (hm ▸ glueU ?_)
    · rw [h₀, hL _ _ ⟨inr P, inr c, hP, hc, rfl⟩]
    · rw [h₁, hL' _ _ ⟨inl P, inl c, hP, hc, rfl⟩]
  have hsame : ∀ {e a b}, At e a → At e b → GluedTogether X a b := by
    rintro e a b (⟨a₀, ha, rfl⟩ | ⟨a₀, ha, rfl⟩) (⟨b₀, hb, rfl⟩ | ⟨b₀, hb, rfl⟩)
    · exact glueL (ha.trans hb.symm)
    · exact hcross ha hb
    · exact gsymm (hcross hb ha)
    · exact glueU (ha.trans hb.symm)
  have hstep : ∀ e e', j e e' ∨ j' e e' →
      e = e' ∨ ∃ a a', At e a ∧ At e' a' ∧ GluedTogether X a a' := by
    intro e e' h
    rw [or_iff_not_imp_left]
    intro hne
    rcases h with h | h
    · obtain ⟨x, hx, hx'⟩ := hf.exists_end e e' h hne
      obtain ⟨a, ha⟩ := exists_isAtomAt_of_ne_none (Y := f) hx'
      exact ⟨lowerAtom f g a, lowerAtom f g a,
        .inl ⟨a, (hL x a ha).trans (Quotient.sound (j.symm hx)), rfl⟩,
        .inl ⟨a, (hL x a ha).trans (Quotient.sound (j.trans (j.symm hx) h)), rfl⟩,
        fun _ _ => Iff.rfl⟩
    · obtain ⟨x, hx, hx'⟩ := hg.exists_end e e' h hne
      obtain ⟨a, ha⟩ := exists_isAtomAt_of_ne_none (Y := g) hx'
      exact ⟨upperAtom f g a, upperAtom f g a,
        .inr ⟨a, (hL' x a ha).trans (Quotient.sound (j'.symm hx)), rfl⟩,
        .inr ⟨a, (hL' x a ha).trans (Quotient.sound (j'.trans (j'.symm hx) h)), rfl⟩,
        fun _ _ => Iff.rfl⟩
  let G : Setoid E :=
    { r := fun e e' => e = e' ∨ ∃ a a', At e a ∧ At e' a' ∧ GluedTogether X a a'
      iseqv :=
        { refl := fun e => .inl rfl
          symm := fun h => h.elim (fun h => .inl h.symm)
            fun ⟨a, a', ha, ha', h⟩ => .inr ⟨a', a, ha', ha, gsymm h⟩
          trans := fun {x y z} h h' => by
            rcases h with rfl | ⟨a, a', ha, ha', h⟩
            · exact h'
            rcases h' with rfl | ⟨b, b', hb, hb', h'⟩
            · exact .inr ⟨a, a', ha, ha', h⟩
            · exact .inr ⟨a, b', ha, hb', gtrans h (gtrans (hsame ha' hb) h')⟩ } }
  have hJG : J ≤ G :=
    sup_le (fun e e' h => hstep e e' (.inl h)) fun e e' h => hstep e e' (.inr h)
  have hglue : ∀ a b, M a = M b → GluedTogether X a b := by
    intro a b h
    obtain ⟨e, he⟩ := hAtall a
    obtain ⟨e', he'⟩ := hAtall b
    rw [hMat he, hMat he'] at h
    rcases hJG (Quotient.exact h) with rfl | ⟨a', b', ha', hb', hg'⟩
    · exact hsame he he'
    · exact gtrans (hsame he ha') (gtrans hg' (hsame hb' he'))
  have hcov : ∀ a, ∃ x ∈ X, a ∈ x.boundary := fun a => by
    obtain ⟨e, ⟨a₀, -, rfl⟩ | ⟨a₀, -, rfl⟩⟩ := hAtall a
    · exact ⟨_, hlowmem a₀, Finset.mem_image_of_mem _ (by simp)⟩
    · exact ⟨_, huppmem a₀, Finset.mem_image_of_mem _ (by simp)⟩
  have himgL : ∀ k, ((({a | L a = L k} : Finset _).image (lowerAtom f g))).image M =
      {up (L k)} := fun k => by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · exact Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ (by simp), hlow k⟩
    · intro n hn
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hn
      rw [hlow, hx]
  have himgU : ∀ k, ((({a | L' a = L' k} : Finset _).image (upperAtom f g))).image M =
      {up' (L' k)} := fun k => by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
    · exact Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ (by simp), hupp k⟩
    · intro n hn
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hn
      rw [hupp, hx]
  have hX : amalgamate X = labelComponents M (classWeight J (w + w')) := by
    refine amalgamate_eq_labelComponents M _ hcov (fun x hx => ?_) hglue fun a => ?_
    · rcases Multiset.mem_add.1 hx with hx | hx <;>
        obtain ⟨x₀, hx₀, rfl⟩ := Multiset.mem_map.1 hx
      · obtain ⟨k, rfl⟩ := mem_labelComponents.1 (hreg ▸ hx₀)
        exact ⟨⟨_, himgL k⟩, rfl⟩
      · obtain ⟨k, rfl⟩ := mem_labelComponents.1 (hreg' ▸ hx₀)
        exact ⟨⟨_, himgU k⟩, rfl⟩
    · set K := M a
      show (((f.regions.map (ComponentData.map (lowerAtom f g)) +
        g.regions.map (ComponentData.map (upperAtom f g))).filter _).map _).sum = _
      rw [Multiset.filter_add, Multiset.map_add, Multiset.sum_add,
        show classWeight J (w + w') K =
          (∑ e with Quotient.mk J e = K, w e) + ∑ e with Quotient.mk J e = K, w' e from
          Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [hreg, labelComponents, Multiset.map_map, Multiset.filter_map, Multiset.map_map,
          ← Finset.filter_val, ← Finset.sum_eq_multiset_sum,
          ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk j)
            (t := Finset.univ.filter fun k => up k = K) fun e he => by
              simpa [up] using (Finset.mem_filter.1 he).2]
        simp only [Function.comp_apply, ComponentData.map_degree, ComponentData.map_boundary]
        refine (Finset.sum_congr ?_ fun k hk => ?_).trans
          (Finset.sum_subset (s₁ := (Finset.univ.image L).filter fun k => up k = K) ?_ ?_)
        · refine Finset.filter_congr fun k hk => ?_
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
          simp only [Function.comp_apply, ComponentData.map_boundary]
          rw [himgL x, Finset.singleton_inj]
        · refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨by rw [← (Finset.mem_filter.1 hk).2, ← h]; rfl, h⟩, fun h => h.2⟩
        · exact fun k hk => by simpa using (Finset.mem_filter.1 hk).2
        · intro k hk hk'
          induction k using Quotient.ind with | _ e => ?_
          refine (Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl).trans
            (hf.weight_eq_zero e fun x hx => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨by rw [← (Finset.mem_filter.1 hk).2, ← h]; rfl, h⟩⟩
          by_contra hc
          obtain ⟨a₀, ha⟩ := exists_isAtomAt_of_ne_none (not_and_or.1 hc)
          exact hk' (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨a₀, Finset.mem_univ _,
            (hL x a₀ ha).trans (Quotient.sound hx).symm⟩, (Finset.mem_filter.1 hk).2⟩)
      · rw [hreg', labelComponents, Multiset.map_map, Multiset.filter_map, Multiset.map_map,
          ← Finset.filter_val, ← Finset.sum_eq_multiset_sum,
          ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk j')
            (t := Finset.univ.filter fun k => up' k = K) fun e he => by
              simpa [up'] using (Finset.mem_filter.1 he).2]
        simp only [Function.comp_apply, ComponentData.map_degree, ComponentData.map_boundary]
        refine (Finset.sum_congr ?_ fun k hk => ?_).trans
          (Finset.sum_subset (s₁ := (Finset.univ.image L').filter fun k => up' k = K) ?_ ?_)
        · refine Finset.filter_congr fun k hk => ?_
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
          simp only [Function.comp_apply, ComponentData.map_boundary]
          rw [himgU x, Finset.singleton_inj]
        · refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨by rw [← (Finset.mem_filter.1 hk).2, ← h]; rfl, h⟩, fun h => h.2⟩
        · exact fun k hk => by simpa using (Finset.mem_filter.1 hk).2
        · intro k hk hk'
          induction k using Quotient.ind with | _ e => ?_
          refine (Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl).trans
            (hg.weight_eq_zero e fun x hx => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨by rw [← (Finset.mem_filter.1 hk).2, ← h]; rfl, h⟩⟩
          by_contra hc
          obtain ⟨a₀, ha⟩ := exists_isAtomAt_of_ne_none (not_and_or.1 hc)
          exact hk' (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨a₀, Finset.mem_univ _,
            (hL' x a₀ ha).trans (Quotient.sound hx).symm⟩, (Finset.mem_filter.1 hk).2⟩)
  have hOut : ∀ {e} {c : ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) ⊕
        ((disorientedSmoothing D'' B'').Circle ⊕ StateMark D'' B'' × Bool)} {z},
      IsEndAt p r e z → EndLiesOn B B'' z c →
      At e (outerAtom f g (endAtom B B'' (f.stack g).seamOf c)) := by
    intro e c z hz hc
    rcases z with P | P <;> rcases c with c | c
    · refine .inl ⟨_, hL _ _ ⟨inl P, inl c, hz, hc, rfl⟩, ?_⟩
      rcases c with c | c <;> rfl
    · exact hc.elim
    · exact hc.elim
    · refine .inr ⟨_, hL' _ _ ⟨inr P, inr c, hz, hc, rfl⟩, ?_⟩
      rcases c with c | c <;> rfl
  -- without points at the outer ends a class has none in the middle
  have hnone : ∀ {e}, (∀ x, J e x → p x = none ∧ r x = none) → ∀ x, J e x → q x = none := by
    intro e h x hx
    by_contra hq
    obtain ⟨y, hy, hy'⟩ := hout x hq
    exact hy'.elim (fun h' => h' (h y (J.trans hx hy)).1) fun h' => h' (h y (J.trans hx hy)).2
  refine ⟨hseam, hf.exists_lower, hg.exists_upper, fun e e' he hne => ?_, fun e he => ?_,
    ⟨M ∘ outerAtom f g, ?_, ?_⟩⟩
  · by_contra hc
    push Not at hc
    have hq := hnone hc
    let S : Setoid E :=
      { r := fun x y => x = y ∨ (¬J e x ∧ ¬J e y)
        iseqv :=
          { refl := fun x => .inl rfl
            symm := fun h => h.elim (fun h => .inl h.symm) fun h => .inr ⟨h.2, h.1⟩
            trans := fun {x y z} h h' => by
              rcases h with rfl | h
              · exact h'
              rcases h' with rfl | h'
              exacts [.inr h, .inr ⟨h.1, h'.2⟩] } }
    have hle : J ≤ S := by
      refine sup_le (fun x y hxy => ?_) fun x y hxy => ?_ <;>
        refine or_iff_not_imp_left.2 fun hne => ?_
      · have : ¬J e x := fun hx => by
          obtain ⟨z, hz, hz'⟩ := hf.exists_end x y hxy hne
          have hez : J e z := J.trans hx ((le_sup_left : j ≤ J) hz)
          exact hz'.elim (fun h => h (hc z hez).1) fun h => h (hq z hez)
        exact ⟨this, fun hy => this (J.trans hy ((le_sup_left : j ≤ J) (j.symm hxy)))⟩
      · have : ¬J e x := fun hx => by
          obtain ⟨z, hz, hz'⟩ := hg.exists_end x y hxy hne
          have hez : J e z := J.trans hx ((le_sup_right : j' ≤ J) hz)
          exact hz'.elim (fun h => h (hq z hez)) fun h => h (hc z hez).2
        exact ⟨this, fun hy => this (J.trans hy ((le_sup_right : j' ≤ J) (j'.symm hxy)))⟩
    exact (hle he).elim hne fun h => h.1 (J.refl e)
  · rw [show classWeight J (w + w') (Quotient.mk J e) =
        (∑ x with Quotient.mk J x = Quotient.mk J e, w x) +
          ∑ x with Quotient.mk J x = Quotient.mk J e, w' x from Finset.sum_add_distrib]
    have hq := hnone he
    rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk j)
        (t := Finset.univ.filter fun k => up k = Quotient.mk J e) fun x hx => by
          simpa [up] using (Finset.mem_filter.1 hx).2,
      ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk j')
        (t := Finset.univ.filter fun k => up' k = Quotient.mk J e) fun x hx => by
          simpa [up'] using (Finset.mem_filter.1 hx).2,
      Finset.sum_eq_zero fun k hk => ?_, Finset.sum_eq_zero fun k hk => ?_, add_zero]
    · induction k using Quotient.ind with | _ x => ?_
      have hx : J e x := J.symm (Quotient.exact (Finset.mem_filter.1 hk).2)
      refine (Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl).trans
        (hg.weight_eq_zero x fun y hy => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨Quotient.sound (J.symm (J.trans hx
          (J.symm ((le_sup_right : j' ≤ J) (Quotient.exact h))))), h⟩⟩
      · have := J.trans hx ((le_sup_right : j' ≤ J) hy)
        exact ⟨hq y this, (he y this).2⟩
    · induction k using Quotient.ind with | _ x => ?_
      have hx : J e x := J.symm (Quotient.exact (Finset.mem_filter.1 hk).2)
      refine (Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl).trans
        (hf.weight_eq_zero x fun y hy => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨Quotient.sound (J.symm (J.trans hx
          (J.symm ((le_sup_left : j ≤ J) (Quotient.exact h))))), h⟩⟩
      · have := J.trans hx ((le_sup_left : j ≤ J) hy)
        exact ⟨(he y this).1, hq y this⟩
  · rintro e a ⟨z, c, hz, hc, rfl⟩
    exact hMat (hOut hz hc)
  · show stackedRegions f g = _
    rw [stackedRegions, hX]
    refine map_comap_labelComponents _ M _ fun a => ?_
    obtain ⟨e, he⟩ := hAtall a
    have houter : ∀ x, (p x ≠ none ∨ r x ≠ none) → Quotient.mk J x = M a →
        ∃ a', M (outerAtom f g a') = M a := fun x hx hxa => by
      rcases hx with hx | hx <;> obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 hx
      · obtain ⟨c, hc⟩ := exists_liesOn B P
        exact ⟨_, (hMat (hOut (z := inl P) (c := inl c) hP hc)).trans hxa⟩
      · obtain ⟨c, hc⟩ := exists_liesOn B'' P
        exact ⟨_, (hMat (hOut (z := inr P) (c := inr c) hP hc)).trans hxa⟩
    by_cases hex : ∃ x, J e x ∧ (p x ≠ none ∨ r x ≠ none)
    · obtain ⟨x, hx, hx'⟩ := hex
      exact houter x hx' ((Quotient.sound (J.symm hx)).trans (hMat he).symm)
    · push Not at hex
      have hq := hnone hex
      exfalso
      rcases he with ⟨a₀, h₀, -⟩ | ⟨a₀, h₀, -⟩
      · obtain ⟨x, z, c, hz, hc, ha⟩ := hf.exists_isAtomAt a₀
        have hx : J e x := (le_sup_left : j ≤ J)
          (Quotient.exact (h₀.symm.trans (hL _ _ ⟨z, c, hz, hc, ha⟩)))
        rcases z with P | P <;> simp [IsEndAt, (hex x hx).1, hq x hx] at hz
      · obtain ⟨x, z, c, hz, hc, ha⟩ := hg.exists_isAtomAt a₀
        have hx : J e x := (le_sup_right : j' ≤ J)
          (Quotient.exact (h₀.symm.trans (hL' _ _ ⟨z, c, hz, hc, ha⟩)))
        rcases z with P | P <;> simp [IsEndAt, (hex x hx).2, hq x hx] at hz

end stack

end IsPointSurface

end Canon.ClarkMorrisonWalker
