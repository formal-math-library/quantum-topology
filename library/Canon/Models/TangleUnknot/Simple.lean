import Canon.Lemmas.TangleSkeleton.Ends
import Canon.Lemmas.Topology.Knot.Tangle.GeneratorArcs

/-!
# Every word of elementary tangles has a simple tangle

Finitely many disjoint embedded arcs in a box, with end points on the lower and the upper face,
are the arcs of a tangle: its end points are numbered from left to right. So the model arcs of a
word of elementary tangles, one beside the other, are a tangle, and the word has a simple class.

* `Tangle.exists_of_arcs`: the tangle of a family of arcs.
* `TangleGenerator.wordArcs`: the model arcs of a word.
* `TangleClass.exists_simple`: the simple class of a word.
-/

open Set
open scoped ContDiff

namespace Tangle

/-- Finitely many points with different coordinates are numbered from left to right. -/
theorem exists_numbering {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : Function.Injective x) :
    ∃ (m : ℕ) (e : ι ≃ Fin m), StrictMono fun k => x (e.symm k) := by
  let := LinearOrder.lift' x hx
  exact ⟨_, (Fintype.orderIsoFinOfCardEq ι rfl).symm.toEquiv, fun _ _ hkl =>
    (Fintype.orderIsoFinOfCardEq ι rfl).strictMono hkl⟩

/-- **Disjoint embedded arcs between the faces of a box are a tangle.** -/
theorem exists_of_arcs {n : ℕ} {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (L : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (hs : ∀ j, ContDiff ℝ ∞ (L j)) (hd : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, deriv (L j) s ≠ 0)
    (hi : ∀ j k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, L j s = L k t → j = k ∧ s = t)
    (hm : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, L j s ∈ tangleBoxInterior w h)
    (he : ∀ j (b : Bool), ∃ x ∈ Ioo 0 w, L j (if b then 1 else 0) = !₂[x, 0, h] ∨
      L j (if b then 1 else 0) = !₂[x, 0, 0]) :
    ∃ (X : TangleSkeleton) (T : Tangle X), T.width = w ∧ T.height = h ∧
      T.orientedImage = ⋃ j, unitTangent (L j) '' Icc 0 1 := by
  let p (q : Fin n × Bool) : EuclideanSpace ℝ (Fin 3) := L q.1 (if q.2 then 1 else 0)
  have hmem (b : Bool) : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  have hp : Function.Injective p := fun q r hqr => by
    obtain ⟨h₁, h₂⟩ := hi q.1 r.1 _ (hmem q.2) _ (hmem r.2) hqr
    refine Prod.ext h₁ ?_
    revert h₂
    cases q.2 <;> cases r.2 <;> simp
  have hx (q : Fin n × Bool) : p q 0 ∈ Ioo 0 w := by
    obtain ⟨x, hx, e | e⟩ := he q.1 q.2 <;> simpa [p, e] using hx
  have hup {q : Fin n × Bool} (hq : p q 2 = h) : p q = !₂[p q 0, 0, h] := by
    obtain ⟨x, -, e | e⟩ := he q.1 q.2
    · simp [p, e]
    · exact absurd (by simpa [p, e] using hq) hh.ne
  have hlow {q : Fin n × Bool} (hq : ¬ p q 2 = h) : p q = !₂[p q 0, 0, 0] := by
    obtain ⟨x, -, e | e⟩ := he q.1 q.2
    · exact absurd (by simp [p, e]) hq
    · simp [p, e]
  obtain ⟨m, e, he⟩ := exists_numbering (fun q : {q // p q 2 = h} => p q 0) fun q r hqr =>
    Subtype.ext (hp ((hup q.2).trans ((congrArg (!₂[·, 0, h]) hqr).trans (hup r.2).symm)))
  obtain ⟨m', e', he'⟩ := exists_numbering (fun q : {q // ¬ p q 2 = h} => p q 0) fun q r hqr =>
    Subtype.ext (hp ((hlow q.2).trans ((congrArg (!₂[·, 0, 0]) hqr).trans (hlow r.2).symm)))
  let X : TangleSkeleton := ⟨0, n, m, m', (Equiv.sumCompl fun q => p q 2 = h).symm.trans
    (e.sumCongr e')⟩
  let T : Tangle X :=
    { width := w
      height := h
      width_pos := hw
      height_pos := hh
      circ := fun i => i.elim0
      arc := L
      circ_contDiff := fun i => i.elim0
      arc_contDiff := hs
      circ_deriv_ne_zero := fun i => i.elim0
      arc_deriv_ne_zero := hd
      injective := by
        rintro (⟨i, _⟩ | ⟨j, s, hs⟩) (⟨i', _⟩ | ⟨k, t, ht⟩) e
        · exact i.elim0
        · exact i.elim0
        · exact i'.elim0
        · obtain ⟨rfl, rfl⟩ := hi j k s hs t ht e
          rfl
      topX := fun k => p (e.symm k) 0
      bottomX := fun k => p (e'.symm k) 0
      topX_strictMono := he
      bottomX_strictMono := he'
      topX_mem := fun _ => hx _
      bottomX_mem := fun _ => hx _
      arc_end := fun j b => by
        by_cases hq : p (j, b) 2 = h
        · have hX : X.ends (j, b) = .inl (e ⟨(j, b), hq⟩) := congrArg (Sum.map e e')
            (Equiv.sumCompl_symm_apply_of_pos (p := fun q => p q 2 = h) hq)
          rw [hX]
          exact (hup hq).trans (congrArg (fun q : {q // p q 2 = h} => !₂[p q 0, 0, h])
            (e.symm_apply_apply ⟨(j, b), hq⟩)).symm
        · have hX : X.ends (j, b) = .inr (e' ⟨(j, b), hq⟩) := congrArg (Sum.map e e')
            (Equiv.sumCompl_symm_apply_of_neg (p := fun q => p q 2 = h) hq)
          rw [hX]
          exact (hlow hq).trans (congrArg (fun q : {q // ¬ p q 2 = h} => !₂[p q 0, 0, 0])
            (e'.symm_apply_apply ⟨(j, b), hq⟩)).symm
      circ_mem := fun i => i.elim0
      arc_mem := hm }
  refine ⟨X, T, rfl, rfl, ?_⟩
  unfold orientedImage
  rw [iUnion_of_empty, empty_union]

end Tangle

namespace TangleGenerator

/-- The model arcs of a word, those of each letter to the right of the letters before it. -/
noncomputable def wordArcs : List (TangleGenerator × Bool) → List (ℝ → EuclideanSpace ℝ (Fin 3))
  | [] => []
  | g :: w => g.1.orientedArcs g.2 ++ (wordArcs w).map fun f s => f s + !₂[g.1.width, 0, 0]

/-- A smooth, regular and injective arc in the box of width `w` and height `1` that meets the lower
and the upper face in its end points only. -/
structure IsArcIn (w : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ContDiff ℝ ∞ f
  deriv_ne_zero (s : ℝ) : deriv f s ≠ 0
  injOn : InjOn f (Icc 0 1)
  mem (s : ℝ) : s ∈ Icc (0 : ℝ) 1 → f s 0 ∈ Ioo 0 w ∧ f s 1 ∈ Ioo (-1 : ℝ) 1
  height (s : ℝ) : s ∈ Ioo (0 : ℝ) 1 → f s 2 ∈ Ioo (0 : ℝ) 1
  ends (s : ℝ) : s ∈ ({0, 1} : Set ℝ) → f s 1 = 0 ∧ (f s 2 = 0 ∨ f s 2 = 1)

/-- The same arc run backwards. -/
theorem IsArcIn.reverse {w : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsArcIn w f) :
    IsArcIn w fun s => f (1 - s) where
  contDiff := h.contDiff.comp (by fun_prop)
  deriv_ne_zero s := by
    rw [deriv_comp_const_sub]
    exact neg_ne_zero.2 (h.deriv_ne_zero _)
  injOn s hs t ht e := by
    have := h.injOn ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
      ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩ e
    linarith
  mem s hs := h.mem _ ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
  height s hs := h.height _ ⟨sub_pos.2 hs.2, sub_lt_self 1 hs.1⟩
  ends s hs := h.ends _ (by rcases hs with rfl | rfl <;> simp)

/-- The arc moved to the right. -/
theorem IsArcIn.translate {w v : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsArcIn w f)
    (hv : 0 ≤ v) : IsArcIn (v + w) fun s => f s + !₂[v, 0, 0] where
  contDiff := h.contDiff.add contDiff_const
  deriv_ne_zero s := by
    rw [deriv_add_const]
    exact h.deriv_ne_zero s
  injOn s hs t ht e := h.injOn hs ht (add_right_cancel e)
  mem s hs := by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h.mem s hs
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa using by linarith
    · simpa using by linarith
    · simpa using h₃
  height s hs := by simpa using h.height s hs
  ends s hs := by simpa using h.ends s hs

/-- The arc in a wider box. -/
theorem IsArcIn.mono {w w' : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsArcIn w f) (hw : w ≤ w') :
    IsArcIn w' f where
  contDiff := h.contDiff
  deriv_ne_zero := h.deriv_ne_zero
  injOn := h.injOn
  mem s hs := ⟨Ioo_subset_Ioo_right hw (h.mem s hs).1, (h.mem s hs).2⟩
  height := h.height
  ends := h.ends

/-- The model arcs of an elementary tangle lie in its box. -/
theorem isArcIn_arcs {g : TangleGenerator} {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : f ∈ g.arcs) :
    IsArcIn g.width f where
  contDiff := g.arcs_contDiff hf
  deriv_ne_zero := g.arcs_deriv_ne_zero hf
  injOn := g.arcs_injOn hf
  mem _ hs := ⟨(g.arcs_mem_box hf hs).1, (g.arcs_mem_box hf hs).2.1⟩
  height _ hs := g.arcs_height_mem_Ioo hf hs
  ends s hs := by
    have h1 : Real.smoothTransition (2 - 2⁻¹) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    cases g <;> simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
      rcases hf with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [h1]

/-- So do those of an oriented elementary tangle. -/
theorem isArcIn_orientedArcs {g : TangleGenerator} {rev : Bool} {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : f ∈ g.orientedArcs rev) : IsArcIn g.width f := by
  unfold orientedArcs at hf
  split_ifs at hf
  · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
    exact (isArcIn_arcs hf').reverse
  · exact isArcIn_arcs hf

/-- Every elementary tangle has a positive width. -/
theorem width_pos (g : TangleGenerator) : 0 < g.width := by
  cases g <;> simp [width, bottom, top]

/-- Two arcs of an oriented elementary tangle have no common point. -/
theorem orientedArcs_pairwise (g : TangleGenerator) (rev : Bool) :
    (g.orientedArcs rev).Pairwise fun a b => Disjoint (a '' Icc (0 : ℝ) 1) (b '' Icc 0 1) := by
  unfold orientedArcs
  split_ifs with h
  · obtain ⟨-, h₁, h₂⟩ := h
    cases g <;> simp [arcs] at h₁ h₂ ⊢
  · exact g.arcs_pairwise_disjoint

/-- The arcs of a word lie in a box that is as wide as its letters together. -/
theorem isArcIn_wordArcs (w : List (TangleGenerator × Bool)) :
    ∀ f ∈ wordArcs w, IsArcIn (w.map fun g => g.1.width).sum f := by
  induction w with
  | nil => simp [wordArcs]
  | cons g w ih =>
    intro f hf
    rw [List.map_cons, List.sum_cons]
    have hw : 0 ≤ (w.map fun g => g.1.width).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
        exact g.1.width_pos.le
    rcases List.mem_append.1 hf with hf | hf
    · exact (isArcIn_orientedArcs hf).mono (le_add_of_nonneg_right hw)
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
      exact (ih f' hf').translate g.1.width_pos.le

/-- Two arcs of a word have no common point. -/
theorem wordArcs_pairwise (w : List (TangleGenerator × Bool)) :
    (wordArcs w).Pairwise fun a b => Disjoint (a '' Icc (0 : ℝ) 1) (b '' Icc 0 1) := by
  induction w with
  | nil => exact List.Pairwise.nil
  | cons g w ih =>
    refine List.pairwise_append.2 ⟨orientedArcs_pairwise g.1 g.2, ?_, ?_⟩
    · refine List.pairwise_map.2 (ih.imp fun {a b} h => disjoint_left.2 ?_)
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
      exact disjoint_left.1 h ⟨s, hs, rfl⟩ ⟨t, ht, add_right_cancel e⟩
    · intro a ha b hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
      have h₁ := ((isArcIn_orientedArcs ha).mem s hs).1.2
      have h₂ := ((isArcIn_wordArcs w b' hb').mem t ht).1.1
      have := congrArg (· 0) e
      simp at this
      linarith

/-- The unit tangent vectors along the arcs of a word. -/
theorem iUnion_wordArcs (w : List (TangleGenerator × Bool)) :
    ⋃ f ∈ wordArcs w, Tangle.unitTangent f '' Icc 0 1 = tensorImage w := by
  induction w with
  | nil => simp [wordArcs, tensorImage]
  | cons g w ih =>
    have ht (f : ℝ → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
        Tangle.unitTangent (fun s => f s + v) '' Icc 0 1 =
          (fun q => (q.1 + v, q.2)) '' (Tangle.unitTangent f '' Icc 0 1) := by
      rw [image_image]
      exact image_congr fun s _ => Tangle.unitTangent_add_const f v s
    rw [tensorImage, ← ih, image_iUnion₂, wordArcs]
    ext q
    simp only [List.mem_append, List.mem_map, mem_iUnion, mem_union, exists_prop, or_and_right,
      exists_or, exists_exists_and_eq_and, ht]

end TangleGenerator

/-- **Every word of elementary tangles is the word of a simple class.** -/
theorem TangleClass.exists_simple (w : List (TangleGenerator × Bool)) :
    ∃ (X : TangleSkeleton) (c : Quot (Tangle.RescaledIsotopic (X := X))),
      TangleClass.IsSimple true w c := by
  let L := TangleGenerator.wordArcs w
  let v : ℝ := if w = [] then 1 else (w.map fun g => g.1.width).sum
  have hv : 0 < v := by
    cases w with
    | nil => simp [v]
    | cons g w =>
      simp only [v, reduceCtorEq, ↓reduceIte, List.map_cons, List.sum_cons]
      refine add_pos_of_pos_of_nonneg g.1.width_pos (List.sum_nonneg fun x hx => ?_)
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
      exact g.1.width_pos.le
  have harc (j : Fin L.length) : TangleGenerator.IsArcIn v (L.get j) := by
    refine (TangleGenerator.isArcIn_wordArcs w _ (L.get_mem j)).mono ?_
    by_cases hw : w = []
    · subst hw
      exact j.elim0
    · exact (if_neg hw).ge
  obtain ⟨X, T, h₁, h₂, h₃⟩ := Tangle.exists_of_arcs hv one_pos L.get
    (fun j => (harc j).contDiff) (fun j s _ => (harc j).deriv_ne_zero s)
    (fun j k s hs t ht e => by
      have hjk : j = k := by
        by_contra hne
        have hd : Disjoint (L.get j '' Icc (0 : ℝ) 1) (L.get k '' Icc 0 1) := by
          have hL := List.pairwise_iff_get.1 (TangleGenerator.wordArcs_pairwise w)
          rcases lt_or_gt_of_ne hne with h | h
          · exact hL j k h
          · exact (hL k j h).symm
        exact disjoint_left.1 hd ⟨s, hs, rfl⟩ ⟨t, ht, e.symm⟩
      subst hjk
      exact ⟨rfl, (harc j).injOn hs ht e⟩)
    (fun j s hs => ⟨((harc j).mem s (Ioo_subset_Icc_self hs)).1,
      ((harc j).mem s (Ioo_subset_Icc_self hs)).2, (harc j).height s hs⟩)
    (fun j b => by
      have hb : (if b then (1 : ℝ) else 0) ∈ ({0, 1} : Set ℝ) := by cases b <;> simp
      have hb' : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
      obtain ⟨h₁, h₂⟩ := (harc j).ends _ hb
      refine ⟨_, ((harc j).mem _ hb').1, h₂.symm.imp (fun h₂ => ?_) fun h₂ => ?_⟩ <;>
      · ext i
        fin_cases i
        · rfl
        · exact h₁
        · exact h₂)
  refine ⟨X, Quot.mk _ T, T, rfl, h₂, fun hw => h₁.trans (if_neg hw), ?_⟩
  rw [if_pos rfl, h₃, ← TangleGenerator.iUnion_wordArcs]
  ext q
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨j, hj⟩ => ⟨_, L.get_mem j, hj⟩, fun ⟨f, hf, hq⟩ => by
    obtain ⟨j, rfl⟩ := List.get_of_mem hf
    exact ⟨j, hq⟩⟩
