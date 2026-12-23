/-
Isotopy invariance of the action of tangles on Fuss–Catalan diagrams by doubling.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.SliceModel

/-!
# The doubling of strings respects isotopy

For labels that are single diagrams the value of a list of slices is one diagram times a product
of loop values, and in each colour the matrix of that diagram, times `2` to the number of loops
of the colour, is the tensor evaluation of the list with the matrices of the labels in that
colour. That evaluation does not change under isotopy and it determines the diagram and the
loops. So the value of a list of slices, which is linear in every label, is a function of the
tangle.

* `TemperleyLiebB.FussCatalan.wordValue_eq_of_toMat`: equal evaluations give equal values;
* `TemperleyLiebB.FussCatalan.wordValue_eq_of_step`: invariance under one isotopy move;
* `TemperleyLiebB.FussCatalan.tangleMap`: the value on tangles.
-/

namespace PlanarAlgebraB

universe u

variable {L : ℕ → Type u}

/-- The number of end points below a list of slices is determined by the number above it. -/
theorem Valid.right_unique : ∀ {w : List (Slice L)} {s : Bool} {c b b' : ℕ},
    Valid s c w b → Valid s c w b' → b = b'
  | [], _, _, _, _, h, h' => (h : _ = _).symm.trans h'
  | _ :: _, _, _, _, _, h, h' => Valid.right_unique h.2 h'.2

/-- The number of end points above a list of slices is determined by the number below it. -/
theorem Valid.left_unique : ∀ {w : List (Slice L)} {s : Bool} {c c' b : ℕ},
    Valid s c w b → Valid s c' w b → c = c'
  | [], _, _, _, _, h, h' => (h : _ = _).trans (h' : _ = _).symm
  | g :: _, _, c, c', _, h, h' => by
    have e := Valid.left_unique h.2 h'.2
    have h1 := h.1.pos_add_top_le
    have h2 := h'.1.pos_add_top_le
    omega

end PlanarAlgebraB

namespace TemperleyLiebB.FussCatalan

open PlanarAlgebraB PlanarAlgebraB.WordCalc ColourModel

universe u

variable {k : ℕ} [NeZero k] {K : Type u} [CommRing K] (a : Fin k → K)

/-- The slice with diagrams as labels has as many end points on its edges as the slice with
their basis vectors. -/
theorem top_bot_basisSlice (g : Slice fun j => AdmissibleDiagram k j) :
    (basisSlice a g).top = g.top ∧ (basisSlice a g).bot = g.bot :=
  ⟨Slice.top_relabel _ g, Slice.bot_relabel _ g⟩

/-- The value of a list of slices labelled by diagrams is a single diagram times the values of
some loops, and in each colour its matrix is the tensor evaluation of the list. -/
theorem exists_wordValue_eq : ∀ (v : List (Slice fun j => AdmissibleDiagram k j)) (c b : ℕ),
    Valid false c v b → ∀ h : Valid false c (v.map (basisSlice a)) b,
      ∃ (D : ColouredDiagram (colour k) (b * k) (c * k)) (e : Fin k → ℕ),
        wordValue a (v.map (basisSlice a)) c b h = Finsupp.single D (∏ i, a i ^ e i) ∧
        ∀ i, toMat c b (wordOp (boxMat i) v) = (2 : ℤ) ^ e i • mat i c b D.1
  | [], c, b, hv, h => by
    obtain rfl : c = b := hv
    refine ⟨ColouredDiagram.id (colour k) _, fun _ => 0, ?_, fun i => ?_⟩
    · show Finsupp.single _ 1 = _
      simp only [pow_zero, Finset.prod_const_one]
      rfl
    · rw [wordOp_nil, toMat_id, pow_zero, one_smul]
      exact (mat_id i c).symm
  | g :: v, c, b, hv, h => by
    obtain ⟨ht, hb⟩ := top_bot_basisSlice a g
    obtain ⟨D₁, hD₁, hm₁⟩ := exists_sliceValue_eq a g c hv.1 h.1
    obtain ⟨D₂, e₂, hD₂, hm₂⟩ := exists_wordValue_eq v
      (c - (basisSlice a g).top + (basisSlice a g).bot) b (by rw [ht, hb]; exact hv.2) h.2
    refine ⟨D₂.comp D₁, fun i => e₂ i + D₂.1.colouredLoops (colour k) i D₁.1, ?_, fun i => ?_⟩
    · show colouredCompose (colour k) a (wordValue a (v.map (basisSlice a)) _ b h.2)
        (sliceValue a (basisSlice a g) c h.1) = _
      rw [hD₁, hD₂, colouredCompose_single_single, mul_one, ← Finset.prod_mul_distrib]
      simp only [pow_add]
    · have hwf : Wf (c - g.top + g.bot) v b := PlanarAlgebraB.Tensor.wf_of_valid hv.2
      have e : c - (basisSlice a g).top + (basisSlice a g).bot = c - g.top + g.bot := by
        rw [ht, hb]
      have h1 := toMat_wordOp_append (boxMat i) c [g] hwf
      rw [show wordOp (boxMat i) [g] = sliceOp (boxMat i) g by
        rw [wordOp_cons, wordOp_nil, LinearMap.comp_id], hm₁ i] at h1
      rw [show g :: v = [g] ++ v from rfl, h1, ← e, hm₂ i, Matrix.mul_smul,
        mat_comp i D₂.2 D₁.2, smul_smul, ← pow_add]
      rfl

/-- Lists of slices labelled by diagrams with one tensor evaluation in every colour have one
value. -/
theorem wordValue_eq_of_toMat {v v' : List (Slice fun j => AdmissibleDiagram k j)} {c b : ℕ}
    (h : Valid false c (v.map (basisSlice a)) b) (h' : Valid false c (v'.map (basisSlice a)) b)
    (heq : ∀ i, toMat c b (wordOp (boxMat i) v) = toMat c b (wordOp (boxMat i) v')) :
    wordValue a (v.map (basisSlice a)) c b h = wordValue a (v'.map (basisSlice a)) c b h' := by
  obtain ⟨D, e, hD, hm⟩ := exists_wordValue_eq a v c b ((valid_basisSlice a).1 h) h
  obtain ⟨D', e', hD', hm'⟩ := exists_wordValue_eq a v' c b ((valid_basisSlice a).1 h') h'
  obtain ⟨rfl, rfl⟩ := eq_of_forall_mat (D := D) (D' := D') (e := e) (e' := e') fun i => by
    rw [← hm i, ← hm' i, heq i]
  rw [hD, hD']

/-- An isotopy move between lists of slices labelled by diagrams does not change the value. -/
theorem wordValue_basis_eq_of_step {v v' : List (Slice fun j => AdmissibleDiagram k j)}
    {p : Sigma (fun j => AdmissibleDiagram k j) → Prop} {c b : ℕ} (hs : Step p v v')
    (h : Valid false c (v.map (basisSlice a)) b) (h' : Valid false c (v'.map (basisSlice a)) b) :
    wordValue a (v.map (basisSlice a)) c b h = wordValue a (v'.map (basisSlice a)) c b h' :=
  wordValue_eq_of_toMat a h h' fun i => toMat_congr fun _ hx =>
    PlanarAlgebraB.Tensor.wordOp_eq_of_step (boxMat i) hs ((valid_basisSlice a).1 h) hx

/-! ### Values of concatenated lists and linearity in the labels -/

/-- The value of a concatenation is the composite of the values. -/
theorem wordValue_append : ∀ (u v : List (Slice fun j => FussCatalan K a j)) {c d b : ℕ}
    (hu : Valid false c u d) (hv : Valid false d v b) (h : Valid false c (u ++ v) b),
    wordValue a (u ++ v) c b h =
      colouredCompose (colour k) a (wordValue a v d b hv) (wordValue a u c d hu)
  | [], v, c, d, b, hu, hv, h => by
    obtain rfl : c = d := hu
    exact (colouredCompose_id_right (colour k) a _).symm
  | g :: u, v, c, d, b, hu, hv, h => by
    show colouredCompose (colour k) a (wordValue a (u ++ v) _ b h.2) (sliceValue a g c h.1) = _
    rw [wordValue_append u v hu.2 hv h.2]
    exact colouredCompose_assoc (colour k) a _ _ _

/-- The value of a list of slices is linear in the label of each box. -/
theorem exists_linearMap_wordValue_box {c d b j p : ℕ}
    {u v : List (Slice fun j => FussCatalan K a j)} (hu : Valid false c u d)
    (hv : Valid false d v b) (hp : p + j ≤ d) (hs : shade false p = false) :
    ∃ F : FussCatalan K a j →ₗ[K] (ColouredDiagram (colour k) (b * k) (c * k) →₀ K),
      ∀ (x : FussCatalan K a j) (h : Valid (L := fun j => FussCatalan K a j) false c
          (u ++ Slice.box p x :: v) b),
        wordValue a (u ++ Slice.box p x :: v) c b h = F x := by
  have hd : d - j + j = d := by omega
  have hvv : Valid false (d - j + j) v b := hd.symm ▸ hv
  have hbox : ∀ x : FussCatalan K a j,
      (Slice.box (L := fun j => FussCatalan K a j) p x).Fits false d := fun _ => ⟨hp, hs⟩
  let S : FussCatalan K a j →ₗ[K]
      (ColouredDiagram (colour k) ((d - j + j) * k) (d * k) →₀ K) :=
    { toFun := fun x => sliceValue a (Slice.box p x) d (hbox x)
      map_add' := fun x y => Finsupp.mapDomain_add
      map_smul' := fun r x => Finsupp.mapDomain_smul _ _ }
  exact ⟨(colouredCompose (colour k) a).flip (wordValue a u c d hu) ∘ₗ
    colouredCompose (colour k) a (wordValue a v _ b hvv) ∘ₗ S,
    fun x h => wordValue_append a u (Slice.box p x :: v) hu ⟨hbox x, hvv⟩ h⟩

/-- An identity that is linear in a label holds for every label once it holds for the basis
vectors. -/
theorem wordValue_box_induction {c b c' b' j p p' : ℕ}
    {u v u' v' : List (Slice fun j => FussCatalan K a j)}
    (T : (ColouredDiagram (colour k) (b * k) (c * k) →₀ K) →ₗ[K]
      (ColouredDiagram (colour k) (b' * k) (c' * k) →₀ K))
    (hbasis : ∀ (D : AdmissibleDiagram k j)
      (h : Valid (L := fun j => FussCatalan K a j) false c
        (u ++ Slice.box p (basis K a j D) :: v) b)
      (h' : Valid (L := fun j => FussCatalan K a j) false c'
        (u' ++ Slice.box p' (basis K a j D) :: v') b'),
      T (wordValue a _ c b h) = wordValue a _ c' b' h')
    (x : FussCatalan K a j)
    (h : Valid (L := fun j => FussCatalan K a j) false c (u ++ Slice.box p x :: v) b)
    (h' : Valid (L := fun j => FussCatalan K a j) false c' (u' ++ Slice.box p' x :: v') b') :
    T (wordValue a _ c b h) = wordValue a _ c' b' h' := by
  obtain ⟨d, hu, ⟨⟨hp, hs⟩, hv⟩⟩ := h.of_append
  obtain ⟨d', hu', ⟨⟨hp', hs'⟩, hv'⟩⟩ := h'.of_append
  have hp₁ : p + j ≤ d := hp
  have hp₁' : p' + j ≤ d' := hp'
  change Valid false (d - j + j) v b at hv
  change Valid false (d' - j + j) v' b' at hv'
  rw [show d - j + j = d by omega] at hv
  rw [show d' - j + j = d' by omega] at hv'
  obtain ⟨F, hF⟩ := exists_linearMap_wordValue_box a hu hv hp₁ hs
  obtain ⟨F', hF'⟩ := exists_linearMap_wordValue_box a hu' hv' hp₁' hs'
  have hval : ∀ y : FussCatalan K a j,
      Valid (L := fun j => FussCatalan K a j) false c (u ++ Slice.box p y :: v) b :=
    fun y => hu.append ⟨⟨hp₁, hs⟩, by
      show Valid false (d - j + j) v b
      rwa [show d - j + j = d by omega]⟩
  have hval' : ∀ y : FussCatalan K a j,
      Valid (L := fun j => FussCatalan K a j) false c' (u' ++ Slice.box p' y :: v') b' :=
    fun y => hu'.append ⟨⟨hp₁', hs'⟩, by
      show Valid false (d' - j + j) v' b'
      rwa [show d' - j + j = d' by omega]⟩
  have hTF : T ∘ₗ F = F' := (basis K a j).ext fun D => by
    rw [LinearMap.comp_apply, ← hF _ (hval _), ← hF' _ (hval' _)]
    exact hbasis D _ _
  rw [hF x h, hF' x h', ← hTF, LinearMap.comp_apply]

/-! ### Invariance under isotopy -/

/-- Lists that are images of lists labelled by diagrams related by an isotopy move have one
value. -/
theorem wordValue_eq_of_basis_step {l l' : List (Slice fun j => FussCatalan K a j)}
    (v v' : List (Slice fun j => AdmissibleDiagram k j)) (e : l = v.map (basisSlice a))
    (e' : l' = v'.map (basisSlice a)) (hs : Step (fun _ => True) v v') {c b : ℕ}
    (h : Valid false c l b) (h' : Valid false c l' b) :
    wordValue a l c b h = wordValue a l' c b h' := by
  subst e
  subst e'
  exact wordValue_basis_eq_of_step a hs h h'

/-- Height exchange of two slices does not change the value. -/
theorem wordValue_exchange (g : Slice fun j => FussCatalan K a j)
    (t : Bool ⊕ Sigma fun j => FussCatalan K a j) (d : ℕ) {c b : ℕ}
    (h : Valid false c [g, (g.pos + g.bot + d, t)] b)
    (h' : Valid false c [(g.pos + g.top + d, t), g] b) :
    wordValue a _ c b h = wordValue a _ c b h' := by
  have step : ∀ (g₀ : Slice fun j => AdmissibleDiagram k j)
      (t₀ : Bool ⊕ Sigma fun j => AdmissibleDiagram k j),
      Step (fun _ => True) [g₀, (g₀.pos + g₀.bot + d, t₀)] [(g₀.pos + g₀.top + d, t₀), g₀] :=
    fun g₀ t₀ => ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inl ⟨g₀, t₀, d, rfl, rfl⟩)⟩
  obtain ⟨q, c₁ | ⟨j, x⟩⟩ := g <;> rcases t with c₂ | ⟨j', y⟩
  · exact wordValue_eq_of_basis_step a _ _ (by cases c₁ <;> rfl) (by cases c₁ <;> rfl)
      (step (q, Sum.inl c₁) (Sum.inl c₂)) h h'
  · refine wordValue_box_induction a LinearMap.id
      (u := [(q, Sum.inl c₁)]) (v := []) (u' := []) (v' := [(q, Sum.inl c₁)]) (fun D h h' => ?_)
      y h h'
    exact wordValue_eq_of_basis_step a _ _ (by cases c₁ <;> rfl) (by cases c₁ <;> rfl)
      (step (q, Sum.inl c₁) (Sum.inr ⟨j', D⟩)) h h'
  · refine wordValue_box_induction a LinearMap.id
      (u := []) (v := [(q + j + d, Sum.inl c₂)]) (u' := [(q + j + d, Sum.inl c₂)]) (v' := [])
      (fun D h h' => ?_) x h h'
    exact wordValue_eq_of_basis_step a _ _ rfl rfl (step (q, Sum.inr ⟨j, D⟩) (Sum.inl c₂)) h h'
  · refine wordValue_box_induction a LinearMap.id
      (u := []) (v := [Slice.box (q + j + d) y]) (u' := [Slice.box (q + j + d) y]) (v' := [])
      (fun D h h' => ?_) x h h'
    refine wordValue_box_induction a LinearMap.id
      (u := [Slice.box q (basis K a j D)]) (v := []) (u' := [])
      (v' := [Slice.box q (basis K a j D)]) (fun D' h h' => ?_) y h h'
    exact wordValue_eq_of_basis_step a _ _ rfl rfl
      (step (q, Sum.inr ⟨j, D⟩) (Sum.inr ⟨j', D'⟩)) h h'

/-- Removing a zigzag does not change the value. -/
theorem wordValue_snake {l : List (Slice fun j => FussCatalan K a j)} (hl : Snake l) {c b : ℕ}
    (h : Valid false c l b) (h' : Valid (L := fun j => FussCatalan K a j) false c [] b) :
    wordValue a l c b h = wordValue a [] c b h' := by
  obtain ⟨q, rfl | rfl⟩ := hl
  · exact wordValue_eq_of_basis_step a [Slice.cap q, Slice.cup (q + 1)] [] rfl rfl
      ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨q, Or.inl rfl⟩, rfl⟩⟩ h h'
  · exact wordValue_eq_of_basis_step a [Slice.cap (q + 1), Slice.cup q] [] rfl rfl
      ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨q, Or.inr rfl⟩, rfl⟩⟩ h h'

/-- A full turn of a box does not change the value. -/
theorem wordValue_rotation {p : Sigma (fun j => FussCatalan K a j) → Prop}
    {l l' : List (Slice fun j => FussCatalan K a j)} (hl : Rotation p l l') {c b : ℕ}
    (h : Valid false c l b) (h' : Valid false c l' b) :
    wordValue a l c b h = wordValue a l' c b h' := by
  obtain ⟨q, j, x, -, rfl, rfl | rfl⟩ := hl
  all_goals
    refine wordValue_box_induction a LinearMap.id (u := []) (v := [])
      (fun D h h' => ?_) x h h'
  · refine wordValue_eq_of_basis_step a [Slice.box q D]
      ((List.range (j + j)).map (fun t => Slice.cap (q + t)) ++ Slice.box (q + (j + j)) D ::
        (List.range (j + j)).reverse.map (fun t => Slice.cup (q + j + t))) rfl ?_
      ⟨[], [], _, _, rfl, by simp, Or.inr (Or.inr ⟨q, j, D, trivial, rfl, Or.inl rfl⟩)⟩ h h'
    simp [basisSlice, Slice.relabel_cap, Slice.relabel_cup, Slice.relabel_box, Function.comp_def]
  · refine wordValue_eq_of_basis_step a [Slice.box q D]
      ((List.range (j + j)).map (fun t => Slice.cap (q + j + t)) ++ Slice.box (q + (j + j)) D ::
        (List.range (j + j)).reverse.map (fun t => Slice.cup (q + t))) rfl ?_
      ⟨[], [], _, _, rfl, by simp, Or.inr (Or.inr ⟨q, j, D, trivial, rfl, Or.inr rfl⟩)⟩ h h'
    simp [basisSlice, Slice.relabel_cap, Slice.relabel_cup, Slice.relabel_box, Function.comp_def]

/-- **The value of a list of slices does not change under isotopy.** -/
theorem wordValue_eq_of_step {p : Sigma (fun j => FussCatalan K a j) → Prop}
    {w w' : List (Slice fun j => FussCatalan K a j)} (hs : Step p w w') {c b : ℕ}
    (h : Valid false c w b) (h' : Valid false c w' b) :
    wordValue a w c b h = wordValue a w' c b h' := by
  obtain ⟨u, v, l, l', rfl, rfl, hl⟩ := hs
  obtain ⟨d, hul, hv⟩ := h.of_append
  obtain ⟨d₀, hu, hl₁⟩ := hul.of_append
  have hl₂ : Valid false d₀ l' d := by
    obtain ⟨d', hul', hv'⟩ := h'.of_append
    obtain ⟨d₀', hu', hl₂⟩ := hul'.of_append
    obtain rfl : d₀ = d₀' := hu.right_unique hu'
    obtain rfl : d = d' := hv.left_unique hv'
    exact hl₂
  rw [wordValue_append a (u ++ l) v (hu.append hl₁) hv h,
    wordValue_append a (u ++ l') v (hu.append hl₂) hv h', wordValue_append a u l hu hl₁ _,
    wordValue_append a u l' hu hl₂ _]
  suffices e : wordValue a l d₀ d hl₁ = wordValue a l' d₀ d hl₂ by rw [e]
  rcases hl with ⟨hsn, rfl⟩ | hx | hr
  · exact wordValue_snake a hsn hl₁ hl₂
  · obtain ⟨g, t, e, rfl, rfl⟩ := hx
    exact wordValue_exchange a g t e hl₁ hl₂
  · exact wordValue_rotation a hr hl₁ hl₂

/-- The value of tangles under doubling of strings. -/
noncomputable def tangleMap {n : ℕ} :
    TangleB (fun j => FussCatalan K a j) false n n → FussCatalan K a n :=
  Quot.lift (fun w => tangleValue a w.1 w.2) fun w w' hs => wordValue_eq_of_step a hs w.2 w'.2

/-- On the tangle of a list of slices the value is that of the list. -/
theorem tangleMap_ofWord {n : ℕ} (w : List (Slice fun j => FussCatalan K a j))
    (h : Valid false n w n) : tangleMap a (TangleB.ofWord w h) = tangleValue a w h :=
  rfl

end TemperleyLiebB.FussCatalan
