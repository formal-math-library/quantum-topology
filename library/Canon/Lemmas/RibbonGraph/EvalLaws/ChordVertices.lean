/-
Ribbon diagrams with coupons put on chords.
-/
import Canon.Lemmas.DefectTQFT.CouponChange.Value
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordInsert

/-!
# Coupons on the chords of a diagram

Let a diagram have the chords of disjoint squares, directed upwards. Then there is a diagram with a
coupon on each of these squares instead of the chord, coloured by any endomorphism of the colour of
the ribbon. Its value does not change when the coupons are coloured by identities, and it is linear
in each of them.

## Main definitions

* `RibbonGraphB.Figure.vertices`: a figure with coupons on squares instead of their chords.
* `RibbonGraphB.Diagram.HasChords`: the diagram has the chords of disjoint squares.

## Main results

* `RibbonGraphB.Diagram.HasChords.exists_figure_eq`: the diagram with the coupons exists.
* `RibbonGraphB.Diagram.HasChords.presentedVal_eq`: coupons coloured by identities.
* `RibbonGraphB.Diagram.HasChords.sum_smul_presentedVal_eq_zero`: linearity in a coupon.
-/

open CategoryTheory MonoidalCategory Set DefectTQFT.RT
open scoped ContDiff

noncomputable section

universe w w' v u

namespace RibbonGraphB

section Figures

variable {C : Type u} [Category.{v} C] {ι : Type w}

/-- A morphism as one between the objects of another arrow. -/
theorem exists_arrow_mk_eq {P Q P' Q' : C} {a : P ⟶ Q} {a' : P' ⟶ Q'}
    (e : Arrow.mk a' = Arrow.mk a) (g : P ⟶ Q) : ∃ g' : P' ⟶ Q', Arrow.mk g' = Arrow.mk g := by
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 e
  exact ⟨g, rfl⟩

/-- The figure `T` with coupons on the squares `s j`, for `j` in `S`, coloured by `f j`, instead of
the chords of the squares from the points `x j false` of the bottom bases to the points `x j true`
of the top bases. -/
def Figure.vertices (T : Figure C) (s : ι → ℝ × ℝ → ℝ × ℝ × ℝ) (x : ι → Bool → ℝ)
    (f : ι → Arrow C) (S : Set ι) : Figure C :=
  ({z ∈ T.1 | ∀ j ∈ S, z.1 ∉ (fun q => s j (chord (x j false) (x j true) q)) '' Ioo 0 1},
    T.2 ∪ (fun j => (unitSquare.domRestrict (s j), f j)) '' S)

end Figures

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {ι : Type w}

/-- The diagram has the chords of the squares `s j`, which are pairwise disjoint, as pieces of
ribbons of colour `X j` directed upwards through them. -/
structure HasChords (Y : Diagram A B) (s : ι → ℝ × ℝ → ℝ × ℝ × ℝ) (x : ι → Bool → ℝ)
    (X : ι → C) : Prop where
  hasChord : ∀ j, Y.HasChord (s j) (x j false) (x j true) (X j) true
  disjoint : Pairwise fun i j => Disjoint (s i '' unitSquare) (s j '' unitSquare)

namespace HasChords

variable {Y : Diagram A B} {s : ι → ℝ × ℝ → ℝ × ℝ × ℝ} {x : ι → Bool → ℝ} {X : ι → C}
  (h : Y.HasChords s x X)

include h

/-- Two of the squares with the same image are one. -/
theorem eq_of_range_eq {i j : ι}
    (e : range (unitSquare.domRestrict (s i)) = range (unitSquare.domRestrict (s j))) : i = j := by
  by_contra hne
  rw [range_domRestrict, range_domRestrict] at e
  have h0 : s i (0, 0) ∈ s i '' unitSquare :=
    mem_image_of_mem _ ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  exact disjoint_left.1 (h.disjoint hne) h0 (e ▸ h0)

/-- No coupon of the diagram has the image of one of the squares. -/
theorem range_ne (j : ι) {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ Y.figure.2) :
    range w.1 ≠ range (unitSquare.domRestrict (s j)) := by
  obtain ⟨c, rfl⟩ := hw
  intro e
  have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  obtain ⟨q, hq⟩ := e.ge (mem_range_self (⟨(0, 0), h0⟩ : unitSquare))
  exact (h.hasChord j).ne_plaque (0, 0) h0 c q q.2 hq.symm

/-- Recolouring one of the squares. -/
theorem recolourSquare_vertices [DecidableEq ι] (f : ι → Arrow C) (S : Set ι) (j : ι)
    (g : Arrow C) :
    recolourSquare (range (unitSquare.domRestrict (s j))) g '' (Y.figure.vertices s x f S).2 =
      (Y.figure.vertices s x (Function.update f j g) S).2 := by
  simp only [Figure.vertices]
  rw [image_union, recolourSquare_image_eq_self g fun w hw => h.range_ne j hw, image_image]
  refine congrArg _ (image_congr fun i _ => ?_)
  rw [recolourSquare]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg fun e => hij (h.eq_of_range_eq e), Function.update_of_ne hij]

/-- The chord of a further square of a diagram with coupons on some of them. -/
theorem hasChord_of_figure_eq {f : ι → Arrow C} {S : Set ι} {W : Diagram A B}
    (hW : W.figure = Y.figure.vertices s x f S) {j : ι} (hj : j ∉ S) :
    W.HasChord (s j) (x j false) (x j true) (X j) true := by
  refine (h.hasChord j).congr (fun q hq c q' hq' e => ?_) fun z hz => ?_
  · have hc : (unitSquare.domRestrict (W.plaque c), Arrow.mk (W.colouring.coupon c)) ∈
        W.figure.2 := ⟨c, rfl⟩
    rw [hW] at hc
    obtain ⟨c', hc'⟩ | ⟨i, hi, hc'⟩ := hc
    · exact (h.hasChord j).ne_plaque q hq c' q' hq'
        (e.trans (congrFun (congrArg Prod.fst hc') ⟨q', hq'⟩).symm)
    · exact disjoint_left.1 (h.disjoint fun e : i = j => hj (e ▸ hi))
        ⟨q', hq', congrFun (congrArg Prod.fst hc') ⟨q', hq'⟩⟩ ⟨q, hq, e⟩
  · rw [hW]
    refine ⟨fun hz => hz.1, fun hzY => ⟨hzY, ?_⟩⟩
    rintro i hi ⟨u, hu, e⟩
    exact disjoint_left.1 (h.disjoint fun e : i = j => hj (e ▸ hi))
      ⟨_, (h.hasChord i).chord_mem_unitSquare ⟨hu.1.le, hu.2.le⟩, e⟩ hz

/-- A further coupon, coloured by an identity, is a mark. -/
theorem exists_isErasure [DecidableEq ι] {f : ι → Arrow C} {S : Set ι} {W : Diagram A B}
    (hW : W.figure = Y.figure.vertices s x f S) {j : ι} (hj : j ∉ S) :
    ∃ (W' : Diagram A B) (c : Fin W'.graph.coupons), W'.IsErasure c (x j false) (x j true) W ∧
      unitSquare.domRestrict (W'.plaque c) = unitSquare.domRestrict (s j) ∧
      Arrow.mk (W'.colouring.coupon c) = Arrow.mk (𝟙 (X j)) ∧
      W'.figure =
        Y.figure.vertices s x (Function.update f j (Arrow.mk (𝟙 (X j)))) (insert j S) := by
  obtain ⟨W', c, her, hpl, harr⟩ := (h.hasChord_of_figure_eq hW hj).exists_isErasure
  rw [if_pos rfl] at harr
  refine ⟨W', c, her, hpl, harr, Prod.ext ?_ ?_⟩
  · have hch : (fun q => W'.plaque c (chord (x j false) (x j true) q)) '' Ioo 0 1 =
        (fun q => s j (chord (x j false) (x j true) q)) '' Ioo 0 1 :=
      image_congr fun q hq => congrFun hpl ⟨_, (h.hasChord j).chord_mem_unitSquare
        ⟨hq.1.le, hq.2.le⟩⟩
    rw [her.ribbons, hch, hW]
    ext z
    simp only [Figure.vertices, mem_ofPred_eq, forall_mem_insert]
    tauto
  · have hc : (unitSquare.domRestrict (W'.plaque c), Arrow.mk (W'.colouring.coupon c)) ∈
        W'.figure.2 := ⟨c, rfl⟩
    rw [← insert_eq_of_mem hc, ← insert_sdiff_singleton, ← her.coupons, hpl, harr, hW]
    simp only [Figure.vertices]
    rw [image_insert_eq, Function.update_self, union_insert]
    refine congrArg _ (congrArg _ (image_congr fun i hi => ?_))
    rw [Function.update_of_ne fun e : i = j => hj (e ▸ hi)]

/-- **Coupons can be put on the squares**, coloured by any endomorphisms of the colours of the
ribbons. -/
theorem exists_figure_eq (φ : ∀ j, X j ⟶ X j) {S : Set ι} (hS : S.Finite) :
    ∃ W : Diagram A B, W.figure = Y.figure.vertices s x (fun j => Arrow.mk (φ j)) S := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨Y, by simp [Figure.vertices]⟩
  | @insert j S hj _ ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨W', c, -, hpl, harr, hW'⟩ := h.exists_isErasure hW hj
    obtain ⟨g, hg⟩ := exists_arrow_mk_eq harr (φ j)
    refine ⟨withCoupon W' c g, Prod.ext ((congrArg Prod.fst hW').trans rfl) ?_⟩
    rw [figure_snd_withCoupon, hW', hpl, h.recolourSquare_vertices, Function.update_idem, hg,
      Function.update_eq_self j (fun j => Arrow.mk (φ j))]

section Value

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)

/-- **Coupons coloured by identities do not change the value.** -/
theorem presentedVal_eq {S : Set ι} (hS : S.Finite) {W : Diagram A B}
    (hW : W.figure = Y.figure.vertices s x (fun j => Arrow.mk (𝟙 (X j))) S) :
    W.presentedVal hθ hA hB = Y.presentedVal hθ hA hB := by
  classical
  induction S, hS using Set.Finite.induction_on generalizing W with
  | empty => exact presentedVal_eq_of_figure_eq hθ hA hB (hW.trans (by simp [Figure.vertices]))
  | @insert j S hj hS ih =>
    obtain ⟨W₀, hW₀⟩ := h.exists_figure_eq (fun j => 𝟙 (X j)) hS
    obtain ⟨W', c, her, -, -, hW'⟩ := h.exists_isErasure hW₀ hj
    rw [Function.update_eq_self j (fun j => Arrow.mk (𝟙 (X j)))] at hW'
    rw [presentedVal_eq_of_figure_eq hθ hA hB (hW.trans hW'.symm), her.presentedVal_eq hθ hA hB,
      ih hW₀]

variable {k : Type w'} [Semiring k] [Linear k C] [MonoidalLinear k C] {κ : Type*} [Fintype κ]

/-- **The value is linear in each of the coupons.** -/
theorem sum_smul_presentedVal_eq_zero [DecidableEq ι] (φ : ∀ j, X j ⟶ X j) {S : Set ι}
    (hS : S.Finite) {j : ι} (hj : j ∈ S) {g : κ → (X j ⟶ X j)} {t : κ → k}
    (hg : ∑ a, t a • g a = 0) {W : κ → Diagram A B}
    (hW : ∀ a, (W a).figure =
      Y.figure.vertices s x (fun i => Arrow.mk (Function.update φ j (g a) i)) S) :
    ∑ a, t a • (W a).presentedVal hθ hA hB = 0 := by
  obtain ⟨W₀, hW₀⟩ := h.exists_figure_eq φ hS
  obtain ⟨c, hc⟩ : (unitSquare.domRestrict (s j), Arrow.mk (φ j)) ∈ W₀.figure.2 := by
    rw [hW₀]
    exact Or.inr ⟨j, hj, rfl⟩
  have hpl : unitSquare.domRestrict (W₀.plaque c) = unitSquare.domRestrict (s j) :=
    congrArg Prod.fst hc
  obtain ⟨g', hg', hlin⟩ := exists_castFamily (k := k) (congrArg Prod.snd hc) g
  rw [← sum_smul_presentedVal_withCoupon_eq_zero W₀ hθ hA hB (hlin t hg)]
  refine Finset.sum_congr rfl fun a _ => congrArg (t a • ·)
    (presentedVal_eq_of_figure_eq hθ hA hB
      ((hW a).trans (Prod.ext (congrArg Prod.fst hW₀).symm ?_)))
  rw [figure_snd_withCoupon, hW₀, hpl, h.recolourSquare_vertices, hg' a]
  refine congrArg (fun f => (Y.figure.vertices s x f S).2) (funext fun i => ?_)
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Function.update_of_ne hij, Function.update_of_ne hij]

end Value

section Sum

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
  {k : Type w'} [CommRing k] [Linear k C] [MonoidalLinear k C] [Fintype ι]

/-- The value of the diagram with coupons, as a multilinear map. -/
def vertexVal : MultilinearMap k (fun j => X j ⟶ X j) (A.evalObj ⟶ B.evalObj) := by
  let V (φ : ∀ j, X j ⟶ X j) := (h.exists_figure_eq φ finite_univ).choose.presentedVal hθ hA hB
  have hV [DecidableEq ι] (φ : ∀ j, X j ⟶ X j) (j : ι) {n : ℕ} (g : Fin n → (X j ⟶ X j))
      (t : Fin n → k) (hg : ∑ a, t a • g a = 0) :
      ∑ a, t a • V (Function.update φ j (g a)) = 0 :=
    h.sum_smul_presentedVal_eq_zero hθ hA hB φ finite_univ (mem_univ j) hg
      fun a => (h.exists_figure_eq _ finite_univ).choose_spec
  refine ⟨V, fun φ j f g => ?_, fun φ j t f => ?_⟩
  · have key := hV φ j ![f + g, f, g] ![1, -1, -1] (by simp [Fin.sum_univ_succ]; abel)
    rw [Fin.sum_univ_three] at key
    refine sub_eq_zero.1 (Eq.trans ?_ key)
    simp only [Matrix.cons_val, one_smul, neg_smul]
    abel
  · have key := hV φ j ![t • f, f] ![1, -t] (by simp [Fin.sum_univ_succ])
    rw [Fin.sum_univ_two] at key
    refine sub_eq_zero.1 (Eq.trans ?_ key)
    simp only [Matrix.cons_val, one_smul, neg_smul]
    abel

theorem presentedVal_eq_vertexVal {φ : ∀ j, X j ⟶ X j} {W : Diagram A B}
    (hW : W.figure = Y.figure.vertices s x (fun j => Arrow.mk (φ j)) univ) :
    W.presentedVal hθ hA hB = h.vertexVal hθ hA hB (k := k) φ :=
  presentedVal_eq_of_figure_eq hθ hA hB
    (hW.trans (h.exists_figure_eq φ finite_univ).choose_spec.symm)

/-- **The value with sums on the coupons** is the sum of the values with the summands. -/
theorem presentedVal_eq_sum [DecidableEq ι] {κ : Type*} [Fintype κ] {t : κ → k}
    {g : ∀ j, κ → (X j ⟶ X j)} {W : Diagram A B} (hW : W.figure =
      Y.figure.vertices s x (fun j => Arrow.mk (∑ a, t a • g j a)) univ)
    {Wr : (ι → κ) → Diagram A B} (hWr : ∀ r, (Wr r).figure =
      Y.figure.vertices s x (fun j => Arrow.mk (g j (r j))) univ) :
    W.presentedVal hθ hA hB = ∑ r, (∏ j, t (r j)) • (Wr r).presentedVal hθ hA hB := by
  rw [h.presentedVal_eq_vertexVal hθ hA hB (k := k) hW, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ _ (fun j => t (r j)),
    h.presentedVal_eq_vertexVal hθ hA hB (k := k) (hWr r)]

end Sum

end HasChords

end Diagram

end RibbonGraphB

end
