/-
The level of the coupons of a presentation as a diagram.
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.CouponLevel
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.Labels
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.LevelTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Juxtaposed
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SidesJoined
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.PresentationChains

/-!
# The diagram of the level of the coupons

Segment by segment, between planes half way between neighbouring slots, the level of the coupons
is an upright coupon or a whole strand.  Side by side they make a diagram whose figure is that of
the level and whose value is the morphism of the level between the products of the colours.

## Main definitions

* `ShortProofs.SurgeryHQFT.slotsFigure`: straight ribbons over some slots of a row.
* `ShortProofs.SurgeryHQFT.segmentsFigure`: the figure of a run of segments from a slot on.

## Main results

* `ShortProofs.SurgeryHQFT.slotLabel_below`: the labels at the slots below the word.
* `ShortProofs.SurgeryHQFT.pointList_drawnRow`: the points of a row in their order.
* `ShortProofs.SurgeryHQFT.exists_segmentsDiagram`: a run of segments as a diagram.
* `ShortProofs.SurgeryHQFT.exists_levelDiagram`: the level of the coupons as a diagram.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT RibbonGraphB FieldTheoryResults.SurgeryHQFT Set
open FieldTheoryResults.Orbifold (LiesIn)
open RibbonDiagramB (signedObj arrow_comp_congr arrow_tensor_congr)
open TensorCat.BraidedGCrossed (overPUnit)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- Casts about a composite of three morphisms do not change it as an arrow. -/
theorem arrow_mk_strip {C : Type u} [Category.{v} C] {M₀ M₁ M₂ M₃ M₄ M₅ : C} (e : M₀ = M₁)
    (a : M₁ ⟶ M₂) (b : M₂ ⟶ M₃) (c : M₃ ⟶ M₄) (e' : M₄ = M₅) :
    Arrow.mk (eqToHom e ≫ a ≫ b ≫ c ≫ eqToHom e') = Arrow.mk (a ≫ b ≫ c) := by
  subst e e'
  simp

section Labels

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The row below the coupons has as many entries as the row above them. -/
theorem length_layerBottom_eq {m : ℕ} {ι : Type} {inputs outputs : Fin m → List (G × ι)}
    (shift : Fin m → G) (hlen : ∀ c, (inputs c).length = (outputs c).length) :
    ∀ segs : List (Fin m ⊕ (G × ι)),
      (layerBottom outputs shift segs).length = (layerTop inputs shift segs).length
  | [] => rfl
  | .inl c :: r => by simp [layerTop, layerBottom, hlen, length_layerBottom_eq shift hlen r]
  | .inr a :: r => by simp [layerTop, layerBottom, length_layerBottom_eq shift hlen r]

/-- The labels of the row below the word are those of the slots, moved back along the strands. -/
theorem slotLabel_below (j : Fin Q.slots) :
    (layerBottom P.drawnOutputs Q.shift Q.segments)[(j : ℕ)]?.map Prod.snd =
      some (slotLabel Q ((Braid.strandPerm Q.word).symm j)) := by
  have hl : (layerBottom P.drawnOutputs Q.shift Q.segments).length = Q.slots := by
    rw [length_layerBottom_eq (inputs := P.drawnInputs) Q.shift
      (fun c => by rw [P.length_drawnInputs, P.length_drawnOutputs]), Q.length_eq]
  set y := (Braid.strandPerm Q.word).symm j with hy
  have h := getElem?_wordRow_snd (d := Sum.elim P.colouring.degree Q.linkDegree) Q.word
    (layerBottom P.drawnOutputs Q.shift Q.segments) hl y
  rw [Q.row_eq, List.getElem?_eq_getElem (y.isLt.trans_eq Q.length_eq.symm)] at h
  simpa [hy, slotLabel] using h.symm

end Labels

section Rows

variable {A : Type u} {ι : Type} (n : ℕ) (σ : ι → A × Bool)

/-- The points of a row from the slot `o` on. -/
def rowPts (o : ℕ) (l : List (PUnit.{1} × ι)) : Set ((ℝ × ℝ) × (ℝ × ℝ) × A × Bool) :=
  {p | ∃ j a, l[j]? = some a ∧
    p = (drawnPlace n ((o + j : ℕ) : ℂ), ((1 : ℝ), (0 : ℝ)), (σ a.2).1, (σ a.2).2)}

variable {n σ} {o : ℕ} {l l' : List (PUnit.{1} × ι)} {Z : Boundary A}

/-- The places of the slots lie in the plane of the centres. -/
theorem fst_drawnPlace_natCast (j : ℕ) : (drawnPlace n (j : ℂ)).1 = 1 / 2 := by
  simp [drawnPlace_natCast]

/-- The points of two rows side by side. -/
theorem rowPts_append :
    rowPts n σ o (l ++ l') = rowPts n σ o l ∪ rowPts n σ (o + l.length) l' := by
  ext p
  constructor
  · rintro ⟨j, a, hj, rfl⟩
    rcases Nat.lt_or_ge j l.length with h | h
    · exact Or.inl ⟨j, a, by rwa [List.getElem?_append_left h] at hj, rfl⟩
    · refine Or.inr ⟨j - l.length, a, by rwa [List.getElem?_append_right h] at hj, ?_⟩
      rw [show o + l.length + (j - l.length) = o + j by omega]
  · rintro (⟨j, a, hj, rfl⟩ | ⟨j, a, hj, rfl⟩)
    · exact ⟨j, a, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1], rfl⟩
    · exact ⟨l.length + j, a, by
        rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left], by rw [Nat.add_assoc]⟩

/-- The points of a row as a range over its slots. -/
theorem rowPts_eq_range {r : ℕ} (e : l.length = r) :
    rowPts n σ o l = range fun i : Fin r => (((1 : ℝ) / 2, (drawnPlace n ((o + i : ℕ) : ℂ)).2),
      ((1 : ℝ), (0 : ℝ)), (σ (l[(i : ℕ)]'(i.isLt.trans_eq e.symm)).2).1,
        (σ (l[(i : ℕ)]'(i.isLt.trans_eq e.symm)).2).2) := by
  subst e
  ext p
  constructor
  · rintro ⟨j, a, hj, rfl⟩
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    exact ⟨⟨j, h⟩, Prod.ext (Prod.ext (fst_drawnPlace_natCast _).symm rfl) rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, _, List.getElem?_eq_getElem i.isLt,
      Prod.ext (Prod.ext (fst_drawnPlace_natCast _).symm rfl) rfl⟩

/-- A row of slots is centred. -/
theorem isCentred_of_rowPts (h : Z.pts = rowPts n σ o l) : Z.IsCentred := by
  intro a ha
  obtain ⟨j, b, -, rfl⟩ := h ▸ ha
  exact ⟨fst_drawnPlace_natCast _, rfl⟩

/-- The places from a slot on increase. -/
theorem strictMono_drawnPlace_add (n o : ℕ) {r : ℕ} :
    StrictMono fun i : Fin r => (drawnPlace n ((o + i : ℕ) : ℂ)).2 := fun i j h => by
  simp only [drawnPlace_natCast]
  refine (div_lt_div_iff_of_pos_right (by positivity)).2 (add_lt_add_left ?_ _)
  exact_mod_cast Nat.add_lt_add_left h o

/-- **The points of a row in their order.** -/
theorem pointList_drawnRow (a : Fin n → A × Bool) :
    (drawnRow a).pointList = List.ofFn fun j : Fin n =>
      (drawnPlace n ((j : ℕ) : ℂ), ((1 : ℝ), (0 : ℝ)), (a j).1, (a j).2) := by
  refine (Boundary.eq_pointList _
    (List.pairwise_ofFn.2 fun i j h => Or.inl (strictMono_drawnPlace_slot h)) fun p => ?_).symm
  rw [List.mem_ofFn]
  rfl

variable [Category.{v} A] [MonoidalCategory A] [RightRigidCategory A]

/-- A point stands for its signed colour. -/
theorem ptObj_signed (z : ℝ × ℝ) (v : ℝ × ℝ) (a : A × Bool) :
    Boundary.ptObj (z, v, a.1, a.2) = signedObj a := by
  rcases a with ⟨V, _ | _⟩ <;> rfl

/-- The objects of a row. -/
theorem map_ptObj_drawnRow_ofFn (a : Fin n → A × Bool) :
    (drawnRow a).pointList.map Boundary.ptObj = List.ofFn fun j => signedObj (a j) := by
  rw [pointList_drawnRow, List.map_ofFn]
  exact congrArg List.ofFn (funext fun j => ptObj_signed _ _ (a j))

/-- The objects of a row from a slot on, in their order. -/
theorem map_ptObj_of_rowPts (h : Z.pts = rowPts n σ o l) :
    Z.pointList.map Boundary.ptObj = l.map fun p => signedObj (σ p.2) := by
  have hl : (List.ofFn fun i : Fin l.length => (((1 : ℝ) / 2,
      (drawnPlace n ((o + i : ℕ) : ℂ)).2), ((1 : ℝ), (0 : ℝ)), (σ l[i].2).1, (σ l[i].2).2)) =
      Z.pointList := by
    refine Boundary.eq_pointList Z
      (List.pairwise_ofFn.2 fun i j hij => Or.inl (strictMono_drawnPlace_add n o hij)) fun p => ?_
    rw [List.mem_ofFn, h, rowPts_eq_range rfl]
    rfl
  rw [← hl, List.map_ofFn]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply]
  exact ptObj_signed _ _ _

end Rows

section Figures

variable {A : Type u} [Category.{v} A] {ι : Type} (n : ℕ) (σ : ι → A × Bool)

/-- The straight ribbons between two heights over the chosen slots of a row from the slot `o`
on. -/
def slotsFigure (s t : ℝ) (o : ℕ) (l : List (PUnit.{1} × ι)) (keep : ℕ → Prop) : Figure A :=
  ⨆ (j : ℕ) (a : PUnit.{1} × ι) (_ : l[j]? = some a) (_ : keep j),
    curveFigureOn (Icc s t)
      (fun h => ((drawnPlace n ((o + j : ℕ) : ℂ)).1, (drawnPlace n ((o + j : ℕ) : ℂ)).2, h))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (σ a.2).2) (σ a.2).1

/-- The square of a coupon of size `r` from the slot `s` on. -/
def slotsSquare (s r : ℕ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let p : ℝ := (s : ℝ) - 3 / 8
  let lo := (drawnPlace n (p : ℂ)).2
  let hi := (drawnPlace n ((p + ((r : ℝ) - 1 / 4) : ℝ) : ℂ)).2
  (1 / 2, lo + q.1 * (hi - lo), 1 / 6 + q.2 * (5 / 6 - 1 / 6))

variable {n σ} {s t : ℝ} {o : ℕ} {l l' : List (PUnit.{1} × ι)} {keep keep' : ℕ → Prop}

/-- No slots give no ribbons. -/
theorem slotsFigure_nil : slotsFigure n σ s t o [] keep = ⊥ := by
  simp [slotsFigure]

/-- The ribbons depend only on the choice among the slots of the row. -/
theorem slotsFigure_congr (h : ∀ j < l.length, (keep j ↔ keep' j)) :
    slotsFigure n σ s t o l keep = slotsFigure n σ s t o l keep' :=
  iSup_congr fun j => iSup_congr fun a => iSup_congr fun ha => by
    rw [h j (List.getElem?_eq_some_iff.1 ha).1]

/-- No chosen slot gives no ribbon. -/
theorem slotsFigure_false : slotsFigure n σ s t o l (fun _ => False) = ⊥ := by
  simp [slotsFigure]

/-- The ribbons over two rows side by side. -/
theorem slotsFigure_append :
    slotsFigure n σ s t o (l ++ l') keep = slotsFigure n σ s t o l keep ⊔
      slotsFigure n σ s t (o + l.length) l' (fun j => keep (l.length + j)) := by
  refine le_antisymm (iSup_le fun j => iSup₂_le fun a ha => iSup_le fun hk => ?_)
    (sup_le (iSup_le fun j => iSup₂_le fun a ha => iSup_le fun hk => ?_)
      (iSup_le fun j => iSup₂_le fun a ha => iSup_le fun hk => ?_))
  · rcases Nat.lt_or_ge j l.length with h | h
    · rw [List.getElem?_append_left h] at ha
      exact le_sup_of_le_left (le_iSup_of_le j (le_iSup₂_of_le a ha (le_iSup_of_le hk le_rfl)))
    · rw [List.getElem?_append_right h] at ha
      have e : l.length + (j - l.length) = j := by omega
      refine le_sup_of_le_right (le_iSup_of_le (j - l.length)
        (le_iSup₂_of_le a ha (le_iSup_of_le (show keep (l.length + (j - l.length)) by rwa [e])
          (le_of_eq ?_))))
      rw [show o + l.length + (j - l.length) = o + j by omega]
  · exact le_iSup_of_le j (le_iSup₂_of_le a
      (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1])
      (le_iSup_of_le hk le_rfl))
  · refine le_iSup_of_le (l.length + j) (le_iSup₂_of_le a
      (by rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left])
      (le_iSup_of_le hk (le_of_eq ?_)))
    rw [Nat.add_assoc]

/-- The ribbon over one slot. -/
theorem slotsFigure_singleton (a : PUnit.{1} × ι) (hk : keep 0) :
    slotsFigure n σ s t o [a] keep = curveFigureOn (Icc s t)
      (fun h => ((drawnPlace n (o : ℂ)).1, (drawnPlace n (o : ℂ)).2, h))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (σ a.2).2) (σ a.2).1 := by
  refine le_antisymm (iSup_le fun j => iSup₂_le fun b hb => iSup_le fun _ => le_of_eq ?_)
    (le_iSup_of_le 0 (le_iSup₂_of_le a rfl (le_iSup_of_le hk le_rfl)))
  rcases j with _ | j
  · obtain rfl : a = b := by simpa using hb
    rfl
  · simp at hb

/-- The ribbons over a row as a union over its slots. -/
theorem slotsFigure_eq_iSup_fin {r : ℕ} (e : l.length = r) :
    slotsFigure n σ s t o l keep = ⨆ (i : Fin r) (_ : keep i), curveFigureOn (Icc s t)
      (fun h => ((drawnPlace n ((o + i : ℕ) : ℂ)).1, (drawnPlace n ((o + i : ℕ) : ℂ)).2, h))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward (σ (l[(i : ℕ)]'(i.isLt.trans_eq e.symm)).2).2)
      (σ (l[(i : ℕ)]'(i.isLt.trans_eq e.symm)).2).1 := by
  subst e
  refine le_antisymm (iSup_le fun j => iSup₂_le fun a ha => iSup_le fun hk => ?_)
    (iSup₂_le fun i hk => ?_)
  · obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    exact le_iSup₂_of_le (⟨j, h⟩ : Fin l.length) hk le_rfl
  · exact le_iSup_of_le (i : ℕ) (le_iSup₂_of_le _ (List.getElem?_eq_getElem i.isLt)
      (le_iSup_of_le hk le_rfl))

/-- Two figures in a set lie together in it. -/
theorem liesIn_sup {F F' : Figure A} {K : Set (ℝ × ℝ × ℝ)} (h : LiesIn F K) (h' : LiesIn F' K) :
    LiesIn (F ⊔ F') K :=
  ⟨fun z hz => hz.elim (h.1 z) (h'.1 z), fun w hw => hw.elim (h.2 w) (h'.2 w)⟩

/-- Straight ribbons over slots between two planes lie between these planes. -/
theorem liesIn_slotsFigure {I : Set ℝ}
    (h : ∀ j < l.length, (drawnPlace n ((o + j : ℕ) : ℂ)).2 ∈ I) :
    LiesIn (slotsFigure n σ s t o l keep) {p | p.2.1 ∈ I} := by
  refine ⟨fun z hz => ?_, fun w hw => absurd hw (by simp [slotsFigure, Prod.snd_iSup])⟩
  simp only [slotsFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
  obtain ⟨j, a, ha, -, u, -, e, -, b, -, c, rfl⟩ := hz
  exact h j (List.getElem?_eq_some_iff.1 ha).1

/-- A cylinder over a row consists of the straight ribbons over all its slots. -/
theorem cylinder_of_rowPts {Z : Boundary A} (h : Z.pts = rowPts n σ o l) :
    Z.cylinder = slotsFigure n σ 0 1 o l (fun _ => True) := by
  refine Prod.ext ?_ (by simp [Boundary.cylinder, slotsFigure, Prod.snd_iSup])
  ext z
  simp only [Boundary.cylinder, slotsFigure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion,
    curveFigureOn, mem_ofPred_eq, h]
  have hd := FieldTheoryResults.Orbifold.deriv_line
  constructor
  · rintro ⟨_, ⟨j, a, ha, rfl⟩, u, hu, e, he, b, hb, c, rfl⟩
    exact ⟨j, a, ha, trivial, u, hu, e, he, b, hb, c, by simp [hd]⟩
  · rintro ⟨j, a, ha, -, u, hu, e, he, b, hb, c, rfl⟩
    exact ⟨_, ⟨j, a, ha, rfl⟩, u, hu, e, he, b, hb, c, by simp [hd]⟩

variable [MonoidalCategory A] [RightRigidCategory A]

/-- The points of a diagram lie where its figure does. -/
theorem mem_of_liesIn {B B' : Boundary A} {D : Diagram B B'} {F : Figure A}
    {K : Set (ℝ × ℝ × ℝ)} (h : LiesIn F K) (hD : D.figure = F) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.support) : p ∈ K := by
  rcases D.mem_support_iff_figure.1 hp with ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩
  · exact h.1 z (hD ▸ hz)
  · exact h.2 w (hD ▸ hw) q

end Figures

section Segments

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {A : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [BraidedCategory A] [RightRigidCategory A] {φ : FundamentalGroup.Concat X x ≃* PUnit.{1}}
  (P : Filling (overPUnit k A) φ) {m : ℕ} (n : ℕ) (σ : P.graph.Arc ⊕ Fin m → A × Bool)
  (shift : Fin P.graph.coupons → PUnit.{1})
  (f : ∀ c, rowObj (overPUnit k A) (fun a => signedObj (σ a)) (P.drawnInputs (l := m) c) ⟶
    rowObj (overPUnit k A) (fun a => signedObj (σ a)) (P.drawnOutputs c))

/-- The colour of the square of a coupon. -/
def squareColour (c : Fin P.graph.coupons) : Arrow A :=
  Arrow.mk ((rowIso k (fun a => signedObj (σ a)) (P.drawnInputs c)).hom ≫ f c ≫
    (rowIso k (fun a => signedObj (σ a)) (P.drawnOutputs c)).inv)

/-- **The figure of a run of segments** from the slot `o` on: the ribbons below and above the
coupons, whole strands at the slots without a coupon, and the squares. -/
def segmentsFigure (o : ℕ) (segs : List (Fin P.graph.coupons ⊕
    (PUnit.{1} × (P.graph.Arc ⊕ Fin m)))) : Figure A :=
  (slotsFigure n σ 0 (1 / 6) o (layerTop P.drawnInputs shift segs) (fun _ => True) ⊔
      slotsFigure n σ (5 / 6) 1 o (layerBottom P.drawnOutputs shift segs) (fun _ => True) ⊔
    slotsFigure n σ (1 / 6) (5 / 6) o (layerTop P.drawnInputs shift segs)
      (IsPassing P.drawnInputs segs)) ⊔
    (∅, {w | ∃ c, Sum.inl c ∈ segs ∧
      w = (unitSquare.domRestrict (slotsSquare n (o + P.firstSlot segs c) (P.graph.size c)),
        squareColour P σ f c)})

variable {n σ shift f}

/-- No segments give the empty figure. -/
theorem segmentsFigure_nil (o : ℕ) : segmentsFigure P n σ shift f o [] = ⊥ := by
  simp only [segmentsFigure, layerTop, layerBottom, slotsFigure_nil, List.not_mem_nil,
    false_and, exists_false, ofPred_false, bot_sup_eq]
  rfl

/-- The parts over a first segment and over the rest, put together. -/
theorem sup_regroup {α : Type*} [SemilatticeSup α] (a a' b b' c c' s' : α) :
    a ⊔ a' ⊔ (b ⊔ b') ⊔ (c ⊔ c') ⊔ s' = a ⊔ b ⊔ c ⊔ (a' ⊔ b' ⊔ c' ⊔ s') := by
  ac_rfl

/-- The parts over a first coupon and over the rest, put together. -/
theorem sup_regroup_coupon {α : Type*} [SemilatticeSup α] (a a' b b' c' s s' : α) :
    a ⊔ a' ⊔ (b ⊔ b') ⊔ c' ⊔ (s ⊔ s') = a ⊔ b ⊔ s ⊔ (a' ⊔ b' ⊔ c' ⊔ s') := by
  ac_rfl

/-- A passing strand beside the rest of the segments. -/
theorem segmentsFigure_inr (o : ℕ) (a : PUnit.{1} × (P.graph.Arc ⊕ Fin m))
    (segs : List (Fin P.graph.coupons ⊕ (PUnit.{1} × (P.graph.Arc ⊕ Fin m)))) :
    segmentsFigure P n σ shift f o (.inr a :: segs) =
      slotsFigure n σ 0 1 o [a] (fun _ => True) ⊔ segmentsFigure P n σ shift f (o + 1) segs := by
  have hmid : slotsFigure n σ (1 / 6) (5 / 6) (o + 1) (layerTop P.drawnInputs shift segs)
      (fun j => IsPassing P.drawnInputs (.inr a :: segs) (1 + j)) =
      slotsFigure n σ (1 / 6) (5 / 6) (o + 1) (layerTop P.drawnInputs shift segs)
        (IsPassing P.drawnInputs segs) := slotsFigure_congr fun j _ => by simp [IsPassing]
  have hleg : slotsFigure n σ 0 1 o [a] (fun _ => True) =
      slotsFigure n σ 0 (1 / 6) o [a] (fun _ => True) ⊔
        slotsFigure n σ (5 / 6) 1 o [a] (fun _ => True) ⊔
        slotsFigure n σ (1 / 6) (5 / 6) o [a] (IsPassing P.drawnInputs (.inr a :: segs)) := by
    rw [slotsFigure_singleton a trivial, slotsFigure_singleton a trivial,
      slotsFigure_singleton a trivial,
      slotsFigure_singleton a (show IsPassing P.drawnInputs (.inr a :: segs) 0 from Or.inl rfl),
      ← curveFigureOn_union, ← curveFigureOn_union, union_right_comm,
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hsq : {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow A | ∃ c, Sum.inl c ∈ Sum.inr a :: segs ∧
      w = (unitSquare.domRestrict (slotsSquare n (o + P.firstSlot (.inr a :: segs) c)
        (P.graph.size c)), squareColour P σ f c)} = {w | ∃ c, Sum.inl c ∈ segs ∧
      w = (unitSquare.domRestrict (slotsSquare n (o + 1 + P.firstSlot segs c) (P.graph.size c)),
        squareColour P σ f c)} := by
    simp [Filling.firstSlot, Nat.add_assoc]
  rw [segmentsFigure, segmentsFigure, hsq, hleg, layerTop, layerBottom, slotsFigure_append,
    slotsFigure_append, slotsFigure_append, List.length_singleton, hmid]
  exact sup_regroup _ _ _ _ _ _ _

/-- A coupon beside the rest of the segments. -/
theorem segmentsFigure_inl (o : ℕ) (c : Fin P.graph.coupons)
    (segs : List (Fin P.graph.coupons ⊕ (PUnit.{1} × (P.graph.Arc ⊕ Fin m))))
    (hc : Sum.inl c ∉ segs) :
    segmentsFigure P n σ shift f o (.inl c :: segs) =
      (slotsFigure n σ 0 (1 / 6) o (P.drawnInputs c) (fun _ => True) ⊔
          slotsFigure n σ (5 / 6) 1 o (P.drawnOutputs c) (fun _ => True) ⊔
        (∅, {(unitSquare.domRestrict (slotsSquare n o (P.graph.size c)),
          squareColour P σ f c)})) ⊔
        segmentsFigure P n σ shift f (o + P.graph.size c) segs := by
  have hnone : slotsFigure n σ (1 / 6) (5 / 6) o (P.drawnInputs c)
      (IsPassing P.drawnInputs (.inl c :: segs)) = ⊥ :=
    (slotsFigure_congr fun j hj => iff_false_intro fun h => absurd h.1 (by omega)).trans
      slotsFigure_false
  have hmid : slotsFigure n σ (1 / 6) (5 / 6) (o + P.graph.size c)
      (layerTop P.drawnInputs shift segs)
      (fun j => IsPassing P.drawnInputs (.inl c :: segs) (P.graph.size c + j)) =
      slotsFigure n σ (1 / 6) (5 / 6) (o + P.graph.size c) (layerTop P.drawnInputs shift segs)
        (IsPassing P.drawnInputs segs) :=
    slotsFigure_congr fun j _ => by simp [IsPassing, P.length_drawnInputs]
  have hsq : {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow A | ∃ c', Sum.inl c' ∈ Sum.inl c :: segs ∧
      w = (unitSquare.domRestrict (slotsSquare n (o + P.firstSlot (.inl c :: segs) c')
        (P.graph.size c')), squareColour P σ f c')} =
      {(unitSquare.domRestrict (slotsSquare n o (P.graph.size c)), squareColour P σ f c)} ∪
        {w | ∃ c', Sum.inl c' ∈ segs ∧ w = (unitSquare.domRestrict (slotsSquare n
          (o + P.graph.size c + P.firstSlot segs c') (P.graph.size c')),
          squareColour P σ f c')} := by
    ext w
    constructor
    · rintro ⟨c', hm, rfl⟩
      by_cases e : c = c'
      · subst e
        exact Or.inl (by simp [Filling.firstSlot])
      · exact Or.inr ⟨c', by simpa [Ne.symm e] using hm,
          by simp [Filling.firstSlot, e, Nat.add_assoc]⟩
    · rintro (rfl | ⟨c', hm, rfl⟩)
      · exact ⟨c, List.mem_cons_self, by simp [Filling.firstSlot]⟩
      · have e : c ≠ c' := fun e => hc (e ▸ hm)
        exact ⟨c', List.mem_cons_of_mem _ hm, by simp [Filling.firstSlot, e, Nat.add_assoc]⟩
  have hsplit : ∀ S T : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow A),
      ((∅, S ∪ T) : Figure A) = (∅, S) ⊔ (∅, T) := fun S T =>
    Prod.ext (by simp) rfl
  rw [segmentsFigure, segmentsFigure, hsq, hsplit, layerTop, layerBottom, map_moveLabel,
    map_moveLabel, slotsFigure_append, slotsFigure_append, slotsFigure_append, hnone,
    P.length_drawnInputs, P.length_drawnOutputs, hmid, bot_sup_eq]
  exact sup_regroup_coupon _ _ _ _ _ _ _

/-- The cut before the slot `o` lies below the later slots. -/
theorem snd_drawnPlace_lt (n : ℕ) {s t : ℝ} (h : s < t) :
    (drawnPlace n (s : ℂ)).2 < (drawnPlace n (t : ℂ)).2 := by
  simp only [drawnPlace, Complex.ofReal_re]
  exact (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)

/-- The place of a slot as that of a real point of the page. -/
theorem snd_drawnPlace_natCast (n j : ℕ) :
    (drawnPlace n (j : ℂ)).2 = (drawnPlace n ((j : ℝ) : ℂ)).2 := by
  rw [Complex.ofReal_natCast]

variable (n) in
/-- The strip of a run of slots. -/
def slotStrip (o r : ℕ) : Set ℝ :=
  Ioo (drawnPlace n (((o : ℝ) - 1 / 2 : ℝ) : ℂ)).2
    (drawnPlace n (((o : ℝ) + r - 1 / 2 : ℝ) : ℂ)).2

/-- The slots of a run lie in its strip. -/
theorem snd_drawnPlace_mem_slotStrip {o r j : ℕ} (hj : j < r) :
    (drawnPlace n ((o + j : ℕ) : ℂ)).2 ∈ slotStrip n o r := by
  have h' : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [snd_drawnPlace_natCast, Nat.cast_add]
  exact ⟨snd_drawnPlace_lt n (by linarith), snd_drawnPlace_lt n (by linarith)⟩

/-- The square of a coupon of a run lies in its strip. -/
theorem slotsSquare_mem_slotStrip {o r s size : ℕ} (hos : o ≤ s) (hsr : s + size ≤ o + r)
    (hsize : 0 < size) (q : unitSquare) : (slotsSquare n s size q).2.1 ∈ slotStrip n o r := by
  have h₁ : (o : ℝ) ≤ s := by exact_mod_cast hos
  have h₂ : (s : ℝ) + size ≤ o + r := by exact_mod_cast hsr
  have h₃ : (1 : ℝ) ≤ size := by exact_mod_cast hsize
  set p : ℝ := (s : ℝ) - 3 / 8 with hp
  set lo := (drawnPlace n (p : ℂ)).2
  set hi := (drawnPlace n ((p + ((size : ℝ) - 1 / 4) : ℝ) : ℂ)).2
  have hlo : (drawnPlace n (((o : ℝ) - 1 / 2 : ℝ) : ℂ)).2 < lo :=
    snd_drawnPlace_lt n (by simp only [hp]; linarith)
  have hhi : hi < (drawnPlace n (((o : ℝ) + r - 1 / 2 : ℝ) : ℂ)).2 :=
    snd_drawnPlace_lt n (by simp only [hp]; linarith)
  have hlh : lo < hi := snd_drawnPlace_lt n (by linarith)
  obtain ⟨⟨h4, h5⟩, -⟩ := q.2
  show lo + q.1.1 * (hi - lo) ∈ slotStrip n o r
  exact ⟨by nlinarith, by nlinarith⟩

omit [RightRigidCategory A] in
/-- The slots of a coupon are among those of its segments. -/
theorem firstSlot_add_size_le : ∀ (segs : List (Fin P.graph.coupons ⊕
      (PUnit.{1} × (P.graph.Arc ⊕ Fin m)))) (c : Fin P.graph.coupons), Sum.inl c ∈ segs →
    P.firstSlot segs c + P.graph.size c ≤ (layerTop P.drawnInputs shift segs).length
  | [], _, h => by simp at h
  | .inl c' :: r, c, h => by
    by_cases e : c' = c
    · subst e
      simp [Filling.firstSlot, layerTop, P.length_drawnInputs]
    · have := firstSlot_add_size_le r c (by simpa [Ne.symm e] using h)
      simp [Filling.firstSlot, layerTop, e, P.length_drawnInputs]
      omega
  | .inr b :: r, c, h => by
    have := firstSlot_add_size_le r c (by simpa using h)
    simp [Filling.firstSlot, layerTop]
    omega

/-- The figure of a run of segments lies in its strip. -/
theorem liesIn_segmentsFigure (o : ℕ)
    (segs : List (Fin P.graph.coupons ⊕ (PUnit.{1} × (P.graph.Arc ⊕ Fin m)))) :
    LiesIn (segmentsFigure P n σ shift f o segs)
      {p | p.2.1 ∈ slotStrip n o (layerTop P.drawnInputs shift segs).length} := by
  have hb := length_layerBottom_eq (inputs := P.drawnInputs (l := m))
    (outputs := P.drawnOutputs) shift
    (fun c => by rw [P.length_drawnInputs, P.length_drawnOutputs]) segs
  refine liesIn_sup (liesIn_sup (liesIn_sup ?_ ?_) ?_) ⟨fun z hz => absurd hz (by simp), ?_⟩
  · exact liesIn_slotsFigure fun j hj => snd_drawnPlace_mem_slotStrip hj
  · exact liesIn_slotsFigure fun j hj => snd_drawnPlace_mem_slotStrip (hb ▸ hj)
  · exact liesIn_slotsFigure fun j hj => snd_drawnPlace_mem_slotStrip hj
  · rintro _ ⟨c, hc, rfl⟩ q
    exact slotsSquare_mem_slotStrip (Nat.le_add_right _ _)
      (by have := firstSlot_add_size_le P (shift := shift) segs c hc; omega)
      (P.graph.size_pos c) q

variable {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsRibbon θ)

include hθ

/-- **A run of segments as a diagram**, whose value is the morphism of their level. -/
theorem exists_segmentsDiagram :
    ∀ (segs : List (Fin P.graph.coupons ⊕ (PUnit.{1} × (P.graph.Arc ⊕ Fin m)))) (o : ℕ),
      (segs.filterMap Sum.getLeft?).Nodup →
      o + (layerTop P.drawnInputs shift segs).length ≤ n →
      ∀ {B B' : Boundary A} (hB : B.pts = rowPts n σ o (layerTop P.drawnInputs shift segs))
        (hB' : B'.pts = rowPts n σ o (layerBottom P.drawnOutputs shift segs)),
      ∃ D : Diagram B B', D.figure = segmentsFigure P n σ shift f o segs ∧
        Arrow.mk (D.presentedVal hθ (isCentred_of_rowPts hB) (isCentred_of_rowPts hB')) =
          Arrow.mk (levelHom k P.drawnInputs P.drawnOutputs shift f segs) := by
  intro segs
  induction segs with
  | nil =>
    intro o _ _ B B' hB hB'
    have h₀ : B.pts = ∅ := by
      ext p
      simp [hB, rowPts, layerTop]
    have h₀' : B'.pts = ∅ := by
      ext p
      simp [hB', rowPts, layerBottom]
    obtain rfl : B = B' := by
      cases B; cases B'; simp_all
    refine ⟨B.cylinderDiagram, ?_, ?_⟩
    · rw [Boundary.figure_cylinderDiagram, segmentsFigure_nil, cylinder_of_rowPts hB]
      exact slotsFigure_nil
    · rw [(isCentredEvaluation_presentedVal hθ).vertical _ B.isVertical_cylinderDiagram,
        levelHom_nil]
      have hl : B.pointList.map Boundary.ptObj = [] := by
        rw [map_ptObj_of_rowPts hB]
        rfl
      exact congrArg (fun l : List A => Arrow.mk (𝟙 (RibbonGraphB.tensorList l))) hl
  | cons seg segs ih =>
    intro o hnd hlen B B' hB hB'
    have hblock : ∃ (l₁ l₁' : List (PUnit.{1} × (P.graph.Arc ⊕ Fin m))) (F₁ : Figure A)
        (g₁ : RibbonGraphB.tensorList (l₁.map fun p => signedObj (σ p.2)) ⟶
          RibbonGraphB.tensorList (l₁'.map fun p => signedObj (σ p.2))),
        layerTop P.drawnInputs shift (seg :: segs) = l₁ ++ layerTop P.drawnInputs shift segs ∧
        layerBottom P.drawnOutputs shift (seg :: segs) =
          l₁' ++ layerBottom P.drawnOutputs shift segs ∧
        l₁.length = l₁'.length ∧
        segmentsFigure P n σ shift f o (seg :: segs) =
          F₁ ⊔ segmentsFigure P n σ shift f (o + l₁.length) segs ∧
        LiesIn F₁ {p | p.2.1 ∈ slotStrip n o l₁.length} ∧
        (∀ {Z Z' : Boundary A} (hZ : Z.pts = rowPts n σ o l₁) (hZ' : Z'.pts = rowPts n σ o l₁'),
          ∃ D : Diagram Z Z', D.figure = F₁ ∧
            Arrow.mk (D.presentedVal hθ (isCentred_of_rowPts hZ) (isCentred_of_rowPts hZ')) =
              Arrow.mk g₁) ∧
        Arrow.mk (levelHom k P.drawnInputs P.drawnOutputs shift f (seg :: segs)) =
          Arrow.mk ((tensorListAppend (l₁.map fun p => signedObj (σ p.2))
              ((layerTop P.drawnInputs shift segs).map fun p => signedObj (σ p.2))).inv ≫
            (g₁ ⊗ₘ levelHom k P.drawnInputs P.drawnOutputs shift f segs) ≫
            (tensorListAppend (l₁'.map fun p => signedObj (σ p.2))
              ((layerBottom P.drawnOutputs shift segs).map fun p => signedObj (σ p.2))).hom) := by
      cases seg with
      | inr a =>
        refine ⟨[a], [a], slotsFigure n σ 0 1 o [a] fun _ => True,
          𝟙 (RibbonGraphB.tensorList [signedObj (σ a.2)]), rfl, rfl, rfl,
          segmentsFigure_inr P o a segs,
          liesIn_slotsFigure fun j hj => snd_drawnPlace_mem_slotStrip hj, ?_,
          arrow_levelHom_inr P.drawnInputs P.drawnOutputs shift f a segs⟩
        intro Z Z' hZ hZ'
        obtain rfl : Z = Z' := by
          cases Z; cases Z'; simp_all
        refine ⟨Z.cylinderDiagram, by rw [Boundary.figure_cylinderDiagram, cylinder_of_rowPts hZ],
          ?_⟩
        rw [(isCentredEvaluation_presentedVal hθ).vertical _ Z.isVertical_cylinderDiagram]
        exact congrArg (fun l : List A => Arrow.mk (𝟙 (RibbonGraphB.tensorList l)))
          (map_ptObj_of_rowPts hZ)
      | inl c =>
        have hc : Sum.inl c ∉ segs := fun h => by
          rw [List.filterMap_cons] at hnd
          exact (List.nodup_cons.1 hnd).1 (List.mem_filterMap.2 ⟨_, h, rfl⟩)
        have hin := P.length_drawnInputs (l := m) c
        have hout := P.length_drawnOutputs (l := m) c
        have hle : o + P.graph.size c ≤ n := by
          rw [layerTop, List.length_append, List.length_map, hin] at hlen
          omega
        set r := P.graph.size c with hr
        have hr0 : 0 < r := P.graph.size_pos c
        have hin' : LiesIn (C := A) ((slotsFigure n σ 0 (1 / 6) o (P.drawnInputs c) fun _ => True) ⊔
            slotsFigure n σ (5 / 6) 1 o (P.drawnOutputs c) (fun _ => True) ⊔
            (∅, {(unitSquare.domRestrict (slotsSquare n o r), squareColour P σ f c)}))
            {p | p.2.1 ∈ slotStrip n o (P.drawnInputs (l := m) c).length} := by
          refine liesIn_sup (liesIn_sup
            (liesIn_slotsFigure fun j hj => snd_drawnPlace_mem_slotStrip hj)
            (liesIn_slotsFigure fun j hj => snd_drawnPlace_mem_slotStrip (by omega)))
            ⟨fun z hz => absurd hz (by simp), ?_⟩
          rintro _ rfl q
          exact slotsSquare_mem_slotStrip le_rfl (by omega) hr0 q
        refine ⟨P.drawnInputs c, P.drawnOutputs c, _,
          (rowIso k (fun a => signedObj (σ a)) (P.drawnInputs c)).hom ≫ f c ≫
            (rowIso k (fun a => signedObj (σ a)) (P.drawnOutputs c)).inv,
          by rw [layerTop, map_moveLabel], by rw [layerBottom, map_moveLabel], by omega,
          by rw [hin]; exact segmentsFigure_inl P o c segs hc, hin', ?_,
          arrow_levelHom_inl P.drawnInputs P.drawnOutputs shift f c segs⟩
        intro Z Z' hZ hZ'
        have hlm : ∀ {l : List (PUnit.{1} × (P.graph.Arc ⊕ Fin m))} (e : l.length = r),
            (l.map fun p => signedObj (σ p.2)) =
              List.ofFn fun i : Fin r => signedObj (σ (l[(i : ℕ)]'(i.isLt.trans_eq e.symm)).2) :=
          fun e => List.ext_getElem (by simp [e]) fun i h₁ h₂ => by simp
        set p : ℝ := (o : ℝ) - 3 / 8 with hp
        have hn' : (o : ℝ) + r ≤ n := by exact_mod_cast hle
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
        have ho : (0 : ℝ) ≤ o := Nat.cast_nonneg _
        have hn : (0 : ℝ) < n + 1 / 2 := by positivity
        obtain ⟨D, hXl, hYl, hF, hv⟩ := exists_uprightCoupon (A := Z) (B := Z') hθ hr0
          (strictMono_drawnPlace_add n o)
          (lo := (drawnPlace n (p : ℂ)).2)
          (hi := (drawnPlace n ((p + ((r : ℝ) - 1 / 4) : ℝ) : ℂ)).2)
          (by simp only [drawnPlace, Complex.ofReal_re, hp]; exact div_pos (by linarith) hn)
          (by
            simp only [drawnPlace, Complex.ofReal_re, hp]
            exact (div_lt_one hn).2 (by linarith))
          (fun i => by
            have hi' : ((i : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast i.isLt
            have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            rw [snd_drawnPlace_natCast, Nat.cast_add]
            exact ⟨snd_drawnPlace_lt n (by linarith), snd_drawnPlace_lt n (by linarith)⟩)
          (s₀ := 1 / 6) (s₁ := 5 / 6) (by norm_num) (by norm_num) (by norm_num)
          (fun i : Fin r => σ ((P.drawnInputs (l := m) c)[(i : ℕ)]'(i.isLt.trans_eq hin.symm)).2)
          (fun i : Fin r =>
            σ ((P.drawnOutputs (l := m) c)[(i : ℕ)]'(i.isLt.trans_eq hout.symm)).2)
          (hZ.trans (rowPts_eq_range hin)) (hZ'.trans (rowPts_eq_range hout))
          (isCentred_of_rowPts hZ) (isCentred_of_rowPts hZ')
          (eqToHom (congrArg RibbonGraphB.tensorList (hlm hin)).symm ≫
            ((rowIso k (fun a => signedObj (σ a)) (P.drawnInputs c)).hom ≫ f c ≫
              (rowIso k (fun a => signedObj (σ a)) (P.drawnOutputs c)).inv) ≫
            eqToHom (congrArg RibbonGraphB.tensorList (hlm hout)))
        refine ⟨D, hF.trans ?_, ?_⟩
        · rw [slotsFigure_eq_iSup_fin hin, slotsFigure_eq_iSup_fin hout,
            Assembly.arrow_mk_eqToHom]
          simp only [fst_drawnPlace_natCast, iSup_pos, squareColour]
          rfl
        · rw [hv, Assembly.arrow_mk_eqToHom, Assembly.arrow_mk_eqToHom]
    obtain ⟨l₁, l₁', F₁, g₁, htop, hbot, hl, hfig, hin, hdiag, hlev⟩ := hblock
    rw [htop, rowPts_append] at hB
    rw [hbot, rowPts_append, ← hl] at hB'
    rw [htop, List.length_append] at hlen
    obtain ⟨B₁, hB₁, -⟩ := FieldTheoryResults.Orbifold.exists_subBoundary B (rowPts n σ o l₁)
    obtain ⟨B₁', hB₁', -⟩ := FieldTheoryResults.Orbifold.exists_subBoundary B' (rowPts n σ o l₁')
    obtain ⟨B₂, hB₂, -⟩ := FieldTheoryResults.Orbifold.exists_subBoundary B
      (rowPts n σ (o + l₁.length) (layerTop P.drawnInputs shift segs))
    obtain ⟨B₂', hB₂', -⟩ := FieldTheoryResults.Orbifold.exists_subBoundary B'
      (rowPts n σ (o + l₁.length) (layerBottom P.drawnOutputs shift segs))
    rw [hB, inter_eq_right.2 subset_union_left] at hB₁
    rw [hB', inter_eq_right.2 subset_union_left] at hB₁'
    rw [hB, inter_eq_right.2 subset_union_right] at hB₂
    rw [hB', inter_eq_right.2 subset_union_right] at hB₂'
    have hnd' : (segs.filterMap Sum.getLeft?).Nodup :=
      hnd.sublist (List.Sublist.filterMap _ (List.sublist_cons_self _ _))
    obtain ⟨D₂, hD₂, hv₂⟩ := ih (o + l₁.length) hnd' (by omega) hB₂ hB₂'
    obtain ⟨D₁, hD₁, hv₁⟩ := hdiag hB₁ hB₁'
    have hn : (0 : ℝ) < n + 1 / 2 := by positivity
    have ho : (0 : ℝ) ≤ o := Nat.cast_nonneg _
    have hl0 : (0 : ℝ) ≤ l₁.length := Nat.cast_nonneg _
    have hle : (o : ℝ) + l₁.length ≤ n := by exact_mod_cast (by omega : o + l₁.length ≤ n)
    obtain ⟨H, hwX, hwY, hH, hv⟩ := FieldTheoryResults.Orbifold.exists_juxtaposed hθ
      (isCentred_of_rowPts hB₁) (isCentred_of_rowPts hB₁') (isCentred_of_rowPts hB₂)
      (isCentred_of_rowPts hB₂') (X := B) (Y := B')
      (isCentred_of_rowPts (hB.trans rowPts_append.symm))
      (isCentred_of_rowPts (l := l₁' ++ layerBottom P.drawnOutputs shift segs)
        (hB'.trans (by rw [rowPts_append, hl])))
      (by rw [hB₁, hB₂, hB]) (by rw [hB₁', hB₂', hB'])
      (c := (drawnPlace n (((o : ℝ) + l₁.length - 1 / 2 : ℝ) : ℂ)).2)
      (by simp only [drawnPlace, Complex.ofReal_re]; exact div_pos (by linarith) hn)
      (by simp only [drawnPlace, Complex.ofReal_re]; exact (div_lt_one hn).2 (by linarith))
      D₁ D₂ (fun p hp => (mem_of_liesIn hin hD₁ hp).2)
      (fun p hp => by
        have h := (mem_of_liesIn (liesIn_segmentsFigure P (o + l₁.length) segs) hD₂ hp).1
        rwa [Nat.cast_add] at h)
    refine ⟨H, by rw [hH, hD₁, hD₂, hfig], ?_⟩
    rw [hv, hlev]
    refine (arrow_mk_strip _ _ _ _ _).trans ?_
    refine arrow_comp_congr ?_ (arrow_comp_congr (arrow_tensor_congr hv₁ hv₂) ?_)
    · exact congrArg₂ (fun a b : List A => Arrow.mk (tensorListAppend a b).inv)
        (map_ptObj_of_rowPts hB₁) (map_ptObj_of_rowPts hB₂)
    · exact congrArg₂ (fun a b : List A => Arrow.mk (tensorListAppend a b).hom)
        (map_ptObj_of_rowPts hB₁') (map_ptObj_of_rowPts hB₂')

end Segments

section Level

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {A : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
  [BraidedCategory A] [RightRigidCategory A] {φ : FundamentalGroup.Concat X x ≃* PUnit.{1}}
  {P : Filling (overPUnit k A) φ} (Q : SurgeryPresentation P) (col : Fin Q.components → A)
  {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsRibbon θ)

omit [RightRigidCategory A] in
/-- The rows above and below the word are rows at the slots. -/
theorem drawnRow_slotColour_pts (γ : GraphColours P.graph A) :
    (drawnRow (slotColour Q γ col)).pts =
        rowPts Q.slots (signedColour Q γ col) 0 (layerTop P.drawnInputs Q.shift Q.segments) ∧
      (drawnRow (slotColourBelow Q γ col)).pts =
        rowPts Q.slots (signedColour Q γ col) 0
          (layerBottom P.drawnOutputs Q.shift Q.segments) := by
  have hb : (layerBottom P.drawnOutputs Q.shift Q.segments).length = Q.slots :=
    (length_layerBottom_eq Q.shift
      (fun c => by rw [P.length_drawnInputs, P.length_drawnOutputs]) _).trans Q.length_eq
  constructor
  · rw [rowPts_eq_range Q.length_eq]
    refine congrArg range (funext fun j => ?_)
    simp only [Nat.zero_add, drawnPlace_natCast]
    rfl
  · rw [rowPts_eq_range hb]
    refine congrArg range (funext fun j => ?_)
    have h := slotLabel_below Q j
    rw [List.getElem?_eq_getElem (j.isLt.trans_eq hb.symm), Option.map_some,
      Option.some_inj] at h
    simp only [Nat.zero_add, drawnPlace_natCast, h]
    rfl

omit [RightRigidCategory A] in
/-- The rows of a presentation are centred. -/
theorem centred_drawnRow_slotColour (γ : GraphColours P.graph A) :
    (drawnRow (slotColour Q γ col)).IsCentred ∧ (drawnRow (slotColourBelow Q γ col)).IsCentred :=
  ⟨isCentred_of_rowPts (drawnRow_slotColour_pts Q col γ).1,
    isCentred_of_rowPts (drawnRow_slotColour_pts Q col γ).2⟩

include hθ in
/-- **The level of the coupons as a diagram**: its figure is that of the level and its value the
morphism of the level between the products of the colours in the box. -/
theorem exists_levelDiagram :
    let γ := fillingColours P
    let V := fun l => signedObj (signedColour Q γ col l)
    ∃ D : Diagram (drawnRow (slotColour Q γ col)) (drawnRow (slotColourBelow Q γ col)),
      D.figure = levelFigure Q γ col ∧
      Arrow.mk (D.presentedVal hθ (centred_drawnRow_slotColour Q col γ).1
          (centred_drawnRow_slotColour Q col γ).2) =
        Arrow.mk (levelHom (V := V) k P.drawnInputs P.drawnOutputs Q.shift (fun c =>
          eqToHom (rowObj_map (overPUnit k A) V Sum.inl (P.colouring.inputs c)) ≫
            P.colouring.hom c ≫
            eqToHom (rowObj_map (overPUnit k A) V Sum.inl (P.colouring.outputs c)).symm)
          Q.segments) := by
  intro γ V
  obtain ⟨hpX, hpY⟩ := drawnRow_slotColour_pts Q col γ
  set f := fun c => eqToHom (rowObj_map (overPUnit k A) V Sum.inl (P.colouring.inputs c)) ≫
      P.colouring.hom c ≫
      eqToHom (rowObj_map (overPUnit k A) V Sum.inl (P.colouring.outputs c)).symm with hf
  obtain ⟨D, hD, hv⟩ := exists_segmentsDiagram P (σ := signedColour Q γ col) (shift := Q.shift)
    (f := f) hθ Q.segments 0
    (Q.segments_perm.nodup_iff.2 (List.nodup_finRange _)) (by rw [Nat.zero_add, Q.length_eq])
    hpX hpY
  refine ⟨D, hD.trans ?_, hv⟩
  have hb : (layerBottom P.drawnOutputs Q.shift Q.segments).length = Q.slots :=
    (length_layerBottom_eq Q.shift
      (fun c => by rw [P.length_drawnInputs, P.length_drawnOutputs]) _).trans Q.length_eq
  unfold segmentsFigure
  rw [slotsFigure_eq_iSup_fin Q.length_eq, slotsFigure_eq_iSup_fin hb,
    slotsFigure_eq_iSup_fin Q.length_eq, levelFigure]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_) ?_
  · refine iSup_congr fun j => ?_
    simp only [iSup_pos, Nat.zero_add]
    rfl
  · refine iSup_congr fun j => ?_
    have h := slotLabel_below Q j
    rw [List.getElem?_eq_getElem (j.isLt.trans_eq hb.symm), Option.map_some,
      Option.some_inj] at h
    simp only [iSup_pos, Nat.zero_add, h]
    rfl
  · refine iSup_subtype'.trans
      ((Equiv.subtypeEquivRight fun j => Q.isPassing_iff j).iSup_congr fun j => ?_)
    simp only [Nat.zero_add]
    rfl
  · refine Prod.ext rfl ?_
    have hmem : ∀ c, Sum.inl c ∈ Q.segments := fun c => by
      obtain ⟨o, ho, e⟩ := List.mem_filterMap.1 (Q.segments_perm.mem_iff.2 (List.mem_finRange c))
      rw [Sum.getLeft?_eq_some_iff] at e
      exact e ▸ ho
    have hcol : ∀ c, squareColour P (signedColour Q γ col) f c = Arrow.mk (γ.hom c) := fun c => by
      exact (arrow_rowIso_map_conj V Sum.inl _ _ (P.colouring.hom c)).trans
        (arrow_mk_strip _ _ _ _ _).symm
    ext w
    constructor
    · rintro ⟨c, -, rfl⟩
      exact ⟨c, by rw [hcol, Nat.zero_add]; rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, hmem c, by rw [hcol, Nat.zero_add]; rfl⟩

end Level

end ShortProofs.SurgeryHQFT

end
