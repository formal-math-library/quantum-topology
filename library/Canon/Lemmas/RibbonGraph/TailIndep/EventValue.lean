/-
The value with plugs of a cut diagram does not change when a strand passes the cable of a
coupon: the value side of an event of a path of tail systems.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.LowClass
import Canon.Lemmas.RibbonGraph.TailIndep.EventDip
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeLaws
import Canon.Lemmas.RibbonGraph.EvalLaws.PlugSplit
import Canon.Lemmas.Tangle.BlackboardFlat
import Canon.Lemmas.Tangle.Coloured.ValueDip

/-!
# The value of a cut diagram at an event

When a path of tail systems of a ribbon diagram `D` lets a strand pass through the tail of a
coupon `c`, the diagrams cut along the tails before and after the event are not isotopic: the
strand passes the cable of the strands led down the tail, from its front to its back. Their
values with plugs are nevertheless equal, because the cable ends at the plug of `c`, a morphism
from the unit object, and a strand passes such a plug freely.

`RibbonGraphB.Diagram.plugVal_eq_of_isLowDip` is this statement for tangles in normal form: the
classes of the two cut diagrams have members with the same dip in their bottom collars
(`FramedTangleB.IsLowDip`), on the two sides of the cable, over the feet of `c`, that agree
above the dips. By `FramedTangleB.IsLowDip.exists_comp_wordClass` the two classes are the words
of the two dips followed by one and the same class; by
`RibbonGraphB.Diagram.whiskerLeft_plugs_append_cons` the plug of `c` is put in last, at the
cable; and by `TangleB.FramedHom.insertMap_comp_cval_comp_wordClass_cup_strandPass_eq` the two
words have the same value behind it.

`RibbonGraphB.Diagram.CableEvent.plugVal_eq` is the statement for an event in normal form
(`RibbonGraphB.Diagram.CableEvent`) of a family of cut diagrams: the members of the family
before and after the event have the same value with plugs. The normal forms of the two tangles
are those of `RibbonGraphB.Diagram.CableEvent.exists_isLowDip`.
`RibbonGraphB.Diagram.CableEvent.plugVal_eq_of_isFootOrder` reads the hypotheses on the points
of the bottom from the feet of a system of tails.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value with plugs does not change when a strand passes the cable of a coupon.** Let
`E₁` and `E₂` be diagrams without coupons and without annular ribbons whose bottoms read as the
bottom of `D` followed by the feet of the coupons in the order `σ₁ ++ c :: σ₂`. Let their
classes have members `T₁` and `T₂` in boxes of the same size with dips in their bottom collars
(`FramedTangleB.IsLowDip`) with the same profile, over the same strands, on any sides of the
cable, that agree above the dips; let `T₁` be vertical with the framing `(0, -1, 0)` near its
top; and let the strands on the left of the cable be as many as the points of the bottom of `D`
and the feet of the coupons of `σ₁`, and the strands of the cable as many as the feet of `c`.
Then `E₁` and `E₂` have the same value with plugs, for any morphisms from the unit put in at
the feet. -/
theorem plugVal_eq_of_isLowDip (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    {σ₁ σ₂ : List (Fin D.graph.coupons)} {c : Fin D.graph.coupons} {A₁ A₂ : Boundary V}
    {E₁ : Diagram A₁ B} {E₂ : Diagram A₂ B} (h₁ : E₁.graph.coupons = 0)
    (h₂ : E₂.graph.coupons = 0) (hann₁ : ∀ r, E₁.graph.annular r = false)
    (hann₂ : ∀ r, E₂.graph.annular r = false) (hA₁ : A₁.IsCentred) (hA₂ : A₂.IsCentred)
    (hB : B.IsCentred) (hw₁ : A₁.colWord = A.colWord ++ D.footWords (σ₁ ++ c :: σ₂))
    (hw₂ : A₂.colWord = A.colWord ++ D.footWords (σ₁ ++ c :: σ₂)) {n₁ k₁ n₂ k₂ : ℕ}
    {T₁ : FramedTangleB n₁ k₁} {T₂ : FramedTangleB n₂ k₂}
    (hT₁ : (E₁.tangleClass h₁ hA₁ hB).IsClassOf T₁)
    (hT₂ : (E₂.tangleClass h₂ hA₂ hB).IsClassOf T₂) {Lc cable Rc : List (ℝ × Bool)}
    {x₁ x₂ r ρ₁ ρ₂ c₀ e s₁ s₂ : ℝ} (hd₁ : T₁.IsLowDip Lc cable Rc x₁ r ρ₁ c₀ e s₁)
    (hd₂ : T₂.IsLowDip Lc cable Rc x₂ r ρ₂ c₀ e s₂) (hw : T₂.width = T₁.width)
    (hh : T₂.height = T₁.height)
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), TangleB.dipHeight c₀ r (13 * r / 32) ≤ q.1.2.2 →
      (q ∈ T₁.toTangleB.orientedCarrier ↔ q ∈ T₂.toTangleB.orientedCarrier))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), TangleB.dipHeight c₀ r (13 * r / 32) ≤ q.1.2.2 →
      (q ∈ T₁.framing ↔ q ∈ T₂.framing))
    (hvtop : T₁.toTangleB.IsVerticalAt T₁.height) (hftop : T₁.IsFlatAt T₁.height)
    (hL : Lc.length = (A.colWord ++ D.footWords σ₁).length)
    (hcab : cable.length = (D.footWord c).length) :
    D.plugVal hθ p (σ₁ ++ c :: σ₂) E₁ h₁ hA₁ hB hw₁ =
      D.plugVal hθ p (σ₁ ++ c :: σ₂) E₂ h₂ hA₂ hB hw₂ := by
  -- the words of signs of the bottoms
  have hs₁ : A₁.signs = Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) :=
    hT₁.1.1.symm.trans (hd₁.botWord_eq hvtop hftop)
  have hs₂ : A₂.signs = A₁.signs := by rw [hA₁.signs_eq, hA₂.signs_eq, hw₁, hw₂]
  have e : A.colWord ++ D.footWords (σ₁ ++ c :: σ₂) =
      (A.colWord ++ D.footWords σ₁) ++ (D.footWord c ++ D.footWords σ₂) := by
    rw [D.footWords_append, footWords, List.append_assoc]
  have hsplit : (A.colWord ++ D.footWords σ₁).map Prod.snd ++
      ((D.footWord c).map Prod.snd ++ (D.footWords σ₂).map Prod.snd) =
      Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) := by
    rw [← hs₁, hA₁.signs_eq, hw₁, e]
    simp only [List.map_append]
  obtain ⟨el, e'⟩ := List.append_inj hsplit (by simp only [List.length_map]; exact hL.symm)
  obtain ⟨ew, er⟩ := List.append_inj e' (by simp only [List.length_map]; exact hcab.symm)
  -- the two classes, at words given up to equality
  have key : ∀ {v₁ v₂ : List Bool} (f₁ : TangleB.FramedHom v₁ B.signs)
      (f₂ : TangleB.FramedHom v₂ B.signs),
      v₁ = Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) →
      v₂ = Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) →
      f₁.IsClassOf T₁ → f₂.IsClassOf T₂ → f₁.NoCircles → f₂.NoCircles →
      ∀ {cw₁ cw₂ : List (V × Bool)} (e₁ : A.colWord ++ D.footWords (σ₁ ++ c :: σ₂) = cw₁)
        (e₂ : A.colWord ++ D.footWords (σ₁ ++ c :: σ₂) = cw₂),
      f₁.Admits (cw₁.map Prod.fst) (B.colWord.map Prod.fst) →
      (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (σ₁ ++ c :: σ₂) ≫
          (appIso signedObj A.colWord (D.footWords (σ₁ ++ c :: σ₂))).inv ≫
          (castIso signedObj e₁).hom ≫ f₁.cval hθ cw₁ B.colWord =
        (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (σ₁ ++ c :: σ₂) ≫
          (appIso signedObj A.colWord (D.footWords (σ₁ ++ c :: σ₂))).inv ≫
          (castIso signedObj e₂).hom ≫ f₂.cval hθ cw₂ B.colWord := by
    intro v₁ v₂ f₁ f₂ hv₁ hv₂ hc₁ hc₂ hn₁ hn₂ cw₁ cw₂ e₁ e₂ ha₁
    subst hv₁ hv₂ e₁ e₂
    obtain ⟨up, rfl, rfl⟩ := hd₁.exists_comp_wordClass TangleB.FramedHom.stacking hd₂ hw hh hoc
      hfr hvtop hftop hc₁ hc₂
    obtain ⟨m, hm⟩ : ∃ m : listObj signedObj A.colWord ⟶
        listObj signedObj ((A.colWord ++ D.footWords σ₁) ++ D.footWords σ₂),
        (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (σ₁ ++ c :: σ₂) ≫
            (appIso signedObj A.colWord (D.footWords (σ₁ ++ c :: σ₂))).inv ≫
            (castIso signedObj e).hom =
          m ≫ listWhiskerLeft signedObj (A.colWord ++ D.footWords σ₁)
            (insertMap signedObj (p c) (D.footWords σ₂)) :=
      ⟨_, D.whiskerLeft_plugs_append_cons p A.colWord σ₁ c σ₂
        (by rw [D.footWords_append, List.append_assoc]) e⟩
    rw [TangleB.FramedHom.cval_eq_castIso hθ (TangleB.FramedHom.stacking.comp
        (TangleB.FramedHom.stacking.wordClass _ (isPath_dipSlabs (decide (s₁ < 0)) _ _ _ _)) up)
        e rfl,
      TangleB.FramedHom.cval_eq_castIso hθ (TangleB.FramedHom.stacking.comp
        (TangleB.FramedHom.stacking.wordClass _ (isPath_dipSlabs (decide (s₂ < 0)) _ _ _ _)) up)
        e rfl]
    simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
    rw [reassoc_of% hm, reassoc_of% hm]
    congr 1
    exact TangleB.FramedHom.insertMap_comp_cval_comp_wordClass_cup_strandPass_eq hθ _ _ _
      (isPath_dipSlabs (decide (s₁ < 0)) _ _ _ _) (isPath_dipSlabs (decide (s₂ < 0)) _ _ _ _) up
      hn₁ hn₂ (A.colWord ++ D.footWords σ₁) (D.footWord c) (D.footWords σ₂) el ew er
      (by rwa [e] at ha₁) hB.signs_eq.symm (p c)
  simp only [plugVal, plugInsert, freeVal, Category.assoc, Iso.inv_hom_id_assoc]
  have h := key (E₁.tangleClass h₁ hA₁ hB) (E₂.tangleClass h₂ hA₂ hB) hs₁ (hs₂.trans hs₁) hT₁ hT₂
    (E₁.noCircles_tangleClass h₁ hA₁ hB hann₁) (E₂.noCircles_tangleClass h₂ hA₂ hB hann₂)
    hw₁.symm hw₂.symm (E₁.admits_tangleClass h₁ hA₁ hB)
  rw [reassoc_of% h]

/-- **The value with plugs does not change at an event.** Let `E` be a cut diagram of `D`
without coupons and without annular ribbons, whose bottom `A'` reads as the bottom of `D`
followed by the feet of the coupons in the order `σ₁ ++ c :: σ₂`, and let `X` be an event of a
family through `E` (`RibbonGraphB.Diagram.CableEvent`): `E` is the member at the parameter `s₂`,
where the window of the ribbon that crosses the tube lies on one side of the cable, and the
diagram `E₁` is the member at the parameter `s₁`, where the window lies on the other side. Let
the collar of `E` of height `X.c₀` carry the flat framing, let the chart of `X` keep the points
above the collar above the dip, and let the points of the bottom `A'` be read as the points on
the left of the tube, then the points of the cable, which are as many as the feet of `c`, then
the points on the right of the tube, the first being as many as the points of the bottom of `D`
and the feet of the coupons of `σ₁`. Then `E₁` and `E` have the same value with plugs. -/
theorem CableEvent.plugVal_eq (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    {σ₁ σ₂ : List (Fin D.graph.coupons)} {c : Fin D.graph.coupons} {A' : Boundary V}
    {E : Diagram A' B} (X : E.CableEvent) (hA' : A'.IsCentred) (hB : B.IsCentred)
    (h0 : E.graph.coupons = 0) (hann : ∀ r, E.graph.annular r = false)
    (hw : A'.colWord = A.colWord ++ D.footWords (σ₁ ++ c :: σ₂)) {σ s₁ s₂ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hs₁ : s₁ ∈ Ioo X.a X.b) (hs₂ : s₂ ∈ Ioo X.a X.b)
    (hside₁ : ∀ t ∈ Icc X.t₁ X.t₂, |(X.c (s₁, t)).1 - X.x₀| ≤ X.r / 16 →
      0 < σ * (X.c (s₁, t)).2.1)
    (hside₂ : ∀ t ∈ Icc X.t₁ X.t₂, |(X.c (s₂, t)).1 - X.x₀| ≤ X.r / 16 →
      σ * (X.c (s₂, t)).2.1 < 0)
    (hE : ∀ r t, X.γ r (s₂, t) = E.strand r t ∧ X.ν r (s₂, t) = E.framing r t)
    (hcol : E.IsCollar X.c₀)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ≤ X.c₀ → E.framing r t = (1, 0, 0))
    (hhigh : ∀ p ∈ eventTube X.x₀ X.r X.ϱ X.h₁, X.c₀ ≤ p.2.2 →
      TangleB.dipHeight X.c₀ X.r (15 * X.r / 32) < (X.Φ (s₂, p)).2.2)
    {P₁ P₂ P₃ : List ((ℝ × ℝ) × (ℝ × ℝ) × V × Bool)} (hP : A'.pointList = P₁ ++ (P₂ ++ P₃))
    (hP₁ : ∀ a ∈ P₁, a.1.2 < X.x₀ - X.r) (hP₂ : ∀ a ∈ P₂, |a.1.2 - X.x₀| ≤ X.r / 16)
    (hP₃ : ∀ a ∈ P₃, X.x₀ + X.r < a.1.2)
    (hL : P₁.length = (A.colWord ++ D.footWords σ₁).length)
    (hcab : P₂.length = (D.footWord c).length) {E₁ : Diagram A' B}
    (h0₁ : E₁.graph.coupons = 0)
    (hE₁ : E₁.HasStrands E.graph (fun r t => X.γ r (s₁, t)) fun r t => X.ν r (s₁, t)) :
    D.plugVal hθ p (σ₁ ++ c :: σ₂) E₁ h0₁ hA' hB hw =
      D.plugVal hθ p (σ₁ ++ c :: σ₂) E h0 hA' hB hw := by
  have hr := X.r_pos
  -- the strands on the left of the tube and the strands of the cable
  have hLc : ((A'.pointList.map fun a => (a.1.2, a.2.2.2)).filter
      fun q => decide (q.1 < X.x₀ - X.r)).length = P₁.length := by
    rw [hP, List.map_append, List.map_append, List.filter_append, List.filter_append,
      List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.filter_eq_nil_iff.2,
      List.append_nil, List.append_nil, List.length_map]
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simp only [decide_eq_true_eq, not_lt]
      linarith [hP₃ a ha]
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simp only [decide_eq_true_eq, not_lt]
      linarith [(abs_le.1 (hP₂ a ha)).1]
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simpa only [decide_eq_true_eq] using hP₁ a ha
  have hcable : ((A'.pointList.map fun a => (a.1.2, a.2.2.2)).filter
      fun q => decide (|q.1 - X.x₀| ≤ X.r / 16)).length = P₂.length := by
    rw [hP, List.map_append, List.map_append, List.filter_append, List.filter_append,
      List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
      List.nil_append, List.append_nil, List.length_map]
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simp only [decide_eq_true_eq, not_le]
      rw [lt_abs]
      exact Or.inl (by linarith [hP₃ a ha])
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simpa only [decide_eq_true_eq] using hP₂ a ha
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      simp only [decide_eq_true_eq, not_le]
      rw [lt_abs]
      exact Or.inr (by linarith [hP₁ a ha])
  have hpts : ∀ a ∈ A'.pts, |a.1.2 - X.x₀| ≤ X.r / 16 ∨ X.r < |a.1.2 - X.x₀| := by
    intro a ha
    rw [← A'.mem_pointList, hP] at ha
    rcases List.mem_append.1 ha with h | h
    · exact Or.inr (lt_abs.2 (Or.inr (by linarith [hP₁ a h])))
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl (hP₂ a h)
      · exact Or.inr (lt_abs.2 (Or.inl (by linarith [hP₃ a h])))
  obtain ⟨F₁, F₂, g₁, g₂, hc₁, hc₂, hd₁, hd₂, hagree⟩ := X.exists_isLowDip hA' hB h0 hσ hs₁ hs₂
    hside₁ hside₂ hE hcol hflat hhigh hpts h0₁ hE₁
  have hann₁ : ∀ r, E₁.graph.annular r = false := by
    obtain ⟨e, -⟩ := hE₁
    rw [e]
    exact hann
  exact plugVal_eq_of_isLowDip hθ p h0₁ h0 hann₁ hann hA' hA' hB hw hw
    (hc₁ ▸ (F₁.isTangle_tangle g₁ hA' hB).isClassOf g₁ hA' hB)
    (hc₂ ▸ (F₂.isTangle_tangle g₂ hA' hB).isClassOf g₂ hA' hB) hd₁ hd₂ rfl rfl
    (fun q hq => (hagree q hq).1) (fun q hq => (hagree q hq).2)
    ((F₁.hasVerticalEnds_tangleVia g₁ hA' hB _ _).isVerticalAt (Or.inr rfl))
    ((F₁.hasBlackboardEnds_tangleVia g₁ hA' hB _ _).isFlatAt (Or.inr rfl))
    (hLc.trans hL) (hcable.trans hcab)

/-- **The value with plugs does not change at an event**, for a diagram cut along a system of
tails. Let the bottom `A'` of the cut diagram `E` consist of the points of the bottom of `D` and
of the feet of the tails `τ`, whose coupons stand in the order `σ₁ ++ c :: σ₂`, and let `X` be
an event of a family through `E` with the member `E₁` before it, as in
`RibbonGraphB.Diagram.CableEvent.plugVal_eq`. If the feet of `c` lie within `X.r / 16` of the
axis of the tube, and the points of the bottom of `D` and the feet of the coupons of `σ₁` on
the left of the tube, the feet of the coupons of `σ₂` on its right, then `E₁` and `E` have the
same value with plugs. -/
theorem CableEvent.plugVal_eq_of_isFootOrder
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (τ : D.TailSystem)
    {σ₁ σ₂ : List (Fin D.graph.coupons)} {c : Fin D.graph.coupons}
    (hord : τ.IsFootOrder (σ₁ ++ c :: σ₂)) (hrf : τ.IsRightFooted) {A' : Boundary V}
    (hA'pts : A'.pts = A.pts ∪ τ.feet) {E : Diagram A' B} (X : E.CableEvent)
    (hA' : A'.IsCentred) (hB : B.IsCentred) (h0 : E.graph.coupons = 0)
    (hann : ∀ r, E.graph.annular r = false)
    (hw : A'.colWord = A.colWord ++ D.footWords (σ₁ ++ c :: σ₂)) {σ s₁ s₂ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hs₁ : s₁ ∈ Ioo X.a X.b) (hs₂ : s₂ ∈ Ioo X.a X.b)
    (hside₁ : ∀ t ∈ Icc X.t₁ X.t₂, |(X.c (s₁, t)).1 - X.x₀| ≤ X.r / 16 →
      0 < σ * (X.c (s₁, t)).2.1)
    (hside₂ : ∀ t ∈ Icc X.t₁ X.t₂, |(X.c (s₂, t)).1 - X.x₀| ≤ X.r / 16 →
      σ * (X.c (s₂, t)).2.1 < 0)
    (hE : ∀ r t, X.γ r (s₂, t) = E.strand r t ∧ X.ν r (s₂, t) = E.framing r t)
    (hcol : E.IsCollar X.c₀)
    (hflat : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, (E.strand r t).2.2 ≤ X.c₀ → E.framing r t = (1, 0, 0))
    (hhigh : ∀ p ∈ eventTube X.x₀ X.r X.ϱ X.h₁, X.c₀ ≤ p.2.2 →
      TangleB.dipHeight X.c₀ X.r (15 * X.r / 32) < (X.Φ (s₂, p)).2.2)
    (hcl : X.x₀ - X.r / 16 ≤ τ.footLeft c) (hcr : τ.footRight c ≤ X.x₀ + X.r / 16)
    (hAl : ∀ a ∈ A.pts, a.1.2 < X.x₀ - X.r)
    (hl : ∀ c' ∈ σ₁, τ.footRight c' ≤ X.x₀ - X.r)
    (hr : ∀ c' ∈ σ₂, X.x₀ + X.r ≤ τ.footLeft c') {E₁ : Diagram A' B}
    (h0₁ : E₁.graph.coupons = 0)
    (hE₁ : E₁.HasStrands E.graph (fun r t => X.γ r (s₁, t)) fun r t => X.ν r (s₁, t)) :
    D.plugVal hθ p (σ₁ ++ c :: σ₂) E₁ h0₁ hA' hB hw =
      D.plugVal hθ p (σ₁ ++ c :: σ₂) E h0 hA' hB hw := by
  have hfoot : ∀ (σ' : List (Fin D.graph.coupons)) a, a ∈ σ'.flatMap τ.footList →
      ∃ c' ∈ σ', τ.footLeft c' < a.1.2 ∧ a.1.2 < τ.footRight c' := by
    intro σ' a ha
    obtain ⟨c', hc', hac'⟩ := List.mem_flatMap.1 ha
    obtain ⟨ℓ, rfl, rfl⟩ := τ.mem_footList.1 hac'
    exact ⟨_, hc', τ.footLeft_lt_foot ℓ, τ.foot_lt_footRight ℓ⟩
  have hlen : ∀ σ' : List (Fin D.graph.coupons),
      (σ'.flatMap τ.footList).length = (D.footWords σ').length := by
    intro σ'
    induction σ' with
    | nil => rfl
    | cons c' σ' ih =>
      rw [List.flatMap_cons, List.length_append, ih, footWords, List.length_append,
        ← τ.map_footList c', List.length_map]
  refine X.plugVal_eq hθ p hA' hB h0 hann hw hσ hs₁ hs₂ hside₁ hside₂ hE hcol hflat hhigh
    (P₁ := A.pointList ++ σ₁.flatMap τ.footList) (P₂ := τ.footList c)
    (P₃ := σ₂.flatMap τ.footList) ?_ ?_ ?_ ?_ ?_ ?_ h0₁ hE₁
  · rw [τ.pointList_eq hord hrf hA'pts, List.flatMap_append, List.flatMap_cons,
      List.append_assoc]
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hAl a (A.mem_pointList.1 ha)
    · obtain ⟨c', hc', -, h2⟩ := hfoot σ₁ a ha
      exact h2.trans_le (hl c' hc')
  · intro a ha
    obtain ⟨ℓ, rfl, rfl⟩ := τ.mem_footList.1 ha
    rw [abs_le]
    constructor
    · linarith [τ.footLeft_lt_foot ℓ]
    · linarith [τ.foot_lt_footRight ℓ]
  · intro a ha
    obtain ⟨c', hc', h1, -⟩ := hfoot σ₂ a ha
    exact (hr c' hc').trans_lt h1
  · rw [List.length_append, List.length_append, hlen, Boundary.colWord, List.length_map]
  · rw [← τ.map_footList c, List.length_map]

end Diagram

end RibbonGraphB

end
