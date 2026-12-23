/-
Systems of tails whose cuts have the same value with plugs.
-/
import Canon.Lemmas.RibbonGraph.Tail.FineWidth
import Canon.Lemmas.RibbonGraph.TailIndep.ValIsotopy

/-!
# Systems of tails whose cuts have the same value

The value of a cutting is the value with plugs of the diagram cut along its tails. Two systems
of tails of one diagram have *cuts of the same value* (`TailSystem.CutsSameVal`) when, for all
small splicing widths, the diagrams cut along them have the same value with plugs. Isotopic cuts
have the same value, but so have the cuts on the two sides of an event, where a tail passes
through a ribbon: there the tangles are not isotopic, and the plugs absorb the difference. The
relation lets both kinds of steps be chained.

* `RibbonGraphB.Diagram.TailSystem.fixedEndIsotopic_of_cut_widths`: the tangles of two cuts
  along one system of tails, with different splicing widths, are fixed-end isotopic.
* `RibbonGraphB.Diagram.TailSystem.cutsIsotopic_refl`: a system of tails whose cuts with small
  widths are diagrams has cuts isotopic to themselves; so has every separated system
  (`TailSystem.IsSeparated.cutsIsotopic_refl`).
* `RibbonGraphB.Diagram.TailSystem.CutsSameVal`: the relation; it is symmetric
  (`CutsSameVal.symm`), transitive through systems whose cuts are diagrams (`CutsSameVal.trans`),
  implied by isotopy of the cuts (`CutsIsotopic.cutsSameVal`), and it holds as soon as one cut
  of each system, of small width, has the same value (`CutsSameVal.of_plugVal_eq`).
* `RibbonGraphB.Diagram.Cutting.val_eq_of_cutsSameVal`: two cuttings with the coupons in the
  same order whose cuts have the same value have the same value.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

namespace Diagram

namespace TailSystem

section Widths

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **The splicing width does not matter.** If the ribbons cut along a system of tails are the
ribbons of diagrams from the centred boundary `A₁` for all splicing widths below `δ₁`, then the
tangles of any two of these diagrams are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_cut_widths (τ : D.TailSystem) {A₁ : Boundary C}
    (hA₁ : A₁.IsCentred) (hB : B.IsCentred) {δ₁ : ℝ}
    (hcut : ∀ δ ∈ Ioo 0 δ₁, ∃ E : Diagram A₁ B,
      E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ))
    {δ δ' : ℝ} (hδ : δ ∈ Ioo 0 δ₁) (hδ' : δ' ∈ Ioo 0 δ₁) {E E' : Diagram A₁ B}
    (hE : E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ))
    (hE' : E'.HasStrands D.graph.cut (τ.cutStrand δ') (τ.cutFraming δ'))
    {n c : ℕ} {T T' : FramedTangleB n c} (hT : E.IsTangle T) (hT' : E'.IsTangle T') :
    T.FixedEndIsotopic T' := by
  have h0 : D.graph.cut.coupons = 0 := rfl
  have hsm := isSmoothOn_const τ (Ioo (0 : ℝ) δ₁)
  have hid : ContDiffOn ℝ ∞ (fun x : ℝ => x) (Ioo (0 : ℝ) δ₁) := contDiffOn_id
  have hne : ∀ x ∈ Ioo (0 : ℝ) δ₁, x ≠ 0 := fun x hx => hx.1.ne'
  exact IsTangle.fixedEndIsotopic_of_hasStrands h0 hA₁ hB
    (γ := fun r p => τ.cutStrand p.1 r p.2) (ν := fun r p => τ.cutFraming p.1 r p.2)
    (fun r => hsm.contDiffOn_cutStrand hid hne r)
    (fun r => hsm.contDiffOn_cutFraming isOpen_Ioo hid hne r)
    hcut hδ hδ' hE hE' hT hT'

/-- A system of tails whose cuts with small splicing widths are diagrams has cuts isotopic to
themselves: the splicing width does not matter. -/
theorem cutsIsotopic_refl (τ : D.TailSystem) {A₁ : Boundary C} (hA₁ : A₁.IsCentred)
    (hB : B.IsCentred) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hcut : ∀ δ ∈ Ioo 0 δ₁, ∃ E : Diagram A₁ B,
      E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)) :
    CutsIsotopic τ τ A₁ A₁ :=
  ⟨δ₁, hδ₁, fun _ hδ _ hδ' _ _ hE hE' _ _ hT hT' =>
    (τ.fixedEndIsotopic_of_cut_widths hA₁ hB hcut hδ hδ' hE hE' hT hT').isotopic.freeEndIsotopic⟩

/-- The ribbons cut along a separated system of tails are the ribbons of a diagram, for all
splicing widths below a bound. -/
theorem IsSeparated.exists_forall_cut {τ : D.TailSystem} (hτ : τ.IsSeparated) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∃ E : Diagram (τ.bottom hτ) B,
      E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ) := by
  obtain ⟨δ₁, hδ₁, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_exists_diagram hτ)
  exact ⟨δ₁, hδ₁, fun δ hδ => h hδ⟩

/-- A separated system of tails has cuts isotopic to themselves. -/
theorem IsSeparated.cutsIsotopic_refl {τ : D.TailSystem} (hτ : τ.IsSeparated) (hA : A.IsCentred)
    (hB : B.IsCentred) : CutsIsotopic τ τ (τ.bottom hτ) (τ.bottom hτ) := by
  obtain ⟨δ₁, hδ₁, h⟩ := hτ.exists_forall_cut
  exact τ.cutsIsotopic_refl (isCentred_bottom hτ hA) hB hδ₁ h

end Widths

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- The diagrams cut along two systems of tails of one diagram have the same value with plugs:
for all small splicing widths, the diagram from `A₁` cut along `τ` and the diagram from `A₂` cut
along `τ'` have the same value with the morphisms `p` put in at the feet of the coupons, read in
the order `σ`. -/
def CutsSameVal (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ : List (Fin D.graph.coupons)) (τ τ' : D.TailSystem) (A₁ A₂ : Boundary V) : Prop :=
  ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ δ' ∈ Ioo 0 δ₀, ∀ (E : Diagram A₁ B) (E' : Diagram A₂ B),
    E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ) →
    E'.HasStrands D.graph.cut (τ'.cutStrand δ') (τ'.cutFraming δ') →
    ∀ (h₁ : E.graph.coupons = 0) (h₂ : E'.graph.coupons = 0) (hA₁ : A₁.IsCentred)
      (hA₂ : A₂.IsCentred) (hB : B.IsCentred) (hw₁ : A₁.colWord = A.colWord ++ D.footWords σ)
      (hw₂ : A₂.colWord = A.colWord ++ D.footWords σ),
      D.plugVal hθ p σ E h₁ hA₁ hB hw₁ = D.plugVal hθ p σ E' h₂ hA₂ hB hw₂

variable {hθ} {p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)}
  {σ : List (Fin D.graph.coupons)} {τ τ' τ'' : D.TailSystem} {A₁ A₂ A₃ : Boundary V}

/-- Systems of tails with isotopic cuts have cuts of the same value. -/
theorem CutsIsotopic.cutsSameVal (h : CutsIsotopic τ τ' A₁ A₂) :
    CutsSameVal hθ p σ τ τ' A₁ A₂ := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  refine ⟨δ₀, hδ₀, fun δ hδ δ' hδ' E E' hE hE' h₁ h₂ hA₁ hA₂ hB hw₁ hw₂ => ?_⟩
  obtain ⟨T, hT⟩ := hE.exists_isTangle rfl hA₁ hB
  obtain ⟨T', hT'⟩ := hE'.exists_isTangle rfl hA₂ hB
  exact D.plugVal_eq_of_freeEndIsotopic hθ p σ h₁ h₂ hA₁ hA₂ hB hw₁ hw₂ hT hT'
    (h δ hδ δ' hδ' E E' hE hE' T T' hT hT')

namespace CutsSameVal

theorem symm (h : CutsSameVal hθ p σ τ τ' A₁ A₂) : CutsSameVal hθ p σ τ' τ A₂ A₁ := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  exact ⟨δ₀, hδ₀, fun δ hδ δ' hδ' E E' hE hE' h₁ h₂ hA₁ hA₂ hB hw₁ hw₂ =>
    (h δ' hδ' δ hδ E' E hE' hE h₂ h₁ hA₂ hA₁ hB hw₂ hw₁).symm⟩

/-- Having cuts of the same value is transitive through a system of tails whose cuts with small
splicing widths are diagrams, from a centred boundary that reads the feet in the order `σ`. -/
theorem trans (h : CutsSameVal hθ p σ τ τ' A₁ A₂) (h' : CutsSameVal hθ p σ τ' τ'' A₂ A₃)
    (hA₂ : A₂.IsCentred) (hw₂ : A₂.colWord = A.colWord ++ D.footWords σ)
    (hcut : ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∃ E : Diagram A₂ B,
      E.HasStrands D.graph.cut (τ'.cutStrand δ) (τ'.cutFraming δ)) :
    CutsSameVal hθ p σ τ τ'' A₁ A₃ := by
  obtain ⟨δ₀, hδ₀, h1⟩ := h
  obtain ⟨δ₀', hδ₀', h2⟩ := h'
  obtain ⟨δ₁, hδ₁, hcut⟩ := hcut
  -- a cut along the middle system, of a small width
  have hm0 : 0 < min (min δ₀ δ₀') δ₁ := lt_min (lt_min hδ₀ hδ₀') hδ₁
  have hm1 : min (min δ₀ δ₀') δ₁ / 2 < δ₀ :=
    lt_of_lt_of_le (half_lt_self hm0) ((min_le_left _ _).trans (min_le_left _ _))
  have hm2 : min (min δ₀ δ₀') δ₁ / 2 < δ₀' :=
    lt_of_lt_of_le (half_lt_self hm0) ((min_le_left _ _).trans (min_le_right _ _))
  have hm3 : min (min δ₀ δ₀') δ₁ / 2 < δ₁ :=
    lt_of_lt_of_le (half_lt_self hm0) (min_le_right _ _)
  obtain ⟨Em, hEm⟩ := hcut _ ⟨half_pos hm0, hm3⟩
  have h0m : Em.graph.coupons = 0 := by
    rw [hEm.1]
    rfl
  refine ⟨min δ₀ δ₀', lt_min hδ₀ hδ₀',
    fun δ hδ δ' hδ' E E' hE hE' h₁ h₃ hA₁ hA₃ hB hw₁ hw₃ => ?_⟩
  exact (h1 δ ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩ _ ⟨half_pos hm0, hm1⟩ E Em hE hEm
    h₁ h0m hA₁ hA₂ hB hw₁ hw₂).trans (h2 _ ⟨half_pos hm0, hm2⟩ δ'
      ⟨hδ'.1, lt_of_lt_of_le hδ'.2 (min_le_right _ _)⟩ Em E' hEm hE' h0m h₃ hA₂ hA₃ hB hw₂ hw₃)

/-- **One pair of cuts decides.** Let the cuts of the two systems of tails be diagrams for all
splicing widths below `δ₁`. If one cut of the first system and one cut of the second, with
widths below `δ₁`, have the same value with plugs, then the two systems have cuts of the same
value. -/
theorem of_plugVal_eq {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hcut : ∀ δ ∈ Ioo 0 δ₁, ∃ E : Diagram A₁ B,
      E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ))
    (hcut' : ∀ δ ∈ Ioo 0 δ₁, ∃ E : Diagram A₂ B,
      E.HasStrands D.graph.cut (τ'.cutStrand δ) (τ'.cutFraming δ))
    {δ δ' : ℝ} (hδ : δ ∈ Ioo 0 δ₁) (hδ' : δ' ∈ Ioo 0 δ₁) {E : Diagram A₁ B} {E' : Diagram A₂ B}
    (hE : E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ))
    (hE' : E'.HasStrands D.graph.cut (τ'.cutStrand δ') (τ'.cutFraming δ'))
    (hval : ∀ (h₁ : E.graph.coupons = 0) (h₂ : E'.graph.coupons = 0) (hA₁ : A₁.IsCentred)
      (hA₂ : A₂.IsCentred) (hB : B.IsCentred) (hw₁ : A₁.colWord = A.colWord ++ D.footWords σ)
      (hw₂ : A₂.colWord = A.colWord ++ D.footWords σ),
      D.plugVal hθ p σ E h₁ hA₁ hB hw₁ = D.plugVal hθ p σ E' h₂ hA₂ hB hw₂) :
    CutsSameVal hθ p σ τ τ' A₁ A₂ := by
  refine ⟨δ₁, hδ₁, fun η hη η' hη' F F' hF hF' h₁ h₂ hA₁ hA₂ hB hw₁ hw₂ => ?_⟩
  have h0 : E.graph.coupons = 0 := by
    rw [hE.1]
    rfl
  have h0' : E'.graph.coupons = 0 := by
    rw [hE'.1]
    rfl
  obtain ⟨T, hT⟩ := hF.exists_isTangle rfl hA₁ hB
  obtain ⟨Tm, hTm⟩ := hE.exists_isTangle rfl hA₁ hB
  obtain ⟨Tm', hTm'⟩ := hE'.exists_isTangle rfl hA₂ hB
  obtain ⟨T', hT'⟩ := hF'.exists_isTangle rfl hA₂ hB
  rw [D.plugVal_eq_of_freeEndIsotopic hθ p σ h₁ h0 hA₁ hA₁ hB hw₁ hw₁ hT hTm
      (τ.fixedEndIsotopic_of_cut_widths hA₁ hB hcut hη hδ hF hE hT hTm).isotopic.freeEndIsotopic,
    hval h0 h0' hA₁ hA₂ hB hw₁ hw₂]
  exact D.plugVal_eq_of_freeEndIsotopic hθ p σ h0' h₂ hA₂ hA₂ hB hw₂ hw₂ hTm' hT'
    (τ'.fixedEndIsotopic_of_cut_widths hA₂ hB hcut' hδ' hη' hE' hF' hTm'
      hT').isotopic.freeEndIsotopic

end CutsSameVal

end TailSystem

namespace Cutting

open TailSystem

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {θ : 𝟭 V ≅ 𝟭 V} {hθ : TensorCat.IsRibbon θ}
  {p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)}

/-- **Two cuttings with the coupons in the same order whose cuts have the same value have the
same value.** -/
theorem val_eq_of_cutsSameVal {X X' : D.Cutting}
    (h : CutsSameVal hθ p X.order X.tails X'.tails X.bottom X'.bottom)
    (hσ : X.order = X'.order) (hA : A.IsCentred) (hB : B.IsCentred) :
    X.val hθ p hA hB = X'.val hθ p hA hB := by
  obtain ⟨δ₀, hδ₀, h⟩ := h
  obtain ⟨δ₁, hall, δ, hδ, -⟩ := X.isCut.exists_width
  obtain ⟨δ₁', hall', δ', hδ', -⟩ := X'.isCut.exists_width
  have hδ₁ : 0 < δ₁ := hδ.1.trans hδ.2
  have hδ₁' : 0 < δ₁' := hδ'.1.trans hδ'.2
  -- cuts of the two cuttings with one small width
  have hm0 : 0 < min δ₀ (min δ₁ δ₁') := lt_min hδ₀ (lt_min hδ₁ hδ₁')
  have hm : min δ₀ (min δ₁ δ₁') / 2 ∈ Ioo 0 δ₀ :=
    ⟨half_pos hm0, lt_of_lt_of_le (half_lt_self hm0) (min_le_left _ _)⟩
  have hm1 : min δ₀ (min δ₁ δ₁') / 2 ∈ Ioo 0 δ₁ :=
    ⟨half_pos hm0, lt_of_lt_of_le (half_lt_self hm0) ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hm1' : min δ₀ (min δ₁ δ₁') / 2 ∈ Ioo 0 δ₁' :=
    ⟨half_pos hm0,
      lt_of_lt_of_le (half_lt_self hm0) ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨E, hE⟩ := hall _ hm1
  obtain ⟨E', hE'⟩ := hall' _ hm1'
  have hcut : X.tails.IsCut E := ⟨X.isCut.pts_eq, δ₁, hall, _, hm1, hE⟩
  have hcut' : X'.tails.IsCut E' := ⟨X'.isCut.pts_eq, δ₁', hall', _, hm1', hE'⟩
  rw [X.val_eq_plugVal hθ p hA hB hcut, X'.val_eq_plugVal hθ p hA hB hcut']
  have key : ∀ (σ' : List (Fin D.graph.coupons)) (_ : X.order = σ')
      (hw' : X'.bottom.colWord = A.colWord ++ D.footWords σ'),
      D.plugVal hθ p X.order E hcut.coupons_eq_zero (X.isCut.isCentred hA) hB X.colWord_bottom =
        D.plugVal hθ p σ' E' hcut'.coupons_eq_zero (X'.isCut.isCentred hA) hB hw' := by
    rintro σ' rfl hw'
    exact h _ hm _ hm E E' hE hE' _ _ _ _ hB _ hw'
  exact key _ hσ _

end Cutting

end Diagram

end RibbonGraphB

end
