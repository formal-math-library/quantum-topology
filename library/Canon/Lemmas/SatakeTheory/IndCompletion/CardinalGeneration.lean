import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalNerve

/-!
# Generation under `κ`-filtered colimits

A set of objects generates the smallest full subcategory that contains it and is closed under small
`κ`-filtered colimits.  In the nerve of a category generation is what category theory makes of it:
for a regular cardinal `κ`, a class of objects generates exactly when no proper class of objects
that is closed under `κ`-filtered colimits contains it.

## Main results

* `SatakeTheory.IndCompletion.generatesUnderCardinalFilteredColimits_fullSubcomplex`
* `SatakeTheory.IndCompletion.generatesUnderCardinalFilteredColimits_nerve_iff`
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SatakeTheory.IndCompletion

/-- **A set of objects generates its closure.**  In a simplicial set, a set `S` of vertices
generates under small `κ`-filtered colimits the smallest full part that contains `S` and is closed
under small `κ`-filtered colimits. -/
theorem generatesUnderCardinalFilteredColimits_fullSubcomplex {κ : Cardinal.{w}} {C : SSet.{u}}
    {S P : Set (C _⦋0⦌)}
    (hP : ∀ x, x ∈ P ↔ ∀ Q : C _⦋0⦌ → Prop, (∀ y ∈ S, Q y) →
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C) (c : (coconeSpace p) _⦋0⦌),
        SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c → (∀ k : K _⦋0⦌, Q (p.app _ k)) →
          Q (coconeApex c)) → Q x) :
    GeneratesUnderCardinalFilteredColimits κ
      {x : (InfinityCat.fullSubcomplex C P : SSet.{u}) _⦋0⦌ | x.1 ∈ S} := by
  intro Q hQ hcl x
  have hi := isFullInclusion_infinityCat_fullSubcomplex P
  let R (y : C _⦋0⦌) : Prop :=
    ∃ hy : y ∈ (InfinityCat.fullSubcomplex C P).obj (op ⦋0⦌), Q ⟨y, hy⟩
  suffices h : R x.1 from h.choose_spec
  refine (hP _).1 ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2) R (fun y hy =>
    ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ((hP _).2 fun _ h _ => h y hy), hQ _ hy⟩)
    fun K hK p c hf hc hp => ?_
  obtain ⟨q, rfl⟩ := hi.exists_lift p fun k => ⟨⟨_, (hp k).1⟩, rfl⟩
  have hx : coconeApex c ∈ (InfinityCat.fullSubcomplex C P).obj (op ⦋0⦌) :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ((hP _).2 fun T hT hTcl =>
      hTcl K hK _ c hf hc fun k =>
        (hP _).1 ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (hp k).1) T hT hTcl)
  obtain ⟨d, -, hd, hd'⟩ := hi.exists_isColimitCocone q hc (x := ⟨coconeApex c, hx⟩) rfl
  exact ⟨hx, hd ▸ hcl K hK q d hf hd' fun k => (hp k).choose_spec⟩

section

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {D : Type (max u v)} [Category.{v} D]

/-- The colimit of a small `κ`-filtered diagram in the nerve of a category belongs to every class of
objects that contains its values and is closed under `κ`-filtered colimits. -/
theorem prop_coconeApex (P : ObjectProperty D)
    (hP : ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
      P.IsClosedUnderColimitsOfShape J)
    {K : SSet.{max u v}} (hK : ∀ n, Small.{w} (K.obj n)) (hf : SSet.IsCardinalFiltered κ K)
    {p : K ⟶ nerve D} {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c)
    (h : ∀ k : K _⦋0⦌, P (nerveEquiv (p.app _ k))) : P (nerveEquiv (coconeApex c)) := by
  have := hf.1
  have : EssentiallySmall.{w} ((truncation 2).obj K).HomotopyCategory :=
    essentiallySmall_homotopyCategory
  have := isCardinalFiltered_homotopyCategory hf
  have := CategoryTheory.IsCardinalFiltered.of_equivalence κ
    (equivSmallModel.{w} ((truncation 2).obj K).HomotopyCategory)
  have := hP (SmallModel.{w} ((truncation 2).obj K).HomotopyCategory)
  have := ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence (P := P)
    (equivSmallModel.{w} ((truncation 2).obj K).HomotopyCategory).symm
  obtain ⟨a, α, ha, hl, hα⟩ := InfinityCat.exists_legs_of_cocone (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  have hu := (InfinityCat.isColimitCocone_nerve_iff_of_legs (coconeCylinder c)
    (ι₀_coconeCylinder c) (by rw [← ha]; exact ι₁_coconeCylinder c) hl).1
      (by rw [← ha]; exact (isColimitCocone_nerve_iff_infinityCat c).1 hc)
  obtain ⟨hcol⟩ := (nonempty_isColimit_familyCocone_iff p α hα).2 hu
  rw [ha, Equiv.apply_symm_apply]
  refine P.prop_of_isColimit hcol fun X => ?_
  obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  exact h k

end

section

variable {κ : Cardinal.{v}} [Fact κ.IsRegular] {D : Type (max u v)} [Category.{v} D]

attribute [local instance] uliftCategory in
/-- A `κ`-filtered colimit in a category is the apex of a colimit cocone on a small `κ`-filtered
diagram in the nerve, with the same values. -/
theorem exists_isColimitCocone {J : Type v} [SmallCategory J]
    [CategoryTheory.IsCardinalFiltered J κ] {X : D} (π : ColimitPresentation J X) :
    ∃ (K : SSet.{max u v}) (p : K ⟶ nerve D) (c : (coconeSpace p) _⦋0⦌),
      (∀ n, Small.{v} (K.obj n)) ∧ SSet.IsCardinalFiltered κ K ∧ SSet.IsColimitCocone c ∧
        coconeApex c = nerveEquiv.symm X ∧
          ∀ k : K _⦋0⦌, ∃ j, p.app _ k = nerveEquiv.symm (π.diag.obj j) := by
  have := CategoryTheory.IsCardinalFiltered.of_equivalence κ (ULift.equivalence.{v, v, u} (C := J))
  let s : Cocone (ULift.equivalence.{v, v, u}.inverse ⋙ π.diag) :=
    π.cocone.whisker ULift.equivalence.{v, v, u}.inverse
  have hs : IsColimit s := π.isColimit.whiskerEquivalence ULift.equivalence.{v, v, u}.symm
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (InfinityCat.nerveCocone s) _
    (InfinityCat.ι₀_nerveCocone s) (InfinityCat.ι₁_nerveCocone s)
  refine ⟨nerve (ULift.{u} J), _, c, fun n => small_nerve_obj_of_locallySmall _ n,
    isCardinalFiltered_nerve_iff.2 this, ?_, hx, fun k =>
      ⟨(nerveEquiv k).down, nerveEquiv.injective rfl⟩⟩
  rw [isColimitCocone_nerve_iff_infinityCat, hc, hx]
  exact (InfinityCat.isColimitCocone_nerveCocone_iff s).2 ⟨hs⟩

/-- **Generation in nerves.**  A class of objects of a category generates its nerve under small
`κ`-filtered colimits exactly when every class of objects that contains it and is closed under
`κ`-filtered colimits consists of all objects. -/
theorem generatesUnderCardinalFilteredColimits_nerve_iff (S : ObjectProperty D) :
    GeneratesUnderCardinalFilteredColimits κ {x : (nerve D) _⦋0⦌ | S (nerveEquiv x)} ↔
      ∀ P : ObjectProperty D, S ≤ P →
        (∀ (J : Type v) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
          P.IsClosedUnderColimitsOfShape J) → P = ⊤ := by
  constructor
  · intro h P hSP hP
    refine eq_top_iff.2 fun X _ => ?_
    exact h (fun x => P (nerveEquiv x)) (fun x hx => hSP _ hx)
      (fun K hK p c hf hc hp => prop_coconeApex P hP hK hf hc hp) (nerveEquiv.symm X)
  · intro h P hS hcl x
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    refine (h (fun X => P (nerveEquiv.symm X)) (fun X hX => hS _ hX) fun J _ _ => ⟨?_⟩).ge X trivial
    rintro X ⟨π⟩
    obtain ⟨K, p, c, hK, hf, hc, hx, hp⟩ := exists_isColimitCocone (κ := κ) π.toColimitPresentation
    rw [← hx]
    refine hcl K hK p c hf hc fun k => ?_
    obtain ⟨j, hj⟩ := hp k
    exact hj ▸ π.prop_diag_obj j

end

end SatakeTheory.IndCompletion
