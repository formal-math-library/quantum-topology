import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.NerveCompactness
import Canon.Lemmas.SSet.NerveColimitExists
import Canon.Lemmas.SSet.NerveSmall
import Canon.SatakeTheory.CardinalFilteredColimits
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.SetTheory.Cardinal.Regular

/-!
# `κ`-filtered colimits and `κ`-compact elements in nerves of preorders

Let `κ` be a regular cardinal.  A set of elements of a preorder is `κ`-directed if, as a category,
it is `κ`-filtered: any fewer than `κ` of its elements have an upper bound in it.  The colimit of a
`κ`-filtered diagram in the nerve is the least upper bound of its values, which form a `κ`-directed
set, and every `κ`-directed set arises so.

## Main results

* `SatakeTheory.hasCardinalFilteredColimits_nerve_iff_isLUB`: colimits are least upper bounds.
* `SatakeTheory.generatesUnderCardinalFilteredColimits_nerve_iff_isLUB`: generating sets.
* `SatakeTheory.isCardinalCompact_nerve_iff`: compact elements of the nerve of a preorder.
* `SatakeTheory.isFullyFaithful_nerveMap_iff_reflects`: fully faithful maps of preorders.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open scoped Cardinal

namespace SatakeTheory

variable {P Q : Type u} [Preorder P] [Preorder Q] {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- A set of elements of a preorder is `κ`-filtered, as a category, exactly when any fewer than `κ`
of its elements have an upper bound in it. -/
theorem isCardinalFiltered_set_iff {S : Set P} :
    IsCardinalFiltered S κ ↔ ∀ T ⊆ S, HasCardinalLT T κ → ∃ s ∈ S, ∀ t ∈ T, t ≤ s := by
  constructor
  · intro h T hT hκ
    let f : T → S := fun t => ⟨t.1, hT t.2⟩
    exact ⟨_, (IsCardinalFiltered.max f hκ).2, fun t ht =>
      leOfHom (IsCardinalFiltered.toMax f hκ ⟨t, ht⟩)⟩
  · refine fun h => ⟨fun {A} _ F hA => ?_⟩
    obtain ⟨s, hs, H⟩ := h (Set.range fun a => (F.obj a).1)
      (Set.range_subset_iff.2 fun a => (F.obj a).2)
      ((hasCardinalLT_of_hasCardinalLT_arrow hA).of_surjective _ Set.rangeFactorization_surjective)
    exact ⟨{ pt := ⟨s, hs⟩, ι := { app := fun a => homOfLE (H _ ⟨a, rfl⟩) } }⟩

/-- A `κ`-directed set is not empty. -/
theorem nonempty_of_isCardinalFiltered {S : Set P} (hS : IsCardinalFiltered S κ) : S.Nonempty :=
  Set.nonempty_coe_sort.1 (IsCardinalFiltered.nonempty S κ)

/-- The values of a `κ`-filtered diagram in the nerve of a preorder form a `κ`-directed set. -/
theorem isCardinalFiltered_range {K : SSet.{u}} (hK : SSet.IsCardinalFiltered.{w} κ K)
    (p : K ⟶ nerve P) :
    IsCardinalFiltered (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) κ := by
  refine isCardinalFiltered_set_iff.2 fun T hT hκ => ?_
  choose f hf using fun t : T => hT t.2
  obtain ⟨k, hk⟩ := FoundationalLemmas.TensorPresentable.exists_forall_app_le hK p f hκ
  exact ⟨_, ⟨k, rfl⟩, fun t ht => (hf ⟨t, ht⟩).ge.trans (hk ⟨t, ht⟩)⟩

/-- The nerve of a `κ`-directed set is `κ`-filtered. -/
theorem isCardinalFiltered_nerve_set {S : Set P} (hS : IsCardinalFiltered S κ) :
    SSet.IsCardinalFiltered.{w} κ (nerve S) :=
  (isCardinalFiltered_nerve_iff_bddAbove κ).2 fun _ hT =>
    ⟨_, fun t ht => leOfHom (IsCardinalFiltered.toMax (fun t => t.1) hT ⟨t, ht⟩)⟩

/-- The image of a `κ`-directed set under a monotone map is `κ`-directed. -/
theorem isCardinalFiltered_image {Q : Type v} [Preorder Q] (f : P →o Q) {S : Set P}
    (hS : IsCardinalFiltered S κ) : IsCardinalFiltered (f '' S) κ := by
  refine isCardinalFiltered_set_iff.2 fun T hT hκ => ?_
  choose g hg hgT using fun t : T => hT t.2
  obtain ⟨s, hs, h⟩ := isCardinalFiltered_set_iff.1 hS (Set.range g) (Set.range_subset_iff.2 hg)
    (hκ.of_surjective _ Set.rangeFactorization_surjective)
  exact ⟨f s, ⟨s, hs, rfl⟩, fun t ht => (hgT ⟨t, ht⟩).ge.trans (f.monotone (h _ ⟨⟨t, ht⟩, rfl⟩))⟩

/-- The inclusion of a set of elements, as a diagram in the nerve of the preorder. -/
noncomputable def inclusionDiagram (S : Set P) : nerve S ⟶ nerve P :=
  nerveMap (show Monotone (fun s : S => s.1) from fun _ _ h => h).functor

/-- The values of the inclusion of a set. -/
theorem range_inclusionDiagram (S : Set P) :
    (Set.range fun k : (nerve S) _⦋0⦌ => nerveEquiv ((inclusionDiagram S).app _ k)) = S :=
  Set.ext fun _ => ⟨fun ⟨k, hk⟩ => hk ▸ (nerveEquiv k).2, fun h => ⟨nerveEquiv.symm ⟨_, h⟩, rfl⟩⟩

/-- A least upper bound of a set is the apex of a colimit cocone on its inclusion. -/
theorem exists_isColimitCocone_inclusionDiagram {S : Set P} {b : P} (hb : IsLUB S b) :
    ∃ c : (coconeSpace (inclusionDiagram S)) _⦋0⦌, SSet.IsColimitCocone c ∧
      coconeApex c = nerveEquiv.symm b := by
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound (inclusionDiagram S) b fun k =>
    hb.1 (nerveEquiv k).2
  exact ⟨c, (isColimitCocone_nerve_iff_isLUB _ c).2 (by rwa [hc, range_inclusionDiagram]),
    nerveEquiv.eq_symm_apply.2 hc⟩

/-- The nerve of a small preorder has small `κ`-filtered colimits exactly when each `κ`-directed
set has a least upper bound. -/
theorem hasCardinalFilteredColimits_nerve_iff_isLUB [Small.{w} P] :
    HasCardinalFilteredColimits κ (nerve P) ↔
      ∀ S : Set P, IsCardinalFiltered S κ → ∃ b, IsLUB S b := by
  constructor
  · intro h S hS
    have h' := (NerveColimit.exists_isColimitCocone_iff (inclusionDiagram S)).1
      (h _ (small_nerve_obj S) (isCardinalFiltered_nerve_set hS) _)
    rwa [range_inclusionDiagram] at h'
  · exact fun h K _ hK p =>
      (NerveColimit.exists_isColimitCocone_iff p).2 (h _ (isCardinalFiltered_range hK p))

/-- A set of elements generates the nerve of a preorder under small `κ`-filtered colimits exactly
when no proper set that contains it is closed under least upper bounds of small `κ`-directed
sets. -/
theorem generatesUnderCardinalFilteredColimits_nerve_iff_isLUB (S : Set P) :
    GeneratesUnderCardinalFilteredColimits κ {x : (nerve P) _⦋0⦌ | nerveEquiv x ∈ S} ↔
      ∀ T : Set P, S ⊆ T → (∀ (A : Set P) (b : P), Small.{w} A → IsCardinalFiltered A κ →
        IsLUB A b → A ⊆ T → b ∈ T) → T = Set.univ := by
  constructor
  · intro h T hST hT
    refine Set.eq_univ_of_forall fun b => h (fun x => nerveEquiv x ∈ T) (fun x hx => hST hx)
      (fun K hK p c hf hc hp => ?_) (nerveEquiv.symm b)
    have : Small.{w} (K _⦋0⦌) := hK _
    exact hT _ _ (small_range _) (isCardinalFiltered_range hf p)
      ((isColimitCocone_nerve_iff_isLUB p c).1 hc) (Set.range_subset_iff.2 hp)
  · intro h C hS hC x
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x
    refine (h {b | C (nerveEquiv.symm b)} (fun b hb => hS _ hb) fun A b _ hA hb hAC => ?_).ge
      (Set.mem_univ b)
    obtain ⟨c, hc, hcb⟩ := exists_isColimitCocone_inclusionDiagram hb
    change C (nerveEquiv.symm b)
    rw [← hcb]
    refine hC _ (fun n => small_nerve_obj A n) _ c (isCardinalFiltered_nerve_set hA) hc fun k => ?_
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
    exact (congrArg C (nerveEquiv.injective rfl)).mp (hAC a.2)

/-- **Compact elements.**  An element of a small preorder is `κ`-compact in the nerve exactly when
it lies under a member of every `κ`-directed set under whose least upper bound it lies. -/
theorem isCardinalCompact_nerve_iff [Small.{w} P] {x : P} :
    SSet.IsCardinalCompact.{w} κ (X := nerve P) (nerveEquiv.symm x) ↔
      ∀ (S : Set P) (b : P), IsCardinalFiltered S κ → IsLUB S b → x ≤ b → ∃ s ∈ S, x ≤ s := by
  have hκ : ℵ₀ ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  constructor
  · intro hx S b hS hb hxb
    obtain ⟨c, hc, hcb⟩ := exists_isColimitCocone_inclusionDiagram hb
    obtain ⟨k, hk⟩ := FoundationalLemmas.TensorPresentable.exists_le_app_of_compact hκ hx
      (fun n => small_nerve_obj S n) (isCardinalFiltered_nerve_set hS) hc (by
        rwa [hcb, Equiv.apply_symm_apply])
    exact ⟨_, (nerveEquiv k).2, hk⟩
  · intro hx K _ p c hK hc
    obtain ⟨a, α, ha, hα, -⟩ := InfinityCat.exists_legs_of_cocone (coconeCylinder c)
      (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
    refine CommaNerveCat.isWeakEquivalence_fst x (coconeHomotopy c) ?_
      (fun S _ s => hK.exists_homotopy_const hκ S s) p ?_ α (fun k => ?_) (fun g => ?_)
      fun k g g' _ => ⟨k, Edge.id k, congrArg (· ≫ _) (Subsingleton.elim g g')⟩
    · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
      exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (by simp))).trans ((ι₁_coconeCylinder c).trans (congrArg const ha))
    · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
      exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (by simp))).trans (ι₀_coconeCylinder c)
    · rw [coconeHomotopy_eq_braiding_coconeCylinder]
      exact hα k
    · obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hx _ _ (isCardinalFiltered_range hK p)
        ((isColimitCocone_nerve_iff_isLUB p c).1 hc)
        ((leOfHom g).trans_eq ((congrArg nerveEquiv ha).trans (Equiv.apply_symm_apply _ _)).symm)
      exact ⟨k, homOfLE hk, Subsingleton.elim _ _⟩

/-- The map of nerves of a monotone map that reflects the order is fully faithful, and no other. -/
theorem isFullyFaithful_nerveMap_iff_reflects (f : P →o Q) :
    SSet.Quasicategory.IsFullyFaithful (nerveMap f.monotone.functor) ↔
      ∀ a b, f a ≤ f b → a ≤ b := by
  constructor
  · intro h a b hab
    obtain ⟨g, -, -⟩ := h (nerveEquiv.symm a) (nerveEquiv.symm b)
    have hT : IsTerminal (homSpace (nerve Q) (nerveEquiv.symm (f a)) (nerveEquiv.symm (f b))) :=
      isTerminalHomSpaceNerveOfLE hab
    exact le_of_hom_homSpace_nerve (hT.from Δ[0] ≫ g)
  · intro hf x y
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
    by_cases h : a ≤ b
    · have hT := isTerminalHomSpaceNerveOfLE h
      have hT' : IsTerminal (homSpace (nerve Q) (nerveEquiv.symm (f a)) (nerveEquiv.symm (f b))) :=
        isTerminalHomSpaceNerveOfLE (f.monotone h)
      exact ⟨hT.from _, ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (hT.hom_ext _ _))⟩,
        ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (hT'.hom_ext _ _))⟩⟩
    · have hY : IsEmpty ((homSpace (nerve Q) (nerveEquiv.symm (f a))
          (nerveEquiv.symm (f b))) _⦋0⦌) :=
        ⟨fun v => h (hf _ _ (le_of_hom_homSpace_nerve (yonedaEquiv.symm v)))⟩
      have hX : IsEmpty ((homSpace (nerve P) (nerveEquiv.symm a) (nerveEquiv.symm b)) _⦋0⦌) :=
        ⟨fun v => h (le_of_hom_homSpace_nerve (yonedaEquiv.symm v))⟩
      exact ⟨fromOfIsEmptyVertices hY _,
        ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (hom_ext_of_isEmpty_vertices hX _ _))⟩,
        ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (hom_ext_of_isEmpty_vertices hY _ _))⟩⟩

/-- In a linear order an element with fewer than `κ` smaller ones is `κ`-compact. -/
theorem exists_le_of_hasCardinalLT_Iio {P : Type u} [LinearOrder P] {a b : P} {S : Set P}
    (ha : HasCardinalLT (Set.Iio a) κ) (hS : IsCardinalFiltered S κ) (hb : IsLUB S b)
    (hab : a ≤ b) : ∃ s ∈ S, a ≤ s := by
  by_contra! h
  obtain ⟨s, hs, H⟩ := isCardinalFiltered_set_iff.1 hS S le_rfl
    (ha.of_injective _ (Set.inclusion_injective h))
  exact absurd (hab.trans (hb.2 H)) (h s hs).not_ge

/-- An ordinal below `κ` has fewer than `κ` smaller ones. -/
theorem hasCardinalLT_Iio_ord {κ : Cardinal.{w}} (a : κ.ord.ToType) :
    HasCardinalLT (Set.Iio a) κ :=
  (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (by simpa using Cardinal.mk_Iio_lt a (by simp))

/-- An ordinal below `κ` has fewer than `κ` smaller ones among the ordinals up to `κ`. -/
theorem hasCardinalLT_Iio_coe_ord {κ : Cardinal.{w}} (a : κ.ord.ToType) :
    HasCardinalLT (Set.Iio (a : WithTop κ.ord.ToType)) κ := by
  refine (hasCardinalLT_Iio_ord a).of_surjective
    (fun x => ⟨(x.1 : WithTop κ.ord.ToType), WithTop.coe_lt_coe.2 x.2⟩) ?_
  rintro ⟨x, hx⟩
  lift x to κ.ord.ToType using ne_top_of_lt hx
  exact ⟨⟨x, WithTop.coe_lt_coe.1 hx⟩, rfl⟩

/-- Every set in a well-order with a greatest element has a least upper bound. -/
theorem exists_isLUB_of_wellFoundedLT {P : Type u} [LinearOrder P] [WellFoundedLT P] [OrderTop P]
    (S : Set P) : ∃ b, IsLUB S b :=
  ⟨wellFounded_lt.min (upperBounds S) ⟨⊤, fun _ _ => le_top⟩, WellFounded.min_mem _ _ _,
    fun _ hb => not_lt.1 (WellFounded.not_lt_min _ _ hb)⟩

/-- The ordinals below `κ` form a `κ`-directed set. -/
theorem isCardinalFiltered_univ_ord {κ : Cardinal.{w}} [Fact κ.IsRegular] :
    IsCardinalFiltered (Set.univ : Set κ.ord.ToType) κ :=
  isCardinalFiltered_set_iff.2 fun _ _ hT => ⟨_, trivial, fun t ht =>
    leOfHom (IsCardinalFiltered.toMax (fun t => t.1) hT ⟨t, ht⟩)⟩

/-- The natural numbers form an `ℵ₀`-directed set. -/
theorem isCardinalFiltered_univ_nat [Fact (ℵ₀ : Cardinal.{w}).IsRegular] :
    IsCardinalFiltered (Set.univ : Set ℕ) (ℵ₀ : Cardinal.{w}) :=
  isCardinalFiltered_set_iff.2 fun T _ hT => by
    have : Finite T := (hasCardinalLT_aleph0_iff _).1 hT
    obtain ⟨b, hb⟩ := T.toFinite.bddAbove
    exact ⟨b, trivial, fun t ht => hb ht⟩

/-- A countable set has fewer than `ℵ₁` elements. -/
theorem hasCardinalLT_aleph_one (S : Type u) [Countable S] :
    HasCardinalLT S (ℵ₁ : Cardinal.{w}) := by
  refine (Cardinal.lift_le.2 (Cardinal.mk_le_aleph0 (α := S))).trans_lt ?_
  rw [Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{u, w}]
  exact Cardinal.lift_lt.2 Cardinal.aleph0_lt_aleph_one

end SatakeTheory
