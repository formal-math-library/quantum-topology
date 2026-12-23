import Canon.Lemmas.FoundationalLemmas.TensorPresentable.NerveCompactness
import Canon.Lemmas.SSet.MapsToColimitNerve
import Canon.Lemmas.SSet.NerveColimitExists
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered

/-!
# The well-ordered set of order type a regular cardinal, as a filtered diagram

For a regular cardinal `κ` the well-ordered set of order type `κ` is a `κ`-filtered diagram without
an upper bound.  With a greatest element adjoined, that element is its colimit.  A `μ`-filtered
diagram in a preorder with fewer than `μ` elements has a greatest value, which is its colimit.

## Main results

* `SatakeTheory.IndCompletion.isCardinalFiltered_nerve_ord`: the well-ordered set is filtered.
* `SatakeTheory.IndCompletion.exists_isColimitCocone_coe`: its colimit is the adjoined element.
* `SatakeTheory.IndCompletion.exists_isColimitCocone_of_hasCardinalLT`,
  `SatakeTheory.IndCompletion.mapsToColimit_of_hasCardinalLT`: small preorders.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet

namespace SatakeTheory.IndCompletion

/-- The values of a `κ`-filtered diagram in a preorder with fewer than `κ` elements have a greatest
one. -/
theorem exists_greatest_value {P : Type u} [Preorder P] {κ : Cardinal.{w}}
    (hP : HasCardinalLT P κ) {K : SSet.{u}} (hK : SSet.IsCardinalFiltered κ K) (p : K ⟶ nerve P) :
    ∃ k : K _⦋0⦌, ∀ l : K _⦋0⦌, nerveEquiv (p.app _ l) ≤ nerveEquiv (p.app _ k) := by
  let S : Set P := Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)
  choose f hf using fun r : S => r.2
  obtain ⟨k, hk⟩ := FoundationalLemmas.TensorPresentable.exists_forall_app_le hK p f
    (hP.of_injective _ Subtype.val_injective)
  exact ⟨k, fun l => (hf ⟨_, l, rfl⟩).ge.trans (hk ⟨_, l, rfl⟩)⟩

/-- A preorder with fewer than `κ` elements has the colimits of all `κ`-filtered diagrams. -/
theorem exists_isColimitCocone_of_hasCardinalLT {P : Type u} [Preorder P] {κ : Cardinal.{w}}
    (hP : HasCardinalLT P κ) {K : SSet.{u}} (hK : SSet.IsCardinalFiltered κ K) (p : K ⟶ nerve P) :
    ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c := by
  obtain ⟨k, hk⟩ := exists_greatest_value hP hK p
  refine (NerveColimit.exists_isColimitCocone_iff p).2
    ⟨nerveEquiv (p.app _ k), ?_, fun b hb => hb ⟨k, rfl⟩⟩
  rintro _ ⟨l, rfl⟩
  exact hk l

/-- A monotone map out of a partial order with fewer than `κ` elements preserves the colimits of all
`κ`-filtered diagrams. -/
theorem mapsToColimit_of_hasCardinalLT {P Q : Type u} [PartialOrder P] [Preorder Q]
    {κ : Cardinal.{w}} (hP : HasCardinalLT P κ) (f : P →o Q) {K : SSet.{u}}
    (hK : SSet.IsCardinalFiltered κ K) {p : K ⟶ nerve P} {c : (coconeSpace p) _⦋0⦌}
    (hc : IsColimitCocone c) :
    MapsToColimit (nerveMap f.monotone.functor : nerve P ⟶ nerve Q) c := by
  obtain ⟨k, hk⟩ := exists_greatest_value hP hK p
  have hl := (isColimitCocone_nerve_iff_isLUB p c).1 hc
  have e : coconeApex c = p.app _ k := nerveEquiv.injective
    (le_antisymm (hl.2 (by rintro _ ⟨l, rfl⟩; exact hk l)) (hl.1 ⟨k, rfl⟩))
  rw [mapsToColimit_nerve_iff_isLUB, e]
  refine ⟨?_, fun b hb => hb ⟨k, rfl⟩⟩
  rintro _ ⟨l, rfl⟩
  exact f.monotone (hk l)

variable {κ : Cardinal.{u}} (hκ : κ.IsRegular)

/-- The well-ordered set of order type `κ` has fewer than `μ` elements for every `μ > κ`. -/
theorem hasCardinalLT_ord {κ μ : Cardinal.{u}} (h : κ < μ) : HasCardinalLT κ.ord.ToType μ := by
  rwa [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]

include hκ

/-- The well-ordered set of order type `κ` is `μ`-filtered for every cardinal `μ` up to `κ`. -/
theorem isCardinalFiltered_nerve_ord {μ : Cardinal.{u}} (hμ : μ ≤ κ) :
    SSet.IsCardinalFiltered μ (nerve κ.ord.ToType) := by
  have := Fact.mk hκ
  exact (isCardinalFiltered_nerve_iff_bddAbove μ).2 fun S hS =>
    ⟨_, fun s hs => leOfHom (CategoryTheory.IsCardinalFiltered.toMax (fun s : S => s.1)
      (hS.of_le hμ) ⟨s, hs⟩)⟩

/-- The well-ordered set of order type `κ` has no upper bound. -/
theorem exists_gt_ord (a : κ.ord.ToType) : ∃ b, a < b :=
  have := Cardinal.noMaxOrder hκ.aleph0_le
  exists_gt a

/-- The well-ordered set of order type `κ` has no upper bound but an adjoined greatest element. -/
theorem eq_top_of_coe_le {b : WithTop κ.ord.ToType}
    (hb : ∀ a : κ.ord.ToType, (a : WithTop κ.ord.ToType) ≤ b) : b = ⊤ := by
  induction b with
  | top => rfl
  | coe b =>
    obtain ⟨c, hc⟩ := exists_gt_ord hκ b
    exact absurd (WithTop.coe_le_coe.1 (hb c)) hc.not_ge

/-- The greatest element adjoined to the well-ordered set of order type `κ` is the colimit of that
set. -/
theorem exists_isColimitCocone_coe :
    ∃ c : (coconeSpace (nerveMap (WithTop.coe_mono (α := κ.ord.ToType)).functor :
        nerve κ.ord.ToType ⟶ nerve (WithTop κ.ord.ToType))) _⦋0⦌,
      coconeApex c = nerveEquiv.symm ⊤ ∧ IsColimitCocone c := by
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound
    (nerveMap (WithTop.coe_mono (α := κ.ord.ToType)).functor :
      nerve κ.ord.ToType ⟶ nerve (WithTop κ.ord.ToType)) ⊤ fun _ => le_top
  refine ⟨c, nerveEquiv.eq_symm_apply.2 hc, (isColimitCocone_nerve_iff_isLUB _ c).2 ?_⟩
  rw [hc]
  exact ⟨fun _ _ => le_top, fun b hb =>
    (eq_top_of_coe_le hκ fun a => hb ⟨nerveEquiv.symm a, rfl⟩).ge⟩

end SatakeTheory.IndCompletion
