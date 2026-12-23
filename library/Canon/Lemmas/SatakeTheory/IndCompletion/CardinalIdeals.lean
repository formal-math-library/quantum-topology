import Canon.Lemmas.SatakeTheory.IndCompletion.PreorderCompact
import Canon.SatakeTheory.CardinalIndCompletion
import Mathlib.Order.UpperLower.Principal

/-!
# The completion of a preorder by ideals

For a regular cardinal `κ`, a `κ`-ideal of a preorder is a `κ`-directed lower set.  A monotone map
of small partial orders exhibits the completion under `κ`-filtered colimits exactly when it is, up
to an isomorphism, the embedding of the principal ideals in the poset of all `κ`-ideals.

## Main results

* `SatakeTheory.isCardinalIndCompletion_nerveMap_iff`: the conditions in terms of least upper bounds.
* `SatakeTheory.isCardinalIndCompletion_nerveMap_iff_ideals`: the completion is the poset of ideals.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite
open scoped Cardinal

namespace SatakeTheory

variable {P Q : Type u} [Preorder P] [Preorder Q] {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- **The completion of a preorder.**  A monotone map of small preorders exhibits the completion
under `κ`-filtered colimits exactly when `κ`-directed sets have least upper bounds in its target,
it reflects the order, its values are `κ`-compact, and every element is the least upper bound of
the values under it, which form a `κ`-directed set. -/
theorem isCardinalIndCompletion_nerveMap_iff [Small.{w} P] [Small.{w} Q] (f : P →o Q) :
    IsCardinalIndCompletion κ (nerveMap f.monotone.functor) ↔
      (∀ S : Set Q, IsCardinalFiltered S κ → ∃ b, IsLUB S b) ∧
        (∀ a b, f a ≤ f b → a ≤ b) ∧
        (∀ (a : P) (S : Set Q) (b : Q), IsCardinalFiltered S κ → IsLUB S b → f a ≤ b →
          ∃ s ∈ S, f a ≤ s) ∧
        ∀ q : Q, IsCardinalFiltered {a | f a ≤ q} κ ∧ IsLUB (f '' {a | f a ≤ q}) q := by
  have hcp : (∀ a : (nerve P) _⦋0⦌, SSet.IsCardinalCompact.{w} κ
        ((nerveMap f.monotone.functor).app _ a)) ↔
      ∀ (a : P) (S : Set Q) (b : Q), IsCardinalFiltered S κ → IsLUB S b → f a ≤ b →
        ∃ s ∈ S, f a ≤ s := by
    refine ⟨fun h a => ?_, fun h x => ?_⟩
    · exact (isCardinalCompact_nerve_iff (x := f a)).1 (h (nerveEquiv.symm a))
    · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
      exact (isCardinalCompact_nerve_iff (x := f a)).2 (h a)
  constructor
  · rintro ⟨_, _, hcol, hff, hcpt, hgen⟩
    have hff' := (isFullyFaithful_nerveMap_iff_reflects f).1 hff
    have hcpt' := hcp.1 hcpt
    refine ⟨hasCardinalFilteredColimits_nerve_iff_isLUB.1 hcol, hff', hcpt', fun q => ?_⟩
    · refine hgen (fun x => IsCardinalFiltered {a | f a ≤ nerveEquiv x} κ ∧
        IsLUB (f '' {a | f a ≤ nerveEquiv x}) (nerveEquiv x))
        (Set.forall_mem_range.2 fun a => ⟨?_, ?_⟩)
        (fun K hK p c hfil hc hp => ?_) (nerveEquiv.symm q)
      · refine isCardinalFiltered_set_iff.2 fun T hT _ => ⟨nerveEquiv a, le_rfl, fun t ht => ?_⟩
        exact hff' _ _ (hT ht)
      · exact ⟨by rintro _ ⟨b, hb, rfl⟩; exact hb, fun b hb => hb ⟨_, le_rfl, rfl⟩⟩
      · have hlub := (isColimitCocone_nerve_iff_isLUB p c).1 hc
        refine ⟨isCardinalFiltered_set_iff.2 fun T hT hTκ => ?_, ?_, fun b hb => hlub.2 ?_⟩
        · have hk (t : T) : ∃ k : K _⦋0⦌, f t ≤ nerveEquiv (p.app (op ⦋0⦌) k) := by
            obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hcpt' t _ _ (isCardinalFiltered_range hfil p) hlub (hT t.2)
            exact ⟨k, hk⟩
          choose k hk using hk
          obtain ⟨l, hl⟩ := FoundationalLemmas.TensorPresentable.exists_forall_app_le hfil p k hTκ
          obtain ⟨s, hs, H⟩ := isCardinalFiltered_set_iff.1 (hp l).1 T
            (fun t ht => (hk ⟨t, ht⟩).trans (hl ⟨t, ht⟩)) hTκ
          exact ⟨s, le_trans hs (hlub.1 ⟨l, rfl⟩), H⟩
        · rintro _ ⟨b, hb, rfl⟩
          exact hb
        · rintro _ ⟨k, rfl⟩
          refine (hp k).2.2 ?_
          rintro _ ⟨a, ha, rfl⟩
          exact hb ⟨a, le_trans ha (hlub.1 ⟨k, rfl⟩), rfl⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨inferInstance, inferInstance, hasCardinalFilteredColimits_nerve_iff_isLUB.2 h₁,
      (isFullyFaithful_nerveMap_iff_reflects f).2 h₂, hcp.2 h₃, fun C hC hcl x => ?_⟩
    · obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective x
      let p := inclusionDiagram {a | f a ≤ q} ≫ nerveMap f.monotone.functor
      have hp : (Set.range fun k : (nerve {a | f a ≤ q}) _⦋0⦌ => nerveEquiv (p.app _ k)) =
          f '' {a | f a ≤ q} :=
        Set.ext fun _ => ⟨fun ⟨k, hk⟩ => ⟨_, (nerveEquiv k).2, hk⟩,
          fun ⟨a, ha, hq⟩ => ⟨nerveEquiv.symm ⟨a, ha⟩, hq⟩⟩
      obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p q fun k =>
        (h₄ q).2.1 (hp ▸ ⟨k, rfl⟩)
      have hcol : SSet.IsColimitCocone c :=
        (isColimitCocone_nerve_iff_isLUB p c).2 (by rw [hc, hp]; exact (h₄ q).2)
      rw [← nerveEquiv.eq_symm_apply.2 hc]
      exact hcl _ (small_nerve_obj _) p c (isCardinalFiltered_nerve_set (h₄ q).1) hcol
        fun k => hC _ ⟨_, rfl⟩

/-- **The completion of a partial order is its poset of ideals.**  A monotone map `f` of small
partial orders exhibits the completion under `κ`-filtered colimits exactly when its target is
isomorphic to the poset of `κ`-ideals of its source, `f a` going to the principal ideal of `a`. -/
theorem isCardinalIndCompletion_nerveMap_iff_ideals {P Q : Type u} [Preorder P] [PartialOrder Q]
    [Small.{w} P] [Small.{w} Q] (f : P →o Q) :
    IsCardinalIndCompletion κ (nerveMap f.monotone.functor) ↔
      ∃ e : Q ≃o {I : LowerSet P // IsCardinalFiltered I κ}, ∀ a, (e (f a)).1 = LowerSet.Iic a := by
  rw [isCardinalIndCompletion_nerveMap_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    let I (q : Q) : {I : LowerSet P // IsCardinalFiltered I κ} :=
      ⟨⟨{a | f a ≤ q}, fun a b hba ha => (f.monotone hba).trans ha⟩, (h₄ q).1⟩
    have hI : ∀ q q', I q ≤ I q' ↔ q ≤ q' := fun q q' =>
      ⟨fun h => (h₄ q).2.2 (by rintro _ ⟨a, ha, rfl⟩; exact h ha), fun h a ha => le_trans ha h⟩
    refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff I hI) fun J => ?_, fun a => ?_⟩
    · obtain ⟨q, hq⟩ := h₁ (f '' J.1) (isCardinalFiltered_image f J.2)
      refine ⟨q, Subtype.ext (LowerSet.ext (Set.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩))⟩
      · obtain ⟨_, ⟨b, hb, rfl⟩, hab⟩ := h₃ a _ q (isCardinalFiltered_image f J.2) hq ha
        exact J.1.lower (h₂ _ _ hab) hb
      · exact hq.1 ⟨a, ha, rfl⟩
    · exact LowerSet.ext (Set.ext fun b => ⟨fun h => h₂ _ _ h, fun h => f.monotone h⟩)
  · rintro ⟨e, he⟩
    have hfq : ∀ a q, f a ≤ q ↔ a ∈ (e q).1 := fun a q => by
      rw [← e.le_iff_le, ← Subtype.coe_le_coe, he, LowerSet.Iic_le]
    have hset : ∀ q, {a | f a ≤ q} = ((e q).1 : Set P) := fun q => Set.ext fun a => hfq a q
    have hsup : ∀ S : Set Q, IsCardinalFiltered S κ →
        ∃ b, IsLUB S b ∧ ∀ a, f a ≤ b → ∃ s ∈ S, f a ≤ s := fun S hS => by
      have hI : IsCardinalFiltered (⨆ s : S, (e s).1 : LowerSet P) κ := by
        refine isCardinalFiltered_set_iff.2 fun T hT hκ => ?_
        have hT' (t : T) : ∃ s : S, t.1 ∈ (e s).1 := LowerSet.mem_iSup_iff.1 (hT t.2)
        choose g hg using hT'
        let m : S := IsCardinalFiltered.max g hκ
        obtain ⟨a, ha, h⟩ := isCardinalFiltered_set_iff.1 (e m).2 T (fun t ht =>
          e.monotone (leOfHom (IsCardinalFiltered.toMax g hκ ⟨t, ht⟩)) (hg ⟨t, ht⟩)) hκ
        exact ⟨a, LowerSet.mem_iSup_iff.2 ⟨m, ha⟩, h⟩
      refine ⟨e.symm ⟨_, hI⟩, ⟨fun s hs => ?_, fun b hb => ?_⟩, fun a ha => ?_⟩
      · rw [e.le_symm_apply]
        exact le_iSup (fun s : S => (e s).1) ⟨s, hs⟩
      · rw [e.symm_apply_le]
        exact (iSup_le fun s : S => e.monotone (hb s.2) : (⨆ s : S, (e s).1 : LowerSet P) ≤ (e b).1)
      · rw [hfq, e.apply_symm_apply] at ha
        obtain ⟨s, hs⟩ := LowerSet.mem_iSup_iff.1 ha
        exact ⟨s, s.2, (hfq a s).2 hs⟩
    refine ⟨fun S hS => (hsup S hS).imp fun _ h => h.1, fun a b h => ?_, fun a S b hS hb hab => ?_,
      fun q => ⟨?_, ?_⟩⟩
    · simpa [hfq, he] using h
    · obtain ⟨b', hb', h⟩ := hsup S hS
      exact h a (hab.trans (hb.2 hb'.1))
    · rw [hset]
      exact (e q).2
    · refine ⟨?_, fun b hb => ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact ha
      · rw [← e.le_iff_le]
        exact fun a ha => (hfq a b).1 (hb ⟨a, (hfq a q).2 ha, rfl⟩)

end SatakeTheory
