import Canon.Lemmas.SatakeTheory.Existence.DiscreteFamily
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableFibres

/-!
# Discrete mapping spaces in families of stable infinity-categories

Let the fibres of a coCartesian fibration over the nerve of a category be stable.  If there are no
morphisms in the fibres from the transports of an object to negative shifts of another one, the
mapping space from the first to the second is discrete.

## Main definitions and results

* `SatakeTheory.StableHomotopy.mk`: the class of an object, with `nonempty_iso_negShift`.
* `SatakeTheory.exists_filler_mapSpace_of_negShift`: discrete mapping spaces from the fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

namespace StableHomotopy

variable {C : SSet.{u}} (hC : IsStableCategory C)

/-- The class of an object. -/
def mk (x : C _⦋0⦌) : StableHomotopy hC :=
  hoObj x

variable {hC} in
theorem mk_surjective : Function.Surjective (mk hC) :=
  HomotopyCategory.mk_surjective

/-- A loop is the inverse shift. -/
theorem nonempty_iso_negShift {w y : C _⦋0⦌} (h : InfinityCat.IsSuspension C w y) :
    Nonempty (mk hC w ≅ (mk hC y)⟦(-1 : ℤ)⟧) := by
  let := suspensionHasShift hC
  obtain ⟨i⟩ := nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) h
  let i' : (mk hC w)⟦(1 : ℤ)⟧ ≅ mk hC y := i
  exact ⟨(shiftShiftNeg (mk hC w) (1 : ℤ)).symm ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso i'⟩

end StableHomotopy

variable {O : Type u} [Category.{0} O] {E : SSet.{u}} {q : E ⟶ nerve O}
  [InnerFibration q] (hq : IsCoCartesianFibration q)
  (hst : ∀ X : O, IsStableCategory (fibreQCat q X).obj) {X Y : O}

/-- **Discrete mapping spaces from the fibres.**  Let a class of objects of a fibre be closed under
the inverse shift, without morphisms from the transports of an object to inverse shifts of its
members.  Then the mapping spaces from this object to the members are discrete. -/
theorem exists_filler_mapSpace_of_negShift {a : StableHomotopy (hst X)}
    {𝒩 : ObjectProperty (StableHomotopy (hst Y))} (hs : ∀ N, 𝒩 N → 𝒩 (N⟦(-1 : ℤ)⟧))
    (h : ∀ (f : X ⟶ Y) N, 𝒩 N → ∀ φ : (fibreTransport hq hst f).obj a ⟶ N⟦(-1 : ℤ)⟧, φ = 0)
    {b : StableHomotopy (hst Y)} (hb : 𝒩.isoClosure b) {x y : E _⦋0⦌}
    (hx : HomotopyCategory.mk x = (fibreHo q X).obj a)
    (hy : HomotopyCategory.mk y = (fibreHo q Y).obj b) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{u}) ⟶ E.mapSpace x y) :
    ∃ σ : Δ[n + 2] ⟶ E.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β := by
  have hC := hst Y
  obtain ⟨x', rfl⟩ := StableHomotopy.mk_surjective a
  obtain ⟨y', rfl⟩ := StableHomotopy.mk_surjective b
  obtain rfl : x = x'.1 := congrArg (fun z => z.as.as) hx
  obtain rfl : y = y'.1 := congrArg (fun z => z.as.as) hy
  refine exists_filler_mapSpace_of_fibre hq (s := nerveEquiv.symm Y) y' (fun m => ?_) n β
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (Edge.mk (x₀ := nerveEquiv.symm X)
    (x₁ := nerveEquiv.symm Y) m.edge (m.src_eq.trans ((vertex_mem_fibre_iff q _ x'.1).1 x'.2))
      m.tgt_eq)
  let t := chosenTransport hq f
  refine ⟨t.functor.hom.app _ x', MapEdge.component t.homotopy t.ι₀_homotopy t.ι₁_homotopy x', ?_,
    t.isCoCartesian.2 x', fun n β => ?_⟩
  · refine Eq.trans ?_ (congrArg Edge.edge hf : (nerve.edgeMk f).edge = m.edge)
    change q.app _ (SSet.yonedaEquiv (lift (SSet.const x') (𝟙 Δ[1]) ≫ t.homotopy)) = _
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      ((congrArg (lift (SSet.const x') (𝟙 Δ[1]) ≫ ·) t.isCoCartesian.1).trans
        ((lift_snd_assoc _ _ _).trans (Category.id_comp _))))).trans (Equiv.apply_symm_apply _ _)
  · obtain ⟨N, hN, ⟨i⟩⟩ := hb
    obtain ⟨w, hw⟩ := exists_isSuspension_to hC y'
    obtain ⟨j⟩ := StableHomotopy.nonempty_iso_negShift hC hw
    refine LanglandsTheory.exists_filler_mapSpace_of_loop hC hw (fun m => arrowsFill_of_orthogonal
      (N := {y | ∃ N, 𝒩 N ∧ Nonempty (.mk hC y ≅ N⟦(-1 : ℤ)⟧)}) hC ?_
      (exists_isSuspension_to hC) ?_ ⟨N, hN, ⟨j ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso i⟩⟩ m) n β
    · rintro y ⟨N, hN, ⟨i⟩⟩ w hw
      obtain ⟨j⟩ := StableHomotopy.nonempty_iso_negShift hC hw
      exact ⟨_, hs N hN, ⟨j ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso i⟩⟩
    · rintro y ⟨N, hN, ⟨i⟩⟩
      exact ⟨fun a b => (cancel_mono i.hom).1
        ((h f N hN (a ≫ i.hom)).trans (h f N hN (b ≫ i.hom)).symm)⟩

end SatakeTheory

end
