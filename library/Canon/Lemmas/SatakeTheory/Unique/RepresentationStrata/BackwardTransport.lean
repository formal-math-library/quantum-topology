import Canon.Lemmas.InfinityCat.FinalTransport
import Canon.Lemmas.LanglandsSpectral.RK1.ArrowGrowth

/-!
# Transport along edges over which families of points lift backwards

Let `g` be a left fibration and `e` an edge of its base.  If every family of points over `e` moves
back to the start of the edge, and those over the start stay, then transport along `e` is a weak
equivalence of the fibres: the backward lift of its mapping cylinder is an inverse with the two
homotopies.

## Main definitions and results

* `SatakeTheory.LiftsBack`: the condition on an edge.
* `SatakeTheory.LiftsBack.isWeakEquivalence_fibre`: transport is a weak equivalence of fibres.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

open ArrowRetraction (minMap)
open LanglandsSpectral (lift_minMap_zero lift_one_minMap)

variable {K M S P₀ P₁ F₀ F₁ : SSet.{u}} {g : M ⟶ S}

/-- Families of points over an edge *lift back* when they move to the start of the edge, and stay
where they already are over the start. -/
def LiftsBack (g : M ⟶ S) (e : Δ[1] ⟶ S) : Prop :=
  ∀ ⦃C : SSet.{u}⦄ (m : C ⟶ Δ[1]) (w : C ⟶ M) (A : C.Subcomplex), w ≫ g = m ≫ e →
    A.ι ≫ m = SSet.const (stdSimplex.obj₀Equiv.symm 0) →
      ∃ l : C ⊗ Δ[1] ⟶ M, l ≫ g = m ▷ Δ[1] ≫ minMap ≫ e ∧ ι₁ ≫ l = w ∧
        A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w

/-- A constant map to the interval times the interval pairs the constant with the other part. -/
theorem const_whiskerRight_interval (F : SSet.{u}) (i : Fin 2) :
    (SSet.const (stdSimplex.obj₀Equiv.symm i) : F ⟶ Δ[1]) ▷ Δ[1] =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (snd F Δ[1]) := by
  ext : 1
  · rw [whiskerRight_fst, lift_fst, SSet.comp_const]
  · rw [whiskerRight_snd, lift_snd]

/-- **Transport along an edge over which families lift back** is a weak equivalence. -/
theorem LiftsBack.isWeakEquivalence (hg : leftFibrations g) {e : Δ[1] ⟶ S} (he : LiftsBack g e)
    {a₀ : F₀ ⟶ M} {t₀ : F₀ ⟶ Δ[0]} {a₁ : F₁ ⟶ M} {t₁ : F₁ ⟶ Δ[0]}
    (h₀ : IsPullback a₀ t₀ g (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ e))
    (h₁ : IsPullback a₁ t₁ g (SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ e))
    {J : F₀ ⊗ Δ[1] ⟶ M} (hJ₀ : ι₀ ≫ J = a₀) (hJ : J ≫ g = snd _ _ ≫ e) {c : F₀ ⟶ F₁}
    (hc : c ≫ a₁ = ι₁ ≫ J) : HigherCat.IsWeakEquivalence c := by
  -- the mapping cylinder of the transport
  let C : SSet.{u} := pushout (ι₁ : F₀ ⟶ F₀ ⊗ Δ[1]) c
  let i : F₀ ⊗ Δ[1] ⟶ C := pushout.inl _ _
  let j : F₁ ⟶ C := pushout.inr _ _
  let m : C ⟶ Δ[1] := pushout.desc (snd _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    ((ι₁_snd _).trans (SSet.comp_const _ _).symm)
  let w : C ⟶ M := pushout.desc J a₁ hc.symm
  have him : i ≫ m = snd _ _ := pushout.inl_desc _ _ _
  have hjm : j ≫ m = SSet.const (stdSimplex.obj₀Equiv.symm 1) := pushout.inr_desc _ _ _
  have hiw : i ≫ w = J := pushout.inl_desc _ _ _
  have hjw : j ≫ w = a₁ := pushout.inr_desc _ _ _
  have hij : ι₁ ≫ i = c ≫ j := pushout.condition
  have hw : w ≫ g = m ≫ e := by
    refine pushout.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hiw).trans (hJ.trans
        ((congrArg (· ≫ e) him.symm).trans (Category.assoc _ _ _))))
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hjw).trans (h₁.w.trans
        (Eq.trans ?_ ((congrArg (· ≫ e) hjm.symm).trans (Category.assoc _ _ _)))))
      rw [← Category.assoc, SSet.comp_const]
  let A : C.Subcomplex := Subcomplex.range (ι₀ ≫ i)
  obtain ⟨l, hl, hl₁, hlA⟩ := he m w A hw (by
    refine (cancel_epi (Subcomplex.toRange (ι₀ ≫ i))).1 ?_
    rw [Subcomplex.toRange_ι_assoc, Category.assoc, him, ι₀_snd, SSet.comp_const])
  -- its lift on the target gives the inverse
  let L : F₁ ⊗ Δ[1] ⟶ M := j ▷ Δ[1] ≫ l
  have hL : L ≫ g = snd _ _ ≫ e := by
    rw [Category.assoc, hl, ← comp_whiskerRight_assoc, hjm, const_whiskerRight_interval,
      reassoc_of% lift_one_minMap]
  have hL₁ : ι₁ ≫ L = a₁ := by rw [ι₁_comp_assoc, hl₁, hjw]
  let s : F₁ ⟶ F₀ := h₀.lift (ι₀ ≫ L) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, hL, ι₀_snd_assoc, ← Category.assoc _ _ e, SSet.comp_const])
  have hs : s ≫ a₀ = ι₀ ≫ L := h₀.lift_fst _ _ _
  refine HigherCat.isWeakEquivalence_of_homotopyInverse c s ?_ ?_
  · have hR : i ≫ ι₀ ≫ l ≫ g = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ e := by
      rw [hl, ι₀_comp_assoc, reassoc_of% show ι₀ ≫ minMap = _ from lift_minMap_zero (𝟙 Δ[1]),
        ← Category.assoc, ← Category.assoc, SSet.comp_const]
    refine (HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyOfCylinder
      (h₀.lift (i ≫ ι₀ ≫ l) (stdSimplex.isTerminalObj₀.from _) (by
        rw [Category.assoc, Category.assoc, hR, ← Category.assoc _ _ e, SSet.comp_const]))
      ?_ ?_)).symm
    · refine h₀.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, h₀.lift_fst, Category.id_comp, ← hJ₀, ← hiw,
        ← Category.assoc ι₀ i, ← Subcomplex.toRange_ι (ι₀ ≫ i), Category.assoc,
        ← ι₀_comp_assoc A.ι l, hlA, ι₀_fst_assoc]
      exact (Subcomplex.toRange_ι_assoc _ w).trans (Category.assoc _ _ _)
    · refine h₀.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, h₀.lift_fst, Category.assoc, hs, ι₀_comp_assoc, ← Category.assoc ι₁ i,
        hij, Category.assoc]
  · have : Mono (ι₀ : F₁ ⟶ F₁ ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₀_fst _)
    obtain ⟨G, G₀, G₁, hG, -⟩ := hg.exists_homotopy_of_leftAnodyne ι₀ (leftAnodyne_ι₀ F₁)
      (s ▷ Δ[1] ≫ J) L (by rw [ι₀_comp_assoc, hJ₀, hs])
      (by rw [Category.assoc, hJ, whiskerRight_snd_assoc, hL])
    refine HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyOfCylinder
      (h₁.lift (ι₁ ▷ Δ[1] ≫ G) (stdSimplex.isTerminalObj₀.from _) (by
        rw [Category.assoc, hG, whiskerRight_fst_assoc, Category.assoc, hJ, whiskerRight_snd_assoc,
          ι₁_snd_assoc, ← Category.assoc, ← Category.assoc, SSet.comp_const, SSet.comp_const]))
      ?_ ?_)
    · refine h₁.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, h₁.lift_fst, ι₀_comp_assoc, G₀, ι₁_comp_assoc, Category.assoc, hc]
    · refine h₁.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, h₁.lift_fst, ι₁_comp_assoc, G₁, hL₁, Category.id_comp]

/-- **Transport in a family over whose edges points lift back** is a weak equivalence of fibres. -/
theorem LiftsBack.isWeakEquivalence_fibre (hg : leftFibrations g) {t : K ⊗ Δ[1] ⟶ S}
    {m₀ : P₀ ⟶ M} {d₀ : P₀ ⟶ K} (h₀ : IsPullback m₀ d₀ g (ι₀ ≫ t)) {m₁ : P₁ ⟶ M} {d₁ : P₁ ⟶ K}
    (h₁ : IsPullback m₁ d₁ g (ι₁ ≫ t)) {J : P₀ ⊗ Δ[1] ⟶ M} (hJ₀ : ι₀ ≫ J = m₀)
    (hJ : J ≫ g = d₀ ▷ Δ[1] ≫ t) {c : P₀ ⟶ P₁} (hc : c ≫ m₁ = ι₁ ≫ J) (hcd : c ≫ d₁ = d₀)
    {y : K _⦋0⦌} (hy : LiftsBack g (lift (SSet.const y) (𝟙 _) ≫ t)) :
    HigherCat.IsWeakEquivalence
      (pullback.map d₀ (SSet.const (X := Δ[0]) y) d₁ (SSet.const y) c (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hcd.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ K := SSet.const y
  have hv (i : Fin 2) : SSet.const (stdSimplex.obj₀Equiv.symm i) ≫
      lift (SSet.const y) (𝟙 Δ[1]) = v ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    rw [comp_lift, comp_lift, SSet.comp_const, SSet.comp_const, Category.comp_id, Category.comp_id]
  have q₀ := (IsPullback.of_hasPullback d₀ v).paste_horiz h₀
  have q₁ := (IsPullback.of_hasPullback d₁ v).paste_horiz h₁
  rw [← Category.assoc, show v ≫ ι₀ = _ from (hv 0).symm, Category.assoc] at q₀
  rw [← Category.assoc, show v ≫ ι₁ = _ from (hv 1).symm, Category.assoc] at q₁
  refine hy.isWeakEquivalence hg q₀ q₁ (J := pullback.fst d₀ v ▷ Δ[1] ≫ J)
    (by rw [ι₀_comp_assoc, hJ₀]) ?_
    (by rw [pullback.lift_fst_assoc, Category.assoc, hc, ι₁_comp_assoc])
  rw [Category.assoc, hJ, ← comp_whiskerRight_assoc, pullback.condition, ← Category.assoc]
  congr 1

end SatakeTheory

end
