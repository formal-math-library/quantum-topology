/-
Functors that carry the generating Habiro Hopf algebra to the generating BP Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.QuotientImage
import Canon.Lemmas.FurtherTheory.HabiroHopf.Equivalence
import Canon.Lemmas.StatementNotions.HabiroHopf.CarriesToBP
import Canon.Lemmas.StatementNotions.HabiroHopf.Pairs

/-!
# The functor that carries the generating Habiro Hopf algebra to the generating BP Hopf algebra

The notion `HabiroHopfObj.IsMappedToBP` is an equation of squares, in which the pairing follows from
the copairing.  It determines the functor up to a monoidal isomorphism.

## Main results

* `StatementNotions.HabiroHopfObj.isMappedToBP_iff`: the notion in terms of squares.
* `StatementNotions.HabiroHopfObj.isMappedToBP_iff_toBP`: the notion in terms of BP Hopf algebras.
* `StatementNotions.HabiroHopfObj.IsMappedToBP.isFactorizable`: the image is factorizable and
  anomaly-free.
* `StatementNotions.HabiroHopfObj.IsMappedToBP.exists_iso`, `isEquivalence`: uniqueness of the functor,
  which is an equivalence.
* `StatementNotions.HabiroHopfObj.IsMappedToBP.exists_pairs`: the composite with a functor to the
  pairs over a group.
* `StatementNotions.isEmpty_gen_iso_unit`: the generator is not the unit object.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory BPHopfObj.Transfer
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

/-- The functor that is constant at the unit object is braided. -/
@[implicit_reducible]
def braidedConst (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (D : Type u') [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] :
    ((Functor.const C).obj (𝟙_ D)).Braided :=
  letI : ((Functor.const C).obj (𝟙_ D)).Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ D)
      associativity := by intros; simp; monoidal
      left_unitality := by intros; simp
      right_unitality := by intros; simp; monoidal }
  { braided := fun _ _ => (Category.comp_id _).trans
      ((braiding_leftUnitor _).trans unitors_equal.symm).symm }

/-- The images of the generating BP Hopf algebra in the quotient are factorizable and
anomaly-free. -/
theorem isFactorizable_of_isMappedTo {K : BPHopfObj FreeFactorizableBPHopfCat.gen}
    (hK : FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K) :
    K.IsFactorizable ∧ K.IsAnomalyFree := by
  obtain ⟨L, hf, hn, hL⟩ := FreeFactorizableBPHopfCat.exists_factorizable_bpHopfObj
  obtain ⟨_, h₁⟩ := (isMappedTo_iff _).1 hK
  obtain ⟨_, h₂⟩ := (isMappedTo_iff _).1 hL
  exact ⟨h₁.isFactorizable_iff.2 (h₂.isFactorizable_iff.1 hf),
    h₁.isAnomalyFree_iff.2 (h₂.isAnomalyFree_iff.1 hn)⟩

namespace HabiroHopfObj

variable {Γ Γ' : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat} [Γ.Braided] [Γ'.Braided]
  {A A' : HabiroHopfObj FreeHabiroHopfCat.gen} {K L : BPHopfObj FreeFactorizableBPHopfCat.gen}

/-- The notion in terms of squares. -/
theorem isMappedToBP_iff : A.IsMappedToBP Γ K ↔ A = FreeHabiroHopfCat.habiroHopfObj ∧
    FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K ∧
      ∃ e, CarriesToBP Γ e A K :=
  letI := A.hopf
  letI := K.hopf
  and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ =>
    ⟨fun ⟨_, h₁, h₂, h₃, h₄, h₅, h₆, _, _, _, h₇, h₈⟩ =>
      ⟨⟨sq_tensorIso'_iff.2 h₁, sq_unitIso_iff.2 h₂, h₃, h₄, h₅⟩, sq_unitIso_iff.2 h₆,
        sq_unitIso_iff.2 h₇, sq_unitIso_iff.2 h₈⟩,
    fun h =>
      have ⟨p, hp, hp', k⟩ := h.exists_pairing
      ⟨p, sq_tensorIso'_iff.1 h.hopf.mul, sq_unitIso_iff.1 h.hopf.one, h.hopf.comul, h.hopf.counit,
        h.hopf.antipode, sq_unitIso_iff.1 h.copairing, hp, hp', sq_tensorIso'_iff.1 k,
        sq_unitIso_iff.1 h.ribbon, sq_unitIso_iff.1 h.ribbonInv⟩⟩

/-- The generating BP Hopf algebra of the quotient is factorizable and anomaly-free. -/
theorem IsMappedToBP.isFactorizable (h : A.IsMappedToBP Γ K) :
    K.IsFactorizable ∧ K.IsAnomalyFree :=
  isFactorizable_of_isMappedTo h.2.1

/-- The notion in terms of the BP Hopf algebra of the generating Habiro Hopf algebra. -/
theorem isMappedToBP_iff_toBP : FreeHabiroHopfCat.habiroHopfObj.IsMappedToBP Γ K ↔
    FreeHabiroHopfCat.habiroHopfObj.toBP.IsMappedTo Γ K ∧
      FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K := by
  let := FreeHabiroHopfCat.habiroHopfObj.hopf
  let := K.hopf
  refine isMappedToBP_iff.trans ⟨fun ⟨_, hK, e, k⟩ => ?_, fun ⟨h, hK⟩ => ⟨rfl, hK, ?_⟩⟩
  · obtain ⟨hf, hn⟩ := isFactorizable_of_isMappedTo hK
    exact ⟨(isMappedTo_iff _).2 ⟨e, (show CarriesHabiro Γ e _ (.ofBP K hf hn) from
      ⟨k.hopf, k.copairing, k.ribbon⟩).toBP.of_toBP_ofBP hf hn⟩, hK⟩
  · obtain ⟨e, k⟩ := (isMappedTo_iff _).1 h
    refine ⟨e, k.hopf, k.copairing, ?_, ?_⟩
    · exact one_comp_mulL FreeHabiroHopfCat.habiroHopfObj.ribbon ▸
        Sq.comp Γ k.hopf.one (Sq.symm Γ k.ribbon)
    · exact one_comp_mulL FreeHabiroHopfCat.habiroHopfObj.ribbonInv ▸
        Sq.comp Γ k.hopf.one k.ribbon

/-- **Uniqueness.**  Two functors that carry the generating Habiro Hopf algebra to the generating BP
Hopf algebra are monoidally isomorphic. -/
theorem IsMappedToBP.exists_iso (h : A.IsMappedToBP Γ K) (h' : A'.IsMappedToBP Γ' L) :
    ∃ φ : Γ ≅ Γ', NatTrans.IsMonoidal φ.hom := by
  obtain ⟨hf, hn⟩ := h'.isFactorizable
  obtain ⟨rfl, hK, _, k⟩ := isMappedToBP_iff.1 h
  obtain ⟨rfl, hL, _, l⟩ := isMappedToBP_iff.1 h'
  obtain ⟨_, h₁⟩ := (isMappedTo_iff _).1 hK
  obtain ⟨_, h₂⟩ := (isMappedTo_iff _).1 hL
  replace k := k.change h₁ h₂
  obtain ⟨φ, _⟩ := (show CarriesHabiro Γ _ _ (.ofBP L hf hn) from
    ⟨k.hopf, k.copairing, k.ribbon⟩).exists_iso
  obtain ⟨ψ, _⟩ := (show CarriesHabiro Γ' _ _ (.ofBP L hf hn) from
    ⟨l.hopf, l.copairing, l.ribbon⟩).exists_iso
  exact ⟨φ.symm ≪≫ ψ, NatTrans.IsMonoidal.comp φ.inv ψ.hom⟩

/-- The functor is an equivalence. -/
theorem IsMappedToBP.isEquivalence (h : A.IsMappedToBP Γ K) : Γ.IsEquivalence := by
  obtain ⟨Γ₀, _, h₀, _⟩ := exists_isEquivalence_isMappedToBP h.isFactorizable.1 h.isFactorizable.2
    h.2.1
  obtain ⟨φ, -⟩ := h₀.exists_iso h
  exact Functor.isEquivalence_of_iso φ

/-- Some functor carries the image on to the pairs over a group. -/
theorem IsMappedToBP.exists_pairs (h : A.IsMappedToBP Γ K) (G : Type) [Group G] :
    ∃ (Ψ : FreeFactorizableBPHopfCat ⥤ CrossedSetRel G) (_ : Ψ.Braided)
      (e : (Γ ⋙ Ψ).obj FreeHabiroHopfCat.gen ≅ CrossedSetRel.pairs G),
      CarriesToBP (Γ ⋙ Ψ) e A (CrossedSetRel.pairBP G) := by
  obtain ⟨-, hK, _, h⟩ := isMappedToBP_iff.1 h
  obtain ⟨Ψ, _, _, k⟩ := exists_carriesBP_pairs hK G
  exact ⟨Ψ, inferInstance, _, h.comp k⟩

end HabiroHopfObj

/-- The generator is not the unit object: the pairs over a group are not. -/
theorem isEmpty_gen_iso_unit :
    IsEmpty (FreeFactorizableBPHopfCat.gen ≅ 𝟙_ FreeFactorizableBPHopfCat) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨Ψ, _, hΨ⟩ := FreeFactorizableBPHopfCat.exists_isMappedTo
    (CrossedSetRel.pairBP (Equiv.Perm (Fin 3))) (CrossedSetRel.pairBP_isFactorizable _)
    (CrossedSetRel.pairBP_isAnomalyFree _)
  obtain ⟨e, -⟩ := (isMappedTo_iff _).1 hΨ
  let j : CrossedSetRel.pairs (Equiv.Perm (Fin 3)) ≅ 𝟙_ _ := e.symm ≪≫ Ψ.mapIso i ≪≫ unitIso Ψ
  have h : ∀ p q, _ := fun p q => congrArg (fun r => CrossedSetRel.Hom.rel r p q) j.hom_inv_id
  simp only [CrossedSetRel.comp_rel, CrossedSetRel.id_rel] at h
  obtain ⟨⟨⟩, h₁, -⟩ := (iff_of_eq (h (1, 1) (1, 1))).2 rfl
  obtain ⟨⟨⟩, -, h₂⟩ := (iff_of_eq (h (1, Equiv.swap 0 1) (1, Equiv.swap 0 1))).2 rfl
  exact absurd ((iff_of_eq (h _ _)).1 ⟨_, h₁, h₂⟩) (by decide)

end StatementNotions
