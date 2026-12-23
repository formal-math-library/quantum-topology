import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.DiagonalFinality
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.Stable
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.StableFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderlyingEnMonoidal

/-!
# Composite algebras stay composite along maps of finite pointed sets

In a symmetric monoidal quasicategory the map of a pointed map `⟨r⟩ → ⟨1⟩` is the tensor product of
the projections at the points it does not send to the base point, so it keeps tensor stable
colimits, and composite algebras stay composite along all maps of finite pointed sets.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

variable {n : ℕ}

/-- Pointed maps into `⟨1⟩` agree when they send the same points to the base point. -/
theorem SegalGamma.hom_ext_subsingleton {X Y : SegalGamma} [Subsingleton (Fin Y.card)]
    {f g : X ⟶ Y} (h : ∀ x, (f.toFun x).isSome ↔ (g.toFun x).isSome) : f = g := by
  refine SegalGamma.Hom.ext (funext fun x ↦ ?_)
  have := h x
  cases hf : f.toFun x <;> cases hg : g.toFun x <;> simp_all
  exact Subsingleton.elim _ _

namespace SymmetricMonoidalQuasicategory

variable (S : SymmetricMonoidalQuasicategory.{u})

open Classical in
/-- The map of `g : ⟨r⟩ → ⟨1⟩` is a tensor product of projections. -/
theorem exists_isTensor_gridDiagram_map (hn : 1 ≤ n) {r : SegalGamma}
    (g : r ⟶ SegalGamma.mk 1) :
    ∃ (a : Fin n → ℕ) (f : (Fin n → ℕ) → (((S.gridDiagram n).obj r).obj (op (one n)) ⟶
        (S.underlyingEn n).underlying)),
      (S.underlyingEn n).IsTensor a f (((S.gridDiagram n).map g).app (op (one n))) ∧
        ∀ c, (∀ l, c l < a l) →
          ∃ β, f c = ((S.gridDiagram n).map (SegalGamma.proj r.card β)).app (op (one n)) := by
  let T := {β : Fin r.card // g.toFun β ≠ none}
  let a : Fin n → ℕ := Function.update (fun _ ↦ 1) ⟨0, hn⟩ (Fintype.card T)
  let e : Cell (box a) ≃ T := Fintype.equivOfCardEq (by
    rw [Fintype.card_pi]
    simp [a, Finset.prod_update_of_mem])
  let w := ∏ i, ((one n) i).len
  let h : SegalGamma.mk (r.card * w) ⟶ SegalGamma.mk (1 * ∏ i, (box a i).len) :=
    ⟨fun x ↦ if hx : g.toFun (finProdFinEquiv.symm x).1 ≠ none then
      some (tupleEquiv (box a) (e.symm ⟨_, hx⟩)) else none⟩
  have hh : ∀ (θ : one n ⟶ box a) (p : r ⟶ SegalGamma.mk 1),
      (∀ β : Fin r.card, (p.toFun β).isSome ↔
        ∃ hβ : g.toFun β ≠ none, ∀ i, SegalGamma.Covers (θ i) 0 (e.symm ⟨β, hβ⟩ i)) →
      S.diagram.map h ≫ (S.underlyingEn n).diagram.map θ.op =
        ((S.gridDiagram n).map p).app (op (one n)) := by
    intro θ p hp
    refine (S.diagram.map_comp _ _).symm.trans (congrArg S.diagram.map ?_)
    refine @SegalGamma.hom_ext_subsingleton _ _ (Fin.subsingleton_iff_le_one.2 (card_one n).le)
      _ _ fun x ↦ ?_
    have hsome : ∀ {α β γ : Type} (o : Option α) (y : β) (f : α → β → γ),
        (o.bind fun a ↦ (some y).map (f a)).isSome = o.isSome := fun o y f ↦ by cases o <;> rfl
    show ((h.toFun x).bind (SegalGamma.smash.map
        (X := (SegalGamma.mk 1, SegalGamma.mk (∏ i, (box a i).len)))
        (Y := (SegalGamma.mk 1, SegalGamma.mk w))
        (𝟙 _, (SegalGamma.ofSimplices n).map θ.op)).toFun).isSome ↔
      ((p.toFun (finProdFinEquiv.symm x).1).bind fun a ↦
        (((SegalGamma.ofSimplices n).map (𝟙 (op (one n)))).toFun (finProdFinEquiv.symm x).2).map
          fun b ↦ finProdFinEquiv (a, b)).isSome
    rw [(SegalGamma.ofSimplices n).map_id]
    refine Iff.trans ?_ ((hp _).symm.trans (iff_of_eq (congrArg (· = true)
      (hsome _ _ fun a b ↦ finProdFinEquiv (a, b)).symm)))
    by_cases hx : g.toFun (finProdFinEquiv.symm x).1 ≠ none
    · simp only [h, dif_pos hx]
      constructor
      · intro hs
        obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.1 hs
        obtain ⟨c, rfl⟩ := (tupleEquiv (one n)).surjective γ
        refine ⟨hx, fun i ↦ ?_⟩
        have := (gridMap_eq_some_iff θ _ c).1 hγ i
        rwa [show c i = 0 from Fin.ext (Nat.lt_one_iff.1 (c i).2)] at this
      · rintro ⟨_, hi⟩
        exact Option.isSome_iff_exists.2 ⟨_, (gridMap_eq_some_iff θ _ fun _ ↦ 0).2 hi⟩
    · simp only [h, dif_neg hx]
      exact iff_of_false (fun hs ↦ by cases hs) fun h' ↦ hx h'.1
  let f : (Fin n → ℕ) → (((S.gridDiagram n).obj r).obj (op (one n)) ⟶
      (S.underlyingEn n).underlying) := fun c ↦
    if hc : ∀ i, c i < a i then
      ((S.gridDiagram n).map (SegalGamma.proj r.card (e fun i ↦ ⟨c i, hc i⟩).1)).app (op (one n))
    else ((S.gridDiagram n).map g).app (op (one n))
  refine ⟨a, f, ⟨S.diagram.map h, fun c ↦ .of_eq ?_, .of_eq ?_⟩,
    fun c hc ↦ ⟨_, dif_pos hc⟩⟩
  · have hfc : f (fun i ↦ c i) =
        ((S.gridDiagram n).map (SegalGamma.proj r.card (e c).1)).app (op (one n)) :=
      dif_pos fun i ↦ (c i).2
    refine (hh _ _ fun β ↦ ?_).trans hfc.symm
    constructor
    · intro hβ
      have hβ' : β = (e c).1 := by
        simp only [SegalGamma.proj] at hβ
        split_ifs at hβ with h'
        · exact h'
        · simp at hβ
      subst hβ'
      refine ⟨(e c).2, fun i ↦ (covers_cellMap_iff c i _ _).2 ?_⟩
      simp
    · rintro ⟨hβ, hi⟩
      have : e.symm ⟨β, hβ⟩ = c := funext fun i ↦ (covers_cellMap_iff c i _ _).1 (hi i)
      subst this
      simp [SegalGamma.proj]
  · refine hh _ _ fun β ↦ ?_
    refine ⟨fun hβ ↦ ⟨Option.ne_none_iff_isSome.2 hβ, fun i ↦ ?_⟩,
      fun ⟨hβ, _⟩ ↦ Option.ne_none_iff_isSome.1 hβ⟩
    constructor
    · exact (endsMap_apply _ _ _).trans_le (by simp)
    · refine (Fin.is_lt _).trans_eq ((endsMap_apply _ _ _).trans ?_).symm
      simp

open EnMonoidalQuasicategory in
/-- If the bar constructions of composite algebras in the underlying `E_n`-monoidal quasicategory
are tensor stable, composite algebras stay composite along maps of finite pointed sets. -/
theorem hasStableFamilies_gridDiagram (hn : 1 ≤ n)
    (hstab : ∀ {k : MultiSimplex n}
      (t : NerveSection (nerveMap (Over.forget k).op) (S.underlyingEn n).diagram),
      t.PreservesCocartesian (MultiSimplex.inert n) → IsCompositeAlgebra t →
        ∀ φ, ∃ z, (S.underlyingEn n).IsTensorStable (barMap t φ) z)
    (a : SegalGamma) : HasStableFamilies (S.gridDiagram n) a := by
  refine hasStableFamilies_of_segal (F := S.gridDiagram n) (I := fun r ↦ Fin r.card)
    (b := SegalGamma.mk 1) (fun r β ↦ SegalGamma.proj r.card β) (fun _ ↦ S.isQuasicategory _)
    (fun r ↦ S.segal_gridDiagram r.card _) (fun {r k} t halg hcell φ x hx g ↦ ?_) a
  have : SSet.Quasicategory (S.underlyingEn n).underlying := S.isQuasicategory _
  obtain ⟨a, f, hg, hf⟩ := S.exists_isTensor_gridDiagram_map hn g
  refine (IsTensorStable.tensor (isWeakEquivalence_terminalFrom_nerve_barIndex φ)
    (isWeakEquivalence_nerve_diag_barIndex φ)
    ⟨_, SSet.Homotopy.ofCylinder (barMap t φ) rfl hx, rfl⟩ hg fun c hc ↦ ?_).1
  obtain ⟨β, hβ⟩ := hf c hc
  rw [hβ]
  obtain ⟨z, hz⟩ := hstab (t.push (F' := (S.gridDiagram n).obj (SegalGamma.mk 1))
      ((S.gridDiagram n).map (SegalGamma.proj r.card β)))
    (fun v hv hW ↦ SSet.isEquivalenceEdge_mk'_app (halg v hv hW) _) (hcell β) φ
  replace hz := (barMap_push t ((S.gridDiagram n).map (SegalGamma.proj r.card β)) φ) ▸ hz
  obtain rfl := const_barIndex_injective (hz.1.ι₁_eq_const.symm.trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hx)).trans (SSet.const_comp _ _)))
  exact hz

end SymmetricMonoidalQuasicategory

end Canon
