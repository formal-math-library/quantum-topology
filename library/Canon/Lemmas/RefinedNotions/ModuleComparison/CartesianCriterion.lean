import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.Transfer
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.OverObjectsTarget
import Canon.Lemmas.InfinityCat.RelativeNerveOpFibre

/-!
# Fibrewise equivalences that keep Cartesian edges

## Main results

* `RefinedNotions.isCoCartesianEdge_app_of_cartesian`: a map of coCartesian fibrations that is an
  equivalence on the fibres and keeps Cartesian edges keeps coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace RefinedNotions

variable {X Y S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {r : Y ⟶ S}

/-- **Cartesian edges are enough**: a map of coCartesian fibrations over one base that is an
equivalence on every fibre and keeps Cartesian lifts of every edge keeps coCartesian edges. -/
theorem isCoCartesianEdge_app_of_cartesian (hp : IsCoCartesianFibration p)
    (hr : IsCoCartesianFibration r) {F : X ⟶ Y} (hF : F ≫ r = p)
    (hs : ∀ s, IsEquivalence (fibreMap F hF s))
    (hc : ∀ (y : X _⦋0⦌) (f : S _⦋1⦌), S.δ 0 f = p.app _ y → ∃ e : X _⦋1⦌, X.δ 0 e = y ∧
      p.app _ e = f ∧ SSet.IsCartesianEdge p e ∧ SSet.IsCartesianEdge r (F.app _ e))
    {e : X _⦋1⦌} (he : IsCoCartesianEdge p e) : IsCoCartesianEdge r (F.app _ e) := by
  have := hp.1
  have := hr.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Y := quasicategory_of_innerFibration r
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  suffices h : IsEquivalence F by
    subst hF
    exact (FoundationalLemmas.isCoCartesianEdge_app_iff h e).2 he
  refine IsEquivalence.of_op ?_
  have hX : IsCoCartesianFibration (opFunctor.map p) := by
    refine ⟨SSet.JoyalHorn.innerFibration_op, fun x f hf => ?_⟩
    obtain ⟨e, h₀, h₁, h₂, -⟩ := hc (opObjEquiv x) (opObjEquiv f)
      ((congrArg opObjEquiv (op_δ S 1 (opObjEquiv f))).symm.trans (congrArg opObjEquiv hf))
    exact ⟨opObjEquiv.symm e, (op_δ X 1 e).trans (congrArg opObjEquiv.symm h₀),
      congrArg opObjEquiv.symm h₁, (isCartesianEdge_iff_isCoCartesianEdge_op e).1 h₂⟩
  have hY : IsCoCartesianFibration (opFunctor.map r) := by
    refine ⟨SSet.JoyalHorn.innerFibration_op, fun x f hf => ?_⟩
    obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective x
    obtain ⟨g, rfl⟩ := opObjEquiv.symm.surjective f
    have hg : S.δ 0 g = r.app _ y :=
      (congrArg opObjEquiv (op_δ S 1 g)).symm.trans (congrArg opObjEquiv hf)
    obtain ⟨-, -, G, -, h, h₀, h₁, hh⟩ := hs (S.δ 0 g)
    let z : (fibre r (S.δ 0 g) : SSet.{u}) _⦋0⦌ := ⟨y, (vertex_mem_fibre_iff r _ y).2 hg.symm⟩
    obtain ⟨e, he₀, hep, -, he⟩ := hc (G.app _ z).1 g
      ((vertex_mem_fibre_iff p _ _).1 (G.app _ z).2).symm
    have hw := (hh z).map (fibre r (S.δ 0 g)).ι
    let w : (fibre r (S.δ 0 g) : SSet.{u}) _⦋1⦌ :=
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h)
    have h₁' := (δ_one_component h z).trans (congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) z) h₀)
    have h₀' := (δ_zero_component h z).trans (congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) z) h₁)
    have hw₁ : Y.δ 1 w.1 = F.app _ (G.app _ z).1 := congrArg Subtype.val h₁'
    have hw₀ : Y.δ 0 w.1 = y := congrArg Subtype.val h₀'
    have hwr : r.app _ w.1 = S.σ 0 (S.δ 0 g) := eq_σ_of_mem_fibre w.2
    obtain ⟨t, ht₂, ht₀, ht⟩ := exists_triangle_over r (F.app _ e) w.1
      (by rw [← δ_naturality_apply, he₀, hw₁]) (S.σ 1 g)
      (.trans (δ_comp_σ_succ_apply 1 g) (hep.symm.trans (congrArg (fun φ => φ.app _ e) hF).symm))
      (.trans (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl g) hwr.symm)
    have ht₁ : SSet.IsCartesianEdge r (Y.δ 1 t) := IsCartesianEdge.long_of_triangle hr.1 t
      (ht₀ ▸ isCartesianEdge_of_isInvertibleEdge hr.1 _ hw) (ht₂ ▸ he)
    refine ⟨opObjEquiv.symm (Y.δ 1 t), (op_δ Y 1 _).trans (congrArg opObjEquiv.symm ?_),
      congrArg opObjEquiv.symm ?_, (isCartesianEdge_iff_isCoCartesianEdge_op _).1 ht₁⟩
    · exact (δ_comp_δ_apply (i := 0) (j := 0) le_rfl t).trans ((congrArg (Y.δ 0) ht₀).trans hw₀)
    · exact (δ_naturality_apply r 1 t).trans ((congrArg (S.δ 1) ht).trans (δ_comp_σ_self_apply 1 g))
  have hFr : opFunctor.map F ≫ opFunctor.map r = opFunctor.map p := by
    rw [← Functor.map_comp, hF]
  refine isEquivalence_of_fibrewise hY (hFr ▸ hX) ?_ ?_
  · rw [hFr]
    intro e he
    obtain ⟨e, rfl⟩ := opObjEquiv.symm.surjective e
    obtain ⟨w, hw₀, hwp, hw, hwF⟩ := hc (X.δ 0 e) (p.app _ e) (δ_naturality_apply p 0 e).symm
    exact he.app_of_same_source SSet.JoyalHorn.innerFibration_op SSet.JoyalHorn.innerFibration_op
      (opFunctor.map F) ((isCartesianEdge_iff_isCoCartesianEdge_op w).1 hw)
      ((op_δ X 1 e).trans ((congrArg opObjEquiv.symm hw₀.symm).trans (op_δ X 1 w).symm))
      (congrArg opObjEquiv.symm hwp) ((isCartesianEdge_iff_isCoCartesianEdge_op _).1 hwF)
  · intro s
    obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective s
    have h := (hs s).op
    have := h.1
    have := h.2.1
    subst hF
    have hiso := h.comp (isEquivalence_of_isIso (fibreOpIso r s).hom)
    exact (isEquivalence_of_isIso (fibreOpIso (F ≫ r) s).hom).of_comp_left hiso

end RefinedNotions
