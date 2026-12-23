/-
The topology of the functions on an open subset of a supermanifold.
-/
import Canon.Lemmas.Supergeometry.FunctionsTopology.Pullback
import Canon.Lemmas.Supergeometry.OpenSub

/-!
# The functions on an open subset

The functions on an open subset of a supermanifold carry the same topology as in the supermanifold.

## Main results

* `Supermanifold.functionsTopology_sub`
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}} {U : Opens S.space}

theorem mem_chartPreimage_iff {α : Type u} [TopologicalSpace α] {p : ℕ} {U : Opens α}
    {W : Opens (EuclideanSpace ℝ (Fin p))} {e : U ≃ₜ W} {V : Opens (EuclideanSpace ℝ (Fin p))}
    {x : α} : x ∈ chartPreimage e V ↔ ∃ h : x ∈ U, (e ⟨x, h⟩).1 ∈ V :=
  ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩⟩

/-- The part of a trivialisation over an open set of coordinates whose points lie in an open
subset, as a trivialisation of this subset. -/
def Trivialization.sub (t : Trivialization S) {W : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
    (hW : W ≤ t.image) (hU : chartPreimage t.chart W ≤ U) : Trivialization (S.sub U) :=
  have hs (w : W) : (t.chart.symm ⟨w, hW w.2⟩).1 ∈ chartPreimage t.chart W :=
    ⟨_, (congrArg (·.1 ∈ W) (t.chart.apply_symm_apply _)).mpr w.2, rfl⟩
  let D : Opens U := Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ (chartPreimage t.chart W)
  have hd (x : D) : ∃ h : x.1.1 ∈ t.domain, (t.chart ⟨x.1.1, h⟩).1 ∈ W :=
    mem_chartPreimage_iff.1 x.2
  have h₁ (x : D) : (t.chart.symm ⟨(t.chart ⟨x.1.1, (hd x).1⟩).1, hW (hd x).2⟩).1 = x.1.1 :=
    congrArg (·.1) (t.chart.symm_apply_apply ⟨x.1.1, (hd x).1⟩)
  have h₂ (w : W) (h) : (t.chart ⟨(t.chart.symm ⟨w, hW w.2⟩).1, h⟩).1 = w.1 :=
    congrArg (·.1) (t.chart.apply_symm_apply ⟨w, hW w.2⟩)
  let e : D ≃ₜ W :=
    { toFun x := ⟨t.chart ⟨x.1.1, (hd x).1⟩, (hd x).2⟩
      invFun w := ⟨⟨(t.chart.symm ⟨w, hW w.2⟩).1, hU (hs w)⟩, hs w⟩
      left_inv x := Subtype.ext (Subtype.ext (h₁ x))
      right_inv w := Subtype.ext (h₂ w _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV : V ≤ W) :
      subImage (chartPreimage e V) = chartPreimage t.chart V := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact mem_chartPreimage_iff.2 ⟨(hd y).1, hy⟩
    · intro hx
      have hx' := chartPreimage_mono t.chart hV hx
      exact ⟨⟨x, hU hx'⟩, ⟨⟨⟨x, hU hx'⟩, hx'⟩, (mem_chartPreimage_iff.1 hx).2, rfl⟩, rfl⟩
  { domain := D
    image := W
    chart := e
    triv V hV := (FurtherNotions.Superfamily.functionsEquiv S (he hV)).trans (t.triv V (hV.trans hW))
    triv_parity V hV a := (congrArg (fun b => (t.triv V _ b).1)
      ((S.restrict (he hV).ge).map_parity a)).trans (t.triv_parity V _ _)
    triv_restrict V V' h h' a x := by
      refine (congrArg (fun b => (t.triv V _ b).1 x) ?_).trans
        (t.triv_restrict V V' h (h'.trans hW) (S.restrict (he h').ge a) x)
      exact (S.restrict_restrict _ _ a).trans (S.restrict_restrict _ _ a).symm }

/-- The functions on an open subset carry the same topology as in the supermanifold. -/
theorem functionsTopology_sub (V : Opens U) :
    functionsTopology (S.sub U) V = functionsTopology S (subImage V) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun t => le_iInf fun W => le_iInf fun hW => le_iInf fun hV => le_iInf fun s =>
      le_iInf fun k => le_iInf fun K => le_iInf fun hK => le_iInf fun hKW => ?_
    have hU : chartPreimage t.chart W ≤ U := hV.trans fun _ ⟨x, _, hx⟩ => hx ▸ x.2
    have hV' : chartPreimage (t.sub hW hU).chart W ≤ V := by
      rintro _ ⟨x, -, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hV x.2
      exact Subtype.ext hyx ▸ hy
    refine iInf_le_of_le (t.sub hW hU) (iInf_le_of_le W (iInf_le_of_le (show W ≤ W from le_rfl)
      (iInf_le_of_le hV' (iInf_le_of_le s (iInf_le_of_le k (iInf_le_of_le K (iInf_le_of_le hK
        (iInf_le_of_le hKW (le_of_eq ?_)))))))))
    have h a : (t.sub hW hU).coefficient (show W ≤ W from le_rfl) hV' s a =
        t.coefficient hW hV s a := funext fun z => by
      classical
      refine dite_congr rfl (fun hz => ?_) fun _ => rfl
      exact congrArg (fun b => (grassmannBasis S.oddDim).repr ((t.triv W hW b).1 ⟨z, hz⟩) s)
        (S.restrict_restrict _ _ a)
    exact congrArg (fun f => TopologicalSpace.induced f _) (funext fun a => congrArg _
      (funext fun z => congrArg (iteratedFDeriv ℝ k · z.1) (h a)))
  · have h : V ≤ Opens.comap (S.incl U).toContinuousMap (subImage V) := fun x hx => ⟨x, hx, rfl⟩
    let := functionsTopology S (subImage V)
    let := functionsTopology (S.sub U) (Opens.comap (S.incl U).toContinuousMap (subImage V))
    refine continuous_id_iff_le.1 (@Continuous.congr _ _ _ (functionsTopology (S.sub U) V) _ _
      (@Continuous.comp _ _ _ _ _ (functionsTopology (S.sub U) V) _ _
        (continuous_restrict_functions h) ((S.incl U).continuous_pullback (subImage V)))
          fun a => ?_)
    exact (S.restrict_restrict _ _ a).trans (S.restrict_refl _ a)

end Supermanifold

end
