import Canon.Lemmas.Supergeometry.DomainMaps
import Canon.Lemmas.Supergeometry.Line.Direction

/-!
# Square roots of positive functions

## Main results

* `Supermanifold.exists_isSquare_restrict`: an even function is a square near the points at which
  its value is positive.
* `Supermanifold.LineChart.exists_isSquare`: so are the times of charts, up to sign.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

/-- An even function with positive values is a square. -/
theorem isSquare_of_pos {T : Supermanifold.{0}} {a : T.functions ⊤}
    (ha : (T.functions ⊤).parity a = a) (h : ∀ x : (⊤ : Opens T.space), 0 < T.evalAt x a) :
    IsSquare a := by
  let W : Opens (EuclideanSpace ℝ (Fin 1)) :=
    ⟨{x | 0 < x 0}, isOpen_lt continuous_const (by fun_prop)⟩
  obtain ⟨f, ⟨hf, -⟩, -⟩ := existsUnique_hom (q := 0) (W := W) T (fun _ => a) Fin.elim0
    (fun _ => ha) (fun j => j.elim0) fun x =>
      ⟨EuclideanSpace.single 0 (T.evalAt x a), by simpa [W] using h x, fun i => by
        rw [Subsingleton.elim i 0, PiLp.single_apply, if_pos rfl]⟩
  let r : smoothFunctions (openImage (⊤ : Opens W)) := ⟨fun x => √(x.1 0),
    mem_smoothFunctions (F := fun x => √(x 0)) fun x hx => by
      obtain ⟨x, -, rfl⟩ := hx
      exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contDiffAt.sqrt
        x.2.ne'⟩
  have hr : r * r = coordinate 0 := Subtype.ext (funext fun x => by
    obtain ⟨_, ⟨x, -, rfl⟩⟩ := x
    exact Real.mul_self_sqrt x.2.le)
  refine ⟨f.onGlobal (ofSmooth 0 r), (hf 0).symm.trans ?_⟩
  exact (congrArg (fun r => f.onGlobal (ofSmooth 0 r)) hr.symm).trans
    ((congrArg f.onGlobal (map_mul (ofSmooth 0) r r)).trans (map_mul f.onGlobal.toAlgHom _ _))

/-- An even function is a square near the points at which its value is positive. -/
theorem exists_isSquare_restrict {M : Supermanifold.{0}} {U : Opens M.space} {a : M.functions U}
    (ha : (M.functions U).parity a = a) {x : U} (hx : 0 < M.evalAt x a) :
    ∃ (W : Opens M.space) (h : W ≤ U), x.1 ∈ W ∧ IsSquare (M.restrict h a) := by
  let V : Opens U := ⟨{y | 0 < M.evalAt y a}, isOpen_lt continuous_const (continuous_evalAt a)⟩
  let O : Opens M.space := subImage V
  have hO (y : O) : ∃ h : y.1 ∈ U, 0 < M.evalAt ⟨y.1, h⟩ a := by
    obtain ⟨_, ⟨y, hy, rfl⟩⟩ := y
    exact ⟨y.2, hy⟩
  have hU : subImage (⊤ : Opens O) ≤ U := by
    rintro _ ⟨y, -, rfl⟩
    exact (hO y).1
  refine ⟨subImage (⊤ : Opens O), hU, ⟨⟨x.1, x, hx, rfl⟩, trivial, rfl⟩, ?_⟩
  refine isSquare_of_pos (T := M.sub O) (a := M.restrict hU a)
    (((M.restrict hU).map_parity a).symm.trans (congrArg _ ha)) fun y => ?_
  have h := (evalAt_restrict (M := M.sub O) (V := ⊤) (fun z _ => (hO z).1) y
    ((M.incl O).pullback U a)).trans (evalAt_pullback (M.incl O) a ⟨y.1, (hO y.1).1⟩)
  exact (hO y.1).2.trans_eq
    (h.symm.trans (congrArg ((M.sub O).evalAt y) (M.restrict_restrict _ _ _)))

/-- The time of a chart is, up to sign, a square near the points at which it is not zero. -/
theorem LineChart.exists_isSquare {M : Supermanifold.{0}} (c : LineChart M) {x : M.space}
    (hx : x ∈ c.domain) {ε : ℤˣ} (h : 0 < (ε : ℤ) * c.time x) :
    ∃ (W : Opens M.space) (h : W ≤ c.domain), x ∈ W ∧
      IsSquare ((ε : ℤ) • M.restrict h c.coords.time) := by
  obtain ⟨W, hW, hxW, hs⟩ := exists_isSquare_restrict (a := (ε : ℤ) • c.coords.time)
    (x := ⟨x, hx⟩) (by rw [map_zsmul, c.coords.parity_time])
    (by rwa [map_zsmul, zsmul_eq_mul, ← show c.time x = _ from dif_pos hx])
  exact ⟨W, hW, hxW, map_zsmul (M.restrict hW).toAlgHom _ _ ▸ hs⟩

end Supermanifold

end
