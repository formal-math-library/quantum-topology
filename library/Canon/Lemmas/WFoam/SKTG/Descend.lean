import Canon.Lemmas.WFoam.SKTG.Intertwine
import Canon.Lemmas.WFoam.ArrowRestrict

/-!
# A value of diagrams that is a function of the knotted graph

A value of diagrams that is constant on isotopic diagrams is a value of knotted graphs. When it
turns the operations into linear and bilinear maps, the bilinear identity in a degree being known
once the values of lower degree lie in a given set, the value of the graphs intertwines the
operations in that degree as soon as they lie there.

## Main definitions

* `WFoamB.SKTG.classFamily`: the value of a representative.

## Main results

* `WFoamB.SKTG.classFamily_spec`, `WFoamB.SKTG.intertwines_classFamily`.
-/

namespace WFoamB

open Diagram

namespace SKTG

/-- The kind of a plane diagram. -/
def kindOf {d : Diagram Bool} (h : IsDiagram d) : Kind :=
  ⟨skeletonOf d, isLongSkeleton_skeletonOf h⟩

/-- The value of a diagram that represents a knotted graph. -/
noncomputable def classFamily {W : Type*} (val : Diagram Bool → ℕ → W) :
    ∀ α, sKTG.Obj α → ℕ → W :=
  fun _ x m => val x.2.1.choose m

/-- **The value of a knotted graph is the value of each of its diagrams.** -/
theorem classFamily_spec {W : Type*} {val : Diagram Bool → ℕ → W}
    (hiso : ∀ a b, Isotopic a b → val a = val b) {d : Diagram Bool} {α : sKTGSig.Kind}
    (x : sKTG.Obj α) (hx : x.1 = Quot.mk _ d) : classFamily val α x = val d :=
  hiso _ _ (Class.mk_eq_mk_iff.1 (x.2.1.choose_spec.2.trans hx))

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  (U : Op₁ × Kind → W →ₗ[K] W) (B : Sym₂ → W →ₗ[K] W →ₗ[K] W) (S : Set W)
  {val : Diagram Bool → ℕ → W}
  (hiso : ∀ a b, Isotopic a b → val a = val b)
  (hU : ∀ (i : Op₁ × Kind) (d : Diagram Bool), IsDiagram d → skeletonOf d = i.2.1 → ∀ m,
    val (gaussUnary i.1 d) m = U i (val d m))
  (hB : ∀ (j : Sym₂) (a b : Diagram Bool), IsDiagram a → IsDiagram b →
    skeletonOf a = j.1.2.1.1 → skeletonOf b = j.1.2.2.1 → ∀ m,
    (∀ l < m, val a l ∈ S ∧ val b l ∈ S) →
    val (glue j.1.1 a b) m = ∑ t ∈ Finset.antidiagonal m, B j (val a t.1) (val b t.2))

include hiso hU hB in
/-- **The values of the knotted graphs intertwine the operations** in a degree below which they lie
in `S`. -/
theorem intertwines_classFamily {m : ℕ} (hS : ∀ l < m, ∀ α x, classFamily val α x l ∈ S) :
    Intertwines U B (classFamily val) m := by
  refine ⟨fun i a => ?_, fun j a => ?_⟩
  · obtain ⟨d, hd, hdx⟩ := (a ⟨0, Nat.zero_lt_one⟩).2.1
    have hsk : skeletonOf d = i.2.1 := by
      have h := (a ⟨0, Nat.zero_lt_one⟩).2.2
      rw [← hdx] at h
      exact h
    rw [classFamily_spec hiso (d := gaussUnary i.1 d) _ ?_, hU i d hd hsk m]
    · exact congrArg (U i) (congrFun (classFamily_spec hiso _ hdx.symm) m).symm
    show Class.unary i.1 (a ⟨0, Nat.zero_lt_one⟩).1 = _
    rw [← hdx]
    rfl
  · obtain ⟨d, hd, hdx⟩ := (a ⟨0, Nat.zero_lt_two⟩).2.1
    obtain ⟨e, he, hex⟩ := (a ⟨1, Nat.one_lt_two⟩).2.1
    have hsd : skeletonOf d = j.1.2.1.1 := by
      have h := (a ⟨0, Nat.zero_lt_two⟩).2.2
      rw [← hdx] at h
      exact h
    have hse : skeletonOf e = j.1.2.2.1 := by
      have h := (a ⟨1, Nat.one_lt_two⟩).2.2
      rw [← hex] at h
      exact h
    have hd' := classFamily_spec hiso (a ⟨0, Nat.zero_lt_two⟩) hdx.symm
    have he' := classFamily_spec hiso (a ⟨1, Nat.one_lt_two⟩) hex.symm
    rw [classFamily_spec hiso (d := glue j.1.1 d e) _ ?_,
      hB j d e hd he hsd hse m fun l hl => ⟨hd' ▸ hS l hl _ _, he' ▸ hS l hl _ _⟩, ← hd', ← he']
    · rfl
    · show Class.binary j.1.1 (a ⟨0, Nat.zero_lt_two⟩).1 (a ⟨1, Nat.one_lt_two⟩).1 = _
      rw [← hdx, ← hex]
      exact Class.binary_mk _ hd he

end SKTG

end WFoamB
