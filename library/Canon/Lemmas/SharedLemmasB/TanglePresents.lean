import Canon.Lemmas.Tangle.PresentsEven

/-!
# Codes of plane diagrams of tangles: the two relations agree

The relation between a code and a tangle whose plane diagram it describes is defined twice: by
`TangleB.PD.Presents` for diagram codes, which are planar, and by `TangleB.RawPD.Presents` for raw
codes, which need not be. On planar codes the two relations are the same, and with evenly many end
points on each face only planar raw codes present a tangle.

## Main results

* `SharedLemmasB.TanglePresents.presents_toPD`: on planar raw codes the two relations agree.
* `SharedLemmasB.TanglePresents.presents_iff`: a raw code presents a tangle exactly when it is planar
  and its diagram code presents the tangle.
-/

open TangleB

namespace SharedLemmasB.TanglePresents

variable {k l : ℕ}

/-- The diagram code of a planar raw code presents a tangle exactly when the raw code does. -/
theorem presents_toPD {a b : ℕ} (P : RawPD a b) (h : P.IsPlanar) (o : P.Orientation)
    (T : TangleB k l) :
    (P.toPD h).Presents (PD.Orientation.ofRaw (D := P.toPD h) o) T ↔ P.Presents o T :=
  (PD.presents_toRaw (P.toPD h) (PD.Orientation.ofRaw (D := P.toPD h) o) T).symm

/-- A raw code with evenly many end points on each face presents a tangle exactly when it is planar
and its diagram code presents the tangle. -/
theorem presents_iff {m n : ℕ} (P : RawPD (2 * n) (2 * m)) (o : P.Orientation) (T : TangleB k l) :
    P.Presents o T ↔
      ∃ h : P.IsPlanar, (P.toPD h).Presents (PD.Orientation.ofRaw (D := P.toPD h) o) T :=
  ⟨fun hP => ⟨hP.isPlanar, (presents_toPD P hP.isPlanar o T).2 hP⟩,
    fun ⟨h, hP⟩ => (presents_toPD P h o T).1 hP⟩

end SharedLemmasB.TanglePresents
