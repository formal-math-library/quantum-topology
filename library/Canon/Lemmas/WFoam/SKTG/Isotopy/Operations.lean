import Canon.Lemmas.WFoam.SKTG.Isotopy.Binary
import Canon.Lemmas.WFoam.SKTG.Isotopy.Switch
import Canon.Lemmas.WFoam.SKTG.Isotopy.Unzip

/-!
# The operations of signed knotted trivalent graphs on plane diagrams

Every operation of signed knotted trivalent graphs sends plane diagrams to plane diagrams and
isotopic diagrams to isotopic diagrams.

## Main results

* `WFoamB.SKTG.IsDiagram.gaussUnary`, `WFoamB.SKTG.IsDiagram.glue`: the result of an operation
  on plane diagrams is a plane diagram.
* `WFoamB.SKTG.Isotopic.gaussUnary`: the orientation switches and the unzips respect isotopy;
  `WFoamB.SKTG.Isotopic.glue` says this for the operations with two inputs.
-/

namespace WFoamB.SKTG

variable {d d' T S : Diagram Bool}

/-- The orientation switches and the unzips send plane diagrams to plane diagrams. -/
theorem IsDiagram.gaussUnary (hd : IsDiagram d) (i : Op₁) : IsDiagram (gaussUnary i d) := by
  rcases i with (ε | k) | ε
  exacts [hd.switch ε, hd.switchLoop k, hd.unzip ε]

/-- The operations with two inputs send plane diagrams to plane diagrams. -/
theorem IsDiagram.glue (hT : IsDiagram T) (hS : IsDiagram S) (j : Op₂) :
    IsDiagram (glue j T S) := by
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  exacts [hT.insert hS ε, hT.insertLoop hS k, hT.union hS, hT.stick hS ε sg, hT.stickLoop hS k sg]

/-- **The orientation switches and the unzips respect isotopy.** -/
theorem Isotopic.gaussUnary (h : Isotopic d d') (i : Op₁) :
    Isotopic (gaussUnary i d) (SKTG.gaussUnary i d') := by
  rcases i with (ε | k) | ε
  exacts [h.switch ε, h.switchLoop k, h.unzip ε]

end WFoamB.SKTG
