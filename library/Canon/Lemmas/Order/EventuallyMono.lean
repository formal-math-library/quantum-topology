/-
Consequences of several facts that hold in the end.
-/
import Mathlib.Order.Filter.Basic

/-!
# Consequences of several facts that hold in the end

The lemmas of this file combine facts that hold eventually. Each fact appears once in them, which
keeps proofs with long statements small.

## Main results

* `Filter.Eventually.mono₂`, `Filter.Eventually.mono₃`: a consequence of several facts.
* `Filter.exists_eventually_mono`: facts that hold in the end for one choice.
-/

namespace Filter

variable {α ι : Type*} {l : Filter α} {a b c d : α → Prop}

/-- A consequence of two facts that hold in the end. -/
theorem Eventually.mono₂ (ha : ∀ᶠ x in l, a x) (hb : ∀ᶠ x in l, b x)
    (h : ∀ x, a x → b x → d x) : ∀ᶠ x in l, d x :=
  (ha.and hb).mono fun x hx => h x hx.1 hx.2

/-- A consequence of three facts that hold in the end. -/
theorem Eventually.mono₃ (ha : ∀ᶠ x in l, a x) (hb : ∀ᶠ x in l, b x) (hc : ∀ᶠ x in l, c x)
    (h : ∀ x, a x → b x → c x → d x) : ∀ᶠ x in l, d x :=
  (ha.mono₂ hb fun x ha hb => h x ha hb).mp (hc.mono fun _ hx h => h hx)

/-- If there is a choice for which `p` holds in the end, then `q` holds in the end for this choice
if it follows from `p` and three other facts. -/
theorem exists_eventually_mono {s : ι → Prop} {p q : ι → α → Prop}
    (hp : ∃ i, s i ∧ ∀ᶠ x in l, p i x) (ha : ∀ᶠ x in l, a x) (hb : ∀ᶠ x in l, b x)
    (hc : ∀ᶠ x in l, c x) (h : ∀ i x, p i x → a x → b x → c x → q i x) :
    ∃ i, s i ∧ ∀ᶠ x in l, q i x :=
  hp.imp fun i hi => ⟨hi.1, hi.2.mp (ha.mono₃ hb hc fun x ha hb hc hp => h i x hp ha hb hc)⟩

end Filter
