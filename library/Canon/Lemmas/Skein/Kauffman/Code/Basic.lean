/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Kauffman

/-!
# Euclidean space

* `Skein.KauffmanSphere.E3`: Euclidean 3-space.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

end KauffmanSphere

end Skein
