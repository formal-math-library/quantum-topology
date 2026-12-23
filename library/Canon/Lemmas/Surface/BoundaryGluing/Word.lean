/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The relator of a surface with glued boundary circles

The fundamental group of a compact orientable surface with some of its boundary circles glued
(`Surface.IsCircleGluing`) is presented by one relator, which is a product of *blocks* on
pairwise disjoint sets of generators: one block for each handle, for each folded circle, for
each tube, and for each free circle.  This file fixes these words.

This file contains the definitions only.

## Main definitions

* `Surface.GluingBlock α`: a block; `Surface.GluingBlock.word`, `Surface.GluingBlock.support`:
  its word and the generators it uses.
* `Surface.gluingWord bs`: the product of the words of a list of blocks.
* `Surface.IsGluingSystem bs`: the blocks use every generator, and each generator once.
-/

namespace Surface

variable {α : Type*}

/-- A block of the relator of a surface with glued boundary circles. -/
inductive GluingBlock (α : Type*) : Type _
  /-- A handle, with the word `a b⁻¹ a⁻¹ b`. -/
  | handle (a b : α) : GluingBlock α
  /-- A folded circle, with the word `c c`. -/
  | fold (c : α) : GluingBlock α
  /-- A tube whose two circles are glued by a map of degree one with respect to the model
  parametrisations, with the word `x y y x`. -/
  | tubePlus (x y : α) : GluingBlock α
  /-- A tube whose two circles are glued by a map of degree minus one with respect to the model
  parametrisations, with the word `y⁻¹ x⁻¹ y x`. -/
  | tubeMinus (x y : α) : GluingBlock α
  /-- A free circle, with the word `d`. -/
  | free (d : α) : GluingBlock α

namespace GluingBlock

/-- The word of a block. -/
def word : GluingBlock α → FreeGroup α
  | handle a b => FreeGroup.of a * (FreeGroup.of b)⁻¹ * (FreeGroup.of a)⁻¹ * FreeGroup.of b
  | fold c => FreeGroup.of c * FreeGroup.of c
  | tubePlus x y => FreeGroup.of x * FreeGroup.of y * FreeGroup.of y * FreeGroup.of x
  | tubeMinus x y => (FreeGroup.of y)⁻¹ * (FreeGroup.of x)⁻¹ * FreeGroup.of y * FreeGroup.of x
  | free d => FreeGroup.of d

/-- The generators that a block uses. -/
def support : GluingBlock α → List α
  | handle a b => [a, b]
  | fold c => [c]
  | tubePlus x y => [x, y]
  | tubeMinus x y => [x, y]
  | free d => [d]

end GluingBlock

/-- The word of a list of blocks: the product of their words. -/
def gluingWord (bs : List (GluingBlock α)) : FreeGroup α :=
  (bs.map GluingBlock.word).prod

/-- The blocks use every generator, and each generator in one block only. -/
def IsGluingSystem (bs : List (GluingBlock α)) : Prop :=
  (bs.flatMap GluingBlock.support).Nodup ∧ ∀ x : α, x ∈ bs.flatMap GluingBlock.support

end Surface
