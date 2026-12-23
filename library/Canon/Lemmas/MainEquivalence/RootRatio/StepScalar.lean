import Canon.Lemmas.LanglandsTheory.DetRatio.BaseCutMap
import Canon.Lemmas.LanglandsTheory.DetRatio.RunRatio
import Canon.Lemmas.MainEquivalence.RootRatio.RunFrames
import Canon.Lemmas.MainEquivalence.RootRatio.ScalarChange

/-!
# The function of a map of the values of a line along a step

In a frame along a step a map between the values of a line before and after the step is a function:
the scalar of its extension to the values over the algebra of the discs.

## Main definitions

* `MainEquivalence.RootRatio.IsStepScalar`: the function of a map of values.

## Main results

* `MainEquivalence.RootRatio.existsUnique_isStepScalar`: there is exactly one.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory
open LanglandsStatement.FactorisationOperation (colour Label)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

section Lattice

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {R : CommAlgCat.{u} k}
  {c : DiscSquare H (X ⊗ testScheme R)} {E F G : c.Side} {V : FDComod.{u, u} k H}
  {M M₁ M₂ N₁ N₂ p q : ℕ} {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)}
  {T : DiscTwist c g} {hcov : U₀.1 ⊔ U₁.1 = ⊤} {hF : E.IsLattice F V M M₁}
  {hG : E.IsLattice G V M M₂} {L : StackLine (bunStack X (hopfGroup k H))}
  {ev : TwistedEval V g L} {v : Fin p → SideSections F V} {u : Fin q → SideSections G V}
  {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)} {t : R}

/-- Scalars do not depend on the multiples that the lattice contains. -/
theorem IsFrameScalar.of_isLattice (hF' : E.IsLattice F V M N₁) (hG' : E.IsLattice G V M N₂)
    (h : IsFrameScalar T hcov hF hG ev v u a t) : IsFrameScalar T hcov hF' hG' ev v u a t :=
  h

end Lattice

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
  {V : FDComod.{u, u} k H} {hB : (colour B.chain.operation).isHecke = true} {p q e : ℕ}
  (f : CrossChain A B)

section Node

variable {L : Set (Label B.chain.operation)} {n : ChainNode B.chain.operation}

include f in
/-- A section at a node is known off the points. -/
theorem injective_bundleRestrict (hL : L.Nonempty) (hLu : L = Set.univ) :
    Function.Injective (bundleRestrict (A := B.chain) (W := V) (around_le_topNode hB hLu n)) :=
  fun s t h => by
    have hn : ChainNode.AgreesOff n n L := agreesOff_refl n L
    refine injective_nodeGlobal f (hL := hL) hn ?_
    exact eq_of_mem_partners_self (c := runDiscSquare f L n) (F := runSide f hL hn) (Z := ⊤)
      ((nodeGlobal_mem_partners f hn hB hLu hn s t).2 h)

omit [IsAlgClosed k] in
/-- The sections around the points are those at the node. -/
theorem exists_bundleRestrict_eq (hLu : L = Set.univ) {v : Fin p → OuterBundle B.chain V hB}
    (hv : ∀ l, v l ∈ bundleRange V hB n) : ∃ v' : Fin p → NodeBundle B.chain V (n.around L),
      v = fun l => bundleRestrict (around_le_topNode hB hLu n) (v' l) := by
  subst hLu
  choose v' hv' using hv
  exact ⟨v', funext fun l => (hv' l).symm⟩

end Node

variable {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)} (hcov : U₀.1 ⊔ U₁.1 = ⊤)
  {L : StackLine (bunStack X (hopfGroup k H))} (ev : TwistedEval V g L)
  {D : RootSet B.chain.operation} (hD : D.labels = Set.univ)
  (T : DiscTwist (runDiscSquare f D.labels D.before) g)

/-- Sections before a step on the disc of the step. -/
abbrev beforeSections (v : Fin p → NodeBundle B.chain V (D.before.around D.labels)) :
    Fin p → SideSections (beforeSide f D) V :=
  fun l => runSection f D.labels_nonempty (agreesOff_refl D.before D.labels) (v l)

/-- Sections after a step on the disc of the step. -/
abbrev afterSections (u : Fin q → NodeBundle B.chain V (D.after.around D.labels)) :
    Fin q → SideSections (afterSide f D) V :=
  fun l => runSection f D.labels_nonempty (agreesOff_symm D.agreesOff_before_after) (u l)

/-- **The function of a map of values in a frame along a step**: the scalar of its extension to the
values over the algebra of the discs. -/
def IsStepScalar (e : ℕ) (v : Fin p → OuterBundle B.chain V hB)
    (u : Fin q → OuterBundle B.chain V hB) (r : f.LineRatio L D.before D.after rfl rfl)
    (t : B.chain.algebra) : Prop :=
  ∃ (v' : Fin p → NodeBundle B.chain V (D.before.around D.labels))
    (u' : Fin q → NodeBundle B.chain V (D.after.around D.labels))
    (b : L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
      L.module (sideObj (afterSide f D))) (M : ℕ)
    (h : (beforeSide f D).IsLattice (afterSide f D) V e M),
      v = (fun l => bundleRestrict (around_le_topNode hB hD D.before) (v' l)) ∧
      u = (fun l => bundleRestrict (around_le_topNode hB hD D.after) (u' l)) ∧
      L.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) r b ∧
      IsFrameScalar T hcov (isLattice_self (beforeSide f D) V e) h ev
        (beforeSections f v') (afterSections f u') b t

variable {f}

/-- A map of values extends once to the values over the algebra of the discs. -/
theorem existsUnique_extension (r : f.LineRatio L D.before D.after rfl rfl) :
    ∃! b : L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra]
        L.module (sideObj (afterSide f D)),
      L.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) r b :=
  existsUnique_carries_toBaseCut f L r

section Sections

variable {v' : Fin p → NodeBundle B.chain V (D.before.around D.labels)}
  {u' : Fin q → NodeBundle B.chain V (D.after.around D.labels)}

variable (f) in
include f in
/-- Sections at a node are known off the points. -/
theorem eq_of_bundleRestrict {n : ChainNode B.chain.operation}
    {v v' : Fin p → NodeBundle B.chain V (n.around D.labels)}
    (h : (fun l => bundleRestrict (around_le_topNode hB hD n) (v l)) =
      fun l => bundleRestrict (around_le_topNode hB hD n) (v' l)) : v = v' :=
  funext fun l => injective_bundleRestrict f D.labels_nonempty hD (congrFun h l)

include hD in
/-- The two sides of a step make a lattice. -/
theorem isLattice_afterSide {e' : ℕ} (h : deepRange V hB D.before e ≤ bundleRange V hB D.after)
    (he : deepRange V hB D.after e' ≤ deepRange V hB D.before e) :
    (beforeSide f D).IsLattice (afterSide f D) V e e' :=
  isLattice_of_deepRange_le f (hL := D.labels_nonempty) (agreesOff_refl D.before D.labels) hB hD
    (agreesOff_symm D.agreesOff_before_after) h he

/-- A basis before a step is a frame on its disc. -/
theorem isFrame_beforeSections (h : IsBasisModulo (deepRange V hB D.before e)
    (bundleRange V hB D.before) fun l => bundleRestrict (around_le_topNode hB hD D.before) (v' l)) :
    IsFrame (beforeSide f D) e (beforeSections f v') :=
  isFrame_of_isBasisModulo f (hL := D.labels_nonempty) (agreesOff_refl D.before D.labels) hB hD
    (agreesOff_refl D.before D.labels) (isLattice_self (beforeSide f D) V e) h

variable {M : ℕ} {hl : (beforeSide f D).IsLattice (afterSide f D) V e M}

/-- A basis after a step is a frame on its disc. -/
theorem isFrame_afterSections (hl : (beforeSide f D).IsLattice (afterSide f D) V e M)
    (h : IsBasisModulo (deepRange V hB D.before e) (bundleRange V hB D.after)
      fun l => bundleRestrict (around_le_topNode hB hD D.after) (u' l)) :
    IsFrame (beforeSide f D) e (afterSections f u') :=
  isFrame_of_isBasisModulo f (hL := D.labels_nonempty) (agreesOff_refl D.before D.labels) hB hD
    (agreesOff_symm D.agreesOff_before_after) hl h

variable {hcov ev T} {r : f.LineRatio L D.before D.after rfl rfl} {t : B.chain.algebra}
  {b : L.module (sideObj (beforeSide f D)) →ₗ[B.chain.algebra] L.module (sideObj (afterSide f D))}

/-- A scalar in terms of sections at the nodes is the function. -/
theorem IsFrameScalar.isStepScalar (h : IsFrameScalar T hcov (isLattice_self (beforeSide f D) V e)
      hl ev (beforeSections f v') (afterSections f u') b t)
    (hb : L.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) r b) :
    IsStepScalar f hcov ev hD T (hB := hB) e
      (fun l => bundleRestrict (around_le_topNode hB hD D.before) (v' l))
      (fun l => bundleRestrict (around_le_topNode hB hD D.after) (u' l)) r t :=
  ⟨v', u', b, M, hl, rfl, rfl, hb, h⟩

variable {hD}

/-- The function in terms of sections at the nodes. -/
theorem IsStepScalar.isFrameScalar (h : IsStepScalar f hcov ev hD T (hB := hB) e
      (fun l => bundleRestrict (around_le_topNode hB hD D.before) (v' l))
      (fun l => bundleRestrict (around_le_topNode hB hD D.after) (u' l)) r t)
    (hb : L.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) r b) :
    IsFrameScalar T hcov (isLattice_self (beforeSide f D) V e) hl ev
      (beforeSections f v') (afterSections f u') b t := by
  obtain ⟨v'', u'', b', M, hl', h₁, h₂, hb', hs⟩ := h
  have e₁ := eq_of_bundleRestrict f hD h₁
  have e₂ := eq_of_bundleRestrict f hD h₂
  have e₃ := (existsUnique_extension r).unique hb hb'
  subst e₁ e₂ e₃
  exact hs.of_isLattice _ _

end Sections

variable {hcov ev hD T} {v : Fin p → OuterBundle B.chain V hB}
  {u : Fin q → OuterBundle B.chain V hB} {r r' : f.LineRatio L D.before D.after rfl rfl}
  {t t' : B.chain.algebra}

/-- The functions are additive. -/
theorem IsStepScalar.add (h : IsStepScalar f hcov ev hD T e v u r t)
    (h' : IsStepScalar f hcov ev hD T e v u r' t') :
    IsStepScalar f hcov ev hD T e v u (r + r') (t + t') := by
  obtain ⟨v', u', b, M, hl, rfl, rfl, hb, hs⟩ := h
  obtain ⟨b', hb', -⟩ := existsUnique_extension r'
  exact (hs.add (h'.isFrameScalar hb')).isStepScalar hD fun x =>
    (congrArg₂ (· + ·) (hb x) (hb' x)).trans (map_add _ _ _).symm

/-- The functions are semilinear. -/
theorem IsStepScalar.smul (h : IsStepScalar f hcov ev hD T e v u r t) (a : A.algebra) :
    IsStepScalar f hcov ev hD T e v u (a • r) (f.map.hom a * t) := by
  obtain ⟨v', u', b, M, hl, rfl, rfl, hb, hs⟩ := h
  exact (hs.smul (f.map.hom a)).isStepScalar hD fun x =>
    (congrArg (f.map.hom a • ·) (hb x)).trans
      (L.map_smul (toBaseCut f D.after rfl) a (r x)).symm

/-- **A map of values has exactly one function** in a frame. -/
theorem existsUnique_isStepScalar [Algebra.FiniteType k H] (h : IsStepFrame D e v u) {e' : ℕ}
    (he : deepRange V hB D.after e' ≤ deepRange V hB D.before e)
    (r : f.LineRatio L D.before D.after rfl rfl) :
    ∃! t, IsStepScalar f hcov ev hD T e v u r t := by
  obtain ⟨v', rfl⟩ := exists_bundleRestrict_eq hD h.before.mem
  obtain ⟨u', rfl⟩ := exists_bundleRestrict_eq hD h.after.mem
  obtain ⟨b, hb, -⟩ := existsUnique_extension r
  have hl : (beforeSide f D).IsLattice (afterSide f D) V e e' :=
    isLattice_afterSide hD h.after.le he
  have hv : IsFrame (beforeSide f D) e (beforeSections f v') := isFrame_beforeSections hD h.before
  have hu : IsFrame (beforeSide f D) e (afterSections f u') := isFrame_afterSections hD hl h.after
  obtain ⟨t, ht, ht'⟩ := existsUnique_isFrameScalar T hcov (isLattice_self (beforeSide f D) V e) hl
    ev b hv hu
  exact ⟨t, ht.isStepScalar hD hb, fun s hs => ht' s (hs.isFrameScalar hb)⟩

end MainEquivalence.RootRatio
