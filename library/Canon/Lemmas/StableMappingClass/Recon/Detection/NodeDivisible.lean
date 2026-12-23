/-
Divisibility at one separating node.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.OneNode
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Transport
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.NodeChart
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus
import Canon.Lemmas.StableMappingClass.Recon.Detection.StratumClass
import Canon.Lemmas.StableMappingClass.Recon.Gysin.SelectMarks

/-!
# Divisibility at one separating node

The gluings of two smooth curves form a linear stratum of codimension one on top of the smooth
curves: in a chart at such a gluing the curves with the node are a hyperplane, and all of them are
gluings of the same type.  So a class vanishing on the smooth curves restricts to the gluings of
two smooth curves as a multiple of `ψ' + ψ''`.

## Main definitions

* `StableMappingClass.Recon.nodeMap M h h'`: the gluing of two smooth curves.
* `StableMappingClass.Recon.nodeEuler M g₁ n₁ g₂ n₂`: the class `ψ' + ψ''`.

## Main results

* `StableMappingClass.Recon.isLinearStratum_nodeMap`: the stratum.
* `StableMappingClass.Recon.exists_mul_of_separatingNode`: the divisibility.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli Set Function
open Topology Filter

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1}) {g g₁ g₂ n n₁ n₂ : ℕ}

/-- The gluing of two smooth curves at their last points. -/
def nodeMap (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) :
    C(((M.toModularGluingData.boundary g₁ (n₁ + 1))ᶜ : Set (M.space g₁ (n₁ + 1))) ×
      ((M.toModularGluingData.boundary g₂ (n₂ + 1))ᶜ : Set (M.space g₂ (n₂ + 1))),
      M.space g n) :=
  (M.glueSep h h').hom.comp
    ((smoothInclusion M g₁ (n₁ + 1)).prodMap (smoothInclusion M g₂ (n₂ + 1)))

/-- The class `ψ' + ψ''` of the two ends of the node. -/
def nodeEuler (g₁ n₁ g₂ n₂ : ℕ) :
    ComplexCohomology (((M.toModularGluingData.boundary g₁ (n₁ + 1))ᶜ :
        Set (M.space g₁ (n₁ + 1))) ×
      ((M.toModularGluingData.boundary g₂ (n₂ + 1))ᶜ : Set (M.space g₂ (n₂ + 1)))) :=
  ComplexCohomology.pullback
      (ContinuousMap.fst : C(((M.toModularGluingData.boundary g₁ (n₁ + 1))ᶜ :
        Set (M.space g₁ (n₁ + 1))) × ((M.toModularGluingData.boundary g₂ (n₂ + 1))ᶜ :
        Set (M.space g₂ (n₂ + 1))), _))
      (ComplexCohomology.pullback (smoothInclusion M g₁ (n₁ + 1)) (M.psiClass (Fin.last n₁))) +
    ComplexCohomology.pullback
      (ContinuousMap.snd : C(((M.toModularGluingData.boundary g₁ (n₁ + 1))ᶜ :
        Set (M.space g₁ (n₁ + 1))) × ((M.toModularGluingData.boundary g₂ (n₂ + 1))ᶜ :
        Set (M.space g₂ (n₂ + 1))), _))
      (ComplexCohomology.pullback (smoothInclusion M g₂ (n₂ + 1)) (M.psiClass (Fin.last n₂)))

variable {M}

/-- **The gluings of two smooth curves form a linear stratum** on top of the smooth curves, whose
space is separated and small. -/
theorem isLinearStratum_nodeMap (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (hn : 1 ≤ n) (hg : 2 < 2 * g + n) :
    IsLinearStratum (nodeMap M h h') (M.toModularGluingData.boundary g n)ᶜ (3 * g + n - 3) 1 ∧
      IsOpen (M.toModularGluingData.boundary g n)ᶜ ∧ T2Space (M.space g n) ∧
        Small.{0} (M.space g n) := by
  obtain ⟨e, hrel, hsep, hnonsep, -⟩ := hM
  have := t2Space g n
  have := small_moduli hg
  have hbd : ∀ (g n : ℕ) (x : M.space g n) (C : StableNodalCurve g n), .mk C = e g n x →
      (x ∈ M.toModularGluingData.boundary g n ↔ C.nodes ≠ 0) := fun g n x C hC => by
    rw [(e g n).eq_symm_apply.2 hC.symm]
    exact ⟨nodes_ne_zero_of_mem_boundary M e hrel hsep hnonsep,
      mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep C⟩
  have hrange : ∀ (x : M.space g n), x ∈ range (nodeMap M h h') ↔
      ∃ (A : StableNodalCurve g₁ (n₁ + 1)) (B : StableNodalCurve g₂ (n₂ + 1)),
        A.nodes = 0 ∧ B.nodes = 0 ∧ glueSepMap h h' (.mk A, .mk B) = e g n x := by
    intro x
    constructor
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
      obtain ⟨A, hA⟩ := exists_mk_eq (e _ _ a)
      obtain ⟨B, hB⟩ := exists_mk_eq (e _ _ b)
      refine ⟨A, B, not_not.1 fun h0 => ha ((hbd _ _ a A hA).2 h0),
        not_not.1 fun h0 => hb ((hbd _ _ b B hB).2 h0), ?_⟩
      rw [hA, hB]
      exact (glueSep_eq_glueSepMap hsep g₁ n₁ g₂ n₂ g n h h' a b).symm
    · rintro ⟨A, B, hA, hB, hx⟩
      refine ⟨(⟨(e _ _).symm (.mk A), fun hb =>
          (hbd _ _ _ A ((e _ _).apply_symm_apply _).symm).1 hb hA⟩,
        ⟨(e _ _).symm (.mk B), fun hb =>
          (hbd _ _ _ B ((e _ _).apply_symm_apply _).symm).1 hb hB⟩), (e g n).injective ?_⟩
      refine (glueSep_eq_glueSepMap hsep g₁ n₁ g₂ n₂ g n h h' _ _).trans ?_
      change glueSepMap h h' (e _ _ ((e _ _).symm _), e _ _ ((e _ _).symm _)) = _
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hx]
  have hnode : ∀ (x : M.space g n) (C : StableNodalCurve g n), .mk C = e g n x →
      x ∈ range (nodeMap M h h') → C.nodes = 1 := fun x C hC hx => by
    obtain ⟨A, B, hA, hB, hAB⟩ := (hrange x).1 hx
    exact nodes_eq_one_of_mk_eq_glueSepMap hA hB (hC.trans hAB.symm)
  have hW : (M.toModularGluingData.boundary g n)ᶜ =
      e g n ⁻¹' {x | ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ .mk C = x} := by
    ext x
    obtain ⟨C, hC⟩ := exists_mk_eq (e g n x)
    rw [mem_compl_iff, hbd g n x C hC, not_not]
    exact ⟨fun h0 => ⟨C, h0, hC⟩, fun ⟨C', h0, hC'⟩ =>
      (nodes_eq_of_mk_eq_mk (hC.trans hC'.symm)).trans h0⟩
  refine ⟨⟨?_, fun x hx => ?_⟩, hW ▸ isOpen_smooth.preimage (e g n).continuous,
    (e g n).symm.t2Space, small_of_injective (e g n).injective⟩
  · refine disjoint_left.2 fun x hx hxW => hxW ?_
    obtain ⟨C, hC⟩ := exists_mk_eq (e g n x)
    exact (hbd g n x C hC).2 (by rw [hnode x C hC hx]; exact one_ne_zero)
  obtain ⟨C, hC⟩ := exists_mk_eq (e g n x)
  obtain ⟨A, B, hA, hB, hAB⟩ := (hrange x).1 hx
  have h1 := hnode x C hC hx
  obtain ⟨c, ℓ, hc0, -, -, -, hℓ, -, hnodes, -⟩ := exists_nodeChart hg C
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    (eventually_exists_glueSepMap_eq h h' hn hA hB)
  obtain ⟨c', he, hsrc, hc'⟩ := c.exists_restrict hUo (by rwa [hc0, hC, ← hAB])
  let k : Fin C.nodes := ⟨0, by omega⟩
  have hk : ∀ j : Fin C.nodes, j = k := fun j =>
    Fin.ext (by have := j.isLt; simp only [k]; omega)
  refine ⟨c'.mapHomeomorph (e g n).symm, ContinuousLinearMap.pi fun _ => ℓ k, ?_, fun a => ?_,
    ?_, fun v hv => ?_⟩
  · change (e g n).symm (c'.toFun 0) = x
    rw [he, hc0, hC, Homeomorph.symm_apply_apply]
  · obtain ⟨v, hv⟩ := hℓ fun _ => a 0
    exact ⟨v, funext fun i => by simpa [Subsingleton.elim i 0] using congrFun hv k⟩
  all_goals
    have key : ∀ v ∈ c'.source, ∀ D, StableNodalCurve.Moduli.mk D = c.toFun v →
        ((ℓ k v = 0 → (e g n).symm (c.toFun v) ∈ range (nodeMap M h h')) ∧
          (ℓ k v ≠ 0 → D.nodes = 0) ∧ (ℓ k v = 0 → D.nodes = 1)) := fun v hv D hD => by
      have hD1 : ℓ k v = 0 → D.nodes = 1 := fun h0 => by
        rw [hnodes v (hsrc hv) D hD]
        exact Nat.card_eq_one_iff_exists.2 ⟨⟨k, h0⟩, fun j => Subtype.ext (hk j.1)⟩
      refine ⟨fun h0 => (hrange _).2 ?_, fun h0 => ?_, hD1⟩
      · obtain ⟨A', B', hA', hB', hA'B'⟩ := hU _ (hc' ⟨v, hv, congrFun he v⟩) D (hD1 h0) hD
        exact ⟨A', B', hA', hB', hA'B'.trans ((e g n).apply_symm_apply _).symm⟩
      · rw [hnodes v (hsrc hv) D hD]
        have : IsEmpty {j // ℓ j v = 0} := ⟨fun j => h0 (by simpa [hk j.1] using j.2)⟩
        exact Nat.card_of_isEmpty
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨D, hD⟩ := exists_mk_eq (c.toFun v)
    change (e g n).symm (c'.toFun v) ∈ _
    rw [he]
    obtain ⟨h0, hne, -⟩ := key v hv D hD
    rcases eq_or_ne (ℓ k v) 0 with hv0 | hv0
    · exact Or.inr (h0 hv0)
    · exact Or.inl fun hb =>
        (hbd g n _ D (by rw [Homeomorph.apply_symm_apply]; exact hD)).1 hb (hne hv0)
  · obtain ⟨D, hD⟩ := exists_mk_eq (c.toFun v)
    change (e g n).symm (c'.toFun v) ∈ _ ↔ _
    rw [he]
    obtain ⟨h0, hne, -⟩ := key v hv D hD
    refine ⟨fun hv' => ?_, fun hv' => h0 (congrFun hv' 0)⟩
    by_contra hv0
    have := hnode _ D (by rw [Homeomorph.apply_symm_apply]; exact hD) hv'
    have hne' : ℓ k v ≠ 0 := fun h => hv0 (funext fun _ => h)
    rw [hne hne'] at this
    exact zero_ne_one this

/-- **Divisibility at a separating node**: a class vanishing on the smooth curves restricts to
the gluings of two smooth curves as a multiple of `ψ' + ψ''`, given the Euler class of the
stratum. -/
theorem exists_mul_of_separatingNode (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (hn : 1 ≤ n) (hg : 2 < 2 * g + n)
    (hE : HasEulerClass (nodeMap M h h') (M.toModularGluingData.boundary g n)ᶜ 1
      (nodeEuler M g₁ n₁ g₂ n₂))
    (hinj : IsInjectiveMulAt (nodeEuler M g₁ n₁ g₂ n₂) 0) {q : ℕ}
    {z : ComplexCohomology (M.space g n)} (hz : IsPureDegree q z)
    (hzW : ComplexCohomology.pullback (smoothInclusion M g n) z = 0) :
    ∃ y, IsPureDegree (q - 2) y ∧
      ComplexCohomology.pullback (nodeMap M h h') z = nodeEuler M g₁ n₁ g₂ n₂ * y := by
  obtain ⟨hL, hW, hT2, hsmall⟩ := isLinearStratum_nodeMap hM h h' hn hg
  exact exists_mul_of_stratum hL hW hE hinj hz hzW

end StableMappingClass.Recon
