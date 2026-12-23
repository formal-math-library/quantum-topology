/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumRep.AnalyticSections.ModuliSections

/-!
# Holomorphic sections over the whole moduli space

The fibres of the Verlinde bundle consist of sections over the irreducible classes.  These are dense
in the moduli space, so that each section has one continuous extension.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_extension`: each holomorphic section extends in one way.
-/

noncomputable section

open FlatConnection
open scoped MatrixGroups

namespace QuantumRep.SUn.QuantumModuli

/-- **Holomorphic sections extend** to the whole moduli space, and the extensions depend linearly
on them. -/
theorem exists_extension {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (k : ℕ+)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∃ E : Q.verlindeFibre k h hh →ₗ[ℂ] Q.Total → ℂ,
      (∀ f (p : Q.CircleBundle), E f p.1 = f.1 p) ∧ Set.range E = Q.globalSections k h hh := by
  choose F hF hFf using fun f : Q.verlindeFibre k h hh => f.2.2.2
  have key {f : Q.verlindeFibre k h hh} {G : Q.Total → ℂ} (hG : Continuous G)
      (hGf : ∀ p : Q.CircleBundle, G p.1 = f.1 p) : F f = G :=
    (hF f).ext_on Q.dense_preimage_irreducibleModuli hG fun p hp =>
      (hFf f ⟨p, hp⟩).trans (hGf ⟨p, hp⟩).symm
  refine ⟨{ toFun := F, map_add' := fun f f' => ?_, map_smul' := fun c f => ?_ }, hFf, ?_⟩
  · exact key ((hF f).add (hF f')) fun p => congrArg₂ (· + ·) (hFf f p) (hFf f' p)
  · exact key ((hF f).const_smul c) fun p => congrArg (c • ·) (hFf f p)
  · ext G
    refine ⟨?_, fun hG => ⟨⟨_, hG.2⟩, key hG.1 fun _ => rfl⟩⟩
    rintro ⟨f, rfl⟩
    exact ⟨hF f, (congrArg (· ∈ Q.verlindeFibre k h hh) (funext (hFf f))).mpr f.2⟩

end QuantumRep.SUn.QuantumModuli

end
