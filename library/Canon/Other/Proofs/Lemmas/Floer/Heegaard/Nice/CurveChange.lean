import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Assembly
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMove

/-!
# Systems reached from a diagram, with further base points

The systems on the surface of a pointed diagram which are reached from it by beta moves and miss
given further points form a class closed under fingers in charts free of all the points. Their
systems compose along successive changes of curves.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.IsBetaMove.isIsotopyOrHandleslide`;
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.isNice_of_addBases`;
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.isNice_addBases_of_eq_zero`;
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_fingerMove_addBases`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

open CurveSystem

variable {H H' : PointedHeegaardDiagram}

theorem IsBetaMove.isIsotopyOrHandleslide (h : H.IsBetaMove H') : H.IsIsotopyOrHandleslide H' :=
  h.imp fun _ ⟨hc, _, hm⟩ => ⟨hc, hm⟩

theorem reflTransGen_isIsotopyOrHandleslide (h : Relation.ReflTransGen IsBetaMove H H') :
    Relation.ReflTransGen IsIsotopyOrHandleslide H H' :=
  Relation.ReflTransGen.mono (fun _ _ => IsBetaMove.isIsotopyOrHandleslide) _ _ h

/-- A diagram is itself a change of its curves. -/
theorem isCurveChange_self (H : PointedHeegaardDiagram) : H.IsCurveChange H.curves H :=
  ⟨H.alpha_circle, H.beta_circle, H.alpha_disjoint, H.beta_disjoint, H.isTransverse,
    H.base_mem_complement, H.existsUnique_base_alpha, H.existsUnique_base_beta, rfl⟩

/-- Without further points the system with further points is nice only if the system is. -/
theorem isNice_of_addBases {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1)
      H.numBasepoints} (h : (c.addBases (Fin.elim0 : Fin 0 → H.surface)).IsNice H.orientation) :
    c.IsNice H.orientation := fun R hR =>
  h R fun i => by
    show Fin.append c.base Fin.elim0 i ∉ _
    rw [Fin.append_elim0]
    exact hR _

/-- A diagram without circles is nice, also with further base points: each region has one of
its own. -/
theorem isNice_addBases_of_eq_zero (H : PointedHeegaardDiagram)
    (hm : H.genus + H.numBasepoints - 1 = 0) {l : ℕ} (z : Fin l → H.surface) :
    (H.curves.addBases z).IsNice H.orientation := by
  intro R hR
  obtain ⟨⟨x, hxc⟩, rfl⟩ := ConnectedComponents.surjective_coe R
  have hu : ∀ y : H.surface, y ∈ (H.curves.alphaUnion)ᶜ ∧ y ∈ H.curves.complement := fun y => by
    simp only [complement, alphaUnion, betaUnion, mem_compl_iff, mem_union, mem_iUnion,
      not_or, not_exists]
    exact ⟨fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega),
      fun i => absurd i.2 (by omega)⟩
  obtain ⟨i, hi⟩ := (H.existsUnique_base_alpha x (hu x).1).exists
  refine absurd ?_ (hR (Fin.castAdd l i))
  show Fin.append H.curves.base z _ ∈ _
  rw [Fin.append_left]
  exact subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn
    (fun y _ => (hu y).2) (mem_connectedComponentIn (hu x).1) (mem_regionSet.2 ⟨hxc, rfl⟩) hi

/-- A finger in a chart free of the base points and of further points, on a system reached from a
diagram by beta moves, gives another one, by an isotopy of the surface. -/
theorem exists_fingerMove_addBases {l : ℕ} {z : Fin l → H.surface}
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    (hz : ∀ i, z i ∈ c.complement) (hc : H.IsCurveChange c H')
    (χ : (c.addBases z).FingerChart H.orientation) :
    ∃ (d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints)
      (H'' : PointedHeegaardDiagram) (f : H.surface → H.surface),
      (∀ i, z i ∈ d.complement) ∧ H.IsCurveChange d H'' ∧
        (Relation.ReflTransGen IsBetaMove H H' → Relation.ReflTransGen IsBetaMove H H'') ∧
        χ.IsFingered (d.addBases z) ∧
        IsIsotopicToIdIn (𝓡 2) χ.chart.source f ∧ ∀ i, d.beta i = f '' c.beta i := by
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, hwα, hwβ, rfl⟩ := hc
  let χ₀ : c.FingerChart H.orientation :=
    ⟨χ.chart, χ.isPositive, χ.target_eq,
      fun i => by simpa [addBases, CurveSystem.base_triple] using χ.base_notMem (Fin.castAdd l i),
      χ.alpha_iff, χ.beta_iff⟩
  obtain ⟨d, H'', f, ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', hd⟩, hmove, hf, hΦ⟩ :=
    exists_fingerMove { H with
      curves := c
      alpha_circle := hα
      beta_circle := hβ
      alpha_disjoint := hαd
      beta_disjoint := hβd
      isTransverse := ht
      base_mem_complement := hw
      existsUnique_base_alpha := hwα
      existsUnique_base_beta := hwβ } χ₀
  have hzχ : ∀ i, z i ∉ χ.chart.source := fun i => by
    simpa [addBases, CurveSystem.base_triple] using χ.base_notMem (Fin.natAdd H.numBasepoints i)
  refine ⟨d, H'', f, fun i => ?_, ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', hd⟩,
    fun hr => hr.tail hmove, ⟨hf.alpha_eq, ?_, hf.beta_iff, hf.eventually_beta_iff⟩, hΦ⟩
  · have h := (hf.eventually_betaUnion_iff (hzχ i)).self_of_nhds
    have hz' := hz i
    simp only [complement, mem_compl_iff, mem_union] at hz' ⊢
    rwa [hf.alphaUnion_eq, h]
  · show Fin.append d.base z = Fin.append c.base z
    rw [show d.base = c.base from hf.base_eq]

end Canon.Floer.Heegaard.PointedHeegaardDiagram

end
