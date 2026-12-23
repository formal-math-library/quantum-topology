import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.MainEquivalence.DeepBundles.SectionMaps

/-!
# Families of torsors that come from the Levi subgroup

Let `P → M` be a retraction of affine groups. A family of torsors under `P` on a two-chart curve is
given by its family of torsors under `M` and a twisted point over the overlap. It has a reduction to
`M` exactly when this point is a product of twisted points over the charts.

## Main definitions and results

* `LanglandsSpectral.FamilyAlong.map`: the base change of a reduction.
* `LanglandsSpectral.exists_familyAlong_iff`
-/

noncomputable section

universe u

open HopfAlgebra ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {i : H →ₐc[k] L} {r : L →ₐc[k] H}

/-- The base change of a reduction of a family. -/
def FamilyAlong.map {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] {f : R →ₐ[k] R'} {E : TwoChartTorsor H C R} {V : TwoChartTorsor L C R}
    {E' : TwoChartTorsor H C R'} {V' : TwoChartTorsor L C R'} (v : FamilyAlong i E V)
    (a : TwoChartTorsor.Hom f E E') (b : TwoChartTorsor.Hom f V V') : FamilyAlong i E' V' where
  hom₀ := v.hom₀.map a.hom₀ b.hom₀
  hom₁ := v.hom₁.map a.hom₁ b.hom₁
  hom := v.hom.map a.homOverlap b.homOverlap
  comm₀ := by
    have h : (v.hom₀.map a.hom₀ b.hom₀).map E'.ι₀ V'.ι₀ = v.hom.map a.homOverlap b.homOverlap := by
      rw [HomAlong.map_map (c := E.ι₀) (c' := a.homOverlap) (d := V.ι₀) (d' := b.homOverlap)
        a.comm₀.symm b.comm₀.symm, HomAlong.map_eq v.comm₀]
    exact h ▸ HomAlong.map_comp ..
  comm₁ := by
    have h : (v.hom₁.map a.hom₁ b.hom₁).map E'.ι₁ V'.ι₁ = v.hom.map a.homOverlap b.homOverlap := by
      rw [HomAlong.map_map (c := E.ι₁) (c' := a.homOverlap) (d := V.ι₁) (d' := b.homOverlap)
        a.comm₁.symm b.comm₁.symm, HomAlong.map_eq v.comm₁]
    exact h ▸ HomAlong.map_comp ..

/-- Twisted points do not change composites with maps along the retraction. -/
theorem HomAlong.move_comp_apply {A : Type u} [CommRing A] [Algebra k A] {E : AffineTorsor k H A}
    {F V : AffineTorsor k L A} (τ : HomAlong i (AlgHom.id k A) E F) (s : twistedPoints i r F)
    {χ : A →ₐ[k] A} (h : HomAlong r χ V E) :
    (τ.move s).toAlgHom.comp h.toAlgHom = τ.toAlgHom.comp h.toAlgHom := by
  rw [move_toAlgHom, h.act_comp, s.2.1, V.act_one]

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {E : TwoChartTorsor H C R}
  {F : TwoChartTorsor L C R} [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]

/-- A family with sections over the charts has a reduction to its family for the quotient group. -/
theorem exists_familyAlong_comp_eq_id (hir : ∀ x, i (r x) = x)
    {τ₀ : HomAlong i (AlgHom.id k _) E.P₀ F.P₀} {τ₁ : HomAlong i (AlgHom.id k _) E.P₁ F.P₁}
    {s : twistedPoints i r F.P} (h : (τ₀.map E.ι₀ F.ι₀).move s = τ₁.map E.ι₁ F.ι₁) :
    ∃ g : FamilyAlong r F E, τ₀.toAlgHom.comp g.hom₀.toAlgHom = AlgHom.id k _ ∧
      τ₁.toAlgHom.comp g.hom₁.toAlgHom = AlgHom.id k _ ∧
      (τ₀.map E.ι₀ F.ι₀).toAlgHom.comp g.hom.toAlgHom = AlgHom.id k _ := by
  obtain ⟨g₀, e₀⟩ := τ₀.exists_comp_eq_id hir
  obtain ⟨g₁, e₁⟩ := τ₁.exists_comp_eq_id hir
  obtain ⟨g, e⟩ := (τ₀.map E.ι₀ F.ι₀).exists_comp_eq_id hir
  refine ⟨⟨g₀, g₁, g, ?_, ?_⟩, e₀, e₁, e⟩
  · refine (τ₀.map E.ι₀ F.ι₀).toAlgHom_eq_of_comp_eq
      (p := g.compHom F.ι₀ (χ := (C.res₀ R).restrictScalars k) fun _ ↦ rfl)
      (q := g₀.homComp E.ι₀ (χ := (C.res₀ R).restrictScalars k) fun _ ↦ rfl) ?_
    change (τ₀.map E.ι₀ F.ι₀).toAlgHom.comp (g.toAlgHom.comp F.ι₀.toAlgHom) =
      (τ₀.map E.ι₀ F.ι₀).toAlgHom.comp (E.ι₀.toAlgHom.comp g₀.toAlgHom)
    rw [← AlgHom.comp_assoc, e, AlgHom.id_comp, ← AlgHom.comp_assoc, HomAlong.map_comp,
      AlgHom.comp_assoc, e₀, AlgHom.comp_id]
  · refine (τ₁.map E.ι₁ F.ι₁).toAlgHom_eq_of_comp_eq
      (p := g.compHom F.ι₁ (χ := (C.res₁ R).restrictScalars k) fun _ ↦ rfl)
      (q := g₁.homComp E.ι₁ (χ := (C.res₁ R).restrictScalars k) fun _ ↦ rfl) ?_
    change (τ₁.map E.ι₁ F.ι₁).toAlgHom.comp (g.toAlgHom.comp F.ι₁.toAlgHom) =
      (τ₁.map E.ι₁ F.ι₁).toAlgHom.comp (E.ι₁.toAlgHom.comp g₁.toAlgHom)
    rw [← AlgHom.comp_assoc, ← h, HomAlong.move_comp_apply, e, AlgHom.id_comp, h,
      ← AlgHom.comp_assoc, HomAlong.map_comp, AlgHom.comp_assoc, e₁, AlgHom.comp_id]

/-- **A family of torsors has a reduction to the Levi subgroup** exactly when its twisted point over
the overlap is a product of twisted points over the charts. -/
theorem exists_familyAlong_iff (hir : ∀ x, i (r x) = x)
    {τ₀ : HomAlong i (AlgHom.id k _) E.P₀ F.P₀} {τ₁ : HomAlong i (AlgHom.id k _) E.P₁ F.P₁}
    {s : twistedPoints i r F.P} (h : (τ₀.map E.ι₀ F.ι₀).move s = τ₁.map E.ι₁ F.ι₁) :
    (∃ V, Nonempty (FamilyAlong i E V)) ↔
      ∃ (p : twistedPoints i r F.P₀) (q : twistedPoints i r F.P₁),
        mapTwisted F.ι₀ p * s = mapTwisted F.ι₁ q := by
  refine ⟨fun ⟨V, ⟨σ⟩⟩ ↦ ?_, fun ⟨p, q, e⟩ ↦ ?_⟩
  · obtain ⟨g, e₀, e₁, e⟩ := exists_familyAlong_comp_eq_id hir h
    -- The two reductions have isomorphic families for the quotient group.
    let m : TwoChartTorsor.Hom (AlgHom.id k R) F V :=
      ⟨σ.hom₀.toAlgHom.comp g.hom₀.toAlgHom, σ.hom₁.toAlgHom.comp g.hom₁.toAlgHom,
        σ.hom.toAlgHom.comp g.hom.toAlgHom, fun b ↦ by simp [HomAlong.map_algebraMap],
        fun b ↦ by simp [HomAlong.map_algebraMap], fun b ↦ by simp [HomAlong.map_algebraMap],
        HomAlong.isEquivariant_comp hir _ _, HomAlong.isEquivariant_comp hir _ _,
        HomAlong.isEquivariant_comp hir _ _,
        by rw [AlgHom.comp_assoc, g.comm₀, ← AlgHom.comp_assoc, σ.comm₀, AlgHom.comp_assoc],
        by rw [AlgHom.comp_assoc, g.comm₁, ← AlgHom.comp_assoc, σ.comm₁, AlgHom.comp_assoc]⟩
    obtain ⟨n, ⟨n₀, n₁, n'⟩, -⟩ := m.exists_inverse
    let σ₀ : HomAlong i (AlgHom.id k _) E.P₀ F.P₀ := σ.hom₀.homComp n.hom₀ fun _ ↦ by simp
    let σ₁ : HomAlong i (AlgHom.id k _) E.P₁ F.P₁ := σ.hom₁.homComp n.hom₁ fun _ ↦ by simp
    let σ' : HomAlong i (AlgHom.id k _) E.P F.P := σ.hom.homComp n.homOverlap fun _ ↦ by simp
    obtain ⟨p, hp, -⟩ := g.hom₀.existsUnique_move_eq e₀ (σ' := σ₀) n₀
    obtain ⟨q, hq, -⟩ := g.hom₁.existsUnique_move_eq e₁ (σ' := σ₁) n₁
    have h₀ : σ₀.map E.ι₀ F.ι₀ = σ' := HomAlong.map_eq (by
      change (n.map.comp σ.hom.toAlgHom).comp E.ι₀.toAlgHom =
        F.ι₀.toAlgHom.comp (n.map₀.comp σ.hom₀.toAlgHom)
      rw [AlgHom.comp_assoc, σ.comm₀, ← AlgHom.comp_assoc, n.comm₀, AlgHom.comp_assoc])
    have h₁ : σ₁.map E.ι₁ F.ι₁ = σ' := HomAlong.map_eq (by
      change (n.map.comp σ.hom.toAlgHom).comp E.ι₁.toAlgHom =
        F.ι₁.toAlgHom.comp (n.map₁.comp σ.hom₁.toAlgHom)
      rw [AlgHom.comp_assoc, σ.comm₁, ← AlgHom.comp_assoc, n.comm₁, AlgHom.comp_assoc])
    have key : mapTwisted F.ι₀ p = s * mapTwisted F.ι₁ q :=
      (g.hom.existsUnique_move_eq e (σ' := σ') n').unique
        (by rw [← HomAlong.map_move, hp, h₀])
        (by rw [HomAlong.move_mul, h, ← HomAlong.map_move, hq, h₁])
    exact ⟨p⁻¹, q⁻¹, by rw [map_inv, map_inv, key, mul_inv_rev, inv_mul_cancel_right]⟩
  · have h' : (τ₀.move p⁻¹).map E.ι₀ F.ι₀ = (τ₁.move q⁻¹).map E.ι₁ F.ι₁ := by
      rw [HomAlong.map_move, HomAlong.map_move, ← h, ← HomAlong.move_mul, map_inv, map_inv, ← e,
        mul_inv_rev, mul_inv_cancel_left]
    exact ⟨F, ⟨τ₀.move p⁻¹, τ₁.move q⁻¹, (τ₀.move p⁻¹).map E.ι₀ F.ι₀, HomAlong.map_comp .., by
      rw [h']
      exact HomAlong.map_comp ..⟩⟩

end LanglandsSpectral
