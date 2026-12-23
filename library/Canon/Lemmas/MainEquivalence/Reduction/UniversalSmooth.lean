import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalFamily
import Canon.Lemmas.MainEquivalence.Reduction.ThickeningLifts

/-!
# Universal families over smooth families are smooth

Let `P → M` be a map of affine algebraic groups. If a family of torsors under `M` on a curve is
smooth over the stack of `M`-torsors, then the universal family of `P`-torsors with this family of
`M`-torsors is smooth over the stack of `P`-torsors.

## Main results

* `LanglandsSpectral.ChartFamily.hasThickeningLifts_of_universal`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {C : TwoChartCurve k} {r : L →ₐc[k] H}

/-- A map of families followed by a reduction. -/
def FamilyAlong.mapAlong {B : CommAlgCat.{u} k} {V : TwoChartTorsor L C B}
    {E : TwoChartTorsor H C B} (v : FamilyAlong r V E) {F : ChartFamily L C} (g : F ⟶ ⟨B, V⟩) :
    ChartFamily.MapAlong r F ⟨B, E⟩ where
  base := g.base
  map :=
    { hom₀ := v.hom₀.compHom g.map.hom₀ fun _ ↦ rfl
      hom₁ := v.hom₁.compHom g.map.hom₁ fun _ ↦ rfl
      hom := v.hom.compHom g.map.homOverlap fun _ ↦ rfl
      comm₀ := by
        show (v.hom.toAlgHom.comp g.map.map).comp _ =
          AlgHom.comp _ (v.hom₀.toAlgHom.comp g.map.map₀)
        rw [AlgHom.comp_assoc, g.map.comm₀, ← AlgHom.comp_assoc, v.comm₀, AlgHom.comp_assoc]
      comm₁ := by
        show (v.hom.toAlgHom.comp g.map.map).comp _ =
          AlgHom.comp _ (v.hom₁.toAlgHom.comp g.map.map₁)
        rw [AlgHom.comp_assoc, g.map.comm₁, ← AlgHom.comp_assoc, v.comm₁, AlgHom.comp_assoc] }

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]

/-- Maps to a reduction factor uniquely through the induced torsor. -/
theorem HomAlong.existsUnique_factor {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] {V : AffineTorsor k L B} {E : AffineTorsor k H B}
    (v : HomAlong r (AlgHom.id k B) V E) {χ : A →ₐ[k] B} {F : AffineTorsor k L A}
    (κ : HomAlong r χ F E) :
    ∃! g : AffineTorsor.Hom χ F V, v.toAlgHom.comp g.toAlgHom = κ.toAlgHom := by
  let b := F.baseChangeHom χ
  obtain ⟨κ', h', -⟩ := existsUnique_extend b (χ := AlgHom.id k B) (χ' := χ) (fun _ ↦ rfl) κ
  obtain ⟨g, hg, hu⟩ := κ'.existsUnique_hom v (AffineTorsor.Hom.id E)
  replace hg : v.toAlgHom.comp g.toAlgHom = κ'.toAlgHom := hg
  refine ⟨g.comp b fun _ ↦ rfl, ?_, fun f hf ↦ ?_⟩
  · show v.toAlgHom.comp (g.toAlgHom.comp b.toAlgHom) = _
    rw [← AlgHom.comp_assoc, hg, h']
  · obtain ⟨f', h, -⟩ := b.existsUnique_extend (χ := AlgHom.id k B) (χ' := χ) (fun _ ↦ rfl) f
    have h1 : v.toAlgHom.comp f'.toAlgHom = κ'.toAlgHom := by
      refine algHom_ext_of_hom b (fun x ↦ ?_) ?_
      · simp [f'.map_algebraMap, HomAlong.map_algebraMap]
      · rw [AlgHom.comp_assoc, h, hf, h']
    rw [← hu f' h1]
    exact AffineTorsor.Hom.ext h.symm

/-- Maps of families to a reduction factor through the induced family. -/
theorem FamilyAlong.exists_mapAlong_eq {B : CommAlgCat.{u} k} {V : TwoChartTorsor L C B}
    {E : TwoChartTorsor H C B} (v : FamilyAlong r V E) {F : ChartFamily L C}
    (κ : ChartFamily.MapAlong r F ⟨B, E⟩) : ∃ g : F ⟶ ⟨B, V⟩, v.mapAlong g = κ := by
  obtain ⟨g₀, h₀, -⟩ := v.hom₀.existsUnique_factor κ.map.hom₀
  obtain ⟨g₁, h₁, -⟩ := v.hom₁.existsUnique_factor κ.map.hom₁
  obtain ⟨g, h, -⟩ := v.hom.existsUnique_factor κ.map.hom
  have c₀ : g.toAlgHom.comp F.family.ι₀.toAlgHom = V.ι₀.toAlgHom.comp g₀.toAlgHom := by
    let χ := (Algebra.TensorProduct.map κ.base.hom (AlgHom.id k C.A)).comp
      ((C.res₀ F.base).restrictScalars k)
    have h' := (v.hom.existsUnique_factor
      (κ.map.hom.compHom F.family.ι₀ (χ := χ) fun _ ↦ rfl)).unique
      (y₁ := g.comp F.family.ι₀ fun _ ↦ rfl)
      (y₂ := V.ι₀.comp g₀ fun x ↦ TwoChartTorsor.map_res C.i₀ κ.base.hom x) ?_ ?_
    · exact congrArg AffineTorsor.Hom.toAlgHom h'
    · show v.hom.toAlgHom.comp (g.toAlgHom.comp F.family.ι₀.toAlgHom) = _
      rw [← AlgHom.comp_assoc, h]
      rfl
    · show v.hom.toAlgHom.comp (V.ι₀.toAlgHom.comp g₀.toAlgHom) =
        κ.map.hom.toAlgHom.comp F.family.ι₀.toAlgHom
      rw [← AlgHom.comp_assoc, v.comm₀, AlgHom.comp_assoc, h₀, κ.map.comm₀]
  have c₁ : g.toAlgHom.comp F.family.ι₁.toAlgHom = V.ι₁.toAlgHom.comp g₁.toAlgHom := by
    let χ := (Algebra.TensorProduct.map κ.base.hom (AlgHom.id k C.A)).comp
      ((C.res₁ F.base).restrictScalars k)
    have h' := (v.hom.existsUnique_factor
      (κ.map.hom.compHom F.family.ι₁ (χ := χ) fun _ ↦ rfl)).unique
      (y₁ := g.comp F.family.ι₁ fun _ ↦ rfl)
      (y₂ := V.ι₁.comp g₁ fun x ↦ TwoChartTorsor.map_res C.i₁ κ.base.hom x) ?_ ?_
    · exact congrArg AffineTorsor.Hom.toAlgHom h'
    · show v.hom.toAlgHom.comp (g.toAlgHom.comp F.family.ι₁.toAlgHom) = _
      rw [← AlgHom.comp_assoc, h]
      rfl
    · show v.hom.toAlgHom.comp (V.ι₁.toAlgHom.comp g₁.toAlgHom) =
        κ.map.hom.toAlgHom.comp F.family.ι₁.toAlgHom
      rw [← AlgHom.comp_assoc, v.comm₁, AlgHom.comp_assoc, h₁, κ.map.comm₁]
  exact ⟨⟨κ.base, ⟨g₀.toAlgHom, g₁.toAlgHom, g.toAlgHom, g₀.map_algebraMap, g₁.map_algebraMap,
    g.map_algebraMap, g₀.isEquivariant, g₁.isEquivariant, g.isEquivariant, c₀, c₁⟩⟩,
    ChartFamily.MapAlong.ext_of_eq rfl h₀ h₁⟩

/-- Induced families exist along every map of affine algebraic groups. -/
theorem nonempty_familyAlong {R : Type u} [CommRing R] [Algebra k R] (r : L →ₐc[k] H)
    (E : TwoChartTorsor H C R) : ∃ V : TwoChartTorsor L C R, Nonempty (FamilyAlong r V E) := by
  obtain ⟨V₀, ⟨v₀⟩⟩ := exists_homAlong r E.P₀
  obtain ⟨V₁, ⟨v₁⟩⟩ := exists_homAlong r E.P₁
  obtain ⟨V, ⟨v⟩⟩ := exists_homAlong r E.P
  obtain ⟨ι₀, h₀, -⟩ := v₀.existsUnique_hom v E.ι₀
  obtain ⟨ι₁, h₁, -⟩ := v₁.existsUnique_hom v E.ι₁
  exact ⟨⟨V₀, V₁, V, ι₀, ι₁⟩, ⟨⟨v₀, v₁, v, h₀, h₁⟩⟩⟩

/-- **The universal family over a smooth family is smooth.** -/
theorem ChartFamily.hasThickeningLifts_of_universal {F : ChartFamily L C}
    (hF : F.family.HasThickeningLifts) {E : ChartFamily H C} (κ : MapAlong r F E)
    (hκ : ∀ (D : ChartFamily H C) (κ' : MapAlong r F D), ∃! f : E ⟶ D, κ.comp f = κ') :
    E.family.HasThickeningLifts := by
  intro B B₀ _ _ _ _ p hp sq E' E₀ q φ₀ f
  obtain ⟨V, ⟨v⟩⟩ := nonempty_familyAlong r E'
  obtain ⟨V₀, ⟨v₀⟩⟩ := nonempty_familyAlong r E₀
  let D : ChartFamily H C := ⟨CommAlgCat.of k B, E'⟩
  let D₀ : ChartFamily H C := ⟨CommAlgCat.of k B₀, E₀⟩
  let q' : D ⟶ D₀ := ⟨CommAlgCat.ofHom p, q⟩
  let f' : E ⟶ D₀ := ⟨CommAlgCat.ofHom φ₀, f⟩
  let W : ChartFamily L C := ⟨CommAlgCat.of k B, V⟩
  let W₀ : ChartFamily L C := ⟨CommAlgCat.of k B₀, V₀⟩
  -- the map of families for the quotient group
  obtain ⟨w, hw⟩ := v₀.exists_mapAlong_eq (F := W) ((v.mapAlong (𝟙 W)).comp q')
  obtain ⟨g₀, hg₀⟩ := v₀.exists_mapAlong_eq (κ.comp f')
  have hwp : w.base.hom = p := congrArg (fun x ↦ CommAlgCat.Hom.hom (MapAlong.base x)) hw
  obtain ⟨ψ, G, hψ, hG⟩ := hF w.base.hom (hwp ▸ hp) (hwp ▸ sq) V V₀ w.map g₀.base.hom g₀.map
  let G' : F ⟶ W := ⟨CommAlgCat.ofHom ψ, G⟩
  obtain ⟨a, ha, -⟩ := hκ D (v.mapAlong G')
  have h : a ≫ q' = f' := by
    simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hG
    refine (hκ D₀ (κ.comp f')).unique ?_ rfl
    rw [← hg₀]
    have a₀ : a.map.map₀.comp κ.map.hom₀.toAlgHom = v.hom₀.toAlgHom.comp G.map₀ :=
      congrArg (fun x ↦ x.map.hom₀.toAlgHom) ha
    have a₁ : a.map.map₁.comp κ.map.hom₁.toAlgHom = v.hom₁.toAlgHom.comp G.map₁ :=
      congrArg (fun x ↦ x.map.hom₁.toAlgHom) ha
    have w₀ : v₀.hom₀.toAlgHom.comp w.map.map₀ = q.map₀.comp v.hom₀.toAlgHom :=
      congrArg (fun x ↦ x.map.hom₀.toAlgHom) hw
    have w₁ : v₀.hom₁.toAlgHom.comp w.map.map₁ = q.map₁.comp v.hom₁.toAlgHom :=
      congrArg (fun x ↦ x.map.hom₁.toAlgHom) hw
    refine MapAlong.ext_of_eq (CommAlgCat.hom_ext ?_) ?_ ?_
    · refine Eq.trans ?_ hψ
      rw [hwp]
      exact congrArg (fun x ↦ p.comp (CommAlgCat.Hom.hom (MapAlong.base x))) ha
    · show (q.map₀.comp a.map.map₀).comp κ.map.hom₀.toAlgHom = v₀.hom₀.toAlgHom.comp g₀.map.map₀
      rw [AlgHom.comp_assoc, a₀, ← AlgHom.comp_assoc, ← w₀, AlgHom.comp_assoc]
      exact congrArg _ hG.1
    · show (q.map₁.comp a.map.map₁).comp κ.map.hom₁.toAlgHom = v₀.hom₁.toAlgHom.comp g₀.map.map₁
      rw [AlgHom.comp_assoc, a₁, ← AlgHom.comp_assoc, ← w₁, AlgHom.comp_assoc]
      exact congrArg _ hG.2.1
  exact ⟨a.base.hom, a.map, congrArg (fun x ↦ CommAlgCat.Hom.hom (Map.base x)) h,
    congrArg (fun x ↦ TwoChartTorsor.Hom.maps (Map.map x)) h⟩

end LanglandsSpectral

end
