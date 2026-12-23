import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyCategory
import Canon.Lemmas.MainEquivalence.DeepBundles.SectionMaps

/-!
# Maps of families of torsors along a map of groups

Let `P → M` be a retraction of affine groups.  Families of torsors on a two-chart curve have maps
along `P → M` and along the inclusion of `M`.  Families of torsors under `P` with sections over the
charts have maps as soon as the sections differ by the same twisted point on the overlap.

## Main definitions

* `LanglandsSpectral.FamilyHomAlong`, `LanglandsSpectral.ChartFamily.MapAlong`: maps of families
  along a map of groups.

## Main results

* `LanglandsSpectral.exists_familyHom`: maps from sections.
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {C : TwoChartCurve k}

/-- A map of families of torsors along a map of groups over a map of the parameter rings. -/
structure FamilyHomAlong (π : L →ₐc[k] H) {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (f : R →ₐ[k] R') (T : TwoChartTorsor L C R) (T' : TwoChartTorsor H C R') where
  /-- The map over the first chart. -/
  hom₀ : HomAlong π (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)) T.P₀ T'.P₀
  /-- The map over the second chart. -/
  hom₁ : HomAlong π (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)) T.P₁ T'.P₁
  /-- The map over the overlap. -/
  hom : HomAlong π (Algebra.TensorProduct.map f (AlgHom.id k C.A)) T.P T'.P
  comm₀ : hom.toAlgHom.comp T.ι₀.toAlgHom = T'.ι₀.toAlgHom.comp hom₀.toAlgHom
  comm₁ : hom.toAlgHom.comp T.ι₁.toAlgHom = T'.ι₁.toAlgHom.comp hom₁.toAlgHom

/-- A map of families over varying algebras along a map of groups. -/
structure ChartFamily.MapAlong (π : L →ₐc[k] H) (a : ChartFamily L C) (b : ChartFamily H C) where
  /-- The map of algebras. -/
  base : a.base ⟶ b.base
  /-- The map of families. -/
  map : FamilyHomAlong π base.hom a.family b.family

namespace ChartFamily.MapAlong

variable {π : L →ₐc[k] H} {a : ChartFamily L C} {b b' : ChartFamily H C}

/-- Maps along a map of groups are determined by the maps over the charts. -/
theorem ext_of_eq {κ κ' : MapAlong π a b} (h : κ.base = κ'.base)
    (h₀ : κ.map.hom₀.toAlgHom = κ'.map.hom₀.toAlgHom)
    (h₁ : κ.map.hom₁.toAlgHom = κ'.map.hom₁.toAlgHom) : κ = κ' := by
  obtain ⟨f, x₀, x₁, x, c₀, c₁⟩ := κ
  obtain ⟨f', y₀, y₁, y, d₀, d₁⟩ := κ'
  obtain rfl : f = f' := h
  obtain rfl : x₀ = y₀ := HomAlong.ext h₀
  obtain rfl : x₁ = y₁ := HomAlong.ext h₁
  obtain rfl : x = y := HomAlong.ext (algHom_ext_of_hom a.family.ι₀
    (fun z ↦ (x.map_algebraMap z).trans (y.map_algebraMap z).symm) (c₀.trans d₀.symm))
  rfl

/-- The composite with a map of families. -/
def comp (κ : MapAlong π a b) (f : b ⟶ b') : MapAlong π a b' where
  base := κ.base ≫ f.base
  map :=
    { hom₀ := κ.map.hom₀.homComp f.map.hom₀ fun x ↦ by
        rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]; rfl
      hom₁ := κ.map.hom₁.homComp f.map.hom₁ fun x ↦ by
        rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]; rfl
      hom := κ.map.hom.homComp f.map.homOverlap fun x ↦ by
        rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]; rfl
      comm₀ := by
        change (f.map.map.comp κ.map.hom.toAlgHom).comp a.family.ι₀.toAlgHom =
          b'.family.ι₀.toAlgHom.comp (f.map.map₀.comp κ.map.hom₀.toAlgHom)
        rw [AlgHom.comp_assoc, κ.map.comm₀, ← AlgHom.comp_assoc, f.map.comm₀, AlgHom.comp_assoc]
      comm₁ := by
        change (f.map.map.comp κ.map.hom.toAlgHom).comp a.family.ι₁.toAlgHom =
          b'.family.ι₁.toAlgHom.comp (f.map.map₁.comp κ.map.hom₁.toAlgHom)
        rw [AlgHom.comp_assoc, κ.map.comm₁, ← AlgHom.comp_assoc, f.map.comm₁,
          AlgHom.comp_assoc] }

end ChartFamily.MapAlong

variable {i : H →ₐc[k] L} {r : L →ₐc[k] H}

/-- The images of sections over the charts differ by the image of the twisted point. -/
theorem move_mapTwisted_eq {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    {f : R →ₐ[k] R'} {F : TwoChartTorsor L C R} {F' : TwoChartTorsor L C R'}
    {E : TwoChartTorsor H C R} {E' : TwoChartTorsor H C R'} (a : TwoChartTorsor.Hom f E E')
    (b : TwoChartTorsor.Hom f F F') {σ₀ : HomAlong i (AlgHom.id k _) E.P₀ F.P₀}
    {σ₁ : HomAlong i (AlgHom.id k _) E.P₁ F.P₁} {s : twistedPoints i r F.P}
    (h : (σ₀.map E.ι₀ F.ι₀).move s = σ₁.map E.ι₁ F.ι₁) :
    ((σ₀.map a.hom₀ b.hom₀).map E'.ι₀ F'.ι₀).move (mapTwisted b.homOverlap s) =
      (σ₁.map a.hom₁ b.hom₁).map E'.ι₁ F'.ι₁ := by
  rw [HomAlong.map_map (c := E.ι₀) (c' := a.homOverlap) (d := F.ι₀) (d' := b.homOverlap)
    a.comm₀.symm b.comm₀.symm, ← HomAlong.map_move, h]
  exact HomAlong.map_map a.comm₁ b.comm₁

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]

/-- Families with sections over the charts have maps as soon as the sections differ by the same
twisted point on the overlap. -/
theorem exists_familyHom {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    {f : R →ₐ[k] R'} {F : TwoChartTorsor L C R} {F' : TwoChartTorsor L C R'}
    {E : TwoChartTorsor H C R} {E' : TwoChartTorsor H C R'} (b : TwoChartTorsor.Hom f F F')
    {σ₀ : HomAlong i (AlgHom.id k _) E.P₀ F.P₀} {σ₁ : HomAlong i (AlgHom.id k _) E.P₁ F.P₁}
    {τ₀ : HomAlong i (AlgHom.id k _) E'.P₀ F'.P₀} {τ₁ : HomAlong i (AlgHom.id k _) E'.P₁ F'.P₁}
    {s : twistedPoints i r F.P} (h : (σ₀.map E.ι₀ F.ι₀).move s = σ₁.map E.ι₁ F.ι₁)
    (h' : (τ₀.map E'.ι₀ F'.ι₀).move (mapTwisted b.homOverlap s) = τ₁.map E'.ι₁ F'.ι₁) :
    ∃ a : TwoChartTorsor.Hom f E E', τ₀.toAlgHom.comp a.map₀ = b.map₀.comp σ₀.toAlgHom ∧
      τ₁.toAlgHom.comp a.map₁ = b.map₁.comp σ₁.toAlgHom := by
  obtain ⟨a₀, e₀, -⟩ := σ₀.existsUnique_hom τ₀ b.hom₀
  obtain ⟨a₁, e₁, -⟩ := σ₁.existsUnique_hom τ₁ b.hom₁
  obtain ⟨a, e, -⟩ := (σ₀.map E.ι₀ F.ι₀).existsUnique_hom (τ₀.map E'.ι₀ F'.ι₀) b.homOverlap
  have e' : (τ₁.map E'.ι₁ F'.ι₁).toAlgHom.comp a.toAlgHom =
      b.map.comp (σ₁.map E.ι₁ F.ι₁).toAlgHom := by
    rw [← h, ← h', ← HomAlong.map_eq e, ← HomAlong.map_move, HomAlong.map_comp]
    rfl
  have c₀ : a.toAlgHom.comp E.ι₀.toAlgHom = E'.ι₀.toAlgHom.comp a₀.toAlgHom := by
    let χ := (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₀ R).restrictScalars k)
    refine (τ₀.map E'.ι₀ F'.ι₀).toAlgHom_eq_of_comp_eq
      (p := homAlongId (a.comp E.ι₀ (χ := χ) fun _ ↦ rfl))
      (q := homAlongId (E'.ι₀.comp a₀ (χ := χ) fun x ↦ TwoChartTorsor.map_res C.i₀ f x)) ?_
    change (τ₀.map E'.ι₀ F'.ι₀).toAlgHom.comp (a.toAlgHom.comp E.ι₀.toAlgHom) =
      (τ₀.map E'.ι₀ F'.ι₀).toAlgHom.comp (E'.ι₀.toAlgHom.comp a₀.toAlgHom)
    rw [← AlgHom.comp_assoc, e, AlgHom.comp_assoc, HomAlong.map_comp, ← AlgHom.comp_assoc,
      ← AlgHom.comp_assoc _ _ a₀.toAlgHom, HomAlong.map_comp, AlgHom.comp_assoc _ _ a₀.toAlgHom, e₀,
      ← AlgHom.comp_assoc]
    exact congrArg (AlgHom.comp · σ₀.toAlgHom) b.comm₀
  have c₁ : a.toAlgHom.comp E.ι₁.toAlgHom = E'.ι₁.toAlgHom.comp a₁.toAlgHom := by
    let χ := (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₁ R).restrictScalars k)
    refine (τ₁.map E'.ι₁ F'.ι₁).toAlgHom_eq_of_comp_eq
      (p := homAlongId (a.comp E.ι₁ (χ := χ) fun _ ↦ rfl))
      (q := homAlongId (E'.ι₁.comp a₁ (χ := χ) fun x ↦ TwoChartTorsor.map_res C.i₁ f x)) ?_
    change (τ₁.map E'.ι₁ F'.ι₁).toAlgHom.comp (a.toAlgHom.comp E.ι₁.toAlgHom) =
      (τ₁.map E'.ι₁ F'.ι₁).toAlgHom.comp (E'.ι₁.toAlgHom.comp a₁.toAlgHom)
    rw [← AlgHom.comp_assoc, e', AlgHom.comp_assoc, HomAlong.map_comp, ← AlgHom.comp_assoc,
      ← AlgHom.comp_assoc _ _ a₁.toAlgHom, HomAlong.map_comp, AlgHom.comp_assoc _ _ a₁.toAlgHom, e₁,
      ← AlgHom.comp_assoc]
    exact congrArg (AlgHom.comp · σ₁.toAlgHom) b.comm₁
  exact ⟨⟨a₀.toAlgHom, a₁.toAlgHom, a.toAlgHom, a₀.map_algebraMap, a₁.map_algebraMap,
    a.map_algebraMap, a₀.isEquivariant, a₁.isEquivariant, a.isEquivariant, c₀, c₁⟩, e₀, e₁⟩

/-- A family with sections over the charts also maps to a family along a second map of parameters if
the two images of its twisted point differ by an automorphism. -/
theorem exists_familyHom_of_twist {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] {f f' : R →ₐ[k] R'} {F : TwoChartTorsor L C R} {F' : TwoChartTorsor L C R'}
    {E : TwoChartTorsor H C R} {E' : TwoChartTorsor H C R'} (a : TwoChartTorsor.Hom f E E')
    (b : TwoChartTorsor.Hom f F F') (b' : TwoChartTorsor.Hom f' F F')
    (z : TwoChartTorsor.Hom (AlgHom.id k R') F' F')
    {σ₀ : HomAlong i (AlgHom.id k _) E.P₀ F.P₀} {σ₁ : HomAlong i (AlgHom.id k _) E.P₁ F.P₁}
    {s : twistedPoints i r F.P} (h : (σ₀.map E.ι₀ F.ι₀).move s = σ₁.map E.ι₁ F.ι₁)
    (hz : mapTwisted z.homOverlap (mapTwisted b.homOverlap s) = mapTwisted b'.homOverlap s) :
    Nonempty (TwoChartTorsor.Hom f' E E') := by
  obtain ⟨c, -⟩ := exists_familyHom b' h
    (hz ▸ move_mapTwisted_eq (TwoChartTorsor.Hom.id E') z (move_mapTwisted_eq a b h))
  exact ⟨c⟩

end LanglandsSpectral
