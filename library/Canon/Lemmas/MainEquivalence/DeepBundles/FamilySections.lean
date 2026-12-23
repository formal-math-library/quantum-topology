import Canon.Lemmas.MainEquivalence.DeepBundles.FamilyMaps

/-!
# Families of torsors with sections over the charts

Let `P → M` be a retraction of affine groups such that every torsor under `P` on an affine scheme
comes from its torsor under `M`.  A family of torsors under `P` on a two-chart curve is then given
by its family of torsors under `M` and a twisted point over the overlap, the difference of sections
over the charts.  Its maps are given by maps of the families of torsors under `M` and twisted points
over the charts.

## Main definitions

* `LanglandsSpectral.ChartFamily.IsSplit`: families with sections over the charts.
* `LanglandsSpectral.ChartFamily.IsMapOf`: the coordinates of their maps.

## Main results

* `LanglandsSpectral.ChartFamily.exists_sections`, `LanglandsSpectral.ChartFamily.exists_isSplit`:
  twisted points give families, and all families are given by them.
* `LanglandsSpectral.ChartFamily.exists_isMapOf`,
  `LanglandsSpectral.ChartFamily.exists_comp_eq_of_eq`: maps and their coordinates.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {C : TwoChartCurve k} {i : H →ₐc[k] L} {r : L →ₐc[k] H}

/-- Sections of a torsor are moved by different twisted points to different sections. -/
theorem HomAlong.move_injective {A : Type u} [CommRing A] [Algebra k A] {E : AffineTorsor k H A}
    {V : AffineTorsor k L A} (σ : HomAlong i (AlgHom.id k A) E V) :
    Function.Injective (σ.move : twistedPoints i r V → _) := fun _ g' h =>
  Subtype.ext ((E.existsUnique_act_eq σ.toAlgHom (σ.move g').toAlgHom fun a =>
    (σ.map_algebraMap a).trans ((σ.move g').map_algebraMap a).symm).unique
      (congrArg HomAlong.toAlgHom h) rfl)

/-- The image of a section under two maps of torsors in turn. -/
theorem HomAlong.map_map_eq {A A' A'' : Type u} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] [CommRing A''] [Algebra k A''] {ψ : A →ₐ[k] A'} {ψ' : A' →ₐ[k] A''}
    {χ : A →ₐ[k] A''} {E : AffineTorsor k H A} {V : AffineTorsor k L A} {E' : AffineTorsor k H A'}
    {V' : AffineTorsor k L A'} {E'' : AffineTorsor k H A''} {V'' : AffineTorsor k L A''}
    (σ : HomAlong i (AlgHom.id k A) E V) {a : AffineTorsor.Hom ψ E E'} {b : AffineTorsor.Hom ψ V V'}
    {a' : AffineTorsor.Hom ψ' E' E''} {b' : AffineTorsor.Hom ψ' V' V''}
    {c : AffineTorsor.Hom χ E E''} {d : AffineTorsor.Hom χ V V''}
    (h : a'.toAlgHom.comp a.toAlgHom = c.toAlgHom)
    (h' : b'.toAlgHom.comp b.toAlgHom = d.toAlgHom) : (σ.map a b).map a' b' = σ.map c d :=
  (HomAlong.map_eq (by
    rw [← h, ← AlgHom.comp_assoc, HomAlong.map_comp, AlgHom.comp_assoc, HomAlong.map_comp,
      ← AlgHom.comp_assoc, h'])).symm

namespace ChartFamily

variable {F U V V' : ChartFamily L C} {u : F ⟶ U} {φ : F ⟶ V} {E : TwoChartTorsor H C U.base}
  {D : TwoChartTorsor H C V.base} {D' : TwoChartTorsor H C V'.base}

/-- A family of torsors under `P` with the family `F` of torsors under `M` has the sections `τ₀`,
`τ₁` over the charts, and these differ by the twisted point `g` over the overlap. -/
structure IsSplit (φ : F ⟶ V) (κ : MapAlong r F ⟨V.base, D⟩)
    (τ₀ : HomAlong i (AlgHom.id k _) D.P₀ V.family.P₀)
    (τ₁ : HomAlong i (AlgHom.id k _) D.P₁ V.family.P₁) (g : twistedPoints i r V.family.P) :
    Prop where
  base : κ.base = φ.base
  comp₀ : τ₀.toAlgHom.comp κ.map.hom₀.toAlgHom = φ.map.map₀
  comp₁ : τ₁.toAlgHom.comp κ.map.hom₁.toAlgHom = φ.map.map₁
  move_eq : (τ₀.map D.ι₀ V.family.ι₀).move g = τ₁.map D.ι₁ V.family.ι₁

/-- Every twisted point over the overlap is the difference of sections over the charts of a
family. -/
theorem exists_sections [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
    (hir : ∀ x, i (r x) = x) {F U : ChartFamily L C} (u : F ⟶ U)
    (s : twistedPoints i r U.family.P) :
    ∃ (E : TwoChartTorsor H C U.base) (κ : MapAlong r F ⟨U.base, E⟩)
      (σ₀ : HomAlong i (AlgHom.id k _) E.P₀ U.family.P₀)
      (σ₁ : HomAlong i (AlgHom.id k _) E.P₁ U.family.P₁), IsSplit u κ σ₀ σ₁ s := by
  obtain ⟨P₀, ⟨σ₀⟩⟩ := exists_homAlong i U.family.P₀
  obtain ⟨P₁, ⟨σ₁⟩⟩ := exists_homAlong i U.family.P₁
  obtain ⟨P, ⟨σ⟩⟩ := exists_homAlong i U.family.P
  obtain ⟨ι₀, e₀, -⟩ := σ₀.existsUnique_hom σ U.family.ι₀
  obtain ⟨ι₁, e₁, -⟩ := σ₁.existsUnique_hom (σ.move s) U.family.ι₁
  obtain ⟨h₀, k₀⟩ := σ₀.exists_comp_eq_id hir
  obtain ⟨h₁, k₁⟩ := σ₁.exists_comp_eq_id hir
  obtain ⟨h, k'⟩ := σ.exists_comp_eq_id hir
  let φ₀ := Algebra.TensorProduct.map u.base.hom (AlgHom.id k C.A₀)
  let φ₁ := Algebra.TensorProduct.map u.base.hom (AlgHom.id k C.A₁)
  let φ := Algebra.TensorProduct.map u.base.hom (AlgHom.id k C.A)
  let κ₀ : HomAlong r φ₀ F.family.P₀ P₀ := h₀.compHom u.map.hom₀ fun _ ↦ rfl
  let κ₁ : HomAlong r φ₁ F.family.P₁ P₁ := h₁.compHom u.map.hom₁ fun _ ↦ rfl
  let κ : HomAlong r φ F.family.P P := h.compHom u.map.homOverlap fun _ ↦ rfl
  have c₀ : σ₀.toAlgHom.comp κ₀.toAlgHom = u.map.map₀ :=
    (AlgHom.comp_assoc ..).symm.trans ((congrArg (AlgHom.comp · u.map.map₀) k₀).trans
      (AlgHom.id_comp _))
  have c₁ : σ₁.toAlgHom.comp κ₁.toAlgHom = u.map.map₁ :=
    (AlgHom.comp_assoc ..).symm.trans ((congrArg (AlgHom.comp · u.map.map₁) k₁).trans
      (AlgHom.id_comp _))
  have c : σ.toAlgHom.comp κ.toAlgHom = u.map.map :=
    (AlgHom.comp_assoc ..).symm.trans ((congrArg (AlgHom.comp · u.map.map) k').trans
      (AlgHom.id_comp _))
  have c' : (σ.move s).toAlgHom.comp κ.toAlgHom = u.map.map :=
    HomAlong.move_comp_eq (φ := u.map.homOverlap) c s
  refine ⟨⟨P₀, P₁, P, ι₀, ι₁⟩, ⟨u.base, κ₀, κ₁, κ, ?_, ?_⟩, σ₀, σ₁, rfl, c₀, c₁, ?_⟩
  · refine σ.toAlgHom_eq_of_comp_eq
      (p := κ.compHom F.family.ι₀ (χ := φ.comp ((C.res₀ _).restrictScalars k)) fun _ ↦ rfl)
      (q := κ₀.homComp ι₀ (χ := (AlgHom.restrictScalars k (C.res₀ _)).comp φ₀) fun _ ↦ rfl) ?_
    change σ.toAlgHom.comp (κ.toAlgHom.comp F.family.ι₀.toAlgHom) =
      σ.toAlgHom.comp (ι₀.toAlgHom.comp κ₀.toAlgHom)
    rw [← AlgHom.comp_assoc, c, u.map.comm₀, ← AlgHom.comp_assoc, e₀, AlgHom.comp_assoc, c₀]
  · refine (σ.move s).toAlgHom_eq_of_comp_eq
      (p := κ.compHom F.family.ι₁ (χ := φ.comp ((C.res₁ _).restrictScalars k)) fun _ ↦ rfl)
      (q := κ₁.homComp ι₁ (χ := (AlgHom.restrictScalars k (C.res₁ _)).comp φ₁) fun _ ↦ rfl) ?_
    change (σ.move s).toAlgHom.comp (κ.toAlgHom.comp F.family.ι₁.toAlgHom) =
      (σ.move s).toAlgHom.comp (ι₁.toAlgHom.comp κ₁.toAlgHom)
    rw [← AlgHom.comp_assoc, c', u.map.comm₁, ← AlgHom.comp_assoc, e₁, AlgHom.comp_assoc, c₁]
  · exact (congrArg (HomAlong.move · s) (HomAlong.map_eq e₀)).trans (HomAlong.map_eq e₁).symm

/-- Families over `F` have sections over the charts. -/
theorem exists_isSplit (hsec : ∀ {A : Type u} [CommRing A] [Algebra k A] {E : AffineTorsor k H A}
      {V : AffineTorsor k L A} (h : HomAlong r (AlgHom.id k A) V E),
      ∃ σ : HomAlong i (AlgHom.id k A) E V, σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A)
    {D : ChartFamily H C} (κ : MapAlong r F D) :
    ∃ (T : TwoChartTorsor L C D.base) (φ : F ⟶ ⟨D.base, T⟩)
      (τ₀ : HomAlong i (AlgHom.id k _) D.family.P₀ T.P₀)
      (τ₁ : HomAlong i (AlgHom.id k _) D.family.P₁ T.P₁) (g : twistedPoints i r T.P),
      IsSplit φ κ τ₀ τ₁ g := by
  obtain ⟨T, ⟨φ⟩⟩ := F.family.exists_hom κ.base.hom
  obtain ⟨k₀, hk₀⟩ := HomAlong.exists_comp_iff (i := i) κ.map.hom₀ φ.hom₀
  obtain ⟨k₁, hk₁⟩ := HomAlong.exists_comp_iff (i := i) κ.map.hom₁ φ.hom₁
  obtain ⟨τ₀, hτ₀⟩ := hsec k₀
  obtain ⟨τ₁, hτ₁⟩ := hsec k₁
  replace hτ₀ := (hk₀ τ₀).2 hτ₀
  replace hτ₁ := (hk₁ τ₁).2 hτ₁
  obtain ⟨g, hg, -⟩ := HomAlong.existsUnique_move_eq_of_comp (κ := κ.map.hom) (φ := φ.homOverlap)
    (HomAlong.map_comp_eq (φ := φ.hom₀) F.family.ι₀ κ.map.comm₀ φ.comm₀ hτ₀)
    (HomAlong.map_comp_eq (φ := φ.hom₁) F.family.ι₁ κ.map.comm₁ φ.comm₁ hτ₁)
  exact ⟨T, ⟨κ.base, φ⟩, τ₀, τ₁, g, rfl, hτ₀, hτ₁, hg⟩

/-- A map of families of torsors under `P` in terms of sections over the charts: a map of the
families of torsors under `M`, and twisted points over the charts. -/
structure IsMapOf (σ₀ : HomAlong i (AlgHom.id k _) E.P₀ U.family.P₀)
    (σ₁ : HomAlong i (AlgHom.id k _) E.P₁ U.family.P₁)
    (τ₀ : HomAlong i (AlgHom.id k _) D.P₀ V.family.P₀)
    (τ₁ : HomAlong i (AlgHom.id k _) D.P₁ V.family.P₁)
    (f : (⟨U.base, E⟩ : ChartFamily H C) ⟶ ⟨V.base, D⟩)
    (p : (U ⟶ V) × twistedPoints i r V.family.P₀ × twistedPoints i r V.family.P₁) : Prop where
  base : f.base = p.1.base
  comp₀ : (τ₀.move p.2.1).toAlgHom.comp f.map.map₀ = p.1.map.map₀.comp σ₀.toAlgHom
  comp₁ : (τ₁.move p.2.2).toAlgHom.comp f.map.map₁ = p.1.map.map₁.comp σ₁.toAlgHom

variable {σ₀ : HomAlong i (AlgHom.id k _) E.P₀ U.family.P₀}
  {σ₁ : HomAlong i (AlgHom.id k _) E.P₁ U.family.P₁}
  {τ₀ : HomAlong i (AlgHom.id k _) D.P₀ V.family.P₀}
  {τ₁ : HomAlong i (AlgHom.id k _) D.P₁ V.family.P₁} {s : twistedPoints i r U.family.P}
  {g : twistedPoints i r V.family.P} {κ : MapAlong r F ⟨U.base, E⟩} {κ' : MapAlong r F ⟨V.base, D⟩}
  {f f' : (⟨U.base, E⟩ : ChartFamily H C) ⟶ ⟨V.base, D⟩}
  {p p' : (U ⟶ V) × twistedPoints i r V.family.P₀ × twistedPoints i r V.family.P₁}

/-- Equal maps agree. -/
theorem agrees_map_of_eq {x y : F ⟶ V} (h : x = y) : x.map.Agrees y.map := by
  subst h
  exact TwoChartTorsor.Hom.agrees_rfl _

/-- A map of families is determined by its coordinates. -/
theorem IsMapOf.left_unique (h : IsMapOf σ₀ σ₁ τ₀ τ₁ f p) (h' : IsMapOf σ₀ σ₁ τ₀ τ₁ f' p) :
    f = f' := by
  have q₀ : f.map.map₀ = f'.map.map₀ := (τ₀.move p.2.1).toAlgHom_eq_of_comp_eq
    (p := homAlongId f.map.hom₀) (q := homAlongId f'.map.hom₀) (h.comp₀.trans h'.comp₀.symm)
  have q₁ : f.map.map₁ = f'.map.map₁ := (τ₁.move p.2.2).toAlgHom_eq_of_comp_eq
    (p := homAlongId f.map.hom₁) (q := homAlongId f'.map.hom₁) (h.comp₁.trans h'.comp₁.symm)
  have hb : f.base = f'.base := h.base.trans h'.base.symm
  refine ChartFamily.hom_ext_of_agrees ⟨congrArg CommAlgCat.Hom.hom hb, q₀, q₁,
    algHom_ext_of_hom E.ι₀ (fun x ↦ ?_)
      (f.map.comm₀.trans ((congrArg D.ι₀.toAlgHom.comp q₀).trans f'.map.comm₀.symm))⟩
  refine (f.map.map_algebraMap x).trans (Eq.trans ?_ (f'.map.map_algebraMap x).symm)
  rw [hb]

/-- The coordinates of a map of families over `F` are unique. -/
theorem IsMapOf.right_unique (h : IsMapOf σ₀ σ₁ τ₀ τ₁ f p) (h' : IsMapOf σ₀ σ₁ τ₀ τ₁ f p')
    (hu : u ≫ p.1 = u ≫ p'.1) : p = p' := by
  obtain ⟨ψ, l, m⟩ := p
  obtain ⟨ψ', l', m'⟩ := p'
  obtain rfl : ψ = ψ' := hom_ext_of_agrees (u.map.agrees_of_comp
    (congrArg CommAlgCat.Hom.hom (h.base.symm.trans h'.base))
      (agrees_map_of_eq hu))
  have hl : l = l' := τ₀.move_injective (HomAlong.ext (algHom_ext_of_hom f.map.hom₀
    (fun x ↦ ((τ₀.move l).map_algebraMap x).trans ((τ₀.move l').map_algebraMap x).symm)
    (h.comp₀.trans h'.comp₀.symm)))
  have hm : m = m' := τ₁.move_injective (HomAlong.ext (algHom_ext_of_hom f.map.hom₁
    (fun x ↦ ((τ₁.move m).map_algebraMap x).trans ((τ₁.move m').map_algebraMap x).symm)
    (h.comp₁.trans h'.comp₁.symm)))
  rw [hl, hm]

/-- The coordinates of a composite. -/
theorem IsMapOf.comp (h : IsMapOf σ₀ σ₁ τ₀ τ₁ f p) {χ : V.base ⟶ V'.base}
    (w : TwoChartTorsor.Hom χ.hom D D') (θ : TwoChartTorsor.Hom χ.hom V.family V'.family) :
    IsMapOf σ₀ σ₁ (τ₀.map w.hom₀ θ.hom₀) (τ₁.map w.hom₁ θ.hom₁) (f ≫ ⟨χ, w⟩)
      (p.1 ≫ ⟨χ, θ⟩, mapTwisted θ.hom₀ p.2.1, mapTwisted θ.hom₁ p.2.2) := by
  refine ⟨congrArg (· ≫ χ) h.base, ?_, ?_⟩
  · change ((τ₀.map w.hom₀ θ.hom₀).move _).toAlgHom.comp (w.map₀.comp f.map.map₀) =
      (θ.map₀.comp p.1.map.map₀).comp σ₀.toAlgHom
    rw [← HomAlong.map_move, ← AlgHom.comp_assoc]
    refine (congrArg (AlgHom.comp · f.map.map₀) (HomAlong.map_comp _ w.hom₀ θ.hom₀)).trans ?_
    rw [AlgHom.comp_assoc, h.comp₀]
    rfl
  · change ((τ₁.map w.hom₁ θ.hom₁).move _).toAlgHom.comp (w.map₁.comp f.map.map₁) =
      (θ.map₁.comp p.1.map.map₁).comp σ₁.toAlgHom
    rw [← HomAlong.map_move, ← AlgHom.comp_assoc]
    refine (congrArg (AlgHom.comp · f.map.map₁) (HomAlong.map_comp _ w.hom₁ θ.hom₁)).trans ?_
    rw [AlgHom.comp_assoc, h.comp₁]
    rfl

/-- Sections over the charts after a change of the parameters. -/
theorem IsSplit.comp (h : IsSplit φ κ' τ₀ τ₁ g) {χ : V.base ⟶ V'.base}
    (w : TwoChartTorsor.Hom χ.hom D D') (θ : TwoChartTorsor.Hom χ.hom V.family V'.family) :
    IsSplit (φ ≫ ⟨χ, θ⟩) (κ'.comp (⟨χ, w⟩ : (⟨V.base, D⟩ : ChartFamily H C) ⟶ ⟨V'.base, D'⟩))
      (τ₀.map w.hom₀ θ.hom₀) (τ₁.map w.hom₁ θ.hom₁) (mapTwisted θ.homOverlap g) := by
  refine ⟨congrArg (· ≫ χ) h.base, ?_, ?_, move_mapTwisted_eq w θ h.move_eq⟩
  · change (τ₀.map w.hom₀ θ.hom₀).toAlgHom.comp (w.map₀.comp κ'.map.hom₀.toAlgHom) =
      θ.map₀.comp φ.map.map₀
    rw [← AlgHom.comp_assoc]
    refine (congrArg (AlgHom.comp · κ'.map.hom₀.toAlgHom)
      (HomAlong.map_comp _ w.hom₀ θ.hom₀)).trans ?_
    rw [AlgHom.comp_assoc, h.comp₀]
    rfl
  · change (τ₁.map w.hom₁ θ.hom₁).toAlgHom.comp (w.map₁.comp κ'.map.hom₁.toAlgHom) =
      θ.map₁.comp φ.map.map₁
    rw [← AlgHom.comp_assoc]
    refine (congrArg (AlgHom.comp · κ'.map.hom₁.toAlgHom)
      (HomAlong.map_comp _ w.hom₁ θ.hom₁)).trans ?_
    rw [AlgHom.comp_assoc, h.comp₁]
    rfl

variable (hσ : IsSplit u κ σ₀ σ₁ s) (hτ : IsSplit φ κ' τ₀ τ₁ g)

include hσ hτ

/-- Maps of families over `F` have coordinates. -/
theorem exists_isMapOf (hf : κ.comp f = κ') :
    ∃ p, IsMapOf σ₀ σ₁ τ₀ τ₁ f p ∧ u ≫ p.1 = φ ∧
      mapTwisted V.family.ι₀ p.2.1 * mapTwisted p.1.map.homOverlap s =
        g * mapTwisted V.family.ι₁ p.2.2 := by
  obtain ⟨b, κm⟩ := κ'
  obtain rfl : b = φ.base := hτ.base
  have m₀ : (τ₀.map D.ι₀ V.family.ι₀).toAlgHom.comp κm.hom.toAlgHom =
      φ.map.homOverlap.toAlgHom :=
    HomAlong.map_comp_eq (φ := φ.map.hom₀) F.family.ι₀ κm.comm₀ φ.map.comm₀ hτ.comp₀
  have m₁ : (τ₁.map D.ι₁ V.family.ι₁).toAlgHom.comp κm.hom.toAlgHom =
      φ.map.homOverlap.toAlgHom :=
    HomAlong.map_comp_eq (φ := φ.map.hom₁) F.family.ι₁ κm.comm₁ φ.map.comm₁ hτ.comp₁
  have fb : u.base ≫ f.base = φ.base := (congrArg (· ≫ f.base) hσ.base).symm.trans
    (congrArg (fun x ↦ x.base) hf)
  obtain ⟨e, he⟩ := u.map.exists_agrees_factor (χ := f.base.hom) (χ' := φ.base.hom)
    (congrArg CommAlgCat.Hom.hom fb) φ.map
  have r₀ : (σ₀.map f.map.hom₀ e.hom₀).toAlgHom.comp κm.hom₀.toAlgHom = φ.map.map₀ := by
    refine (congrArg (fun x : MapAlong r F ⟨V.base, D⟩ ↦ (σ₀.map f.map.hom₀ e.hom₀).toAlgHom.comp
      x.map.hom₀.toAlgHom) hf).symm.trans ?_
    change (σ₀.map f.map.hom₀ e.hom₀).toAlgHom.comp
      (f.map.hom₀.toAlgHom.comp κ.map.hom₀.toAlgHom) = _
    rw [← AlgHom.comp_assoc, HomAlong.map_comp, AlgHom.comp_assoc, hσ.comp₀]
    exact he.2.1
  have r₁ : (σ₁.map f.map.hom₁ e.hom₁).toAlgHom.comp κm.hom₁.toAlgHom = φ.map.map₁ := by
    refine (congrArg (fun x : MapAlong r F ⟨V.base, D⟩ ↦ (σ₁.map f.map.hom₁ e.hom₁).toAlgHom.comp
      x.map.hom₁.toAlgHom) hf).symm.trans ?_
    change (σ₁.map f.map.hom₁ e.hom₁).toAlgHom.comp
      (f.map.hom₁.toAlgHom.comp κ.map.hom₁.toAlgHom) = _
    rw [← AlgHom.comp_assoc, HomAlong.map_comp, AlgHom.comp_assoc, hσ.comp₁]
    exact he.2.2.1
  obtain ⟨l, hl, -⟩ := HomAlong.existsUnique_move_eq_of_comp (κ := κm.hom₀)
    (φ := φ.map.hom₀) hτ.comp₀ r₀
  obtain ⟨m, hm, -⟩ := HomAlong.existsUnique_move_eq_of_comp (κ := κm.hom₁)
    (φ := φ.map.hom₁) hτ.comp₁ r₁
  refine ⟨⟨⟨f.base, e⟩, l, m⟩, ⟨rfl, ?_, ?_⟩, hom_ext_of_agrees he, ?_⟩
  · rw [hl]
    exact HomAlong.map_comp ..
  · rw [hm]
    exact HomAlong.map_comp ..
  · have ht' : ((σ₀.map f.map.hom₀ e.hom₀).map D.ι₀ V.family.ι₀).move
        (mapTwisted e.homOverlap s) = (σ₁.map f.map.hom₁ e.hom₁).map D.ι₁ V.family.ι₁ :=
      move_mapTwisted_eq f.map e hσ.move_eq
    refine (HomAlong.existsUnique_move_eq_of_comp (κ := κm.hom) (φ := φ.map.homOverlap) m₀
      (HomAlong.move_comp_eq m₁ (mapTwisted V.family.ι₁ m))).unique ?_ ?_
    · rw [HomAlong.move_mul, ← HomAlong.map_move, hl, ht', ← HomAlong.map_move, hm]
    · rw [HomAlong.move_mul, hτ.move_eq]

/-- Coordinates give maps of families over `F`. -/
theorem exists_comp_eq_of_eq [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
    (hp : u ≫ p.1 = φ)
    (h : mapTwisted V.family.ι₀ p.2.1 * mapTwisted p.1.map.homOverlap s =
      g * mapTwisted V.family.ι₁ p.2.2) :
    ∃ f, κ.comp f = κ' ∧ IsMapOf σ₀ σ₁ τ₀ τ₁ f p := by
  obtain ⟨b, κm⟩ := κ'
  obtain rfl : b = φ.base := hτ.base
  obtain ⟨ψ, l, m⟩ := p
  have hψ₀ : ψ.map.map₀.comp u.map.map₀ = φ.map.map₀ := congrArg (fun x ↦ x.map.map₀) hp
  have hψ₁ : ψ.map.map₁.comp u.map.map₁ = φ.map.map₁ := congrArg (fun x ↦ x.map.map₁) hp
  have l₀ : (τ₀.move l).toAlgHom.comp κm.hom₀.toAlgHom = φ.map.map₀ :=
    HomAlong.move_comp_eq (φ := φ.map.hom₀) hτ.comp₀ l
  have l₁ : (τ₁.move m).toAlgHom.comp κm.hom₁.toAlgHom = φ.map.map₁ :=
    HomAlong.move_comp_eq (φ := φ.map.hom₁) hτ.comp₁ m
  obtain ⟨a, ha₀, ha₁⟩ := exists_familyHom ψ.map hσ.move_eq (E' := D) (τ₀ := τ₀.move l)
    (τ₁ := τ₁.move m) (by
      rw [HomAlong.map_move, ← HomAlong.move_mul, h, HomAlong.move_mul, hτ.move_eq,
        ← HomAlong.map_move])
  refine ⟨⟨ψ.base, a⟩, MapAlong.ext_of_eq ?_ ?_ ?_, rfl, ha₀, ha₁⟩
  · exact (congrArg (· ≫ ψ.base) hσ.base).trans (congrArg (fun x ↦ x.base) hp)
  · refine (τ₀.move l).toAlgHom_eq_of_comp_eq ?_
    change (τ₀.move l).toAlgHom.comp (a.map₀.comp κ.map.hom₀.toAlgHom) = _
    rw [← AlgHom.comp_assoc, ha₀, AlgHom.comp_assoc, hσ.comp₀, hψ₀, l₀]
  · refine (τ₁.move m).toAlgHom_eq_of_comp_eq ?_
    change (τ₁.move m).toAlgHom.comp (a.map₁.comp κ.map.hom₁.toAlgHom) = _
    rw [← AlgHom.comp_assoc, ha₁, AlgHom.comp_assoc, hσ.comp₁, hψ₁, l₁]

end ChartFamily

end LanglandsSpectral
