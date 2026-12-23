import Canon.Lemmas.MainEquivalence.Truncation.OpenParts
import Canon.MainEquivalence.SplitStep
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Common points of smaller charts

The common points of two contracting charts and a path on them that contracts their algebra give
such points of the charts over localisations of their bases, because the path does not move the
functions that are inverted.

## Main results

* `DerivedGeometry.ClassicalPrestack.ContractingChart.CommonPoint.exists_away`
-/

noncomputable section

universe u

open CategoryTheory Polynomial

/-- The Krull dimension of a localisation. -/
theorem IsLocalization.ringKrullDim_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] : ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono _ (Monotone.strictMono_of_injective
    (fun _ _ h ↦ Ideal.comap_mono h) (PrimeSpectrum.localization_comap_injective S M))

namespace DerivedGeometry.ClassicalPrestack

attribute [local instance] ContractingChart.CommonPoint.commRing
  ContractingChart.CommonPoint.algebra ContractingChart.CommonPoint.core_finiteType

section

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- Maps of algebras are equal if they are equal on the image of an epimorphism of points. -/
theorem algHom_ext_of_epi {a b : X.obj} (g : a ⟶ b) [Epi g] {S : Type u} [CommRing S] [Algebra k S]
    {φ ψ : X.p.obj b →ₐ[k] S} (h : ∀ r, φ ((X.p.map g).hom r) = ψ ((X.p.map g).hom r)) : φ = ψ := by
  obtain ⟨x, f, e, hf⟩ := X.exists_lift_iso b (CommAlgCat.ofHom φ)
  obtain ⟨f', hf', h'⟩ := X.exists_factor g (g ≫ f) (CommAlgCat.ofHom ψ ≫ e.hom) (by
    rw [Functor.map_comp, hf]
    exact CommAlgCat.hom_ext (AlgHom.ext fun r ↦ congrArg e.hom.hom (h r)))
  rw [cancel_epi g] at h'
  exact congrArg CommAlgCat.Hom.hom ((cancel_mono e.hom).1 (hf.symm.trans (h' ▸ hf')))

/-- The common points of two charts in the other order. -/
def ContractingChart.CommonPoint.symm {c c' : X.ContractingChart} (p : c.CommonPoint c') :
    c'.CommonPoint c where
  __ := p
  fst := p.snd
  snd := p.fst
  map_fst := p.map_snd
  map_snd := p.map_fst
  path_fst := p.path_snd
  path_snd := p.path_fst
  existsUnique_hom f g hy hf hg := by
    simpa only [and_comm] using p.existsUnique_hom g f hy hg hf

end

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- **Common points of smaller charts.** -/
theorem ContractingChart.CommonPoint.exists_away {c c' c₁ c₁' : X.ContractingChart}
    (p : c.CommonPoint c') {g : c.point ⟶ c₁.point} {g' : c'.point ⟶ c₁'.point} [Epi g] [Epi g']
    {s : X.p.obj c.point} {s' : X.p.obj c'.point}
    (hg : ∀ {x : X.obj} (f : c.point ⟶ x), (∃ f', g ≫ f' = f) ↔ IsUnit ((X.p.map f).hom s))
    (hg' : ∀ {x : X.obj} (f : c'.point ⟶ x), (∃ f', g' ≫ f' = f) ↔ IsUnit ((X.p.map f).hom s'))
    (hz : c₁.zeroIdeal = c.zeroIdeal.map (X.p.map g).hom)
    (hz' : c₁'.zeroIdeal = c'.zeroIdeal.map (X.p.map g').hom) :
    ∃ p₁ : c₁.CommonPoint c₁', ringKrullDim p₁.core ≤ ringKrullDim p.core := by
  let A := X.p.obj p.point
  let a : A := (X.p.map p.fst).hom s * (X.p.map p.snd).hom s'
  obtain ⟨b, h, e, hh⟩ := X.exists_lift_iso p.point
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away a)))
  have hu {x : X.obj} (f : p.point ⟶ x) := exists_comp_eq_iff a e hh f
  let _ : Algebra A (X.p.obj b) := (X.p.map h).hom.toRingHom.toAlgebra
  have : IsScalarTower k A (X.p.obj b) :=
    .of_algebraMap_eq fun r ↦ ((X.p.map h).hom.commutes r).symm
  have hloc : IsLocalization.Away a (X.p.obj b) :=
    IsLocalization.isLocalization_of_algEquiv (.powers a) (S := Localization.Away a)
      (AlgEquiv.ofRingEquiv (f := (CommAlgCat.algEquivOfIso e).toRingEquiv) fun r ↦
        (congrArg (fun f ↦ f.hom r) hh).symm)
  have hred : IsReduced A := p.isReduced
  have hft : Algebra.FiniteType k A := p.finiteType
  have hpath : p.path a = C a := by
    rw [map_mul, p.path_fst, p.path_snd, C_mul]
  have hcore : p.incl (p.proj a) = a := by
    rw [← p.eval_zero_path, hpath, eval_C]
  have hunit : IsUnit ((X.p.map h).hom a) := IsLocalization.Away.algebraMap_isUnit a
  obtain ⟨F, hF⟩ := (hg (p.fst ≫ h)).2 (by
    rw [Functor.map_comp]
    exact isUnit_of_mul_isUnit_left (map_mul (X.p.map h).hom _ _ ▸ hunit))
  obtain ⟨G, hG⟩ := (hg' (p.snd ≫ h)).2 (by
    rw [Functor.map_comp]
    exact isUnit_of_mul_isUnit_right (map_mul (X.p.map h).hom _ _ ▸ hunit))
  let B := X.p.obj b
  let K := Localization.Away (p.proj a)
  let ρ : B →ₐ[k] B[X] := IsLocalization.liftAlgHom (M := .powers a)
    (f := (Polynomial.mapAlgHom (X.p.map h).hom).comp p.path) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      refine IsUnit.pow n ?_
      rw [AlgHom.comp_apply, hpath]
      exact (congrArg IsUnit (Polynomial.map_C (X.p.map h).hom.toRingHom)).mpr (hunit.map C))
  let π : B →ₐ[k] K := IsLocalization.liftAlgHom (M := .powers a)
    (f := (IsScalarTower.toAlgHom k p.core K).comp p.proj) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (p.proj a)).pow n)
  let ι : K →ₐ[k] B := IsLocalization.liftAlgHom (M := .powers (p.proj a))
    (f := (X.p.map h).hom.comp p.incl) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      refine IsUnit.pow n ?_
      rw [AlgHom.comp_apply, hcore]
      exact hunit)
  have hρ (r : A) : ρ ((X.p.map h).hom r) = (p.path r).map (X.p.map h).hom.toRingHom :=
    IsLocalization.lift_eq _ r
  have hπ (r : A) : π ((X.p.map h).hom r) = algebraMap p.core K (p.proj r) :=
    IsLocalization.lift_eq _ r
  have hι (r : p.core) : ι (algebraMap p.core K r) = (X.p.map h).hom (p.incl r) :=
    IsLocalization.lift_eq _ r
  have hext {S : Type u} [CommRing S] {φ ψ : B →+* S}
      (h' : ∀ r : A, φ ((X.p.map h).hom r) = ψ ((X.p.map h).hom r)) (z : B) : φ z = ψ z :=
    DFunLike.congr_fun (IsLocalization.ringHom_ext (.powers a) (RingHom.ext h')) z
  have hev (x : k) (r : A) : (ρ ((X.p.map h).hom r)).eval (algebraMap k B x) =
      (X.p.map h).hom ((p.path r).eval (algebraMap k A x)) := by
    rw [hρ, eval_map]
    exact (congrArg (fun y ↦ eval₂ _ y _) ((X.p.map h).hom.commutes x).symm).trans
      (eval₂_hom _ _)
  have hfin : Algebra.FiniteType A B := IsLocalization.finiteType_of_monoid_fg (.powers a) B
  have hfin' : Algebra.FiniteType p.core K :=
    IsLocalization.finiteType_of_monoid_fg (.powers (p.proj a)) K
  have hker {d d₁ : X.ContractingChart} {g : d.point ⟶ d₁.point} {y : X.obj} {f : d.point ⟶ y}
      {F : d₁.point ⟶ y} (hF : g ≫ F = f) (hz : d₁.zeroIdeal = d.zeroIdeal.map (X.p.map g).hom) :
      d₁.zeroIdeal ≤ RingHom.ker (X.p.map F).hom ↔ d.zeroIdeal ≤ RingHom.ker (X.p.map f).hom := by
    rw [hz, Ideal.map_le_iff_le_comap, ← hF, Functor.map_comp]
    rfl
  have hρC {d d₁ : X.ContractingChart} {g : d.point ⟶ d₁.point} [Epi g] {f : d.point ⟶ p.point}
      {F : d₁.point ⟶ b} (hF : g ≫ F = f ≫ h)
      (hf : ∀ r, p.path ((X.p.map f).hom r) = C ((X.p.map f).hom r)) (r) :
      ρ ((X.p.map F).hom r) = C ((X.p.map F).hom r) := by
    refine DFunLike.congr_fun (algHom_ext_of_epi g (φ := ρ.comp (X.p.map F).hom)
      (ψ := (IsScalarTower.toAlgHom k B B[X]).comp (X.p.map F).hom) fun r ↦ ?_) r
    have h₁ : (X.p.map F).hom ((X.p.map g).hom r) = (X.p.map h).hom ((X.p.map f).hom r) :=
      congrArg (fun φ ↦ φ.hom r) ((X.p.map_comp _ _).symm.trans
        ((congrArg X.p.map hF).trans (X.p.map_comp _ _)))
    refine (congrArg ρ h₁).trans ((hρ _).trans ((congrArg _ (hf r)).trans ?_))
    exact (map_C _).trans (congrArg C h₁.symm)
  refine ⟨{
    point := b
    isReduced := isReduced_localizationPreserves (.powers a) B hred
    finiteType := .trans hft hfin
    fst := F
    snd := G
    map_fst := (hker hF hz).2 (p.map_fst.trans fun r hr ↦ by
      rw [Functor.map_comp]
      exact (congrArg (X.p.map h).hom hr).trans (map_zero _))
    map_snd := (hker hG hz').2 (p.map_snd.trans fun r hr ↦ by
      rw [Functor.map_comp]
      exact (congrArg (X.p.map h).hom hr).trans (map_zero _))
    existsUnique_hom := fun {y} f f' hy hf hf' ↦ by
      obtain ⟨φ, ⟨hφ, hφ'⟩, huniq⟩ := p.existsUnique_hom (g ≫ f) (g' ≫ f') hy
        ((hker rfl hz).1 hf) ((hker rfl hz').1 hf')
      obtain ⟨ψ, hψ⟩ := (hu φ).2 (by
        have h₁ := (hg (g ≫ f)).1 ⟨f, rfl⟩
        have h₂ := (hg' (g' ≫ f')).1 ⟨f', rfl⟩
        rw [← hφ, Functor.map_comp] at h₁
        rw [← hφ', Functor.map_comp] at h₂
        exact map_mul (X.p.map φ).hom _ _ ▸ h₁.mul h₂)
      have hepi {ψ ψ' : b ⟶ y} (h' : h ≫ ψ = h ≫ ψ') : ψ = ψ' :=
        X.hom_ext_of_factor h (CommAlgCat.hom_ext (AlgHom.ext (hext
          (φ := (X.p.map ψ).hom.toRingHom) (ψ := (X.p.map ψ').hom.toRingHom) fun r ↦
            congrArg (fun φ ↦ φ.hom r) ((X.p.map_comp _ _).symm.trans
              ((congrArg X.p.map h').trans (X.p.map_comp _ _)))))) h'
      refine ⟨ψ, ⟨?_, ?_⟩, fun ψ' ⟨h₁, h₂⟩ ↦ hepi (hψ ▸ huniq _ ⟨?_, ?_⟩)⟩
      · rw [← cancel_epi g, ← Category.assoc, hF, Category.assoc, hψ, hφ]
      · rw [← cancel_epi g', ← Category.assoc, hG, Category.assoc, hψ, hφ']
      · rw [← Category.assoc, ← hF, Category.assoc, h₁]
      · rw [← Category.assoc, ← hG, Category.assoc, h₂]
    path := ρ
    path_fst := hρC hF p.path_fst
    path_snd := hρC hG p.path_snd
    eval_one_path := hext (φ := (evalRingHom 1).comp ρ.toRingHom) (ψ := .id B) fun r ↦ by
      have h := hev 1 r
      rw [map_one, map_one, p.eval_one_path] at h
      exact h
    core := K
    core_finiteType := .trans inferInstance hfin'
    proj := π
    incl := ι
    eval_zero_path := hext (φ := (evalRingHom 0).comp ρ.toRingHom)
      (ψ := ι.toRingHom.comp π.toRingHom) fun r ↦ by
        have h := hev 0 r
        rw [map_zero, map_zero, p.eval_zero_path] at h
        exact h.trans ((congrArg ι (hπ r)).trans (hι _)).symm },
    IsLocalization.ringKrullDim_le (.powers (p.proj a))⟩

end DerivedGeometry.ClassicalPrestack
