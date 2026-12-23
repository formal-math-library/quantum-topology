/-
Derivations along maps of families of torsors as maps to the dual numbers.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualTorsor

/-!
# Derivations of families and the dual numbers

Let `E` be the trivial deformation of a family of torsors `T'` over the dual numbers, with the
inclusion `s : T' → E`.  The derivations `x` along a map `h : T → T'` are the maps `h + ε x` of
families `T → E` which reduce to `h`.

* `SatakeTheory.CoarseFunctor.exists_dualFamily`: the trivial deformation.
* `SatakeTheory.CoarseFunctor.IsExpansion`: the map is `h + ε x`.
* `SatakeTheory.CoarseFunctor.FamilyDerivation.exists_isExpansion`,
  `SatakeTheory.CoarseFunctor.exists_isExpansion_of_hom`: the correspondence.
-/

noncomputable section

open TensorProduct TrivSqZeroExt
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace SatakeTheory.CoarseFunctor

/-- The functions on a chart over the dual numbers. -/
theorem isDualBase_tensorProduct (k R A : Type u) [Field k] [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] :
    IsDualBase (Algebra.TensorProduct.map (inlAlgHom k R R) (AlgHom.id k A))
      (Algebra.TensorProduct.map (fstHom k R R) (AlgHom.id k A))
      (((sndHom R R).restrictScalars k).rTensor A)
      (algebraMap (TrivSqZeroExt R R) (TrivSqZeroExt R R ⊗[k] A) (inr 1)) where
  retract x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a => simp
  part_mul x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']
    | tmul r a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
      | tmul r' a' => simp
  part_one := by simp [Algebra.TensorProduct.one_def]
  part_epsilon := by simp [Algebra.TensorProduct.one_def]
  mul_self := by rw [← map_mul, inr_mul_inr, map_zero]
  decomp x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, mul_add]
      rw [add_add_add_comm, ← hx, ← hy]
    | tmul r a =>
      have h : (r : TrivSqZeroExt R R) = inl r.fst + inr 1 * inl r.snd := by
        ext <;> simp [TrivSqZeroExt.snd_mul]
      simp [← TensorProduct.add_tmul, ← h]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {h : TwoChartTorsor.Hom f T T'}

/-- **The trivial deformation over the dual numbers.** -/
theorem exists_dualFamily (T' : TwoChartTorsor H C R') :
    ∃ (E : TwoChartTorsor H C (TrivSqZeroExt R' R'))
      (s : TwoChartTorsor.Hom (inlAlgHom k R' R') T' E)
      (r : TwoChartTorsor.Hom (fstHom k R' R') E T'),
      (r.comp s).maps = (TwoChartTorsor.Hom.id T').maps := by
  obtain ⟨E, ⟨s⟩⟩ := T'.exists_hom (inlAlgHom k R' R')
  obtain ⟨r, hr⟩ := s.exists_factor (χ := fstHom k R' R')
    (AlgHom.ext fun x ↦ (fst_inl R' x).symm) (TwoChartTorsor.Hom.id T')
  exact ⟨E, s, r, hr⟩

variable {E : TwoChartTorsor H C (TrivSqZeroExt R' R')}
  (s : TwoChartTorsor.Hom (inlAlgHom k R' R') T' E)

/-- **The map of families `F` is `h + ε x`.** -/
structure IsExpansion (x : FamilyDerivation h) {g : R →ₐ[k] TrivSqZeroExt R' R'}
    (F : TwoChartTorsor.Hom g T E) : Prop where
  apply_eq : ∀ a, g a = inl (f a) + inr (x.base a)
  map₀_eq : ∀ a, F.map₀ a = s.map₀ (h.map₀ a) + paramHom E.P₀ (inr 1) * s.map₀ (x.map₀ a)
  map₁_eq : ∀ a, F.map₁ a = s.map₁ (h.map₁ a) + paramHom E.P₁ (inr 1) * s.map₁ (x.map₁ a)
  map_eq : ∀ a, F.map a = s.map (h.map a) + paramHom E.P (inr 1) * s.map (x.map a)

namespace IsExpansion

variable {s} {x x' : FamilyDerivation h} {g g' : R →ₐ[k] TrivSqZeroExt R' R'}
  {F : TwoChartTorsor.Hom g T E} {F' : TwoChartTorsor.Hom g' T E}

/-- The map of the derivation is determined. -/
theorem maps_eq (hx : IsExpansion s x F) (hx' : IsExpansion s x F') : F.maps = F'.maps :=
  Prod.ext (AlgHom.ext fun a ↦ (hx.map₀_eq a).trans (hx'.map₀_eq a).symm)
    (Prod.ext (AlgHom.ext fun a ↦ (hx.map₁_eq a).trans (hx'.map₁_eq a).symm)
      (AlgHom.ext fun a ↦ (hx.map_eq a).trans (hx'.map_eq a).symm))

/-- The derivation is determined by the map. -/
theorem eq_of_maps_eq (hx : IsExpansion s x F) (hx' : IsExpansion s x' F') (hg : g = g')
    (hF : F.maps = F'.maps) : x = x' := by
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hF
  refine FamilyDerivation.ext (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_)
    (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_)
  · have h₁ := (hx.apply_eq a).symm.trans ((DFunLike.congr_fun hg a).trans (hx'.apply_eq a))
    simpa using congrArg TrivSqZeroExt.snd h₁
  · exact (isDualBase_tensorProduct k R' C.A₀).eq_of_epsilon_mul_eq s.hom₀ (add_left_cancel
      ((hx.map₀_eq a).symm.trans ((DFunLike.congr_fun hF.1 a).trans (hx'.map₀_eq a))))
  · exact (isDualBase_tensorProduct k R' C.A₁).eq_of_epsilon_mul_eq s.hom₁ (add_left_cancel
      ((hx.map₁_eq a).symm.trans ((DFunLike.congr_fun hF.2.1 a).trans (hx'.map₁_eq a))))
  · exact (isDualBase_tensorProduct k R' C.A).eq_of_epsilon_mul_eq s.homOverlap (add_left_cancel
      ((hx.map_eq a).symm.trans ((DFunLike.congr_fun hF.2.2 a).trans (hx'.map_eq a))))

end IsExpansion

/-- The function `ε` on the overlap is that of the first chart. -/
theorem ι₀_paramHom (E : TwoChartTorsor H C R) (x : R) :
    E.ι₀.toAlgHom (paramHom E.P₀ x) = paramHom E.P x := by
  refine (E.ι₀.map_algebraMap _).trans ?_
  simp [paramHom]

/-- The function `ε` on the overlap is that of the second chart. -/
theorem ι₁_paramHom (E : TwoChartTorsor H C R) (x : R) :
    E.ι₁.toAlgHom (paramHom E.P₁ x) = paramHom E.P x := by
  refine (E.ι₁.map_algebraMap _).trans ?_
  simp [paramHom]

/-- A map of families commutes with the restriction from the first chart. -/
theorem hom_map_ι₀ (h : TwoChartTorsor.Hom f T T') (a : T.P₀) :
    h.map (T.ι₀.toAlgHom a) = T'.ι₀.toAlgHom (h.map₀ a) :=
  DFunLike.congr_fun h.comm₀ a

/-- A map of families commutes with the restriction from the second chart. -/
theorem hom_map_ι₁ (h : TwoChartTorsor.Hom f T T') (a : T.P₁) :
    h.map (T.ι₁.toAlgHom a) = T'.ι₁.toAlgHom (h.map₁ a) :=
  DFunLike.congr_fun h.comm₁ a

/-- A map to the dual numbers on the functions on a chart. -/
theorem tensorProduct_map_expansion {g : R →ₐ[k] TrivSqZeroExt R' R'} {d : R →ₗ[k] R'}
    (hg : ∀ a, g a = inl (f a) + inr (d a)) (A : Type u) [CommRing A] [Algebra k A]
    (b : R ⊗[k] A) : Algebra.TensorProduct.map g (AlgHom.id k A) b =
      Algebra.TensorProduct.map (inlAlgHom k R' R') (AlgHom.id k A)
        (Algebra.TensorProduct.map f (AlgHom.id k A) b) +
      algebraMap (TrivSqZeroExt R' R') (TrivSqZeroExt R' R' ⊗[k] A) (inr 1) *
        Algebra.TensorProduct.map (inlAlgHom k R' R') (AlgHom.id k A) (d.rTensor A b) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]; abel
  | tmul r a =>
    have h : (inr 1 * inl (d r) : TrivSqZeroExt R' R') = inr (d r) := by
      ext <;> simp [TrivSqZeroExt.snd_mul]
    simp [hg, TensorProduct.add_tmul, h]

/-- **A derivation along a map gives a map to the trivial deformation.** -/
theorem FamilyDerivation.exists_isExpansion (x : FamilyDerivation h) :
    ∃ (g : R →ₐ[k] TrivSqZeroExt R' R') (F : TwoChartTorsor.Hom g T E), IsExpansion s x F := by
  have hone : x.base 1 = 0 := by simpa using x.leibniz 1 1
  let g : R →ₐ[k] TrivSqZeroExt R' R' := AlgHom.ofLinearMap
    ((inlAlgHom k R' R').toLinearMap ∘ₗ f.toLinearMap + (inrHom R' R').restrictScalars k ∘ₗ x.base)
    (by ext <;> simp [hone]) fun a b ↦ by
      ext <;> simp [TrivSqZeroExt.snd_mul, x.leibniz, mul_comm]
  have hg : ∀ a, g a = inl (f a) + inr (x.base a) := fun a ↦ rfl
  obtain ⟨F₀, hF₀⟩ := (isDualBase_tensorProduct k R' C.A₀).exists_hom s.hom₀ x.isDerivation₀
    (tensorProduct_map_expansion hg C.A₀)
  obtain ⟨F₁, hF₁⟩ := (isDualBase_tensorProduct k R' C.A₁).exists_hom s.hom₁ x.isDerivation₁
    (tensorProduct_map_expansion hg C.A₁)
  obtain ⟨F, hF⟩ := (isDualBase_tensorProduct k R' C.A).exists_hom s.homOverlap x.isDerivation
    (tensorProduct_map_expansion hg C.A)
  refine ⟨g, ⟨F₀.toAlgHom, F₁.toAlgHom, F.toAlgHom, F₀.map_algebraMap, F₁.map_algebraMap,
    F.map_algebraMap, F₀.isEquivariant, F₁.isEquivariant, F.isEquivariant,
    AlgHom.ext fun a ↦ ?_, AlgHom.ext fun a ↦ ?_⟩, hg, hF₀, hF₁, hF⟩
  · show F.toAlgHom (T.ι₀.toAlgHom a) = E.ι₀.toAlgHom (F₀.toAlgHom a)
    rw [hF, hF₀, map_add, map_mul]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) (ι₀_paramHom E _).symm ?_)
    · exact (congrArg s.map (hom_map_ι₀ h a)).trans (hom_map_ι₀ s _)
    · exact (congrArg s.map (x.map_ι₀ a)).trans (hom_map_ι₀ s _)
  · show F.toAlgHom (T.ι₁.toAlgHom a) = E.ι₁.toAlgHom (F₁.toAlgHom a)
    rw [hF, hF₁, map_add, map_mul]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) (ι₁_paramHom E _).symm ?_)
    · exact (congrArg s.map (hom_map_ι₁ h a)).trans (hom_map_ι₁ s _)
    · exact (congrArg s.map (x.map_ι₁ a)).trans (hom_map_ι₁ s _)

/-- **A map of torsors on a chart to the trivial deformation** is a derivation along its
reduction. -/
theorem exists_isTorsorDerivation {A : Type u} [CommRing A] [Algebra k A]
    {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
    {E : AffineTorsor k H (TrivSqZeroExt R' R' ⊗[k] A)}
    {s : AffineTorsor.Hom (Algebra.TensorProduct.map (inlAlgHom k R' R') (AlgHom.id k A)) P' E}
    {r : AffineTorsor.Hom (Algebra.TensorProduct.map (fstHom k R' R') (AlgHom.id k A)) E P'}
    (hrs : ∀ a, r.toAlgHom (s.toAlgHom a) = a)
    {g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P'}
    {v : R →ₐ[k] TrivSqZeroExt R' R'}
    (F : AffineTorsor.Hom (Algebra.TensorProduct.map v (AlgHom.id k A)) P E)
    (hF : ∀ a, r.toAlgHom (F.toAlgHom a) = g.toAlgHom a) :
    ∃ δ : P →ₗ[k] P', IsTorsorDerivation g
        (((sndHom R' R').restrictScalars k ∘ₗ v.toLinearMap).rTensor A) δ ∧
      ∀ a, F.toAlgHom a = s.toAlgHom (g.toAlgHom a) + paramHom E (inr 1) * s.toAlgHom (δ a) := by
  have h := isDualBase_tensorProduct k R' A
  obtain ⟨π, hπ, hπ', hdec⟩ := h.exists_part s r hrs
  have hv : ((sndHom R' R').restrictScalars k).rTensor A ∘ₗ
      (Algebra.TensorProduct.map v (AlgHom.id k A)).toLinearMap =
        ((sndHom R' R').restrictScalars k ∘ₗ v.toLinearMap).rTensor A :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact ⟨_, hv ▸ h.isTorsorDerivation s hπ hπ' hdec F hF, fun a ↦
    (hdec _).trans (congrArg (s.toAlgHom · + _) (hF a))⟩

variable {s}

/-- **A map to the trivial deformation is a derivation along its reduction.** -/
theorem exists_isExpansion_of_hom {r : TwoChartTorsor.Hom (fstHom k R' R') E T'}
    (hrs : (r.comp s).maps = (TwoChartTorsor.Hom.id T').maps) {g : R →ₐ[k] TrivSqZeroExt R' R'}
    (F : TwoChartTorsor.Hom g T E) (hg : (fstHom k R' R').comp g = f)
    (hF : (r.comp F).maps = h.maps) : ∃ x : FamilyDerivation h, IsExpansion s x F := by
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hrs hF
  obtain ⟨δ₀, h₀, e₀⟩ := exists_isTorsorDerivation (g := h.hom₀) (r := r.hom₀) (s := s.hom₀)
    (DFunLike.congr_fun hrs.1) F.hom₀ (DFunLike.congr_fun hF.1)
  obtain ⟨δ₁, h₁, e₁⟩ := exists_isTorsorDerivation (g := h.hom₁) (r := r.hom₁) (s := s.hom₁)
    (DFunLike.congr_fun hrs.2.1) F.hom₁ (DFunLike.congr_fun hF.2.1)
  obtain ⟨δ, h₂, e⟩ := exists_isTorsorDerivation (g := h.homOverlap) (r := r.homOverlap)
    (s := s.homOverlap) (DFunLike.congr_fun hrs.2.2) F.homOverlap (DFunLike.congr_fun hF.2.2)
  refine ⟨⟨_, δ₀, δ₁, δ, fun a b ↦ ?_, h₀, h₁, h₂, fun a ↦ ?_, fun a ↦ ?_⟩, fun a ↦ ?_, e₀, e₁, e⟩
  · show (g (a * b)).snd = f a * (g b).snd + f b * (g a).snd
    rw [map_mul, snd_mul, ← hg]
    simp [mul_comm]
  · refine (isDualBase_tensorProduct k R' C.A).eq_of_epsilon_mul_eq s.homOverlap
      (add_left_cancel ((e (T.ι₀.toAlgHom a)).symm.trans ((hom_map_ι₀ F a).trans ?_)))
    rw [show F.map₀ a = _ from e₀ a, map_add, map_mul]
    exact congrArg₂ (· + ·) ((hom_map_ι₀ s _).symm.trans (congrArg s.map (hom_map_ι₀ h a).symm))
      (congrArg₂ (· * ·) (ι₀_paramHom E _) (hom_map_ι₀ s _).symm)
  · refine (isDualBase_tensorProduct k R' C.A).eq_of_epsilon_mul_eq s.homOverlap
      (add_left_cancel ((e (T.ι₁.toAlgHom a)).symm.trans ((hom_map_ι₁ F a).trans ?_)))
    rw [show F.map₁ a = _ from e₁ a, map_add, map_mul]
    exact congrArg₂ (· + ·) ((hom_map_ι₁ s _).symm.trans (congrArg s.map (hom_map_ι₁ h a).symm))
      (congrArg₂ (· * ·) (ι₁_paramHom E _) (hom_map_ι₁ s _).symm)
  · exact (inl_fst_add_inr_snd_eq (g a)).symm.trans
      (congrArg (inl · + inr (g a).snd) (DFunLike.congr_fun hg a))

end SatakeTheory.CoarseFunctor
