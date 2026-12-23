import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyCategory
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Naturality

/-!
# Maps of families moved by derivations

A derivation `x` along a map `h` of families of torsors with coefficients in an ideal of square
zero can be added to `h`. In particular `h` can be moved by `ε x` for a parameter `ε` of square
zero, and `x` is seen on the trivial deformation of the target.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsShift`: the map is the sum of a map and a derivation along it.

## Main results

* `SatakeTheory.CoarseFunctor.FamilyDerivation.exists_isShift`: the sum exists.
* `SatakeTheory.CoarseFunctor.exists_pairFamily`, `SatakeTheory.CoarseFunctor.exists_parameter`: the
  trivial deformations with two parameters and with one.
-/

noncomputable section

open CategoryTheory TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A map of torsors plus a derivation along it whose values have zero products. -/
theorem IsTorsorDerivation.exists_hom_add {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    {g : AffineTorsor.Hom ψ P P'} {d : B →ₗ[k] B'} {δ : P →ₗ[k] P'}
    (h : IsTorsorDerivation g d δ) (hδ : ∀ a b, δ a * δ b = 0) {ψ' : B →ₐ[k] B'}
    (hψ' : ∀ b, ψ' b = ψ b + d b) :
    ∃ F : AffineTorsor.Hom ψ' P P', ∀ a, F.toAlgHom a = g.toAlgHom a + δ a := by
  have hone : δ 1 = 0 := by simpa using h.leibniz 1 1
  refine ⟨⟨AlgHom.ofLinearMap (g.toAlgHom.toLinearMap + δ) (by simp [hone]) fun a b => ?_, ?_,
    fun b => ?_⟩, fun a => rfl⟩
  · simp only [LinearMap.add_apply, AlgHom.toLinearMap_apply, map_mul, h.leibniz]
    linear_combination -hδ a b
  · refine LinearMap.ext fun a => ?_
    change (g.toAlgHom.toLinearMap + δ).rTensor H (P.coaction.coact a) =
      P'.coaction.coact (g.toAlgHom a + δ a)
    rw [LinearMap.rTensor_add, LinearMap.add_apply, g.isEquivariant.apply, h.isEquivariant.apply,
      map_add]
    rfl
  · change g.toAlgHom (algebraMap B P b) + δ (algebraMap B P b) = _
    rw [g.map_algebraMap, h.apply_algebraMap, hψ', map_add]

variable {C : TwoChartCurve k} {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing R''] [Algebra k R''] {f : R →ₐ[k] R'} {f' : R' →ₐ[k] R''}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {T'' : TwoChartTorsor H C R''}
  {h : TwoChartTorsor.Hom f T T'}

/-- The map of families `F` is `h + x`. -/
structure IsShift (x : FamilyDerivation h) {g : R →ₐ[k] R'} (F : TwoChartTorsor.Hom g T T') :
    Prop where
  apply_eq : ∀ a, g a = f a + x.base a
  map₀_eq : ∀ a, F.map₀ a = h.map₀ a + x.map₀ a
  map₁_eq : ∀ a, F.map₁ a = h.map₁ a + x.map₁ a
  map_eq : ∀ a, F.map a = h.map a + x.map a

namespace IsShift

variable {x : FamilyDerivation h} {g g' : R →ₐ[k] R'} {F : TwoChartTorsor.Hom g T T'}
  {F' : TwoChartTorsor.Hom g' T T'}

/-- The sum is determined. -/
theorem agrees (hF : IsShift x F) (hF' : IsShift x F') : F.Agrees F' :=
  ⟨AlgHom.ext fun a => (hF.apply_eq a).trans (hF'.apply_eq a).symm,
    AlgHom.ext fun a => (hF.map₀_eq a).trans (hF'.map₀_eq a).symm,
    AlgHom.ext fun a => (hF.map₁_eq a).trans (hF'.map₁_eq a).symm,
    AlgHom.ext fun a => (hF.map_eq a).trans (hF'.map_eq a).symm⟩

/-- The sum followed by a map of families. -/
theorem postcomp (hF : IsShift x F) (h' : TwoChartTorsor.Hom f' T' T'') :
    IsShift (x.postcomp h') (h'.comp F) where
  apply_eq a := (congrArg f' (hF.apply_eq a)).trans (map_add f' _ _)
  map₀_eq a := (congrArg h'.map₀ (hF.map₀_eq a)).trans (map_add h'.map₀ _ _)
  map₁_eq a := (congrArg h'.map₁ (hF.map₁_eq a)).trans (map_add h'.map₁ _ _)
  map_eq a := (congrArg h'.map (hF.map_eq a)).trans (map_add h'.map _ _)

end IsShift

namespace FamilyDerivation

/-- A derivation with coefficients in an ideal of square zero can be added to the map. -/
theorem exists_isShift {I : Ideal R'} (hI : I * I = ⊥) {x : FamilyDerivation h}
    (hx : x ∈ I • (⊤ : Submodule R' (FamilyDerivation h))) :
    ∃ (g : R →ₐ[k] R') (F : TwoChartTorsor.Hom g T T'), IsShift x F := by
  have key : (∀ a, x.base a ∈ I) ∧ (∀ a, x.map₀ a ∈ I.map (paramHom T'.P₀)) ∧
      (∀ a, x.map₁ a ∈ I.map (paramHom T'.P₁)) ∧ ∀ a, x.map a ∈ I.map (paramHom T'.P) := by
    induction hx using Submodule.smul_induction_on' with
    | smul r hr y _ =>
      exact ⟨fun a => I.mul_mem_right _ hr,
        fun a => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr),
        fun a => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr),
        fun a => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)⟩
    | add x _ y _ hx hy =>
      exact ⟨fun a => add_mem (hx.1 a) (hy.1 a), fun a => add_mem (hx.2.1 a) (hy.2.1 a),
        fun a => add_mem (hx.2.2.1 a) (hy.2.2.1 a), fun a => add_mem (hx.2.2.2 a) (hy.2.2.2 a)⟩
  have hz : ∀ {P : Type u} [CommRing P] (q : R' →+* P) {a b : P}, a ∈ I.map q → b ∈ I.map q →
      a * b = 0 := fun q a b ha hb => by
    have := Ideal.mul_mem_mul ha hb
    rwa [← Ideal.map_mul, hI, Ideal.map_bot, Ideal.mem_bot] at this
  have hone : x.base 1 = 0 := by simpa using x.leibniz 1 1
  let g : R →ₐ[k] R' := AlgHom.ofLinearMap (f.toLinearMap + x.base) (by simp [hone]) fun a b => by
    have := hz (RingHom.id R') (a := x.base a) (b := x.base b) (by simpa using key.1 a)
      (by simpa using key.1 b)
    simp only [LinearMap.add_apply, AlgHom.toLinearMap_apply, map_mul, x.leibniz]
    linear_combination -this
  have hg : ∀ (A : Type u) [CommRing A] [Algebra k A] (b : R ⊗[k] A),
      Algebra.TensorProduct.map g (AlgHom.id k A) b =
        Algebra.TensorProduct.map f (AlgHom.id k A) b + x.base.rTensor A b := fun A _ _ b => by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | tmul r a => exact TensorProduct.add_tmul _ _ _
  obtain ⟨F₀, hF₀⟩ := x.isDerivation₀.exists_hom_add
    (fun a b => hz _ (key.2.1 a) (key.2.1 b)) (hg C.A₀)
  obtain ⟨F₁, hF₁⟩ := x.isDerivation₁.exists_hom_add
    (fun a b => hz _ (key.2.2.1 a) (key.2.2.1 b)) (hg C.A₁)
  obtain ⟨F, hF⟩ := x.isDerivation.exists_hom_add
    (fun a b => hz _ (key.2.2.2 a) (key.2.2.2 b)) (hg C.A)
  refine ⟨g, ⟨F₀.toAlgHom, F₁.toAlgHom, F.toAlgHom, F₀.map_algebraMap, F₁.map_algebraMap,
    F.map_algebraMap, F₀.isEquivariant, F₁.isEquivariant, F.isEquivariant,
    AlgHom.ext fun a => ?_, AlgHom.ext fun a => ?_⟩, fun _ => rfl, hF₀, hF₁, hF⟩
  · change F.toAlgHom (T.ι₀.toAlgHom a) = T'.ι₀.toAlgHom (F₀.toAlgHom a)
    rw [hF, hF₀, map_add, x.map_ι₀]
    exact congrArg (· + _) (DFunLike.congr_fun h.comm₀ a)
  · change F.toAlgHom (T.ι₁.toAlgHom a) = T'.ι₁.toAlgHom (F₁.toAlgHom a)
    rw [hF, hF₁, map_add, x.map_ι₁]
    exact congrArg (· + _) (DFunLike.congr_fun h.comm₁ a)

/-- A multiple of a derivation followed by a map of families. -/
theorem postcomp_smul (h' : TwoChartTorsor.Hom f' T' T'') (r : R') (x : FamilyDerivation h) :
    (r • x).postcomp h' = f' r • x.postcomp h' :=
  FamilyDerivation.ext (LinearMap.ext fun _ => map_mul f' _ _)
    (LinearMap.ext fun _ => (map_mul h'.map₀ _ _).trans
      (congrArg (· * _) (h'.hom₀.apply_paramHom r)))
    (LinearMap.ext fun _ => (map_mul h'.map₁ _ _).trans
      (congrArg (· * _) (h'.hom₁.apply_paramHom r)))
    (LinearMap.ext fun _ => (map_mul h'.map _ _).trans
      (congrArg (· * _) (h'.homOverlap.apply_paramHom r)))

/-- A sum of derivations followed by a map of families. -/
theorem postcomp_add (h' : TwoChartTorsor.Hom f' T' T'') (x y : FamilyDerivation h) :
    (x + y).postcomp h' = x.postcomp h' + y.postcomp h' :=
  FamilyDerivation.ext (LinearMap.ext fun _ => map_add f' _ _)
    (LinearMap.ext fun _ => map_add h'.map₀ _ _) (LinearMap.ext fun _ => map_add h'.map₁ _ _)
    (LinearMap.ext fun _ => map_add h'.map _ _)

/-- The zero derivation followed by a map of families. -/
theorem postcomp_zero (h' : TwoChartTorsor.Hom f' T' T'') :
    (0 : FamilyDerivation h).postcomp h' = 0 := by
  rw [← zero_smul R' (0 : FamilyDerivation h), postcomp_smul, map_zero, zero_smul]

end FamilyDerivation

variable {a c : ChartFamily H C}

/-- Sums of a map of families and a derivation along it are equal. -/
theorem IsShift.eq {φ : a ⟶ c} {x : FamilyDerivation φ.map} {F G : a ⟶ c} (hF : IsShift x F.map)
    (hG : IsShift x G.map) : F = G :=
  ChartFamily.hom_ext_of_agrees (hF.agrees hG)

/-- **The trivial deformation with two parameters.** -/
theorem exists_pairFamily (c : ChartFamily H C) :
    ∃ (e : ChartFamily H C) (s : c ⟶ e) (ε η : e.base), ε * ε = 0 ∧ ε * η = 0 ∧ η * η = 0 ∧
      (Function.Bijective fun z : c.base × c.base × c.base =>
        s.base.hom z.1 + s.base.hom z.2.1 * ε + s.base.hom z.2.2 * η) ∧
      ∀ {d : ChartFamily H C} (j : c ⟶ d) {ε' η' : d.base}, ε' * ε' = 0 → ε' * η' = 0 →
        η' * η' = 0 → ∃ t : e ⟶ d, s ≫ t = j ∧ t.base.hom ε = ε' ∧ t.base.hom η = η' := by
  obtain ⟨E, ⟨s⟩⟩ := c.family.exists_hom (TrivSqZeroExt.inlAlgHom k c.base (c.base × c.base))
  refine ⟨⟨.of k (TrivSqZeroExt c.base (c.base × c.base)), E⟩,
    ⟨CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k c.base (c.base × c.base)), s⟩,
    (TrivSqZeroExt.inr (1, 0) : TrivSqZeroExt c.base (c.base × c.base)),
    (TrivSqZeroExt.inr (0, 1) : TrivSqZeroExt c.base (c.base × c.base)),
    TrivSqZeroExt.inr_mul_inr _ _ _, TrivSqZeroExt.inr_mul_inr _ _ _,
    TrivSqZeroExt.inr_mul_inr _ _ _, ?_, fun {d} j ε η h₁ h₂ h₃ => ?_⟩
  · have key : ∀ z : c.base × c.base × c.base,
        (TrivSqZeroExt.inl z.1 + TrivSqZeroExt.inl z.2.1 * TrivSqZeroExt.inr (1, 0) +
          TrivSqZeroExt.inl z.2.2 * TrivSqZeroExt.inr (0, 1) :
            TrivSqZeroExt c.base (c.base × c.base)) = (z.1, z.2) := fun z => by
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
        rfl
      · simp [TrivSqZeroExt.snd_mul]
        rfl
    exact (funext key : _ = _) ▸ Function.bijective_id
  let p : TrivSqZeroExt c.base (c.base × c.base) →ₐ[k] d.base := AlgHom.ofLinearMap
    { toFun := fun z => j.base.hom z.fst + j.base.hom z.snd.1 * ε + j.base.hom z.snd.2 * η
      map_add' := fun y z => by simp; ring
      map_smul' := fun r z => by simp [smul_add] }
    (by simp) fun y z => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
        map_mul, map_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      linear_combination -(j.base.hom y.snd.1 * j.base.hom z.snd.1) * h₁ -
        (j.base.hom y.snd.1 * j.base.hom z.snd.2 + j.base.hom y.snd.2 * j.base.hom z.snd.1) * h₂ -
        (j.base.hom y.snd.2 * j.base.hom z.snd.2) * h₃
  obtain ⟨t, ht⟩ := s.exists_agrees_factor (χ := p) (χ' := j.base.hom)
    (AlgHom.ext fun z => show j.base.hom z + j.base.hom 0 * ε + j.base.hom 0 * η = _ by simp) j.map
  refine ⟨⟨CommAlgCat.ofHom p, t⟩, ChartFamily.hom_ext_of_agrees ht, ?_, ?_⟩
  · change j.base.hom 0 + j.base.hom 1 * ε + j.base.hom 0 * η = ε
    simp
  · change j.base.hom 0 + j.base.hom 0 * ε + j.base.hom 1 * η = η
    simp

/-- **The trivial deformation with one parameter.** -/
theorem exists_parameter (c : ChartFamily H C) :
    ∃ (e : ChartFamily H C) (s : c ⟶ e) (ε : e.base), ε * ε = 0 ∧
      ∀ r r', ε * s.base.hom r = ε * s.base.hom r' → r = r' := by
  obtain ⟨e, s, ε, η, h, -, -, hbij, -⟩ := exists_pairFamily c
  exact ⟨e, s, ε, h, fun r r' h => congrArg (·.2.1)
    (hbij.injective (a₁ := (0, r, 0)) (a₂ := (0, r', 0)) (by simpa [mul_comm] using h))⟩

/-- A map can be moved by a derivation along a parameter of square zero. -/
theorem FamilyDerivation.exists_smul_isShift {φ : a ⟶ c} (x : FamilyDerivation φ.map)
    {e : ChartFamily H C} (s : c ⟶ e) {ε : e.base} (hε : ε * ε = 0) :
    ∃ F : a ⟶ e, IsShift (ε • x.postcomp s.map) F.map := by
  obtain ⟨g, F, hF⟩ := exists_isShift (I := Ideal.span {ε})
    (by rw [Ideal.span_singleton_mul_span_singleton, hε, Ideal.span_singleton_eq_bot])
    (x := ε • x.postcomp s.map)
    (Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top)
  exact ⟨⟨CommAlgCat.ofHom g, F⟩, hF⟩

end SatakeTheory.CoarseFunctor

end
