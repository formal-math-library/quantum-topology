import Canon.Lemmas.Quantization.ComonoidOplax
import Canon.Lemmas.Quantization.DrinfeldYetter.Comonoid

/-!
# The tensor structure of the fibre functor

Identifying the coinvariants of `U(g) ⊗ V` with `V` by `u ⊗ v ↦ S(u) v` turns the functor
`V ↦ (U(g) ⊗ V)` followed by coinvariants into the forgetful functor.  The splitting of
`U(g) ⊗ (V ⊗ W)` by the comonoid `U(g)` then becomes a series of endomorphisms of `V ⊗ W`,
which is natural and satisfies the equation of a tensor structure of the forgetful functor.

## Main definitions

* `LieBialgebra.FormalDimod.fibreTwist`: the series.

## Main results

* `LieBialgebra.FormalDimod.fibreTwist_natural`, `LieBialgebra.FormalDimod.fibreTwist_assoc`,
  `LieBialgebra.FormalDimod.lid_fibreTwist`, `LieBialgebra.FormalDimod.rid_fibreTwist`.
-/

open CategoryTheory MonoidalCategory FormalHom TensorProduct
open scoped ComonObj
open UniversalEnvelopingAlgebra (ι)

universe u v w w'

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option maxSynthPendingDepth 3

namespace LieBialgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g}

/-- A map that respects the actions respects the actions of `U(g)`. -/
theorem map_actLift {V : Type w} [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W]
    [Module k W] {a : Dimodule L V} {b : Dimodule L W} {f : V →ₗ[k] W}
    (hf : ∀ x v, f (a.act x v) = b.act x (f v)) (m : UniversalEnvelopingAlgebra k g) (v : V) :
    f (actLift a m v) = actLift b m (f v) := by
  induction m using UniversalEnvelopingAlgebra.hopfAlgebra.induction k g generalizing v with
  | hr r => simp [Module.algebraMap_end_apply]
  | hι x => rw [actLift_ι, actLift_ι, hf]
  | hmul p q hp hq => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp, hq]
  | hadd p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      hp, hq]

/-- The map `u ⊗ v ↦ S(u) v` is natural. -/
theorem map_envTheta {V : Type w} [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W]
    [Module k W] {a : Dimodule L V} {b : Dimodule L W} {f : V →ₗ[k] W}
    (hf : ∀ x v, f (a.act x v) = b.act x (f v)) (z : UniversalEnvelopingAlgebra k g ⊗[k] V) :
    f (envTheta a z) = envTheta b (f.lTensor (UniversalEnvelopingAlgebra k g) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m v => simp [map_actLift hf]
  | add s t hs ht => simp [hs, ht]

/-- The map `u ⊗ v ↦ S(u) v` is a left inverse of `v ↦ 1 ⊗ v`. -/
theorem envTheta_one_tmul {V : Type w} [AddCommGroup V] [Module k V] (b : Dimodule L V) (v : V) :
    envTheta b ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] v) = v := by
  rw [envTheta_tmul, UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one, map_one,
    Module.End.one_apply]

/-- A map that kills the coinvariants of `U(g) ⊗ V` is determined on the middle factor `1`. -/
theorem apply_eq_apply_one_tmul_envTheta {V : Type w} [AddCommGroup V] [Module k V]
    {P : Type w'} [AddCommGroup P] [Module k P] (b : Dimodule L V)
    {F : UniversalEnvelopingAlgebra k g ⊗[k] V →ₗ[k] P}
    (hF : ((envDimod L).tensor b).coinvSub ≤ LinearMap.ker F)
    (z : UniversalEnvelopingAlgebra k g ⊗[k] V) :
    F z = F ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] envTheta b z) := by
  have h : (Submodule.Quotient.mk ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] envTheta b z) :
      _ ⧸ ((envDimod L).tensor b).coinvSub) = Submodule.Quotient.mk z :=
    (coinvEnvLeft b).symm_apply_apply (Submodule.Quotient.mk z)
  exact LinearMap.sub_mem_ker_iff.1 (hF ((Submodule.Quotient.eq _).1 h.symm))

/-- The product of two maps `u ⊗ v ↦ S(u) v` kills the coinvariants. -/
theorem coinvSub_le_ker_map_envTheta {V : Type w} [AddCommGroup V] [Module k V] {W : Type w'}
    [AddCommGroup W] [Module k W] (a : Dimodule L V) (b : Dimodule L W) :
    (((envDimod L).tensor a).tensor ((envDimod L).tensor b)).coinvSub ≤
      LinearMap.ker (TensorProduct.map (envTheta a) (envTheta b)) :=
  Dimodule.coinvSub_le fun x z => by
    rw [LinearMap.mem_ker]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      have h₁ : envTheta a (((envDimod L).tensor a).act x p) = 0 :=
        coinvSub_le_ker_envTheta a (Dimodule.act_mem_coinvSub _ x p)
      have h₂ : envTheta b (((envDimod L).tensor b).act x q) = 0 :=
        coinvSub_le_ker_envTheta b (Dimodule.act_mem_coinvSub _ x q)
      rw [show ((((envDimod L).tensor a).tensor ((envDimod L).tensor b)).act x) (p ⊗ₜ[k] q) =
          (((envDimod L).tensor a).act x p) ⊗ₜ[k] q + p ⊗ₜ[k] (((envDimod L).tensor b).act x q)
          from rfl, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, h₁, h₂, zero_tmul,
        tmul_zero, add_zero]
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]

/-- For the unit object the map `u ⊗ c ↦ S(u) c` is `u ⊗ c ↦ ε(u) c`. -/
theorem envTheta_trivial :
    envTheta (Dimodule.trivial L (ULift.{v} k)) =
      ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
        (UniversalEnvelopingAlgebra.hopfAlgebra.counit k g).toLinearMap) ∘ₗ
          (SeriesModule.ridEquiv (UniversalEnvelopingAlgebra k g)).toLinearMap := by
  refine LinearMap.ext fun y => ?_
  refine Eq.symm ((apply_eq_apply_one_tmul_envTheta (Dimodule.trivial L (ULift.{v} k))
    (F := ((ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
      (UniversalEnvelopingAlgebra.hopfAlgebra.counit k g).toLinearMap) ∘ₗ
        (SeriesModule.ridEquiv (UniversalEnvelopingAlgebra k g)).toLinearMap)
    (Dimodule.coinvSub_le fun x p => ?_) y).trans ?_)
  · rw [LinearMap.mem_ker]
    induction p using TensorProduct.induction_on with
    | zero => exact ULift.ext _ _ (by simp)
    | tmul m c =>
      refine ULift.ext _ _ ?_
      simp [Dimodule.tensor, UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι,
        -UniversalEnvelopingAlgebra.ι_apply]
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
  · refine ULift.ext _ _ ?_
    simp

namespace FormalDimod

variable [Algebra ℚ k] (Φ : UnitAssociator k)

/-- A dimodule as an object of the deformed category. -/
abbrev ofDimod {V : Type (max u v)} [AddCommGroup V] [Module k V] (a : Dimodule L V) :
    FormalDimod.{u, v, v} L Φ :=
  ⟨⟨V⟩, a⟩

variable {V : Type (max u v)} [AddCommGroup V] [Module k V] {W : Type (max u v)} [AddCommGroup W]
  [Module k W]

/-- The coefficients of the splitting of `U(g) ⊗ (V ⊗ W)` by the comonoid `U(g)`. -/
noncomputable def splitCoeff (a : Dimodule L V) (b : Dimodule L W) :
    ℕ → UniversalEnvelopingAlgebra k g ⊗[k] (V ⊗[k] W) →ₗ[k]
      (UniversalEnvelopingAlgebra k g ⊗[k] V) ⊗[k] (UniversalEnvelopingAlgebra k g ⊗[k] W) :=
  (Quantization.comonoidSplit (envObj L Φ) (ofDimod Φ a) (ofDimod Φ b)).hom.series

/-- The coefficients of the splitting are morphisms of dimodules. -/
theorem isHom_splitCoeff (a : Dimodule L V) (b : Dimodule L W) (n : ℕ) :
    Dimodule.IsHom LinearMap.id ((envDimod L).tensor (a.tensor b))
      (((envDimod L).tensor a).tensor ((envDimod L).tensor b)) (splitCoeff Φ a b n) :=
  (Quantization.comonoidSplit (envObj L Φ) (ofDimod Φ a) (ofDimod Φ b)).isHom n

/-- The series of endomorphisms of `V ⊗ W` given by the splitting. -/
noncomputable def fibreTwist (a : Dimodule L V) (b : Dimodule L W) (n : ℕ) :
    V ⊗[k] W →ₗ[k] V ⊗[k] W :=
  TensorProduct.map (envTheta a) (envTheta b) ∘ₗ splitCoeff Φ a b n ∘ₗ
    TensorProduct.mk k (UniversalEnvelopingAlgebra k g) (V ⊗[k] W) 1

/-- The splitting followed by the projections factors through `fibreTwist`. -/
theorem map_envTheta_splitCoeff (a : Dimodule L V) (b : Dimodule L W) (n : ℕ)
    (z : UniversalEnvelopingAlgebra k g ⊗[k] (V ⊗[k] W)) :
    TensorProduct.map (envTheta a) (envTheta b) (splitCoeff Φ a b n z) =
      fibreTwist Φ a b n (envTheta (a.tensor b) z) :=
  apply_eq_apply_one_tmul_envTheta (a.tensor b)
    (F := TensorProduct.map (envTheta a) (envTheta b) ∘ₗ splitCoeff Φ a b n)
    (((isHom_splitCoeff Φ a b n).coinvSub_le.trans
      (Submodule.comap_mono (coinvSub_le_ker_map_envTheta a b))).trans_eq
        (LinearMap.ker_comp _ _).symm) z

/-- The splitting followed by the projections, as an equation of series. -/
theorem comp_map_envTheta_splitCoeff (a : Dimodule L V) (b : Dimodule L W) :
    FormalHom.comp (const (TensorProduct.map (envTheta a) (envTheta b))) (splitCoeff Φ a b) =
      FormalHom.comp (fibreTwist Φ a b) (const (envTheta (a.tensor b))) := by
  rw [const_comp, comp_const]
  exact funext fun n => LinearMap.ext (map_envTheta_splitCoeff Φ a b n)

/-- The splitting is natural in morphisms that are constant in `ħ`. -/
theorem splitCoeff_natural {V' : Type (max u v)} [AddCommGroup V'] [Module k V']
    {W' : Type (max u v)} [AddCommGroup W'] [Module k W'] {a : Dimodule L V} {a' : Dimodule L V'}
    {b : Dimodule L W} {b' : Dimodule L W'} {f : V →ₗ[k] V'} {f' : W →ₗ[k] W'}
    (hf : Dimodule.IsHom LinearMap.id a a' f) (hf' : Dimodule.IsHom LinearMap.id b b' f')
    (n : ℕ) :
    splitCoeff Φ a' b' n ∘ₗ (TensorProduct.map f f').lTensor (UniversalEnvelopingAlgebra k g) =
      TensorProduct.map (f.lTensor (UniversalEnvelopingAlgebra k g))
        (f'.lTensor (UniversalEnvelopingAlgebra k g)) ∘ₗ splitCoeff Φ a b n := by
  have h := congrArg (fun φ => φ.hom.series) (Quantization.comonoidSplit_natural (envObj L Φ)
    (constHom (X := ofDimod Φ a) (Y := ofDimod Φ a') f hf)
    (constHom (X := ofDimod Φ b) (Y := ofDimod Φ b') f' hf'))
  change FormalHom.comp (splitCoeff Φ a' b')
      (FormalHom.lTensor (UniversalEnvelopingAlgebra k g)
        (FormalHom.comp (FormalHom.lTensor V' (const f')) (FormalHom.rTensor W (const f)))) =
    FormalHom.comp
      (FormalHom.comp
        (FormalHom.lTensor (UniversalEnvelopingAlgebra k g ⊗[k] V')
          (FormalHom.lTensor (UniversalEnvelopingAlgebra k g) (const f')))
        (FormalHom.rTensor (UniversalEnvelopingAlgebra k g ⊗[k] W)
          (FormalHom.lTensor (UniversalEnvelopingAlgebra k g) (const f))))
      (splitCoeff Φ a b) at h
  simp only [lTensor_const, rTensor_const, const_comp_const,
    LinearMap.lTensor_comp_rTensor] at h
  rw [comp_const, const_comp] at h
  exact congrFun h n

/-- `fibreTwist` is natural. -/
theorem fibreTwist_natural {V' : Type (max u v)} [AddCommGroup V'] [Module k V']
    {W' : Type (max u v)} [AddCommGroup W'] [Module k W'] {a : Dimodule L V} {a' : Dimodule L V'}
    {b : Dimodule L W} {b' : Dimodule L W'} {f : V →ₗ[k] V'} {f' : W →ₗ[k] W'}
    (hf : Dimodule.IsHom LinearMap.id a a' f) (hf' : Dimodule.IsHom LinearMap.id b b' f')
    (n : ℕ) (z : V ⊗[k] W) :
    fibreTwist Φ a' b' n (TensorProduct.map f f' z) =
      TensorProduct.map f f' (fibreTwist Φ a b n z) := by
  have hs := LinearMap.congr_fun (splitCoeff_natural Φ hf hf' n)
    ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] z)
  have hp : ∀ y, TensorProduct.map (envTheta a') (envTheta b')
      (TensorProduct.map (f.lTensor (UniversalEnvelopingAlgebra k g))
        (f'.lTensor (UniversalEnvelopingAlgebra k g)) y) =
      TensorProduct.map f f' (TensorProduct.map (envTheta a) (envTheta b) y) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [TensorProduct.map_tmul]
      rw [map_envTheta (a := a) (b := a') (fun x v => LinearMap.congr_fun (hf.map_act x) v),
        map_envTheta (a := b) (b := b') (fun x v => LinearMap.congr_fun (hf'.map_act x) v)]
    | add s t hs ht => simp only [map_add, hs, ht]
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul] at hs
  simp only [fibreTwist, LinearMap.comp_apply, TensorProduct.mk_apply, hs, hp]

/-- The equation of a tensor structure of the forgetful functor. -/
theorem fibreTwist_assoc {Z : Type (max u v)} [AddCommGroup Z] [Module k Z] (a : Dimodule L V)
    (b : Dimodule L W) (c : Dimodule L Z) :
    FormalHom.comp (const (TensorProduct.assoc k V W Z).toLinearMap)
        (FormalHom.comp (FormalHom.rTensor Z (fibreTwist Φ a b))
          (fibreTwist Φ (a.tensor b) c)) =
      FormalHom.comp (FormalHom.lTensor V (fibreTwist Φ b c))
        (FormalHom.comp (fibreTwist Φ a (b.tensor c)) (Dimodule.assocSeries Φ.1 a b c)) := by
  let e := envDimod L
  let P : (UniversalEnvelopingAlgebra k g ⊗[k] V) ⊗[k]
      ((UniversalEnvelopingAlgebra k g ⊗[k] W) ⊗[k] (UniversalEnvelopingAlgebra k g ⊗[k] Z))
      →ₗ[k] V ⊗[k] (W ⊗[k] Z) :=
    TensorProduct.map (envTheta a) (TensorProduct.map (envTheta b) (envTheta c))
  let Q : ((UniversalEnvelopingAlgebra k g ⊗[k] V) ⊗[k] (UniversalEnvelopingAlgebra k g ⊗[k] W))
      ⊗[k] (UniversalEnvelopingAlgebra k g ⊗[k] Z) →ₗ[k] (V ⊗[k] W) ⊗[k] Z :=
    TensorProduct.map (TensorProduct.map (envTheta a) (envTheta b)) (envTheta c)
  have h := congrArg (fun φ => φ.hom.series) (Quantization.comonoidSplit_assoc (envObj L Φ)
    (ofDimod Φ a) (ofDimod Φ b) (ofDimod Φ c))
  change FormalHom.comp
      (FormalHom.comp (Dimodule.assocSeries Φ.1 (e.tensor a) (e.tensor b) (e.tensor c))
        (FormalHom.rTensor (UniversalEnvelopingAlgebra k g ⊗[k] Z) (splitCoeff Φ a b)))
      (splitCoeff Φ (a.tensor b) c) =
    FormalHom.comp
      (FormalHom.comp (FormalHom.lTensor (UniversalEnvelopingAlgebra k g ⊗[k] V)
          (splitCoeff Φ b c)) (splitCoeff Φ a (b.tensor c)))
      (FormalHom.lTensor (UniversalEnvelopingAlgebra k g) (Dimodule.assocSeries Φ.1 a b c)) at h
  have hA : FormalHom.comp (const P)
      (Dimodule.assocSeries Φ.1 (e.tensor a) (e.tensor b) (e.tensor c)) =
      FormalHom.comp (const (TensorProduct.assoc k V W Z).toLinearMap) (const Q) := by
    have hQ : Q = TensorProduct.map
        (TensorProduct.map (coinvEnvLeft a).toLinearMap (coinvEnvLeft b).toLinearMap)
        (coinvEnvLeft c).toLinearMap ∘ₗ projTriple (e.tensor a) (e.tensor b) (e.tensor c) :=
      TensorProduct.ext_threefold fun x y z => rfl
    have hP : P ∘ₗ (TensorProduct.assoc k (UniversalEnvelopingAlgebra k g ⊗[k] V)
        (UniversalEnvelopingAlgebra k g ⊗[k] W)
        (UniversalEnvelopingAlgebra k g ⊗[k] Z)).toLinearMap =
        (TensorProduct.assoc k V W Z).toLinearMap ∘ₗ Q :=
      TensorProduct.ext_threefold fun x y z => rfl
    rw [Dimodule.assocSeries, ← FormalHom.comp_assoc, const_comp_const, hP, hQ,
      ← LinearMap.comp_assoc, ← const_comp_const, FormalHom.comp_assoc, projTriple_comp_assocEval]
    simp only [const_comp_const, LinearMap.comp_assoc]
  have hB : FormalHom.comp (const Q)
      (FormalHom.rTensor (UniversalEnvelopingAlgebra k g ⊗[k] Z) (splitCoeff Φ a b)) =
      FormalHom.comp (FormalHom.rTensor Z (fibreTwist Φ a b))
        (const (TensorProduct.map (envTheta (a.tensor b)) (envTheta c))) := by
    rw [const_comp, comp_const]
    funext n
    refine TensorProduct.ext' fun x z => ?_
    change TensorProduct.map (envTheta a) (envTheta b) (splitCoeff Φ a b n x) ⊗ₜ[k] envTheta c z = _
    rw [map_envTheta_splitCoeff]
    rfl
  have hE : FormalHom.comp (const P)
      (FormalHom.lTensor (UniversalEnvelopingAlgebra k g ⊗[k] V) (splitCoeff Φ b c)) =
      FormalHom.comp (FormalHom.lTensor V (fibreTwist Φ b c))
        (const (TensorProduct.map (envTheta a) (envTheta (b.tensor c)))) := by
    rw [const_comp, comp_const]
    funext n
    refine TensorProduct.ext' fun x z => ?_
    change envTheta a x ⊗ₜ[k] TensorProduct.map (envTheta b) (envTheta c) (splitCoeff Φ b c n z) = _
    rw [map_envTheta_splitCoeff]
    rfl
  have hD : FormalHom.comp (const (envTheta ((a.tensor b).tensor c)))
      (const (TensorProduct.mk k (UniversalEnvelopingAlgebra k g) ((V ⊗[k] W) ⊗[k] Z) 1)) =
      const LinearMap.id := by
    rw [const_comp_const]
    exact congrArg const (LinearMap.ext fun z => envTheta_one_tmul _ z)
  have hF : FormalHom.comp (const (envTheta (a.tensor (b.tensor c))))
      (FormalHom.comp
        (FormalHom.lTensor (UniversalEnvelopingAlgebra k g) (Dimodule.assocSeries Φ.1 a b c))
        (const (TensorProduct.mk k (UniversalEnvelopingAlgebra k g) ((V ⊗[k] W) ⊗[k] Z) 1))) =
      Dimodule.assocSeries Φ.1 a b c := by
    rw [comp_const, const_comp]
    exact funext fun n => LinearMap.ext fun z => envTheta_one_tmul _ _
  have h' := congrArg (fun F => FormalHom.comp (const P) (FormalHom.comp F
    (const (TensorProduct.mk k (UniversalEnvelopingAlgebra k g) ((V ⊗[k] W) ⊗[k] Z) 1)))) h
  simp only [FormalHom.comp_assoc] at h'
  rw [← FormalHom.comp_assoc (const P), hA, FormalHom.comp_assoc, ← FormalHom.comp_assoc (const Q),
    hB, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (const (TensorProduct.map (envTheta (a.tensor b)) (envTheta c))),
    comp_map_envTheta_splitCoeff, FormalHom.comp_assoc, hD, comp_const_id,
    ← FormalHom.comp_assoc (const P), hE, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (const (TensorProduct.map (envTheta a) (envTheta (b.tensor c)))),
    comp_map_envTheta_splitCoeff, FormalHom.comp_assoc, hF] at h'
  exact h'

/-- `fibreTwist` with the unit object on the left is the identity. -/
theorem lid_fibreTwist (b : Dimodule L W) (n : ℕ) (z : ULift.{v} k ⊗[k] W) :
    SeriesModule.lidEquiv W
        (fibreTwist Φ (Dimodule.trivial L (ULift.{v} k)) b n z) =
      const (SeriesModule.lidEquiv.{u, v} (k := k) W).toLinearMap n z := by
  let ε' : UniversalEnvelopingAlgebra k g →ₗ[k] ULift.{v} k :=
    (ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
      (UniversalEnvelopingAlgebra.hopfAlgebra.counit k g).toLinearMap
  let F : UniversalEnvelopingAlgebra k g ⊗[k] ULift.{v} k →ₗ[k] ULift.{v} k :=
    ε' ∘ₗ (SeriesModule.ridEquiv (UniversalEnvelopingAlgebra k g)).toLinearMap
  have hF : ∀ y, F y = envTheta (Dimodule.trivial L (ULift.{v} k)) y := fun y =>
    (LinearMap.congr_fun (envTheta_trivial (L := L)) y).symm
  have h := congrArg (fun φ => φ.hom.series)
    (Quantization.comonoidSplit_unit_left (envObj L Φ) (ofDimod Φ b))
  change FormalHom.comp
      (FormalHom.comp
        (const (SeriesModule.lidEquiv (UniversalEnvelopingAlgebra k g ⊗[k] W)).toLinearMap)
        (FormalHom.rTensor (UniversalEnvelopingAlgebra k g ⊗[k] W)
          (FormalHom.comp (const ε')
            (const (SeriesModule.ridEquiv (UniversalEnvelopingAlgebra k g)).toLinearMap))))
      (splitCoeff Φ (Dimodule.trivial L (ULift.{v} k)) b) =
    FormalHom.lTensor (UniversalEnvelopingAlgebra k g)
      (const (SeriesModule.lidEquiv W).toLinearMap) at h
  simp only [const_comp_const, rTensor_const, lTensor_const] at h
  rw [const_comp] at h
  have e := congrArg (fun T => envTheta b (T ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] z)))
    (congrFun h n)
  have hp : ∀ y, envTheta b (SeriesModule.lidEquiv (UniversalEnvelopingAlgebra k g ⊗[k] W)
      (LinearMap.rTensor (UniversalEnvelopingAlgebra k g ⊗[k] W) F y)) =
      SeriesModule.lidEquiv W (TensorProduct.map (envTheta (Dimodule.trivial L (ULift.{v} k)))
        (envTheta b) y) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hF]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine ((hp _).symm.trans e).trans ?_
  cases n
  · exact envTheta_one_tmul _ _
  · simp

/-- `fibreTwist` with the unit object on the right is the identity. -/
theorem rid_fibreTwist (a : Dimodule L V) (n : ℕ) (z : V ⊗[k] ULift.{v} k) :
    SeriesModule.ridEquiv V
        (fibreTwist Φ a (Dimodule.trivial L (ULift.{v} k)) n z) =
      const (SeriesModule.ridEquiv.{u, v} (k := k) V).toLinearMap n z := by
  let ε' : UniversalEnvelopingAlgebra k g →ₗ[k] ULift.{v} k :=
    (ULift.moduleEquiv.{u, u, v} (R := k) (M := k)).symm.toLinearMap ∘ₗ
      (UniversalEnvelopingAlgebra.hopfAlgebra.counit k g).toLinearMap
  let F : UniversalEnvelopingAlgebra k g ⊗[k] ULift.{v} k →ₗ[k] ULift.{v} k :=
    ε' ∘ₗ (SeriesModule.ridEquiv (UniversalEnvelopingAlgebra k g)).toLinearMap
  have hF : ∀ y, F y = envTheta (Dimodule.trivial L (ULift.{v} k)) y := fun y =>
    (LinearMap.congr_fun (envTheta_trivial (L := L)) y).symm
  have h := congrArg (fun φ => φ.hom.series)
    (Quantization.comonoidSplit_unit_right (envObj L Φ) (ofDimod Φ a))
  change FormalHom.comp
      (FormalHom.comp
        (const (SeriesModule.ridEquiv (UniversalEnvelopingAlgebra k g ⊗[k] V)).toLinearMap)
        (FormalHom.lTensor (UniversalEnvelopingAlgebra k g ⊗[k] V)
          (FormalHom.comp (const ε')
            (const (SeriesModule.ridEquiv (UniversalEnvelopingAlgebra k g)).toLinearMap))))
      (splitCoeff Φ a (Dimodule.trivial L (ULift.{v} k))) =
    FormalHom.lTensor (UniversalEnvelopingAlgebra k g)
      (const (SeriesModule.ridEquiv V).toLinearMap) at h
  simp only [const_comp_const, lTensor_const] at h
  rw [const_comp] at h
  have e := congrArg (fun T => envTheta a (T ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] z)))
    (congrFun h n)
  have hp : ∀ y, envTheta a (SeriesModule.ridEquiv (UniversalEnvelopingAlgebra k g ⊗[k] V)
      (LinearMap.lTensor (UniversalEnvelopingAlgebra k g ⊗[k] V) F y)) =
      SeriesModule.ridEquiv V (TensorProduct.map (envTheta a)
        (envTheta (Dimodule.trivial L (ULift.{v} k))) y) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hF]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine ((hp _).symm.trans e).trans ?_
  cases n
  · exact envTheta_one_tmul _ _
  · simp

end FormalDimod

end LieBialgebra
