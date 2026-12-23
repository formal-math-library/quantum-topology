/-
Tensor products of dimodules and the infinitesimal braid relations.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Basic

/-!
# Tensor products of Drinfeld–Yetter modules

A dimodule structure on a module acts on each tensor product with that module as a factor.  The
structures coming from different factors commute, so the tensor product of two dimodules is a
dimodule, and the infinitesimal braidings of the factors of an iterated tensor product satisfy
the infinitesimal braid relations.

## Main definitions

* `LieBialgebra.Dimodule.rTensor`, `LieBialgebra.Dimodule.lTensor`: the structures of a factor.
* `LieBialgebra.Dimodule.tensor`: the tensor product.

## Main results

* `LieBialgebra.Dimodule.commute_casimir_add`, `LieBialgebra.Dimodule.commute_casimir_casimir`:
  the infinitesimal braid relations.
-/

open TensorProduct

universe u v v' w w' w''

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieBialgebra.Dimodule

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {g' : Type v'} [LieRing g'] [LieAlgebra k g']
  {L : LieBialgebra k g} {L' : LieBialgebra k g'}
  {V : Type w} [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W] [Module k W]
  {Z : Type w''} [AddCommGroup Z] [Module k Z]

/-- The structure of the first factor of a tensor product. -/
noncomputable def rTensor (a : Dimodule L V) (W : Type w') [AddCommGroup W] [Module k W] :
    Dimodule L (V ⊗[k] W) where
  act := (LinearMap.rTensorHom W).comp a.act
  coact := (TensorProduct.assoc k g V W).toLinearMap ∘ₗ a.coact.rTensor W
  act_lie x y := TensorProduct.ext' fun v w => by
    simp [a.act_lie x y]
  coact_act x := TensorProduct.ext' fun v w => by
    have h := LinearMap.congr_fun (a.coact_act x) v
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coe_rTensorHom,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, h, add_tmul, map_add]
    congr 1
    · congr 1
      · induction a.coact v using TensorProduct.induction_on with
        | zero => simp
        | tmul z u => simp
        | add z u hz hu => simp [map_add, add_tmul, hz, hu]
      · induction a.coact v using TensorProduct.induction_on with
        | zero => simp
        | tmul z u => simp
        | add z u hz hu => simp [map_add, add_tmul, hz, hu]
    · induction L.cobracket x using TensorProduct.induction_on with
      | zero => simp
      | tmul z u => simp
      | add z u hz hu => simp [map_add, add_tmul, hz, hu]
  coassoc := TensorProduct.ext' fun v w => by
    have hA : ∀ z : g ⊗[k] V,
        ((TensorProduct.assoc k g V W).toLinearMap ∘ₗ a.coact.rTensor W).lTensor g
            (TensorProduct.assoc k g V W (z ⊗ₜ[k] w)) =
          (TensorProduct.assoc k g V W).toLinearMap.lTensor g
            (TensorProduct.assoc k g (g ⊗[k] V) W (a.coact.lTensor g z ⊗ₜ[k] w)) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul z u => simp
      | add z u hz hu => simp only [map_add, add_tmul, hz, hu]
    have hB : ∀ z : g ⊗[k] V, (TensorProduct.assoc k g g (V ⊗[k] W))
          (L.cobracket.rTensor (V ⊗[k] W) (TensorProduct.assoc k g V W (z ⊗ₜ[k] w))) =
          (TensorProduct.assoc k g V W).toLinearMap.lTensor g
            (TensorProduct.assoc k g (g ⊗[k] V) W
              (TensorProduct.assoc k g g V (L.cobracket.rTensor V z) ⊗ₜ[k] w)) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul z u =>
        simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul]
        induction L.cobracket z using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp
        | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
      | add z u hz hu => simp only [map_add, add_tmul, hz, hu]
    have hC : ∀ y : g ⊗[k] (g ⊗[k] V),
        TensorProduct.leftComm k g g (V ⊗[k] W)
          ((TensorProduct.assoc k g V W).toLinearMap.lTensor g
            (TensorProduct.assoc k g (g ⊗[k] V) W (y ⊗ₜ[k] w))) =
        (TensorProduct.assoc k g V W).toLinearMap.lTensor g
          (TensorProduct.assoc k g (g ⊗[k] V) W
            (TensorProduct.leftComm k g g V y ⊗ₜ[k] w)) := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul z u =>
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp
        | add p q hp hq => simp only [map_add, tmul_add, add_tmul, hp, hq]
      | add z u hz hu => simp only [map_add, add_tmul, hz, hu]
    have h := LinearMap.congr_fun a.coassoc v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe] at h
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe]
    rw [hA, hB, hC, ← map_add, ← map_add, ← add_tmul, ← h]

/-- The structure of the second factor of a tensor product. -/
noncomputable def lTensor (b : Dimodule L W) (V : Type w) [AddCommGroup V] [Module k V] :
    Dimodule L (V ⊗[k] W) where
  act := (LinearMap.lTensorHom V).comp b.act
  coact := (TensorProduct.leftComm k V g W).toLinearMap ∘ₗ b.coact.lTensor V
  act_lie x y := TensorProduct.ext' fun v w => by
    simp [b.act_lie x y]
  coact_act x := TensorProduct.ext' fun v w => by
    have h := LinearMap.congr_fun (b.coact_act x) w
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coe_lTensorHom,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, h, tmul_add, map_add]
    congr 1
    · congr 1
      · induction b.coact w using TensorProduct.induction_on with
        | zero => simp
        | tmul z u => simp
        | add z u hz hu => simp [map_add, tmul_add, hz, hu]
      · induction b.coact w using TensorProduct.induction_on with
        | zero => simp
        | tmul z u => simp
        | add z u hz hu => simp [map_add, tmul_add, hz, hu]
    · induction L.cobracket x using TensorProduct.induction_on with
      | zero => simp
      | tmul z u => simp
      | add z u hz hu => simp [map_add, tmul_add, hz, hu]
  coassoc := TensorProduct.ext' fun v w => by
    have hA : ∀ z : g ⊗[k] W,
        ((TensorProduct.leftComm k V g W).toLinearMap ∘ₗ b.coact.lTensor V).lTensor g
            (TensorProduct.leftComm k V g W (v ⊗ₜ[k] z)) =
          (TensorProduct.leftComm k V g W).toLinearMap.lTensor g
            (TensorProduct.leftComm k V g (g ⊗[k] W) (v ⊗ₜ[k] b.coact.lTensor g z)) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul z u => simp
      | add z u hz hu => simp only [map_add, tmul_add, hz, hu]
    have hB : ∀ z : g ⊗[k] W, (TensorProduct.assoc k g g (V ⊗[k] W))
          (L.cobracket.rTensor (V ⊗[k] W) (TensorProduct.leftComm k V g W (v ⊗ₜ[k] z))) =
          (TensorProduct.leftComm k V g W).toLinearMap.lTensor g
            (TensorProduct.leftComm k V g (g ⊗[k] W)
              (v ⊗ₜ[k] TensorProduct.assoc k g g W (L.cobracket.rTensor W z))) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul z u =>
        simp only [TensorProduct.leftComm_tmul, LinearMap.rTensor_tmul]
        induction L.cobracket z using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp
        | add p q hp hq => simp only [map_add, tmul_add, add_tmul, hp, hq]
      | add z u hz hu => simp only [map_add, tmul_add, hz, hu]
    have hC : ∀ y : g ⊗[k] (g ⊗[k] W),
        TensorProduct.leftComm k g g (V ⊗[k] W)
          ((TensorProduct.leftComm k V g W).toLinearMap.lTensor g
            (TensorProduct.leftComm k V g (g ⊗[k] W) (v ⊗ₜ[k] y))) =
        (TensorProduct.leftComm k V g W).toLinearMap.lTensor g
          (TensorProduct.leftComm k V g (g ⊗[k] W)
            (v ⊗ₜ[k] TensorProduct.leftComm k g g W y)) := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul z u =>
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul p q => simp
        | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
      | add z u hz hu => simp only [map_add, tmul_add, hz, hu]
    have h := LinearMap.congr_fun b.coassoc w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe] at h
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe]
    rw [hA, hB, hC, ← map_add, ← map_add, ← tmul_add, ← h]

/-- A structure on the left factor acts through that factor. -/
@[simp] theorem rTensor_act (a : Dimodule L V) (x : g) :
    (a.rTensor W).act x = (a.act x).rTensor W := rfl

/-- A structure on the right factor acts through that factor. -/
@[simp] theorem lTensor_act (b : Dimodule L W) (x : g) :
    (b.lTensor V).act x = (b.act x).lTensor V := rfl

/-- The coaction of a structure on the left factor is that of the factor, reassociated. -/
theorem rTensor_coact (a : Dimodule L V) :
    (a.rTensor W).coact = (TensorProduct.assoc k g V W).toLinearMap ∘ₗ a.coact.rTensor W := rfl

/-- The coaction of a structure on the right factor is that of the factor, with `g` moved to the
front. -/
theorem lTensor_coact (b : Dimodule L W) :
    (b.lTensor V).coact = (TensorProduct.leftComm k V g W).toLinearMap ∘ₗ b.coact.lTensor V := rfl

/-- The structures of two factors commute. -/
theorem commutes_rTensor_lTensor (a : Dimodule L V) (b : Dimodule L W) :
    Commutes (a.rTensor W) (b.lTensor V) where
  act_act x y := TensorProduct.ext' fun v w => by simp
  coact_act x := TensorProduct.ext' fun v w => by
    simp only [rTensor_act, lTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    induction b.coact w using TensorProduct.induction_on with
    | zero => simp
    | tmul z u => simp
    | add z u hz hu => simp only [map_add, tmul_add, hz, hu]
  coact_act' x := TensorProduct.ext' fun v w => by
    simp only [lTensor_act, rTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    induction a.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul z u => simp
    | add z u hz hu => simp only [map_add, add_tmul, hz, hu]
  coact_coact := TensorProduct.ext' fun v w => by
    let K : (g ⊗[k] V) ⊗[k] (g ⊗[k] W) →ₗ[k] g ⊗[k] (g ⊗[k] (V ⊗[k] W)) :=
      (TensorProduct.leftComm k V g W).toLinearMap.lTensor g ∘ₗ
        (TensorProduct.assoc k g V (g ⊗[k] W)).toLinearMap
    have h₁ : ∀ z : g ⊗[k] V,
        ((TensorProduct.leftComm k V g W).toLinearMap ∘ₗ b.coact.lTensor V).lTensor g
          (TensorProduct.assoc k g V W (z ⊗ₜ[k] w)) = K (z ⊗ₜ[k] b.coact w) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [K]
      | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
    have h₂ : ∀ (y : g ⊗[k] V) (p : g) (q : W),
        TensorProduct.leftComm k g g (V ⊗[k] W)
          (p ⊗ₜ[k] TensorProduct.assoc k g V W (y ⊗ₜ[k] q)) = K (y ⊗ₜ[k] (p ⊗ₜ[k] q)) :=
      fun y p q => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul z u => simp [K]
      | add z u hz hu => simp only [map_add, tmul_add, add_tmul, hz, hu]
    have h₃ : ∀ z : g ⊗[k] W,
        TensorProduct.leftComm k g g (V ⊗[k] W)
          (((TensorProduct.assoc k g V W).toLinearMap ∘ₗ a.coact.rTensor W).lTensor g
            (TensorProduct.leftComm k V g W (v ⊗ₜ[k] z))) = K (a.coact v ⊗ₜ[k] z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simpa using h₂ (a.coact v) p q
      | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
    simp only [rTensor_coact, lTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    rw [h₁, h₃]

/-- The tensor product of two dimodules. -/
noncomputable def tensor (a : Dimodule L V) (b : Dimodule L W) : Dimodule L (V ⊗[k] W) :=
  (a.rTensor W).add (b.lTensor V) (commutes_rTensor_lTensor a b)

/-- Two structures of one factor that commute also commute on the tensor product. -/
theorem Commutes.rTensor {a b : Dimodule L V} (h : Commutes a b) :
    Commutes (a.rTensor W) (b.rTensor W) where
  act_act x y := TensorProduct.ext' fun v w => by
    simpa using congrArg (· ⊗ₜ[k] w) (LinearMap.congr_fun (h.act_act x y) v)
  coact_act x := TensorProduct.ext' fun v w => by
    have e := LinearMap.congr_fun (h.coact_act x) v
    simp only [LinearMap.comp_apply] at e
    simp only [rTensor_act, rTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, e]
    induction b.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul z u => simp
    | add z u hz hu => simp only [map_add, add_tmul, hz, hu]
  coact_act' x := TensorProduct.ext' fun v w => by
    have e := LinearMap.congr_fun (h.coact_act' x) v
    simp only [LinearMap.comp_apply] at e
    simp only [rTensor_act, rTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, e]
    induction a.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul z u => simp
    | add z u hz hu => simp only [map_add, add_tmul, hz, hu]
  coact_coact := TensorProduct.ext' fun v w => by
    have hA : ∀ (c : Dimodule L V) (z : g ⊗[k] V),
        ((TensorProduct.assoc k g V W).toLinearMap ∘ₗ c.coact.rTensor W).lTensor g
            (TensorProduct.assoc k g V W (z ⊗ₜ[k] w)) =
          (TensorProduct.assoc k g V W).toLinearMap.lTensor g
            (TensorProduct.assoc k g (g ⊗[k] V) W (c.coact.lTensor g z ⊗ₜ[k] w)) := fun c z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul z u => simp
      | add z u hz hu => simp only [map_add, add_tmul, hz, hu]
    have e := LinearMap.congr_fun h.coact_coact v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
    simp only [rTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
    rw [hA, hA, e]
    induction a.coact.lTensor g (b.coact v) using TensorProduct.induction_on with
    | zero => simp
    | tmul z u =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add p q hp hq => simp only [map_add, tmul_add, add_tmul, hp, hq]
    | add z u hz hu => simp only [map_add, add_tmul, hz, hu]

namespace IsHom

variable {V' : Type*} [AddCommGroup V'] [Module k V'] {W' : Type*} [AddCommGroup W'] [Module k W']
  {φ : g →ₗ[k] g'} {f : V →ₗ[k] V'} {h : W →ₗ[k] W'}

/-- The tensor product of a map of dimodules and a linear map respects the structures of the left
factor. -/
theorem rTensor {a : Dimodule L V} {a' : Dimodule L' V'} (ha : IsHom φ a a' f) (h : W →ₗ[k] W') :
    IsHom φ (a.rTensor W) (a'.rTensor W') (TensorProduct.map f h) where
  map_act x := TensorProduct.ext' fun v w => by
    have e := LinearMap.congr_fun (ha.map_act x) v
    simp only [LinearMap.comp_apply] at e
    simp [e]
  map_coact := TensorProduct.ext' fun v w => by
    have e := LinearMap.congr_fun ha.map_coact v
    simp only [LinearMap.comp_apply] at e
    simp only [rTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.map_tmul, ← e]
    induction a.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul z u => simp
    | add z u hz hu => simp only [_root_.map_add, add_tmul, hz, hu]

/-- The tensor product of a linear map and a map of dimodules respects the structures of the right
factor. -/
theorem lTensor {b : Dimodule L W} {b' : Dimodule L' W'} (f : V →ₗ[k] V') (hb : IsHom φ b b' h) :
    IsHom φ (b.lTensor V) (b'.lTensor V') (TensorProduct.map f h) where
  map_act x := TensorProduct.ext' fun v w => by
    have e := LinearMap.congr_fun (hb.map_act x) w
    simp only [LinearMap.comp_apply] at e
    simp [e]
  map_coact := TensorProduct.ext' fun v w => by
    have e := LinearMap.congr_fun hb.map_coact w
    simp only [LinearMap.comp_apply] at e
    simp only [lTensor_coact, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.map_tmul, ← e]
    induction b.coact w using TensorProduct.induction_on with
    | zero => simp
    | tmul z u => simp
    | add z u hz hu => simp only [_root_.map_add, tmul_add, hz, hu]

/-- The tensor product of two maps of dimodules is a map of the tensor products. -/
theorem tensor {a : Dimodule L V} {a' : Dimodule L' V'} {b : Dimodule L W} {b' : Dimodule L' W'}
    (ha : IsHom φ a a' f) (hb : IsHom φ b b' h) :
    IsHom φ (a.tensor b) (a'.tensor b') (TensorProduct.map f h) :=
  (ha.rTensor h).add_structure (hb.lTensor f)

end IsHom

/-- The associator respects the structure of the first of three factors. -/
theorem isHom_assoc_fst (a : Dimodule L V) :
    IsHom LinearMap.id ((a.rTensor W).rTensor Z) (a.rTensor (W ⊗[k] Z))
      (TensorProduct.assoc k V W Z).toLinearMap where
  map_act x := TensorProduct.ext_threefold fun v w z => by simp
  map_coact := TensorProduct.ext_threefold fun v w z => by
    simp only [rTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul]
    induction a.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [map_add, add_tmul, hp, hq]

/-- The associator respects the structure of the second of three factors. -/
theorem isHom_assoc_snd (b : Dimodule L W) :
    IsHom LinearMap.id ((b.lTensor V).rTensor Z) ((b.rTensor Z).lTensor V)
      (TensorProduct.assoc k V W Z).toLinearMap where
  map_act x := TensorProduct.ext_threefold fun v w z => by simp
  map_coact := TensorProduct.ext_threefold fun v w z => by
    simp only [rTensor_coact, lTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    induction b.coact w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [map_add, tmul_add, add_tmul, hp, hq]

/-- The associator respects the structure of the third of three factors. -/
theorem isHom_assoc_trd (c : Dimodule L Z) :
    IsHom LinearMap.id (c.lTensor (V ⊗[k] W)) ((c.lTensor W).lTensor V)
      (TensorProduct.assoc k V W Z).toLinearMap where
  map_act x := TensorProduct.ext_threefold fun v w z => by simp
  map_coact := TensorProduct.ext_threefold fun v w z => by
    simp only [lTensor_coact, LinearMap.comp_apply,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    induction c.coact z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq]

/-- The flip carries the structure of a left factor to that of a right factor. -/
theorem isHom_comm (a : Dimodule L V) :
    IsHom LinearMap.id (a.rTensor W) (a.lTensor W) (TensorProduct.comm k V W).toLinearMap where
  map_act x := TensorProduct.ext' fun v w => by simp
  map_coact := TensorProduct.ext' fun v w => by
    simp only [rTensor_coact, lTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
    induction a.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [map_add, tmul_add, add_tmul, hp, hq]

/-- The flip carries the structure of a right factor to that of a left factor. -/
theorem isHom_comm' (b : Dimodule L W) :
    IsHom LinearMap.id (b.lTensor V) (b.rTensor V) (TensorProduct.comm k V W).toLinearMap := by
  simpa using (isHom_comm (W := V) b).symm

/-- An endomorphism that is a morphism for two structures commutes with their infinitesimal
braiding. -/
theorem IsHom.commute_casimir {a b : Dimodule L V} {T : Module.End k V}
    (ha : IsHom LinearMap.id a a T) (hb : IsHom LinearMap.id b b T) :
    Commute T (Dimodule.casimir a b) :=
  ha.casimir hb

/-- The infinitesimal braid relation on three legs. -/
theorem commute_casimir_add {a b c : Dimodule L V} (hab : Commutes a b) (hac : Commutes a c)
    (hbc : Commutes b c) :
    Commute (casimir a b) (casimir a c + casimir b c) := by
  rw [← casimir_add_left a b c hab]
  exact (isHom_casimir_add hab).commute_casimir
    (isHom_casimir_of_commutes hac.symm hbc.symm)

/-- The infinitesimal braid relation on two disjoint pairs of legs. -/
theorem commute_casimir_casimir {a b c d : Dimodule L V} (hac : Commutes a c) (had : Commutes a d)
    (hbc : Commutes b c) (hbd : Commutes b d) : Commute (casimir a b) (casimir c d) :=
  (isHom_casimir_of_commutes hac.symm hbc.symm).commute_casimir
    (isHom_casimir_of_commutes had.symm hbd.symm)

end LieBialgebra.Dimodule
