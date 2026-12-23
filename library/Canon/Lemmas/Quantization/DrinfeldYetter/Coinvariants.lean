/-
The functor of coinvariants.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Category
import Canon.Lemmas.Quantization.OplaxComonoid

/-!
# Coinvariants of dimodules

The quotient `V / gV` of a dimodule is a braided oplax monoidal functor to modules with series of
linear maps: the associator and the braiding become trivial there, since the infinitesimal
braiding is killed by the projections to the coinvariants of the factors.

## Main definitions

* `LieBialgebra.Dimodule.coinvSub`: the submodule `gV`.
* `LieBialgebra.FormalDimod.coinvariants`: the functor.
-/

open CategoryTheory MonoidalCategory FormalHom TensorProduct

universe u v v' w w'

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieBialgebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

namespace Dimodule

variable {L : LieBialgebra k g} {V : Type w} [AddCommGroup V] [Module k V]
  {W : Type w'} [AddCommGroup W] [Module k W]

/-- The submodule spanned by the values of the action. -/
noncomputable def coinvSub (a : Dimodule L V) : Submodule k V :=
  LinearMap.range a.actMap

/-- A value of the action lies in the submodule killed in the coinvariants. -/
theorem act_mem_coinvSub (a : Dimodule L V) (x : g) (v : V) : a.act x v ∈ a.coinvSub :=
  ⟨x ⊗ₜ[k] v, a.actMap_tmul x v⟩

/-- A value of the action has zero class in the coinvariants. -/
@[simp]
theorem mk_act (a : Dimodule L V) (x : g) (v : V) :
    (Submodule.Quotient.mk (a.act x v) : V ⧸ a.coinvSub) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (a.act_mem_coinvSub x v)

/-- The projection to the coinvariants kills the action map. -/
theorem mkQ_comp_actMap (a : Dimodule L V) : a.coinvSub.mkQ ∘ₗ a.actMap = 0 :=
  LinearMap.ext fun z => (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩

/-- A submodule that contains all values of the action contains `gV`. -/
theorem coinvSub_le {a : Dimodule L V} {P : Submodule k V} (h : ∀ x v, a.act x v ∈ P) :
    a.coinvSub ≤ P := by
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact P.zero_mem
  | tmul x v => rw [actMap_tmul]; exact h x v
  | add s t hs ht => rw [map_add]; exact P.add_mem hs ht

/-- A morphism takes `gV` into `gW`. -/
theorem IsHom.coinvSub_le {g' : Type v'} [LieRing g'] [LieAlgebra k g'] {L' : LieBialgebra k g'}
    {φ : g →ₗ[k] g'} {a : Dimodule L V} {b : Dimodule L' W} {h : V →ₗ[k] W}
    (hh : IsHom φ a b h) : a.coinvSub ≤ b.coinvSub.comap h :=
  Dimodule.coinvSub_le fun x v => by
    rw [Submodule.mem_comap]
    have e : h (a.act x v) = b.act (φ x) (h v) := LinearMap.congr_fun (hh.map_act x) v
    rw [e]
    exact b.act_mem_coinvSub _ _

/-- The map of coinvariants of a morphism. -/
noncomputable def IsHom.coinvMap {g' : Type v'} [LieRing g'] [LieAlgebra k g']
    {L' : LieBialgebra k g'} {φ : g →ₗ[k] g'} {a : Dimodule L V} {b : Dimodule L' W}
    {h : V →ₗ[k] W} (hh : IsHom φ a b h) : V ⧸ a.coinvSub →ₗ[k] W ⧸ b.coinvSub :=
  a.coinvSub.mapQ b.coinvSub h hh.coinvSub_le

/-- The map of coinvariants of a morphism takes the class of `v` to the class of its image. -/
@[simp]
theorem IsHom.coinvMap_mk {g' : Type v'} [LieRing g'] [LieAlgebra k g']
    {L' : LieBialgebra k g'} {φ : g →ₗ[k] g'} {a : Dimodule L V} {b : Dimodule L' W}
    {h : V →ₗ[k] W} (hh : IsHom φ a b h) (v : V) :
    hh.coinvMap (Submodule.Quotient.mk v) = Submodule.Quotient.mk (h v) :=
  rfl

/-- The projection of a tensor product to the tensor product of the coinvariants. -/
noncomputable def projPair (a : Dimodule L V) (b : Dimodule L W) :
    V ⊗[k] W →ₗ[k] (V ⧸ a.coinvSub) ⊗[k] (W ⧸ b.coinvSub) :=
  TensorProduct.map a.coinvSub.mkQ b.coinvSub.mkQ

/-- The projection to the tensor product of the coinvariants kills `g (V ⊗ W)`. -/
theorem coinvSub_tensor_le (a : Dimodule L V) (b : Dimodule L W) :
    (a.tensor b).coinvSub ≤ LinearMap.ker (projPair a b) :=
  Dimodule.coinvSub_le fun x z => by
    rw [LinearMap.mem_ker]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [tensor, projPair]
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]

/-- The comparison of the coinvariants of a tensor product. -/
noncomputable def coinvSplit (a : Dimodule L V) (b : Dimodule L W) :
    (V ⊗[k] W) ⧸ (a.tensor b).coinvSub →ₗ[k] (V ⧸ a.coinvSub) ⊗[k] (W ⧸ b.coinvSub) :=
  (a.tensor b).coinvSub.liftQ (projPair a b) (coinvSub_tensor_le a b)

/-- The splitting map sends the class of a pure tensor to the tensor of the classes. -/
@[simp]
theorem coinvSplit_mk (a : Dimodule L V) (b : Dimodule L W) (v : V) (w : W) :
    coinvSplit a b (Submodule.Quotient.mk (v ⊗ₜ[k] w)) =
      Submodule.Quotient.mk v ⊗ₜ[k] Submodule.Quotient.mk w :=
  rfl

/-- The projections to the coinvariants kill the infinitesimal braiding. -/
theorem projPair_comp_casimir (a : Dimodule L V) (b : Dimodule L W) :
    projPair a b ∘ₗ casimir (a.rTensor W) (b.lTensor V) = 0 := by
  have h₁ : ∀ z, projPair a b ((a.rTensor W).actMap z) = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp [projPair]
      | add s t hs ht => rw [tmul_add, map_add, map_add, hs, ht, add_zero]
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
  have h₂ : ∀ z, projPair a b ((b.lTensor V).actMap z) = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp [projPair]
      | add s t hs ht => rw [tmul_add, map_add, map_add, hs, ht, add_zero]
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
  ext v w
  simp [casimir, contract, h₁, h₂]

end Dimodule

set_option maxSynthPendingDepth 3

namespace FormalDimod

variable [Algebra ℚ k] {L : LieBialgebra k g} {Φ : UnitAssociator k}

/-- The coinvariants of the coefficients of a morphism. -/
noncomputable def coinvSeries {X Y : FormalDimod.{u, v, w} L Φ} (f : X ⟶ Y) :
    ℕ → (X.obj.carrier ⧸ X.dimod.coinvSub) →ₗ[k] (Y.obj.carrier ⧸ Y.dimod.coinvSub) :=
  fun n => (f.isHom n).coinvMap

/-- The series of maps of coinvariants is computed on representatives. -/
theorem coinvSeries_mk {X Y : FormalDimod.{u, v, w} L Φ} (f : X ⟶ Y) (n : ℕ)
    (v : X.obj.carrier) :
    coinvSeries f n (Submodule.Quotient.mk v) = Submodule.Quotient.mk (f.hom.series n v) :=
  rfl

omit [Algebra ℚ k] in
/-- A series out of a quotient is determined by its composite with the projection. -/
theorem quotient_series_ext {V M : Type*} [AddCommGroup V] [Module k V] [AddCommGroup M]
    [Module k M] {P : Submodule k V} {F G : ℕ → (V ⧸ P) →ₗ[k] M}
    (h : comp F (const P.mkQ) = comp G (const P.mkQ)) : F = G := by
  rw [comp_const, comp_const] at h
  exact funext fun n => Submodule.linearMap_qext _ (congrFun h n)

/-- The functor of coinvariants. -/
noncomputable def coinvariants (L : LieBialgebra k g) (Φ : UnitAssociator k) :
    FormalDimod.{u, v, w} L Φ ⥤ SeriesModule.{u, w} k where
  obj X := ⟨X.obj.carrier ⧸ X.dimod.coinvSub⟩
  map f := ⟨coinvSeries f⟩
  map_id X := SeriesModule.hom_ext <| funext fun n => Submodule.linearMap_qext _ <| by
    ext v
    cases n
    · rfl
    · exact Submodule.Quotient.mk_zero _
  map_comp f g := SeriesModule.hom_ext <| funext fun n => Submodule.linearMap_qext _ <| by
    ext v
    change Submodule.Quotient.mk ((f ≫ g).hom.series n v) =
      comp (coinvSeries g) (coinvSeries f) n (Submodule.Quotient.mk v)
    simp only [hom_comp, SeriesModule.series_comp, FormalHom.comp_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, coinvSeries_mk]
    exact map_sum (Submodule.mkQ _) _ _

/-- The projection to the coinvariants absorbs the exponential of the infinitesimal braiding. -/
theorem projPair_comp_halfExp {V : Type*} [AddCommGroup V] [Module k V] {W : Type*}
    [AddCommGroup W] [Module k W] (a : Dimodule L V) (b : Dimodule L W) :
    comp (const (Dimodule.projPair a b))
        (ofSeries (PowerSeries.halfExp k (Dimodule.casimir (a.rTensor W) (b.lTensor V)))) =
      const (Dimodule.projPair a b) := by
  rw [const_comp_ofSeries_halfExp (a' := 0) (by rw [Dimodule.projPair_comp_casimir, LinearMap.zero_comp]),
    PowerSeries.halfExp_zero, ofSeries_one, const_id_comp]

/-- The projection of three factors to the coinvariants. -/
noncomputable def projTriple {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (a : Dimodule L A) (b : Dimodule L B)
    (c : Dimodule L C) :
    (A ⊗[k] B) ⊗[k] C →ₗ[k] ((A ⧸ a.coinvSub) ⊗[k] (B ⧸ b.coinvSub)) ⊗[k] (C ⧸ c.coinvSub) :=
  TensorProduct.map (Dimodule.projPair a b) c.coinvSub.mkQ

/-- The projection to three coinvariants absorbs the value of the associator. -/
theorem projTriple_comp_assocEval {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (a : Dimodule L A) (b : Dimodule L B)
    (c : Dimodule L C) :
    comp (const (projTriple a b c)) (ofSeries (Dimodule.assocEval Φ.1 a b c)) =
      const (projTriple a b c) := by
  have h₁ : projTriple a b c ∘ₗ
      Dimodule.casimir (Dimodule.fst₃ a B C) (Dimodule.snd₃ b A C) = 0 := by
    rw [Dimodule.casimir_rTensor]
    refine TensorProduct.ext' fun z w => ?_
    have e := LinearMap.congr_fun (Dimodule.projPair_comp_casimir a b) z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at e
    simp [projTriple, e]
  have h₂ : projTriple a b c ∘ₗ
      Dimodule.casimir (Dimodule.snd₃ b A C) (Dimodule.trd₃ c A B) = 0 := by
    have hA := (Dimodule.isHom_assoc_snd (V := A) (Z := C) b).casimir
      (Dimodule.isHom_assoc_trd (V := A) (W := B) c)
    rw [Dimodule.casimir_lTensor] at hA
    have hproj : projTriple a b c =
        (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
          TensorProduct.map a.coinvSub.mkQ (Dimodule.projPair b c) ∘ₗ
            (TensorProduct.assoc k A B C).toLinearMap :=
      TensorProduct.ext_threefold fun x y z => by simp [projTriple, Dimodule.projPair]
    rw [hproj, LinearMap.comp_assoc, LinearMap.comp_assoc, hA]
    refine TensorProduct.ext_threefold fun x y z => ?_
    have e := LinearMap.congr_fun (Dimodule.projPair_comp_casimir b c) (y ⊗ₜ[k] z)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at e
    simp [e]
  rw [Dimodule.assocEval, const_comp_ofSeries_eval (a' := 0) (b' := 0)
      (by rw [h₁, LinearMap.zero_comp]) (by rw [h₂, LinearMap.zero_comp]),
    Associator.eval_zero_zero Φ.2.groupLike.component_zero, ofSeries_one, const_id_comp]

/-- The identification of the coinvariants of the zero structure on the unit. -/
noncomputable def unitCoinv (L : LieBialgebra k g) :
    (ULift.{w} k ⧸ (Dimodule.trivial L (ULift.{w} k)).coinvSub) →ₗ[k] ULift.{w} k :=
  (Dimodule.trivial L (ULift.{w} k)).coinvSub.liftQ LinearMap.id
    (Dimodule.coinvSub_le fun x v => by simp)

/-- The splitting maps are coassociative for the deformed constraint. -/
theorem coinv_assoc {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] (a : Dimodule L A) (b : Dimodule L B) (c : Dimodule L C) :
    comp (comp
          (const (TensorProduct.assoc k (A ⧸ a.coinvSub) (B ⧸ b.coinvSub)
            (C ⧸ c.coinvSub)).toLinearMap)
          (rTensor (C ⧸ c.coinvSub) (const (Dimodule.coinvSplit a b))))
        (const (Dimodule.coinvSplit (a.tensor b) c)) =
      comp (comp (lTensor (A ⧸ a.coinvSub) (const (Dimodule.coinvSplit b c)))
          (const (Dimodule.coinvSplit a (b.tensor c))))
        (fun n => (Dimodule.isHom_assocSeries Φ.1 a b c n).coinvMap) := by
  refine quotient_series_ext ?_
  have hq : comp (fun n => (Dimodule.isHom_assocSeries Φ.1 a b c n).coinvMap)
      (const ((a.tensor b).tensor c).coinvSub.mkQ) =
      comp (const (a.tensor (b.tensor c)).coinvSub.mkQ) (Dimodule.assocSeries Φ.1 a b c) := by
    rw [comp_const, const_comp]
    rfl
  let T := (TensorProduct.assoc k (A ⧸ a.coinvSub) (B ⧸ b.coinvSub)
    (C ⧸ c.coinvSub)).toLinearMap ∘ₗ projTriple a b c
  have hR : comp (comp (comp (lTensor (A ⧸ a.coinvSub) (const (Dimodule.coinvSplit b c)))
          (const (Dimodule.coinvSplit a (b.tensor c))))
        (fun n => (Dimodule.isHom_assocSeries Φ.1 a b c n).coinvMap))
        (const ((a.tensor b).tensor c).coinvSub.mkQ) =
      comp (const T) (ofSeries (Dimodule.assocEval Φ.1 a b c)) := by
    rw [FormalHom.comp_assoc, hq, Dimodule.assocSeries]
    simp only [← FormalHom.comp_assoc, lTensor_const, const_comp_const]
    congr 2
    exact TensorProduct.ext_threefold fun x y z => rfl
  rw [hR, ← const_comp_const, FormalHom.comp_assoc (const _) (const (projTriple a b c)),
    projTriple_comp_assocEval, const_comp_const]
  simp only [rTensor_const, const_comp_const]
  congr 1
  exact TensorProduct.ext_threefold fun x y z => rfl

omit [Algebra ℚ k] in
/-- The splitting map is natural in the left factor. -/
theorem coinv_natural_left {A B A' : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup A'] [Module k A'] {a : Dimodule L A} {b : Dimodule L B}
    {a' : Dimodule L A'} {f : ℕ → A →ₗ[k] A'}
    (hf : ∀ n, Dimodule.IsHom LinearMap.id a a' (f n))
    (hfb : ∀ n, Dimodule.IsHom LinearMap.id (a.tensor b) (a'.tensor b) ((f n).rTensor B)) :
    comp (rTensor (B ⧸ b.coinvSub) fun n => (hf n).coinvMap) (const (Dimodule.coinvSplit a b)) =
      comp (const (Dimodule.coinvSplit a' b)) (fun n => (hfb n).coinvMap) := by
  rw [comp_const, const_comp]
  exact funext fun n => Submodule.linearMap_qext _ (TensorProduct.ext' fun _ _ => rfl)

omit [Algebra ℚ k] in
/-- The splitting map is natural in the right factor. -/
theorem coinv_natural_right {A B B' : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup B'] [Module k B'] {a : Dimodule L A} {b : Dimodule L B}
    {b' : Dimodule L B'} {f : ℕ → B →ₗ[k] B'}
    (hf : ∀ n, Dimodule.IsHom LinearMap.id b b' (f n))
    (haf : ∀ n, Dimodule.IsHom LinearMap.id (a.tensor b) (a.tensor b') ((f n).lTensor A)) :
    comp (lTensor (A ⧸ a.coinvSub) fun n => (hf n).coinvMap) (const (Dimodule.coinvSplit a b)) =
      comp (const (Dimodule.coinvSplit a b')) (fun n => (haf n).coinvMap) := by
  rw [comp_const, const_comp]
  exact funext fun n => Submodule.linearMap_qext _ (TensorProduct.ext' fun _ _ => rfl)

omit [Algebra ℚ k] in
/-- The splitting map is compatible with the left unit isomorphism. -/
theorem coinv_left_unit {A : Type*} [AddCommGroup A] [Module k A] (a : Dimodule L A)
    {e : A →ₗ[k] ULift.{w} k ⊗[k] A}
    (he : Dimodule.IsHom LinearMap.id a ((Dimodule.trivial L (ULift.{w} k)).tensor a) e)
    (hlid : e = (SeriesModule.lidEquiv A).symm.toLinearMap) :
    (SeriesModule.lidEquiv.{u, w} (A ⧸ a.coinvSub)).symm.toLinearMap =
      (unitCoinv L).rTensor (A ⧸ a.coinvSub) ∘ₗ
        Dimodule.coinvSplit (Dimodule.trivial L (ULift.{w} k)) a ∘ₗ he.coinvMap := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change (SeriesModule.lidEquiv (A ⧸ a.coinvSub)).symm (Submodule.Quotient.mk v) = _
  rw [LinearEquiv.symm_apply_eq]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Dimodule.IsHom.coinvMap_mk, hlid,
    LinearEquiv.coe_coe]
  obtain ⟨y, rfl⟩ : ∃ y, SeriesModule.lidEquiv.{u, w} (k := k) A y = v :=
    ⟨_, LinearEquiv.apply_symm_apply _ v⟩
  rw [LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp [unitCoinv]
  | add s t hs ht => simp only [map_add, Submodule.Quotient.mk_add, hs, ht]

omit [Algebra ℚ k] in
/-- The splitting map is compatible with the right unit isomorphism. -/
theorem coinv_right_unit {A : Type*} [AddCommGroup A] [Module k A] (a : Dimodule L A)
    {e : A →ₗ[k] A ⊗[k] ULift.{w} k}
    (he : Dimodule.IsHom LinearMap.id a (a.tensor (Dimodule.trivial L (ULift.{w} k))) e)
    (hrid : e = (SeriesModule.ridEquiv A).symm.toLinearMap) :
    (SeriesModule.ridEquiv.{u, w} (A ⧸ a.coinvSub)).symm.toLinearMap =
      (unitCoinv L).lTensor (A ⧸ a.coinvSub) ∘ₗ
        Dimodule.coinvSplit a (Dimodule.trivial L (ULift.{w} k)) ∘ₗ he.coinvMap := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change (SeriesModule.ridEquiv (A ⧸ a.coinvSub)).symm (Submodule.Quotient.mk v) = _
  rw [LinearEquiv.symm_apply_eq]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Dimodule.IsHom.coinvMap_mk, hrid,
    LinearEquiv.coe_coe]
  obtain ⟨y, rfl⟩ : ∃ y, SeriesModule.ridEquiv.{u, w} (k := k) A y = v :=
    ⟨_, LinearEquiv.apply_symm_apply _ v⟩
  rw [LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x c => simp [unitCoinv]
  | add s t hs ht => simp only [map_add, Submodule.Quotient.mk_add, hs, ht]

omit [Algebra ℚ k] in
/-- The maps of coinvariants of a constant series form a constant series. -/
theorem coinvMap_const {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {a : Dimodule L A} {b : Dimodule L B} {e : A →ₗ[k] B}
    (he : Dimodule.IsHom LinearMap.id a b e)
    (h : ∀ n, Dimodule.IsHom LinearMap.id a b (const e n)) :
    (fun n => (h n).coinvMap) = const he.coinvMap := by
  funext n
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  cases n
  · rfl
  · exact Submodule.Quotient.mk_zero _

omit [Algebra ℚ k] in
/-- The left unit law of the splitting maps holds for series. -/
theorem coinv_left_unit_series {A : Type*} [AddCommGroup A] [Module k A] (a : Dimodule L A)
    (he : ∀ n, Dimodule.IsHom LinearMap.id a ((Dimodule.trivial L (ULift.{w} k)).tensor a)
      (const (SeriesModule.lidEquiv.{u, w} (k := k) A).symm.toLinearMap n)) :
    const (SeriesModule.lidEquiv.{u, w} (k := k) (A ⧸ a.coinvSub)).symm.toLinearMap =
      comp (comp (rTensor (A ⧸ a.coinvSub) (const (unitCoinv L)))
        (const (Dimodule.coinvSplit (Dimodule.trivial L (ULift.{w} k)) a)))
        (fun n => (he n).coinvMap) := by
  rw [coinvMap_const (e := (SeriesModule.lidEquiv.{u, w} (k := k) A).symm.toLinearMap) (he 0) he,
    rTensor_const, const_comp_const, const_comp_const, coinv_left_unit a (he 0) rfl,
    LinearMap.comp_assoc]
  rfl

omit [Algebra ℚ k] in
/-- The right unit law of the splitting maps holds for series. -/
theorem coinv_right_unit_series {A : Type*} [AddCommGroup A] [Module k A] (a : Dimodule L A)
    (he : ∀ n, Dimodule.IsHom LinearMap.id a (a.tensor (Dimodule.trivial L (ULift.{w} k)))
      (const (SeriesModule.ridEquiv.{u, w} (k := k) A).symm.toLinearMap n)) :
    const (SeriesModule.ridEquiv.{u, w} (k := k) (A ⧸ a.coinvSub)).symm.toLinearMap =
      comp (comp (lTensor (A ⧸ a.coinvSub) (const (unitCoinv L)))
        (const (Dimodule.coinvSplit a (Dimodule.trivial L (ULift.{w} k)))))
        (fun n => (he n).coinvMap) := by
  rw [coinvMap_const (e := (SeriesModule.ridEquiv.{u, w} (k := k) A).symm.toLinearMap) (he 0) he,
    lTensor_const, const_comp_const, const_comp_const, coinv_right_unit a (he 0) rfl,
    LinearMap.comp_assoc]
  rfl

noncomputable instance oplaxMonoidal :
    (coinvariants.{u, v, w} L Φ).OplaxMonoidal where
  η := ⟨const (unitCoinv L)⟩
  δ X Y := ⟨const (Dimodule.coinvSplit X.dimod Y.dimod)⟩
  δ_natural_left f X' := SeriesModule.hom_ext <|
    coinv_natural_left (b := X'.dimod) f.isHom fun n => (f ▷ X').isHom n
  δ_natural_right X' f := SeriesModule.hom_ext <|
    coinv_natural_right (a := X'.dimod) f.isHom fun n => (X' ◁ f).isHom n
  oplax_associativity X Y Z := SeriesModule.hom_ext <| coinv_assoc X.dimod Y.dimod Z.dimod
  oplax_left_unitality X := SeriesModule.hom_ext <|
    coinv_left_unit_series X.dimod (isHom_const (X := X) (Y := 𝟙_ _ ⊗ X) (isHom_lidEquiv X).symm)
  oplax_right_unitality X := SeriesModule.hom_ext <|
    coinv_right_unit_series X.dimod
      (isHom_const (X := X) (Y := X ⊗ 𝟙_ _) (isHom_ridEquiv X).symm)

/-- The splitting maps turn the braiding into the exchange of factors. -/
theorem coinv_braid {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (a : Dimodule L A) (b : Dimodule L B)
    (h : ∀ n, Dimodule.IsHom LinearMap.id (a.tensor b) (b.tensor a)
      (Dimodule.braidSeries a b n)) :
    comp (const (Dimodule.coinvSplit b a)) (fun n => (h n).coinvMap) =
      comp (const (TensorProduct.comm k (A ⧸ a.coinvSub) (B ⧸ b.coinvSub)).toLinearMap)
        (const (Dimodule.coinvSplit a b)) := by
  refine quotient_series_ext ?_
  have hq : comp (fun n => (h n).coinvMap) (const (a.tensor b).coinvSub.mkQ) =
      comp (const (b.tensor a).coinvSub.mkQ) (Dimodule.braidSeries a b) := by
    rw [comp_const, const_comp]
    rfl
  rw [FormalHom.comp_assoc, hq, Dimodule.braidSeries]
  simp only [← FormalHom.comp_assoc, const_comp_const]
  have e : Dimodule.coinvSplit b a ∘ₗ (b.tensor a).coinvSub.mkQ ∘ₗ
        (TensorProduct.comm k A B).toLinearMap =
      (TensorProduct.comm k (A ⧸ a.coinvSub) (B ⧸ b.coinvSub)).toLinearMap ∘ₗ
        Dimodule.projPair a b :=
    TensorProduct.ext' fun x y => rfl
  rw [LinearMap.comp_assoc, e, ← const_comp_const, FormalHom.comp_assoc, projPair_comp_halfExp,
    const_comp_const]
  congr 1

/-- The functor of coinvariants is compatible with the braidings. -/
theorem isBraidedOplax_coinvariants :
    Quantization.IsBraidedOplax (coinvariants.{u, v, w} L Φ) :=
  fun X Y => SeriesModule.hom_ext <| coinv_braid X.dimod Y.dimod (β_ X Y).hom.isHom

end FormalDimod

end LieBialgebra
