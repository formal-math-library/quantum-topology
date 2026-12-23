import Canon.Lemmas.SharedLemmas.Switch.LieQuantization.Category
import Canon.Lemmas.Quantization.OplaxComonoid

/-!
# Coinvariants of dimodules

The quotient `V / gV` of a dimodule is a braided oplax monoidal functor from the deformed category
to modules with series of linear maps: the associator and the braiding become trivial there, since
the infinitesimal braiding is killed by the projections to the coinvariants of the factors.

## Main definitions

* `SharedLemmas.coinvSub`: the submodule `gV`.
* `SharedLemmas.SeriesDimod.coinvariants`: the functor.
-/

open CategoryTheory MonoidalCategory FormalHom TensorProduct LieBialgebra

universe u v w w'

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SharedLemmas

section Dimodule

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g} {V : Type w} [AddCommGroup V] [Module k V]
  {W : Type w'} [AddCommGroup W] [Module k W]

/-- The submodule spanned by the values of the action. -/
noncomputable def coinvSub (a : Dimodule L V) : Submodule k V :=
  LinearMap.range a.actMap

/-- A value of the action lies in the submodule killed in the coinvariants. -/
theorem act_mem_coinvSub (a : Dimodule L V) (x : g) (v : V) : a.act x v ∈ coinvSub a :=
  ⟨x ⊗ₜ[k] v, a.actMap_tmul x v⟩

/-- A value of the action has zero class in the coinvariants. -/
@[simp]
theorem mk_act (a : Dimodule L V) (x : g) (v : V) :
    (Submodule.Quotient.mk (a.act x v) : V ⧸ coinvSub a) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (act_mem_coinvSub a x v)

/-- A submodule that contains all values of the action contains `gV`. -/
theorem coinvSub_le {a : Dimodule L V} {P : Submodule k V} (h : ∀ x v, a.act x v ∈ P) :
    coinvSub a ≤ P := by
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact P.zero_mem
  | tmul x v => rw [Dimodule.actMap_tmul]; exact h x v
  | add s t hs ht => rw [map_add]; exact P.add_mem hs ht

/-- A morphism takes `gV` into `gW`. -/
theorem coinvSub_le_comap {a : Dimodule L V} {b : Dimodule L W} {h : V →ₗ[k] W}
    (hh : Dimodule.IsHom LinearMap.id a b h) : coinvSub a ≤ (coinvSub b).comap h :=
  coinvSub_le fun x v => by
    rw [Submodule.mem_comap]
    have e : h (a.act x v) = b.act x (h v) := LinearMap.congr_fun (hh.map_act x) v
    rw [e]
    exact act_mem_coinvSub b _ _

/-- The map of coinvariants of a morphism. -/
noncomputable def coinvMap {a : Dimodule L V} {b : Dimodule L W} {h : V →ₗ[k] W}
    (hh : Dimodule.IsHom LinearMap.id a b h) : V ⧸ coinvSub a →ₗ[k] W ⧸ coinvSub b :=
  (coinvSub a).mapQ (coinvSub b) h (coinvSub_le_comap hh)

/-- The map of coinvariants of a morphism takes the class of `v` to the class of its image. -/
@[simp]
theorem coinvMap_mk {a : Dimodule L V} {b : Dimodule L W} {h : V →ₗ[k] W}
    (hh : Dimodule.IsHom LinearMap.id a b h) (v : V) :
    coinvMap hh (Submodule.Quotient.mk v) = Submodule.Quotient.mk (h v) :=
  rfl

/-- The projection of a tensor product to the tensor product of the coinvariants. -/
noncomputable def projPair (a : Dimodule L V) (b : Dimodule L W) :
    V ⊗[k] W →ₗ[k] (V ⧸ coinvSub a) ⊗[k] (W ⧸ coinvSub b) :=
  TensorProduct.map (coinvSub a).mkQ (coinvSub b).mkQ

/-- The projection to the tensor product of the coinvariants kills `g (V ⊗ W)`. -/
theorem coinvSub_tensor_le (a : Dimodule L V) (b : Dimodule L W) :
    coinvSub (a.tensor b) ≤ LinearMap.ker (projPair a b) :=
  coinvSub_le fun x z => by
    rw [LinearMap.mem_ker]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [Dimodule.tensor, projPair]
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]

/-- The comparison of the coinvariants of a tensor product. -/
noncomputable def coinvSplit (a : Dimodule L V) (b : Dimodule L W) :
    (V ⊗[k] W) ⧸ coinvSub (a.tensor b) →ₗ[k] (V ⧸ coinvSub a) ⊗[k] (W ⧸ coinvSub b) :=
  (coinvSub (a.tensor b)).liftQ (projPair a b) (coinvSub_tensor_le a b)

/-- The splitting map sends the class of a pure tensor to the tensor of the classes. -/
@[simp]
theorem coinvSplit_mk (a : Dimodule L V) (b : Dimodule L W) (v : V) (w : W) :
    coinvSplit a b (Submodule.Quotient.mk (v ⊗ₜ[k] w)) =
      Submodule.Quotient.mk v ⊗ₜ[k] Submodule.Quotient.mk w :=
  rfl

/-- The projections to the coinvariants kill the infinitesimal braiding. -/
theorem projPair_comp_casimir (a : Dimodule L V) (b : Dimodule L W) :
    projPair a b ∘ₗ Dimodule.casimir (a.rTensor W) (b.lTensor V) = 0 := by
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
  simp [Dimodule.casimir, Dimodule.contract, h₁, h₂]

set_option maxSynthPendingDepth 3

/-- A series out of a quotient is determined by its composite with the projection. -/
theorem quotient_series_ext {V M : Type*} [AddCommGroup V] [Module k V] [AddCommGroup M]
    [Module k M] {P : Submodule k V} {F G : ℕ → (V ⧸ P) →ₗ[k] M}
    (h : comp F (const P.mkQ) = comp G (const P.mkQ)) : F = G := by
  rw [comp_const, comp_const] at h
  exact funext fun n => Submodule.linearMap_qext _ (congrFun h n)

/-- The projection of three factors to the coinvariants. -/
noncomputable def projTriple {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] (a : Dimodule L A) (b : Dimodule L B)
    (c : Dimodule L C) :
    (A ⊗[k] B) ⊗[k] C →ₗ[k] ((A ⧸ coinvSub a) ⊗[k] (B ⧸ coinvSub b)) ⊗[k] (C ⧸ coinvSub c) :=
  TensorProduct.map (projPair a b) (coinvSub c).mkQ

/-- The identification of the coinvariants of the zero structure on the unit. -/
noncomputable def unitCoinv (L : LieBialgebra k g) :
    (ULift.{w} k ⧸ coinvSub (Dimodule.trivial L (ULift.{w} k))) →ₗ[k] ULift.{w} k :=
  (coinvSub (Dimodule.trivial L (ULift.{w} k))).liftQ LinearMap.id
    (coinvSub_le fun x v => by simp)

/-- The splitting map is natural in the left factor. -/
theorem coinv_natural_left {A B A' : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup A'] [Module k A'] {a : Dimodule L A} {b : Dimodule L B}
    {a' : Dimodule L A'} {f : ℕ → A →ₗ[k] A'}
    (hf : ∀ n, Dimodule.IsHom LinearMap.id a a' (f n))
    (hfb : ∀ n, Dimodule.IsHom LinearMap.id (a.tensor b) (a'.tensor b) ((f n).rTensor B)) :
    comp (rTensor (B ⧸ coinvSub b) fun n => coinvMap (hf n)) (const (coinvSplit a b)) =
      comp (const (coinvSplit a' b)) (fun n => coinvMap (hfb n)) := by
  rw [comp_const, const_comp]
  exact funext fun n => Submodule.linearMap_qext _ (TensorProduct.ext' fun _ _ => rfl)

/-- The splitting map is natural in the right factor. -/
theorem coinv_natural_right {A B B' : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup B'] [Module k B'] {a : Dimodule L A} {b : Dimodule L B}
    {b' : Dimodule L B'} {f : ℕ → B →ₗ[k] B'}
    (hf : ∀ n, Dimodule.IsHom LinearMap.id b b' (f n))
    (haf : ∀ n, Dimodule.IsHom LinearMap.id (a.tensor b) (a.tensor b') ((f n).lTensor A)) :
    comp (lTensor (A ⧸ coinvSub a) fun n => coinvMap (hf n)) (const (coinvSplit a b)) =
      comp (const (coinvSplit a b')) (fun n => coinvMap (haf n)) := by
  rw [comp_const, const_comp]
  exact funext fun n => Submodule.linearMap_qext _ (TensorProduct.ext' fun _ _ => rfl)

/-- The splitting map is compatible with the left unit isomorphism. -/
theorem coinv_left_unit {A : Type*} [AddCommGroup A] [Module k A] (a : Dimodule L A)
    {e : A →ₗ[k] ULift.{w} k ⊗[k] A}
    (he : Dimodule.IsHom LinearMap.id a ((Dimodule.trivial L (ULift.{w} k)).tensor a) e)
    (hlid : e = (SeriesModule.lidEquiv A).symm.toLinearMap) :
    (SeriesModule.lidEquiv.{u, w} (A ⧸ coinvSub a)).symm.toLinearMap =
      (unitCoinv L).rTensor (A ⧸ coinvSub a) ∘ₗ
        coinvSplit (Dimodule.trivial L (ULift.{w} k)) a ∘ₗ coinvMap he := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change (SeriesModule.lidEquiv (A ⧸ coinvSub a)).symm (Submodule.Quotient.mk v) = _
  rw [LinearEquiv.symm_apply_eq]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, coinvMap_mk, hlid,
    LinearEquiv.coe_coe]
  obtain ⟨y, rfl⟩ : ∃ y, SeriesModule.lidEquiv.{u, w} (k := k) A y = v :=
    ⟨_, LinearEquiv.apply_symm_apply _ v⟩
  rw [LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp [unitCoinv]
  | add s t hs ht => simp only [map_add, Submodule.Quotient.mk_add, hs, ht]

/-- The splitting map is compatible with the right unit isomorphism. -/
theorem coinv_right_unit {A : Type*} [AddCommGroup A] [Module k A] (a : Dimodule L A)
    {e : A →ₗ[k] A ⊗[k] ULift.{w} k}
    (he : Dimodule.IsHom LinearMap.id a (a.tensor (Dimodule.trivial L (ULift.{w} k))) e)
    (hrid : e = (SeriesModule.ridEquiv A).symm.toLinearMap) :
    (SeriesModule.ridEquiv.{u, w} (A ⧸ coinvSub a)).symm.toLinearMap =
      (unitCoinv L).lTensor (A ⧸ coinvSub a) ∘ₗ
        coinvSplit a (Dimodule.trivial L (ULift.{w} k)) ∘ₗ coinvMap he := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change (SeriesModule.ridEquiv (A ⧸ coinvSub a)).symm (Submodule.Quotient.mk v) = _
  rw [LinearEquiv.symm_apply_eq]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, coinvMap_mk, hrid,
    LinearEquiv.coe_coe]
  obtain ⟨y, rfl⟩ : ∃ y, SeriesModule.ridEquiv.{u, w} (k := k) A y = v :=
    ⟨_, LinearEquiv.apply_symm_apply _ v⟩
  rw [LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x c => simp [unitCoinv]
  | add s t hs ht => simp only [map_add, Submodule.Quotient.mk_add, hs, ht]

/-- The maps of coinvariants of a constant series form a constant series. -/
theorem coinvMap_const {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {a : Dimodule L A} {b : Dimodule L B} {e : A →ₗ[k] B}
    (he : Dimodule.IsHom LinearMap.id a b e)
    (h : ∀ n, Dimodule.IsHom LinearMap.id a b (const e n)) :
    (fun n => coinvMap (h n)) = const (coinvMap he) := by
  funext n
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  cases n
  · rfl
  · exact Submodule.Quotient.mk_zero _

/-- The left unit law of the splitting maps holds for series. -/
theorem coinv_left_unit_series {A : Type*} [AddCommGroup A] [Module k A] (a : Dimodule L A)
    (he : ∀ n, Dimodule.IsHom LinearMap.id a ((Dimodule.trivial L (ULift.{w} k)).tensor a)
      (const (SeriesModule.lidEquiv.{u, w} (k := k) A).symm.toLinearMap n)) :
    const (SeriesModule.lidEquiv.{u, w} (k := k) (A ⧸ coinvSub a)).symm.toLinearMap =
      comp (comp (rTensor (A ⧸ coinvSub a) (const (unitCoinv L)))
        (const (coinvSplit (Dimodule.trivial L (ULift.{w} k)) a)))
        (fun n => coinvMap (he n)) := by
  rw [coinvMap_const (e := (SeriesModule.lidEquiv.{u, w} (k := k) A).symm.toLinearMap) (he 0) he,
    rTensor_const, const_comp_const, const_comp_const, coinv_left_unit a (he 0) rfl,
    LinearMap.comp_assoc]
  rfl

/-- The right unit law of the splitting maps holds for series. -/
theorem coinv_right_unit_series {A : Type*} [AddCommGroup A] [Module k A] (a : Dimodule L A)
    (he : ∀ n, Dimodule.IsHom LinearMap.id a (a.tensor (Dimodule.trivial L (ULift.{w} k)))
      (const (SeriesModule.ridEquiv.{u, w} (k := k) A).symm.toLinearMap n)) :
    const (SeriesModule.ridEquiv.{u, w} (k := k) (A ⧸ coinvSub a)).symm.toLinearMap =
      comp (comp (lTensor (A ⧸ coinvSub a) (const (unitCoinv L)))
        (const (coinvSplit a (Dimodule.trivial L (ULift.{w} k)))))
        (fun n => coinvMap (he n)) := by
  rw [coinvMap_const (e := (SeriesModule.ridEquiv.{u, w} (k := k) A).symm.toLinearMap) (he 0) he,
    lTensor_const, const_comp_const, const_comp_const, coinv_right_unit a (he 0) rfl,
    LinearMap.comp_assoc]
  rfl

end Dimodule

set_option maxSynthPendingDepth 3

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g} {Φ : KV.Ass k (Fin 2)} {hΦ : Associator.IsDrinfeldSeries Φ}

namespace SeriesDimod

/-- The coinvariants of the coefficients of a morphism. -/
noncomputable def coinvSeries {X Y : SeriesDimod.{u, v, w} L hΦ} (f : X ⟶ Y) :
    ℕ → (X.obj.carrier ⧸ coinvSub X.dimod) →ₗ[k] (Y.obj.carrier ⧸ coinvSub Y.dimod) :=
  fun n => coinvMap (f.isHom n)

/-- The series of maps of coinvariants is computed on representatives. -/
theorem coinvSeries_mk {X Y : SeriesDimod.{u, v, w} L hΦ} (f : X ⟶ Y) (n : ℕ)
    (v : X.obj.carrier) :
    coinvSeries f n (Submodule.Quotient.mk v) = Submodule.Quotient.mk (f.hom.series n v) :=
  rfl

/-- The functor of coinvariants. -/
noncomputable def coinvariants (L : LieBialgebra k g) {Φ : KV.Ass k (Fin 2)}
    (hΦ : Associator.IsDrinfeldSeries Φ) :
    SeriesDimod.{u, v, w} L hΦ ⥤ SeriesModule.{u, w} k where
  obj X := ⟨X.obj.carrier ⧸ coinvSub X.dimod⟩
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
    comp (const (projPair a b))
        (ofSeries (PowerSeries.halfExp k (Dimodule.casimir (a.rTensor W) (b.lTensor V)))) =
      const (projPair a b) := by
  rw [const_comp_ofSeries_halfExp (a' := 0) (by rw [projPair_comp_casimir, LinearMap.zero_comp]),
    PowerSeries.halfExp_zero, ofSeries_one, const_id_comp]

/-- The projection to three coinvariants absorbs the value of the associator. -/
theorem projTriple_comp_assocEval (hΦ : Associator.IsDrinfeldSeries Φ) {A B C : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (a : Dimodule L A) (b : Dimodule L B) (c : Dimodule L C) :
    comp (const (projTriple a b c)) (ofSeries (Dimodule.assocEval Φ a b c)) =
      const (projTriple a b c) := by
  have h₁ : projTriple a b c ∘ₗ
      Dimodule.casimir (Dimodule.fst₃ a B C) (Dimodule.snd₃ b A C) = 0 := by
    rw [Dimodule.casimir_rTensor]
    refine TensorProduct.ext' fun z w => ?_
    have e := LinearMap.congr_fun (projPair_comp_casimir a b) z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at e
    simp [projTriple, e]
  have h₂ : projTriple a b c ∘ₗ
      Dimodule.casimir (Dimodule.snd₃ b A C) (Dimodule.trd₃ c A B) = 0 := by
    have hA := (Dimodule.isHom_assoc_snd (V := A) (Z := C) b).casimir
      (Dimodule.isHom_assoc_trd (V := A) (W := B) c)
    rw [Dimodule.casimir_lTensor] at hA
    have hproj : projTriple a b c =
        (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
          TensorProduct.map (coinvSub a).mkQ (projPair b c) ∘ₗ
            (TensorProduct.assoc k A B C).toLinearMap :=
      TensorProduct.ext_threefold fun x y z => by simp [projTriple, projPair]
    rw [hproj, LinearMap.comp_assoc, LinearMap.comp_assoc, hA]
    refine TensorProduct.ext_threefold fun x y z => ?_
    have e := LinearMap.congr_fun (projPair_comp_casimir b c) (y ⊗ₜ[k] z)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at e
    simp [e]
  rw [Dimodule.assocEval, const_comp_ofSeries_eval (a' := 0) (b' := 0)
      (by rw [h₁, LinearMap.zero_comp]) (by rw [h₂, LinearMap.zero_comp]),
    Associator.eval_zero_zero hΦ.groupLike.component_zero, ofSeries_one, const_id_comp]

/-- The splitting maps are coassociative for the deformed constraint. -/
theorem coinv_assoc (hΦ : Associator.IsDrinfeldSeries Φ) {A B C : Type*} [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] (a : Dimodule L A)
    (b : Dimodule L B) (c : Dimodule L C) :
    comp (comp
          (const (TensorProduct.assoc k (A ⧸ coinvSub a) (B ⧸ coinvSub b)
            (C ⧸ coinvSub c)).toLinearMap)
          (rTensor (C ⧸ coinvSub c) (const (coinvSplit a b))))
        (const (coinvSplit (a.tensor b) c)) =
      comp (comp (lTensor (A ⧸ coinvSub a) (const (coinvSplit b c)))
          (const (coinvSplit a (b.tensor c))))
        (fun n => coinvMap (Dimodule.isHom_assocSeries Φ a b c n)) := by
  refine quotient_series_ext ?_
  have hq : comp (fun n => coinvMap (Dimodule.isHom_assocSeries Φ a b c n))
      (const (coinvSub ((a.tensor b).tensor c)).mkQ) =
      comp (const (coinvSub (a.tensor (b.tensor c))).mkQ) (Dimodule.assocSeries Φ a b c) := by
    rw [comp_const, const_comp]
    rfl
  let T := (TensorProduct.assoc k (A ⧸ coinvSub a) (B ⧸ coinvSub b)
    (C ⧸ coinvSub c)).toLinearMap ∘ₗ projTriple a b c
  have hR : comp (comp (comp (lTensor (A ⧸ coinvSub a) (const (coinvSplit b c)))
          (const (coinvSplit a (b.tensor c))))
        (fun n => coinvMap (Dimodule.isHom_assocSeries Φ a b c n)))
        (const (coinvSub ((a.tensor b).tensor c)).mkQ) =
      comp (const T) (ofSeries (Dimodule.assocEval Φ a b c)) := by
    rw [FormalHom.comp_assoc, hq, Dimodule.assocSeries]
    simp only [← FormalHom.comp_assoc, lTensor_const, const_comp_const]
    congr 2
    exact TensorProduct.ext_threefold fun x y z => rfl
  rw [hR, ← const_comp_const, FormalHom.comp_assoc (const _) (const (projTriple a b c)),
    projTriple_comp_assocEval hΦ, const_comp_const]
  simp only [rTensor_const, const_comp_const]
  congr 1
  exact TensorProduct.ext_threefold fun x y z => rfl

noncomputable instance oplaxMonoidal :
    (coinvariants.{u, v, w} L hΦ).OplaxMonoidal where
  η := ⟨const (unitCoinv L)⟩
  δ X Y := ⟨const (coinvSplit X.dimod Y.dimod)⟩
  δ_natural_left f X' := SeriesModule.hom_ext <|
    coinv_natural_left (b := X'.dimod) f.isHom fun n => (f ▷ X').isHom n
  δ_natural_right X' f := SeriesModule.hom_ext <|
    coinv_natural_right (a := X'.dimod) f.isHom fun n => (X' ◁ f).isHom n
  oplax_associativity X Y Z := SeriesModule.hom_ext <| coinv_assoc hΦ X.dimod Y.dimod Z.dimod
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
    comp (const (coinvSplit b a)) (fun n => coinvMap (h n)) =
      comp (const (TensorProduct.comm k (A ⧸ coinvSub a) (B ⧸ coinvSub b)).toLinearMap)
        (const (coinvSplit a b)) := by
  refine quotient_series_ext ?_
  have hq : comp (fun n => coinvMap (h n)) (const (coinvSub (a.tensor b)).mkQ) =
      comp (const (coinvSub (b.tensor a)).mkQ) (Dimodule.braidSeries a b) := by
    rw [comp_const, const_comp]
    rfl
  rw [FormalHom.comp_assoc, hq, Dimodule.braidSeries]
  simp only [← FormalHom.comp_assoc, const_comp_const]
  have e : coinvSplit b a ∘ₗ (coinvSub (b.tensor a)).mkQ ∘ₗ
        (TensorProduct.comm k A B).toLinearMap =
      (TensorProduct.comm k (A ⧸ coinvSub a) (B ⧸ coinvSub b)).toLinearMap ∘ₗ
        projPair a b :=
    TensorProduct.ext' fun x y => rfl
  rw [LinearMap.comp_assoc, e, ← const_comp_const, FormalHom.comp_assoc, projPair_comp_halfExp,
    const_comp_const]
  congr 1

/-- The functor of coinvariants is compatible with the braidings. -/
theorem isBraidedOplax_coinvariants :
    Quantization.IsBraidedOplax (coinvariants.{u, v, w} L hΦ) :=
  fun X Y => SeriesModule.hom_ext <| coinv_braid X.dimod Y.dimod (β_ X Y).hom.isHom

end SeriesDimod

end SharedLemmas
