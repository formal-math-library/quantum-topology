import Canon.Lemmas.MainEquivalence.AffineQuotient.ComoduleValues
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FibreValues

/-!
# Modules of the representation on functions

An affine group `G` acts on `Spec R`.  Let `W` be modules on the trivial torsors and `O` modules on
the points of the quotient stack that are free on compatible elements, with a map from `W` to `O`.
If `W` at the trivial torsor over the field is `O` at the tautological point of `Spec R`, then `W`
is the representation of `G` on the functions on `Spec R`.

## Main definitions and results

* `MainEquivalence.toExtendedPoint`: translates of the tautological point.
* `MainEquivalence.hasComoduleValues_of_bijective`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.TrivialTorsors HopfAlgebra
  SatakeTheory.DerivedFoundations
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  (c : AffineCoaction k H R)

/-- The tautological point of `Spec R`, after extension of scalars to `S`. -/
abbrev extendedPoint (S : CommAlgCat.{u} k) : (affineAction c).QuotientPoint :=
  ⟨CommAlgCat.of k (S ⊗[k] R), CommAlgCat.ofHom Algebra.TensorProduct.includeRight⟩

/-- A trivial torsor maps to the one under the tautological point over its algebra. -/
def toExtendedTorsor (b : TrivialTorsors k H) :
    b ⟶ (affineAction c).torsorFunctor.obj (extendedPoint c b.base) where
  base := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  elem := 1
  act_map := rfl

/-- The point `g` of a map of trivial torsors takes the translate of the tautological point by the
inverse of `g` to the tautological point. -/
def toExtendedPoint {b : TrivialTorsors k H} (j : origin k H ⟶ b) :
    (affineAction c).atlasFunctor.obj (tautologicalPoint c) ⟶ extendedPoint c b.base :=
  let g : (affineGroupFunctor k H).obj (CommAlgCat.of k (b.base ⊗[k] R)) :=
    (affineGroupFunctor k H).map (toExtendedTorsor c b).base j.elem
  { base := (affineAction c).act _ g⁻¹ (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)
    elem := g
    act_map := by
      refine (congrArg ((affineAction c).act _ g) (Category.id_comp _)).trans ?_
      refine (congrFun (map_mul ((affineAction c).act _) g g⁻¹) _).symm.trans ?_
      rw [mul_inv_cancel, map_one]
      rfl }

/-- The map of tautological points lies over the map of trivial torsors. -/
theorem toTautologicalTorsor_comp {b : TrivialTorsors k H} (j : origin k H ⟶ b) :
    toTautologicalTorsor c ≫ (affineAction c).torsorFunctor.map (toExtendedPoint c j) =
      j ≫ toExtendedTorsor c b := by
  refine ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.hom_ext (Subsingleton.elim _ _)) ?_
  refine (congrArg ((toExtendedPoint c j).elem * ·) (map_one _)).trans ?_
  exact (mul_one _).trans (one_mul _).symm

/-- On functions it is the coaction of the representation. -/
theorem toExtendedPoint_base_apply {b : TrivialTorsors k H} (j : origin k H ⟶ b) (x : R) :
    (toExtendedPoint c j).base.hom x = TensorProduct.comm k _ _
      ((pointHom j).toLinearMap.lTensor R ((functionComodule c).coact x)) := by
  let l : b.base →ₐ[k] b.base ⊗[k] R := Algebra.TensorProduct.includeLeft
  have h : algHom (pointsMap k H l j.elem)⁻¹ = l.comp ((pointHom j).comp (antipodeAlgHom k H)) :=
    congrArg CommAlgCat.Hom.hom (pointAlgebraHom_inv (R := CommAlgCat.of k (b.base ⊗[k] R))
      (pointsMap k H l j.elem))
  change (Algebra.TensorProduct.productMap (algHom (pointsMap k H l j.elem)⁻¹)
    Algebra.TensorProduct.includeRight) (c.coact x) = TensorProduct.comm k _ _
      ((pointHom j).toLinearMap.lTensor R (flipCoaction (c.coact x)))
  rw [h]
  induction c.coact x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a r =>
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    change (pointHom j (antipode k a) ⊗ₜ[k] (1 : R)) * ((1 : b.base) ⊗ₜ[k] r) =
      pointHom j (antipode k a) ⊗ₜ[k] r
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The neutral point acts trivially on representations. -/
theorem comm_lTensor_counit (V : Comod.{u, u, u} k H) (S : CommAlgCat.{u} k) (x : V.carrier) :
    TensorProduct.comm k _ _ (((Algebra.ofId k S).comp
      (Bialgebra.counitAlgHom k H)).toLinearMap.lTensor V.carrier (V.coact x)) = (1 : S) ⊗ₜ x := by
  have h : ((Algebra.ofId k S).comp (Bialgebra.counitAlgHom k H)).toLinearMap =
      Algebra.linearMap k S ∘ₗ Coalgebra.counit := rfl
  rw [h, LinearMap.lTensor_comp, LinearMap.comp_apply, V.counit_apply, LinearMap.lTensor_tmul,
    TensorProduct.comm_tmul, Algebra.linearMap_apply, map_one]

/-- Linear families of elements of a module extend to extensions of scalars. -/
theorem exists_tensorMap {M : RingModule k} {B : CommAlgCat.{u} k} (ρ : B ≅ M.ring)
    (t : R →+ M.module) (ht : ∀ (a : k) x, t (a • x) = ρ.hom.hom (algebraMap k B a) • t x) :
    ∃ Φ : B ⊗[k] R →+ M.module, (∀ s x, Φ (s ⊗ₜ x) = ρ.hom.hom s • t x) ∧
      ∀ (s : B) y, Φ (s • y) = ρ.hom.hom s • Φ y := by
  let μ : B →+ M.module →+ M.module :=
    { toFun := fun s => DistribSMul.toAddMonoidHom M.module (ρ.hom.hom s)
      map_zero' := AddMonoidHom.ext fun m =>
        (congrArg (· • m) (map_zero ρ.hom.hom)).trans (zero_smul _ m)
      map_add' := fun s s' => AddMonoidHom.ext fun m =>
        (congrArg (· • m) (map_add ρ.hom.hom s s')).trans (add_smul _ _ m) }
  refine ⟨TensorProduct.liftAddHom (μ.compl₂ t) fun a s x => ?_, fun s x => rfl, fun s y => ?_⟩
  · change ρ.hom.hom (a • s) • t x = ρ.hom.hom s • t (a • x)
    rw [ht, smul_smul, ← map_mul, Algebra.smul_def, mul_comm]
  · induction y using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul r x => exact (congrArg (· • t x) (map_mul ρ.hom.hom s r)).trans (mul_smul _ _ _)

variable {c} {W : TrivialTorsors k H ⥤ RingModule k}
  {O : (affineAction c).QuotientPoint ⥤ RingModule k} {β : (affineAction c).torsorFunctor ⋙ W ⟶ O}
  {ρ : ∀ a : TrivialTorsors k H, a.base ≅ (W.obj a).ring}
  {ρ' : ∀ p : (affineAction c).QuotientPoint, p.base ≅ (O.obj p).ring} {e : ∀ p, (O.obj p).module}

/-- Translates of the values at the tautological point. -/
theorem app_toExtendedTorsor (hρ' : ∀ {p q : (affineAction c).QuotientPoint} (f : p ⟶ q),
      f.base ≫ (ρ' q).hom = (ρ' p).hom ≫ (O.map f).ring)
    (he : ∀ {p q} (f : p ⟶ q), (O.map f).map (e p) = e q) {n : (W.obj (origin k H)).module} {x : R}
    (hn : (β.app ((affineAction c).atlasFunctor.obj (tautologicalPoint c))).map
      ((W.map (toTautologicalTorsor c)).map n) = (ρ' ((affineAction c).atlasFunctor.obj
        (tautologicalPoint c))).hom.hom x • e _) {b : TrivialTorsors k H} (j : origin k H ⟶ b) :
    (β.app (extendedPoint c b.base)).map ((W.map (toExtendedTorsor c b)).map ((W.map j).map n)) =
      (ρ' (extendedPoint c b.base)).hom.hom ((toExtendedPoint c j).base.hom x) • e _ := by
  have h₁ : (W.map (toExtendedTorsor c b)).map ((W.map j).map n) =
      (W.map ((affineAction c).torsorFunctor.map (toExtendedPoint c j))).map
        ((W.map (toTautologicalTorsor c)).map n) := by
    have h := congrArg (fun f => (W.map f).map n) (toTautologicalTorsor_comp c j)
    simp only [Functor.map_comp] at h
    exact h.symm
  have h₂ := congrArg (fun φ => RingModule.Hom.map φ ((W.map (toTautologicalTorsor c)).map n))
    (β.naturality (toExtendedPoint c j))
  refine (congrArg _ h₁).trans (h₂.trans ?_)
  refine (congrArg (O.map (toExtendedPoint c j)).map hn).trans ?_
  rw [RingModule.Hom.map_smul, he]
  exact congrArg (· • e _) (ConcreteCategory.congr_hom (hρ' (toExtendedPoint c j)) x).symm

/-- **Modules of the representation on functions**: modules on the trivial torsors over modules on
the points of the quotient that are free on compatible elements, with one value in common. -/
theorem hasComoduleValues_of_bijective
    (hρ : ∀ {a b : TrivialTorsors k H} (f : a ⟶ b),
      f.base ≫ (ρ b).hom = (ρ a).hom ≫ (W.map f).ring)
    (hρ' : ∀ {p q : (affineAction c).QuotientPoint} (f : p ⟶ q),
      f.base ≫ (ρ' q).hom = (ρ' p).hom ≫ (O.map f).ring)
    (hβ : ∀ p, (ρ ((affineAction c).torsorFunctor.obj p)).hom ≫ (β.app p).ring = (ρ' p).hom)
    (he : ∀ {p q} (f : p ⟶ q), (O.map f).map (e p) = e q)
    (he' : ∀ p, Function.Bijective fun r : (O.obj p).ring => r • e p)
    (hW : ∀ {b : TrivialTorsors k H} (f : origin k H ⟶ b),
      (RingModule.Hom.semilinear (W.map f)).IsSemilinearBaseChange)
    (h : Function.Bijective fun n => (β.app ((affineAction c).atlasFunctor.obj
      (tautologicalPoint c))).map ((W.map (toTautologicalTorsor c)).map n)) :
    HasComoduleValues (functionComodule c) W := by
  have hρm : ∀ {a b : TrivialTorsors k H} (f : a ⟶ b) (r : a.base) n,
      (W.map f).map ((ρ a).hom.hom r • n) = (ρ b).hom.hom (f.base.hom r) • (W.map f).map n :=
    fun f r n => ((W.map f).map_smul _ n).trans
      (congrArg (· • (W.map f).map n) (ConcreteCategory.congr_hom (hρ f) r).symm)
  have hβm : ∀ p (r : p.base) n, (β.app p).map
      ((ρ ((affineAction c).torsorFunctor.obj p)).hom.hom r • n) =
        (ρ' p).hom.hom r • (β.app p).map n :=
    fun p r n => ((β.app p).map_smul _ n).trans
      (congrArg (· • (β.app p).map n) (ConcreteCategory.congr_hom (hβ p) r))
  -- the module at the trivial torsor over the field
  let μ : ∀ p : (affineAction c).QuotientPoint, p.base ≃+ (O.obj p).module := fun p =>
    (CommAlgCat.algEquivOfIso (ρ' p)).toAddEquiv.trans
      (AddEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (e p)).toAddMonoidHom (he' p))
  let a₀ := (affineAction c).atlasFunctor.obj (tautologicalPoint c)
  let ν : (W.obj (origin k H)).module ≃+ (O.obj a₀).module :=
    AddEquiv.ofBijective ((β.app a₀).map.comp (W.map (toTautologicalTorsor c)).map) h
  let τ : R ≃+ (W.obj (origin k H)).module := (μ a₀).trans ν.symm
  have hτ : ∀ x, ν (τ x) = (ρ' a₀).hom.hom x • e a₀ := fun x => ν.apply_symm_apply _
  have hτk : ∀ (a : k) x, τ (a • x) = (ρ (origin k H)).hom.hom a • τ x := fun a x => by
    refine ν.injective ((hτ _).trans ?_)
    have h₁ : ν ((ρ (origin k H)).hom.hom a • τ x) = _ :=
      (congrArg (β.app a₀).map (hρm (toTautologicalTorsor c) a (τ x))).trans (hβm a₀ _ _)
    have h₂ : (β.app a₀).map ((W.map (toTautologicalTorsor c)).map (τ x)) = _ := hτ x
    rw [h₁, h₂, smul_smul]
    exact congrArg (· • e a₀) ((congrArg (ρ' a₀).hom.hom (Algebra.smul_def a x)).trans
      (map_mul (ρ' a₀).hom.hom _ _))
  -- its extensions of scalars
  let i : ∀ b : TrivialTorsors k H, origin k H ⟶ b := fun b =>
    (ofBase k H).map (CommAlgCat.ofHom (Algebra.ofId k b.base))
  choose Φ hΦ hΦs using fun b => exists_tensorMap (ρ b) ((W.map (i b)).map.comp τ.toAddMonoidHom)
    fun a x => (congrArg (W.map (i b)).map (hτk a x)).trans (hρm (i b) a (τ x))
  -- the values at the extended points
  let ε : ∀ b : TrivialTorsors k H, (W.obj b).module →+ (O.obj (extendedPoint c b.base)).module :=
    fun b => (β.app (extendedPoint c b.base)).map.comp (W.map (toExtendedTorsor c b)).map
  have hε : ∀ {b : TrivialTorsors k H} (j : origin k H ⟶ b) x, ε b ((W.map j).map (τ x)) =
      μ (extendedPoint c b.base) (TensorProduct.comm k _ _
        ((pointHom j).toLinearMap.lTensor R ((functionComodule c).coact x))) := fun {b} j x =>
    (app_toExtendedTorsor hρ' he (hτ x) j).trans
      (congrArg (μ (extendedPoint c b.base)) (toExtendedPoint_base_apply c j x))
  have hεΦ : ∀ b t, ε b (Φ b t) = μ (extendedPoint c b.base) t := fun b t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul r x =>
      have h₁ : ε b ((ρ b).hom.hom r • (W.map (i b)).map (τ x)) = _ :=
        (congrArg (β.app (extendedPoint c b.base)).map (hρm (toExtendedTorsor c b) r _)).trans
          (hβm (extendedPoint c b.base) _ _)
      have h₂ := (hε (i b) x).trans (congrArg (μ (extendedPoint c b.base))
        (comm_lTensor_counit (functionComodule c) b.base x))
      refine (congrArg (ε b) (hΦ b r x)).trans (h₁.trans ((congrArg _ h₂).trans ?_))
      refine (smul_smul _ _ _).trans (congrArg (· • e (extendedPoint c b.base)) ?_)
      refine (map_mul (ρ' (extendedPoint c b.base)).hom.hom _ _).symm.trans
        (congrArg (ρ' (extendedPoint c b.base)).hom.hom ?_)
      exact (Algebra.TensorProduct.tmul_mul_tmul r 1 1 x).trans
        (congrArg₂ (· ⊗ₜ[k] ·) (mul_one r) (one_mul x))
  have hΦb : ∀ b, Function.Bijective (Φ b) := fun b => by
    refine ⟨fun t t' h => (μ (extendedPoint c b.base)).injective
      ((hεΦ b t).symm.trans ((congrArg (ε b) h).trans (hεΦ b t'))), fun n => ?_⟩
    refine (hW (i b)).induction (p := fun n => ∃ t, Φ b t = n) n ⟨0, map_zero _⟩ ?_ fun r m => ?_
    · rintro _ _ ⟨t, rfl⟩ ⟨t', rfl⟩
      exact ⟨t + t', map_add _ _ _⟩
    · refine ⟨(ρ b).inv.hom r ⊗ₜ τ.symm m, (hΦ b _ _).trans ?_⟩
      exact congrArg₂ (· • ·) (ConcreteCategory.congr_hom (ρ b).inv_hom_id r)
        (congrArg (W.map (i b)).map (τ.apply_symm_apply m))
  -- maps of trivial torsors
  refine ⟨ρ, fun b => AddEquiv.ofBijective (Φ b) (hΦb b), hρ, hΦs, fun {a b} f x => ?_⟩
  obtain ⟨t, ht⟩ := (hΦb b).2 ((W.map f).map (Φ a (1 ⊗ₜ x)))
  refine ht.symm.trans (congrArg (Φ b) ((μ (extendedPoint c b.base)).injective ?_))
  refine (hεΦ b t).symm.trans ((congrArg (ε b) (ht.trans ?_)).trans ((hε (i a ≫ f) x).trans ?_))
  · have h₁ : Φ a (1 ⊗ₜ x) = (W.map (i a)).map (τ x) := (hΦ a 1 x).trans
      ((congrArg (· • (W.map (i a)).map (τ x)) (map_one (ρ a).hom.hom)).trans (one_smul _ _))
    exact (congrArg (W.map f).map h₁).trans
      (congrArg (fun φ => RingModule.Hom.map φ (τ x)) (W.map_comp (i a) f)).symm
  · have h₁ : pointHom (i a ≫ f) = pointHom f :=
      congrArg algHom ((congrArg (f.elem * ·) (map_one _)).trans (mul_one f.elem))
    exact congrArg (fun g : H →ₐ[k] b.base => μ (extendedPoint c b.base)
      (TensorProduct.comm k _ _ (g.toLinearMap.lTensor R ((functionComodule c).coact x)))) h₁

end MainEquivalence

end
