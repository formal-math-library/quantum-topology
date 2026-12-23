import Canon.Comodule.Category
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FunctionModules

/-!
# Maps from a representation to functions

An affine group `G` acts on `Spec R`.  Let `W` be the modules of a representation `V` of `G` at the
trivial torsors and `O` modules on the points of the quotient stack that are free on compatible
elements.  A map from `W` to `O` is a map from `V` to the representation on functions.

## Main result

* `MainEquivalence.exists_comoduleHom`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.TrivialTorsors HopfAlgebra
  SatakeTheory.DerivedFoundations
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {c : AffineCoaction k H R} {W : TrivialTorsors k H ⥤ RingModule k}
  {O : (affineAction c).QuotientPoint ⥤ RingModule k} {β : (affineAction c).torsorFunctor ⋙ W ⟶ O}
  {ρ : ∀ a : TrivialTorsors k H, a.base ≅ (W.obj a).ring}
  {ρ' : ∀ p : (affineAction c).QuotientPoint, p.base ≅ (O.obj p).ring} {e : ∀ p, (O.obj p).module}

/-- **Maps of modules of a representation to functions** are maps of representations. -/
theorem exists_comoduleHom
    (hρ : ∀ {a b : TrivialTorsors k H} (f : a ⟶ b),
      f.base ≫ (ρ b).hom = (ρ a).hom ≫ (W.map f).ring)
    (hρ' : ∀ {p q : (affineAction c).QuotientPoint} (f : p ⟶ q),
      f.base ≫ (ρ' q).hom = (ρ' p).hom ≫ (O.map f).ring)
    (hβ : ∀ p, (ρ ((affineAction c).torsorFunctor.obj p)).hom ≫ (β.app p).ring = (ρ' p).hom)
    (he : ∀ {p q} (f : p ⟶ q), (O.map f).map (e p) = e q)
    (he' : ∀ p, Function.Bijective fun r : (O.obj p).ring => r • e p) {V : Comod.{u, u, u} k H}
    {v : ∀ a : TrivialTorsors k H, (a.base ⊗[k] V.carrier) →+ (W.obj a).module}
    (hv : ∀ a (r : a.base) t, v a (r • t) = (ρ a).hom.hom r • v a t)
    (hv' : ∀ {a b : TrivialTorsors k H} (f : a ⟶ b) (x : V.carrier), (W.map f).map (v a (1 ⊗ₜ x)) =
      v b (TensorProduct.comm k _ _ ((pointHom f).toLinearMap.lTensor V.carrier (V.coact x)))) :
    ∃ w : V ⟶ functionComodule c, ∀ x, (β.app ((affineAction c).atlasFunctor.obj
      (tautologicalPoint c))).map ((W.map (toTautologicalTorsor c)).map
        (v (origin k H) (1 ⊗ₜ x))) = (ρ' ((affineAction c).atlasFunctor.obj
          (tautologicalPoint c))).hom.hom (w.1 x) • e _ := by
  let a₀ := (affineAction c).atlasFunctor.obj (tautologicalPoint c)
  let μ : ∀ p : (affineAction c).QuotientPoint, p.base ≃+ (O.obj p).module := fun p =>
    (CommAlgCat.algEquivOfIso (ρ' p)).toAddEquiv.trans
      (AddEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (e p)).toAddMonoidHom (he' p))
  have hμ : ∀ p (r s : p.base), μ p (r * s) = (ρ' p).hom.hom r • μ p s := fun p r s =>
    (congrArg (· • e p) (map_mul (ρ' p).hom.hom r s)).trans (mul_smul _ _ _)
  -- the values at the extended points
  have hm : ∀ {b : TrivialTorsors k H} {p : (affineAction c).QuotientPoint}
      (f : b ⟶ (affineAction c).torsorFunctor.obj p) (r : b.base) n,
      (β.app p).map ((W.map f).map ((ρ b).hom.hom r • n)) =
        (ρ' p).hom.hom (f.base.hom r) • (β.app p).map ((W.map f).map n) := fun {b p} f r n => by
    have h₁ := ((W.map f).map_smul ((ρ b).hom.hom r) n).trans
      (congrArg (· • (W.map f).map n) (ConcreteCategory.congr_hom (hρ f) r).symm)
    refine (congrArg (β.app p).map h₁).trans (((β.app p).map_smul _ _).trans ?_)
    exact congrArg (· • (β.app p).map ((W.map f).map n))
      (ConcreteCategory.congr_hom (hβ p) (f.base.hom r))
  have hs : ∀ (b : TrivialTorsors k H) (r : b.base) x,
      v b (r ⊗ₜ x) = (ρ b).hom.hom r • v b (1 ⊗ₜ x) := fun b r x => by
    rw [← hv, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let l : V.carrier →+ R := (μ a₀).symm.toAddMonoidHom.comp
    (((β.app a₀).map.comp (W.map (toTautologicalTorsor c)).map).comp ((v (origin k H)).comp
      (TensorProduct.mk k _ V.carrier (1 : (origin k H).base)).toAddMonoidHom))
  have hl : ∀ x, (β.app a₀).map ((W.map (toTautologicalTorsor c)).map
      (v (origin k H) (1 ⊗ₜ x))) = μ a₀ (l x) := fun x => ((μ a₀).apply_symm_apply _).symm
  let w : V.carrier →ₗ[k] R :=
    { l with
      map_smul' := fun a x => (μ a₀).injective (by
        have h₁ : v (origin k H) (1 ⊗ₜ (a • x)) = (ρ (origin k H)).hom.hom a •
            v (origin k H) (1 ⊗ₜ x) := by
          rw [← hs, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
        refine (hl _).symm.trans ((congrArg (fun n => (β.app a₀).map
          ((W.map (toTautologicalTorsor c)).map n)) h₁).trans
            ((hm (toTautologicalTorsor c) a _).trans ?_))
        refine (congrArg (_ • ·) (hl x)).trans ((hμ a₀ _ _).symm.trans (congrArg (μ a₀) ?_))
        exact (Algebra.smul_def a (l x)).symm) }
  let ε : ∀ b : TrivialTorsors k H, (W.obj b).module →+ (O.obj (extendedPoint c b.base)).module :=
    fun b => (β.app (extendedPoint c b.base)).map.comp (W.map (toExtendedTorsor c b)).map
  have hε : ∀ {b : TrivialTorsors k H} (j : origin k H ⟶ b) x,
      ε b ((W.map j).map (v (origin k H) (1 ⊗ₜ x))) =
        μ (extendedPoint c b.base) (TensorProduct.comm k _ _
          ((pointHom j).toLinearMap.lTensor R ((functionComodule c).coact (w x)))) := fun {b} j x =>
    (app_toExtendedTorsor hρ' he (hl x) j).trans
      (congrArg (μ (extendedPoint c b.base)) (toExtendedPoint_base_apply c j (w x)))
  have hεv : ∀ b t, ε b (v b t) = μ (extendedPoint c b.base) (w.lTensor b.base t) := fun b t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul r x =>
      let i : origin k H ⟶ b := (ofBase k H).map (CommAlgCat.ofHom (Algebra.ofId k b.base))
      have h₁ : v b (1 ⊗ₜ x) = (W.map i).map (v (origin k H) (1 ⊗ₜ x)) :=
        (congrArg (v b) (comm_lTensor_counit V b.base x)).symm.trans (hv' i x).symm
      have h₂ := (hε i x).trans (congrArg (μ (extendedPoint c b.base))
        (comm_lTensor_counit (functionComodule c) b.base (w x)))
      refine (congrArg (ε b) (hs b r x)).trans ((hm (toExtendedTorsor c b) r _).trans ?_)
      refine (congrArg (_ • ·) ((congrArg (ε b) h₁).trans h₂)).trans ((hμ _ _ _).symm.trans
        (congrArg (μ (extendedPoint c b.base)) ?_))
      exact (Algebra.TensorProduct.tmul_mul_tmul r 1 1 (w x)).trans
        (congrArg₂ (· ⊗ₜ[k] ·) (mul_one r) (one_mul (w x)))
  refine ⟨Comod.ofHom (M := V) (N := functionComodule c) w (LinearMap.ext fun x => ?_), hl⟩
  -- the universal point
  let b : TrivialTorsors k H := (ofBase k H).obj (CommAlgCat.of k H)
  let j : origin k H ⟶ b := ⟨CommAlgCat.ofHom (Algebra.ofId k H),
    Points.ofAlgHom k H (AlgHom.id k H), rfl⟩
  have hj : pointHom j = AlgHom.id k H := algHom_ofAlgHom (AlgHom.id k H)
  have hj' : ∀ (U : Comod.{u, u, u} k H) (y : U.carrier),
      (pointHom j).toLinearMap.lTensor U.carrier (U.coact y) = U.coact y := fun U y =>
    (congrArg (fun g : H →ₐ[k] H => g.toLinearMap.lTensor U.carrier (U.coact y)) hj).trans
      (LinearMap.congr_fun (LinearMap.lTensor_id U.carrier H) _)
  refine (TensorProduct.comm k R H).injective ((μ (extendedPoint c b.base)).injective ?_)
  refine (congrArg (fun t => μ (extendedPoint c b.base) (TensorProduct.comm k R H t))
    (hj' (functionComodule c) (w x))).symm.trans ((hε j x).symm.trans ?_)
  refine (congrArg (ε b) (hv' j x)).trans ((hεv b _).trans (congrArg (μ _) ?_))
  refine (congrArg (fun t => w.lTensor H (TensorProduct.comm k V.carrier H t)) (hj' V x)).trans ?_
  exact LinearMap.congr_fun (f := w.lTensor H ∘ₗ (TensorProduct.comm k V.carrier H).toLinearMap)
    (g := (TensorProduct.comm k R H).toLinearMap ∘ₗ w.rTensor H)
      (TensorProduct.ext' fun _ _ => rfl) _

end MainEquivalence
