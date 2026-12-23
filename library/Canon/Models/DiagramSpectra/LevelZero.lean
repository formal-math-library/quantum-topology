import Canon.Lemmas.Topology.OneObjectBasedSpace
import Canon.Models.DiagramSpectra.Examples

/-!
# Spectra concentrated in degree zero, and the free spectra on one point

A based space `A` gives the prespectrum with `A` at level zero and points above. For any monoid `S`
the maps from `S` to a spectrum `M` are the points of `M(𝟙)`, so `S` is the free spectrum on `S⁰`
at the unit and the point is the free spectrum on the point.
-/

open CategoryTheory MonoidalCategory Limits KTop KTopStar Topology OnePoint DiagramSpectra

noncomputable section

namespace DiagramSpectraModels

universe w

attribute [local instance] homTopology

/-- `A` at level zero and points above. -/
def levelZeroObj (A : TObj.{0}) : ℕ → TObj.{0}
  | 0 => A
  | _ + 1 => pointObj

/-- `A` at level zero and points above, with the constant structure maps. -/
def levelZeroSeq (A : TObj.{0}) : Seq where
  X := levelZeroObj A
  s n := ContinuousMap.const _ (base (levelZeroObj A (n + 1)).obj)
  s_base _ _ := rfl
  s_infty _ _ := rfl

/-- The spectrum with `A` at level zero and points above. -/
def levelZero (A : TObj.{0}) : Spectra sphereMonoid := (levelZeroSeq A).spectrum

/-- The components of the map given by a based map at level zero. -/
def levelZeroApp {A B : TObj.{0}} (p : A ⟶ B) : ∀ n, levelZeroObj A n ⟶ levelZeroObj B n
  | 0 => p
  | _ + 1 => 𝟙 _

/-- The map of spectra given by a based map at level zero. -/
def levelZeroMap {A B : TObj.{0}} (p : A ⟶ B) : levelZero A ⟶ levelZero B where
  app := Discrete.natTrans fun d => levelZeroApp p d.as
  comm d e x a := by
    obtain ⟨_ | i⟩ := d <;> obtain ⟨_ | j⟩ := e
    · obtain ⟨q, rfl⟩ : ∃ q, toK q = a := ⟨fromK a, rfl⟩
      induction q using OnePoint.rec with
      | infty => exact (ap_base p.hom).symm
      | coe v => rfl
    all_goals exact subsingleton_pointObj.elim _ _

variable {D : Type w} [Category.{0} D] [∀ d e : D, TopologicalSpace (d ⟶ e)] [MonoidalCategory D]
  {S : DMonoid D}

/-- The map `S → M` that takes the unit to `x`. -/
def fromUnit (M : Spectra S) (x : (M.space.obj (𝟙_ D)).obj.right) : selfSpectrum S ⟶ M where
  app :=
    { app := fun d => ObjectProperty.homMk
        (bmk (fun a => pointMap (M.space.map (λ_ d).hom) (ap (M.σ (𝟙_ D) d).right (smk x a)))
          ((M.space.map (λ_ d).hom).hom.right.hom.hom.continuous.comp
            ((M.σ (𝟙_ D) d).right.hom.hom.continuous.comp (continuous_quot_mk.comp
              (continuous_toK_comp (A := (S.space.obj d).obj.right) (fun a => (x, a))
                (continuous_const.prodMk continuous_id)))))
          ((congrArg (fun q => pointMap (M.space.map (λ_ d).hom) (ap (M.σ (𝟙_ D) d).right q))
            (smk_base_right x)).trans
              ((congrArg (pointMap (M.space.map (λ_ d).hom)) (ap_base (M.σ (𝟙_ D) d))).trans
                (ap_base (M.space.map (λ_ d).hom).hom))))
      naturality := fun d e f => ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (hom_ext'
        fun a => by
          have h := M.σ_natural (𝟙 (𝟙_ D)) f x a
          rw [M.space.map_id] at h
          change pointMap (M.space.map (λ_ e).hom)
              (ap (M.σ (𝟙_ D) e).right (smk x (pointMap (S.space.map f) a))) =
            pointMap (M.space.map f) (pointMap (M.space.map (λ_ d).hom)
              (ap (M.σ (𝟙_ D) d).right (smk x a)))
          refine (congrArg (pointMap (M.space.map (λ_ e).hom)) h).trans ?_
          change pointMap (M.space.map (𝟙 _ ⊗ₘ f) ≫ M.space.map (λ_ e).hom) _ =
            pointMap (M.space.map (λ_ d).hom ≫ M.space.map f) _
          rw [← Functor.map_comp, ← Functor.map_comp, id_tensorHom, leftUnitor_naturality])) }
  comm d e a b := by
    change ap (M.σ d e).right
        (smk (pointMap (M.space.map (λ_ d).hom) (ap (M.σ (𝟙_ D) d).right (smk x a))) b) =
      pointMap (M.space.map (λ_ (d ⊗ e)).hom)
        (ap (M.σ (𝟙_ D) (d ⊗ e)).right (smk x (ap (S.mul d e).right (smk a b))))
    have h := M.σ_natural (λ_ d).hom (𝟙 e) (ap (M.σ (𝟙_ D) d).right (smk x a)) b
    rw [S.space.map_id] at h
    refine h.trans (Eq.trans ?_
      (congrArg (pointMap (M.space.map (λ_ (d ⊗ e)).hom)) (M.σ_assoc (𝟙_ D) d e x a b)))
    change _ = pointMap (M.space.map (α_ (𝟙_ D) d e).hom ≫ M.space.map (λ_ (d ⊗ e)).hom) _
    rw [← Functor.map_comp, tensorHom_id, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]

/-- Maps out of `S` are the points of the value at the unit. -/
def fromUnitEquiv (M : Spectra S) : (selfSpectrum S ⟶ M) ≃ (M.space.obj (𝟙_ D)).obj.right where
  toFun g := pointMap (g.app.app (𝟙_ D)) (ap S.unit.right s0one)
  invFun := fromUnit M
  left_inv g := Spectra.Hom.ext (NatTrans.ext (funext fun d => ObjectProperty.hom_ext _
    (Under.UnderMorphism.ext (hom_ext' fun a => by
      change pointMap (M.space.map (λ_ d).hom) (ap (M.σ (𝟙_ D) d).right
        (smk (pointMap (g.app.app (𝟙_ D)) (ap S.unit.right s0one)) a)) = pointMap (g.app.app d) a
      refine (congrArg (pointMap (M.space.map (λ_ d).hom))
        (g.comm (𝟙_ D) d (ap S.unit.right s0one) a)).trans ?_
      change pointMap (g.app.app _ ≫ M.space.map (λ_ d).hom) _ = _
      rw [← g.app.naturality]
      exact congrArg (pointMap (g.app.app d)) (S.one_mul d a)))))
  right_inv x := by
    change pointMap (M.space.map (λ_ (𝟙_ D)).hom)
      (ap (M.σ (𝟙_ D) (𝟙_ D)).right (smk x (ap S.unit.right s0one))) = x
    rw [unitors_equal]
    exact M.σ_one _ x

/-- The evaluation at the unit of a map after another. -/
theorem fromUnitEquiv_comp {M M' : Spectra S} (g : selfSpectrum S ⟶ M) (h : M ⟶ M') :
    fromUnitEquiv M' (g ≫ h) = pointMap (h.app.app (𝟙_ D)) (fromUnitEquiv M g) :=
  rfl

/-- Maps out of `S⁰` are points. -/
def twoPointEquiv (A : TObj.{0}) : (addBasepoint (TopCat.disk.{0} 0) ⟶ A) ≃ A.obj.right where
  toFun g := restrictPoint g ⟨⟨0, by simp⟩⟩
  invFun a := extendPoint (ContinuousMap.const _ a)
  left_inv g := addBasepoint_hom_ext (ContinuousMap.ext fun k => by
    have : Subsingleton (TopCat.disk.{0} 0) :=
      inferInstanceAs (Subsingleton (ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1)))
    rw [restrictPoint_extendPoint, Subsingleton.elim k ⟨⟨0, by simp⟩⟩]
    rfl)
  right_inv _ := rfl

theorem isEmpty_diskBoundary_zero : IsEmpty (TopCat.diskBoundary.{0} 0) := ⟨fun x => by
  have := x.down.2
  rw [Metric.mem_sphere, Subsingleton.elim x.down.1 0, dist_self] at this
  exact zero_ne_one this⟩

/-- The free spectrum on `(∂D⁰)₊` is the point. -/
def fromPointEquiv (M : Spectra S) :
    (pointSpectrum S ⟶ M) ≃ (addBasepoint (TopCat.diskBoundary.{0} 0) ⟶ M.space.obj (𝟙_ D)) where
  toFun _ := extendPoint ⟨isEmpty_diskBoundary_zero.elim,
    continuous_iff_continuousAt.2 fun x => (isEmpty_diskBoundary_zero.false x).elim⟩
  invFun _ := zeroMap _ _
  left_inv g := by
    have h := zeroMap_comp (pointSpectrum S) g
    rw [← id_eq_zeroMap fun _ => subsingleton_pointObj, Category.id_comp] at h
    exact h.symm
  right_inv _ := addBasepoint_hom_ext
    (ContinuousMap.ext fun x => (isEmpty_diskBoundary_zero.false x).elim)

end DiagramSpectraModels
