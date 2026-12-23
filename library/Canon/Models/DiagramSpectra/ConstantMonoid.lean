import Canon.Lemmas.Topology.BasedKSpaceLifting
import Canon.Models.DiagramSpectra.LevelZero
import Canon.Topology.Category.CompactlyGenerated.SmashMonoidal

/-!
# The constant monoid `S⁰` over the natural numbers

With the constant monoid at `S⁰` a spectrum is a sequence of based spaces and based maps. The
constant sequence on a based space `A` is free on `A` at degree `0`, so every based map gives a
free map there.
-/

open CategoryTheory MonoidalCategory Limits KTop KTopStar Topology OnePoint DiagramSpectra

noncomputable section

namespace DiagramSpectraModels

attribute [local instance] homTopology

/-- `S⁰` as an object of the category of based weak Hausdorff spaces. -/
abbrev zeroSphere : TObj.{0} :=
  ⟨S0, isWH_S0⟩

/-- The constant monoid at `S⁰`. -/
def constMonoid : DMonoid (Discrete ℕ) where
  space := (Functor.const _).obj zeroSphere
  isDSpace := isDSpace_functor _
  unit := 𝟙 _
  mul _ _ := (runitIso S0).hom
  mul_natural _ _ _ _ := rfl
  one_mul _ a := by
    rcases s0_cases a with rfl | rfl <;> rfl
  mul_one _ _ := rfl
  mul_assoc _ _ _ a b c := by
    rcases s0_cases b with rfl | rfl <;> rcases s0_cases c with rfl | rfl <;> rfl

/-- The constant sequence on `A`. -/
def constSpectrum (A : TObj.{0}) : Spectra constMonoid where
  space := (Functor.const _).obj A
  isDSpace := isDSpace_functor _
  σ _ _ := (runitIso A.obj).hom
  σ_natural _ _ _ _ := rfl
  σ_one _ _ := rfl
  σ_assoc _ _ _ x a b := by
    rcases s0_cases a with rfl | rfl <;> rcases s0_cases b with rfl | rfl <;> rfl

/-- The map of constant sequences given by a based map. -/
def constMap {A B : TObj.{0}} (p : A ⟶ B) : constSpectrum A ⟶ constSpectrum B where
  app := (Functor.const _).map p
  comm _ _ x a := by
    rcases s0_cases a with rfl | rfl
    · exact (ap_base p.hom).symm
    · rfl

/-- The composite `M 0 → M (0 + n) = M n` along the action of the non-base point. -/
def fromZero (M : Spectra constMonoid) (n : Discrete ℕ) :
    M.space.obj (𝟙_ (Discrete ℕ)) ⟶ M.space.obj n :=
  ObjectProperty.homMk (runitIso _).inv ≫
    (ObjectProperty.homMk (M.σ (𝟙_ (Discrete ℕ)) n) :
      (⟨smash (M.space.obj (𝟙_ (Discrete ℕ))).obj S0, smashWH _ _
        (M.space.obj (𝟙_ (Discrete ℕ))).property isWH_S0⟩ : TObj.{0}) ⟶ _) ≫
      M.space.map (λ_ n).hom

/-- The map out of a constant sequence given by a based map into the value at `0`. -/
def fromConst {A : TObj.{0}} (M : Spectra constMonoid)
    (f : A ⟶ M.space.obj (𝟙_ (Discrete ℕ))) : constSpectrum A ⟶ M where
  app := Discrete.natTrans fun d => f ≫ fromZero M d
  comm d e x a := by
    rcases s0_cases a with rfl | rfl
    · exact ((congrArg (ap (M.σ d e).right) (smk_base_right _)).trans (ap_base (M.σ d e))).trans
        (ap_base (f ≫ fromZero M (d ⊗ e)).hom).symm
    · change ap (M.σ d e).right (smk (pointMap (M.space.map (λ_ d).hom)
        (ap (M.σ (𝟙_ _) d).right (smk (pointMap f x) s0one))) s0one) =
        pointMap (M.space.map (λ_ (d ⊗ e)).hom)
          (ap (M.σ (𝟙_ _) (d ⊗ e)).right (smk (pointMap f x) s0one))
      have h := M.σ_natural (λ_ d).hom (𝟙 e)
        (ap (M.σ (𝟙_ _) d).right (smk (pointMap f x) s0one)) s0one
      refine h.trans (Eq.trans ?_ (congrArg (pointMap (M.space.map (λ_ (d ⊗ e)).hom))
        (M.σ_assoc (𝟙_ _) d e (pointMap f x) s0one s0one)))
      change _ = pointMap (M.space.map (α_ (𝟙_ _) d e).hom ≫ M.space.map (λ_ (d ⊗ e)).hom) _
      rw [← Functor.map_comp, tensorHom_id, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]

/-- Maps out of a constant sequence are based maps into the value at `0`. -/
def fromConstEquiv (A : TObj.{0}) (M : Spectra constMonoid) :
    (constSpectrum A ⟶ M) ≃ (A ⟶ M.space.obj (𝟙_ (Discrete ℕ))) where
  toFun g := g.app.app (𝟙_ (Discrete ℕ))
  invFun := fromConst M
  left_inv g := Spectra.Hom.ext (NatTrans.ext (funext fun d =>
    hom_ext_toContinuousMap (ContinuousMap.ext fun x => by
      change pointMap (M.space.map (λ_ d).hom)
        (ap (M.σ (𝟙_ _) d).right (smk (pointMap (g.app.app (𝟙_ _)) x) s0one)) =
          pointMap (g.app.app d) x
      refine (congrArg (pointMap (M.space.map (λ_ d).hom)) (g.comm (𝟙_ _) d x s0one)).trans ?_
      change pointMap (g.app.app _ ≫ M.space.map (λ_ d).hom) _ = _
      rw [← g.app.naturality]
      rfl)))
  right_inv f := hom_ext_toContinuousMap (ContinuousMap.ext fun x => by
    change pointMap (M.space.map (λ_ (𝟙_ (Discrete ℕ))).hom)
      (ap (M.σ (𝟙_ _) (𝟙_ _)).right (smk (pointMap f x) s0one)) = pointMap f x
    rw [unitors_equal]
    exact M.σ_one _ (pointMap f x))

/-- A based space in degree `0` and points above. -/
def atZero (A : TObj.{0}) : Spectra constMonoid where
  space := Discrete.functor (levelZeroObj A)
  isDSpace := isDSpace_functor _
  σ
    | ⟨0⟩, ⟨0⟩ => (runitIso A.obj).hom
    | ⟨_⟩, ⟨_⟩ => bmk (fun _ => base _) continuous_const rfl
  σ_natural {d d' e e'} f g x a := by
    obtain ⟨d⟩ := d; obtain ⟨d'⟩ := d'; obtain ⟨e⟩ := e; obtain ⟨e'⟩ := e'
    obtain rfl : d = d' := Discrete.eq_of_hom f
    obtain rfl : e = e' := Discrete.eq_of_hom g
    rw [functor_map_eq, functor_map_eq]
    rfl
  σ_one d x := by
    obtain ⟨_ | n⟩ := d
    · rw [functor_map_eq]
      rfl
    · exact subsingleton_pointObj.elim _ _
  σ_assoc d e f x a b := by
    obtain ⟨_ | i⟩ := d <;> obtain ⟨_ | j⟩ := e <;> obtain ⟨_ | k⟩ := f
    · rw [functor_map_eq]
      rcases s0_cases a with rfl | rfl <;> rcases s0_cases b with rfl | rfl <;> rfl
    all_goals exact subsingleton_pointObj.elim _ _

end DiagramSpectraModels
