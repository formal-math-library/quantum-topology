import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.HomotopyFiber
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PathLift
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Fibre products of Segal spaces along levelwise fibrations

Homotopy fibre products commute with fibre products and send fibrations of cospans to fibrations,
so a fibre product of Segal spaces along a levelwise Kan fibration is a Segal space.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {X Y Z X' Y' Z' : SSet.{u}} [SSet.KanComplex Z] [SSet.KanComplex Z'] {f : X ⟶ Z}
  {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {B : SSet.{u}}

/-- A map of cospans made of Kan fibrations gives a Kan fibration of homotopy fibre products. -/
theorem fibration_hofibMap {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} [Fibration a] [Fibration b]
    [Fibration c] (w₁ : f ≫ c = a ≫ f') (w₂ : g ≫ c = b ≫ g') :
    Fibration (hofibMap w₁ w₂) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro P Q i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨d, ⟨k⟩⟩ := hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  let i : (Λ[d + 1, k] : SSet.{u}) ⟶ Δ[d + 1] := Λ[d + 1, k].ι
  have mem : J i := by simp only [J, MorphismProperty.iSup_iff]; exact ⟨d, ⟨k⟩⟩
  have sa : CommSq (u ≫ hofibSource f g) i a (v ≫ hofibSource f' g') :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (u ≫ ·)
      (show hofibSource f g ≫ a = hofibMap w₁ w₂ ≫ hofibSource f' g' from rfl)).trans
        ((reassoc_of% sq.w) _))⟩
  have sb : CommSq (u ≫ hofibTarget f g) i b (v ≫ hofibTarget f' g') :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (u ≫ ·)
      (show hofibTarget f g ≫ b = hofibMap w₁ w₂ ≫ hofibTarget f' g' from rfl)).trans
        ((reassoc_of% sq.w) _))⟩
  have := (SSet.modelCategoryQuillen.fibration_iff a).1 inferInstance _ mem
  have := (SSet.modelCategoryQuillen.fibration_iff b).1 inferInstance _ mem
  have hc : HasLiftingProperty
      ((SSet.Subcomplex.range i).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι c := by
    refine SSet.anodyneExtensions_unionProd_ι' _ _ ?_ c
        ((SSet.modelCategoryQuillen.fibration_iff c).1 inferInstance)
    rw [show SSet.Subcomplex.range i = Λ[d + 1, k] from Subfunctor.range_ι _]
    exact SSet.anodyneExtensions.horn_ι k
  have heval : hofibMap w₁ w₂ ▷ Δ[1] ≫ hofibEval f' g' = hofibEval f g ≫ c :=
    toFiberProduct_whiskerRight_hofibEval _ _ _ _ _
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := exists_path_lift i hc (u ▷ _ ≫ hofibEval f g)
    (sa.lift ≫ f) (sb.lift ≫ g) (v ▷ _ ≫ hofibEval f' g')
    (by rw [SSet.ι₀_comp_assoc, ι₀_hofibEval, reassoc_of% sa.fac_left])
    (by rw [SSet.ι₁_comp_assoc, ι₁_hofibEval, reassoc_of% sb.fac_left])
    (by rw [Category.assoc, ← heval, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, sq.w])
    (by rw [Category.assoc, w₁, reassoc_of% sa.fac_right, SSet.ι₀_comp_assoc, ι₀_hofibEval])
    (by rw [Category.assoc, w₂, reassoc_of% sb.fac_right, SSet.ι₁_comp_assoc, ι₁_hofibEval])
  refine CommSq.HasLift.mk' ⟨toFiberProduct sa.lift sb.lift G hG₀ hG₁,
    hofib_hom_ext sa.fac_left sb.fac_left ?_, hofib_hom_ext sa.fac_right sb.fac_right ?_⟩
  · rw [comp_whiskerRight_assoc, toFiberProduct_whiskerRight_hofibEval, hG]
  · rw [comp_whiskerRight_assoc, heval, reassoc_of% toFiberProduct_whiskerRight_hofibEval, hGc]

variable {X₀ Y₀ Z₀ X₁ Y₁ Z₁ : SSet.{u}} [SSet.KanComplex Z₀] [SSet.KanComplex Z₁]
  {f₀ : X₀ ⟶ Z₀} {g₀ : Y₀ ⟶ Z₀} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁}

/-- Homotopy fibre products commute with fibre products. -/
theorem isPullback_hofibMap {a : X ⟶ X₁} {b : Y ⟶ Y₁} {c : Z ⟶ Z₁} {a' : X ⟶ X'} {b' : Y ⟶ Y'}
    {c' : Z ⟶ Z'} {p : X₁ ⟶ X₀} {q : Y₁ ⟶ Y₀} {r : Z₁ ⟶ Z₀} {p' : X' ⟶ X₀} {q' : Y' ⟶ Y₀}
    {r' : Z' ⟶ Z₀} (hX : IsPullback a a' p p') (hY : IsPullback b b' q q')
    (hZ : IsPullback c c' r r') (wa₁ : f ≫ c = a ≫ f₁) (wb₁ : g ≫ c = b ≫ g₁)
    (wa₂ : f ≫ c' = a' ≫ f') (wb₂ : g ≫ c' = b' ≫ g') (wp : f₁ ≫ r = p ≫ f₀)
    (wq : g₁ ≫ r = q ≫ g₀) (wp' : f' ≫ r' = p' ≫ f₀) (wq' : g' ≫ r' = q' ≫ g₀) :
    IsPullback (hofibMap wa₁ wb₁) (hofibMap wa₂ wb₂) (hofibMap wp wq) (hofibMap wp' wq') := by
  refine IsPullback.of_forall_isPullback_app fun l ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact NatTrans.congr_app ((hofibMap_comp _ _ _ _).trans ((hofibMap_congr hX.w hY.w hZ.w).trans
      (hofibMap_comp _ _ _ _).symm)) l
  · rintro s t ⟨h₁, h₂⟩
    refine HomotopyFiberProductSimplex.ext ?_ ?_ (hZ.hom_ext ?_ ?_)
    · exact ((Types.isPullback_iff _ _ _ _).1 (hX.map ((evaluation _ _).obj l))).2.1 _ _
        ⟨congrArg HomotopyFiberProductSimplex.fst h₁, congrArg HomotopyFiberProductSimplex.fst h₂⟩
    · exact ((Types.isPullback_iff _ _ _ _).1 (hY.map ((evaluation _ _).obj l))).2.1 _ _
        ⟨congrArg HomotopyFiberProductSimplex.snd h₁, congrArg HomotopyFiberProductSimplex.snd h₂⟩
    · rw [← hofibMap_path wa₁ wb₁, ← hofibMap_path wa₁ wb₁]
      exact congrArg HomotopyFiberProductSimplex.path h₁
    · rw [← hofibMap_path wa₂ wb₂, ← hofibMap_path wa₂ wb₂]
      exact congrArg HomotopyFiberProductSimplex.path h₂
  · intro s t h
    obtain ⟨x, hx₁, hx₂⟩ := ((Types.isPullback_iff _ _ _ _).1 (hX.map ((evaluation _ _).obj l))).2.2
      s.fst t.fst (congrArg HomotopyFiberProductSimplex.fst h)
    obtain ⟨y, hy₁, hy₂⟩ := ((Types.isPullback_iff _ _ _ _).1 (hY.map ((evaluation _ _).obj l))).2.2
      s.snd t.snd (congrArg HomotopyFiberProductSimplex.snd h)
    have hpath : s.path ≫ r = t.path ≫ r' := by
      rw [← hofibMap_path wp wq, ← hofibMap_path wp' wq']
      exact congrArg HomotopyFiberProductSimplex.path h
    let γ := hZ.lift s.path t.path hpath
    refine ⟨⟨x, y, γ, hZ.hom_ext ?_ ?_, hZ.hom_ext ?_ ?_⟩,
      HomotopyFiberProductSimplex.ext hx₁ hy₁ ((hofibMap_path wa₁ wb₁ _).trans
        (hZ.lift_fst _ _ _)),
      HomotopyFiberProductSimplex.ext hx₂ hy₂ ((hofibMap_path wa₂ wb₂ _).trans
        (hZ.lift_snd _ _ _))⟩
    · rw [Category.assoc, hZ.lift_fst, s.path_zero, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm ((congrArg (f₁.app l) hx₁.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app wa₁ l) x).symm)
    · rw [Category.assoc, hZ.lift_snd, t.path_zero, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm ((congrArg (f'.app l) hx₂.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app wa₂ l) x).symm)
    · rw [Category.assoc, hZ.lift_fst, s.path_one, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm ((congrArg (g₁.app l) hy₁.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app wb₁ l) y).symm)
    · rw [Category.assoc, hZ.lift_snd, t.path_one, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm ((congrArg (g'.app l) hy₂.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app wb₂ l) y).symm)

namespace SimplicialSpace

variable {P U₁ U₂ U₀ : SimplicialSpace.{u}} {p₁ : P ⟶ U₁} {p₂ : P ⟶ U₂} {q₁ : U₁ ⟶ U₀}
  {q₂ : U₂ ⟶ U₀}

/-- The fibre product of Segal spaces along a levelwise Kan fibration is a Segal space. -/
theorem IsSegalSpace.of_isPullback_fibration (sq : IsPullback p₁ p₂ q₁ q₂)
    (hq : ∀ a, Fibration (q₁.app a)) (s₁ : U₁.IsSegalSpace) (s₂ : U₂.IsSegalSpace)
    (s₀ : U₀.IsSegalSpace) : P.IsSegalSpace := by
  have sqa (a) : IsPullback (p₁.app a) (p₂.app a) (q₁.app a) (q₂.app a) :=
    sq.map ((evaluation _ _).obj a)
  have hK : ∀ a, SSet.KanComplex (P.obj a) := fun a ↦ by
    have := s₂.isKan a
    have : Fibration (p₂.app a) := (SSet.modelCategoryQuillen.fibration_iff _).2
      (MorphismProperty.of_isPullback (sqa a)
          ((SSet.modelCategoryQuillen.fibration_iff _).1 (hq a)))
    exact isFibrant_of_fibration (p₂.app a)
  refine ⟨hK, fun m l ↦ ?_⟩
  have := hK
  have := s₁.isKan
  have := s₂.isKan
  have := s₀.isKan
  have w (U V : SimplicialSpace.{u}) (φ : U ⟶ V) (a : SimplexCategory)
      (v : (⦋0⦌ : SimplexCategory) ⟶ a) :
      U.map v.op ≫ φ.app (op ⦋0⦌) = φ.app (op a) ≫ V.map v.op :=
    φ.naturality v.op
  have H := isPullback_hofibMap
    (f := P.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (g := P.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op)
    (sqa (op ⦋m⦌)) (sqa (op ⦋l⦌)) (sqa (op ⦋0⦌)) (w _ _ p₁ _ _) (w _ _ p₁ _ _)
    (w _ _ p₂ _ _) (w _ _ p₂ _ _) (w _ _ q₁ _ _) (w _ _ q₁ _ _) (w _ _ q₂ _ _) (w _ _ q₂ _ _)
  have hfib : Fibration (hofibMap (w _ _ q₁ _ (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))
      (w _ _ q₁ _ (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0))) := by
    have := hq (op ⦋m⦌)
    have := hq (op ⦋l⦌)
    have := hq (op ⦋0⦌)
    exact fibration_hofibMap _ _
  have := hq (op ⦋m + l⦌)
  let L (U : SimplicialSpace.{u}) [SSet.KanComplex (U.obj (op ⦋0⦌))] :=
    homotopyFiberProduct.lift (f := U.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (g := U.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op) (U.map (frontIncl m l).op)
      (U.map (backIncl m l).op) (U.map_frontIncl_last m l)
  have nat : ∀ (U V : SimplicialSpace.{u}) [SSet.KanComplex (U.obj (op ⦋0⦌))]
      [SSet.KanComplex (V.obj (op ⦋0⦌))] (φ : U ⟶ V),
      L U ≫ hofibMap (w _ _ φ _ (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))
        (w _ _ φ _ (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0)) = φ.app (op ⦋m + l⦌) ≫ L V :=
    fun U V _ _ φ ↦ (homotopyFiberProduct.lift_hofibMap _ _ _).trans
      ((homotopyFiberProduct.lift_congr (φ.naturality _) (φ.naturality _)).trans
        (homotopyFiberProduct.comp_lift _ _).symm)
  have : SSet.KanComplex (hofib (U₂.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (U₂.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op)) := kanComplex_homotopyFiberProduct _ _
  have : SSet.KanComplex (hofib (U₀.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (U₀.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op)) := kanComplex_homotopyFiberProduct _ _
  have h := IsWeakEquivalence.pullback_map (nat U₁ U₀ q₁).symm (nat U₂ U₀ q₂).symm
    (s₁.segal m l) (s₂.segal m l) (s₀.segal m l)
  have e : L P ≫ H.isoPullback.hom = (sqa (op ⦋m + l⦌)).isoPullback.hom ≫
      pullback.map _ _ _ _ (L U₁) (L U₂) (L U₀) (nat U₁ U₀ q₁).symm (nat U₂ U₀ q₂).symm := by
    apply pullback.hom_ext
    · simp only [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.map, pullback.lift_fst,
        IsPullback.isoPullback_hom_fst_assoc]
      exact nat P U₁ p₁
    · simp only [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.map, pullback.lift_snd,
        IsPullback.isoPullback_hom_snd_assoc]
      exact nat P U₂ p₂
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso H.isoPullback.hom)).1 ?_
  show IsWeakEquivalence (L P ≫ H.isoPullback.hom)
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp h

end SimplicialSpace

end Canon
