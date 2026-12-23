import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.BaseChange
import Canon.Lemmas.Supplements.MoritaObjects.Composites

/-!
# Lifting factorisations of morphisms of homotopy categories

Let `q : T ⟶ S` be a map of Segal spaces that is an equivalence on objects and along which triangles
lift when their composite sides do. Then a morphism of the homotopy category of `T` whose image is a
composite is a composite of two morphisms over the given ones.

## Main results

* `HigherCat.surjective_mapπ₀_lift_hoPullback_map`: a square of homotopy fibre products meets every
  path component if the squares of the factors do.
* `HigherCat.surjective_mapπ₀_lift_compComposite`: composition witnesses between given objects lift
  if triangles do.
* `Supplements.exists_factorization`: factorisations lift.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

section Spaces

/-- If a commutative square meets every path component of the homotopy fibre product, then two
vertices with images in one path component of the base come from one vertex, up to path
components. -/
theorem exists_π₀_mk_app_eq_of_surjective {W X Y Z : SSet.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} [SSet.KanComplex Z] {w : p ≫ f = q ≫ g}
    (h : Function.Surjective (SSet.mapπ₀ (hoPullback.lift w))) {a : X _⦋0⦌} {b : Y _⦋0⦌}
    (hab : SSet.π₀.mk (f.app (op ⦋0⦌) a) = SSet.π₀.mk (g.app (op ⦋0⦌) b)) :
    ∃ t : W _⦋0⦌, SSet.π₀.mk (p.app (op ⦋0⦌) t) = SSet.π₀.mk a ∧
      SSet.π₀.mk (q.app (op ⦋0⦌) t) = SSet.π₀.mk b := by
  obtain ⟨s, rfl, rfl⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq f g a b hab
  obtain ⟨t, ht⟩ := h (SSet.π₀.mk s)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective t
  refine ⟨t, ?_, ?_⟩
  · have := congrArg (SSet.mapπ₀ (hoPullback.fst f g)) ht
    rwa [← SSet.mapπ₀_comp_apply, hoPullback.lift_fst] at this
  · have := congrArg (SSet.mapπ₀ (hoPullback.snd f g)) ht
    rwa [← SSet.mapπ₀_comp_apply, hoPullback.lift_snd] at this

variable {X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ X Y Z : SSet.{u}} {f₀ : X₀ ⟶ Z₀} {g₀ : Y₀ ⟶ Z₀}
  {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂} {a₁ : X₁ ⟶ X₀} {b₁ : Y₁ ⟶ Y₀}
  {c₁ : Z₁ ⟶ Z₀} {a₂ : X₂ ⟶ X₀} {b₂ : Y₂ ⟶ Y₀} {c₂ : Z₂ ⟶ Z₀} {f : X ⟶ Z} {g : Y ⟶ Z}
  {p₁ : X ⟶ X₁} {p₂ : X ⟶ X₂} {q₁ : Y ⟶ Y₁} {q₂ : Y ⟶ Y₂} {r₁ : Z ⟶ Z₁} {r₂ : Z ⟶ Z₂}

/-- A commutative square of homotopy fibre products meets every path component of its homotopy fibre
product if the squares of the factors do and the square of the bases is a homotopy pullback. -/
theorem surjective_mapπ₀_lift_hoPullback_map [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] [SSet.KanComplex (hoPullback c₁ c₂)]
    {hf₁ : f₁ ≫ c₁ = a₁ ≫ f₀} {hg₁ : g₁ ≫ c₁ = b₁ ≫ g₀} {hf₂ : f₂ ≫ c₂ = a₂ ≫ f₀}
    {hg₂ : g₂ ≫ c₂ = b₂ ≫ g₀} {hp₁ : f ≫ r₁ = p₁ ≫ f₁} {hq₁ : g ≫ r₁ = q₁ ≫ g₁}
    {hp₂ : f ≫ r₂ = p₂ ≫ f₂} {hq₂ : g ≫ r₂ = q₂ ≫ g₂} (wX : p₁ ≫ a₁ = p₂ ≫ a₂)
    (wY : q₁ ≫ b₁ = q₂ ≫ b₂) (wZ : r₁ ≫ c₁ = r₂ ≫ c₂)
    (w : hoPullback.map p₁ q₁ r₁ hp₁ hq₁ ≫ hoPullback.map a₁ b₁ c₁ hf₁ hg₁ =
      hoPullback.map p₂ q₂ r₂ hp₂ hq₂ ≫ hoPullback.map a₂ b₂ c₂ hf₂ hg₂)
    (hX : Function.Surjective (SSet.mapπ₀ (hoPullback.lift wX)))
    (hY : Function.Surjective (SSet.mapπ₀ (hoPullback.lift wY)))
    (hZ : IsWeakEquivalence (hoPullback.lift wZ)) :
    Function.Surjective (SSet.mapπ₀ (hoPullback.lift w)) := by
  have h₁ : f ≫ hoPullback.lift wZ = hoPullback.lift wX ≫
      hoPullback.map f₁ f₂ f₀ hf₁.symm hf₂.symm := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ hp₁ hp₂
  have h₂ : g ≫ hoPullback.lift wZ = hoPullback.lift wY ≫
      hoPullback.map g₁ g₂ g₀ hg₁.symm hg₂.symm := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ hq₁ hq₂
  have h := AdditionalLemmas.Completion.surjective_mapπ₀_hoPullback_map hX hY hZ h₁ h₂
  rw [← hoPullback.lift_interchange hf₁ hg₁ hf₂ hg₂ hf₁.symm hf₂.symm hg₁.symm hg₂.symm hp₁ hq₁ hp₂
    hq₂ wX wY wZ w h₁ h₂] at h
  intro x
  obtain ⟨y, hy⟩ := h (SSet.mapπ₀ (hoPullback.interchange _ _ _ _ _ _ _ _) x)
  rw [SSet.mapπ₀_comp_apply] at hy
  exact ⟨y, (isWeakEquivalence_of_isIso
    (hoPullback.interchange _ _ _ _ _ _ _ _)).bijective_mapπ₀.1 hy⟩

end Spaces

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Let a map be an equivalence on objects. If triangles lift along it when their composite sides
do, then so do the composition witnesses between given objects. -/
theorem surjective_mapπ₀_lift_compComposite {T S : NUpleSimplicialSpace.{u} (n + 1)} {q : T ⟶ S}
    (k : (Fin n → SimplexCategory)ᵒᵖ) (kT : ∀ j, SSet.KanComplex ((T.curry.obj j).obj k))
    (kS : ∀ j, SSet.KanComplex ((S.curry.obj j).obj k))
    (h₀ : IsWeakEquivalence (((curryMap q).app (op ⦋0⦌)).app k))
    (h₂ : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (congrArg (fun t => t.app k)
      (curryMap_naturality q (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌).op))))) (x y z : T.Obj) :
    Function.Surjective (SSet.mapπ₀ (hoPullback.lift (congrArg (fun t => t.app k)
      (compSpaceMap_comp_compComposite q x y z).symm))) := by
  have := kT (op ⦋0⦌)
  have := kT (op ⦋2⦌)
  have := kS (op ⦋0⦌)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]).obj k) :=
    kanComplex_stdSimplex_zero
  have hT : SSet.KanComplex ((T.curry _⦋0⦌).obj k ⊗ (T.curry _⦋0⦌).obj k) := kanComplex_tensor _ _
  have : SSet.KanComplex ((T.curry _⦋0⦌ ⊗ T.curry _⦋0⦌).obj k) := hT
  have : SSet.KanComplex ((T.curry _⦋0⦌ ⊗ T.curry _⦋0⦌ ⊗ T.curry _⦋0⦌).obj k) :=
    kanComplex_tensor ((T.curry _⦋0⦌).obj k) ((T.curry _⦋0⦌ ⊗ T.curry _⦋0⦌).obj k)
  have hS : SSet.KanComplex ((S.curry _⦋0⦌).obj k ⊗ (S.curry _⦋0⦌).obj k) := kanComplex_tensor _ _
  have : SSet.KanComplex ((S.curry _⦋0⦌ ⊗ S.curry _⦋0⦌).obj k) := hS
  have : SSet.KanComplex ((S.curry _⦋0⦌ ⊗ S.curry _⦋0⦌ ⊗ S.curry _⦋0⦌).obj k) :=
    kanComplex_tensor ((S.curry _⦋0⦌).obj k) ((S.curry _⦋0⦌ ⊗ S.curry _⦋0⦌).obj k)
  let c : S.curry _⦋0⦌ ⊗ S.curry _⦋0⦌ ⊗ S.curry _⦋0⦌ ⟶ S.curry _⦋0⦌ ⊗ S.curry _⦋0⦌ :=
    lift (fst _ _) (snd _ _ ≫ snd _ _)
  have := kanComplex_hoPullback (((curryMap q).app (op ⦋0⦌) ⊗ₘ (curryMap q).app (op ⦋0⦌)).app k)
    (c.app k)
  have hγ := isWeakEquivalence_tensorHom_of_kanComplex h₀ h₀
  have e : lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
      ((curryMap q).app (op ⦋0⦌) ⊗ₘ (curryMap q).app (op ⦋0⦌)) =
      ((curryMap q).app (op ⦋0⦌) ⊗ₘ (curryMap q).app (op ⦋0⦌) ⊗ₘ
        (curryMap q).app (op ⦋0⦌)) ≫ c := by
    ext : 1 <;> simp [c]
  dsimp only [compSpaceMap, compComposite, homSpaceMap, hoPullbackFunctor.map]
  refine surjective_mapπ₀_lift_hoPullback_map _ rfl (congrArg (fun t => t.app k) e) _ h₂ ?_ ?_
  · refine (IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_snd_of_isIso _ _)
      ?_).bijective_mapπ₀.2
    rw [hoPullback.lift_snd]
    exact isWeakEquivalence_id _
  · refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence
      hγ _) ((congrArg IsWeakEquivalence (hoPullback.lift_snd _)).mpr ?_)
    exact isWeakEquivalence_tensorHom_of_kanComplex h₀ hγ

/-- Composable arrows of a Segal space are the first two sides of a composition witness, up to the
morphisms of the homotopy category. -/
theorem hoCat.exists_compSpace {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsSegalSpace X.zeroSlice) {x y z : X.Obj} (a : (X.homSpace x y).Obj)
    (b : (X.homSpace y z).Obj) :
    ∃ t : (X.compSpace x y z).Obj, hoCat.homMk (objMap (X.compFirst x y z) t) = hoCat.homMk a ∧
      hoCat.homMk (objMap (X.compSecond x y z) t) = hoCat.homMk b := by
  obtain ⟨-, ⟨t, h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique h
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk a) (SSet.π₀.mk b)
  exact ⟨t, hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₁),
    hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₂)⟩

end HigherCat

namespace Supplements

open HigherCat NUpleSimplicialSpace

/-- Let a map of Segal spaces be an equivalence on objects, and let triangles lift along it when
their composite sides do. Then a morphism of the source whose image is the composite of two
morphisms, through the image of an object, is the composite of two morphisms over these. -/
theorem exists_factorization {T S : NUpleSimplicialSpace.{u} 1} {q : T ⟶ S} (hT : IsNFoldSegal T)
    (hS : IsNFoldSegal S) (h₀ : IsWeakEquivalence (q.app (op (zeroIndex 1))))
    (h₂ : Function.Surjective (SSet.mapπ₀ (hoPullback.lift (q.naturality compositeSide))))
    {P Q R : hoCat T} (f : P ⟶ Q) (a : (hoCat.map q).obj P ⟶ (hoCat.map q).obj R)
    (b : (hoCat.map q).obj R ⟶ (hoCat.map q).obj Q) (hab : a ≫ b = (hoCat.map q).map f) :
    ∃ (a' : P ⟶ R) (b' : R ⟶ Q), a' ≫ b' = f ∧ (hoCat.map q).map a' = a ∧
      (hoCat.map q).map b' = b := by
  let F : SimplexCategory ⥤ (Fin 1 → SimplexCategory) := Functor.pi' fun _ => 𝟭 _
  have hF : F = Prod.sectL SimplexCategory (zeroIndex 0) ⋙ consFunctor 0 :=
    Functor.pi_ext _ _ fun i => by fin_cases i; rfl
  have h₀' : IsWeakEquivalence (q.app (op (F.obj ⦋0⦌))) := h₀
  have h₂' : Function.Surjective (SSet.mapπ₀ (hoPullback.lift
    (q.naturality (F.map (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌)).op))) := h₂
  rw [hF] at h₀' h₂'
  have kT K : SSet.KanComplex (T.obj K) := hT.1.kanComplex_obj 0 K.unop
  have kS K : SSet.KanComplex (S.obj K) := hS.1.kanComplex_obj 0 K.unop
  have sT : IsSegalSpace T.zeroSlice := slice_first_eq_zeroSlice T ▸ hT.1 0 _
  have sS : IsSegalSpace S.zeroSlice := slice_first_eq_zeroSlice S ▸ hS.1 0 _
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 P
  obtain ⟨z, rfl⟩ := hoCat.mk_bijective.2 Q
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 R
  obtain ⟨φ, rfl⟩ := hoCat.exists_homMk_eq sT f
  obtain ⟨α, rfl⟩ := hoCat.exists_homMk_eq (x := objMap q x) (y := objMap q y) sS a
  obtain ⟨β, rfl⟩ := hoCat.exists_homMk_eq (x := objMap q y) (y := objMap q z) sS b
  obtain ⟨t, t₁, t₂⟩ := hoCat.exists_compSpace sS α β
  have e : hoCat.homMk (objMap (homSpaceMap q x z) φ) =
      hoCat.homMk (objMap (S.compComposite (objMap q x) (objMap q y) (objMap q z)) t) := by
    rw [← hoCat.homMk_comp, t₁, t₂, ← hoCat.map_map_homMk]
    exact hab.symm
  have := kanComplex_homSpace_obj kS (objMap q x) (objMap q z) (op (zeroIndex 0))
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_π₀_mk_app_eq_of_surjective (surjective_mapπ₀_lift_compComposite
    (op (zeroIndex 0)) (fun _ => kT _) (fun _ => kS _) h₀' h₂' x y z)
    (hoCat.π₀_mk_eq_of_homMk_eq sS e)
  refine ⟨hoCat.homMk (objMap (T.compFirst x y z) τ), hoCat.homMk (objMap (T.compSecond x y z) τ),
    (hoCat.homMk_comp τ).trans (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq hτ₁)), ?_, ?_⟩
  · refine (hoCat.map_map_homMk q _).trans (.trans (hoCat.homMk_congr
      (hoCat.class_eq_of_π₀_mk_eq ?_)) t₁)
    refine .trans (congrArg SSet.π₀.mk ?_)
      (congrArg (SSet.mapπ₀ ((S.compFirst _ _ _).app (op (zeroIndex 0)))) hτ₂)
    exact congrArg (fun u => objMap u τ) (compSpaceMap_comp_compFirst q x y z).symm
  · refine (hoCat.map_map_homMk q _).trans (.trans (hoCat.homMk_congr
      (hoCat.class_eq_of_π₀_mk_eq ?_)) t₂)
    refine .trans (congrArg SSet.π₀.mk ?_)
      (congrArg (SSet.mapπ₀ ((S.compSecond _ _ _).app (op (zeroIndex 0)))) hτ₂)
    exact congrArg (fun u => objMap u τ) (compSpaceMap_comp_compSecond q x y z).symm

end Supplements
