import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Direction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.LevelwiseTrivial
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Restriction

/-!
# Gluing of vertices in a fibrant diagram

In an injectively fibrant diagram over finite pointed sets the index of a glued simplex in one
direction is cut out by those of its two parts. So gluing is a trivial fibration on the vertices
along a second direction when it is one on the lines in that direction, in particular when the
diagram is a Segal space in both.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- In a discretely fibrant Segal space the maps onto composable pairs are trivial fibrations. -/
theorem SimplicialSpace.IsSegalSpace.rlp_spineMap {X : SimplicialSpace.{u}} (hS : X.IsSegalSpace)
    (hF : X.IsDiscretelyFibrant) (m l : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (SimplicialSpace.spineMap X m l) := by
  obtain ⟨e⟩ := SimplicialSpace.nonempty_arrowIso_spineMap X m l
  exact ((MorphismProperty.rlp _).arrow_mk_iso_iff e).1
    (SimplicialSpace.restrictionEquivalences_of_innerAnodyne hF hS
      (SimplicialSpace.innerAnodyne_spine m l))

/-- The parts of a glued simplex are embedded. -/
instance mono_frontIncl (m l : ℕ) : Mono (SimplicialSpace.frontIncl m l) :=
  SimplexCategory.mono_iff_injective.2 fun _ _ h ↦ Fin.ext (congrArg Fin.val h :)

/-- The parts of a glued simplex are embedded. -/
instance mono_backIncl (m l : ℕ) : Mono (SimplicialSpace.backIncl m l) :=
  SimplexCategory.mono_iff_injective.2 fun _ _ h ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h :))

/-- A functor preserving fibre products carries a map into one to the map into the fibre product
of the images. -/
theorem rlp_map_lift_iff {C : Type*} [Category C] [HasPullbacks C] (E : C ⥤ SSet.{u})
    [PreservesLimitsOfShape WalkingCospan E] {W : MorphismProperty SSet.{u}} {P X Y Z : C}
    {f : P ⟶ X} {g : P ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z} (w : f ≫ p = g ≫ q)
    {f' : E.obj P ⟶ E.obj X} {g' : E.obj P ⟶ E.obj Y} {p' : E.obj X ⟶ E.obj Z}
    {q' : E.obj Y ⟶ E.obj Z} (hf : E.map f = f') (hg : E.map g = g') (hp : E.map p = p')
    (hq : E.map q = q') (w' : f' ≫ p' = g' ≫ q') :
    W.rlp (E.map (pullback.lift f g w)) ↔ W.rlp (pullback.lift f' g' w') := by
  subst hf hg hp hq
  refine W.rlp.arrow_mk_iso_iff (Arrow.isoMk' _ _ (Iso.refl _)
    ((IsPullback.of_hasPullback p q).map E).isoPullback ?_)
  apply pullback.hom_ext <;> simp [← E.map_comp, pullback.lift_fst, pullback.lift_snd]

namespace MultiSimplicialSpace

variable {n : ℕ} {i : Fin n}

/-- A map of indices which agree away from a direction. -/
def agreeMap {a b : MultiSimplex n} (h : ∀ l, l ≠ i → a l = b l) : a ⟶ b :=
  fun l ↦ if hl : l = i then SimplexCategory.const _ _ 0 else eqToHom (h l hl)

variable (X : MultiSimplicialSpace.{u} n)

/-- Indices which agree away from a direction have isomorphic vertices along it. -/
theorem isIso_map_agreeMap {a b : MultiSimplex n} (h : ∀ l, l ≠ i → a l = b l) :
    IsIso ((directionVertices i X).map (agreeMap h).op) := by
  let h' : ∀ l, l ≠ i → b l = a l := fun l hl ↦ (h l hl).symm
  refine ⟨(directionVertices i X).map (agreeMap h').op, ?_, ?_⟩ <;>
  · rw [← Functor.map_comp, ← op_comp]
    refine (directionVertices_map_congr _ (𝟙 _) fun l hl ↦ ?_).trans
      ((directionVertices i X).map_id _)
    show agreeMap _ l ≫ agreeMap _ l = 𝟙 _
    rw [agreeMap, agreeMap, dif_neg hl, dif_neg hl, eqToHom_trans]
    rfl

/-- Families of indices which agree away from a direction have isomorphic families of vertices
along it. -/
noncomputable def agreeIso {G G' : SimplexCategory ⥤ MultiSimplex n}
    (h : ∀ b l, l ≠ i → G'.obj b l = G.obj b l)
    (hf : ∀ {b b' : SimplexCategory} (f : b ⟶ b') l (hl : l ≠ i),
      G'.map f l ≫ eqToHom (h b' l hl) = eqToHom (h b l hl) ≫ G.map f l) :
    G.op ⋙ directionVertices i X ≅ G'.op ⋙ directionVertices i X :=
  NatIso.ofComponents
    (fun b ↦ @asIso _ _ _ _ ((directionVertices i X).map (agreeMap (h b.unop)).op)
      (isIso_map_agreeMap X _))
    fun {b b'} f ↦ by
      show (directionVertices i X).map (G.map f.unop).op ≫ _ =
        _ ≫ (directionVertices i X).map (G'.map f.unop).op
      dsimp only [asIso_hom]
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
      refine directionVertices_map_congr _ _ fun l hl ↦ ?_
      show agreeMap _ l ≫ G.map f.unop l = G'.map f.unop l ≫ agreeMap _ l
      rw [agreeMap, agreeMap, dif_neg hl, dif_neg hl]
      exact (hf f.unop l hl).symm

/-- Letting two coordinates vary in either order gives the same indices. -/
theorem directionFunctor_comm {j : Fin n} (hij : i ≠ j) (k : MultiSimplex n)
    (a b : SimplexCategory) : (directionFunctor i ((directionFunctor j k).obj a)).obj b =
      (directionFunctor j ((directionFunctor i k).obj b)).obj a := by
  rw [directionFunctor_obj, directionFunctor_obj, directionFunctor_obj, directionFunctor_obj,
    Function.update_comm hij]

/-- Letting two coordinates vary in either order gives the same family of indices. -/
def directionFunctorsIso {j : Fin n} (hij : i ≠ j) (k : MultiSimplex n) (b : SimplexCategory) :
    directionFunctor j k ⋙ directionFunctors i ⋙ (evaluation _ _).obj b ≅
      directionFunctor j ((directionFunctor i k).obj b) :=
  NatIso.ofComponents (fun a ↦ eqToIso (directionFunctor_comm hij k a b))
    fun {a a'} f ↦ funext fun l ↦ by
      show (directionMap i ((directionFunctor j k).map f)).app b l ≫
          (eqToIso (directionFunctor_comm hij k a' b)).hom l =
        (eqToIso (directionFunctor_comm hij k a b)).hom l ≫
          (directionFunctor j ((directionFunctor i k).obj b)).map f l
      simp only [eqToIso.hom, Functor.eqToHom_proj]
      simp only [directionMap]
      by_cases hlj : l = j
      · subst hlj
        rw [dif_neg hij.symm, directionFunctor_map_self, directionFunctor_map_self]
        simp
      · rw [directionFunctor_map_of_ne hlj, directionFunctor_map_of_ne hlj]
        split_ifs with hli <;> simp

end MultiSimplicialSpace

namespace GammaSpace

open MultiSimplicialSpace

variable {n : ℕ} {i j : Fin n} {A : GammaSpace.{u} n} (γ : SegalGamma) (k : MultiSimplex n)

/-- Restriction of the index in a direction along a map of ordinals. -/
abbrev glueMap (j : Fin n) {a a' : SimplexCategory} (f : a' ⟶ a) :
    ((γ, op ((directionFunctor j k).obj a)) : SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶
      (γ, op ((directionFunctor j k).obj a')) :=
  (𝟙 γ, ((directionFunctor j k).map f).op)

/-- A map of ordinals embedded in a direction is embedded at every coordinate. -/
theorem mono_directionFunctor_map {a a' : SimplexCategory} (f : a' ⟶ a) [Mono f] (l : Fin n) :
    Mono ((directionFunctor j k).map f l) := by
  rcases eq_or_ne l j with rfl | h
  · rw [directionFunctor_map_self]
    infer_instance
  · rw [directionFunctor_map_of_ne h]
    infer_instance

/-- Restriction along an embedding of ordinals is injective on elements. -/
theorem injective_restrictIndex_glueMap {a a' : SimplexCategory} (f : a' ⟶ a) [Mono f]
    (x : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    Function.Injective (restrictIndex (i := i) (x := x) (glueMap γ k j f)) := by
  rintro ⟨e, u⟩ ⟨e', u'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  refine Prod.ext ((cancel_epi (𝟙 γ)).1 h₁) (funext fun l ↦ ?_)
  have := mono_directionFunctor_map (j := j) k f l.1
  exact (cancel_mono ((directionFunctor j k).map f l.1)).1 (congrFun h₂ l)

/-- The parts of a glued simplex restrict to the same vertex. -/
theorem glueMap_sq (m l : ℕ) :
    glueMap γ k j (SimplicialSpace.frontIncl m l) ≫
        glueMap γ k j (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) =
      glueMap γ k j (SimplicialSpace.backIncl m l) ≫
        glueMap γ k j (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0) := by
  refine Prod.ext rfl ?_
  show ((directionFunctor j k).map _).op ≫ ((directionFunctor j k).map _).op =
    ((directionFunctor j k).map _).op ≫ ((directionFunctor j k).map _).op
  rw [← op_comp, ← op_comp, ← Functor.map_comp, ← Functor.map_comp,
    SimplicialSpace.frontIncl_comp_last]

/-- The parts of a glued simplex cut out its index. -/
theorem cutsOut_glueMap (hij : i ≠ j) (m l : ℕ) :
    CutsOut i (glueMap γ k j (SimplicialSpace.frontIncl m l))
      (glueMap γ k j (SimplicialSpace.backIncl m l))
      (glueMap γ k j (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))
      (glueMap γ k j (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0)) := by
  refine ⟨injective_restrictIndex_glueMap γ k _, injective_restrictIndex_glueMap γ k _, ?_⟩
  rintro x ⟨e₁, u₁⟩ ⟨e₂, u₂⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain rfl : e₁ = e₂ := (cancel_epi (𝟙 γ)).1 h₁
  let v₁ := u₁ ⟨j, hij.symm⟩ ≫ eqToHom (directionFunctor_obj_self ⦋m⦌)
  let v₂ := u₂ ⟨j, hij.symm⟩ ≫ eqToHom (directionFunctor_obj_self ⦋l⦌)
  have hv : v₁ ≫ SimplicialSpace.frontIncl m l = v₂ ≫ SimplicialSpace.backIncl m l := by
    have h' : u₁ ⟨j, hij.symm⟩ ≫ (directionFunctor j k).map (SimplicialSpace.frontIncl m l) j =
        u₂ ⟨j, hij.symm⟩ ≫ (directionFunctor j k).map (SimplicialSpace.backIncl m l) j :=
      congrFun h₂ ⟨j, hij.symm⟩
    rw [directionFunctor_map_self, directionFunctor_map_self] at h'
    simpa [v₁, v₂, ← Category.assoc, cancel_mono] using h'
  have key : ∀ r, ((v₁.toOrderHom r : ℕ) = m) ∧ ((v₂.toOrderHom r : ℕ) = 0) := fun r ↦ by
    have e : (v₁.toOrderHom r : ℕ) = m + (v₂.toOrderHom r : ℕ) :=
      congrArg (fun φ ↦ ((SimplexCategory.Hom.toOrderHom φ) r : ℕ)) hv
    have : (v₁.toOrderHom r : ℕ) < m + 1 := (v₁.toOrderHom r).isLt
    omega
  have hne : ∀ (p : {p : Fin n // p ≠ i}) (hp : p.1 ≠ j), u₁ p ≫ eqToHom
      (directionFunctor_obj_of_ne (k := k) hp ⦋m⦌) = u₂ p ≫ eqToHom
      (directionFunctor_obj_of_ne (k := k) hp ⦋l⦌) := fun p hp ↦ by
    have h' : u₁ p ≫ (directionFunctor j k).map (SimplicialSpace.frontIncl m l) p.1 =
        u₂ p ≫ (directionFunctor j k).map (SimplicialSpace.backIncl m l) p.1 := congrFun h₂ p
    rw [directionFunctor_map_of_ne hp, directionFunctor_map_of_ne hp] at h'
    rw [← cancel_mono (eqToHom (directionFunctor_obj_of_ne (k := k) hp ⦋m + l⦌))] at h'
    simpa using h'
  let u₀ : OtherCoordinates i ((directionFunctor j k).obj ⦋0⦌) x.2.unop := fun p ↦
    if hp : p.1 = j then SimplexCategory.const _ _ 0
    else u₁ p ≫ eqToHom ((directionFunctor_obj_of_ne hp ⦋m⦌).trans
      (directionFunctor_obj_of_ne hp ⦋0⦌).symm)
  refine ⟨(e₁, u₀), Prod.ext (Category.id_comp _) (funext fun p ↦ ?_),
    Prod.ext (Category.id_comp _) (funext fun p ↦ ?_)⟩ <;> obtain ⟨p, hp'⟩ := p
  · show u₀ ⟨p, hp'⟩ ≫ (directionFunctor j k).map _ p = u₁ ⟨p, hp'⟩
    rcases eq_or_ne p j with rfl | hp
    · rw [directionFunctor_map_self, ← cancel_mono (eqToHom (directionFunctor_obj_self ⦋m⦌))]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, u₀, dif_pos]
      ext r : 3
      exact Fin.ext (key r).1.symm
    · rw [directionFunctor_map_of_ne hp]
      simp [u₀, hp]
  · show u₀ ⟨p, hp'⟩ ≫ (directionFunctor j k).map _ p = u₂ ⟨p, hp'⟩
    rcases eq_or_ne p j with rfl | hp
    · rw [directionFunctor_map_self, ← cancel_mono (eqToHom (directionFunctor_obj_self ⦋l⦌))]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, u₀, dif_pos]
      ext r : 3
      exact Fin.ext (key r).2.symm
    · rw [directionFunctor_map_of_ne hp,
        ← cancel_mono (eqToHom (directionFunctor_obj_of_ne (k := k) (i := j) hp ⦋l⦌))]
      simp only [u₀, dif_neg hp, Category.assoc, eqToHom_trans]
      exact hne ⟨p, hp'⟩ hp

/-- Restriction along a map of indices alone, as a map of lines. -/
theorem directionFamily_map_id {k' : MultiSimplex n} (u : k' ⟶ k) :
    (A.directionFamily i).map
        (show ((γ, op k) : SegalGamma × (MultiSimplex n)ᵒᵖ) ⟶ (γ, op k') from (𝟙 γ, u.op)) =
      Functor.whiskerRight (NatTrans.op ((directionFunctors i).map u)) (A.levels.obj γ) := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  rw [directionFamily_map_app]
  rfl

variable (hA : IsInjectivelyFibrant A)

include hA

/-- Restriction along an embedding of ordinals in a direction is a discrete fibration of lines. -/
theorem isDiscreteFibration_glueMap {a a' : SimplexCategory} (f : a' ⟶ a) [Mono f] :
    SimplicialSpace.IsDiscreteFibration
      (X := (A.levels.obj γ).direction i ((directionFunctor j k).obj a))
      (Y := (A.levels.obj γ).direction i ((directionFunctor j k).obj a'))
      (Functor.whiskerRight (NatTrans.op ((directionFunctors i).map ((directionFunctor j k).map f)))
        (A.levels.obj γ)) := by
  have := SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_map hA (glueMap γ k j f) (injective_restrictIndex_glueMap (i := i) γ k f))
  rwa [directionFamily_map_id] at this

omit hA

/-- Gluing of vertices is a trivial fibration when it is one on the vertices of lines. -/
theorem rlp_spineMap_vertexFamily_of_restriction (m l : ℕ)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (SimplicialSpace.levelVerticesMap
      (restrictionComparison i A (glueMap_sq (j := j) γ k m l)))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SimplicialSpace.spineMap (vertexFamily i j (A.levels.obj γ) k) m l) := by
  let E := (Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)).obj
    ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
  let V := vertexFamily i j (A.levels.obj γ) k
  let D := A.directionFamily i
  have e : ∀ {a a' : SimplexCategory} (f : a' ⟶ a),
      E.map (D.map (glueMap γ k j f)) = V.map f.op := fun f ↦
    congrArg SimplicialSpace.levelVerticesMap (directionFamily_map_id γ _ _)
  exact (rlp_map_lift_iff E _ (e _) (e _) (e _) (e _) _).1 h

include hA

/-- In a fibrant diagram which is a Segal space in two directions gluing in the second is a
trivial fibration on the vertices along the first. -/
theorem rlp_spineMap_vertexFamily (hij : i ≠ j) (hi : IsSegalAlong i (A.levels.obj γ))
    (hj : ∀ k', ((A.levels.obj γ).direction j k').IsSegalSpace) (m l : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SimplicialSpace.spineMap (vertexFamily i j (A.levels.obj γ) k) m l) := by
  refine rlp_spineMap_vertexFamily_of_restriction γ k m l ?_
  let D := A.directionFamily i
  let p₁ := glueMap γ k j (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))
  let p₂ := glueMap γ k j (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0)
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) :=
    SimplexCategory.mono_iff_injective.2 fun r s _ ↦ Subsingleton.elim (α := Fin 1) r s
  have hd : ∀ k', ((D.obj (γ, op k')) : SimplicialSpace.{u}).IsDiscretelyFibrant :=
    fun k' ↦ isDiscretelyFibrant_direction (hA.gammaLevel γ) i k'
  have hs : ∀ k', ((D.obj (γ, op k')) : SimplicialSpace.{u}).IsSegalSpace := hi.isSegalSpace
  have hq := SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_map hA p₁ (injective_restrictIndex_glueMap (i := i) γ k _))
  have hq' := hq.of_isPullback (IsPullback.of_hasPullback (D.map p₁) (D.map p₂))
  refine SimplicialSpace.rlp_levelVerticesMap_of_levelwise
    (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
      (isInjectiveFibration_restriction hA _ (cutsOut_glueMap γ k hij m l)))
    (hd _) (hq'.isDiscretelyFibrant (hd _)) (hs _)
    (SimplicialSpace.IsSegalSpace.of_isPullback (IsPullback.of_hasPullback (D.map p₁) (D.map p₂))
      hq (hd _) (hd _) (hd _) (hs _) (hs _) (hs _)) fun b ↦ ?_
  let X := A.levels.obj γ
  let G : SimplicialSpace.{u} :=
    (directionFunctor j k ⋙ directionFunctors i ⋙ (evaluation _ _).obj b.unop).op ⋙ X
  have hG : (MorphismProperty.monomorphisms SSet.{u}).rlp (SimplicialSpace.spineMap G m l) := by
    have e : X.direction j ((directionFunctor i k).obj b.unop) ≅ G :=
      Functor.isoWhiskerRight (NatIso.op (directionFunctorsIso hij k b.unop)) X
    exact SimplicialSpace.rlp_spineMap_of_iso e
      ((hj _).rlp_spineMap (isDiscretelyFibrant_direction (hA.gammaLevel γ) j _) m l)
  have e : ∀ {a a' : SimplexCategory} (f : a' ⟶ a),
      ((evaluation _ _).obj b).map (D.map (glueMap γ k j f)) = G.map f.op := fun f ↦
    NatTrans.congr_app (directionFamily_map_id γ _ _) b
  exact .of_rlp ((rlp_map_lift_iff ((evaluation _ _).obj b) _ (e _) (e _) (e _) (e _) _).2 hG)

end GammaSpace

end Canon
