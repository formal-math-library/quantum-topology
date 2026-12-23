import Canon.HigherCat.ComponentCategory
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.BaseChange
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.ClosedWitness
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoCat
import Canon.Lemmas.HigherCat.HoPullbackComponents
import Canon.Lemmas.HigherCat.HoPullbackInvertible
import Canon.Lemmas.HigherCat.PathIsomorphisms
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.FibreArrows

/-!
# Homotopy fibres of completions

Let `q : T ⟶ S` be a map of Segal spaces and `q' : T' ⟶ S'` the map of their completions.  The
homotopy fibre `F'` of `q'` can have more objects than the homotopy fibre `F` of `q`: an object of
`F'` is an object of `T'` with a path of `S'`, and the isomorphism of `S` behind this path need not
come from an isomorphism of `T`.  If such isomorphisms lift, `F'` is the completion of `F`.

## Main results

* `Supplements.isEquivalentObj_of_isHomotopyPullback`: the objects of `F'`.
* `Supplements.isDwyerKanEquivalence_of_isHomotopyPullback`: the map from `F` to `F'`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open AdditionalLemmas.Completion (isHomotopyPullback_homSpaceMapOfEq_app)
open FurtherTheory.FusionLoops.HigherCat.HoCatSanity (hoCat.map_isEquivalence_of_isNFoldSegal)
open FurtherTheory.FusionLoops.HigherFusion (nonempty_iso_of_contractible)
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace Supplements

section Categories

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D'] {F : C ⥤ D}
  {F' : C' ⥤ D'} {A : C ⥤ C'} {B : D ⥤ D'}

/-- If the isomorphisms out of the image of an object lift along a functor, they lift along every
functor that is equivalent to it. -/
theorem exists_mapIso_eq_of_iso [A.EssSurj] [B.Full] [B.Faithful] (α : F ⋙ B ≅ A ⋙ F') {x : C}
    (hx : ∀ (y : C) (e : F.obj x ≅ F.obj y), ∃ e' : x ≅ y, F.mapIso e' = e) {y : C'}
    (e : F'.obj (A.obj x) ≅ F'.obj y) : ∃ e' : A.obj x ≅ y, F'.mapIso e' = e := by
  let τ := A.objObjPreimageIso y
  obtain ⟨e', he⟩ := hx (A.objPreimage y)
    (B.preimageIso (α.app x ≪≫ e ≪≫ (F'.mapIso τ).symm ≪≫ (α.app _).symm))
  refine ⟨A.mapIso e' ≪≫ τ, Iso.ext ?_⟩
  have h : B.map (F.map e'.hom) ≫ α.hom.app _ = α.hom.app _ ≫ F'.map (A.map e'.hom) :=
    α.hom.naturality e'.hom
  have h' : F.map e'.hom = _ := congrArg Iso.hom he
  rw [← cancel_epi (α.hom.app x)]
  simp [← reassoc_of% h, h']

end Categories

section Fibre

variable {F T B S : NUpleSimplicialSpace.{u} 1} {i : F ⟶ T} {j : F ⟶ B} {q : T ⟶ S} {s : B ⟶ S}

/-- Two objects of a homotopy fibre of complete Segal spaces lie in one path component if the
isomorphisms of the base between their images lift. -/
theorem π₀_mk_eq_of_isHomotopyPullback
    (sq : ∀ K, IsHomotopyPullback (i.app K) (j.app K) (q.app K) (s.app K))
    (hB : ∀ K, IsWeakEquivalence (toUnit (B.obj K))) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (kF : ∀ K, SSet.KanComplex (F.obj K)) (hT : IsCompleteNFoldSegal T)
    (hS : IsCompleteNFoldSegal S) {x y : F.Obj}
    (h : ∀ e : (hoCat.map q).obj (hoCat.mk (objMap i x)) ≅
        (hoCat.map q).obj (hoCat.mk (objMap i y)),
      ∃ e' : hoCat.mk (objMap i x) ≅ hoCat.mk (objMap i y), (hoCat.map q).mapIso e' = e) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  have cB : IsCompleteNFoldSegal B := (isCompleteNFoldSegal_iff_of_isWeakEquivalence
    ({ app := fun K => toUnit (B.obj K) } : B ⟶ NUpleSimplicialSpace.const 1 (𝟙_ SSet.{u})) hB kB
    fun _ => kanComplex_tensorUnit).2 (isCompleteNFoldSegal_const_of_kanComplex 1 _)
  have w : ∀ v : F.Obj, objMap s (objMap j v) = objMap q (objMap i v) := fun v =>
    (congrArg (fun k => k.app (op ⦋0⦌) v) (sq (op (zeroIndex 1))).w).symm
  -- the isomorphism of the base that comes from the contractible corner lifts
  obtain ⟨β⟩ := nonempty_iso_of_contractible cB.1 hB (hoCat.mk (objMap j x))
    (hoCat.mk (objMap j y))
  obtain ⟨e', he⟩ := h (eqToIso (congrArg hoCat.mk (w x).symm) ≪≫ (hoCat.map s).mapIso β ≪≫
    eqToIso (congrArg hoCat.mk (w y)))
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hT).1 e'.hom
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice cB).1 β.hom
  have hab : hoCat.homMk (objMap (homSpaceMap q (objMap i x) (objMap i y)) a) =
      hoCat.homMk (objMap (homSpaceMapOfEq s (w x) (w y)) b) := by
    have key : ∀ {P Q P' Q' : hoCat S} (hP : P = P') (hQ : Q' = Q) {m : P ⟶ Q} {k : P' ⟶ Q'},
        m = eqToHom hP ≫ k ≫ eqToHom hQ → eqToHom hP.symm ≫ m ≫ eqToHom hQ.symm = k := by
      rintro _ _ _ _ rfl rfl _ _ rfl
      simp
    have hs := hoCat.map_map_homMk_of_eq s (w x) (w y) b
    rw [hb] at hs
    rw [← hoCat.map_map_homMk, ha]
    exact (congrArg Iso.hom he).trans (key _ _ hs)
  -- so there is an arrow of the fibre over it
  have kT : ∀ K, SSet.KanComplex (T.obj K) := fun K => hT.2.1 K.unop
  have kS : ∀ K, SSet.KanComplex (S.obj K) := fun K => hS.2.1 K.unop
  have hsq := isHomotopyPullback_homSpaceMapOfEq_app sq kF kT kB kS (x := x) (x' := y) rfl rfl rfl
    rfl rfl rfl (w x) (w y) (op (zeroIndex 0))
  have := kanComplex_homSpace_obj kS (objMap q (objMap i x)) (objMap q (objMap i y))
    (op (zeroIndex 0))
  have := kanComplex_homSpace_obj kT (objMap i x) (objMap i y) (op (zeroIndex 0))
  have := kanComplex_homSpace_obj kB (objMap j x) (objMap j y) (op (zeroIndex 0))
  simp only [homSpaceMapOfEq_rfl] at hsq
  obtain ⟨v, hv, -⟩ := exists_π₀_hoPullback_of_eq ((homSpaceMap q _ _).app (op (zeroIndex 0)))
    ((homSpaceMapOfEq s (w x) (w y)).app (op (zeroIndex 0))) (s := SSet.π₀.mk a)
    (t := SSet.π₀.mk b) (hoCat.π₀_mk_eq_of_homMk_eq (isCompleteSegalSpace_zeroSlice hS).1 hab)
  obtain ⟨c, rfl⟩ := hsq.isWeakEquivalence_lift.bijective_mapπ₀.2 v
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective c
  have hu : SSet.π₀.mk (objMap (homSpaceMap i x y) u) = SSet.π₀.mk a := by
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hoPullback.lift_fst] at hv
  have : IsIso (hoCat.homMk (objMap (homSpaceMap i x y) u)) := by
    have e := (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq hu)).trans ha
    rw [e]
    infer_instance
  obtain ⟨z, hz⟩ := exists_π₀_mk_idHom_eq (isCompleteSegalSpace_zeroSlice hT)
    (objMap (homSpaceMap i x y) u)
  rw [objMap_homSpaceArrow_idHom_eq_σ] at hz
  have h₁ : IsInvertible T.zeroSlice (((zeroSliceHom i).app (op ⦋1⦌)).app (op ⦋0⦌)
      (objMap (homSpaceArrow F x y) u)) := by
    have e : ((zeroSliceHom i).app (op ⦋1⦌)).app (op ⦋0⦌) (objMap (homSpaceArrow F x y) u) =
        objMap (homSpaceArrow T _ _) (objMap (homSpaceMap i x y) u) :=
      congrArg (fun k => k.app (op ⦋0⦌) u) (homSpaceMap_app_comp_fst i x y (op (zeroIndex 0))).symm
    rw [e]
    exact (isInvertible_congr_of_π₀_mk_eq (X := T.zeroSlice) (fun _ => kT _) hz).2
      (isInvertible_degenerate T.zeroSlice _)
  have h₂ : IsInvertible B.zeroSlice (((zeroSliceHom j).app (op ⦋1⦌)).app (op ⦋0⦌)
      (objMap (homSpaceArrow F x y) u)) :=
    (isInvertible_congr_of_π₀_mk_eq (X := B.zeroSlice) (fun _ => kB _)
      (π₀_mk_eq_of_isWeakEquivalence_toUnit (hB _) _ _)).1
        (isInvertible_degenerate B.zeroSlice (B.objZero (objMap j x)))
  obtain ⟨p, hp⟩ := exists_π₀_mk_σ_eq_of_isHomotopyPullback (W := F.zeroSlice)
    (A := T.zeroSlice) (D := B.zeroSlice) (C := S.zeroSlice) (a := zeroSliceHom i)
    (b := zeroSliceHom j) (f := zeroSliceHom q) (g := zeroSliceHom s) (fun K => sq _)
    (isCompleteSegalSpace_zeroSlice hT) (isCompleteSegalSpace_zeroSlice hS)
    (isCompleteSegalSpace_zeroSlice cB) h₁ h₂
  obtain ⟨γ, δ, hγ₀, hγ₁, hδ₀, hδ₁, -⟩ :=
    FurtherTheory.FusionLoops.HigherFusion.exists_pathPoint_of_arrow u
  have ends : ∀ {γ : Δ[1] ⟶ F.zeroSlice _⦋0⦌} {v v' : (F.zeroSlice _⦋0⦌) _⦋0⦌},
      intervalVertex 0 ≫ γ = SSet.const v → intervalVertex 1 ≫ γ = SSet.const v' →
        SSet.π₀.mk v = SSet.π₀.mk v' := fun h₀ h₁ => by
    have := SSet.π₀.sound (edgeOfEndpoints _ h₀ h₁)
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
  exact (π₀_mk_objZero_eq_iff F x y).1
    ((ends hγ₀ hγ₁).symm.trans ((π₀_mk_edgeSource_eq hp).trans (ends hδ₀ hδ₁)))

/-- **Objects of homotopy fibres of completions.** If the isomorphisms out of the image of an object
`x` of a homotopy fibre lift, then every object of the homotopy fibre of completions is equivalent
to the image of `x`. -/
theorem isEquivalentObj_of_isHomotopyPullback {F' T' B' S' : NUpleSimplicialSpace.{u} 1}
    {i' : F' ⟶ T'} {j' : F' ⟶ B'} {q' : T' ⟶ S'} {s' : B' ⟶ S'}
    (sq' : ∀ K, IsHomotopyPullback (i'.app K) (j'.app K) (q'.app K) (s'.app K))
    (hB' : ∀ K, IsWeakEquivalence (toUnit (B'.obj K))) (kB' : ∀ K, SSet.KanComplex (B'.obj K))
    (hF' : IsCompleteNFoldSegal F') {f : F ⟶ F'} {t : T ⟶ T'} {c : S ⟶ S'} (hi : f ≫ i' = i ≫ t)
    (hq : q ≫ c = t ≫ q') (ht : IsCompletion t) (hc : IsCompletion c) (x : F.Obj)
    (hx : ∀ (y : hoCat T) (e : (hoCat.map q).obj (hoCat.mk (objMap i x)) ≅ (hoCat.map q).obj y),
      ∃ e' : hoCat.mk (objMap i x) ≅ y, (hoCat.map q).mapIso e' = e) (y : F'.Obj) :
    IsEquivalentObj F' (objMap f x) y := by
  have := hoCat.map_isEquivalence_of_isNFoldSegal ht.1 ht.2.1.1 t ht.2.2
  have := hoCat.map_isEquivalence_of_isNFoldSegal hc.1 hc.2.1.1 c hc.2.2
  have key : ∀ (v : T'.Obj) (_ : v = objMap t (objMap i x)) (y : hoCat T')
      (e : (hoCat.map q').obj (hoCat.mk v) ≅ (hoCat.map q').obj y),
        ∃ e' : hoCat.mk v ≅ y, (hoCat.map q').mapIso e' = e := by
    rintro _ rfl y e
    exact exists_mapIso_eq_of_iso (eqToIso ((hoCat.map_comp q c).symm.trans
      ((congrArg hoCat.map hq).trans (hoCat.map_comp t q')))) hx e
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal hF' _ _).2 (π₀_mk_eq_of_isHomotopyPullback sq'
    hB' kB' (fun K => hF'.2.1 K.unop) ht.2.1 hc.2.1
    (key _ (congrArg (fun k => objMap k x) hi) _))

/-- **Homotopy fibres of completions.** A map of homotopy fibres, over contractible spaces, that
comes from completions of the total space and of the base is a Dwyer–Kan equivalence if the
isomorphisms out of the image of an object lift. -/
theorem isDwyerKanEquivalence_of_isHomotopyPullback {F' T' B' S' : NUpleSimplicialSpace.{u} 1}
    {i' : F' ⟶ T'} {j' : F' ⟶ B'} {q' : T' ⟶ S'} {s' : B' ⟶ S'}
    (sq : ∀ K, IsHomotopyPullback (i.app K) (j.app K) (q.app K) (s.app K))
    (sq' : ∀ K, IsHomotopyPullback (i'.app K) (j'.app K) (q'.app K) (s'.app K))
    (hB : ∀ K, IsWeakEquivalence (toUnit (B.obj K)))
    (hB' : ∀ K, IsWeakEquivalence (toUnit (B'.obj K))) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (kB' : ∀ K, SSet.KanComplex (B'.obj K)) (hF : IsNFoldSegal F) (hF' : IsCompleteNFoldSegal F')
    {f : F ⟶ F'} {t : T ⟶ T'} {b : B ⟶ B'} {c : S ⟶ S'} (hi : f ≫ i' = i ≫ t)
    (hj : f ≫ j' = j ≫ b) (hq : q ≫ c = t ≫ q') (hs : s ≫ c = b ≫ s') (ht : IsCompletion t)
    (hc : IsCompletion c) (x : F.Obj)
    (hx : ∀ (y : hoCat T) (e : (hoCat.map q).obj (hoCat.mk (objMap i x)) ≅ (hoCat.map q).obj y),
      ∃ e' : hoCat.mk (objMap i x) ≅ y, (hoCat.map q).mapIso e' = e) :
    IsDwyerKanEquivalence f := by
  have hb : IsDwyerKanEquivalence b :=
    isDwyerKanEquivalence_of_forall_isWeakEquivalence b kB kB' fun K =>
      (hB' K).of_comp_right (toUnit_unique (toUnit (B.obj K)) (b.app K ≫ toUnit _) ▸ hB K)
  refine isDwyerKanEquivalence_of_isHomotopyPullback_of_surjective sq sq' hF.kanComplex_level
    ht.1.kanComplex_level kB hc.1.kanComplex_level (fun K => hF'.2.1 K.unop)
    (fun K => ht.2.1.2.1 K.unop) kB' (fun K => hc.2.1.2.1 K.unop) hi hj hq hs ht.2.2 hb hc.2.2
    fun v => ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective v
  exact ⟨SSet.π₀.mk x, (isEquivalentObj_iff_of_isCompleteNFoldSegal hF' _ _).1
    (isEquivalentObj_of_isHomotopyPullback sq' hB' kB' hF' hi hq ht hc x hx y)⟩

end Fibre

end Supplements
