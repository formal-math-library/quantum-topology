import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TwistBaseChange

/-!
# Functors given by a line bundle on a product

Let `E` be the functor of sheaves on `Y` given by an invertible sheaf on `Y × T`: the tensor product
of it with the pullback of `E M` has a couniversal arrow to the pullback of `M`.  At a point of `T`
it is a right adjoint, and its value at a pushforward along a map from an affine `S` is the
pushforward of a line bundle on the product with `S`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.Tori.exists_natTrans_point`, `SatakeTheory.Tori.exists_natTrans_restrict`: values at a
  point and restriction to a part of `T`;
* `SatakeTheory.Tori.exists_couniversal_twist`: values at pushforwards.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {Y T : Prestack k} (hY : IsPerfectArtinStack Y)
  (c : (SheafClasses (prod Y T))ˣ) {E : qcohHo.obj (op Y) ⥤ qcohHo.obj (op T)}
  (e : E ⋙ sheafPullback (prod.snd Y T) ⋙ tensorClass (c : SheafClasses (prod Y T)) ⟶
    sheafPullback (prod.fst Y T))
  (he : ∀ M N, Function.Bijective fun φ : N ⟶ E.obj M =>
    (sheafPullback (prod.snd Y T) ⋙ tensorClass (c : SheafClasses (prod Y T))).map φ ≫ e.app M)

omit [CharZero k] in
/-- The product with a point of the second factor. -/
theorem isPullback_toPoint_lift (x : point k ⟶ T) :
    IsPullback (Hom.points (toPoint Y)) (Hom.points (prod.lift (𝟙 Y) (toPoint Y ≫ x)))
      (Hom.points x) (Hom.points (prod.snd Y T)) := by
  have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
  have hT : IsPullback (Hom.points (prod.fst Y T)) (Hom.points (prod.snd Y T)) Y.proj T.proj :=
    IsPullback.of_hasPullback _ _
  refine (IsPullback.of_right ?_
    (congrArg (fun m : Y ⟶ T => Hom.points m) (prod.lift_snd (𝟙 Y) (toPoint Y ≫ x))) hT).flip
  rw [show Hom.points (prod.lift (𝟙 Y) (toPoint Y ≫ x)) ≫ Hom.points (prod.fst Y T) = 𝟙 _ from
    congrArg (fun m : Y ⟶ Y => Hom.points m) (prod.lift_fst _ _), Hom.points_proj]
  exact IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩

include hY he in
/-- **At a point** the couniversal arrows go to the sheaves themselves. -/
theorem exists_natTrans_point {x : point k ⟶ T} (hx : SSet.leftFibrations x.hom.left) :
    ∃ ε : (E ⋙ sheafPullback x) ⋙ sheafPullback (toPoint Y) ⋙ tensorClass (pullbackClass
        (prod.lift (𝟙 Y) (toPoint Y ≫ x)) (c : SheafClasses (prod Y T))) ⟶ 𝟭 _,
      ∀ M N, Function.Bijective fun φ : N ⟶ (E ⋙ sheafPullback x).obj M =>
        (sheafPullback (toPoint Y) ⋙ tensorClass (pullbackClass
          (prod.lift (𝟙 Y) (toPoint Y ≫ x)) (c : SheafClasses (prod Y T)))).map φ ≫ ε.app M := by
  obtain ⟨ε, hε⟩ := exists_natTrans_couniversal_restrict (hasPerfectFibres_prodSnd hY T) hx
    (isPullback_toPoint_lift x) (prod.lift_snd _ _).symm c e he
  have h : sheafPullback (prod.fst Y T) ⋙
      sheafPullback (prod.lift (𝟙 Y) (toPoint Y ≫ x)) = 𝟭 _ := by
    rw [← sheafPullback_comp, prod.lift_fst, sheafPullback_id]
  exact exists_natTrans_couniversal_of_eq h ε hε

include hY he in
/-- **The functor restricts** along left fibrations. -/
theorem exists_natTrans_restrict {D : Prestack k} {s : D ⟶ T}
    (hs : SSet.leftFibrations s.hom.left) :
    ∃ e' : (E ⋙ sheafPullback s) ⋙ sheafPullback (prod.snd Y D) ⋙
        tensorClass (pullbackClass (prod.map (𝟙 Y) s) (c : SheafClasses (prod Y T))) ⟶
          sheafPullback (prod.fst Y D),
      ∀ M N, Function.Bijective fun φ : N ⟶ (E ⋙ sheafPullback s).obj M =>
        (sheafPullback (prod.snd Y D) ⋙ tensorClass (pullbackClass (prod.map (𝟙 Y) s)
          (c : SheafClasses (prod Y T)))).map φ ≫ e'.app M := by
  obtain ⟨ε, hε⟩ := exists_natTrans_couniversal_restrict (hasPerfectFibres_prodSnd hY T) hs
    (isPullback_prodMap_id Y s).flip (prod.map_snd _ _).symm c e he
  have h : sheafPullback (prod.fst Y T) ⋙ sheafPullback (prod.map (𝟙 Y) s) =
      sheafPullback (prod.fst Y D) := by
    rw [← sheafPullback_comp, prod.map_fst, Category.comp_id]
  exact exists_natTrans_couniversal_of_eq h ε hε

variable {S : Prestack k} {z : S.points _⦋0⦌} (hz : IsStronglyInitial z) {f : S ⟶ Y}
  {M : qcohHo.obj (op Y)} {y : qcohHo.obj (op S)} (u : (sheafPullback f).obj M ⟶ y)
  (hu : ∀ N, Function.Bijective fun φ : N ⟶ M => (sheafPullback f).map φ ≫ u)

include hY he hz hu in
/-- **Values at pushforwards** from an affine are pushforwards of twists. -/
theorem exists_couniversal_twist : ∃ v : (sheafPullback (prod.snd S T) ⋙ tensorClass
      (pullbackClass (prod.map f (𝟙 T)) (c : SheafClasses (prod Y T)))).obj (E.obj M) ⟶
        (sheafPullback (prod.fst S T)).obj y, ∀ N, Function.Bijective fun φ : N ⟶ E.obj M =>
    (sheafPullback (prod.snd S T) ⋙ tensorClass
      (pullbackClass (prod.map f (𝟙 T)) (c : SheafClasses (prod Y T)))).map φ ≫ v := by
  have w : prod.map f (𝟙 T) ≫ prod.fst Y T = prod.fst S T ≫ f := prod.map_fst _ _
  have w' : prod.map f (𝟙 T) ≫ prod.snd Y T = prod.snd S T :=
    (prod.map_snd _ _).trans (Category.comp_id _)
  have h₁ := couniversal_of_isPullback (hasPerfectFibres_of_isStronglyInitial hY.1.2.1 hz f)
    (leftFibrations_points_prodFst Y T) (isPullback_prodMap_fst f T) w rfl rfl
      (sheafPullback_square w.symm) u hu
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso (prod.map f (𝟙 T))
    (c : SheafClasses (prod Y T))
  have w₂ : sheafPullback (prod.snd Y T) ⋙ sheafPullback (prod.map f (𝟙 T)) =
      sheafPullback (prod.snd S T) := by rw [← sheafPullback_comp, w']
  exact ⟨_, bijective_map_comp_of_iso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ κ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso w₂) _) (e.app M) (he M) _
      h₁⟩

end SatakeTheory.Tori

end
