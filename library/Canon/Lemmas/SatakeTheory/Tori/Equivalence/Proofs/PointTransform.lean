import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.Proofs.PrestackClasses
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveBaseChange
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.VacuumKernel

/-!
# The transform of the sheaf at a point

Let `W` be a perfect stack and let `c` be the class of an invertible sheaf on `W × D`.  The
pushforward of the structure sheaf along a point `w` of `W` has the restriction of `c` to `w × D` as
its transform.  So the transform by `c`, tensored with the inverse of this restriction, takes it to
the structure sheaf.  At a point of `D` where `c` is trivial this normalised transform is global
sections.

See more: Laumon, *Transformation de Fourier généralisée*, Section 3.

## Main definitions and results

* `SatakeTheory.Tori.normalisedTransform`: the normalised transform.
* `SatakeTheory.Tori.nonempty_normalisedTransform_obj_iso`: its value at the sheaf at the point.
* `SatakeTheory.Tori.nonempty_normalisedTransform_comp_iso`: its restriction along a map.
* `SatakeTheory.Tori.nonempty_normalisedTransform_comp_point_iso`: its restriction to a point.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- A right adjoint takes couniversal arrows to couniversal arrows, which are invertible for an
equivalence. -/
theorem nonempty_iso_of_couniversal {Q : C ⥤ D} {Q' : D ⥤ C} (adj : Q ⊣ Q') {S : D ⥤ E} {y : D}
    {z : E} (θ : S.obj y ⟶ z) (hθ : ∀ N, Function.Bijective fun φ : N ⟶ y => S.map φ ≫ θ)
    {P : C ⥤ E} [P.IsEquivalence] (κ : Q ⋙ S ≅ P) : Nonempty (P.obj (Q'.obj y) ≅ z) := by
  let v : P.obj (Q'.obj y) ⟶ z := κ.inv.app _ ≫ S.map (adj.counit.app y) ≫ θ
  have hv (N : C) : Function.Bijective fun φ : N ⟶ Q'.obj y => P.map φ ≫ v := by
    refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
      (((κ.app N).homFromEquiv (Z := z)).bijective.comp
        ((hθ _).comp (adj.homEquiv N y).symm.bijective))
    have h := κ.inv.naturality φ
    simp only [Functor.comp_map] at h
    simp [v, Adjunction.homEquiv_counit, reassoc_of% h]
  have : IsIso v := isIso_of_yoneda_map_bijective v fun T => by
    let i := P.objObjPreimageIso T
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
      ((i.homFromEquiv (Z := z)).bijective.comp ((hv (P.objPreimage T)).comp
        ((Functor.FullyFaithful.ofFullyFaithful P).homEquiv.symm.bijective.comp
          (i.homFromEquiv (Z := P.obj (Q'.obj y))).symm.bijective)))
    simp [Functor.FullyFaithful.homEquiv]
  exact ⟨asIso v⟩

end

variable {k : Type u} [Field k] [CharZero k] {W D : Prestack k}

omit [CharZero k] in
/-- The second factor is the part of a product over a point of the first factor. -/
theorem isPullback_lift_toPoint (w : point k ⟶ W) :
    IsPullback (Hom.points (prod.lift (toPoint D ≫ w) (𝟙 D))) (Hom.points (toPoint D))
      (Hom.points (prod.fst W D)) (Hom.points w) := by
  let i := prod.lift (toPoint D) (𝟙 D)
  have hi : prod.snd (point k) D ≫ i = 𝟙 _ := prod.hom_ext (toPoint_ext _ _)
    (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp])
  have : IsIso (Hom.points i) := ⟨Hom.points (prod.snd _ D),
    congrArg (fun m : D ⟶ D => Hom.points m) (prod.lift_snd _ _),
    congrArg (fun m : prod (point k) D ⟶ prod (point k) D => Hom.points m) hi⟩
  have h : IsPullback (Hom.points i) (Hom.points (toPoint D)) (Hom.points (prod.fst (point k) D))
      (𝟙 _) := IsPullback.of_horiz_isIso ⟨(congrArg (fun m : D ⟶ point k => Hom.points m)
        (prod.lift_fst (toPoint D) (𝟙 D))).trans (Category.comp_id _).symm⟩
  have hw : i ≫ prod.map w (𝟙 D) = prod.lift (toPoint D ≫ w) (𝟙 D) := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, prod.lift_fst, ← Category.assoc, prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, prod.lift_snd, Category.comp_id, prod.lift_snd]
  rw [← hw, ← Category.id_comp (Hom.points w)]
  exact h.paste_horiz (isPullback_prodMap_fst w D)

/-- The transform of a class, normalised at a point `w` of `W`: it is tensored with the inverse of
the restriction of the class to `w × D`. -/
abbrev normalisedTransform (c : (SheafClasses (prod W D))ˣ)
    (R : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)) (w : point k ⟶ W) :
    qcohHo.obj (op W) ⥤ qcohHo.obj (op D) :=
  classTransform c.val R ⋙
    tensorClass (pullbackClass (prod.lift (toPoint D ≫ w) (𝟙 D)) c⁻¹.val)

variable (hW : IsPerfectArtinStack W) (c : (SheafClasses (prod W D))ˣ)
  {R : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)} (A : sheafPullback (prod.snd W D) ⊣ R)

include hW A

/-- **The normalised transform of the sheaf at the point** is the structure sheaf. -/
theorem nonempty_normalisedTransform_obj_iso {w : point k ⟶ W} {K : qcohHo.obj (op W)}
    (θ : (sheafPullback w).obj K ⟶ unitSheaf (point k))
    (hθ : ∀ N, Function.Bijective fun φ : N ⟶ K => (sheafPullback w).map φ ≫ θ) :
    Nonempty ((normalisedTransform c R w).obj K ≅ unitSheaf D) := by
  let σ := prod.lift (toPoint D ≫ w) (𝟙 D)
  have hσ : σ ≫ prod.fst W D = toPoint D ≫ w := prod.lift_fst _ _
  have hx := (isEquivalence_toAnimated k).isStronglyInitial_app
    (isStronglyInitial_groundSemifree k)
  have h := couniversal_of_isPullback (hasPerfectFibres_of_isStronglyInitial (S := point k)
    hW.1.2.1 hx w) (leftFibrations_points_prodFst W D) (isPullback_lift_toPoint w) hσ rfl rfl
      (sheafPullback_square hσ.symm) θ hθ
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso σ c⁻¹.val
  have : (tensorClass (pullbackClass σ c⁻¹.val)).IsEquivalence :=
    isEquivalence_tensorClass (Units.map (pullbackClass σ) c⁻¹)
  obtain ⟨m⟩ := nonempty_tensorClass_mul_iso c⁻¹.val c.val
  obtain ⟨o⟩ := nonempty_tensorClass_one_iso (Y := prod W D)
  rw [Units.inv_mul] at m
  let t := tensorClass c⁻¹.val
  let A' : sheafPullback (prod.snd W D) ⋙ t ⊣ tensorClass c.val ⋙ R :=
    A.comp (t.asEquivalence.toAdjunction.ofNatIsoRight
      (Iso.isoInverseComp (G := t.asEquivalence) (m ≪≫ o) ≪≫ Functor.rightUnitor _).symm)
  have e : sheafPullback (prod.snd W D) ⋙ sheafPullback σ = 𝟭 _ := by
    rw [← sheafPullback_comp, prod.lift_snd, sheafPullback_id]
  exact nonempty_iso_of_couniversal A' _ h (P := tensorClass (pullbackClass σ c⁻¹.val))
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ κ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso e) _ ≪≫ Functor.leftUnitor _)

/-- **Restriction of a normalised transform** along a map. -/
theorem nonempty_normalisedTransform_comp_iso (w : point k ⟶ W) {S : Prestack k} (b : S ⟶ D)
    {R' : qcohHo.obj (op (prod W S)) ⥤ qcohHo.obj (op S)}
    (A' : sheafPullback (prod.snd W S) ⊣ R') :
    Nonempty (normalisedTransform c R w ⋙ sheafPullback b ≅
      classTransform (pullbackClass (prod.map (𝟙 W) b) c.val) R' ⋙
        tensorClass (pullbackClass (prod.lift (toPoint S ≫ w) b) c⁻¹.val)) := by
  obtain ⟨i⟩ := nonempty_classTransform_comp_iso hW c.val b A A'
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso b
    (pullbackClass (prod.lift (toPoint D ≫ w) (𝟙 D)) c⁻¹.val)
  have hb : b ≫ prod.lift (toPoint D ≫ w) (𝟙 D) = prod.lift (toPoint S ≫ w) b := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← Category.assoc]
      exact congrArg (· ≫ w) (toPoint_ext _ _)
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.comp_id]
  rw [pullbackClass_pullbackClass, hb] at κ
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ κ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _⟩

/-- **At a point of `D` where the class is trivial** the normalised transform is global sections. -/
theorem nonempty_normalisedTransform_comp_point_iso (w : point k ⟶ W) {q : point k ⟶ D}
    (h : pullbackClass (prod.lift (𝟙 W) (toPoint W ≫ q)) c.val = 1)
    {Γ : qcohHo.obj (op W) ⥤ qcohHo.obj (op (point k))} (AΓ : sheafPullback (toPoint W) ⊣ Γ) :
    Nonempty (normalisedTransform c R w ⋙ sheafPullback q ≅ Γ) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd
    (isCoCartesianFamily_moduleFamilyProj k) hW (point k)
  let A' : sheafPullback (prod.snd W (point k)) ⊣ (hoFunctor.map G.hom).toFunctor :=
    adj.homotopyCategoryAdjunction
  obtain ⟨i⟩ := nonempty_normalisedTransform_comp_iso hW c A w q A'
  obtain ⟨g⟩ := nonempty_sections_comp_iso hW A' AΓ
  obtain ⟨o⟩ := nonempty_tensorClass_one_iso (Y := prod W (point k))
  obtain ⟨o'⟩ := nonempty_tensorClass_one_iso (Y := point k)
  let l := prod.lift (𝟙 W) (toPoint W ≫ q)
  have h₁ : prod.map (𝟙 W) q = prod.fst W (point k) ≫ l := by
    refine prod.hom_ext ?_ ?_
    · rw [prod.map_fst, Category.assoc, prod.lift_fst]
    · rw [prod.map_snd, Category.assoc, prod.lift_snd, ← Category.assoc]
      exact congrArg (· ≫ q) (toPoint_ext _ _)
  have h₂ : prod.lift (toPoint (point k) ≫ w) q = w ≫ l := by
    refine prod.hom_ext ?_ ?_
    · rw [prod.lift_fst, Category.assoc, prod.lift_fst, Category.comp_id]
      exact (congrArg (· ≫ w) (toPoint_ext _ (𝟙 _))).trans (Category.id_comp _)
    · rw [prod.lift_snd, Category.assoc, prod.lift_snd, ← Category.assoc]
      exact ((congrArg (· ≫ q) (toPoint_ext _ (𝟙 _))).trans (Category.id_comp _)).symm
  have h₃ : pullbackClass l c⁻¹.val = 1 :=
    congrArg (fun v => v⁻¹.val) (show Units.map (pullbackClass l) c = 1 from Units.ext h)
  rw [h₁, h₂, ← pullbackClass_pullbackClass, ← pullbackClass_pullbackClass, h, h₃, map_one,
    map_one] at i
  exact ⟨i ≪≫ Functor.isoWhiskerLeft _ o' ≪≫ Functor.rightUnitor _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight o _ ≪≫ Functor.leftUnitor _) ≪≫ g.symm ≪≫
      Functor.isoWhiskerLeft Γ (eqToIso ((congrArg sheafPullback
        (toPoint_ext (toPoint (point k)) (𝟙 _))).trans (sheafPullback_id _))) ≪≫
        Functor.rightUnitor _⟩

end SatakeTheory.Tori

end
