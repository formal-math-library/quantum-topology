import Canon.AlgebraicGeometry.Surface.Enriques
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace NT.Witnesses.AlgebraicGeometry.Surface.Enriques

open _root_.AlgebraicGeometry

/-- The codiagonal `Y ⨿ Y ⟶ Y` is étale. -/
theorem etale_codiag (Y : Scheme.{u}) : Etale (coprod.desc (𝟙 Y) (𝟙 Y)) := by
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale.{u}) (coprodOpenCover.{_, 0} Y Y)]
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;>
    simp [coprodOpenCover, coprod.inl_desc, coprod.inr_desc] <;> infer_instance

section Extensive

variable {C : Type*} [Category* C] [FinitaryExtensive C] [HasPullbacks C]

/-- A binary cofan whose `coprod.desc` is an isomorphism is a colimit. -/
noncomputable def isColimitOfIsIso {Y Q : C} (a b : Y ⟶ Q)
    [IsIso (coprod.desc a b)] : IsColimit (BinaryCofan.mk a b) :=
  haveI : IsIso ((colimit.isColimit (pair Y Y)).desc (BinaryCofan.mk a b)) :=
    inferInstanceAs (IsIso (coprod.desc a b))
  IsColimit.ofPointIso (colimit.isColimit (pair Y Y))

/-- The action map of an involution `s` of `Q` over `Y` is an isomorphism as soon as
`j ⊔ (j ≫ s) : Y ⨿ Y ⟶ Q` is an isomorphism carrying `q` to the codiagonal, in any finitary
extensive category. -/
theorem isIso_action_of_isIso {Y Q : C} (j : Y ⟶ Q) (s : Q ⟶ Q) (q : Q ⟶ Y)
    (hss : s ≫ s = 𝟙 Q) [IsIso (coprod.desc j (j ≫ s))]
    (hq : coprod.desc j (j ≫ s) ≫ q = coprod.desc (𝟙 Y) (𝟙 Y)) (hsq : s ≫ q = q) :
    IsIso (coprod.desc (pullback.lift (𝟙 Q) (𝟙 Q) rfl)
      (pullback.lift (𝟙 Q) s (by rw [Category.id_comp, hsq]))) := by
  have hjq : j ≫ q = 𝟙 Y := by
    simpa only [coprod.inl_desc_assoc, coprod.inl_desc] using coprod.inl ≫= hq
  have hjsq : j ≫ s ≫ q = 𝟙 Y := by
    simpa only [coprod.inr_desc_assoc, coprod.inr_desc, Category.assoc] using coprod.inr ≫= hq
  have hss' : ∀ {Z : C} (g : Q ⟶ Z), s ≫ s ≫ g = g := fun g => by
    rw [← Category.assoc, hss, Category.id_comp]
  have hjq' : ∀ {Z : C} (g : Y ⟶ Z), j ≫ q ≫ g = g := fun g => by
    rw [← Category.assoc, hjq, Category.id_comp]
  have hjsq' : ∀ {Z : C} (g : Y ⟶ Z), j ≫ s ≫ q ≫ g = g := fun g => by
    rw [← Category.assoc, ← Category.assoc, Category.assoc j, hjsq, Category.id_comp]
  have hsq' : ∀ {Z : C} (g : Y ⟶ Z), s ≫ q ≫ g = q ≫ g := fun g => by
    rw [← Category.assoc, hsq]
  have hjss : j ≫ s ≫ s = j := by rw [hss, Category.comp_id]
  let e := coprod.desc j (j ≫ s)
  let k₀ : Q ⟶ pullback q q := pullback.lift (q ≫ j) (𝟙 Q) (by
    rw [Category.assoc, hjq, Category.comp_id, Category.id_comp])
  let k₁ : Q ⟶ pullback q q := pullback.lift (q ≫ j ≫ s) (𝟙 Q) (by
    rw [Category.assoc, Category.assoc, hjsq, Category.comp_id, Category.id_comp])
  have hc : IsColimit (BinaryCofan.mk j (j ≫ s)) := isColimitOfIsIso j (j ≫ s)
  have hsnd : IsPullback (pullback.snd q q) (pullback.fst q q) q q :=
    (IsPullback.of_hasPullback q q).flip
  have hk : Nonempty (IsColimit (BinaryCofan.mk k₀ k₁)) := by
    refine ((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.van_kampen' _ hc)
      (BinaryCofan.mk k₀ k₁) q q (pullback.fst q q)
      (pullback.lift_fst _ _ _).symm (pullback.lift_fst _ _ _).symm).mpr
      ⟨?_, ?_⟩
    · refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) hsnd
      have h1 : k₀ ≫ pullback.snd q q = 𝟙 Q := pullback.lift_snd _ _ _
      show IsPullback (k₀ ≫ pullback.snd q q) q q (j ≫ q)
      rw [h1, hjq]
      exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
    · refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) hsnd
      have h1 : k₁ ≫ pullback.snd q q = 𝟙 Q := pullback.lift_snd _ _ _
      show IsPullback (k₁ ≫ pullback.snd q q) q q ((j ≫ s) ≫ q)
      rw [h1, Category.assoc, hjsq]
      exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have : IsIso (coprod.desc k₀ k₁) :=
    (colimit.isColimit (pair Q Q)).nonempty_isColimit_iff_isIso_desc.mp hk
  let ρ : (Y ⨿ Y) ⨿ (Y ⨿ Y) ⟶ (Y ⨿ Y) ⨿ (Y ⨿ Y) :=
    coprod.desc (coprod.desc (coprod.inl ≫ coprod.inl) (coprod.inr ≫ coprod.inr))
      (coprod.desc (coprod.inr ≫ coprod.inl) (coprod.inl ≫ coprod.inr))
  let ρ' : (Y ⨿ Y) ⨿ (Y ⨿ Y) ⟶ (Y ⨿ Y) ⨿ (Y ⨿ Y) :=
    coprod.desc (coprod.desc (coprod.inl ≫ coprod.inl) (coprod.inl ≫ coprod.inr))
      (coprod.desc (coprod.inr ≫ coprod.inr) (coprod.inr ≫ coprod.inl))
  have : IsIso ρ := ⟨ρ', by
    constructor <;> apply coprod.hom_ext <;> apply coprod.hom_ext <;>
      simp only [ρ, ρ', coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc,
        coprod.inr_desc_assoc, Category.assoc, Category.comp_id]⟩
  have : IsIso e := inferInstanceAs (IsIso (coprod.desc j (j ≫ s)))
  have hφ : coprod.map e e ≫ coprod.desc (pullback.lift (𝟙 Q) (𝟙 Q) rfl)
      (pullback.lift (𝟙 Q) s (by rw [Category.id_comp, hsq])) =
      ρ ≫ coprod.map e e ≫ coprod.desc k₀ k₁ := by
    apply coprod.hom_ext <;> apply coprod.hom_ext <;> apply pullback.hom_ext <;>
      simp only [e, ρ, k₀, k₁, coprod.inl_desc, coprod.inr_desc,
        coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map_assoc, coprod.inr_map_assoc,
        pullback.lift_fst, pullback.lift_snd, Category.assoc, Category.comp_id, hjss, hjq', hsq']
  have : IsIso (coprod.map e e ≫ coprod.desc (pullback.lift (𝟙 Q) (𝟙 Q) rfl)
      (pullback.lift (𝟙 Q) s (by rw [Category.id_comp, hsq]))) := by
    rw [hφ]; infer_instance
  exact IsIso.of_isIso_comp_left (coprod.map e e) _

end Extensive

/-- Recognition of `ℤ/2`-torsors: an involution `s` of `Q` and maps `j : Y ⟶ Q`, `q : Q ⟶ Y`
with `j ⊔ (j ≫ s) : Y ⨿ Y ⟶ Q` an isomorphism carrying `q` to the codiagonal. -/
theorem isZModTwoTorsor_of_isIso {Y Q : Scheme.{u}} (j : Y ⟶ Q) (s : Q ⟶ Q) (q : Q ⟶ Y)
    (hss : s ≫ s = 𝟙 Q) [IsIso (coprod.desc j (j ≫ s))]
    (hq : coprod.desc j (j ≫ s) ≫ q = coprod.desc (𝟙 Y) (𝟙 Y)) :
    q.IsZModTwoTorsor s := by
  have hjq : j ≫ q = 𝟙 Y := by
    have := coprod.inl ≫= hq
    rwa [coprod.inl_desc_assoc, coprod.inl_desc] at this
  have hjsq : j ≫ s ≫ q = 𝟙 Y := by
    have := coprod.inr ≫= hq
    rwa [coprod.inr_desc_assoc, coprod.inr_desc, Category.assoc] at this
  have hsq : s ≫ q = q := by
    rw [← cancel_epi (coprod.desc j (j ≫ s))]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, hjq, hjsq]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, Category.assoc, Category.assoc,
        ← Category.assoc s, hss, Category.id_comp, hjq, hjsq]
  refine ⟨hsq, hss, ?_, ?_, isIso_action_of_isIso j s q hss hq hsq⟩
  · have hq' : q = inv (coprod.desc j (j ≫ s)) ≫ coprod.desc (𝟙 Y) (𝟙 Y) := by
      rw [← hq, IsIso.inv_hom_id_assoc]
    have := etale_codiag Y
    rw [hq']
    infer_instance
  · have : Surjective (j ≫ q) := by rw [hjq]; infer_instance
    exact Surjective.of_comp j q

/-- The trivial `ℤ/2`-torsor over `Y`: the codiagonal `Y ⨿ Y ⟶ Y` with the swap of the two
sheets. -/
theorem isZModTwoTorsor_trivial (Y : Scheme.{u}) :
    Scheme.Hom.IsZModTwoTorsor (coprod.desc (𝟙 Y) (𝟙 Y)) (coprod.desc coprod.inr coprod.inl) := by
  have he : coprod.desc coprod.inl (coprod.inl ≫ coprod.desc coprod.inr coprod.inl) =
      𝟙 (Y ⨿ Y) := by
    apply coprod.hom_ext <;>
      simp only [coprod.inl_desc, coprod.inr_desc, Category.comp_id]
  have : IsIso (coprod.desc (coprod.inl : Y ⟶ Y ⨿ Y)
      (coprod.inl ≫ coprod.desc coprod.inr coprod.inl)) := by
    rw [he]; infer_instance
  refine isZModTwoTorsor_of_isIso coprod.inl _ _ ?_ (by rw [he, Category.id_comp])
  apply coprod.hom_ext <;>
    simp only [coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc,
      Category.comp_id]

section Pushout

variable {X B : Scheme.{u}} (f : X ⟶ B) (E : Over B) [GrpObj E] (t : 𝟙_ (Over B) ⟶ E)

/-- Translation by the section `t` of the group scheme `E`, on the total space of `E`. -/
noncomputable abbrev translate : E.left ⟶ E.left := (lift (toUnit E ≫ t) (𝟙 E) ≫ μ).left

/-- The first sheet `X ×_B E ⟶ (X ⨿ X) ×_B E`, `(x, e) ↦ (inl x, e)`. -/
noncomputable abbrev sheet :
    pullback f E.hom ⟶ pullback (coprod.desc (𝟙 X) (𝟙 X) ≫ f) E.hom :=
  pullback.map _ _ _ _ coprod.inl (𝟙 _) (𝟙 B)
    (by rw [Category.comp_id, coprod.inl_desc_assoc, Category.id_comp])
    (by rw [Category.comp_id, Category.id_comp])

/-- The involution `σ × (t · -)` of `(X ⨿ X) ×_B E`, as in `IsZModTwoTorsor.Pushout`. -/
noncomputable abbrev involution :
    pullback (coprod.desc (𝟙 X) (𝟙 X) ≫ f) E.hom ⟶
      pullback (coprod.desc (𝟙 X) (𝟙 X) ≫ f) E.hom :=
  pullback.map _ _ _ _ (coprod.desc coprod.inr coprod.inl) (translate E t) (𝟙 B)
    (by rw [Category.comp_id, ← Category.assoc, (isZModTwoTorsor_trivial X).comp_eq])
    (by rw [Category.comp_id, Over.w])

variable {E t}

/-- Translation by a `2`-torsion section `t` (`t * t = 1` in the group `𝟙_ ⟶ E`) is an
involution. -/
theorem translate_involutive (h : t * t = 1) : translate E t ≫ translate E t = 𝟙 E.left := by
  have key : (lift (toUnit E ≫ t) (𝟙 E) ≫ μ) ≫ (lift (toUnit E ≫ t) (𝟙 E) ≫ μ) = 𝟙 E := by
    rw [← Hom.mul_def, MonObj.comp_mul, ← Category.assoc, comp_toUnit, Category.comp_id,
      ← _root_.mul_assoc, ← MonObj.comp_mul, h, MonObj.comp_one, _root_.one_mul]
  have := congrArg (fun g => g.left) key
  simpa only [Over.comp_left, Over.id_left] using this

theorem involution_involutive (ht : translate E t ≫ translate E t = 𝟙 E.left) :
    involution f E t ≫ involution f E t = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
      (isZModTwoTorsor_trivial X).involutive, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc, ht,
      Category.comp_id, Category.id_comp]

/-- The two sheets `X ×_B E ⨿ X ×_B E ⟶ (X ⨿ X) ×_B E`, `(x, e) ↦ (inl x, e)` and
`(x, e) ↦ (inr x, t · e)`, form an isomorphism: pullbacks of schemes distribute over `⨿`. -/
theorem isIso_sheets (ht : translate E t ≫ translate E t = 𝟙 E.left) :
    IsIso (coprod.desc (sheet f E) (sheet f E ≫ involution f E t)) := by
  have hτ : IsIso (translate E t) := ⟨translate E t, ht, ht⟩
  have hfst : IsPullback (pullback.snd _ _) (pullback.fst _ _) E.hom
      (coprod.desc (𝟙 X) (𝟙 X) ≫ f) :=
    (IsPullback.of_hasPullback (coprod.desc (𝟙 X) (𝟙 X) ≫ f) E.hom).flip
  have hk : Nonempty (IsColimit (BinaryCofan.mk (sheet f E) (sheet f E ≫ involution f E t))) := by
    refine ((BinaryCofan.isVanKampen_iff _).mp
      (FinitaryExtensive.van_kampen' _ (coprodIsCoprod X X))
      (BinaryCofan.mk (sheet f E) (sheet f E ≫ involution f E t)) (pullback.fst f E.hom)
      (pullback.fst f E.hom) (pullback.fst _ _) ?_ ?_).mpr ⟨?_, ?_⟩
    · exact (pullback.lift_fst _ _ _).symm
    · show _ = (sheet f E ≫ involution f E t) ≫ pullback.fst _ _
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        coprod.inl_desc]
      rfl
    · refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) hfst
      show IsPullback (sheet f E ≫ pullback.snd _ _) (pullback.fst f E.hom) E.hom
        (coprod.inl ≫ coprod.desc (𝟙 X) (𝟙 X) ≫ f)
      rw [pullback.lift_snd, Category.comp_id, coprod.inl_desc_assoc, Category.id_comp]
      exact (IsPullback.of_hasPullback f E.hom).flip
    · refine IsPullback.of_right ?_ ?_ hfst
      · show IsPullback ((sheet f E ≫ involution f E t) ≫ pullback.snd _ _)
          (pullback.fst f E.hom) E.hom (coprod.inr ≫ coprod.desc (𝟙 X) (𝟙 X) ≫ f)
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id,
          coprod.inr_desc_assoc, Category.id_comp]
        have hsq : IsPullback (translate E t) E.hom E.hom (𝟙 B) :=
          IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Over.w]⟩
        simpa only [Category.comp_id] using
          (IsPullback.of_hasPullback f E.hom).flip.paste_horiz hsq
      · show (sheet f E ≫ involution f E t) ≫ pullback.fst _ _ = _
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          coprod.inl_desc]
        rfl
  exact (colimit.isColimit (pair _ _)).nonempty_isColimit_iff_isIso_desc.mp hk

/-- The pushout of the trivial torsor `X ⨿ X ⟶ X` along `η : ℤ/2 ⟶ E`, `η(1) = t` with
`t · t = 1`: `D = X ×_B E`, the quotient map being the inverse of the two sheets followed by the
codiagonal. -/
noncomputable def pushoutTrivial (ht : translate E t ≫ translate E t = 𝟙 E.left) :
    (isZModTwoTorsor_trivial X).Pushout f E t :=
  haveI := isIso_sheets f ht
  { D := pullback f E.hom
    p := pullback.fst f E.hom
    q := inv (coprod.desc (sheet f E) (sheet f E ≫ involution f E t)) ≫
      coprod.desc (𝟙 _) (𝟙 _)
    q_comp_p := by
      rw [← cancel_epi (coprod.desc (sheet f E) (sheet f E ≫ involution f E t)),
        Category.assoc, IsIso.hom_inv_id_assoc]
      apply coprod.hom_ext <;>
        simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp,
          Category.assoc, pullback.lift_fst_assoc, coprod.inl_desc, coprod.inr_desc,
          Category.comp_id]
    isZModTwoTorsor := isZModTwoTorsor_of_isIso (sheet f E) (involution f E t) _
      (involution_involutive f ht) (IsIso.hom_inv_id_assoc _ _) }

end Pushout

/-- An example of `IsZModTwoTorsor`: the split double cover `Spec ℚ ⨿ Spec ℚ ⟶ Spec ℚ`, the
codiagonal, with the involution exchanging the two points. It is the trivial `ℤ/2`-torsor
over `Spec ℚ`, the smallest standard example of the notion; the source's example is the K3
double cover of a singular Enriques surface. -/
theorem isZModTwoTorsor_spec_rat :
    Scheme.Hom.IsZModTwoTorsor (coprod.desc (𝟙 (Spec (.of ℚ))) (𝟙 (Spec (.of ℚ))))
      (coprod.desc coprod.inr coprod.inl) :=
  isZModTwoTorsor_trivial _

/-- `μ₂ = Spec ℚ[ℤˣ]` over `Spec ℚ`: the Cartier dual of `ℤ/2`, a group scheme through the Hopf
algebra structure of the group algebra. -/
noncomputable abbrev muTwo : Over (Spec (.of ℚ)) :=
  (Spec (.of (MonoidAlgebra ℚ ℤˣ))).asOver (Spec (.of ℚ))

/-- The sign character `ℤˣ → ℚ`, `±1 ↦ ±1`. -/
noncomputable def sgn : ℤˣ →* ℚ :=
  (Units.coeHom ℚ).comp (Units.map (Int.castRingHom ℚ).toMonoidHom)

theorem sgn_mul_self : sgn * sgn = 1 := by
  ext u
  rw [MonoidHom.mul_apply, MonoidHom.one_apply, ← map_mul, Int.units_mul_self, map_one]

/-- The unit of `Over (Spec ℚ)` maps to `Spec ℚ` over itself by the identity. -/
noncomputable def pointRat :
    𝟙_ (Over (Spec (.of ℚ))) ⟶ (Spec (.of ℚ)).asOver (Spec (.of ℚ)) :=
  Over.homMk (𝟙 (Spec (.of ℚ))) (by
    show 𝟙 (Spec (.of ℚ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) = 𝟙 _
    rw [Category.id_comp]
    show Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) = 𝟙 _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id])

/-- The section `-1 ∈ μ₂(ℚ)`: the point of `Spec ℚ[ℤˣ]` given by the sign character. -/
noncomputable def minusOne : 𝟙_ (Over (Spec (.of ℚ))) ⟶ muTwo :=
  pointRat ≫ Spec.mapMulEquiv (MonoidAlgebra.liftMulEquiv ℚ ℚ ℤˣ sgn)

/-- `(-1)² = 1` in `μ₂(ℚ)`. -/
theorem minusOne_mul_self : minusOne * minusOne = 1 := by
  rw [minusOne, ← MonObj.comp_mul, ← map_mul, ← map_mul, sgn_mul_self, map_one, map_one,
    MonObj.comp_one]

/-- The pushout `P ×^{ℤ/2} μ₂` of the split double cover `P = Spec ℚ ⨿ Spec ℚ ⟶ Spec ℚ` along
`ℤ/2 ⟶ μ₂`, `1 ↦ -1`, over `B = X = Spec ℚ`: the scheme `D = Spec ℚ ×_{Spec ℚ} μ₂` with
quotient map `(P ×_ℚ μ₂) ⟶ D` equal to `(x, e) ↦ (x, e)` on the first sheet and
`(x, e) ↦ (x, -e)` on the second. The source's `D` is the case of the K3 double cover of a
singular Enriques surface and `μ₂` inside an ordinary elliptic curve, `t = -1`. -/
noncomputable def pushoutMuTwo :
    (isZModTwoTorsor_spec_rat).Pushout (𝟙 (Spec (.of ℚ))) muTwo minusOne :=
  pushoutTrivial (𝟙 _) (translate_involutive minusOne_mul_self)

end NT.Witnesses.AlgebraicGeometry.Surface.Enriques
