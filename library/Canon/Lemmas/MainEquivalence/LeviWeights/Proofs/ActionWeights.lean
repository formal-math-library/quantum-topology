import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.MainEquivalence.LeviWeights.ContractedMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalParts
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationExtends

/-!
# Weights of sheaves under an action

Let `a : B × M ⟶ M` be a map, where `B` has characters `χ`, such as the twist of local systems by
torsors of the multiplicative group.  A sheaf on `M` has the weight `d` if its inverse image along
`a` is its product with the character `d`.

Let `M` be a quotient `p` and a subspace `s` of `L`, and let `L` contract onto `M` with parameters
in `D`, compatibly with `a`.  If negative characters have no sections on `D`, there are no maps from
the inverse image along `p` of a sheaf with a weight to those of smaller weight.  If functions on
`D` are constant, maps between those of equal weight are determined by their restrictions to `M`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasActionWeight a χ d E`: the sheaf `E` has the weight `d`.
* `SatakeTheory.MainEquivalence.eq_zero_of_weight_lt`: maps do not raise weights.
* `SatakeTheory.MainEquivalence.eq_zero_of_weight_eq`: maps between sheaves of equal weight.
-/

noncomputable section

universe u

open CategoryTheory Limits Triangulated DerivedGeometry DerivedGeometry.Prestack InfinityCat
  SatakeTheory.Tori SatakeTheory.CoarseFunctor LanglandsStatement.RankOne

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B D L M : Prestack k}

/-- The sheaf `E` has the weight `d` if its pullback along the map `a` is its product with the
character `d`. -/
def HasActionWeight (a : prod B M ⟶ M) (χ : Multiplicative ℤ →* SheafClasses B) (d : ℤ)
    (E : StableHomotopy (isStableCategory_qcoh M)) : Prop :=
  Nonempty ((inverseImage a).obj E ≅
    (tensorClass (pullbackClass (prod.fst B M) (χ (.ofAdd d)))).obj
      ((inverseImage (prod.snd B M)).obj E))

variable {a : prod B M ⟶ M} {χ : Multiplicative ℤ →* SheafClasses B} {d w : ℤ}
  {E : StableHomotopy (isStableCategory_qcoh M)}

/-- Pullbacks of sheaves with weights. -/
theorem HasActionWeight.nonempty_iso (hE : HasActionWeight a χ d E) {δ : D ⟶ B} {p : L ⟶ M}
    {h : prod D L ⟶ L} (hp : AreNaturallyEquivalentOver M.proj (Hom.points (h ≫ p))
      (Hom.points (prod.map δ p ≫ a))) :
    Nonempty ((inverseImage h).obj ((inverseImage p).obj E) ≅
      (tensorClass (pullbackClass (prod.fst D L ≫ δ) (χ (.ofAdd d)))).obj
        ((inverseImage (prod.snd D L)).obj ((inverseImage p).obj E))) := by
  obtain ⟨e⟩ := hE
  obtain ⟨i⟩ := nonempty_inverseImage_iso hp
  obtain ⟨c⟩ := nonempty_tensorClass_comp_sheafPullback_iso (prod.map δ p)
    (pullbackClass (prod.fst B M) (χ (.ofAdd d)))
  rw [pullbackClass_pullbackClass, Prestack.prod.map_fst] at c
  have h₁ : inverseImage p ⋙ inverseImage h = inverseImage (h ≫ p) := (sheafPullback_comp h p).symm
  have h₂ : inverseImage (prod.map δ p ≫ a) = inverseImage a ⋙ inverseImage (prod.map δ p) :=
    sheafPullback_comp _ _
  have h₃ : inverseImage (prod.snd B M) ⋙ inverseImage (prod.map δ p) =
      inverseImage p ⋙ inverseImage (prod.snd D L) :=
    (sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback (Prestack.prod.map_snd δ p)).trans
      (sheafPullback_comp _ _))
  have e₁ : (inverseImage h).obj ((inverseImage p).obj E) ≅
      (inverseImage (prod.map δ p)).obj ((inverseImage a).obj E) :=
    (eqToIso h₁ ≪≫ i ≪≫ eqToIso h₂).app E
  have e₂ := (inverseImage (prod.map δ p)).mapIso e
  have e₃ := c.app ((inverseImage (prod.snd B M)).obj E)
  have e₄ := (tensorClass (pullbackClass (prod.fst D L ≫ δ) (χ (.ofAdd d)))).mapIso
    ((eqToIso h₃).app E)
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄⟩

/-- Products with a class with a weight. -/
theorem HasActionWeight.tensorClass_obj (hE : HasActionWeight a χ d E) {v : SheafClasses M}
    (hv : pullbackClass a v =
      pullbackClass (prod.fst B M) (χ (.ofAdd w)) * pullbackClass (prod.snd B M) v) :
    HasActionWeight a χ (d + w) ((tensorClass v).obj E) := by
  obtain ⟨e⟩ := hE
  obtain ⟨c₁⟩ := nonempty_tensorClass_comp_sheafPullback_iso a v
  obtain ⟨c₂⟩ := nonempty_tensorClass_comp_sheafPullback_iso (prod.snd B M) v
  obtain ⟨m₁⟩ := nonempty_tensorClass_mul_iso (pullbackClass (prod.fst B M) (χ (.ofAdd d)))
    (pullbackClass a v)
  obtain ⟨m₂⟩ := nonempty_tensorClass_mul_iso (pullbackClass (prod.snd B M) v)
    (pullbackClass (prod.fst B M) (χ (.ofAdd (d + w))))
  have h : pullbackClass (prod.fst B M) (χ (.ofAdd d)) * pullbackClass a v =
      pullbackClass (prod.snd B M) v * pullbackClass (prod.fst B M) (χ (.ofAdd (d + w))) := by
    rw [hv, ofAdd_add, map_mul, map_mul, ← mul_assoc, mul_comm]
  rw [h] at m₁
  have e₁ := c₁.app E
  have e₂ := (tensorClass (pullbackClass a v)).mapIso e
  have e₃ := (m₁ ≪≫ m₂.symm).app ((inverseImage (prod.snd B M)).obj E)
  have e₄ := (tensorClass (pullbackClass (prod.fst B M) (χ (.ofAdd (d + w))))).mapIso
    (c₂.symm.app E)
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄⟩

/-- Inverse images commute with products with classes. -/
theorem nonempty_comp_tensorClass_comp_iso {W Y Z : Prestack k} (f : Y ⟶ Z) (e : W ⟶ Y)
    (c : SheafClasses Y) : Nonempty ((inverseImage f ⋙ tensorClass c) ⋙ inverseImage e ≅
      inverseImage (e ≫ f) ⋙ tensorClass (pullbackClass e c)) := by
  obtain ⟨i⟩ := nonempty_tensorClass_comp_sheafPullback_iso e c
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (sheafPullback f) i ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (sheafPullback_comp e f).symm) _⟩

/-- Inverse images multiplied by a class are exact and preserve coproducts. -/
theorem exists_isTriangulated_comp_tensorClass {Y Z : Prestack k} (f : Y ⟶ Z) (c : SheafClasses Y) :
    ∃ (F : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh Y))
      (_ : F.CommShift ℤ), F = inverseImage f ⋙ tensorClass c ∧ F.IsTriangulated ∧
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F := by
  obtain ⟨U, hU, hc⟩ := exists_tensorClass_eq_map c
  have h := InfinityCat.PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field f) hU
  obtain ⟨i, hi⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_qcoh Y) h
  refine ⟨_, i, ?_, hi, FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (isCocomplete_qcoh _) h⟩
  rw [hc]
  exact StableHomotopy.map_comp (hD := isStableCategory_qcoh Y) _ _

/-- The pullback along a map `h : D × L ⟶ L`, multiplied by the character `-d`. -/
theorem exists_twistedPullback {one : point k ⟶ D} {δ : D ⟶ B} {p : L ⟶ M} {h : prod D L ⟶ L}
    (h₁ : AreNaturallyEquivalentOver L.proj
      (Hom.points (prod.lift (toPoint L ≫ one) (𝟙 L) ≫ h)) (Hom.points (𝟙 L)))
    (hp : AreNaturallyEquivalentOver M.proj (Hom.points (h ≫ p))
      (Hom.points (prod.map δ p ≫ a))) (d : ℤ) :
    ∃ (F : StableHomotopy (isStableCategory_qcoh L) ⥤
        StableHomotopy (isStableCategory_qcoh (prod D L))) (_ : F.CommShift ℤ),
      F.Faithful ∧ F.IsTriangulated ∧ (∀ J : Type u, PreservesColimitsOfShape (Discrete J) F) ∧
        (∀ w E, HasActionWeight a χ w E → Nonempty (F.obj ((inverseImage p).obj E) ≅
          (tensorClass (pullbackClass (prod.fst D L ≫ δ) (χ (.ofAdd (w - d))))).obj
            ((inverseImage (prod.snd D L)).obj ((inverseImage p).obj E)))) ∧
        ∀ e : L ⟶ prod D L, ∃ c : SheafClasses L,
          Nonempty (F ⋙ inverseImage e ≅ inverseImage (e ≫ h) ⋙ tensorClass c) := by
  let x := pullbackClass (prod.fst D L ≫ δ) (χ (.ofAdd (-d)))
  obtain ⟨F, i, hF, hF₁, hF₂⟩ := exists_isTriangulated_comp_tensorClass h x
  refine ⟨F, i, ?_, hF₁, hF₂, fun w E hE => ?_, fun e => ⟨pullbackClass e x, ?_⟩⟩
  · let e := prod.lift (toPoint L ≫ one) (𝟙 L)
    obtain ⟨j⟩ := nonempty_comp_tensorClass_comp_iso h e x
    obtain ⟨m⟩ := nonempty_inverseImage_iso h₁
    have ht : (tensorClass (pullbackClass e x)).IsEquivalence := isEquivalence_tensorClass
      (Units.map (pullbackClass e) (Units.map (pullbackClass (prod.fst D L ≫ δ))
        (χ.toHomUnits (.ofAdd (-d)))))
    have hm : (inverseImage (e ≫ h)).Faithful := Functor.Faithful.of_iso
      (F := 𝟭 (StableHomotopy (isStableCategory_qcoh L))) (m ≪≫ eqToIso (sheafPullback_id L)).symm
    rw [← hF] at j
    have hj : (inverseImage (e ≫ h) ⋙ tensorClass (pullbackClass e x)).Faithful :=
      @Functor.Faithful.comp _ _ _ _ _ _ _ _ hm ht.faithful
    exact @Functor.Faithful.of_comp_iso _ _ _ _ _ _ _ _ _ hj j
  · obtain ⟨j⟩ := hE.nonempty_iso hp
    obtain ⟨m⟩ := nonempty_tensorClass_mul_iso (pullbackClass (prod.fst D L ≫ δ) (χ (.ofAdd w))) x
    rw [← map_mul, ← map_mul, ← ofAdd_add, ← sub_eq_add_neg] at m
    have e₁ := (tensorClass x).mapIso j
    have e₂ := m.app ((inverseImage (prod.snd D L)).obj ((inverseImage p).obj E))
    rw [hF]
    exact ⟨e₁ ≪≫ e₂⟩
  · rw [hF]
    exact nonempty_comp_tensorClass_comp_iso h e x

variable {one zero : point k ⟶ D} {δ : D ⟶ B} {p : L ⟶ M} {s : M ⟶ L} {h : prod D L ⟶ L}
  (h₁ : AreNaturallyEquivalentOver L.proj
    (Hom.points (prod.lift (toPoint L ≫ one) (𝟙 L) ≫ h)) (Hom.points (𝟙 L)))
  (hp : AreNaturallyEquivalentOver M.proj (Hom.points (h ≫ p)) (Hom.points (prod.map δ p ≫ a)))

include h₁ hp

/-- **Maps do not raise weights.** -/
theorem eq_zero_of_weight_lt {R} (adj : inverseImage (prod.snd D L) ⊣ R)
    (hR₀ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R)
    (hR : ∀ m : ℤ, m < 0 → ∀ N, IsZero (R.obj
      ((tensorClass (pullbackClass (prod.fst D L ≫ δ) (χ (.ofAdd m)))).obj
        ((inverseImage (prod.snd D L)).obj N))))
    {J : Type u} {E' : J → StableHomotopy (isStableCategory_qcoh M)} {w : J → ℤ}
    (hE' : ∀ j, w j < d ∧ HasActionWeight a χ (w j) (E' j)) (hE : HasActionWeight a χ d E) {N}
    (hN : localizing (fun j => (inverseImage p).obj (E' j)) N) {n : ℤ}
    (f : ((inverseImage p).obj E)⟦n⟧ ⟶ N) : f = 0 := by
  obtain ⟨F, _, _, _, _, hF, -⟩ := exists_twistedPullback (χ := χ) h₁ hp d
  obtain ⟨i⟩ := hF d E hE
  rw [sub_self, ofAdd_zero, map_one, map_one] at i
  obtain ⟨t⟩ := nonempty_tensorClass_one_iso (Y := prod D L)
  have i' := t.app ((inverseImage (prod.snd D L)).obj ((inverseImage p).obj E))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field (prod.snd D L))
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  refine eq_zero_of_directImage (i ≪≫ i') adj (fun j => ?_) hN f
  obtain ⟨e⟩ := hF _ _ (hE' j).2
  exact (hR _ (sub_neg_of_lt (hE' j).1) _).of_iso (R.mapIso e)

/-- **Maps between sheaves of equal weight** are determined by their restrictions. -/
theorem eq_zero_of_weight_eq (hF : (inverseImage (prod.snd D L)).Full)
    (h₀ : AreNaturallyEquivalentOver L.proj
      (Hom.points (prod.lift (toPoint L ≫ zero) (𝟙 L) ≫ h)) (Hom.points (p ≫ s)))
    {E' : StableHomotopy (isStableCategory_qcoh M)} (hE : HasActionWeight a χ d E)
    (hE' : HasActionWeight a χ d E') {n : ℤ}
    (f : ((inverseImage p).obj E)⟦n⟧ ⟶ (inverseImage p).obj E') (hf : (inverseImage s).map f = 0) :
    f = 0 := by
  obtain ⟨F, _, _, _, _, hF, hF'⟩ := exists_twistedPullback (χ := χ) h₁ hp d
  obtain ⟨i⟩ := hF d E hE
  obtain ⟨i'⟩ := hF d E' hE'
  rw [sub_self, ofAdd_zero, map_one, map_one] at i i'
  obtain ⟨t⟩ := nonempty_tensorClass_one_iso (Y := prod D L)
  have j := t.app ((inverseImage (prod.snd D L)).obj ((inverseImage p).obj E))
  have j' := t.app ((inverseImage (prod.snd D L)).obj ((inverseImage p).obj E'))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field (prod.snd D L))
  obtain ⟨c, ⟨m⟩⟩ := hF' (prod.lift (toPoint L ≫ zero) (𝟙 L))
  obtain ⟨T, _, hT, _, -⟩ := exists_isTriangulated_comp_tensorClass p c
  obtain ⟨m'⟩ := nonempty_inverseImage_iso h₀
  have hP : inverseImage (prod.snd D L) ⋙ inverseImage (prod.lift (toPoint L ≫ zero) (𝟙 L)) =
    𝟭 _ := sheafPullback_comp_eq_id (Prestack.prod.lift_snd _ _)
  have hs : inverseImage (p ≫ s) = inverseImage s ⋙ inverseImage p := sheafPullback_comp _ _
  have e : inverseImage (prod.lift (toPoint L ≫ zero) (𝟙 L) ≫ h) ⋙ tensorClass c ≅
      inverseImage s ⋙ T :=
    Functor.isoWhiskerRight (m' ≪≫ eqToIso hs) _ ≪≫ Functor.associator _ _ _ ≪≫
      eqToIso (congrArg (inverseImage s ⋙ ·) hT.symm)
  exact eq_zero_of_restriction (i ≪≫ j) (i' ≪≫ j') (eqToIso hP) (m ≪≫ e) f hf

end SatakeTheory.MainEquivalence

end
