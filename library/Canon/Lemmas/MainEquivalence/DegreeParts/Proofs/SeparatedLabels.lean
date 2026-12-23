import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.StrataDetection
import Canon.Lemmas.MainEquivalence.Local.Proofs.GysinColours
import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidStrata
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.IdentifiedLabels
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CurveAction

/-!
# Sheaves that agree at distinct points

Sheaves on the spread prestack are representations over one Hecke colour.  Transport along the
operation that separates the labels only sees them at the tuples of distinct points: a sheaf that
vanishes there has no arrows to the sheaves that vanish where points coincide, and these are the
objects extended from separate labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.nonempty_hoSpread_identifyLabels`: transport where labels coincide.
* `MainEquivalence.isZero_separateLabels_of_isZero_distinct`: sheaves without values at distinct
  points.
* `MainEquivalence.exists_separateLabels_of_distinct`: sheaves that agree at distinct points have
  one transport to separate labels.
-/

universe v u' u w

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsTheory AlgebraicGeometry
  ClassicalLanglands SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.Tori SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace MainEquivalence

section Strata

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y}

/-- **Objects extended from disjoint labels** vanish where labels agree. -/
theorem isZero_rightAdjoint_of_ne_bot (h : HasColourStrata T) {X Y U : FactorisationOperad.{w}}
    {a : Fin X.index.card} (ha : ∀ a', a' = a) {o : X ⟶ U} (ho : RestrictsTo o a ⊥ ⊥)
    {J : 𝒯 U ⥤ 𝒯 X} (adj : T o ⊣ J) {f : X ⟶ Y} {R C : Setoid (X.colour a).Label}
    (hf : RestrictsTo f a R C) (hR : R ≠ ⊥) (hRC : R ≤ (X.colour a).cluster)
    (hC : C ≤ (X.colour a).cluster) (M : 𝒯 U) : IsZero ((T f).obj (J.obj M)) := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, R i j ∧ i ≠ j := by
    by_contra hn
    push Not at hn
    exact hR (le_bot_iff.1 fun {i j} hij => hn i j hij)
  obtain ⟨Z, g, hg⟩ := exists_restrictsTo X a (pairSetoid_le.2 (hRC hij)) le_rfl
  obtain ⟨r, hr, rfl⟩ := hg.exists_factor hf (pairSetoid_le.2 hij) hC
  obtain ⟨e⟩ := h.nonempty_comp g r
  obtain ⟨L, adj', -, hL⟩ := h.exists_leftAdjoint ha (hRC hij) hne hg
  refine ((h.isExact hr).isZero ?_).of_iso (e.app _).symm
  rw [IsZero.iff_id_eq_zero]
  apply (adj'.homEquiv _ _).symm.injective
  apply (adj.homEquiv _ _).symm.injective
  exact (hL ho (fun h => hne h) _).eq_of_src _ _

end Strata

/-- An exact functor that vanishes where a localisation does only sees the values there. -/
theorem nonempty_iso_of_isZero {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [Preadditive C] [Preadditive D] [Preadditive E]
    [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated C] [Pretriangulated D]
    [Pretriangulated E] {P : C ⥤ D} {R : D ⥤ C} (adj : P ⊣ R) (hR : IsIso adj.counit)
    (hP : IsExactFunctor P) {T : C ⥤ E} (hT : IsExactFunctor T)
    (h : ∀ K, IsZero (P.obj K) → IsZero (T.obj K)) {A B : C} (e : P.obj A ≅ P.obj B) :
    Nonempty (T.obj A ≅ T.obj B) := by
  have key (A : C) : IsIso (T.map (adj.unit.app A)) := by
    obtain ⟨K, g, d, hK⟩ := distinguished_cocone_triangle (adj.unit.app A)
    obtain ⟨d₁, h₁⟩ := hP _ hK
    obtain ⟨d₂, h₂⟩ := hT _ hK
    have hi : P.map (adj.unit.app A) ≫ adj.counit.app (P.obj A) = 𝟙 _ :=
      adj.left_triangle_components A
    have : IsIso (P.map (adj.unit.app A)) := IsIso.of_isIso_fac_right hi
    exact (Triangle.isZero₃_iff_isIso₁ _ h₂).1 (h K (Triangle.isZero₃_of_isIso₁ _ h₁ this))
  have := key A
  have := key B
  exact ⟨asIso (T.map (adj.unit.app A)) ≪≫ T.mapIso (R.mapIso e) ≪≫
    (asIso (T.map (adj.unit.app B))).symm⟩

/-- Identified labels restrict a step to a diagonal. -/
theorem restrictsTo_identifyLabels {n m : ℕ} {q : Fin (n + 1) → Fin (m + 1)}
    (hq : Function.Surjective q) :
    RestrictsTo (identifyLabels.{w} q hq) (0 : Fin 1) (Setoid.ker q) ⊤ where
  toIsUnaryMap := isUnaryMap_identifyLabels q hq
  exists_label := ⟨(0 : Fin 1), rfl, fun _ => Subsingleton.elim (α := Fin 1) _ _,
    fun _ _ => Iff.rfl, fun _ _ => iff_of_true trivial trivial⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

section

variable [InnerFibration (representationFamily.proj X W)]
  (hr : IsCoCartesianFibration (representationFamily.proj X W))

/-- **Where labels coincide**, sheaves on the spread prestack are pulled back along the diagonal. -/
theorem nonempty_hoSpread_identifyLabels {n m : ℕ} {q : Fin (n + 1) → Fin (m + 1)}
    (hq : Function.Surjective q) :
    Nonempty (hoSpread X W n ⋙ sheafTransport hr (identifyLabels q hq) ≅
      StableHomotopy.map _ (isStableCategory_qcoh _) (underlyingPullback
        (spreadDiagonal X W fun i : Labels.{u} n => (⟨q i.down⟩ : Labels.{u} m))) ⋙
          hoSpread X W m) := by
  have h := carries_spreadDiagonal (X := X) (W := W) (f := identifyLabels q hq) rfl
    (φ := fun i => ⟨q i.down⟩) (fun _ => rfl) (V := 𝟙 _) (areNaturallyEquivalent_refl _)
  rw [Category.id_comp, Category.id_comp] at h
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso
    (hC := isStableCategory_qcoh (spreadPrestack X W (Labels.{u} n)))
    (hD := isStableCategory_fibreQCat (representationPoints.toOperation X W)
      (representationPoints.toAlgebras X W) (oneColour.{u} m true))
    (((carries_chosenTransport hr (identifyLabels q hq)).precomp (fromSpreadSheaves X W n)).unique
      hr h)
  exact ⟨eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ i ≪≫ eqToIso (StableHomotopy.map_comp _ _)⟩

end

/-- **Arrows from a sheaf that vanishes at distinct points** to one that vanishes where points
coincide are zero. -/
theorem subsingleton_hom_of_isZero_distinct [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {ι : Type u} [Finite ι] {K G : qcohHo.obj (op (spreadPrestack X W ι))}
    (hK : IsZero ((sheafPullback (distinctSpreadInclusion X W ι)).obj K))
    (hG : ∀ r : Setoid ι, ⊥ < r → IsZero ((sheafPullback (spreadDiagonal X W
      (Quotient.mk r : ι → Quotient r))).obj G)) : Subsingleton (K ⟶ G) := by
  have := Fintype.ofFinite ι
  have hS : ∀ r : Setoid ι, ⊥ < r → IsZero ((restrictTo (spreadProj X W ι ≫ tuplesToPower X ι)
      (cutOut_constantOn r)).obj G) := fun r hr => by
    obtain ⟨E, hE, e⟩ := exists_sheafPullback_spreadDiagonal_eq (X := X) W r
    refine IsZero.of_full_of_faithful_of_isZero E _ ?_
    exact (congrArg (fun F : _ ⥤ _ => F.obj G) e) ▸ hG r hr
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_distinct_preimage (spreadProj X W ι)
  have h₁ := @isIso_unit_of_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ adj hR hR' _ _ G
    fun K f hK => eq_zero_of_isZero_distinct X hψ hS hK f
  exact ⟨fun f g => (asIso (adj.unit.app G)).homToEquiv.injective
    ((adj.homEquiv _ _).symm.injective (hK.eq_of_src _ _))⟩

/-- A partition of labels is that of a map to fewer labels. -/
theorem exists_identified_labels {n : ℕ} {r : Setoid (Labels.{u} n)} (hr : ⊥ < r) :
    ∃ (m : ℕ) (q : Fin (n + 1) → Fin (m + 1)) (s : Labels.{u} m → Quotient r),
      Function.Surjective q ∧ ¬ Function.Injective q ∧
        (Quotient.mk r : Labels.{u} n → Quotient r) = s ∘ fun i => ⟨q i.down⟩ := by
  have := Fintype.ofFinite (Quotient r)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos_iff.2 ⟨Quotient.mk r (⟨0⟩ : Labels.{u} n)⟩).ne'
  let c : Quotient r ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  refine ⟨m, fun i => c (Quotient.mk r ⟨i⟩), fun j => c.symm j.down, fun j => ?_, fun hinj => ?_,
    funext fun i => (c.symm_apply_apply _).symm⟩
  · obtain ⟨⟨i⟩, hi⟩ := Quotient.exists_rep (c.symm j)
    exact ⟨i, (congrArg c hi).trans (c.apply_symm_apply j)⟩
  · exact hr.not_ge fun {i j} hij => congrArg ULift.up
      (hinj (congrArg c (Quotient.sound (s := r) (a := ⟨i.down⟩) (b := ⟨j.down⟩) hij)))

/-- A sheaf that vanishes where labels are identified vanishes where points coincide. -/
theorem isZero_spreadDiagonal_of_identifyLabels {n : ℕ}
    {G : qcohHo.obj (op (spreadPrestack X W (Labels.{u} n)))}
    (hG : ∀ {m : ℕ} {q : Fin (n + 1) → Fin (m + 1)}, Function.Surjective q →
      ¬ Function.Injective q → IsZero ((sheafPullback (spreadDiagonal X W
        fun i : Labels.{u} n => (⟨q i.down⟩ : Labels.{u} m))).obj G))
    {r : Setoid (Labels.{u} n)} (hr : ⊥ < r) : IsZero ((sheafPullback (spreadDiagonal X W
      (Quotient.mk r : Labels.{u} n → Quotient r))).obj G) := by
  obtain ⟨m, q, s, hq, hq', h⟩ := exists_identified_labels hr
  rw [h, spreadDiagonal_comp, sheafPullback_comp, Functor.comp_obj]
  exact isZero_sheafPullback _ (hG hq hq')

variable [IsSmoothProjectiveCurve X.hom]

/-- **A sheaf that vanishes at distinct points** has no transport to separate labels. -/
theorem isZero_separateLabels_of_isZero_distinct [InnerFibration (representationFamily.proj X W)]
    (hr : IsCoCartesianFibration (representationFamily.proj X W)) {n : ℕ}
    {K : StableHomotopy (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} n)))}
    (hK : IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _)
      (underlyingPullback (distinctSpreadInclusion X W (Labels.{u} n)))).obj K)) :
    IsZero ((sheafTransport hr (separateLabels n)).obj ((hoSpread X W n).obj K)) := by
  have h := hasColourStrata_sheafTransport (labelledRepresentations X W) hr
  have ha : ∀ a' : Fin 1, a' = 0 := fun _ => Subsingleton.elim _ _
  have ho := restrictsTo_separateLabels.{u + 1} n
  obtain ⟨J, adj, -⟩ := h.exists_rightAdjoint ha ho
  have hF (m : ℕ) : (hoSpread X W m).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_fromSpreadSheaves X W m)
  let M := (sheafTransport hr (separateLabels n)).obj ((hoSpread X W n).obj K)
  let G := (hoSpread X W n).objPreimage (J.obj M)
  let e : (hoSpread X W n).obj G ≅ J.obj M := (hoSpread X W n).objObjPreimageIso (J.obj M)
  have hG : Subsingleton (K ⟶ G) := subsingleton_hom_of_isZero_distinct hK fun r hr' =>
    isZero_spreadDiagonal_of_identifyLabels (fun {m q} hq hq' => by
      obtain ⟨i⟩ := nonempty_hoSpread_identifyLabels hr hq
      have hz := isZero_rightAdjoint_of_ne_bot h ha ho adj (restrictsTo_identifyLabels hq)
        (fun h => hq' ((Setoid.injective_iff_ker_bot _).2 h)) le_top le_top M
      exact IsZero.of_full_of_faithful_of_isZero (hoSpread X W m) _
        (hz.of_iso ((i.app G).symm ≪≫ (sheafTransport hr _).mapIso e))) hr'
  rw [IsZero.iff_id_eq_zero]
  apply (adj.homEquiv _ _).injective
  apply (Iso.homToEquiv e.symm).injective
  exact (Functor.FullyFaithful.ofFullyFaithful (hoSpread X W n)).homEquiv.symm.injective
    (Subsingleton.elim _ _)

/-- **Transport to separate labels** only sees sheaves at distinct points. -/
theorem nonempty_separateLabels_iso [InnerFibration (representationFamily.proj X W)]
    (hr : IsCoCartesianFibration (representationFamily.proj X W)) {n : ℕ}
    {A B : StableHomotopy (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} n)))}
    (e : (StableHomotopy.map _ (isStableCategory_qcoh _)
        (underlyingPullback (distinctSpreadInclusion X W (Labels.{u} n)))).obj A ≅
      (StableHomotopy.map _ (isStableCategory_qcoh _)
        (underlyingPullback (distinctSpreadInclusion X W (Labels.{u} n)))).obj B) :
    Nonempty ((sheafTransport hr (separateLabels n)).obj ((hoSpread X W n).obj A) ≅
      (sheafTransport hr (separateLabels n)).obj ((hoSpread X W n).obj B)) := by
  obtain ⟨R, adj, hR⟩ : ∃ (R : StableHomotopy (isStableCategory_qcoh (distinctSpread X W
      (Labels.{u} n))) ⥤ StableHomotopy (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} n))))
      (adj : StableHomotopy.map _ _ (underlyingPullback (distinctSpreadInclusion X W _)) ⊣ R),
      IsIso adj.counit := by
    obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_distinct_preimage
      (spreadProj X W (Labels.{u} n))
    exact ⟨_, adj, @Adjunction.counit_isIso_of_R_fully_faithful _ _ _ _ _ _ adj hR hR'⟩
  have h := hasColourStrata_sheafTransport (labelledRepresentations X W) hr
  exact nonempty_iso_of_isZero adj hR (StableHomotopy.isExactFunctor_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _))
    (T := hoSpread X W n ⋙ sheafTransport hr (separateLabels n))
    ((isExactFunctor_hoSpread n).comp (h.isExact (isUnaryMap_separateLabels.{u + 1} n)))
    (fun K => isZero_separateLabels_of_isZero_distinct hr) e

/-- **Sheaves that agree at distinct points** have the same transport along the operation that
separates the labels. -/
theorem exists_separateLabels_of_distinct {n : ℕ}
    {N N' : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (h : pullbackClass (distinctSpreadInclusion X W _) (sheafClass N) =
      pullbackClass (distinctSpreadInclusion X W _) (sheafClass N')) :
    ∃ (y : ((truncation 2).obj (representationFamily X W)).HomotopyCategory)
      (θ : representationObject ((fromSpreadSheaves X W n).app _ N) ⟶ y)
      (θ' : representationObject ((fromSpreadSheaves X W n).app _ N') ⟶ y),
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian (separateLabels n) θ ∧
        (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
          (separateLabels n) θ' := by
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have := hr.1
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass, sheafClass_eq_iff] at h
  obtain ⟨e⟩ := h
  obtain ⟨i⟩ := nonempty_separateLabels_iso hr (A := hoObj N) (B := hoObj N') e
  let M := spectralRealisation hr
  have h₁ := M.isStronglyCocartesian (separateLabels n) ((hoSpread X W n).obj (hoObj N))
  have h₂ := M.isStronglyCocartesian (separateLabels n) ((hoSpread X W n).obj (hoObj N'))
  have h₃ : (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
      (𝟙 (FactorisationOperad.single ⟨n, ⊥, true⟩)) ((M.incl _).map i.inv) := by
    have := M.isHomLift i.inv
    exact .of_isIso _ _ _
  exact ⟨_, (M.push (separateLabels n)).app ((hoSpread X W n).obj (hoObj N)),
    (M.push (separateLabels n)).app ((hoSpread X W n).obj (hoObj N')) ≫ (M.incl _).map i.inv,
    h₁, isStronglyCocartesian_comp h₂ h₃ (Category.comp_id _).symm⟩

end MainEquivalence
