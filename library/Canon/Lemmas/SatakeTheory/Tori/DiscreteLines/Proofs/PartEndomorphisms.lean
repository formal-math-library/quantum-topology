import Canon.Lemmas.SatakeTheory.Tori.Characters.Couniversal
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.AffineDetermined
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# Endomorphisms of parts of the structure sheaf
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {P Z : Prestack k} {I : Type*} {y : I → (point k ⟶ P)}

/-- A sheaf with homology in positive degrees has no maps to one without. -/
theorem subsingleton_hom_of_value {w : (dgPoints P : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
    {M N : qcohHo.obj (op P)}
    (hM : ∀ a, ∀ n : ℤ, n < 1 → ((valueTuple P M.as.as w).obj a).toDGModule.HomologyVanishes n)
    (hN : ∀ a, ∀ n : ℤ, 0 < n → ((valueTuple P N.as.as w).obj a).toDGModule.HomologyVanishes n) :
    Subsingleton (M ⟶ N) := by
  have hC := isStableCategory_qcoh P
  have := hC.quasicategory
  let _ : HasShift (hoFunctor.obj (QCoh P : SSet.{u + 1})) ℤ := suspensionHasShift hC
  let ψ := suspensionShiftIso hC
  let M' : hoFunctor.obj (QCoh P : SSet.{u + 1}) := M
  let N' : hoFunctor.obj (QCoh P : SSet.{u + 1}) := N
  have h : Subsingleton (M'⟦(-1 : ℤ)⟧ ⟶ N'⟦(-1 : ℤ)⟧) := (orthogonality_value hw).1 _ _
    (fun a n hn => (homologyVanishes_valueTuple_shift_iff ψ M' w (-1) n).2
      (fun a => hM a _ (by omega)) a)
    (fun a n hn => (homologyVanishes_valueTuple_shift_iff ψ N' w (-1) n).2
      (fun a => hN a _ (by omega)) a)
  exact (shiftFunctor (hoFunctor.obj (QCoh P : SSet.{u + 1})) (-1 : ℤ)).map_injective.subsingleton

/-- The structure sheaf of the point has no homology in positive degrees. -/
theorem exists_homologyVanishes_unitSheaf_point :
    ∃ w : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w ∧ ∀ a, ∀ n : ℤ, 0 < n →
      ((valueTuple _ (structureSheaf (point k)) w).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨w, hw, ha⟩ := exists_dgPoint_of_isStronglyInitial (S := point k)
    (isStronglyInitial_ofAlgebraFunctor_ground k) rfl
  refine ⟨w, hw, fun a n hn => ?_⟩
  exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
    ((valueTuple_eq_pointValue ha _).trans (congrArg (oneTuple _) ((congrArg (moduleOf _)
      (pointValue_structureSheaf ha)).trans (moduleOf_moduleObject _))))).mpr
        (fun _ => LanglandsTheory.CrystalPoint.homologyVanishes_unit_resolvedObj _ hn) a

/-- A prestack determined at points has no maps from sheaves with homology in positive degrees to
the structure sheaf. -/
theorem IsDeterminedAt.subsingleton_hom (h : IsDeterminedAt P y) {N : qcohHo.obj (op P)}
    (hN : ∀ p a, ∀ n : ℤ, n < 1 → ((valueTuple P N.as.as p).obj a).toDGModule.HomologyVanishes n) :
    Subsingleton (N ⟶ unitSheaf P) := by
  refine ⟨fun φ ψ => h N (fun p a n hn => hN p a n (by omega)) φ ψ fun i => ?_⟩
  obtain ⟨w, hw, hw'⟩ := exists_homologyVanishes_unitSheaf_point (k := k)
  have := subsingleton_hom_of_value hw (M := (sheafPullback (y i)).obj N)
    (N := (sheafPullback (y i)).obj (unitSheaf P)) (fun a n hn => ?_)
    ((congrArg (fun M : qcohHo.obj (op (point k)) => ∀ a, ∀ n : ℤ, 0 < n →
      ((valueTuple _ M.as.as w).obj a).toDGModule.HomologyVanishes n)
        (sheafPullback_unitSheaf (y i))).mpr hw')
  · exact Subsingleton.elim _ _
  · exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
      (valueTuple_pullback (y i) N.as.as w)).mpr (fun a => hN _ a n hn) a

section Parts

variable {j : P ⟶ Z} {c : (SheafClasses P)ˣ} (hc : (c : SheafClasses P) ∈ connectiveClasses P)
  {E : qcohHo.obj (op Z)} {L : qcohHo.obj (op P)} (e : L ≅ unitSheaf P)
  {a : (sheafPullback j ⋙ tensorClass (c : SheafClasses P)).obj E ⟶ L}
  (ha : ∀ N, Function.Bijective fun f : N ⟶ E =>
    (sheafPullback j ⋙ tensorClass (c : SheafClasses P)).map f ≫ a)

include e ha in
/-- **Parts of the structure sheaf** along an affine map are connective. -/
theorem connectiveHo_part (hj : leftFibrations (dgPointsMap j))
    (haff : IsAffineMorphism (dgPointsMap j))
    (hc' : (c⁻¹).val ∈ connectiveClasses P) : connectiveHo Z E := by
  obtain ⟨i⟩ := nonempty_tensorClass_mul_iso (c⁻¹).val c.val
  rw [Units.inv_mul] at i
  obtain ⟨i₁⟩ := nonempty_tensorClass_one_iso (Y := P)
  let i₂ := (i ≪≫ i₁).app (unitSheaf P) ≪≫ e.symm
  obtain ⟨η, hη⟩ := (tensorClass (c : SheafClasses P)).map_surjective (a ≫ i₂.inv)
  obtain rfl : a = (tensorClass (c : SheafClasses P)).map η ≫ i₂.hom := by
    rw [hη, Category.assoc, i₂.inv_hom_id, Category.comp_id]
  exact connectiveHo_of_couniversal hj haff
    ((bijective_equivalence_comp_iff (sheafPullback j) (tensorClass (c : SheafClasses P)) i₂ η).1 ha)
    (connectiveHo_tensorClass hc' (connectiveHo_unitSheaf P))

include e ha hc in
/-- **Endomorphisms of parts** are determined by their pullbacks along the given points. -/
theorem part_hom_ext (h : IsDeterminedAt P y) (hE : connectiveHo Z E) {f f' : E ⟶ E}
    (hf : ∀ i, (sheafPullback (y i ≫ j)).map f = (sheafPullback (y i ≫ j)).map f') : f = f' := by
  refine (ha E).1 (h.eq_of_iso e (connectiveHo_tensorClass hc (connectiveHo_pullback j hE))
    fun i => ?_)
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso (t := y i) (p := j) (p₀ := 𝟙 _)
    (Category.id_comp _).symm (c : SheafClasses P)
  exact ((sheafPullback (y i)).map_comp _ a).trans ((congrArg (· ≫ (sheafPullback (y i)).map a)
    ((map_eq_iff_of_iso θ f f').2 (congrArg _ (hf i)))).trans
      ((sheafPullback (y i)).map_comp _ a).symm)

end Parts

/-- An object with a couniversal arrow to an object without maps from a shift. -/
theorem subsingleton_hom_shift_of_couniversal {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (G : C ⥤ D) [G.CommShift ℤ] {E : C} {L O : D} (e : L ≅ O)
    {a : G.obj E ⟶ L} (ha : ∀ N, Function.Injective fun f : N ⟶ E => G.map f ≫ a) {m : ℤ}
    (h : Subsingleton ((G.obj E)⟦-m⟧ ⟶ O)) : Subsingleton (E ⟶ E⟦m⟧) := by
  have h₁ : Subsingleton (G.obj (E⟦-m⟧) ⟶ L) :=
    (((G.commShiftIso (-m)).app E).homCongr e).subsingleton_congr.2 h
  have h₂ : Subsingleton (E⟦-m⟧ ⟶ E) := (ha _).subsingleton
  have : Subsingleton (E⟦-m⟧ ⟶ E⟦m⟧⟦-m⟧) := ((Iso.refl _).homCongr
    ((shiftFunctorCompIsoId C m (-m) (by simp)).app E)).subsingleton_congr.2 h₂
  exact (shiftFunctor C (-m)).map_injective.subsingleton

/-- Shifts of connective sheaves. -/
theorem homologyVanishes_shift [iH : HasShift (qcohHo.obj (op P)) ℤ]
    (hψ : letI : HasShift (hoFunctor.obj (QCoh P : SSet.{u + 1})) ℤ := iH
      Nonempty (SuspensionIso (QCoh P : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (QCoh P : SSet.{u + 1})) (1 : ℤ))))
    {N : qcohHo.obj (op P)} (hN : connectiveHo P N) {n m : ℤ} (hm : m < n)
    (p : (dgPoints P : SSet.{u + 1}) _⦋0⦌) (a) :
    ((valueTuple P (N⟦n⟧).as.as p).obj a).toDGModule.HomologyVanishes m := by
  let _ : HasShift (hoFunctor.obj (QCoh P : SSet.{u + 1})) ℤ := iH
  exact (homologyVanishes_valueTuple_shift_iff hψ.some N p n m).2
    (fun a => hN p a _ (by omega)) a

variable {j : P ⟶ Z} {c : (SheafClasses P)ˣ} (hc : (c : SheafClasses P) ∈ connectiveClasses P)
  {E : qcohHo.obj (op Z)} {L : qcohHo.obj (op P)} (e : L ≅ unitSheaf P)
  {a : (sheafPullback j ⋙ tensorClass (c : SheafClasses P)).obj E ⟶ L}
  (ha : ∀ N, Function.Bijective fun f : N ⟶ E =>
    (sheafPullback j ⋙ tensorClass (c : SheafClasses P)).map f ≫ a)
  [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, Limits.HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Pretriangulated.Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]

include e ha hc hψ in
/-- **Parts have no endomorphisms of negative degree.** -/
theorem subsingleton_part_hom_shift (h : IsDeterminedAt P y) (hE : connectiveHo Z E) {m : ℤ}
    (hm : m < 0) : Subsingleton (E ⟶ E⟦m⟧) := by
  have := (nonempty_commShift_tensorClass hψ c).some
  let G := sheafPullback j ⋙ tensorClass (c : SheafClasses P)
  have hn : connectiveHo P (G.obj E) := connectiveHo_tensorClass hc (connectiveHo_pullback j hE)
  exact subsingleton_hom_shift_of_couniversal G e (fun N => (ha N).1) (h.subsingleton_hom
    fun p a n hn' => homologyVanishes_shift ⟨(hψ P).choose⟩ hn (by omega) p a)

end SatakeTheory.Tori

end
