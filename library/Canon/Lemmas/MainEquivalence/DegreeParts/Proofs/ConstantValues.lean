import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.KernelProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelAverages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TrivialMoves
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorDegrees

/-!
# Functions on local systems at the lines of divisors, and their values at constant tuples

The direct images of the functions on the local systems with values in `V × T`, times a sheaf and
the lines of divisors, are inverse images of one sheaf on the stack of line bundles.  At a constant
tuple products with the arrow that gives this are bijective only if products with the part of the
functions of the corresponding degree are.

## Main results

* `MainEquivalence.bijective_map_whiskerRight_of_iso`: bijective products, up to isomorphisms.
* `MainEquivalence.exists_isUniversalInvariant_constantTuples`: the functions at divisors.
-/

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence AlgebraicGeometry InfinityCat LanglandsTheory LanglandsTheory.BunPicard
  ClassicalLanglands Functor.OplaxMonoidal Simplicial

noncomputable section

namespace MainEquivalence

section Bijective

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} [F.OplaxMonoidal] {R R₀ R' E : C} {S N B B' : D}

/-- Bijective products with an arrow, up to isomorphisms of source and target. -/
theorem bijective_map_whiskerRight_of_iso (ρ : R ≅ R₀) (u : R₀ ≅ R') (e : B ≅ B')
    {y : F.obj R ⟶ S ⊗ B} {y₀ : F.obj R₀ ⟶ S ⊗ B} {v : S ⟶ N} {x : F.obj R' ⟶ N ⊗ B'}
    (h : y = F.map ρ.hom ≫ y₀)
    (h₀ : y₀ ≫ (v ⊗ₘ e.hom) = F.map u.hom ≫ x) (hb : Function.Bijective fun g : 𝟙_ C ⟶ R ⊗ E =>
      F.map g ≫ δ F _ _ ≫ (y ≫ v ▷ _) ▷ F.obj E) :
    Function.Bijective fun g : 𝟙_ C ⟶ R' ⊗ E => F.map g ≫ δ F _ _ ≫ x ▷ F.obj E := by
  have h₁ : (y ≫ v ▷ B) ≫ N ◁ e.hom = F.map (ρ ≪≫ u).hom ≫ x := by
    simp [h, ← h₀, MonoidalCategory.tensorHom_def]
  refine (Function.Bijective.of_comp_iff _ (whiskerRightIso (ρ ≪≫ u) E).homToEquiv.bijective).1
    ((congrArg Function.Bijective (funext fun g => ?_)).mp
      ((whiskerRightIso (whiskerLeftIso N e) (F.obj E)).homToEquiv.bijective.comp hb))
  change (F.map g ≫ δ F R E ≫ (y ≫ v ▷ B) ▷ F.obj E) ≫ (N ◁ e.hom) ▷ F.obj E =
    F.map (g ≫ (ρ ≪≫ u).hom ▷ E) ≫ δ F R' E ≫ x ▷ F.obj E
  rw [F.map_comp, Category.assoc, Category.assoc, Category.assoc, ← comp_whiskerRight, h₁,
    comp_whiskerRight, δ_natural_left_assoc]

end Bijective

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W' V T : Prestack k} {G H : Type u}
  [CommRing G] [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) {f : W' ⟶ prod V T}
  {c : (SheafClasses T)ˣ} {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}
  (d : FunctionDegrees c β) (hW' : IsDerivedStack W'.obj) (hf : SSet.leftFibrations (Hom.points f))
  (ha : IsAffineMorphism (Hom.points f))
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ T.obj}
  (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
  {L : (QCoh T : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle T L) (π : point k ⟶ T)
  (hc : (c : SheafClasses T) * Prestack.sheafClass L = 1)
  {N : qcohHo.obj (op (localSystems X (prod V T)))}
  {α : (sheafPullback (localSystemsMap X f)).obj N ⟶ Tori.unitSheaf (localSystems X W')}
  (hα : ∀ M, Function.Bijective fun x : M ⟶ N => (sheafPullback (localSystemsMap X f)).map x ≫ α)
  {t : ∀ i, (d.atTuples i).obj ⟶
    (sheafPullback (prod.fst _ (tuplesDeRham X (ULift.{u} (Fin i))))).obj N}
  (ht : IsUniversalInvariant (fun i => (d.atTuples i).onArrows) t)
  (htα : ∀ m, (sheafPullback (prod.map (localSystemsMap X f) (𝟙 _))).map (t (m + 1)) ≫
    pullFunctions (prod.map_fst _ _).symm α =
      pullFunctions (restrictToTuple_spreadMap X f _) (d.function m))
  (E : sheafColours (localSystems X V)) (M : ∀ i, TupleSheaf X (ULift.{u} (Fin i)))
  {γ : ∀ i, (colourPullback (prod.snd (localSystems X V) _)).obj (M i).obj ⟶
    (d.timesAtPoint π E i).obj} (hγ : ∀ i, IsDirectImage _ (γ i))
  (hγ' : ∀ i (σ : Equiv.Perm (ULift.{u} (Fin i))),
    (colourPullback (prod.snd (localSystems X V) _)).map ((M i).move σ).hom ≫
      pullImage (prod.map_snd (𝟙 _) (tuplesDiagonal X σ)) (γ i) =
        γ i ≫ ((d.timesAtPoint π E i).move σ).hom)

include hη hG hW hη' hH hV hW' hf ha hζ hL hc hα ht htα hγ hγ' in
/-- **The functions on local systems at the lines of divisors**, with their values at constant
tuples. -/
theorem exists_isUniversalInvariant_constantTuples :
    ∃ (P : sheafColours (bunStack X (lineUnits k)).deRham)
      (τ : ∀ i, (M i).obj ⟶ (colourPullback (divisorOfTuple X _)).obj P),
      IsUniversalInvariant (fun i => (M i).onArrows fun σ =>
        colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) τ ∧
      ∀ (m : ℕ) {κ : Type u} [Unique κ] (q : ULift.{u} (Fin (m + 1)) → κ)
        (x : point k ⟶ tuplesDeRham X κ),
        (∀ σ, ∃ h, (colourPullback (x ≫ tuplesDiagonal X q)).map ((M (m + 1)).move σ).hom =
          eqToHom h) ∧
        ((Function.Bijective fun g : 𝟙_ _ ⟶
            (colourPullback (x ≫ tuplesDiagonal X q)).obj (M (m + 1)).obj =>
              g ≫ (colourPullback (x ≫ tuplesDiagonal X q)).map (τ (m + 1))) →
          ∀ {A : qcohHo.obj (op (prod V T))} {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf W'}
            (_ : IsDegreePart f (prod.fst V T) (pullbackClass (prod.snd V T)
              ((c ^ (m + 1) : (SheafClasses T)ˣ) : SheafClasses T)) w)
            {𝒱 : sheafColours V} {χ : sheafColours T}
            (_ : toSkeleton χ * ((c ^ (m + 1) : (SheafClasses T)ˣ) : SheafClasses T) = 1)
            (ψ : (colourPullback (prod.fst V T)).obj 𝒱 ≅
              (toSheafColours _).obj A ⊗ (colourPullback (prod.snd V T)).obj χ)
            {s : (sheafPullback (evaluationAt (x ≫ entryPoint X default) (prod V T))).obj A ⟶ N}
            (_ : (sheafPullback (localSystemsMap X f)).map s ≫ α =
              pullFunctions (evaluationAt_comp X x default f) w)
            {ψ' : (colourPullback (localSystemsMap X (prod.fst V T))).obj
                ((colourPullback (evaluationAt (x ≫ entryPoint X default) V)).obj 𝒱) ⟶
              (toSheafColours _).obj ((sheafPullback (evaluationAt (x ≫ entryPoint X default)
                (prod V T))).obj A) ⊗ (colourPullback (localSystemsMap X (prod.snd V T))).obj
                  ((colourPullback (evaluationAt (x ≫ entryPoint X default) T)).obj χ)}
            (_ : IsProductImage (colourPullback (evaluationAt (x ≫ entryPoint X default)
              (prod V T))) ψ.hom ψ'),
            Function.Bijective fun g : 𝟙_ (sheafColours (localSystems X V)) ⟶
                (colourPullback (evaluationAt (x ≫ entryPoint X default) V)).obj 𝒱 ⊗ E =>
              (colourPullback (localSystemsMap X (prod.fst V T))).map g ≫ δ _ _ _ ≫
                (ψ' ≫ (toSheafColours _).map s ▷ _) ▷
                  (colourPullback (localSystemsMap X (prod.fst V T))).obj E) := by
  have hT := isPerfectArtinStack_localSystems (X := X)
    (HopfAlgebra.isReductive_addMonoidAlgebra k ℤ) hζ
  have hT' := isPerfectArtinStack_of_isClassifyingStack hζ
  have hw : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T) :=
    (hasWeights_zpow hζ hL (g := c⁻¹) (Units.inv_eq_of_mul_eq_one_right hc)).reindex
      (Equiv.neg ℤ) fun n => by simp
  obtain ⟨K, K', ⟨_⟩, hK₁, hK₂, hK₃⟩ := exists_normalDivisorKernel X hζ hL π
  have : IsIso (prod.lift (toPoint (bunStack X (lineUnits k)).deRham) (𝟙 _)) :=
    ⟨prod.snd _ _, prod.lift_snd _ _, prod.hom_ext (toPoint_ext _ _) (by
      rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp])⟩
  obtain ⟨Φ, _, hΦ⟩ := hK₃ (toPoint _) (𝟙 _) (K₁ := K) (by
    rw [prodMap_id, LanglandsSpectral.RankOne.DerivedPoint.pullbackClass_id_apply])
  let p := localSystemsMap X (prod.fst V T)
  let b := localSystemsMap X (prod.snd V T)
  let a := localSystemsMap X (prod.lift (𝟙 V) (toPoint V ≫ π))
  have : IsIso (prod.lift p b) := isIso_lift_localSystemsMap
  have ha₁ : a ≫ p = 𝟙 _ := by
    rw [← localSystemsMap_comp, prod.lift_fst, localSystemsMap_id]
  have ha₂ : a ≫ b = toPoint _ ≫ (localSystemsPointIso X).inv ≫ localSystemsMap X π := by
    have h : toPoint (localSystems X V) ≫ (localSystemsPointIso X).inv =
        localSystemsMap X (toPoint V) := (Iso.comp_inv_eq _).2 (toPoint_ext _ _)
    rw [← localSystemsMap_comp, prod.lift_snd, localSystemsMap_comp, ← Category.assoc, h]
  have hv (i : ℕ) : pullbackClass (prod.map (𝟙 _) (divisorOfTuple X (ULift.{u} (Fin i))))
      (toSkeleton K) * valuesClass (universalMap X T) (fun _ => (c : SheafClasses T)) = 1 := by
    rw [hK₂, valuesClass, valuesClass, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [← map_mul, mul_comm, hc, map_one]
  have hi {B : Prestack k} {M N : sheafColours B}
      (g : (colourPullback (prod.snd (localSystems X T) B)).obj M ⟶
        (colourPullback (prod.snd (localSystems X T) B)).obj N) (hg : IsIso ((colourPullback
          (prod.lift (toPoint B ≫ (localSystemsPointIso X).inv ≫ localSystemsMap X π)
            (𝟙 B))).map g)) : IsIso g := isIso_of_isIso_constant hζ _ g hg
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ : (d.overAtPoint π 0).obj ≅ (d.timesKernel K 0).obj,
      (d.overAtPoint π 0).IsEquivariant (d.timesKernel K 0) φ.hom := by
    obtain ⟨m, hm⟩ := d.exists_sheafClass_atTuples 0
    refine ActedSheaf.exists_iso_alongFirst
      (s := fun σ : Equiv.Perm (ULift.{u} (Fin 0)) => tuplesDiagonal X σ) _
      (fun σ τ => (tuplesDiagonal_comp X τ σ).symm) (d.atTuples 0)
      (fun σ => tuplesDiagonal_divisorOfTuple σ) ha₁ ha₂ hK₁ (m := m) ?_ hi
    have h₀ {B : Prestack k} (v : ULift.{u} (Fin 0) → SheafClasses B) :
        valuesClass (universalMap X B) v = 1 := by
      rw [valuesClass, Finset.univ_eq_empty, Finset.prod_empty]
    have h₁ : prod.map b (divisorOfTuple X (ULift.{u} (Fin 0))) =
        prod.map b (𝟙 _) ≫ prod.map (𝟙 _) (divisorOfTuple X _) := by
      rw [prod.map_map, Category.comp_id, Category.id_comp]
    rw [h₁, ← pullbackClass_pullbackClass, hK₂, h₀, map_one, mul_one]
    exact hm.trans (by rw [h₀, mul_one])
  choose R χ hχ using fun m =>
    exists_iso_timesKernel hη hG hW hη' hH hV d hW' hζ.2.1 hT' hf ha hw m (hv (m + 1))
  choose φ ρ hφ hρ using fun m => exists_equivariant_kernelAt
    (s := fun σ : Equiv.Perm (ULift.{u} (Fin (m + 1))) => tuplesDiagonal X σ)
    (hs := fun σ τ => (tuplesDiagonal_comp X τ σ).symm) (c := d.atTuples (m + 1))
    (fun σ => tuplesDiagonal_divisorOfTuple σ) _ ha₁ ha₂ hK₁ hi (χ m)
  let ω : ∀ i, (d.overAtPoint π i).obj ≅ (d.timesKernel K i).obj := Nat.rec φ₀ fun m _ => φ m
  obtain ⟨P₁, ε₁, hε₁⟩ := exists_isDirectImage hV _
    ((kernelTensorOver (toPoint _) K (localSystems X V)).obj
      ((colourPullback (prod.fst _ _)).obj E ⊗
        (colourPullback (overFactors p b (point k) ≫ prod.fst _ _)).obj ((toSheafColours _).obj N)))
  obtain ⟨P, ε₂, hε₂⟩ := exists_isDirectImage hT _ P₁
  have hε := hε₂.comp hε₁
  obtain ⟨τ, hτ, hτ'⟩ := d.exists_isUniversalInvariant_divisors ht
    (fun i => IsUnit.of_mul_eq_one _ (hv i)) hV hT K' hΦ E M hγ hγ' (φ := ω)
    (by rintro (_ | m); exacts [hφ₀, hφ m]) rfl hε
  refine ⟨P, τ, hτ, fun m κ _ q x => ?_⟩
  have hx (σ : Equiv.Perm (ULift.{u} (Fin (m + 1)))) :
      (x ≫ tuplesDiagonal X q) ≫ tuplesDiagonal X σ = x ≫ tuplesDiagonal X q := by
    rw [Category.assoc, ← tuplesDiagonal_comp, Subsingleton.elim (q ∘ σ) q]
  refine ⟨exists_map_move_eq_eqToHom hV (hγ _) (hγ' _) hx (exists_map_move_timesAtPoint hη hG hW hη'
    hH hV d hζ.2.1 hT' hf ha hw m π E q x), fun hb A w hA 𝒱 χ' hχ' ψ s hs ψ' hψ' => ?_⟩
  obtain ⟨u, e, he⟩ := hχ m hα (htα m) hA hχ' ψ q x hs hψ'
  have hq (σ : Equiv.Perm (ULift.{u} (Fin (m + 1)))) :
      SatakeTheory.CoarseFunctor.atPoint (localSystems X (prod V T)) (x ≫ tuplesDiagonal X q) ≫
        prod.map (𝟙 _) (tuplesDiagonal X σ) =
          SatakeTheory.CoarseFunctor.atPoint _ (x ≫ tuplesDiagonal X q) := by
    rw [SatakeTheory.CoarseFunctor.atPoint, prod.lift_map, Category.comp_id, Category.assoc, hx]
  exact bijective_map_whiskerRight_of_iso ((colourPullback _).mapIso (ρ m)) u
    ((colourPullback b).mapIso e)
    (hρ m (x ≫ tuplesDiagonal X q) hx fun σ =>
      ⟨(Functor.congr_obj (sheafPullback_of_comp (hq σ)) _).symm,
        d.map_atPoint_move hη hG hW hη' hH hV hζ.2.1 hT' hf ha hw m q x σ _⟩) he
    (bijective_comp_kernelAt (x ≫ tuplesDiagonal X q) hV hT rfl (hγ (m + 1)) hε (hτ' (m + 1)) hb)

end MainEquivalence

