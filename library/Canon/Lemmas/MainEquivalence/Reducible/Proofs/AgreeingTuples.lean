import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TupleWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordProducts

/-!
# Functors that agree on words agree on tuples of integrals

Words of labels are products of integrals.  Neighbouring labels of a word that change places, a
label that begins to move and labels that come together are the maps of these products.  So functors
that agree on words agree on products of tuples of integrals.

## Main results

* `SatakeTheory.MainEquivalence.exists_wordMap_exchange`: neighbouring labels change places.
* `SatakeTheory.MainEquivalence.exists_wordMap_move`: a label begins to move.
* `SatakeTheory.MainEquivalence.exists_wordMap_join`: two labels come together.
* `SatakeTheory.MainEquivalence.AgreeOnWords.agreeOnTuples`: functors that agree on words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement Functor.LaxMonoidal Functor.OplaxMonoidal
  _root_.MainEquivalence SatakeTheory.CoarseFunctor

open SatakeTheory.Tori (entryPoint universalMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {m n : ℕ} {𝒱 𝒲 : Type*} [Category* 𝒱]
  [Category* 𝒲] {V : 𝒱 ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱}

/-- Maps of words, and products of integrals. -/
theorem map_comp_wordMap_comp_wordToProduct {f : pointTuples X m ⟶ pointTuples X n} {K K' : 𝒱}
    {L : Fin n → 𝒲} {W : Fin n → 𝒲 × sheafColours (schemeDeRham X)} {hL : ∀ j, L j = (W j).1}
    {L' : Fin m → 𝒲} {W' : Fin m → 𝒲 × sheafColours (schemeDeRham X)} {hL' : ∀ j, L' j = (W' j).1}
    {φ : (wordValues x V E m).obj (K', L') ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V E n).obj (K, L))}
    {ψ : entryCrystals W' ⟶ (colourPullback f).obj (entryCrystals W)} {ν}
    (h : restrictTimes (pullSnd (localSystems X B) f) (pullFst (localSystems X B) f) φ ψ
        (tupleWord x V E K W hL) =
      tupleWord x V E K' W' hL' ≫ (colourPullback (prod.fst _ _)).map ν) :
    (labelWords x V E m).map (Prod.mkHom (𝟙 _) ψ) ≫ wordMap φ (entryCrystals W) ≫
      wordToProduct x V E K W hL = wordToProduct x V E K' W' hL' ≫ ν := by
  have h₁ := integralMap_comp_of_square f (h₁ := prodSnd_pullback_obj f _)
    (h₂ := prodMap_pullback_fst_obj f _)
      ((restrictTimes_eq_restrictPairing f _ _ _ _ _).symm.trans h)
  exact (congrArg (· ≫ _) (congrArg (integrate X (localSystems X B) _).map
    (congrArg (· ⊗ₘ _) ((wordValues x V E m).map_id _)))).trans h₁

/-- **Two neighbouring labels change places.** -/
theorem exists_wordMap_exchange (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (K : 𝒱)
    (W : Fin (n + 1) → 𝒲 × sheafColours (schemeDeRham X)) {L : Fin (n + 1) → 𝒲}
    (hL : ∀ j, L j = (W j).1) :
    ∃ ψ : entryCrystals W ⟶ (colourPullback s).obj (entryCrystals (W ∘ exchangeIndex i)),
      (labelWords x V E (n + 1)).map (Prod.mkHom (𝟙 _) ψ) ≫
        wordMap (exchangeValues x V E i hs K L) (entryCrystals (W ∘ exchangeIndex i)) ≫
          wordToProduct x V E K (W ∘ exchangeIndex i) (fun _ => hL _) =
      wordToProduct x V E K W hL ≫
        (_ ◁ exchangeFactors i fun j => (labelIntegrals V E).obj (W j)) := by
  refine ⟨arrowMul (colourPullback s) (ε _) (exchangeFactors i _ ≫ tupleMap (colourPullback s)
    fun j => eqToHom (colourPullback_obj_of_comp (hs j) (W (exchangeIndex i j)).2)),
      map_comp_wordMap_comp_wordToProduct ?_⟩
  have h₀ := eqToHom_comp_map_comp_pullFst (f := s) (L := localSystems X B)
    (M := (colourPullback (evaluationAt x B)).obj (V.obj K))
    (colourPullback_obj_of_comp (p := prod.fst _ _ ≫ evaluationAt x B)
      (p' := prod.fst _ _ ≫ evaluationAt x B) (by
        rw [← Category.assoc, prod.map_fst, Category.comp_id]) (V.obj K))
    (colourPullback_obj_of_comp rfl (V.obj K)) (colourPullback_obj_of_comp rfl (V.obj K))
  have h₁ (j) := pullTimes_entryWord (V := V) (E := E) (hs j) (W (exchangeIndex i j)) (hL _)
    (colourPullback_obj_of_comp (prodMap_universalValue (hs j)) _)
    (colourPullback_obj_of_comp (hs j) _)
  exact restrictTimes_timesWord_exchange (pullSnd (localSystems X B) s)
    (pullFst (localSystems X B) s) h₀ i (c := fun j => (labelIntegrals V E).obj (W j))
    (g' := fun j => entryWord V E j (W j) (hL j)) h₁

section Functors

variable {𝒰 : Type*} [Category* 𝒰] {F F' : sheafColours (localSystems X B) ⥤ 𝒰}
  (Φ : ∀ n, labelWords x V E n ⋙ F ≅ labelWords x V E n ⋙ F')

/-- The common values of two functors at words are common values at products of integrals. -/
def productValues (n : ℕ) :
    tupleProducts (V ⋙ colourPullback (evaluationAt x B)) (labelIntegrals V E) n ⋙ F ≅
      tupleProducts (V ⋙ colourPullback (evaluationAt x B)) (labelIntegrals V E) n ⋙ F' :=
  NatIso.ofComponents (fun P => transportValue (F := F) (F' := F')
    (asIso (wordToProduct x V E P.1 P.2 fun _ => rfl)) ((Φ n).app ((P.1, _), entryCrystals P.2)))
      fun f => transportValue_naturality (F := F) (F' := F') (map_comp_wordToProduct f.1 f.2)
        ((Φ n).hom.naturality _)

/-- Maps of words, and common values at products of integrals. -/
theorem map_comp_productValues {K K' : 𝒱} {W : Fin m → 𝒲 × sheafColours (schemeDeRham X)}
    {W' : Fin n → 𝒲 × sheafColours (schemeDeRham X)} {L : Fin m → 𝒲} {L' : Fin n → 𝒲}
    (hL : ∀ j, L j = (W j).1) (hL' : ∀ j, L' j = (W' j).1) {P}
    {t : ((K, L), entryCrystals W) ⟶ P} {g : (labelWords x V E m).obj P ⟶ _} {ν}
    (h : (labelWords x V E m).map t ≫ g ≫ wordToProduct x V E K' W' hL' =
      wordToProduct x V E K W hL ≫ ν)
    (h' : F.map g ≫ (Φ n).hom.app ((K', L'), entryCrystals W') = (Φ m).hom.app _ ≫ F'.map g) :
    F.map ν ≫ (productValues Φ n).hom.app (K', W') =
      (productValues Φ m).hom.app (K, W) ≫ F'.map ν := by
  obtain rfl : L = fun j => (W j).1 := funext hL
  obtain rfl : L' = fun j => (W' j).1 := funext hL'
  exact transportValue_naturality (F := F) (F' := F') ((Category.assoc _ _ _).trans h)
    (map_comp_of_natIso (Φ m) t h')

end Functors

variable [MonoidalCategory 𝒱] [V.Monoidal]

/-- **A label at `x` begins to move.** -/
theorem exists_wordMap_move {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (K : 𝒱) (J : 𝒲)
    (W : Fin n → 𝒲 × sheafColours (schemeDeRham X)) {L : Fin n → 𝒲} (hL : ∀ j, L j = (W j).1) :
    let W' : Fin (n + 1) → 𝒲 × sheafColours (schemeDeRham X) := Fin.cons (J, 𝟙_ _) W
    ∃ ψ : entryCrystals W ⟶ (colourPullback f).obj (entryCrystals W'),
      (labelWords x V E n).map (Prod.mkHom (𝟙 _) ψ) ≫
        wordMap (moveValues V E h₀ hf K J L) (entryCrystals W') ≫
          wordToProduct x V E K W' (Fin.cases rfl hL) =
      wordToProduct x V E (K ⊗ E.obj J) W hL ≫ ((δ (V ⋙ colourPullback (evaluationAt x B)) K
        (E.obj J) ≫ _ ◁ (insertLabels x V E).app J) ▷ _ ≫ (α_ _ _ _).hom) := by
  intro W'
  have w : prod.map (𝟙 (localSystems X B)) f ≫ prod.fst _ _ ≫ evaluationAt x B =
      prod.fst _ _ ≫ evaluationAt x B := by
    rw [← Category.assoc, prod.map_fst, Category.comp_id]
  have h₁ := eqToHom_comp_map_comp_pullFst (f := f) (L := localSystems X B)
    (M := (colourPullback (evaluationAt x B)).obj (V.obj K))
    (colourPullback_obj_of_comp w (V.obj K)) (colourPullback_obj_of_comp rfl (V.obj K))
      (colourPullback_obj_of_comp rfl (V.obj K))
  have h₂ := tensorHom_comp_entryWord (X := X) (V := V) (E := E) (0 : Fin (n + 1)) J rfl
  have h₃ := (eqToHom_comp_map_comp_pullFst_eq (f := f) (entryValue 0 rfl
    ((integralUnit X V E).app J)) (colourPullback_obj_of_comp
      (prodMap_universalValue_of_point h₀) _)).trans (restrictHom_entryValue h₀ rfl
        ((integralUnit X V E).app J) _ (colourPullback_obj_of_comp rfl (V.obj (E.obj J))))
  have h₄ (j) := pullTimes_entryWord (V := V) (E := E) (hf j) (W j) (hL j)
    (colourPullback_obj_of_comp (prodMap_universalValue (hf j)) _)
    (colourPullback_obj_of_comp (hf j) _)
  have h₅ := δ_comp_arrowMul_eqToHom_comp (r := prod.fst (localSystems X B) (pointTuples X n))
    (q := evaluationAt x B) rfl V K (E.obj J) ((insertLabels x V E).app J)
  refine ⟨(λ_ (𝟙_ _)).inv ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul (colourPullback f) (ε _)
    (arrowMul (colourPullback f) (ε _ ≫ (colourPullback f).map (ε (colourPullback
      (entryPoint X (ULift.up 0))))) (tupleMap (colourPullback f) fun j =>
        eqToHom (colourPullback_obj_of_comp (hf j) (W j).2))),
      map_comp_wordMap_comp_wordToProduct ?_⟩
  have key := restrictTimes_timesWord_move (pullSnd (localSystems X B) f)
    (pullFst (localSystems X B) f) h₁
    (a := fun j => (colourPullback (universalValue X B j)).obj
      (V.obj (E.obj ((Fin.cons J L : Fin (n + 1) → 𝒲) j))))
    (b := fun j => (colourPullback (entryPoint X (ULift.up j))).obj (W' j).2)
    (c := fun j => (labelIntegrals V E).obj (W' j))
    (g := fun j => entryWord V E j (W' j) (Fin.cases rfl hL j)) h₂ h₃
    (g' := fun j => entryWord V E j (W j) (hL j)) h₄ h₅
  exact key

variable [MonoidalCategory 𝒲] [E.Monoidal]

/-- Products of labels that move together, on the curve. -/
theorem tensorHom_comp_joinArrows_toIntegral (w w' : 𝒲 × sheafColours (schemeDeRham X)) :
    (δ (E ⋙ V ⋙ colourPullback (universalMap X B)) w.1 w'.1 ⊗ₘ
        (colourPullback (prod.snd (localSystems X B) (schemeDeRham X))).map (𝟙 (w.2 ⊗ w'.2))) ≫
      joinArrows (F := productsWith (colourPullback (prod.snd (localSystems X B) (schemeDeRham X))))
        (Φ := colourPullback (prod.fst (localSystems X B) (schemeDeRham X))) (a := (_, w.2))
          (a' := (_, w'.2)) (toIntegral V E w.1 w.2) (toIntegral V E w'.1 w'.2) =
      toIntegral V E (w.1 ⊗ w'.1) (w.2 ⊗ w'.2) ≫
        (colourPullback (prod.fst (localSystems X B) (schemeDeRham X))).map
          (δ (labelIntegrals V E) w w') :=
  tensorHom_comp_joinArrows_unit (colourPullback (prod.snd (localSystems X B) (schemeDeRham X)))
    (P := E ⋙ V ⋙ colourPullback (universalMap X B)) (integrateCurveAdjunction X _) w w'

/-- Products of labels that move together, at an entry. -/
theorem map_comp_joinArrows_entryWord (j : Fin n) (w w' : 𝒲 × sheafColours (schemeDeRham X)) :
    (productsWith (colourPullback (prod.snd (localSystems X B) (pointTuples X n)))).map
        (Prod.mkHom (δ (E ⋙ V ⋙ colourPullback (universalValue X B j)) w.1 w'.1)
          (δ (colourPullback (entryPoint X (ULift.up j))) w.2 w'.2)) ≫
      joinArrows (F := productsWith (colourPullback (prod.snd _ (pointTuples X n))))
        (Φ := colourPullback (prod.fst (localSystems X B) (pointTuples X n))) (a := (_, _))
          (a' := (_, _)) (entryWord V E j w rfl) (entryWord V E j w' rfl) =
      entryWord V E j (w ⊗ w') rfl ≫
        (colourPullback (prod.fst (localSystems X B) (pointTuples X n))).map
          (δ (labelIntegrals V E) w w') := by
  have h₁ := δ_comp_comp_arrowMul_eqToHom (universalValue_eq (X := X) (B := B) j) V E w.1 w'.1
  have h₂ := map_comp_joinArrows_restrictTimes
    (pullSnd (localSystems X B) (entryPoint X (ULift.up j)))
    (pullFst (localSystems X B) (entryPoint X (ULift.up j)))
    (g := toIntegral V E w.1 w.2) (g₁ := toIntegral V E w'.1 w'.2)
    (g₂ := toIntegral V E (w.1 ⊗ w'.1) (w.2 ⊗ w'.2))
    (f := δ (E ⋙ V ⋙ colourPullback (universalMap X B)) w.1 w'.1)
    (m := δ (labelIntegrals V E) w w')
    (tensorHom_comp_joinArrows_toIntegral w w') h₁
  exact h₂

/-- **Two labels come together.** -/
theorem exists_wordMap_join {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (K : 𝒱)
    (w₀ : 𝒲 × sheafColours (schemeDeRham X)) (w : Fin (n + 1) → 𝒲 × sheafColours (schemeDeRham X)) :
    let W : Fin (n + 2) → 𝒲 × sheafColours (schemeDeRham X) := Fin.cons w₀ w
    let W' : Fin (n + 1) → 𝒲 × sheafColours (schemeDeRham X) :=
      Fin.cons (w₀ ⊗ w 0) fun j => w j.succ
    ∃ ψ : entryCrystals W' ⟶ (colourPullback f).obj (entryCrystals W),
      (labelWords x V E (n + 1)).map (Prod.mkHom (𝟙 _) ψ) ≫
        wordMap (joinValues x V E h₀ hf K w₀.1 fun j => (w j).1) (entryCrystals W) ≫
          wordToProduct x V E K W (Fin.cases rfl fun _ => rfl) =
      wordToProduct x V E K W' (Fin.cases rfl fun _ => rfl) ≫
        (_ ◁ (δ (labelIntegrals V E) w₀ (w 0) ▷ _ ≫ (α_ _ _ _).hom)) := by
  intro W W'
  have hw : prod.map (𝟙 (localSystems X B)) f ≫ prod.fst _ _ ≫ evaluationAt x B =
      prod.fst _ _ ≫ evaluationAt x B := by
    rw [← Category.assoc, prod.map_fst, Category.comp_id]
  have h₁ := eqToHom_comp_map_comp_pullFst (f := f) (L := localSystems X B)
    (M := (colourPullback (evaluationAt x B)).obj (V.obj K))
    (colourPullback_obj_of_comp hw (V.obj K)) (colourPullback_obj_of_comp rfl (V.obj K))
      (colourPullback_obj_of_comp rfl (V.obj K))
  have h₂ := pullTimes_entryWord (V := V) (E := E) h₀ w₀ rfl
    (colourPullback_obj_of_comp (prodMap_universalValue h₀) _) (colourPullback_obj_of_comp h₀ _)
  have h₃ (j) := pullTimes_entryWord (V := V) (E := E) (hf j) (w j) rfl
    (colourPullback_obj_of_comp (prodMap_universalValue (hf j)) _)
    (colourPullback_obj_of_comp (hf j) _)
  have h₄ := map_comp_joinArrows_entryWord (V := V) (E := E) (0 : Fin (n + 1)) w₀ (w 0)
  refine ⟨arrowMul (colourPullback f) (ε _) (δ (colourPullback (entryPoint X (ULift.up 0))) w₀.2
    (w 0).2 ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul (colourPullback f)
      (eqToHom (colourPullback_obj_of_comp h₀ w₀.2)) (tupleMap (colourPullback f) fun j =>
        eqToHom (colourPullback_obj_of_comp (hf j) (w j).2))),
      map_comp_wordMap_comp_wordToProduct ?_⟩
  have key := restrictTimes_timesWord_join (pullSnd (localSystems X B) f)
    (pullFst (localSystems X B) f) h₁ (𝒲 := 𝒲) (𝒬 := 𝒲 × sheafColours (schemeDeRham X))
    (R := fun J v => J = v.1)
    (a := fun j J => (colourPullback (universalValue X B j)).obj (V.obj (E.obj J)))
    (b := fun j v => (colourPullback (entryPoint X (ULift.up j))).obj v.2)
    (c := fun v => (labelIntegrals V E).obj v) (g := fun j J v h => entryWord V E j v h)
    (a' := fun j J => (colourPullback (universalValue X B j)).obj (V.obj (E.obj J)))
    (b' := fun j v => (colourPullback (entryPoint X (ULift.up j))).obj v.2)
    (g' := fun j J v h => entryWord V E j v h) (L₀ := w₀.1) (J₀ := w₀.1 ⊗ (w 0).1)
    (L := fun j => (w j).1) (W₀ := w₀) (V₀ := w₀ ⊗ w 0) (W := w) (Fin.cases rfl fun _ => rfl)
    (Fin.cases rfl fun _ => rfl) h₂ h₃ h₄
  exact key

/-- **Functors that agree on words** agree on products of tuples of integrals of labels. -/
theorem AgreeOnWords.agreeOnTuples {𝒰 : Type*} [Category* 𝒰]
    {F F' : sheafColours (localSystems X B) ⥤ 𝒰} (h : AgreeOnWords x V E F F') :
    AgreeOnTuples (insertLabels x V E) F F' := by
  obtain ⟨Φ, h₁, h₂, h₃⟩ := h
  refine ⟨productValues Φ, ?_, ?_, ?_⟩
  · intro n i K W
    obtain ⟨s, hs⟩ := exists_pointTuple_exchange X i
    obtain ⟨ψ, hψ⟩ := exists_wordMap_exchange (x := x) (V := V) (E := E) i hs K W fun _ => rfl
    have key := map_comp_productValues Φ _ _ hψ (h₁ n i s hs K _ _)
    exact key
  · intro n K J W
    obtain ⟨f, h₀, hf⟩ := exists_pointTuple_cons x n
    obtain ⟨ψ, hψ⟩ := exists_wordMap_move (V := V) (E := E) h₀ hf K J W fun _ => rfl
    have key := map_comp_productValues Φ _ _ hψ (h₂ n f h₀ hf K _ _ _)
    exact key
  · intro n K W₀ W₁ W
    have h₀ (j) := tuplesDiagonal_comp_entryPoint (X := X)
      (fun j : ULift.{u} (Fin (n + 2)) => ULift.up (j.down.cases 0 id : Fin (n + 1))) j
    obtain ⟨ψ, hψ⟩ := exists_wordMap_join (x := x) (V := V) (E := E) (h₀ (ULift.up 0))
      (fun j => h₀ (ULift.up j.succ)) K W₀ (Fin.cons W₁ W)
    have key := map_comp_productValues Φ _ _ hψ (h₃ n _ _ _ K _ _ _)
    exact key

end SatakeTheory.MainEquivalence

end
