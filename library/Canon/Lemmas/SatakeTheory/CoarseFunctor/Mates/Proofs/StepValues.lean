import Canon.Lemmas.SatakeTheory.Existence.Pairs.MemberSums
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ConstantTensors
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewColourDiagonals
import Canon.Lemmas.SatakeTheory.Tori.Mates.CarriedWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.UnitWords

/-!
# One step at a label of a module

A sheaf on `B_X` is a Hecke colour with one label, which acts on a module with labels at one of
these.  A colour at all labels followed by this colour acts as one colour at all labels: the tensor
product of the first one with the pullback of the sheaf along the label.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_coloursWithMaps`: Hecke colours and the maps of their labels;
* `SatakeTheory.CoarseFunctor.nonempty_wordProduct_step`: the product of words.
* `SatakeTheory.CoarseFunctor.of_steps`: induction over the labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet LanglandsSpectral SegalAction SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.UnitAssociative (steps)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {m : ℕ}

section Words

universe v₁ v₂ u₁ u₂

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜] {q : 𝒜 ⥤ 𝒟} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- The product of two words, from an object with both parts. -/
def wordProductOfParts {e d d₁ d₂ : 𝒟} {s t : d ⟶ o} (ht : T t) {s₁ t₁ : d₁ ⟶ o} (ht₁ : T t₁)
    {s₂ t₂ : d₂ ⟶ o} (ht₂ : T t₂) {s' t' : e ⟶ o} (ht' : T t') {l : e ⟶ d₁} {r : e ⟶ d₂} {m : e ⟶ d}
    (hl : l ≫ s₁ = s') (hlr : l ≫ t₁ = r ≫ s₂) (hr : r ≫ t₂ = t') (hm : m ≫ s = s')
    (hm' : m ≫ t = t') {a : q.Fiber e} {b : q.Fiber d} {b₁ : q.Fiber d₁} {b₂ : q.Fiber d₂}
    {L : Functor.Fiber.fiberInclusion.obj a ⟶ Functor.Fiber.fiberInclusion.obj b₁}
    {R : Functor.Fiber.fiberInclusion.obj a ⟶ Functor.Fiber.fiberInclusion.obj b₂}
    {M : Functor.Fiber.fiberInclusion.obj a ⟶ Functor.Fiber.fiberInclusion.obj b}
    (hL : q.IsStronglyCocartesian l L) (hR : q.IsStronglyCocartesian r R)
    (hM : q.IsStronglyCocartesian m M) :
    WordProduct ((fibreWord s ht).obj b) ((fibreWord s₁ ht₁).obj b₁)
      ((fibreWord s₂ ht₂).obj b₂) where
  pair := (fibreWord s' ht').obj a
  cut := {
    left := L
    right := R
    left_s := (map_comp_eqToHom hL.toIsHomLift s₁).trans (congrArg (_ ≫ ·) hl)
    left_t := (map_comp_eqToHom hL.toIsHomLift t₁).trans ((congrArg (_ ≫ ·) hlr).trans
      (map_comp_eqToHom hR.toIsHomLift s₂).symm)
    right_t := (map_comp_eqToHom hR.toIsHomLift t₂).trans (congrArg (_ ≫ ·) hr)
    cocartesian_left := isStronglyCocartesian_map_self hL
    cocartesian_right := isStronglyCocartesian_map_self hR }
  toProduct := ⟨M, (map_comp_eqToHom hM.toIsHomLift s).trans (congrArg (_ ≫ ·) hm),
    (map_comp_eqToHom hM.toIsHomLift t).trans (congrArg (_ ≫ ·) hm')⟩
  cocartesian := isStronglyCocartesian_map_self hM

end Words

/-- **Hecke colours**: an operation to one Hecke colour takes them to the tensor product of their
pullbacks along the maps of labels. -/
theorem exists_coloursWithMaps {K : SSet.{u + 1}} {Y : FactorisationOperad.{u + 1}}
    (hY : ∀ i j j', (Y.colour i).cluster j j') (hs : ∀ i, (Y.colour i).isHecke = true)
    {J : Fin Y.index.card → Type u} (e : ∀ i, (Y.colour i).Label ≃ J i)
    (V : ∀ i, K ⟶ (QCoh (spreadPrestack X W (J i)) : SSet.{u + 1})) :
    ∃ w : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1}),
      ∀ {n : ℕ} {Z : FactorisationOperad.{u + 1}}, wholeObj.{u} n = Z →
        ∀ {E : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
          fibre (representationFamily.proj X W) (nerveEquiv.symm Z)},
        E ≫ (fibre _ _).ι = fromSpreadSheaves X W n ≫ (fibre _ _).ι →
        ∀ {f : Y ⟶ Z} {φ : ∀ i, J i → Labels.{u} n},
        (∀ i b h j, (FactorisationOperad.Hom.label f i b h j).val = (φ i (e i j)).down.val) →
        ∀ {r : ℕ} {i₀ : Fin r → Fin Y.index.card}, StrictMono i₀ →
        (∀ i, (FactorisationOperad.Hom.index f i).isSome ↔ i ∈ Set.range i₀) → ∀ {N},
          IsTensorOfSheaves
            (fun j => V (i₀ j) ≫ underlyingPullback (spreadDiagonal X W (φ (i₀ j)))) N →
              Carries (representationFamily.proj X W) f w (N ≫ E) := by
  obtain ⟨w, hw⟩ := exists_heckeColours (X := X) (W := W) hY hs e V
  refine ⟨w, fun {n Z} hZ {E} hE {f φ} hf {r i₀} hi₀ hi {N} hN => ?_⟩
  subst hZ
  obtain rfl := (cancel_mono (fibre (representationFamily.proj X W)
    (nerveEquiv.symm (wholeObj.{u} n))).ι).1 hE
  refine hw (φ := φ) (fun i h j => congrArg ULift.up (Fin.ext (hf i (0 : Fin 1) h j))) hi₀
    (fun i => Iff.trans ⟨fun h => Option.isSome_iff_exists.2 ⟨_, h⟩, fun h => ?_⟩ (hi i)) hN
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
  exact hb.trans (congrArg some (Subsingleton.elim (α := Fin 1) b 0))

/-- **A colour at all labels of a module and a step at one of them**: they are kept one by one, or
convolved. -/
theorem exists_colourAndStep {K : SSet.{u + 1}}
    {s : labelled (steps.{u + 1} 1) m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m} (hs : Hom.label s = id)
    {j : Fin (m + 1)} (hj : (operation s).act (0 : Fin 1) = some fun _ => j)
    {C N : K ⟶ (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})}
    {D : K ⟶ (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1})}
    (h : IsTensorOfSheaves ![C, D ≫ underlyingPullback (spreadDiagonal X W fun _ : Labels.{u} 0 =>
      (ULift.up j : Labels.{u} m))] N)
    {E : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W)
        (nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hE : E ≫ (fibre _ _).ι = fromSpreadSheaves X W m ≫ (fibre _ _).ι) :
    ∃ w : K ⟶ (fibre (representationFamily.proj X W)
        (nerveEquiv.symm (withModule (steps.{u + 1} 1) m)) : SSet.{u + 1}),
      Carries (representationFamily.proj X W)
        ((relabel ⋙ PlainOperator.colours).map (actOn (steps.{u + 1} 1) m)) w
          (D ≫ fromSpreadSheaves X W 0) ∧
      Carries (representationFamily.proj X W) ((relabel ⋙ PlainOperator.colours).map
        (absorb (toModuleAlone (labelled (steps.{u + 1} 1) m)))) w (C ≫ E) ∧
      Carries (representationFamily.proj X W) ((relabel ⋙ PlainOperator.colours).map (absorb s)) w
        (N ≫ E) := by
  let Y := withModule (steps.{u + 1} 1) m
  have hO : wholeObj.{u} m = withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m :=
    congrArg (FactorisationOperad.mk (FinPtd.of 1)) (funext fun i => by fin_cases i; rfl)
  obtain ⟨w, hw⟩ := exists_coloursWithMaps (X := X) (W := W) (Y := Y)
    (J := fun i => Labels.{u} (Y.colour i).size) (fun (i : Fin 2) _ _ => by
      match i with
      | 0 => trivial
      | 1 => trivial) (fun (i : Fin 2) => by
      match i with
      | 0 => rfl
      | 1 => rfl) (fun i => Equiv.ulift.symm)
    (Fin.cases (motive := fun i : Fin 2 => K ⟶ (QCoh (spreadPrestack X W
      (Labels.{u} (Y.colour i).size)) : SSet.{u + 1})) C fun _ => D)
  have hid {n : ℕ} (V : K ⟶ (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})) :
      AreNaturallyEquivalent (V ≫ underlyingPullback (spreadDiagonal X W id)) V :=
    (congrArg (AreNaturallyEquivalent · V) ((congrArg (V ≫ ·) ((congrArg _
      (spreadDiagonal_id X W)).trans (Prestack.underlyingPullback_id _))).trans
        (Category.comp_id _))).mpr (areNaturallyEquivalent_refl _)
  have hi : (WithModule.index (operation s) (1 : Fin 2)) = some 0 :=
    WithModule.index_of_act (f := operation s) (a := (0 : Fin 1)) (congrArg Option.isSome hj)
  refine ⟨w, hw (f := (relabel ⋙ PlainOperator.colours).map (actOn (steps.{u + 1} 1) m)) rfl rfl
      (φ := Fin.cases (motive := fun i : Fin 2 => Labels.{u} (Y.colour i).size → Labels.{u} 0)
        (fun _ => ULift.up 0) fun _ => id) (fun (i : Fin 2) b h j => ?_)
      (Subsingleton.strictMono fun _ : Fin 1 => (1 : Fin 2)) (fun (i : Fin 2) => ?_)
      (isTensorOfSheaves_one (hid D)),
    hw (f := (relabel ⋙ PlainOperator.colours).map
        (absorb (toModuleAlone (labelled (steps.{u + 1} 1) m)))) hO hE
      (φ := Fin.cases (motive := fun i : Fin 2 => Labels.{u} (Y.colour i).size → Labels.{u} m)
        id fun _ _ => ULift.up 0) (fun (i : Fin 2) (b : Fin 1) h j => ?_)
      (Subsingleton.strictMono fun _ : Fin 1 => (0 : Fin 2)) (fun (i : Fin 2) => ?_)
      (isTensorOfSheaves_one (hid C)),
    hw (f := (relabel ⋙ PlainOperator.colours).map (absorb s)) hO hE
      (φ := Fin.cases (motive := fun i : Fin 2 => Labels.{u} (Y.colour i).size → Labels.{u} m)
        id fun _ _ => ULift.up j) (fun (i : Fin 2) (b : Fin 1) h j' => ?_) (i₀ := id) strictMono_id
      (fun (i : Fin 2) => ?_) ?_⟩
  · match i, h with
    | 1, _ => rfl
  · match i with
    | 0 => exact ⟨(nomatch ·), fun ⟨_, h⟩ => nomatch h⟩
    | 1 => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  · obtain rfl : b = 0 := Subsingleton.elim _ _
    match i, h with
    | 0, _ => rfl
  · match i with
    | 0 => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    | 1 => exact ⟨(nomatch ·), fun ⟨_, h⟩ => nomatch h⟩
  · obtain rfl : b = 0 := Subsingleton.elim _ _
    match i with
    | 0 => exact congrArg Fin.val (congrFun ((label_eq s).symm.trans hs) j')
    | 1 =>
      have e : (operation s).act (0 : Fin 1) = some fun _ => j := hj
      exact congrArg Fin.val (congrFun (Option.get_of_eq_some _ e) j')
  · refine iff_of_true ?_ ⟨i, rfl⟩
    match i with
    | 0 => rfl
    | 1 => exact congrArg Option.isSome hi
  · refine (congrArg (fun F => IsTensorOfSheaves F N) (funext fun (i : Fin 2) => ?_)).mp h
    match i with
    | 0 => exact (congrArg (C ≫ ·) ((congrArg _ (spreadDiagonal_id X W)).trans
        (Prestack.underlyingPullback_id _))).trans (Category.comp_id _) |>.symm
    | 1 => rfl

/-- A carried object has a cocartesian arrow to its end. -/
theorem exists_stronglyCocartesian_of_carries {D : Type (u + 1)} [Category.{0} D]
    {A : SSet.{u + 1}} {p : A ⟶ nerve D} (hp : InnerFibration p) {d o : D} {f : d ⟶ o}
    {B : SSet.{u + 1}} {P : B ⟶ (fibre p (nerveEquiv.symm o) : SSet.{u + 1})} {b : B _⦋0⦌}
    {g : Δ[0] ⟶ (fibre p (nerveEquiv.symm d) : SSet.{u + 1})}
    (h : Carries p f g (SSet.const b ≫ P)) (x : hoFunctor.obj (Δ[0] : SSet.{u + 1})) :
    ∃ φ : Functor.Fiber.fiberInclusion.obj ((mapHo g ⋙ fibreToFiber p _).obj x) ⟶
      Functor.Fiber.fiberInclusion.obj ((mapHo P ⋙ fibreToFiber p _).obj (hoObj b)),
        (indexFunctor p).IsStronglyCocartesian f φ := by
  obtain ⟨σ, hσ⟩ := h.exists_natTrans_fibreToFiber hp
  have e : mapHo (SSet.const b ≫ P : (Δ[0] : SSet.{u + 1}) ⟶ _) =
      (Functor.const _).obj (hoObj b) ⋙ mapHo P :=
    (InfinityCat.SegalFibration.mapHo_comp _ _).trans
      (congrArg (· ⋙ mapHo P) (mapHomotopyCategory_const b))
  have key : ∀ F, F = (Functor.const _).obj (hoObj b) ⋙ mapHo P →
      (∃ φ : Functor.Fiber.fiberInclusion.obj ((mapHo g ⋙ fibreToFiber p _).obj x) ⟶
        Functor.Fiber.fiberInclusion.obj ((F ⋙ fibreToFiber p _).obj x),
          (indexFunctor p).IsStronglyCocartesian f φ) →
      ∃ φ : Functor.Fiber.fiberInclusion.obj ((mapHo g ⋙ fibreToFiber p _).obj x) ⟶
        Functor.Fiber.fiberInclusion.obj ((mapHo P ⋙ fibreToFiber p _).obj (hoObj b)),
          (indexFunctor p).IsStronglyCocartesian f φ := by
    rintro _ rfl h
    exact h
  exact key _ e ⟨σ.app x, hσ x⟩

/-- **One step after a colour at all labels** of a module acts as their tensor product. -/
theorem nonempty_wordProduct_step
    {s : labelled (steps.{u + 1} 1) m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m} (hs : Hom.label s = id)
    {j : Fin (m + 1)} (hj : (operation s).act (0 : Fin 1) = some fun _ => j)
    {P : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {P₁ : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (steps.{u + 1} 1) m))}
    (hP₁ : P₁ ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W 0 ≫ (fibre _ _).ι)
    (ht : ForgetsColours m (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
    (ht₁ : ForgetsColours m (toModuleAlone (labelled (steps.{u + 1} 1) m)))
    {A C : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {D : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass A = sheafClass C * pullbackClass (spreadDiagonal X W fun _ : Labels.{u} 0 =>
      (ULift.up j : Labels.{u} m)) (sheafClass D)) :
    let w := (mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    Nonempty (WordProduct (w.obj (hoObj A))
      (((mapHo P₁ ⋙ fibreToFiber _ _) ⋙ fibreWord s ht₁).obj (hoObj D)) (w.obj (hoObj C))) := by
  intro w
  have hR := isCoCartesianFibration_representationFamily X W
  let p := pullback.snd (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours))
  have sp : IsPullback (pullback.fst _ _) p (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)) := .of_hasPullback _ _
  have hp : IsCoCartesianFibration p := .of_isPullback sp hR
  obtain ⟨E, hE⟩ : ∃ E : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W)
        (nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m)),
      E ≫ (fibre _ _).ι = fromSpreadSheaves X W m ≫ (fibre _ _).ι := by
    obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback sp
      (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))
      (v := nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m)) (ComposableArrows.ext₀ rfl)
    exact ⟨P ≫ c.hom, by rw [Category.assoc, hc]; exact hP⟩
  have hT : IsTensorOfSheaves ![(SSet.const C : (Δ[0] : SSet.{u + 1}) ⟶ _), SSet.const D ≫
      underlyingPullback (spreadDiagonal X W fun _ : Labels.{u} 0 => (ULift.up j : Labels.{u} m))]
        (SSet.const A) := by
    rw [SSet.const_comp]
    exact isTensorOfSheaves_const (h.trans (congrArg (_ * ·) (pullbackClass_sheafClass _ _)))
  obtain ⟨v, h₁, h₂, h₃⟩ := exists_colourAndStep hs hj hT hE
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback sp
    (s := nerveEquiv.symm (labelled (withModule (steps.{u + 1} 1) m) m))
    (v := nerveEquiv.symm (withModule (steps.{u + 1} 1) m)) (ComposableArrows.ext₀ rfl)
  have hv : (v ≫ c.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ = v ≫ (fibre _ _).ι := by
    rw [Category.assoc, ← hc, c.inv_hom_id_assoc]
  have hPE (g : (Δ[0] : SSet.{u + 1}) ⟶ QCoh (spreadPrestack X W (Labels.{u} m))) :
      (g ≫ P) ≫ (fibre _ _).ι ≫ pullback.fst _ _ = (g ≫ E) ≫ (fibre _ _).ι := by
    rw [Category.assoc, Category.assoc, hE]
    exact congrArg (g ≫ ·) hP
  have hPD (g : (Δ[0] : SSet.{u + 1}) ⟶ QCoh (spreadPrestack X W (Labels.{u} 0))) :
      (g ≫ P₁) ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
        (g ≫ fromSpreadSheaves X W 0) ≫ (fibre _ _).ι :=
    (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hP₁).trans (Category.assoc _ _ _).symm)
  let x : hoFunctor.obj (Δ[0] : SSet.{u + 1}) := hoObj (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})))
  obtain ⟨L, hL⟩ := exists_stronglyCocartesian_of_carries hp.1
    (Carries.of_isPullback_of_heq sp hR (f := actOn (steps.{u + 1} 1) m) rfl rfl HEq.rfl hv
      (hPD _) h₁) x
  obtain ⟨R, hR'⟩ := exists_stronglyCocartesian_of_carries hp.1
    (Carries.of_isPullback_of_heq sp hR
      (f := absorb (toModuleAlone (labelled (steps.{u + 1} 1) m))) rfl rfl HEq.rfl hv (hPE _) h₂) x
  obtain ⟨M, hM⟩ := exists_stronglyCocartesian_of_carries hp.1
    (Carries.of_isPullback_of_heq sp hR (f := absorb s) rfl rfl HEq.rfl hv (hPE _) h₃) x
  exact ⟨wordProductOfParts ht ht₁ ht
    (t' := toModuleAlone (labelled (withModule (steps.{u + 1} 1) m) m)) ⟨_, rfl⟩ rfl
    (absorb_comp_actOn (toModuleAlone (labelled (steps.{u + 1} 1) m))).symm
    (absorb_comp_toModuleAlone_of_label (toModuleAlone (labelled (steps.{u + 1} 1) m)) rfl)
    (absorb_comp_actOn s) (absorb_comp_toModuleAlone_of_label s hs) hL hR' hM⟩

/-- **Induction over the labels**: what holds for the unit and is kept by every step holds for the
products of values at the labels. -/
theorem of_steps
    {s : Fin (m + 1) → (labelled (steps.{u + 1} 1) m ⟶ labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)}
    (hs : ∀ j, Hom.label (s j) = id)
    (hj : ∀ j, (operation (s j)).act (0 : Fin 1) = some fun _ => j)
    {P : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {P₁ : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (steps.{u + 1} 1) m))}
    (hP₁ : P₁ ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W 0 ≫ (fibre _ _).ι)
    (ht : ForgetsColours m (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
    (ht₁ : ForgetsColours m (toModuleAlone (labelled (steps.{u + 1} 1) m)))
    {v : Labels.{u} m → SheafClasses W}
    {R : Word (indexFunctor (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)
        (ForgetsColours m) → Prop}
    (h₀ : ∀ A : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌, sheafClass A = 1 →
      R (((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj
        (hoObj A)))
    (h₁ : ∀ (j : Fin (m + 1)) (D : (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌),
      sheafClass D = pullbackClass (entryValue X W ⟨0⟩) (v ⟨j⟩) → ∀ U V,
        Nonempty (WordProduct V (((mapHo P₁ ⋙ fibreToFiber _ _) ⋙ fibreWord (s j) ht₁).obj
          (hoObj D)) U) → R U → R V)
    {A : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hA : sheafClass A = ∏ i, pullbackClass (entryValue X W i) (v i)) :
    R (((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj
      (hoObj A)) := by
  classical
  suffices H : ∀ (F : Finset (Labels.{u} m))
      (A : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌),
      sheafClass A = ∏ i ∈ F, pullbackClass (entryValue X W i) (v i) →
        R (((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj
          (hoObj A)) from H _ A hA
  intro F
  induction F using Finset.induction with
  | empty => exact fun A hA => h₀ A hA
  | insert i F hi ih =>
    intro A hA
    obtain ⟨C, hC⟩ := exists_sheafClass_eq (∏ i ∈ F, pullbackClass (entryValue X W i) (v i))
    obtain ⟨D, hD⟩ := exists_sheafClass_eq
      (pullbackClass (entryValue X W (ULift.up 0 : Labels.{u} 0)) (v i))
    refine h₁ i.down D hD _ _ (nonempty_wordProduct_step (hs _) (hj _) hP hP₁ ht ht₁ ?_) (ih C hC)
    rw [hA, Finset.prod_insert hi, hC, hD, mul_comm, pullbackClass_pullbackClass,
      spreadDiagonal_entryValue]

end SatakeTheory.CoarseFunctor

end
