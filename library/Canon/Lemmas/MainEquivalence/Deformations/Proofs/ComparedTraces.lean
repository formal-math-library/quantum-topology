import Canon.Lemmas.MainEquivalence.Deformations.PulledSections
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.FibreVectors

/-!
# Traces along squares of pullbacks

Let `q` and `q₀` be maps of a square of `ι'` and `ι`, where `q` has an equivalence as pullback and
`q₀` a faithful one.  If the traces of a vector with coefficients vanish along `ι'`, they vanish
along `ι`.

## Main results

* `SatakeTheory.MainEquivalence.coefficientTrace_eq_zero_of_square`
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {𝒮 : Type*} [Category* 𝒮] {𝒜 : 𝒮 → Type*} [∀ A, Category* (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {B S O O₀ O' O₀' : 𝒮} {ι : O₀ ⟶ O} {ι' : O₀' ⟶ O'} {q : O' ⟶ O} {q₀ : O₀' ⟶ O₀}
  (hq : ι' ≫ q = q₀ ≫ ι)

/-- Natural maps with coefficients along a square. -/
theorem exists_pulled_coefficients [(F.map q).IsEquivalence] {L : 𝒜 O₀}
    (κ : F.map ι ⟶ F.map ι ⋙ tensorRight L) :
    ∃ κ' : F.map ι' ⟶ F.map ι' ⋙ tensorRight ((F.map q₀).obj L), ∀ M,
      ((F.comp rfl).hom.app M ≫ (F.comp hq).inv.app M) ≫ κ'.app ((F.map q).obj M) =
        withCoefficients (F.map q₀) (κ.app M) (𝟙 _) ≫
          ((F.comp rfl).hom.app M ≫ (F.comp hq).inv.app M) ▷ _ := by
  let c : F.map ι ⋙ F.map q₀ ≅ F.map q ⋙ F.map ι' := F.comp rfl ≪≫ (F.comp hq).symm
  let d : F.map q ⋙ F.map ι' ⟶ F.map q ⋙ F.map ι' ⋙ tensorRight ((F.map q₀).obj L) :=
    { app M := c.inv.app M ≫ withCoefficients (F.map q₀) (κ.app M) (𝟙 _) ≫ c.hom.app M ▷ _
      naturality M N f := by
        have h : (F.map ι).map f ≫ κ.app N = κ.app M ≫ (F.map ι).map f ▷ L := κ.naturality f
        have h₁ : (F.map ι').map ((F.map q).map f) ≫ c.inv.app N =
            c.inv.app M ≫ (F.map q₀).map ((F.map ι).map f) := c.inv.naturality f
        have h₂ : (F.map q₀).map ((F.map ι).map f) ≫ c.hom.app N =
            c.hom.app M ≫ (F.map ι').map ((F.map q).map f) := c.hom.naturality f
        change (F.map ι').map ((F.map q).map f) ≫ c.inv.app N ≫ _ = (c.inv.app M ≫ _ ≫ _) ≫
          (F.map ι').map ((F.map q).map f) ▷ _
        have h₃ : (F.map q₀).map ((F.map ι).map f) ≫ withCoefficients (F.map q₀) (κ.app N) (𝟙 _) =
            withCoefficients (F.map q₀) (κ.app M) (𝟙 _) ≫
              (F.map q₀).map ((F.map ι).map f) ▷ (F.map q₀).obj L :=
          (map_comp_withCoefficients _ _ _ _).trans ((congrArg (withCoefficients _ · _) h).trans
            (withCoefficients_comp_whiskerRight _ _ _ _).symm)
        rw [reassoc_of% h₁, assoc, assoc, ← comp_whiskerRight, ← h₂, comp_whiskerRight,
          reassoc_of% h₃] }
  obtain ⟨κ', hκ'⟩ := ((Functor.whiskeringLeft _ _ _).obj (F.map q)).map_surjective d
  refine ⟨κ', fun M => ?_⟩
  have h : κ'.app ((F.map q).obj M) = _ := NatTrans.congr_app hκ' M
  rw [h]
  exact c.hom_inv_id_app_assoc M _

/-- Associated objects along a square. -/
theorem exists_square_iso {A : Type*} [Category* A] [MonoidalCategory A] (W : A ⥤ 𝒜 B) [W.Monoidal]
    {g : O ⟶ B} {g' : O' ⟶ B} (hg : q ≫ g = g') :
    ∃ θ : (W ⋙ F.map g ⋙ F.map ι) ⋙ F.map q₀ ≅ W ⋙ F.map g' ⋙ F.map ι',
      NatTrans.IsMonoidal θ.hom ∧ ∀ V, θ.hom.app V =
        ((F.comp rfl).hom.app ((F.map g).obj (W.obj V)) ≫
          (F.comp hq).inv.app ((F.map g).obj (W.obj V))) ≫
            (F.map ι').map ((F.comp hg).hom.app (W.obj V)) := by
  let c : F.map ι ⋙ F.map q₀ ≅ F.map q ⋙ F.map ι' := F.comp rfl ≪≫ (F.comp hq).symm
  have : NatTrans.IsMonoidal c.hom :=
    inferInstanceAs (NatTrans.IsMonoidal ((F.comp rfl).hom ≫ (F.comp hq).inv))
  refine ⟨Functor.associator W (F.map g ⋙ F.map ι) (F.map q₀) ≪≫ Functor.isoWhiskerLeft W
    (Functor.associator (F.map g) (F.map ι) (F.map q₀) ≪≫ Functor.isoWhiskerLeft (F.map g) c ≪≫
      (Functor.associator (F.map g) (F.map q) (F.map ι')).symm ≪≫
        Functor.isoWhiskerRight (F.comp hg) (F.map ι')), inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator W (F.map g ⋙ F.map ι) (F.map q₀)).hom ≫ Functor.whiskerLeft W
      ((Functor.associator (F.map g) (F.map ι) (F.map q₀)).hom ≫
        Functor.whiskerLeft (F.map g) c.hom ≫
          (Functor.associator (F.map g) (F.map q) (F.map ι')).inv ≫
            Functor.whiskerRight (F.comp hg).hom (F.map ι')))), fun V => ?_⟩
  simp [c]

variable {g : O ⟶ B} {g' : O' ⟶ B} {m : S ⟶ B} {u : O₀ ⟶ S} {u' : O₀' ⟶ S}

/-- Restrictions of vectors along a square. -/
theorem restrictVector_pullbackSquare (hg : q ≫ g = g') (hu : u ≫ m = ι ≫ g)
    (hu' : u' ≫ m = ι' ≫ g') (w : q₀ ≫ ι ≫ g = ι' ≫ g') {X : 𝒜 B} {s : 𝟙_ _ ⟶ (F.map m).obj X}
    (hs : restrictVector F w (restrictVector F hu s) = restrictVector F hu' s) :
    (ε (F.map q₀) ≫ (F.map q₀).map (restrictVector F hu s ≫ (F.comp rfl).inv.app X)) ≫
        ((F.comp rfl).hom.app ((F.map g).obj X) ≫ (F.comp hq).inv.app ((F.map g).obj X)) ≫
          (F.map ι').map ((F.comp hg).hom.app X) =
      restrictVector F hu' s ≫ (F.comp rfl).inv.app X := by
  have w' : (q₀ ≫ ι) ≫ g = ι' ≫ g' := (assoc _ _ _).trans w
  have h₁ := F.comp_assoc hq hg rfl w' X
  have h₂ := F.comp_assoc (rfl : q₀ ≫ ι = _) (rfl : ι ≫ g = _) w w' X
  have h₃ : (F.map q₀).map ((F.comp (rfl : ι ≫ g = _)).inv.app X) ≫
      (F.map q₀).map ((F.comp (rfl : ι ≫ g = _)).hom.app X) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [← cancel_mono ((F.comp (rfl : ι' ≫ g' = _)).hom.app X), ← hs]
  simp only [assoc, Functor.map_comp, Iso.inv_hom_id_app, h₁, Iso.inv_hom_id_app_assoc]
  rw [← h₂, reassoc_of% h₃]
  exact (comp_id _).symm

include hq in
/-- **Traces along a square.** -/
theorem coefficientTrace_eq_zero_of_square [(F.map q).IsEquivalence] [(F.map q₀).Faithful]
    [Preadditive (𝒜 O₀)] [Preadditive (𝒜 O₀')] [(F.map q₀).PreservesZeroMorphisms]
    (hg : q ≫ g = g') (hu : u ≫ m = ι ≫ g) (hu' : u' ≫ m = ι' ≫ g')
    (w : q₀ ≫ ι ≫ g = ι' ≫ g') {A : Type*} [Category* A] [MonoidalCategory A] {W : A ⥤ 𝒜 B}
    [W.Monoidal] {N V : A} {s : 𝟙_ _ ⟶ (F.map m).obj (W.obj N)}
    (hs : restrictVector F w (restrictVector F hu s) = restrictVector F hu' s) (t : N ⊗ V ⟶ V)
    (h : ∀ {L : 𝒜 O₀'} (κ : F.map ι' ⟶ F.map ι' ⋙ tensorRight L) (Y : 𝒜 O₀')
      [ExactPairing ((W ⋙ F.map g' ⋙ F.map ι').obj V) Y],
      coefficientTrace Y (sectionMap (W := W ⋙ F.map g' ⋙ F.map ι')
        (restrictVector F hu' s ≫ (F.comp rfl).inv.app _) t ≫ κ.app _) = 0)
    {L : 𝒜 O₀} (κ : F.map ι ⟶ F.map ι ⋙ tensorRight L) (Y : 𝒜 O₀)
    [ExactPairing ((W ⋙ F.map g ⋙ F.map ι).obj V) Y] :
    coefficientTrace Y (sectionMap (W := W ⋙ F.map g ⋙ F.map ι)
      (restrictVector F hu s ≫ (F.comp rfl).inv.app _) t ≫ κ.app _) = 0 := by
  obtain ⟨κ', hκ'⟩ := exists_pulled_coefficients F hq κ
  obtain ⟨θ, _, hθ⟩ := exists_square_iso F hq W hg
  let M := (F.map g).obj (W.obj V)
  let f := sectionMap (W := W ⋙ F.map g ⋙ F.map ι)
    (restrictVector F hu s ≫ (F.comp rfl).inv.app _) t
  let e : (F.map q₀).obj ((W ⋙ F.map g ⋙ F.map ι).obj V) ≅ (W ⋙ F.map g' ⋙ F.map ι').obj V :=
    θ.app V
  let := Functor.Monoidal.mapExactPairing (F.map q₀) ((W ⋙ F.map g ⋙ F.map ι).obj V) Y
  let := exactPairingCongrLeft (Y := (F.map q₀).obj Y) e.symm
  have h₁ : coefficientTrace ((F.map q₀).obj Y)
      (withCoefficients (F.map q₀) (f ≫ κ.app M) (𝟙 _)) = 0 := by
    refine (coefficientTrace_eq_of_iso _ ((F.map q₀).obj Y) e ?_).trans (h κ' _)
    have h₃ := (congrArg (· ≫ θ.hom.app V) (map_sectionMap (W := W ⋙ F.map g ⋙ F.map ι)
      (restrictVector F hu s ≫ (F.comp rfl).inv.app _) t (F.map q₀))).trans
        (sectionMap_comp_app _ t θ.hom)
    rw [hθ N, restrictVector_pullbackSquare F hq hg hu hu' w hs] at h₃
    have h₄ : κ'.app ((F.map q).obj M) ≫ (F.map ι').map ((F.comp hg).hom.app (W.obj V)) ▷ _ =
        (F.map ι').map ((F.comp hg).hom.app (W.obj V)) ≫ κ'.app ((F.map g').obj (W.obj V)) :=
      (κ'.naturality _).symm
    have h₅ : withCoefficients (F.map q₀) (κ.app M) (𝟙 _) ≫ e.hom ▷ _ =
        e.hom ≫ κ'.app ((F.map g').obj (W.obj V)) := by
      have he : e.hom = _ := hθ V
      rw [he, comp_whiskerRight, ← reassoc_of% hκ' M, h₄, assoc, assoc]
    rw [← map_comp_withCoefficients, assoc, h₅]
    exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans (assoc _ _ _))
  have h₂ := coefficientTrace_withCoefficients (F.map q₀) Y (f ≫ κ.app M) (𝟙 _)
  refine (F.map q₀).map_injective ((cancel_epi (ε (F.map q₀))).1 ?_)
  rw [Functor.map_zero, Limits.comp_zero, ← h₁, h₂, comp_id]

end SatakeTheory.MainEquivalence
