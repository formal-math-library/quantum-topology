import Canon.Lemmas.CategoryTheory.Monoidal.StrictPullback
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.FibreVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormPairing

/-!
# Nilpotent sections on other families

A section of an associated object acts on the others.  The pullback of its action is the action of
the pulled back section.  So a section that acts nilpotently on one family does so on another family
with the same values.

## Main results

* `SatakeTheory.MainEquivalence.map_sectionMap_comp`: pullbacks of the action.
* `SatakeTheory.MainEquivalence.isNilpotent_map_sectionMap`: nilpotent sections.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- Conjugate endomorphisms are nilpotent together. -/
theorem isNilpotent_iff_of_comp_eq {C : Type*} [Category* C] [Preadditive C] {X Y : C} {f : End X}
    {g : End Y} (e : X ≅ Y) (h : f ≫ e.hom = e.hom ≫ g) : IsNilpotent f ↔ IsNilpotent g := by
  have h' : g ≫ e.inv = e.inv ≫ f := by
    rw [Iso.eq_inv_comp, ← assoc, ← h, assoc, e.hom_inv_id, comp_id]
  refine ⟨fun ⟨n, hn⟩ => ⟨n, (cancel_epi e.hom).1 ((IntegralRep.pow_comp_eq h n).symm.trans ?_)⟩,
    fun ⟨n, hn⟩ => ⟨n, (cancel_epi e.inv).1 ((IntegralRep.pow_comp_eq h' n).symm.trans ?_)⟩⟩ <;>
  exact (congrArg (· ≫ _) hn).trans (Limits.zero_comp.trans Limits.comp_zero.symm)

variable {𝒮 : Type*} [Category* 𝒮] {𝒜 : 𝒮 → Type*} [∀ A, Category* (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {A : Type*}
  [Category* A] [MonoidalCategory A] {B T T' : 𝒮} {W : A ⥤ 𝒜 B} [W.Monoidal] {N V V' : A}

/-- The pullback of the action of a section. -/
theorem map_sectionMap_comp {q : T' ⟶ T} {m : T ⟶ B} {m' : T' ⟶ B} (w : q ≫ m = m')
    (u : 𝟙_ (𝒜 T) ⟶ (F.map m).obj (W.obj N)) (t : N ⊗ V ⟶ V') :
    (F.map q).map (sectionMap (W := W ⋙ F.map m) u t) ≫ (F.comp w).hom.app (W.obj V') =
      (F.comp w).hom.app (W.obj V) ≫ sectionMap (W := W ⋙ F.map m') (restrictVector F w u) t := by
  let e : (W ⋙ F.map m) ⋙ F.map q ⟶ W ⋙ F.map m' :=
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft W (F.comp w).hom
  have he (M : A) : e.app M = (F.comp w).hom.app (W.obj M) := id_comp _
  have h := sectionMap_comp_app (W := (W ⋙ F.map m) ⋙ F.map q) (ε (F.map q) ≫ (F.map q).map u) t e
  rw [he, he, he] at h
  refine (congrArg (· ≫ (F.comp w).hom.app (W.obj V'))
    (map_sectionMap (W := W ⋙ F.map m) u t (F.map q))).trans (h.trans ?_)
  rw [restrictVector, assoc]

variable [∀ A, Preadditive (𝒜 A)] {S Y Z Q Z' P : 𝒮} {σ : S ⟶ Z} {τ : Y ⟶ Q} {ρ : S ⟶ Y}
  {ρ' : Z ⟶ Q} {r : Q ⟶ B} {g : Z' ⟶ Z} {m : Z' ⟶ B} {p : P ⟶ S} {q : P ⟶ Z'}

/-- **A section that acts nilpotently on one family** does so on another one with the same values.
Both families are restrictions of one section `s`. -/
theorem isNilpotent_map_sectionMap (hF : F.IsStrict) (h₁ : ρ ≫ τ = σ ≫ ρ') (h₂ : g ≫ ρ' ≫ r = m)
    (h₃ : q ≫ g = p ≫ σ) [(F.map p).PreservesZeroMorphisms]
    (s : 𝟙_ _ ⟶ (F.map ρ').obj ((F.map r).obj (W.obj N))) (t : N ⊗ V ⟶ V)
    {x : (F.map σ).obj ((F.map ρ').obj ((F.map r).obj (W.obj N))) ⟶
      (F.map ρ).obj ((F.map τ).obj ((F.map r).obj (W.obj N)))} (hx : ∃ e, x = eqToHom e)
    (h : IsNilpotent (End.of (sectionMap (W := F.map ρ) ((ε (F.map σ) ≫ (F.map σ).map s) ≫ x)
      (μ (W ⋙ F.map r ⋙ F.map τ) N V ≫ (W ⋙ F.map r ⋙ F.map τ).map t)))) :
    IsNilpotent (End.of ((F.map q).map (sectionMap (W := W ⋙ F.map m)
      (restrictVector F h₂ (s ≫ (F.comp rfl).hom.app (W.obj N))) t))) := by
  have w₀ : q ≫ m = p ≫ σ ≫ ρ' ≫ r := by rw [← h₂, ← assoc, h₃, assoc]
  have w₁ : ρ ≫ τ ≫ r = σ ≫ ρ' ≫ r := by rw [← assoc, h₁, assoc]
  let u := s ≫ (F.comp rfl).hom.app (W.obj N)
  let v := restrictVector F (rfl : σ ≫ ρ' ≫ r = _) u
  have hv : restrictVector F w₀ (restrictVector F h₂ u) =
      restrictVector F (rfl : p ≫ σ ≫ ρ' ≫ r = _) v :=
    (restrictVector_restrictVector F h₃ h₂ w₀ (assoc _ _ _) u).trans
      (restrictVector_restrictVector F rfl rfl rfl (assoc _ _ _) u).symm
  let Ω := W ⋙ F.map r ⋙ F.map τ
  let e : Ω ⋙ F.map ρ ≅ W ⋙ F.map (σ ≫ ρ' ≫ r) :=
    Functor.associator W _ _ ≪≫ Functor.isoWhiskerLeft W (Functor.associator _ _ _ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (F.comp rfl) _ ≪≫ F.comp w₁)
  have he (M : A) : e.hom.app M = (F.map ρ).map ((F.comp rfl).hom.app (W.obj M)) ≫
      (F.comp w₁).hom.app (W.obj M) := by
    simp only [e, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Iso.symm_hom, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, id_comp]
    exact id_comp _
  have : NatTrans.IsMonoidal e.hom := by
    simp only [e, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Iso.symm_hom]
    infer_instance
  have hs : ((ε (F.map σ) ≫ (F.map σ).map s) ≫ x) ≫ e.hom.app N = v := by
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, h₁⟩ := hF (rfl : τ ≫ r = _) (W.obj N)
    obtain ⟨_, h₂⟩ := hF w₁ (W.obj N)
    obtain ⟨_, h₃⟩ := hF (rfl : ρ' ≫ r = _) (W.obj N)
    obtain ⟨_, h₄⟩ := hF (rfl : σ ≫ ρ' ≫ r = _) (W.obj N)
    simp only [he, h₁, h₂, v, u, restrictVector]
    rw [h₃, h₄]
    simp [eqToHom_map]
  obtain ⟨n, hn⟩ : IsNilpotent (End.of (sectionMap (W := W ⋙ F.map (σ ≫ ρ' ≫ r)) v t)) := by
    refine (isNilpotent_iff_of_comp_eq (e.app V) ?_).1 h
    have h₀ (s' : 𝟙_ (𝒜 S) ⟶ (F.map ρ).obj (Ω.obj N)) :
        sectionMap (W := F.map ρ) s' (μ Ω N V ≫ Ω.map t) = sectionMap (W := Ω ⋙ F.map ρ) s' t := by
      simp only [sectionMap, Functor.map_comp, comp_μ, assoc, Functor.comp_map]
      rfl
    rw [← hs]
    exact (congrArg (· ≫ e.hom.app V) (h₀ _)).trans (sectionMap_comp_app _ t e.hom)
  refine (isNilpotent_iff_of_comp_eq ((F.comp w₀).app (W.obj V))
    (map_sectionMap_comp w₀ (restrictVector F h₂ u) t)).2 ?_
  rw [hv]
  exact (isNilpotent_iff_of_comp_eq ((F.comp rfl).app (W.obj V)) (map_sectionMap_comp rfl v t)).1
    ⟨n, (map_pow (Functor.mapEnd _ (F.map p)) _ n).symm.trans
      ((congrArg (F.map p).map hn).trans ((F.map p).map_zero _ _))⟩

end SatakeTheory.MainEquivalence

end
