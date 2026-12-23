import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.CoveredFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.LocalSystems
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.MarkedColours
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.OpenValues

/-!
# Linear functions and their integral over the curve

Functions on a prestack `Z` over `B`, linear in a sheaf `N` on `B`, are functions on the local
systems with values in `Z`, linear in the integral of `N` over the curve.  Their values at a point
`x` of the curve are the restrictions to the fibre of the integral at `x`.

## Main definition

* `MainEquivalence.insertSheaf x η`: the fibre at `x` in the integral of a sheaf.

## Main results

* `MainEquivalence.restrictFunctions_functionPower`: restriction of powers of functions.
* `MainEquivalence.map_comp_eq_restrictFunctions`: restriction along a section.
* `MainEquivalence.map_insertSheaf_comp`: the values at `x`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence SatakeTheory.Tori BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section

variable {R' R Y T : Prestack k} {m : R' ⟶ R} {r : R ⟶ Y} {g : R' ⟶ T} {s : T ⟶ Y}
  (w : m ≫ r = g ≫ s)

/-- **Restriction of powers** of functions. -/
theorem restrictFunctions_functionPower {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟]
    (Ψ : 𝒟 ⥤ sheafColours Y) [Ψ.Monoidal] {l : 𝒟} (φ : (Ψ ⋙ colourPullback r).obj l ⟶ 𝟙_ _)
    (n : ℕ) : restrictFunctions w (M := Ψ.obj (tensorPow l n))
      (functionPower (Ψ ⋙ colourPullback r) φ n) =
        functionPower ((Ψ ⋙ colourPullback s) ⋙ colourPullback g)
          (restrictFunctions w (M := Ψ.obj l) φ) n := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square w
  let θ : (Ψ ⋙ colourPullback r) ⋙ colourPullback m ≅ (Ψ ⋙ colourPullback s) ⋙ colourPullback g :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ e ≪≫ (Functor.associator _ _ _).symm
  have : NatTrans.IsMonoidal θ.hom := by
    dsimp only [θ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  have h (K : 𝒟) (α : (Ψ ⋙ colourPullback r).obj K ⟶ 𝟙_ _) :
      restrictFunctions w (M := Ψ.obj K) α = θ.inv.app K ≫ (colourPullback m).map α ≫ η _ := by
    rw [← inv_app_comp_eq_restrictFunctions w he]
    simp [θ]
  rw [h, h, ← functionPower_comp, ← app_comp_functionPower θ.inv]

end

/-- Arrows that a functor `A` computes, with an arrow out of their target. -/
theorem map_comp_eq_of_section {𝒬 𝒮 𝒮' : Type*} [Category* 𝒬] [Category* 𝒮] [Category* 𝒮']
    {A : 𝒬 ⥤ 𝒮} {G : 𝒮' ⥤ 𝒮} {X Y I : 𝒬} {U C : 𝒮'} {I' : 𝒮} {i : A.obj I ⟶ I'} {m : X ⟶ Y}
    {ρ : Y ⟶ I} {α : X ⟶ I} (H : m ≫ ρ = α) {e : U ⟶ C} {h₁ : A.obj Y = G.obj C}
    {h₂ : G.obj U = A.obj X} (h : G.map e = eqToHom h₂ ≫ A.map m ≫ eqToHom h₁) {γ : G.obj C ⟶ I'}
    (h' : A.map ρ ≫ i = eqToHom h₁ ≫ γ) : G.map e ≫ γ = eqToHom h₂ ≫ A.map α ≫ i := by
  rw [h, Category.assoc, Category.assoc, ← h', ← H, A.map_comp, Category.assoc]

/-- Restrictions along squares with the same map to the source of the functions. -/
theorem eqToHom_comp_restrictFunctions_eq {R' R Y T T' : Prestack k} {m : R' ⟶ R} {r : R ⟶ Y}
    {g : R' ⟶ T} {s : T ⟶ Y} (w : m ≫ r = g ≫ s) {g' : R' ⟶ T'} {s' : T' ⟶ Y} (w' : m ≫ r = g' ≫ s')
    {M : sheafColours Y} {α : (colourPullback r).obj M ⟶ 𝟙_ _}
    (h : (colourPullback g').obj ((colourPullback s').obj M) =
      (colourPullback g).obj ((colourPullback s).obj M)) :
    eqToHom h ≫ restrictFunctions w α = restrictFunctions w' α :=
  eqToHom_trans_assoc _ _ _

section

variable {S S' P P' : Prestack k} {c : S ⟶ P} {q : P ⟶ S} {q' : P' ⟶ S'} {g : S ⟶ S'} {p : P ⟶ P'}

/-- Functions on a base, from a product and back along a section. -/
theorem map_restrictFunctions_section (w : q ≫ g = p ≫ q') (hc : c ≫ q = 𝟙 S) {C : sheafColours S'}
    (γ : (colourPullback g).obj C ⟶ 𝟙_ _) (h : (colourPullback c).obj ((colourPullback p).obj
      ((colourPullback q').obj C)) = (colourPullback g).obj C) :
    (colourPullback c).map (restrictFunctions w γ) ≫ η (colourPullback c) = eqToHom h ≫ γ := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_id hc
  have h₁ : (colourPullback c).map (η (colourPullback q)) ≫ η (colourPullback c) =
      e.hom.app (𝟙_ _) := by
    rw [← cancel_epi (ε (colourPullback q ⋙ colourPullback c)),
      NatTrans.IsMonoidal.unit (τ := e.hom)]
    exact Functor.Monoidal.ε_η (colourPullback q ⋙ colourPullback c)
  have h₂ : (colourPullback c).map ((colourPullback q).map γ) ≫ e.hom.app (𝟙_ _) =
    e.hom.app ((colourPullback g).obj C) ≫ γ := e.hom.naturality γ
  have h₃ : (colourPullback p).obj ((colourPullback q').obj C) =
    (colourPullback q).obj ((colourPullback g).obj C) := (colourPullback_obj_eq w C).symm
  have hx := restrictFunctions_eq w γ h₃
  generalize restrictFunctions w γ = x at hx ⊢
  generalize (colourPullback p).obj ((colourPullback q').obj C) = D at *
  subst h₃
  rw [eqToHom_refl, Category.id_comp] at hx
  rw [hx, Functor.map_comp, Category.assoc, h₁, h₂, he]

variable {B Z : Prestack k} {c' : S' ⟶ P'} {v : P ⟶ Z} {v' : P' ⟶ B} {f : Z ⟶ B} {u : S ⟶ Z}
  {u' : S' ⟶ B} {N : sheafColours B} {C : sheafColours S'}
  {m : (colourPullback v').obj N ⟶ (colourPullback q').obj C} {α : (colourPullback f).obj N ⟶ 𝟙_ _}
  {γ : (colourPullback g).obj C ⟶ 𝟙_ _}

/-- **Restriction along a section** of functions on a product. -/
theorem map_comp_eq_restrictFunctions (w : q ≫ g = p ≫ q') (hc : c ≫ q = 𝟙 S)
    (hp : c ≫ p = g ≫ c') (w' : v ≫ f = p ≫ v') (hu : c ≫ v = u) (w'' : u ≫ f = g ≫ u')
    (H : (colourPullback p).map m ≫ restrictFunctions w γ = restrictFunctions w' α)
    {e : (colourPullback u').obj N ⟶ C}
    (he : ∃ h h', e = eqToHom h ≫ (colourPullback c').map m ≫ eqToHom h') :
    (colourPullback g).map e ≫ γ = restrictFunctions w'' α := by
  obtain ⟨h, h', he⟩ := he
  have hF := Functor.congr_hom (colourPullback_square hp).symm m
  simp only [Functor.comp_map] at hF
  have h₁ : (colourPullback c).obj ((colourPullback p).obj ((colourPullback q').obj C)) =
      (colourPullback g).obj C :=
    (Functor.congr_obj (colourPullback_square hp) _).trans (congrArg (colourPullback g).obj h')
  have h₂ : (colourPullback g).obj ((colourPullback u').obj N) =
      (colourPullback c).obj ((colourPullback p).obj ((colourPullback v').obj N)) :=
    (congrArg (colourPullback g).obj h).trans (Functor.congr_obj (colourPullback_square hp).symm _)
  have h₃ : (colourPullback g).map e =
      eqToHom h₂ ≫ (colourPullback c).map ((colourPullback p).map m) ≫ eqToHom h₁ := by
    rw [he, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, hF]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have h₄ := map_restrictFunctions_section w hc γ h₁
  have h₆ : u ≫ f = (c ≫ p) ≫ v' := by rw [← hu, Category.assoc, w', Category.assoc]
  have h₇ : (colourPullback (c ≫ p)).obj ((colourPullback v').obj N) =
      (colourPullback c).obj ((colourPullback p).obj ((colourPullback v').obj N)) :=
    colourPullback_obj_of_comp rfl _
  exact (map_comp_eq_of_section H h₃ h₄).trans
    ((eqToHom_trans_assoc (h₂.trans h₇.symm) h₇ _).symm.trans
      ((congrArg (eqToHom (h₂.trans h₇.symm) ≫ ·) (map_restrictFunctions w' hu h₆ α h₇)).trans
        (eqToHom_comp_restrictFunctions_eq h₆ w'' (h₂.trans h₇.symm))))

end

section

variable {X : Over (Spec (CommRingCat.of k))} (x : point k ⟶ schemeDeRham X)

omit [CharZero k] in
/-- The value at `x` of the universal local system. -/
theorem constantPoint_universalMap (B : Prestack k) :
    constantPoint (localSystems X B) x ≫ universalMap X B = evaluationAt x B := by
  have h := constantPoint_familyValue x (𝟙 (localSystems X B))
  rwa [SatakeTheory.MainEquivalence.familyValue, prodMap_id, Category.id_comp, Category.id_comp] at h

/-- A sheaf at `x`, in the integral over the curve. -/
def insertSheaf {B : Prestack k} {N : sheafColours B} {C : sheafColours (localSystems X B)}
    (η : (colourPullback (universalMap X B)).obj N ⟶
      (colourPullback (prod.fst _ (schemeDeRham X))).obj C) :
    (colourPullback (evaluationAt x B)).obj N ⟶ C :=
  eqToHom (colourPullback_obj_of_comp (constantPoint_universalMap x B) N) ≫ insertPoint x η

/-- **The value at `x` of linear functions**, in the integral over the curve. -/
theorem map_insertSheaf_comp {B Z : Prestack k} {f : Z ⟶ B} {N : sheafColours B}
    {α : (colourPullback f).obj N ⟶ 𝟙_ _} {C : sheafColours (localSystems X B)}
    {η₁ : (colourPullback (universalMap X B)).obj N ⟶
      (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    {γ : (colourPullback (localSystemsMap X f)).obj C ⟶ 𝟙_ _}
    (hγ : (colourPullback (prod.map (localSystemsMap X f) (𝟙 _))).map η₁ ≫
      restrictFunctions (prod.map_fst (localSystemsMap X f) (𝟙 (schemeDeRham X))).symm γ =
        restrictFunctions (prodMap_localSystemsMap_universal X f).symm α) :
    (colourPullback (localSystemsMap X f)).map (insertSheaf x η₁) ≫ γ =
      restrictFunctions (localSystemsMap_comp_evaluationAt x f).symm α :=
  map_comp_eq_restrictFunctions _ (prod.lift_fst _ _) (constantPoint_map x (localSystemsMap X f)) _
    (constantPoint_universalMap x Z) _ hγ ⟨_, _, rfl⟩

end

end MainEquivalence

end
