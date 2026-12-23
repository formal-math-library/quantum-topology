import Canon.Lemmas.StableHomotopy.Fractions
import Canon.Lemmas.StableHomotopy.SwapAveraging

/-!
# Classes into uniquely divisible spectra come from equivariant ones

Let `C` be a spectrum with involution whose homotopy groups are uniquely divisible.  A class of maps
`A → C` of the underlying spectra that commutes with the involutions comes from a class of
equivariant maps, by averaging; this class is unique (`GSpectrum.eq_zero_of_hoForget_map_eq_zero`).

## Main statements

* `GSpectrum.exists_hoForget_map_eq`: such a class comes from an equivariant one.
* `GSpectrum.isIso_of_isIso_hoForget_map`: an equivariant class is an isomorphism if it is one
  without the action.
-/

open CategoryTheory

noncomputable section

/-- A map into a sum over two factors, the second one read through an involution. -/
theorem CategoryTheory.comp_comp_add_of_involution {D : Type*} [Category D] [Preadditive D]
    {a c t s s' : D} {u : a ⟶ s} {m : s ⟶ s'} {v : s' ⟶ t} {p₁ p₂ : s ⟶ a} {q₁ q₂ : s' ⟶ c}
    {η : c ⟶ t} {τ : a ⟶ a} {σ : c ⟶ c} {g : a ⟶ c} (hu₁ : u ≫ p₁ = 𝟙 a) (hu₂ : u ≫ p₂ = τ)
    (hm₁ : m ≫ q₁ = p₁ ≫ g) (hm₂ : m ≫ q₂ = p₂ ≫ g) (hv : v = q₁ ≫ η + q₂ ≫ σ ≫ η)
    (hg : τ ≫ g = g ≫ σ) (hσ : σ ≫ σ = 𝟙 c) : u ≫ m ≫ v = g ≫ (η + η) := by
  rw [hv, Preadditive.comp_add, Preadditive.comp_add, reassoc_of% hm₁, reassoc_of% hm₂,
    reassoc_of% hu₁, reassoc_of% hu₂, reassoc_of% hg, reassoc_of% hσ, Preadditive.comp_add]

namespace GSpectrum

/-- The projections of `X × X` are natural in the homotopy category. -/
theorem hoSwapSquare_map_comp_piProj {X Y : SequentialSpectrum.{0}}
    (g : SequentialSpectrum.HomotopyClasses X Y) (j : ℤˣ) :
    hoForget.map (hoSwapSquare.map g) ≫
        SequentialSpectrum.toHomotopyCategory.map (SequentialSpectrum.piProj (fun _ => Y) j) =
      SequentialSpectrum.toHomotopyCategory.map (SequentialSpectrum.piProj (fun _ => X) j) ≫ g := by
  let P := SequentialSpectrum.toHomotopyCategory
  let S := hoSwapSquare ⋙ hoForget
  have key {A B : SequentialSpectrum.{0}} (f : A ⟶ B) : S.map (P.map f) ≫
      P.map (SequentialSpectrum.piProj (fun _ : ℤˣ => B) j) =
        P.map (SequentialSpectrum.piProj (fun _ : ℤˣ => A) j) ≫ P.map f :=
    (P.map_comp (swapSquareFunctor.map f).hom _).symm.trans
      (P.map_comp (SequentialSpectrum.piProj (fun _ : ℤˣ => A) j) f)
  obtain ⟨ρ, rfl⟩ := SequentialSpectrum.Roof.exists_toHom_eq g
  have hρ : IsIso (P.map ρ.back) := SequentialSpectrum.weakEquivalences.Q_inverts _ ρ.back_mem
  refine (cancel_epi (S.map (P.map ρ.back))).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((S.map_comp _ _).symm.trans
    (congrArg S.map ρ.map_back_comp_toHom))).trans ((key ρ.fwd).trans ?_))
  refine (congrArg (_ ≫ ·) ρ.map_back_comp_toHom.symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ.toHom) (key ρ.back).symm).trans
    (Category.assoc _ _ _))

/-- Let `C` be a spectrum with involution whose homotopy groups are uniquely divisible.  A class of
maps `A → C` that commutes with the involutions comes from a class of equivariant maps. -/
theorem exists_hoForget_map_eq {A C : GSpectrum.{0} ℤˣ}
    (hC : ∀ n : ℤ, Function.Bijective fun z : C.toSequentialSpectrum.homotopyGroup n => z ^ 2)
    (g : SequentialSpectrum.HomotopyClasses A.toSequentialSpectrum C.toSequentialSpectrum)
    (hg : SequentialSpectrum.toHomotopyCategory.map (A.actMap (-1)) ≫ g =
      g ≫ SequentialSpectrum.toHomotopyCategory.map (C.actMap (-1))) :
    ∃ φ : BorelHomotopyClasses A C, hoForget.map φ = g := by
  let P := SequentialSpectrum.toHomotopyCategory
  let Q := toBorelHomotopyCategory ℤˣ
  let F := hoForget (G := ℤˣ)
  let e := Localization.Construction.wIso (toSwapSquare C ≫ swapSquareFold C)
    (borelWeakEquivalences_toSwapSquare_comp_fold C hC)
  have hσ : P.map (C.actMap (-1)) ≫ P.map (C.actMap (-1)) = 𝟙 _ := by
    refine (P.map_comp _ _).symm.trans ((congrArg P.map ?_).trans (P.map_id _))
    exact SequentialSpectrum.hom_ext fun n c => (C.act_mul n (-1) (-1) c).symm.trans (C.act_one n c)
  have h1 (B : GSpectrum.{0} ℤˣ) : P.map (toSwapSquare B).hom ≫
      P.map (SequentialSpectrum.piProj (fun _ : ℤˣ => B.toSequentialSpectrum) 1) = 𝟙 _ :=
    (P.map_comp _ _).symm.trans ((congrArg P.map
      (SequentialSpectrum.hom_ext fun n c => B.act_one n c)).trans (P.map_id _))
  have h2 (B : GSpectrum.{0} ℤˣ) : P.map (toSwapSquare B).hom ≫
      P.map (SequentialSpectrum.piProj (fun _ : ℤˣ => B.toSequentialSpectrum) (-1)) =
        P.map (B.actMap (-1)) := (P.map_comp _ _).symm
  have hv : P.map (swapSquareFold C).hom =
      P.map (SequentialSpectrum.piProj (fun _ : ℤˣ => C.toSequentialSpectrum) 1) ≫
          P.map (signUnit C) +
        P.map (SequentialSpectrum.piProj (fun _ : ℤˣ => C.toSequentialSpectrum) (-1)) ≫
          P.map (C.actMap (-1)) ≫ P.map (signUnit C) := by
    refine (SequentialSpectrum.map_add_map_loop _ _).symm.trans (congrArg₂ (· + ·) ?_ ?_)
    · exact P.map_comp _ _
    · exact (P.map_comp _ _).trans (congrArg (_ ≫ ·) (P.map_comp _ _))
  have hψ := comp_comp_add_of_involution (h1 A) (h2 A) (hoSwapSquare_map_comp_piProj g 1)
    (hoSwapSquare_map_comp_piProj g (-1)) hv hg hσ
  have he := comp_comp_add_of_involution (h1 C) (h2 C)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) hv
    ((Category.comp_id _).trans (Category.id_comp _).symm) hσ
  have he' : F.map e.hom = P.map (signUnit C) + P.map (signUnit C) :=
    (P.map_comp _ _).trans ((congrArg (_ ≫ ·) (Category.id_comp _).symm).trans
      (he.trans (Category.id_comp _)))
  have hF : F.map (Q.map (toSwapSquare A) ≫ hoSwapSquare.map g ≫ Q.map (swapSquareFold C)) =
      g ≫ F.map e.hom := by
    refine (F.map_comp _ _).trans ((congrArg (F.map (Q.map (toSwapSquare A)) ≫ ·)
      (F.map_comp _ _)).trans ?_)
    exact hψ.trans (congrArg (g ≫ ·) he'.symm)
  refine ⟨(Q.map (toSwapSquare A) ≫ hoSwapSquare.map g ≫ Q.map (swapSquareFold C)) ≫ e.inv, ?_⟩
  exact (F.map_comp _ _).trans ((congrArg (· ≫ F.map e.inv) hF).trans ((Category.assoc _ _ _).trans
    ((congrArg (g ≫ ·) (F.mapIso e).hom_inv_id).trans (Category.comp_id g))))

/-- A class of equivariant maps is an isomorphism if it is one without the action. -/
theorem isIso_of_isIso_hoForget_map {A C : GSpectrum.{0} ℤˣ} (φ : BorelHomotopyClasses A C)
    [h : IsIso ((hoForget (G := ℤˣ)).map φ)] : IsIso φ := by
  let Q := toBorelHomotopyCategory ℤˣ
  let F := hoForget (G := ℤˣ)
  obtain ⟨ρ, rfl⟩ := Roof.exists_toHom_eq φ
  have hb : IsIso (Q.map ρ.back) := (borelWeakEquivalences ℤˣ).Q_inverts _ ρ.back_mem
  have hf : IsIso (F.map (Q.map ρ.fwd)) := by
    rw [← ρ.map_back_comp_toHom, F.map_comp]
    infer_instance
  have hf' : IsIso (Q.map ρ.fwd) := (borelWeakEquivalences ℤˣ).Q_inverts _
    ((SequentialSpectrum.weakEquivalences_iff_isIso ρ.fwd.hom).2 hf)
  exact IsIso.of_isIso_fac_left ρ.map_back_comp_toHom

end GSpectrum
