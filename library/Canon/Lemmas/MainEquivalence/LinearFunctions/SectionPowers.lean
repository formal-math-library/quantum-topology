import Canon.Lemmas.LanglandsSpectral.SL.ExtendableStrict
import Canon.Lemmas.MainEquivalence.LinearFunctions.SectionSteps

/-!
# Powers of linear functions, and sections

Let `l` and `J` be labels, `v` a vector of `l ⊗ J^n` and `α` a function of `J`.  The vector and the
`n`-th power of `α` give a section of `l`.  This respects monoidal functors, in particular functors
that agree up to identifications of objects.

## Main results

* `MainEquivalence.map_vectorSection_functionPower`: sections under monoidal functors.
* `MainEquivalence.map_vectorSection_comp_eqToHom_comp`: sections that a function takes to `1`.
* `MainEquivalence.eqToHom_comp_map_comp_eq_functionPower`: the values of powers of a function.
-/

open CategoryTheory MonoidalCategory BraidRep FrobeniusSchur Functor.LaxMonoidal
  Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

section

variable {𝒟 𝒵 𝒳 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒵] [MonoidalCategory 𝒵]
  [Category* 𝒳] [MonoidalCategory 𝒳] {l J : 𝒟} {n : ℕ} (v : 𝟙_ 𝒟 ⟶ l ⊗ tensorPow J n)

section

variable {P : 𝒟 ⥤ 𝒵} [P.Monoidal] {E : 𝒵 ⥤ 𝒳} [E.Monoidal] {P' : 𝒟 ⥤ 𝒳} [P'.Monoidal]

/-- Sections of vectors and powers of linear functions, under monoidal functors. -/
theorem map_vectorSection_functionPower (θ : P ⋙ E ≅ P') [NatTrans.IsMonoidal θ.hom]
    {α : P.obj J ⟶ 𝟙_ 𝒵} {α' : P'.obj J ⟶ 𝟙_ 𝒳} (hα : θ.inv.app J ≫ E.map α ≫ η E = α') :
    ε E ≫ E.map (vectorSection P v (functionPower P α n)) ≫ θ.hom.app l =
      vectorSection P' v (functionPower P' α' n) := by
  rw [map_vectorSection_comp_app, ← functionPower_comp, ← app_comp_functionPower θ.inv, hα]

/-- A section that a function takes to `1` is invertible. -/
theorem map_vectorSection_comp_eq_η (θ : P ⋙ E ≅ P') [NatTrans.IsMonoidal θ.hom]
    {α : P.obj J ⟶ 𝟙_ 𝒵} {α' : P'.obj J ⟶ 𝟙_ 𝒳} (hα : θ.inv.app J ≫ E.map α ≫ η E = α')
    {φ : P'.obj l ⟶ 𝟙_ 𝒳}
    (hv : ε P' ≫ P'.map v ≫ δ P' _ _ ≫ (φ ⊗ₘ functionPower P' α' n) ≫ (λ_ _).hom = 𝟙 _) :
    E.map (vectorSection P v (functionPower P α n)) ≫ θ.hom.app l ≫ φ = η E := by
  have h : vectorSection P' v (functionPower P' α' n) ≫ φ = 𝟙 _ := by
    rw [← hv, vectorSection, Category.assoc, Category.assoc, vectorMul_comp, Category.id_comp,
      vectorMul_eq_functionMul, functionMul]
  rw [← cancel_epi (ε E), Functor.Monoidal.ε_η, ← h, ← map_vectorSection_functionPower v θ hα]
  simp only [Category.assoc]

end

variable {ℬ : Type*} [Category* ℬ] [MonoidalCategory ℬ] {Ψ : 𝒟 ⥤ ℬ} [Ψ.Monoidal] {f : ℬ ⥤ 𝒵}
  [f.Monoidal] {g : 𝒵 ⥤ 𝒳} [g.Monoidal] {d : ℬ ⥤ 𝒳} [d.Monoidal]

/-- A section that a function takes to `1` is invertible, for functors that agree on objects. -/
theorem map_vectorSection_comp_eqToHom_comp (ξ : f ⋙ g ≅ d) [NatTrans.IsMonoidal ξ.hom]
    (hξ : ∀ A, ∃ h, ξ.hom.app A = eqToHom h) {α : (Ψ ⋙ f).obj J ⟶ 𝟙_ 𝒵} {α' : (Ψ ⋙ d).obj J ⟶ 𝟙_ 𝒳}
    {h : d.obj (Ψ.obj J) = g.obj (f.obj (Ψ.obj J))} (hα : eqToHom h ≫ g.map α ≫ η g = α')
    {φ : (Ψ ⋙ d).obj l ⟶ 𝟙_ 𝒳} (hv : ε (Ψ ⋙ d) ≫ (Ψ ⋙ d).map v ≫ δ (Ψ ⋙ d) _ _ ≫
      (φ ⊗ₘ functionPower (Ψ ⋙ d) α' n) ≫ (λ_ _).hom = 𝟙 _)
    (h' : g.obj (f.obj (Ψ.obj l)) = d.obj (Ψ.obj l)) :
    g.map (vectorSection (Ψ ⋙ f) v (functionPower (Ψ ⋙ f) α n)) ≫ eqToHom h' ≫ φ = η g := by
  let ξ' : (Ψ ⋙ f) ⋙ g ≅ Ψ ⋙ d := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ ξ
  have : NatTrans.IsMonoidal ξ'.hom := by
    dsimp only [ξ', Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  have hξ' (K : 𝒟) : ∃ h, ξ'.hom.app K = eqToHom h := by
    obtain ⟨h, h'⟩ := hξ (Ψ.obj K)
    exact ⟨h, (Category.id_comp _).trans h'⟩
  have h₁ : ξ'.hom.app l = eqToHom h' := (hξ' l).choose_spec
  have h₂ : ξ'.inv.app J = eqToHom h :=
    LanglandsSpectral.inv_app_eq_eqToHom (hξ' J).choose_spec
  exact h₁ ▸ map_vectorSection_comp_eq_η v ξ' (h₂ ▸ hα) hv

end

/-- Maps out of an object that is equal to the source. -/
theorem map_comp_eq_of_eqToHom {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D} {A A' T : C}
    {I : D} {h : A = A'} {u : A' ⟶ T} {β : G.obj T ⟶ I} {z : G.obj A ⟶ I}
    (hz : G.map (eqToHom h ≫ u) ≫ β = z) : G.map u ≫ β = G.map (eqToHom h.symm) ≫ z := by
  subst h
  simpa using hz

/-- Powers of functions for functors that agree on objects. -/
theorem functionPower_eqToHom_comp {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal] (e : F' ⟶ F)
    [NatTrans.IsMonoidal e] (he : ∀ A, ∃ h, e.app A = eqToHom h) {N : C} (α : F.obj N ⟶ 𝟙_ D)
    (m : ℕ) (h : F'.obj N = F.obj N) (h' : F'.obj (tensorPow N m) = F.obj (tensorPow N m)) :
    functionPower F' (eqToHom h ≫ α) m = eqToHom h' ≫ functionPower F α m := by
  obtain ⟨h₁, h₂⟩ := he N
  obtain ⟨h₃, h₄⟩ := he (tensorPow N m)
  have h₅ := app_comp_functionPower e α m
  rwa [h₂, h₄] at h₅

variable {𝒟 ℬ ℬ' 𝒵 𝒮 𝒮' 𝒮'' : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* ℬ]
  [MonoidalCategory ℬ] [Category* ℬ'] [MonoidalCategory ℬ'] [Category* 𝒵] [MonoidalCategory 𝒵]
  [Category* 𝒮] [MonoidalCategory 𝒮] [Category* 𝒮'] [Category* 𝒮''] [MonoidalCategory 𝒮'']

/-- **The values of powers of a function**, in two steps. -/
theorem eqToHom_comp_map_comp_eq_functionPower {Ψ : 𝒟 ⥤ ℬ} [Ψ.Monoidal] {f : ℬ ⥤ 𝒵} [f.Monoidal]
    {g : 𝒵 ⥤ ℬ'} [g.Monoidal] {d : ℬ ⥤ ℬ'} [d.Monoidal] {v : 𝒵 ⥤ 𝒮'} {y : ℬ ⥤ 𝒮''} [y.Monoidal]
    {r : 𝒮'' ⥤ 𝒮'} {p : 𝒮' ⥤ 𝒮} {q : 𝒮'' ⥤ 𝒮} [q.Monoidal] {u : ℬ' ⥤ 𝒮} [u.Monoidal]
    (ξ : f ⋙ g ≅ d) [NatTrans.IsMonoidal ξ.hom] (hξ : ∀ A, ∃ h, ξ.hom.app A = eqToHom h)
    (ζ : y ⋙ q ≅ d ⋙ u) [NatTrans.IsMonoidal ζ.hom] (hζ : ∀ A, ∃ h, ζ.hom.app A = eqToHom h) {l : 𝒟}
    {φ : (Ψ ⋙ d).obj l ⟶ 𝟙_ ℬ'} {m : ℕ} {T : 𝒮'}
    {h : ((Ψ ⋙ f) ⋙ v).obj (tensorPow l m) = ((Ψ ⋙ y) ⋙ r).obj (tensorPow l m)}
    {a : ((Ψ ⋙ y) ⋙ r).obj (tensorPow l m) ⟶ T} {β : p.obj T ⟶ 𝟙_ 𝒮}
    {h₁ : g.obj (f.obj (Ψ.obj l)) = d.obj (Ψ.obj l)}
    {h₂ : p.obj (v.obj ((Ψ ⋙ f).obj (tensorPow l m))) = u.obj (g.obj ((Ψ ⋙ f).obj (tensorPow l m)))}
    (hv : p.map (eqToHom h ≫ a) ≫ β =
      eqToHom h₂ ≫ u.map (functionPower ((Ψ ⋙ f) ⋙ g) (eqToHom h₁ ≫ φ) m) ≫ η u)
    (h₃ : q.obj ((Ψ ⋙ y).obj (tensorPow l m)) = p.obj (r.obj ((Ψ ⋙ y).obj (tensorPow l m))))
    (h₄ : q.obj (y.obj (Ψ.obj l)) = u.obj (d.obj (Ψ.obj l))) :
    eqToHom h₃ ≫ p.map a ≫ β =
      functionPower ((Ψ ⋙ y) ⋙ q) (eqToHom h₄ ≫ u.map φ ≫ η u) m := by
  let ξ' : (Ψ ⋙ f) ⋙ g ≅ Ψ ⋙ d := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ ξ
  have : NatTrans.IsMonoidal ξ'.hom := by
    dsimp only [ξ', Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  let ζ' : (Ψ ⋙ y) ⋙ q ≅ (Ψ ⋙ d) ⋙ u :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ ζ ≪≫ (Functor.associator _ _ _).symm
  have : NatTrans.IsMonoidal ζ'.hom := by
    dsimp only [ζ', Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  have hξ' (K : 𝒟) : ∃ h, ξ'.hom.app K = eqToHom h := by
    obtain ⟨h, h'⟩ := hξ (Ψ.obj K)
    exact ⟨h, (Category.id_comp _).trans h'⟩
  have hζ' (K : 𝒟) : ∃ h, ζ'.hom.app K = eqToHom h := by
    obtain ⟨h, h'⟩ := hζ (Ψ.obj K)
    exact ⟨h, (Category.id_comp _).trans ((Category.comp_id _).trans h')⟩
  obtain ⟨h₅, -⟩ := hξ' (tensorPow l m)
  obtain ⟨h₆, -⟩ := hζ' (tensorPow l m)
  have h₇ := functionPower_eqToHom_comp ξ'.hom hξ' φ m h₁ h₅
  have h₈ := functionPower_eqToHom_comp ζ'.hom hζ' (u.map φ ≫ η u) m h₄ h₆
  rw [map_comp_eq_of_eqToHom hv]
  refine Eq.trans ?_ h₈.symm
  rw [functionPower_comp]
  refine (congrArg (fun z => eqToHom h₃ ≫ p.map (eqToHom h.symm) ≫ eqToHom h₂ ≫ u.map z ≫ η u)
    h₇).trans ?_
  rw [u.map_comp, eqToHom_map, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans_assoc]
  exact eqToHom_trans_assoc _ _ _

end MainEquivalence

end
