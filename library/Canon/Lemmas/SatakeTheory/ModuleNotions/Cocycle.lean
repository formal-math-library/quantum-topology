import Canon.Lemmas.SatakeTheory.ModuleNotions.TotalCategory
import Canon.Lemmas.LanglandsSatake.Fibre.NaturalInvariance

/-!
# Identifications of inverse images satisfy the cocycle condition

Let the inverse images of a D-module along `a, p : Z → X` be identified, by universal maps into one
module, and let the identification be the identity on a common section. If inverse image along `p`
and along `r : W → Z` is full, as for projections from connected smooth families, the three
identifications which arise on `W` are compatible.

## Main results

* `SatakeTheory.SchemeModule.exists_normalised`: an identification can be normalised.
* `SatakeTheory.SchemeModule.exists_cocycle`: a normalised one satisfies the cocycle condition.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace

namespace SatakeTheory.SchemeModule

variable {k : Type u} [Field k] [CharZero k] {A B C : SchemeModule k} [Smooth A.scheme.hom]
  [Smooth B.scheme.hom] [Smooth C.scheme.hom]

/-- **Inverse image along `p` is full**: maps of inverse images come from maps of modules. -/
theorem exists_comp_homMk_eq {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom]
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Z)} {p : Z ⟶ X} {ψ : DModuleMap p M N}
    {ψ' : DModuleMap p M' N'} (hM : isQuasicoherentDModule X M) (hM' : isQuasicoherentDModule X M')
    (hψ : ψ.IsUniversal) (hψ' : ψ'.IsUniversal) (hp : GeneratesSubmodulesFromBase p) {s : X ⟶ Z}
    [IsClosedImmersion s.left] (hs : s ≫ p = 𝟙 X) {g : (⟨Z, N⟩ : SchemeModule k) ⟶ ⟨Z, N'⟩}
    (hg : g.base = 𝟙 Z) :
    ∃ h : (⟨X, M⟩ : SchemeModule k) ⟶ ⟨X, M'⟩, h.base = 𝟙 X ∧ homMk ψ ≫ g = h ≫ homMk ψ' := by
  obtain ⟨b, φ⟩ := g
  obtain rfl : b = 𝟙 Z := hg
  obtain ⟨g, rfl⟩ := (identityMapEquiv _ _).surjective φ
  obtain ⟨h, hh⟩ := LanglandsSatake.exists_hom_app_eq hs hp hM hM' hψ hψ' g
  have key : DModuleMap.postHom ψ g = DModuleMap.preHom h ψ' :=
    DModuleMap.ext (funext fun U => AddMonoidHom.ext (hh U))
  exact ⟨⟨𝟙 _, DModuleMap.ofHom h⟩, rfl, congrArg homMk key⟩

/-- The identity of a D-module is universal. -/
theorem isUniversal_id : (Hom.map (𝟙 A)).IsUniversal := by
  intro N φ
  obtain ⟨g, rfl⟩ := (identityMapEquiv _ _).surjective φ
  refine ⟨g, fun _ _ => rfl, fun g' hg' => (identityMapEquiv _ _).injective ?_⟩
  exact DModuleMap.ext (funext fun U => AddMonoidHom.ext (hg' U))

/-- **An identification can be normalised** on a common section of `a` and `p`. -/
theorem exists_normalised (hA : isQuasicoherentDModule A.scheme A.module) {f p : A ⟶ B}
    (hf : f.map.IsUniversal) (hp : p.map.IsUniversal) {s : A.scheme ⟶ B.scheme}
    (hsf : s ≫ f.base = 𝟙 A.scheme) (hsp : s ≫ p.base = 𝟙 A.scheme) :
    ∃ (f' : A ⟶ B) (e : B ⟶ A), f'.map.IsUniversal ∧ f'.base = f.base ∧ e.base = s ∧
      f' ≫ e = 𝟙 A ∧ p ≫ e = 𝟙 A := by
  obtain ⟨e, ⟨hes, hpe⟩, -⟩ := existsUnique_comp_eq hA hp (𝟙 A) s hsp
  have he : e.map.IsUniversal := isUniversal_of_comp hA hp (hpe ▸ isUniversal_id)
  have hfe : (f ≫ e).map.IsUniversal := isUniversal_comp hA hf he
  have hbase : (f ≫ e).base = 𝟙 _ := by rw [base_comp, hes, hsf]
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := existsUnique_comp_eq hA hfe (𝟙 A) (𝟙 _) (by rw [hbase]; rfl)
  have hbu : b.map.IsUniversal := isUniversal_of_comp hA hfe (hb' ▸ isUniversal_id)
  refine ⟨b ≫ f, e, isUniversal_comp hA hbu hf, by rw [base_comp, hb, Category.comp_id], hes, ?_,
    hpe⟩
  exact (existsUnique_comp_eq hA hfe (f ≫ e) (𝟙 _) (Category.id_comp _)).unique
    ⟨by rw [base_comp, base_comp, hb, hes, Category.comp_id, hsf], by
      rw [Category.assoc b, ← Category.assoc, hb', Category.id_comp]⟩ ⟨rfl, Category.comp_id _⟩

/-- **A normalised identification satisfies the cocycle condition.** -/
theorem exists_cocycle (hA : isQuasicoherentDModule A.scheme A.module) {f p : A ⟶ B} {e : B ⟶ A}
    (hf : f.map.IsUniversal) (hp : p.map.IsUniversal) (hfe : f ≫ e = 𝟙 A) (hpe : p ≫ e = 𝟙 A)
    (hgp : GeneratesSubmodulesFromBase p.base) [IsClosedImmersion e.base.left]
    {W : Over (Spec (CommRingCat.of k))} [Smooth W.hom] {r m q : W ⟶ B.scheme}
    (hgr : GeneratesSubmodulesFromBase r) {t : B.scheme ⟶ W} [IsClosedImmersion t.left]
    (htr : t ≫ r = 𝟙 _) (htm : e.base ≫ t ≫ m = e.base) (htq : e.base ≫ t ≫ q = e.base)
    (h₁ : m ≫ p.base = r ≫ p.base) (h₂ : q ≫ p.base = r ≫ f.base)
    (h₃ : m ≫ f.base = q ≫ f.base) :
    ∃ (L : SheafOfModules.{u} (differentialOperatorSheaf W)) (R M Q : B ⟶ ⟨W, L⟩),
      (R.base = r ∧ R.map.IsUniversal) ∧ (M.base = m ∧ M.map.IsUniversal) ∧
        (Q.base = q ∧ Q.map.IsUniversal) ∧ p ≫ M = p ≫ R ∧ p ≫ Q = f ≫ R ∧ f ≫ M = f ≫ Q := by
  have hB : isQuasicoherentDModule B.scheme B.module :=
    haveI : ((forgetAction A.scheme).obj A.module).IsQuasicoherent := hA
    hp.isQuasicoherent
  let C : SchemeModule k := ⟨W, transferPullback r B.module⟩
  have : Smooth C.scheme.hom := ‹Smooth W.hom›
  let R : B ⟶ C := ⟨r, transferUnit r B.module⟩
  have hR : R.map.IsUniversal := isUniversal_transferUnit r hB
  have hpR : (p ≫ R).map.IsUniversal := isUniversal_comp hA hp hR
  obtain ⟨M, ⟨hMm, hM⟩, -⟩ := existsUnique_comp_eq hA hp (p ≫ R) m h₁
  obtain ⟨Q, ⟨hQq, hQ⟩, -⟩ := existsUnique_comp_eq hA hp (f ≫ R) q h₂
  have hMu : M.map.IsUniversal := isUniversal_of_comp hA hp (hM ▸ hpR)
  have hQu : Q.map.IsUniversal := isUniversal_of_comp hA hp (hQ ▸ isUniversal_comp hA hf hR)
  have hfM : (f ≫ M).map.IsUniversal := isUniversal_comp hA hf hMu
  refine ⟨_, R, M, Q, ⟨rfl, hR⟩, ⟨hMm, hMu⟩, ⟨hQq, hQu⟩, hM, hQ, ?_⟩
  -- the restriction to the unit
  obtain ⟨E, ⟨hE, hpE⟩, -⟩ := existsUnique_comp_eq (C := A) hA hpR (𝟙 A) (e.base ≫ t) (by
    rw [base_comp, Category.assoc, reassoc_of% htr]
    exact congrArg Hom.base hpe)
  have key : ∀ x : B ⟶ A, x.base = e.base → p ≫ x = 𝟙 A → x = e := fun x hx hpx =>
    (existsUnique_comp_eq hA hp (𝟙 A) e.base (congrArg Hom.base hpe)).unique ⟨hx, hpx⟩ ⟨rfl, hpe⟩
  have hRE : R ≫ E = e := key _ (by rw [base_comp, hE, Category.assoc, htr, Category.comp_id])
    ((Category.assoc _ _ _).symm.trans hpE)
  have hME : M ≫ E = e := key _ (by rw [base_comp, hE, hMm, Category.assoc, htm])
    (by rw [← Category.assoc, hM, hpE])
  have hQE : Q ≫ E = e := key _ (by rw [base_comp, hE, hQq, Category.assoc, htq])
    (by rw [← Category.assoc, hQ, Category.assoc, hRE, hfe])
  -- the automorphism comparing the two identifications
  obtain ⟨g, ⟨hg, hfg⟩, -⟩ := existsUnique_comp_eq hA hfM (f ≫ Q) (𝟙 W) (by
    rw [Category.id_comp, base_comp, base_comp, hMm, hQq, h₃])
  have hgE : g ≫ E = E := (existsUnique_comp_eq hA hfM ((f ≫ M) ≫ E) E.base rfl).unique
    ⟨by rw [base_comp, hg, Category.comp_id], by
      rw [← Category.assoc, hfg, Category.assoc, hQE, Category.assoc, hME]⟩ ⟨rfl, rfl⟩
  obtain ⟨g₁, hg₁, hRg⟩ : ∃ g₁ : B ⟶ B, g₁.base = 𝟙 _ ∧ R ≫ g = g₁ ≫ R :=
    exists_comp_homMk_eq hB hB hR hR hgr htr hg
  obtain ⟨g₀, -, hpg⟩ : ∃ g₀ : A ⟶ A, g₀.base = 𝟙 _ ∧ p ≫ g₁ = g₀ ≫ p :=
    exists_comp_homMk_eq hA hA hp hp hgp (congrArg Hom.base hpe) hg₁
  have h0 : (p ≫ R) ≫ g = g₀ ≫ p ≫ R := by
    rw [Category.assoc, hRg, ← Category.assoc, hpg, Category.assoc]
  have h1 : g₀ = 𝟙 A := by
    rw [← Category.comp_id g₀, ← hpE, ← Category.assoc, ← h0, Category.assoc, hgE]
  have h2 : g = 𝟙 C := (existsUnique_comp_eq hA hpR (p ≫ R) (𝟙 W) rfl).unique
    ⟨hg, by rw [h0, h1, Category.id_comp]⟩ ⟨rfl, Category.comp_id _⟩
  rw [← hfg, h2, Category.comp_id]

/-- **Normalised identifications are natural**: a map of modules which is compatible with the
inverse images along `p` is compatible with those along `a`. -/
theorem comp_eq_of_normalised {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom]
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Z)} {a p : Z ⟶ X} {φ : DModuleMap a M N}
    {ψ : DModuleMap p M N} {φ' : DModuleMap a M' N'} {ψ' : DModuleMap p M' N'}
    (hM : isQuasicoherentDModule X M) (hM' : isQuasicoherentDModule X M') (hφ : φ.IsUniversal)
    (hψ : ψ.IsUniversal) (hψ' : ψ'.IsUniversal) (hp : GeneratesSubmodulesFromBase p) {s : X ⟶ Z}
    [IsClosedImmersion s.left] {e : DModuleMap s N M} {e' : DModuleMap s N' M'}
    (hφe : homMk φ ≫ homMk e = 𝟙 _) (hψe : homMk ψ ≫ homMk e = 𝟙 _)
    (hφe' : homMk φ' ≫ homMk e' = 𝟙 _) (hψe' : homMk ψ' ≫ homMk e' = 𝟙 _)
    {h : (⟨X, M⟩ : SchemeModule k) ⟶ ⟨X, M'⟩} (hh : h.base = 𝟙 X)
    {g : (⟨Z, N⟩ : SchemeModule k) ⟶ ⟨Z, N'⟩} (hg : g.base = 𝟙 Z)
    (hψg : homMk ψ ≫ g = h ≫ homMk ψ') : homMk φ ≫ g = h ≫ homMk φ' := by
  obtain ⟨g', ⟨hg', hφg'⟩, -⟩ := existsUnique_comp_eq (A := ⟨X, M⟩) (B := ⟨Z, N⟩)
    (C := ⟨Z, N'⟩) hM (f := homMk φ) hφ (h ≫ homMk φ') (𝟙 Z) (by rw [base_comp, hh]; rfl)
  obtain ⟨h', -, hψg'⟩ := exists_comp_homMk_eq hM hM' hψ hψ' hp (congrArg Hom.base hψe) hg'
  have he : g' ≫ homMk e' = homMk e ≫ h :=
    (existsUnique_comp_eq (A := ⟨X, M⟩) (B := ⟨Z, N⟩) (C := ⟨X, M'⟩) hM (f := homMk φ) hφ h s
      ((congrArg Hom.base hφe).trans hh.symm)).unique
      ⟨by rw [base_comp, hg']; rfl, by
        rw [← Category.assoc, hφg', Category.assoc, hφe', Category.comp_id]⟩
      ⟨by rw [base_comp, hh]; rfl, by rw [← Category.assoc, hφe, Category.id_comp]⟩
  have hh' : h' = h := by
    rw [← Category.comp_id h', ← hψe', ← Category.assoc, ← hψg', Category.assoc, he,
      ← Category.assoc, hψe, Category.id_comp]
  have : g' = g := (existsUnique_comp_eq (A := ⟨X, M⟩) (B := ⟨Z, N⟩) (C := ⟨Z, N'⟩) hM
    (f := homMk ψ) hψ (h ≫ homMk ψ') (𝟙 Z) (by rw [base_comp, hh]; rfl)).unique
      ⟨hg', hh' ▸ hψg'⟩ ⟨hg, hψg⟩
  rw [← this, hφg']

end SatakeTheory.SchemeModule

end
