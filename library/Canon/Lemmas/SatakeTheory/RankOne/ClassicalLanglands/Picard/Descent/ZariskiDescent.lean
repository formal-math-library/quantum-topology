import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Descent.ZariskiTransition

/-!
# Zariski descent of trivialised invertible modules

Let `p : Z ⟶ T` have a section `σ`, let the functions of every open `V` of `T` give all functions
over `p ⁻¹ V`, and let `Zᵢ ⟶ Z` be the preimages of an open cover `Tᵢ ⟶ T`. Invertible modules on
the `Zᵢ` trivialised along `σ` with transition maps keeping the values along `σ` glue to one on
`Z`, and two such modules on `Z` isomorphic over each `Zᵢ` are isomorphic.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_glued_trivialised`: gluing.
* `AlgebraicGeometry.Scheme.Modules.exists_iso_trivialised`: separation.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- A map of modules that is an isomorphism on each member of a cover is an isomorphism. -/
theorem isIso_of_forall_restrict {M N : X.Modules} {ι : Type u} {Z : ι → Scheme.{u}}
    (f : ∀ i, Z i ⟶ X) [∀ i, IsOpenImmersion (f i)] (hcov : ⨆ i, (f i).opensRange = ⊤)
    (φ : M ⟶ N) (h : ∀ i, IsIso ((Modules.restrictFunctor (f i)).map φ)) : IsIso φ := by
  let ψ := fun i ↦ inv ((Modules.restrictFunctor (f i)).map φ)
  have h1 : ∀ i W (hW : W ≤ (f i).opensRange) y, φ.app W (appOn (ψ i) W hW y) = y :=
    fun i W hW y ↦ by
      rw [← appOn_map (f := f i) φ W hW, ← appOn_comp, IsIso.inv_hom_id, appOn_id]
  have h2 : ∀ i W (hW : W ≤ (f i).opensRange) x, appOn (ψ i) W hW (φ.app W x) = x :=
    fun i W hW x ↦ by
      rw [← appOn_map (f := f i) φ W hW, ← appOn_comp, IsIso.hom_inv_id, appOn_id]
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_hom_of_forall_restrict f hcov ψ fun i j W hi hj y ↦ by
    conv_lhs => rw [← h1 j W hj y]
    exact h2 i W hi _
  exact ⟨Ψ, hom_ext_of_forall_restrict f hcov fun i ↦ by
      simp only [Functor.map_comp, CategoryTheory.Functor.map_id, hΨ i, ψ, IsIso.hom_inv_id],
    hom_ext_of_forall_restrict f hcov fun i ↦ by
      simp only [Functor.map_comp, CategoryTheory.Functor.map_id, hΨ i, ψ, IsIso.inv_hom_id]⟩

/-- The map on sections of the adjoint of a map out of a restriction. -/
lemma homEquiv_pullback_app (f : Y ⟶ X) [IsOpenImmersion f] {M : X.Modules} {K : Y.Modules}
    (φ : M.restrict f ⟶ K) (W : X.Opens) (x : Γ(M, W)) :
    ((pullbackPushforwardAdjunction f).homEquiv M K
        ((restrictFunctorIsoPullback f).inv.app M ≫ φ)).app W x =
      φ.app (f ⁻¹ᵁ W) (M.res (f.image_preimage_le W) x) := by
  rw [Adjunction.homEquiv_unit, ← Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction f)
    (pullbackPushforwardAdjunction f) M, Category.assoc, ← Functor.map_comp]
  erw [Iso.hom_inv_id_app_assoc]
  rfl

section Trivialised

variable {Z Z' T T' : Scheme.{u}} {σ : T ⟶ Z} {σ' : T' ⟶ Z'} {m : Z' ⟶ Z} {j : T' ⟶ T}

/-- A map along `σ` gives one along `σ'` on the inverse images. -/
def pullbackValueHom (h : σ' ≫ m = j ≫ σ) {G : Z.Modules}
    (a : (pullback σ).obj G ⟶ SheafOfModules.unit T.ringCatSheaf) :
    (pullback σ').obj ((pullback m).obj G) ⟶ SheafOfModules.unit T'.ringCatSheaf :=
  (pullbackComp σ' m).hom.app G ≫ (pullbackCongr h).hom.app G ≫
    (pullbackComp j σ).inv.app G ≫ (pullback j).map a ≫ (pullbackUnitIso j).hom

/-- The map of a composite of five isomorphisms, the third one inverted. -/
lemma trans_symm_hom {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ : C} (A : X₀ ≅ X₁) (B : X₁ ≅ X₂)
    (D : X₃ ≅ X₂) (E : X₃ ≅ X₄) (F : X₄ ≅ X₅) {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {d : X₂ ⟶ X₃}
    {e : X₃ ⟶ X₄} {f : X₄ ⟶ X₅} (ha : A.hom = a) (hb : B.hom = b) (hd : D.inv = d)
    (he : E.hom = e) (hf : F.hom = f) :
    (A ≪≫ B ≪≫ D.symm ≪≫ E ≪≫ F).hom = a ≫ b ≫ d ≫ e ≫ f := by
  subst ha hb hd he hf
  rfl

/-- The map of a pulled back trivialisation is the pulled back map. -/
lemma pullbackTrivialisation_asIso_hom (h : σ' ≫ m = j ≫ σ) {G : Z.Modules}
    (a : (pullback σ).obj G ⟶ SheafOfModules.unit T.ringCatSheaf) [IsIso a] :
    (pullbackTrivialisation h (asIso a)).hom = pullbackValueHom h a :=
  trans_symm_hom _ _ _ _ _ (Iso.app_hom _ _) (Iso.app_hom _ _) (Iso.app_inv _ _) rfl rfl

lemma homEquiv_pullbackValueHom (h : σ' ≫ m = j ≫ σ) {G : Z.Modules}
    (a : (pullback σ).obj G ⟶ SheafOfModules.unit T.ringCatSheaf) :
    (pullbackPushforwardAdjunction m).homEquiv G _
        ((pullbackPushforwardAdjunction σ').homEquiv _ _ (pullbackValueHom h a)) =
      (pullbackPushforwardAdjunction σ).homEquiv G _ a ≫
        (pushforward σ).map (unitToPushforward j) ≫ (pushforwardComp j σ).hom.app _ ≫
          (pushforwardCongr h).inv.app _ ≫ (pushforwardComp σ' m).inv.app _ := by
  refine (homEquiv_pullbackComp_hom σ' m ((pullbackCongr h).hom.app G ≫
    (pullbackComp j σ).inv.app G ≫ (pullback j).map a ≫ (pullbackUnitIso j).hom)).trans ?_
  refine (congrArg (· ≫ _) ((homEquiv_pullbackCongr h _).trans (congrArg (· ≫ _)
    (homEquiv_pullbackComp_inv_comp j σ a (pullbackUnitIso j).hom)))).trans ?_
  refine (congrArg (fun q => ((_ ≫ (pushforward σ).map q ≫ _) ≫ _) ≫ _)
    (homEquiv_pullbackUnitIso j)).trans ?_
  simp only [Category.assoc]

variable {p : Z ⟶ T} {L : Z'.Modules}

lemma preimage_le_of_le (hσ : σ ≫ p = 𝟙 T) {W : Z.Opens} {V : T.Opens} (hW : W ≤ p ⁻¹ᵁ V) :
    σ ⁻¹ᵁ W ≤ V := fun q hq ↦ by
  have : p (σ q) = q := congrArg (fun φ : T ⟶ T ↦ φ q) hσ
  exact this ▸ hW hq

variable [IsOpenImmersion m] [IsOpenImmersion j] (h : σ' ≫ m = j ≫ σ) (hσ : σ ≫ p = 𝟙 T)
  (hm : m.opensRange = p ⁻¹ᵁ j.opensRange)
  (α : (pullback σ').obj L ≅ SheafOfModules.unit T'.ringCatSheaf)

/-- The values of a trivialised module on small opens. -/
def valueFamily {V : T.Opens} (hV : V ≤ j.opensRange) (W : Z.Opens) (hW : W ≤ p ⁻¹ᵁ V) :
    Γ((pushforward m).obj L, W) → Γ(T, σ ⁻¹ᵁ W) :=
  sectionValue h α.hom W ((preimage_le_of_le hσ hW).trans hV)

include hm in
theorem isValueOn_valueFamily {V : T.Opens} (hV : V ≤ j.opensRange) :
    IsValueOn p σ V (valueFamily h hσ α hV) where
  res hW e x := sectionValue_res h α.hom _ e x
  smul hW a x := sectionValue_smul h α.hom _ a x
  exists_unit t ht := by
    obtain ⟨W, hW, -, x, hx⟩ := exists_mem_basicOpen_sectionValue h α.hom α.isIso_hom
      ((σ.preimage_mono hm.le).trans (preimage_le_of_le hσ le_rfl)) (hV ht)
    refine ⟨W ⊓ p ⁻¹ᵁ V, inf_le_right,
      ((pushforward m).obj L).res inf_le_left x, ?_⟩
    change t ∈ T.basicOpen (sectionValue h α.hom _ _ _)
    rw [← sectionValue_res h α.hom hW inf_le_left, Scheme.basicOpen_res]
    refine ⟨⟨T.basicOpen_le _ hx, ?_⟩, hx⟩
    show p (σ t) ∈ V
    rwa [show p (σ t) = t from congrArg (fun φ : T ⟶ T ↦ φ t) hσ]

include hm in
theorem exists_frame_pushforward (hL : IsInvertible L) {V : T.Opens} (hV : V ≤ j.opensRange)
    (z : Z) (hz : z ∈ p ⁻¹ᵁ V) :
    ∃ (W : Z.Opens) (e : Γ((pushforward m).obj L, W)), z ∈ W ∧ W ≤ p ⁻¹ᵁ V ∧
      ∀ (W' : Z.Opens) (hW : W' ≤ W), Function.Bijective fun a : Γ(Z, W') ↦
        a • ((pushforward m).obj L).res hW e := by
  obtain ⟨W, e, hzW, -, he⟩ := exists_frame (M := (pushforward m).obj L) (f := m)
    (hL.of_iso ((restrictFunctorAdjCounitIso m).app L).symm) (hm.ge (hV hz))
  refine ⟨W ⊓ p ⁻¹ᵁ V, ((pushforward m).obj L).res inf_le_left e, ⟨hzW, hz⟩, inf_le_right,
    fun W' hW ↦ ?_⟩
  simp only [res_res]
  exact he W' (hW.trans inf_le_left)

end Trivialised

section Unique

variable {Z T : Scheme.{u}} {p : Z ⟶ T} {σ : T ⟶ Z} {M N : Z.Modules} {V : T.Opens}
  {r : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V → Γ(M, W) → Γ(T, σ ⁻¹ᵁ W)}
  {s : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V → Γ(N, W) → Γ(T, σ ⁻¹ᵁ W)}

/-- Linear maps keeping the values, one having a partner in the other direction, are equal. -/
theorem IsValueOn.eq_of_keep (hr : IsValueOn p σ V r) (hs : IsValueOn p σ V s)
    (hσ : σ ≫ p = 𝟙 T) (hp : Function.Surjective (p.app V))
    (hM : ∀ z ∈ p ⁻¹ᵁ V, ∃ (W : Z.Opens) (e : Γ(M, W)), z ∈ W ∧ W ≤ p ⁻¹ᵁ V ∧
      ∀ (W' : Z.Opens) (hW : W' ≤ W), Function.Bijective fun a : Γ(Z, W') ↦ a • M.res hW e)
    (hN : ∀ z ∈ p ⁻¹ᵁ V, ∃ (W : Z.Opens) (e : Γ(N, W)), z ∈ W ∧ W ≤ p ⁻¹ᵁ V ∧
      ∀ (W' : Z.Opens) (hW : W' ≤ W), Function.Bijective fun a : Γ(Z, W') ↦ a • N.res hW e)
    (u v : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V → (Γ(M, W) →ₗ[Γ(Z, W)] Γ(N, W)))
    (w : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V → (Γ(N, W) →ₗ[Γ(Z, W)] Γ(M, W)))
    (hu : ∀ {W W' : Z.Opens} (hW : W ≤ p ⁻¹ᵁ V) (h : W' ≤ W) x,
      N.res h (u W hW x) = u W' (h.trans hW) (M.res h x))
    (hv : ∀ {W W' : Z.Opens} (hW : W ≤ p ⁻¹ᵁ V) (h : W' ≤ W) x,
      N.res h (v W hW x) = v W' (h.trans hW) (M.res h x))
    (hw : ∀ {W W' : Z.Opens} (hW : W ≤ p ⁻¹ᵁ V) (h : W' ≤ W) y,
      M.res h (w W hW y) = w W' (h.trans hW) (N.res h y))
    (hru : ∀ W hW x, s W hW (u W hW x) = r W hW x)
    (hrv : ∀ W hW x, s W hW (v W hW x) = r W hW x)
    (hrw : ∀ W hW y, r W hW (w W hW y) = s W hW y)
    (W : Z.Opens) (hW : W ≤ p ⁻¹ᵁ V) (x : Γ(M, W)) : u W hW x = v W hW x := by
  have h1 := hr.eq_self hσ hp hM (fun W hW ↦ (w W hW).comp (v W hW))
    (fun hW h x ↦ by rw [LinearMap.comp_apply, hw, hv, LinearMap.comp_apply])
    (fun W hW x ↦ by rw [LinearMap.comp_apply, hrw, hrv]) W hW x
  have h2 := hs.eq_self hσ hp hN (fun W hW ↦ (u W hW).comp (w W hW))
    (fun hW h x ↦ by rw [LinearMap.comp_apply, hu, hw, LinearMap.comp_apply])
    (fun W hW x ↦ by rw [LinearMap.comp_apply, hru, hrw]) W hW (v W hW x)
  simp only [LinearMap.comp_apply] at h1 h2
  rwa [h1] at h2

end Unique

section Glue

variable {Z T : Scheme.{u}} {p : Z ⟶ T} {σ : T ⟶ Z} {ι : Type u} {Zi Ti : ι → Scheme.{u}}
  {m : ∀ i, Zi i ⟶ Z} {j : ∀ i, Ti i ⟶ T} {σi : ∀ i, Ti i ⟶ Zi i}
  [∀ i, IsOpenImmersion (m i)] [∀ i, IsOpenImmersion (j i)]

/-- Trivialised invertible modules on the members of a cover with transition maps keeping the
values glue. -/
theorem exists_glued_trivialised (hσ : σ ≫ p = 𝟙 T)
    (hp : ∀ V : T.Opens, Function.Surjective (p.app V))
    (h : ∀ i, σi i ≫ m i = j i ≫ σ) (hm : ∀ i, (m i).opensRange = p ⁻¹ᵁ (j i).opensRange)
    (hcov : ⨆ i, (j i).opensRange = ⊤)
    (L : ∀ i, (Zi i).Modules) (hL : ∀ i, IsInvertible (L i))
    (α : ∀ i, (pullback (σi i)).obj (L i) ≅ SheafOfModules.unit (Ti i).ringCatSheaf)
    (ht : ∀ i l, ∃ t : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ ((j i).opensRange ⊓ (j l).opensRange) →
        (Γ((pushforward (m i)).obj (L i), W) →ₗ[Γ(Z, W)] Γ((pushforward (m l)).obj (L l), W)),
      (∀ {W W' : Z.Opens} (hW : W ≤ p ⁻¹ᵁ ((j i).opensRange ⊓ (j l).opensRange)) (e : W' ≤ W) x,
        ((pushforward (m l)).obj (L l)).res e (t W hW x) =
          t W' (e.trans hW) (((pushforward (m i)).obj (L i)).res e x)) ∧
      ∀ (W : Z.Opens) (hW : W ≤ p ⁻¹ᵁ ((j i).opensRange ⊓ (j l).opensRange)) x,
        valueFamily (h l) hσ (α l) inf_le_right W hW (t W hW x) =
          valueFamily (h i) hσ (α i) inf_le_left W hW x) :
    ∃ (G : Z.Modules) (_ : IsInvertible G)
      (a : (pullback σ).obj G ≅ SheafOfModules.unit T.ringCatSheaf)
      (e : ∀ i, (pullback (m i)).obj G ≅ L i),
      ∀ i, (pullback (σi i)).map (e i).hom ≫ (α i).hom = (pullbackTrivialisation (h i) a).hom := by
  choose t ht_res ht_val using ht
  have key : ∀ (i l : ι) (V : T.Opens) (hi : V ≤ (j i).opensRange) (hl : V ≤ (j l).opensRange)
      (u : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V →
        (Γ((pushforward (m i)).obj (L i), W) →ₗ[Γ(Z, W)] Γ((pushforward (m l)).obj (L l), W)))
      (_ : ∀ {W W' : Z.Opens} (hW : W ≤ p ⁻¹ᵁ V) (e : W' ≤ W) x,
        ((pushforward (m l)).obj (L l)).res e (u W hW x) =
          u W' (e.trans hW) (((pushforward (m i)).obj (L i)).res e x))
      (_ : ∀ W hW x, valueFamily (h l) hσ (α l) hl W hW (u W hW x) =
        valueFamily (h i) hσ (α i) hi W hW x)
      (W : Z.Opens) (hW : W ≤ p ⁻¹ᵁ V) (x : Γ((pushforward (m i)).obj (L i), W)),
      u W hW x = t i l W (hW.trans (p.preimage_mono (le_inf hi hl))) x := by
    intro i l V hi hl u hu huv W hW x
    exact IsValueOn.eq_of_keep (isValueOn_valueFamily (h i) hσ (hm i) (α i) hi)
      (isValueOn_valueFamily (h l) hσ (hm l) (α l) hl) hσ (hp V)
      (exists_frame_pushforward (hm i) (hL i) hi)
      (exists_frame_pushforward (hm l) (hL l) hl) u
      (fun W hW ↦ t i l W (hW.trans (p.preimage_mono (le_inf hi hl))))
      (fun W hW ↦ t l i W (hW.trans (p.preimage_mono (le_inf hl hi))))
      hu (fun hW e x ↦ ht_res i l _ e x) (fun hW e x ↦ ht_res l i _ e x)
      huv (fun W hW x ↦ ht_val i l W _ x) (fun W hW x ↦ ht_val l i W _ x) W hW x
  have hle : ∀ {i : ι} {W : Z.Opens}, W ≤ (m i).opensRange → W ≤ p ⁻¹ᵁ (j i).opensRange :=
    fun {i _} hW ↦ hW.trans (hm i).le
  let D : Modules.GlueData m :=
    { obj := fun i ↦ (pushforward (m i)).obj (L i)
      map := fun i l W hi hl ↦ t i l W (le_inf (hle hi) (hle hl))
      map_res := fun _ _ e x ↦ ht_res _ _ _ e x
      map_self := fun {i W} hi x ↦ (key i i (j i).opensRange le_rfl le_rfl
        (fun _ _ ↦ LinearMap.id) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) W (hle hi) x).symm
      map_map := fun {i k l W} hi hk hl x ↦ key i l
        ((j i).opensRange ⊓ ((j k).opensRange ⊓ (j l).opensRange)) inf_le_left
        (inf_le_right.trans inf_le_right)
        (fun W hW ↦ (t k l W (hW.trans (p.preimage_mono inf_le_right))).comp
          (t i k W (hW.trans (p.preimage_mono (inf_le_inf_left _ inf_le_left)))))
        (fun hW e x ↦ by rw [LinearMap.comp_apply, ht_res, ht_res, LinearMap.comp_apply])
        (fun W hW x ↦ (ht_val k l W _ _).trans (ht_val i k W _ x)) W
        (le_inf (hle hi) (le_inf (hle hk) (hle hl))) x }
  have hmcov : ⨆ i, (m i).opensRange = ⊤ := by
    refine eq_top_iff.2 fun z _ ↦ ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov.ge (Opens.mem_top (p z)))
    exact Opens.mem_iSup.2 ⟨i, (hm i).ge hi⟩
  let O : T.Modules := SheafOfModules.unit T.ringCatSheaf
  let R : ∀ i, ∀ W : Z.Opens, W ≤ (m i).opensRange →
      (Γ(D.glued, W) →ₗ[Γ(Z, W)] Γ((pushforward σ).obj O, W)) := fun i W hW ↦
    { toFun := fun s ↦ sectionValue (h i) (α i).hom W (preimage_le_of_le hσ (hle hW))
        (D.proj i W hW s)
      map_add' := fun s s' ↦ by
        refine (bijective_appLE (j i) (preimage_le_of_le hσ (hle hW))
          (preimage_preimage_eq (h i) W).le (preimage_preimage_eq (h i) W).ge).1 ?_
        rw [map_add]
        exact ((appLE_sectionValue _ _ _ _).trans (map_add
            (((pullbackPushforwardAdjunction (σi i)).homEquiv _ _ (α i).hom).app _).hom _ _)).trans
          ((congrArg₂ (· + ·) (appLE_sectionValue _ _ _ _).symm
            (appLE_sectionValue _ _ _ _).symm).trans (map_add _ _ _).symm)
      map_smul' := fun a s ↦ by
        rw [LinearMap.map_smul]
        exact sectionValue_smul (h i) (α i).hom _ a _ }
  have hR : ∀ i {W W' : Z.Opens} (hW : W ≤ (m i).opensRange) (e : W' ≤ W) (s : Γ(D.glued, W)),
      ((pushforward σ).obj O).res e (R i W hW s) = R i W' (e.trans hW) (D.glued.res e s) :=
    fun i W W' hW e s ↦ by
      refine (sectionValue_res (h i) (α i).hom (preimage_le_of_le hσ (hle hW)) e
        (D.proj i W hW s)).trans ?_
      exact congrArg _ (D.res_proj hW e s)
  choose φ hφ using fun i ↦ exists_hom_appOn (R i) (hR i)
  obtain ⟨ρ, hρ, -⟩ := existsUnique_hom_of_forall_restrict m hmcov φ fun i l W hi hl s ↦ by
    rw [hφ, hφ]
    change sectionValue (h i) (α i).hom W (preimage_le_of_le hσ (hle hi)) (D.proj i W hi s) =
      sectionValue (h l) (α l).hom W (preimage_le_of_le hσ (hle hl)) (D.proj l W hl s)
    rw [← D.map_proj hi hl s]
    exact (ht_val i l W _ _).symm
  let a₀ : (pullback σ).obj D.glued ⟶ O :=
    ((pullbackPushforwardAdjunction σ).homEquiv _ _).symm ρ
  let e : ∀ i, (pullback (m i)).obj D.glued ≅ L i := fun i ↦
    ((restrictFunctorIsoPullback (m i)).app D.glued).symm ≪≫ D.gluedIso i ≪≫
      (restrictFunctorAdjCounitIso (m i)).app (L i)
  have he : ∀ i, (pullback (σi i)).map (e i).hom ≫ (α i).hom = pullbackValueHom (h i) a₀ := by
    intro i
    apply hom_ext_homEquiv
    refine Eq.trans ?_ (homEquiv_pullbackValueHom (h i) a₀).symm
    refine (congrArg _ (Adjunction.homEquiv_naturality_left _ _ _)).trans ?_
    refine (Adjunction.homEquiv_naturality_right _ _ _).trans ?_
    refine Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.ext fun (s : Γ(D.glued, W)) ↦ ?_
    let W₀ := W ⊓ (m i).opensRange
    have hW₀ : m i ⁻¹ᵁ W ≤ m i ⁻¹ᵁ W₀ := fun z hz ↦ ⟨hz, ⟨z, rfl⟩⟩
    let K : (Zi i).Modules :=
      (pushforward (σi i)).obj (SheafOfModules.unit (Ti i).ringCatSheaf)
    refine res_injective_of_le (M := K) ((m i).preimage_mono inf_le_left) hW₀ ?_
    refine (res_app (M := D.glued) (N := (pushforward (m i)).obj K) _
      (inf_le_left : W₀ ≤ W) s).trans (Eq.trans ?_ (res_app (M := D.glued)
      (N := (pushforward (m i)).obj K) _ (inf_le_left : W₀ ≤ W) s).symm)
    generalize D.glued.res (inf_le_left : W₀ ≤ W) s = s₀
    have hg : ((pullbackPushforwardAdjunction (m i)).homEquiv _ _ (e i).hom).app W₀ s₀ =
        D.proj i W₀ inf_le_right s₀ := by
      refine (homEquiv_pullback_app (m i) _ W₀ s₀).trans ?_
      rw [← GlueData.appOn_gluedIso_hom]
      rfl
    have h1 : ρ.app W₀ s₀ = R i W₀ inf_le_right s₀ := by
      rw [← appOn_map (f := m i) ρ W₀ inf_le_right, hρ, hφ]
    refine (congrArg (adjValue (α i).hom _) hg).trans ?_
    refine (appLE_sectionValue (h i) (α i).hom
      (preimage_le_of_le hσ (hle inf_le_right)) _).symm.trans ?_
    have h2 : ((pullbackPushforwardAdjunction σ).homEquiv D.glued O a₀) = ρ :=
      Equiv.apply_symm_apply _ _
    rw [h2]
    exact congrArg ((j i).appLE (σ ⁻¹ᵁ W₀) (σi i ⁻¹ᵁ m i ⁻¹ᵁ W₀)
      (preimage_preimage_eq (h i) W₀).le) h1.symm
  have hiso : IsIso a₀ := by
    refine isIso_of_forall_restrict j hcov a₀ fun i ↦ ?_
    rw [NatIso.isIso_map_iff (restrictFunctorIsoPullback (j i))]
    have h1 : IsIso (pullbackValueHom (h i) a₀) :=
      he i ▸ Iso.isIso_hom ((pullback (σi i)).mapIso (e i) ≪≫ α i)
    unfold pullbackValueHom at h1
    have h2 := @IsIso.of_isIso_comp_left _ _ _ _ _
      ((pullbackComp (σi i) (m i)).hom.app D.glued) _ inferInstance h1
    have h3 := @IsIso.of_isIso_comp_left _ _ _ _ _
      ((pullbackCongr (h i)).hom.app D.glued) _ inferInstance h2
    have h4 := @IsIso.of_isIso_comp_left _ _ _ _ _
      ((pullbackComp (j i) σ).inv.app D.glued) _ inferInstance h3
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (pullbackUnitIso (j i)).isIso_hom h4
  exact ⟨D.glued, D.isInvertible_glued hmcov fun i ↦
      (hL i).of_iso ((restrictFunctorAdjCounitIso (m i)).app (L i)).symm,
    asIso a₀, e, fun i ↦ (he i).trans (pullbackTrivialisation_asIso_hom (h i) a₀).symm⟩

end Glue

section Separation

variable {Z T : Scheme.{u}} {p : Z ⟶ T} {σ : T ⟶ Z} {ι : Type u} {Zi Ti : ι → Scheme.{u}}
  {m : ∀ i, Zi i ⟶ Z} {j : ∀ i, Ti i ⟶ T} {σi : ∀ i, Ti i ⟶ Zi i}
  [∀ i, IsOpenImmersion (m i)] [∀ i, IsOpenImmersion (j i)]

/-- An isomorphism on a member of the cover respecting the trivialisations gives linear maps on
the sections over the opens inside that member, keeping the values. -/
theorem exists_keep_on_member (hσ : σ ≫ p = 𝟙 T) (h : ∀ i, σi i ≫ m i = j i ≫ σ)
    (hm : ∀ i, (m i).opensRange = p ⁻¹ᵁ (j i).opensRange) {L L' : Z.Modules}
    (α : (pullback σ).obj L ≅ SheafOfModules.unit T.ringCatSheaf)
    (α' : (pullback σ).obj L' ≅ SheafOfModules.unit T.ringCatSheaf) (i : ι)
    (e : (pullback (m i)).obj L ≅ (pullback (m i)).obj L')
    (he : (pullback (σi i)).map e.hom ≫ (pullbackTrivialisation (h i) α').hom =
      (pullbackTrivialisation (h i) α).hom) :
    ∃ t : ∀ W : Z.Opens, W ≤ (m i).opensRange →
        (Γ((pushforward (𝟙 Z)).obj L, W) →ₗ[Γ(Z, W)] Γ((pushforward (𝟙 Z)).obj L', W)),
      (∀ {W W' : Z.Opens} (hW : W ≤ (m i).opensRange) (e : W' ≤ W) x,
        ((pushforward (𝟙 Z)).obj L').res e (t W hW x) =
          t W' (e.trans hW) (((pushforward (𝟙 Z)).obj L).res e x)) ∧
      ∀ (W : Z.Opens) (_ : W ≤ (m i).opensRange) (hV : σ ⁻¹ᵁ W ≤ (𝟙 T : T ⟶ T).opensRange) hW x,
        sectionValue ((Category.comp_id σ).trans (Category.id_comp σ).symm) α'.hom W hV (t W hW x) =
          sectionValue ((Category.comp_id σ).trans (Category.id_comp σ).symm) α.hom W hV x := by
  have hr : σ ⁻¹ᵁ (m i ≫ 𝟙 Z).opensRange ≤ (j i ≫ 𝟙 T).opensRange := by
    simp only [Category.comp_id]
    exact preimage_le_of_le hσ (hm i).le
  obtain ⟨t, ht, hv⟩ := exists_transition (mi := 𝟙 Z) (mj := 𝟙 Z) (ji := 𝟙 T) (jj := 𝟙 T)
    (σi := σ) (σj := σ) ((Category.comp_id σ).trans (Category.id_comp σ).symm)
    ((Category.comp_id σ).trans (Category.id_comp σ).symm) (h i) (h i) rfl rfl α α' e he hr
  have hid : ∀ {W : Z.Opens}, W ≤ (m i).opensRange → W ≤ (m i ≫ 𝟙 Z).opensRange := fun hW ↦
    hW.trans (by simp only [Category.comp_id]; exact le_rfl)
  exact ⟨fun W hW ↦ t W (hid hW), fun hW e x ↦ ht (hid hW) e x,
    fun W _ hV hW x ↦ hv W (hid hW) hV hV x⟩

/-- Trivialised invertible modules isomorphic on each member of a cover are isomorphic. -/
theorem exists_iso_trivialised (hσ : σ ≫ p = 𝟙 T)
    (hp : ∀ V : T.Opens, Function.Surjective (p.app V))
    (h : ∀ i, σi i ≫ m i = j i ≫ σ) (hm : ∀ i, (m i).opensRange = p ⁻¹ᵁ (j i).opensRange)
    (hcov : ⨆ i, (j i).opensRange = ⊤) {L L' : Z.Modules} (hL : IsInvertible L)
    (hL' : IsInvertible L')
    (α : (pullback σ).obj L ≅ SheafOfModules.unit T.ringCatSheaf)
    (α' : (pullback σ).obj L' ≅ SheafOfModules.unit T.ringCatSheaf)
    (he : ∀ i, ∃ e : (pullback (m i)).obj L ≅ (pullback (m i)).obj L',
      (pullback (σi i)).map e.hom ≫ (pullbackTrivialisation (h i) α').hom =
        (pullbackTrivialisation (h i) α).hom) :
    ∃ e : L ≅ L', (pullback σ).map e.hom ≫ α'.hom = α.hom := by
  choose e he using he
  choose t ht htv using fun i ↦ exists_keep_on_member hσ h hm α α' i (e i) (he i)
  choose t' ht' htv' using fun i ↦ exists_keep_on_member hσ h hm α' α i (e i).symm <| by
    refine (congrArg (_ ≫ ·) (he i).symm).trans ?_
    exact ((pullback (σi i)).mapIso (e i)).inv_hom_id_assoc _
  have h₁ : σ ≫ 𝟙 Z = 𝟙 T ≫ σ := (Category.comp_id σ).trans (Category.id_comp σ).symm
  have hm₁ : (𝟙 Z : Z ⟶ Z).opensRange = p ⁻¹ᵁ (𝟙 T : T ⟶ T).opensRange := by
    simp only [Scheme.Hom.opensRange_of_isIso]
    rfl
  have hV₁ : ∀ {V : T.Opens}, V ≤ (𝟙 T : T ⟶ T).opensRange := fun {V} ↦
    le_top.trans (Scheme.Hom.opensRange_of_isIso _).ge
  have hle : ∀ {i : ι} {W : Z.Opens}, W ≤ (m i).opensRange → W ≤ p ⁻¹ᵁ (j i).opensRange :=
    fun {i _} hW ↦ hW.trans (hm i).le
  have hmcov : ⨆ i, (m i).opensRange = ⊤ := by
    refine eq_top_iff.2 fun z _ ↦ ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov.ge (Opens.mem_top (p z)))
    exact Opens.mem_iSup.2 ⟨i, (hm i).ge hi⟩
  have hinv : ∀ (i : ι) {W : Z.Opens} (hW : W ≤ (m i).opensRange) x, t' i W hW (t i W hW x) = x :=
    fun i W hW x ↦ (isValueOn_valueFamily h₁ hσ hm₁ α (V := (j i).opensRange) hV₁).eq_self hσ
      (hp _) (exists_frame_pushforward hm₁ hL hV₁)
      (fun W hW ↦ (t' i W (hW.trans (hm i).ge)).comp (t i W (hW.trans (hm i).ge)))
      (fun hW e x ↦ by rw [LinearMap.comp_apply, ht', ht, LinearMap.comp_apply])
      (fun W hW x ↦ (htv' i W (hW.trans (hm i).ge) _ _ _).trans
        (htv i W (hW.trans (hm i).ge) _ _ x)) W (hle hW) x
  have hinv' : ∀ (i : ι) {W : Z.Opens} (hW : W ≤ (m i).opensRange) x, t i W hW (t' i W hW x) = x :=
    fun i W hW x ↦ (isValueOn_valueFamily h₁ hσ hm₁ α' (V := (j i).opensRange) hV₁).eq_self hσ
      (hp _) (exists_frame_pushforward hm₁ hL' hV₁)
      (fun W hW ↦ (t i W (hW.trans (hm i).ge)).comp (t' i W (hW.trans (hm i).ge)))
      (fun hW e x ↦ by rw [LinearMap.comp_apply, ht, ht', LinearMap.comp_apply])
      (fun W hW x ↦ (htv i W (hW.trans (hm i).ge) _ _ _).trans
        (htv' i W (hW.trans (hm i).ge) _ _ x)) W (hle hW) x
  choose φ hφ using fun i ↦ exists_hom_appOn (t i) (ht i)
  choose φ' hφ' using fun i ↦ exists_hom_appOn (t' i) (ht' i)
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_hom_of_forall_restrict m hmcov φ fun i l W hi hl x ↦ by
    rw [hφ, hφ]
    exact IsValueOn.eq_of_keep
      (isValueOn_valueFamily h₁ hσ hm₁ α (V := (j i).opensRange ⊓ (j l).opensRange) hV₁)
      (isValueOn_valueFamily h₁ hσ hm₁ α' hV₁) hσ (hp _)
      (exists_frame_pushforward hm₁ hL hV₁) (exists_frame_pushforward hm₁ hL' hV₁)
      (fun W hW ↦ t i W ((hW.trans (p.preimage_mono inf_le_left)).trans (hm i).ge))
      (fun W hW ↦ t l W ((hW.trans (p.preimage_mono inf_le_right)).trans (hm l).ge))
      (fun W hW ↦ t' i W ((hW.trans (p.preimage_mono inf_le_left)).trans (hm i).ge))
      (fun hW e x ↦ ht i _ e x) (fun hW e x ↦ ht l _ e x) (fun hW e x ↦ ht' i _ e x)
      (fun W hW x ↦ htv i W ((hW.trans (p.preimage_mono inf_le_left)).trans (hm i).ge) _ _ x)
      (fun W hW x ↦ htv l W ((hW.trans (p.preimage_mono inf_le_right)).trans (hm l).ge) _ _ x)
      (fun W hW x ↦ htv' i W ((hW.trans (p.preimage_mono inf_le_left)).trans (hm i).ge) _ _ x)
      W (le_inf (hle hi) (hle hl)) x
  have : IsIso Φ := isIso_of_forall_restrict m hmcov Φ fun i ↦ by
    rw [hΦ]
    exact ⟨φ' i, hom_ext_appOn fun W hW x ↦ by rw [appOn_comp, hφ, hφ', appOn_id, hinv],
      hom_ext_appOn fun W hW x ↦ by rw [appOn_comp, hφ, hφ', appOn_id, hinv']⟩
  refine ⟨((pushforwardId Z).app L).symm ≪≫ asIso Φ ≪≫ (pushforwardId Z).app L', ?_⟩
  refine ((pullbackPushforwardAdjunction σ).homEquiv _ _).injective ?_
  refine (Adjunction.homEquiv_naturality_left _ _ _).trans ?_
  refine Modules.hom_ext _ _ fun W ↦ AddCommGrpCat.ext fun (x : Γ(L, W)) ↦ ?_
  refine eq_of_forall_res_eq
    (M := (pushforward σ).obj (SheafOfModules.unit T.ringCatSheaf : T.Modules))
    (fun i ↦ W ⊓ (m i).opensRange) (fun i ↦ inf_le_left) (le_iSup_inf_opensRange hmcov W)
    fun i ↦ ?_
  rw [res_app, res_app]
  suffices key : ∀ y : Γ((pushforward (𝟙 Z)).obj L, W ⊓ (m i).opensRange),
      adjValue α'.hom (W ⊓ (m i).opensRange) (Φ.app _ y) = adjValue α.hom _ y from key _
  intro y
  have hΦy : Φ.app (W ⊓ (m i).opensRange) y = t i _ inf_le_right y := by
    rw [← appOn_map (f := m i) Φ _ inf_le_right, hΦ, hφ]
  rw [hΦy]
  exact ((appLE_sectionValue h₁ α'.hom hV₁ _).symm.trans (congrArg ((𝟙 T : T ⟶ T).appLE _ _
      (preimage_preimage_eq h₁ (W ⊓ (m i).opensRange)).le)
    (htv i _ inf_le_right hV₁ inf_le_right y))).trans (appLE_sectionValue h₁ α.hom hV₁ y)

end Separation

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
