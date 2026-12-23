import Canon.ClassicalLanglands.Picard.Rigidified
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiRigid
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Values along a section of modules given on open subschemes

For a commutative square of a section `σ : T ⟶ Z`, open immersions `m : Z' ⟶ Z`, `j : T' ⟶ T`
and a section `σ' : T' ⟶ Z'`, a trivialisation of a module `L` on `Z'` along `σ'` gives values in
the functions of `T` to the sections of `m_* L` over small opens. An isomorphism of the inverse
images of two such modules on an open subscheme that respects the trivialisations gives linear
maps between their sections keeping the values.

## Main results

* `AlgebraicGeometry.Scheme.Modules.sectionValue`: the values.
* `AlgebraicGeometry.Scheme.Modules.exists_transition`: the transition maps.
* `AlgebraicGeometry.Scheme.Modules.exists_mem_basicOpen_sectionValue`: some value is invertible
  near each point.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

lemma bijective_appLE (f : X ⟶ Y) [IsOpenImmersion f] {U : Y.Opens} {V : X.Opens}
    (h : U ≤ f.opensRange) (e : V ≤ f ⁻¹ᵁ U) (e' : f ⁻¹ᵁ U ≤ V) :
    Function.Bijective (f.appLE U V e) := by
  obtain rfl := le_antisymm e e'
  have := f.isIso_app U h
  rw [← Scheme.Hom.app_eq_appLE]
  exact ConcreteCategory.bijective_of_isIso _

lemma bijective_res {M : X.Modules} {U V : X.Opens} (h : V ≤ U) (h' : U ≤ V) :
    Function.Bijective (M.res h) :=
  ⟨res_injective_of_le h h', fun x ↦ ⟨M.res h' x, by rw [res_res, res_self]⟩⟩

/-- On opens inside the range of an open immersion a section is its inverse image. -/
lemma bijective_pullbackUnit_app (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) {U : Y.Opens}
    (hU : U ≤ f.opensRange) :
    Function.Bijective (((pullbackPushforwardAdjunction f).unit.app M).app U) := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction f)
    (pullbackPushforwardAdjunction f) M]
  change Function.Bijective (fun x ↦ ((restrictFunctorIsoPullback f).hom.app M).app (f ⁻¹ᵁ U)
    (M.res (f.image_preimage_le U) x))
  exact (ConcreteCategory.bijective_of_isIso
    (((restrictFunctorIsoPullback f).hom.app M).app (f ⁻¹ᵁ U))).comp
      (bijective_res _ (image_preimage_eq_of_le hU).ge)

/-- The unit of a morphism of schemes on sections is the comorphism. -/
lemma unitToPushforward_app (f : X ⟶ Y) (U : Y.Opens) (a : Γ(Y, U)) :
    Modules.Hom.app (unitToPushforward f) U a = f.app U a :=
  rfl

section Value

variable {Z Z' T T' : Scheme.{u}} {σ : T ⟶ Z} {σ' : T' ⟶ Z'} {m : Z' ⟶ Z} {j : T' ⟶ T}
  [IsOpenImmersion j] (h : σ' ≫ m = j ≫ σ) {L : Z'.Modules}
  (α : (pullback σ').obj L ⟶ SheafOfModules.unit T'.ringCatSheaf)

omit [IsOpenImmersion j] in
include h in
lemma preimage_preimage_eq (W : Z.Opens) : σ' ⁻¹ᵁ m ⁻¹ᵁ W = j ⁻¹ᵁ σ ⁻¹ᵁ W := by
  rw [← Scheme.Hom.comp_preimage, h, Scheme.Hom.comp_preimage]

/-- The trivialisation as a map from sections to functions. -/
def adjValue (U : Z'.Opens) (x : Γ(L, U)) : Γ(T', σ' ⁻¹ᵁ U) :=
  ((pullbackPushforwardAdjunction σ').homEquiv _ _ α).app U x

omit [IsOpenImmersion j] in
/-- Values after a map of modules. -/
lemma adjValue_app {L' : Z'.Modules} (e : L ⟶ L')
    (α' : (pullback σ').obj L' ⟶ SheafOfModules.unit T'.ringCatSheaf)
    (he : (pullback σ').map e ≫ α' = α) (U : Z'.Opens) (x : Γ(L, U)) :
    adjValue α' U (e.app U x) = adjValue α U x := by
  subst he
  exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ Modules.Hom.app φ U)
    ((pullbackPushforwardAdjunction σ').homEquiv_naturality_left e α').symm) x

omit [IsOpenImmersion j] in
lemma adjValue_res {U U' : Z'.Opens} (e : U' ≤ U) (x : Γ(L, U)) :
    T'.presheaf.map (homOfLE (σ'.preimage_mono e)).op (adjValue α U x) =
      adjValue α U' (L.res e x) :=
  res_app ((pullbackPushforwardAdjunction σ').homEquiv _ _ α) e x

omit [IsOpenImmersion j] in
lemma adjValue_smul {U : Z'.Opens} (a : Γ(Z', U)) (x : Γ(L, U)) :
    adjValue α U (a • x) = σ'.app U a * adjValue α U x :=
  ((pullbackPushforwardAdjunction σ').homEquiv _ _ α).app_smul a x

/-- The value along `σ` of a section of `m_* L` over an open mapped by `σ` into the range of `j`. -/
def sectionValue (W : Z.Opens) (hW : σ ⁻¹ᵁ W ≤ j.opensRange)
    (x : Γ((pushforward m).obj L, W)) : Γ(T, σ ⁻¹ᵁ W) :=
  (Equiv.ofBijective _ (bijective_appLE j hW (preimage_preimage_eq h W).le
    (preimage_preimage_eq h W).ge)).symm (adjValue α (m ⁻¹ᵁ W) x)

lemma appLE_sectionValue {W : Z.Opens} (hW : σ ⁻¹ᵁ W ≤ j.opensRange)
    (x : Γ((pushforward m).obj L, W)) :
    j.appLE (σ ⁻¹ᵁ W) (σ' ⁻¹ᵁ m ⁻¹ᵁ W) (preimage_preimage_eq h W).le
      (sectionValue h α W hW x) = adjValue α (m ⁻¹ᵁ W) x :=
  Equiv.apply_symm_apply (Equiv.ofBijective _ (bijective_appLE j hW (preimage_preimage_eq h W).le
    (preimage_preimage_eq h W).ge)) _

lemma sectionValue_res {W W' : Z.Opens} (hW : σ ⁻¹ᵁ W ≤ j.opensRange) (e : W' ≤ W)
    (x : Γ((pushforward m).obj L, W)) :
    T.presheaf.map (homOfLE (σ.preimage_mono e)).op (sectionValue h α W hW x) =
      sectionValue h α W' ((σ.preimage_mono e).trans hW) (((pushforward m).obj L).res e x) := by
  refine (bijective_appLE j ((σ.preimage_mono e).trans hW) (preimage_preimage_eq h W').le
    (preimage_preimage_eq h W').ge).1 ?_
  rw [appLE_sectionValue]
  refine Eq.trans ?_ (adjValue_res α (m.preimage_mono e) x)
  rw [← appLE_sectionValue h α hW x, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

lemma sectionValue_smul {W : Z.Opens} (hW : σ ⁻¹ᵁ W ≤ j.opensRange) (a : Γ(Z, W))
    (x : Γ((pushforward m).obj L, W)) :
    sectionValue h α W hW (a • x) = σ.app W a * sectionValue h α W hW x := by
  refine (bijective_appLE j hW (preimage_preimage_eq h W).le
    (preimage_preimage_eq h W).ge).1 ?_
  rw [map_mul, appLE_sectionValue, appLE_sectionValue]
  refine (adjValue_smul α (m.app W a) x).trans (congrArg (· * _) ?_)
  have e1 : m.app W ≫ σ'.app (m ⁻¹ᵁ W) =
      σ.app W ≫ j.appLE (σ ⁻¹ᵁ W) (σ' ⁻¹ᵁ m ⁻¹ᵁ W) (preimage_preimage_eq h W).le := by
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, h]
  exact ConcreteCategory.congr_hom e1 a

omit [IsOpenImmersion j] in
/-- A map killing the adjoint of an epimorphism on all sections is zero. -/
lemma eq_zero_of_forall_app_homEquiv {O K : T'.Modules} (β : (pullback σ').obj L ⟶ O)
    (hβ : Epi β) (q : O ⟶ K) (hq : ∀ (U : Z'.Opens) (x : Γ(L, U)),
      q.app (σ' ⁻¹ᵁ U) (((pullbackPushforwardAdjunction σ').homEquiv _ _ β).app U x) = 0) :
    q = 0 := by
  have h1 : (pullbackPushforwardAdjunction σ').homEquiv _ _ β ≫ (pushforward σ').map q = 0 :=
    Modules.hom_ext _ _ fun U ↦ AddCommGrpCat.ext fun (x : Γ(L, U)) ↦ hq U x
  rw [← Adjunction.homEquiv_naturality_right] at h1
  have h := Adjunction.homEquiv_counit (adj := pullbackPushforwardAdjunction σ') _ _
    ((pullbackPushforwardAdjunction σ').homEquiv _ _ (β ≫ q))
  rw [Equiv.symm_apply_apply, h1] at h
  refine (cancel_epi β).1 (h.trans ?_)
  simp

/-- Near each point some section has invertible value. -/
theorem exists_mem_basicOpen_sectionValue (hα : IsIso α) [IsOpenImmersion m]
    (hr : σ ⁻¹ᵁ m.opensRange ≤ j.opensRange) {t : T} (ht : t ∈ j.opensRange) :
    ∃ (W : Z.Opens) (hW : σ ⁻¹ᵁ W ≤ j.opensRange) (_ : W ≤ m.opensRange)
      (x : Γ((pushforward m).obj L, W)), t ∈ T.basicOpen (sectionValue h α W hW x) := by
  obtain ⟨t', rfl⟩ := ht
  let g := T'.fromSpecResidueField t'
  let K : T'.Modules :=
    (pushforward g).obj (SheafOfModules.unit (Spec (T'.residueField t')).ringCatSheaf)
  by_contra hcon
  push Not at hcon
  have hzero : ∀ (U : Z'.Opens) (x : Γ(L, U)), g.app (σ' ⁻¹ᵁ U) (adjValue α U x) = 0 := by
    intro U x
    have hnot : t' ∉ T'.basicOpen (adjValue α U x) := by
      intro hmem
      let W := m ''ᵁ U
      have hW : σ ⁻¹ᵁ W ≤ j.opensRange :=
        (σ.preimage_mono (m.image_le_opensRange U)).trans hr
      have hU : m ⁻¹ᵁ W ≤ U := (m.preimage_image_eq U).le
      have hU' : U ≤ m ⁻¹ᵁ W := (m.preimage_image_eq U).ge
      let y : Γ((pushforward m).obj L, W) := L.res hU x
      refine hcon W hW (m.image_le_opensRange U) y ?_
      have h1 : t' ∈ T'.basicOpen (adjValue α (m ⁻¹ᵁ W) y) := by
        have h2 : adjValue α (m ⁻¹ᵁ W) y =
            T'.presheaf.map (homOfLE (σ'.preimage_mono hU)).op (adjValue α U x) :=
          (adjValue_res α hU x).symm
        rw [h2, Scheme.basicOpen_res]
        exact ⟨σ'.preimage_mono hU' (T'.basicOpen_le _ hmem), hmem⟩
      rw [← appLE_sectionValue h α hW y, Scheme.basicOpen_appLE] at h1
      exact h1.2
    rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen, eq_bot_iff]
    intro z hz
    have hz' : g z = t' := (Scheme.range_fromSpecResidueField t').subset ⟨z, rfl⟩
    exact (hnot (hz' ▸ hz)).elim
  have hq := eq_zero_of_forall_app_homEquiv (O :=
    (SheafOfModules.unit T'.ringCatSheaf : T'.Modules))
    (K := K) α (IsIso.epi_of_iso α) (unitToPushforward g) hzero
  have h1 : g.app ⊤ 1 = 0 := by
    have h0 := unitToPushforward_app g ⊤ 1
    rw [hq] at h0
    exact h0.symm.trans rfl
  rw [map_one] at h1
  have h2 := congrArg (Scheme.ΓSpecIso (T'.residueField t')).hom h1
  exact one_ne_zero ((map_one (Scheme.ΓSpecIso (T'.residueField t')).hom.hom).symm.trans
    (h2.trans (map_zero (Scheme.ΓSpecIso (T'.residueField t')).hom.hom)))

end Value

section Transition

variable {Z T Zi Zj Z'' Ti Tj T'' : Scheme.{u}} {σ : T ⟶ Z} {σi : Ti ⟶ Zi} {σj : Tj ⟶ Zj}
  {σ'' : T'' ⟶ Z''} {mi : Zi ⟶ Z} {mj : Zj ⟶ Z} {ji : Ti ⟶ T} {jj : Tj ⟶ T} {a' : Z'' ⟶ Zi}
  {b' : Z'' ⟶ Zj} {a : T'' ⟶ Ti} {b : T'' ⟶ Tj} {Li : Zi.Modules} {Lj : Zj.Modules}
  [IsOpenImmersion mi] [IsOpenImmersion mj] [IsOpenImmersion ji] [IsOpenImmersion jj]
  [IsOpenImmersion a'] [IsOpenImmersion b'] [IsOpenImmersion a]

omit [IsOpenImmersion ji] [IsOpenImmersion jj] [IsOpenImmersion a] in
/-- Sections over a small open of the big scheme are their inverse images. -/
lemma bijective_pullbackUnit_app_preimage (L : Zi.Modules) {W : Z.Opens}
    (hW : W ≤ (a' ≫ mi).opensRange) :
    Function.Bijective (((pullbackPushforwardAdjunction a').unit.app L).app (mi ⁻¹ᵁ W)) := by
  refine bijective_pullbackUnit_app a' L fun z hz ↦ ?_
  obtain ⟨y, hy⟩ := hW hz
  exact ⟨y, mi.isOpenEmbedding.injective hy⟩

omit [IsOpenImmersion mj] [IsOpenImmersion jj] [IsOpenImmersion b'] in
/-- The sections of the two composites that define a pulled back trivialisation. -/
lemma app_app_eq_appLE (hb : σ'' ≫ b' = b ≫ σj) {N : Z''.Modules} (η : Lj ⟶ (pushforward b').obj N)
    (δ : N ⟶ (pushforward σ'').obj (SheafOfModules.unit T''.ringCatSheaf))
    (β : Lj ⟶ (pushforward σj).obj (SheafOfModules.unit Tj.ringCatSheaf))
    (h : η ≫ (pushforward b').map δ = β ≫ (pushforward σj).map (unitToPushforward b) ≫
      (pushforwardComp b σj).hom.app _ ≫ (pushforwardCongr hb).inv.app _ ≫
        (pushforwardComp σ'' b').inv.app _) (U : Zj.Opens) (y : Γ(Lj, U)) :
    (δ.app (b' ⁻¹ᵁ U) (η.app U y) : Γ(T'', σ'' ⁻¹ᵁ b' ⁻¹ᵁ U)) =
      b.appLE (σj ⁻¹ᵁ U) (σ'' ⁻¹ᵁ b' ⁻¹ᵁ U) (preimage_preimage_eq hb U).le
        (β.app U y : Γ(Tj, σj ⁻¹ᵁ U)) :=
  ConcreteCategory.congr_hom (congrArg (fun φ ↦ Modules.Hom.app φ U) h) y

omit [IsOpenImmersion mj] [IsOpenImmersion jj] [IsOpenImmersion b'] in
/-- The values of a pulled back trivialisation are the functions pulled back. -/
lemma adjValue_unit_app (hb : σ'' ≫ b' = b ≫ σj) {N : Z''.Modules} (η : Lj ⟶ (pushforward b').obj N)
    (δ : (pullback σ'').obj N ⟶ SheafOfModules.unit T''.ringCatSheaf)
    (β : (pullback σj).obj Lj ⟶ SheafOfModules.unit Tj.ringCatSheaf)
    (h : η ≫ (pushforward b').map ((pullbackPushforwardAdjunction σ'').homEquiv _ _ δ) =
      (pullbackPushforwardAdjunction σj).homEquiv _ _ β ≫
      (pushforward σj).map (unitToPushforward b) ≫
      (pushforwardComp b σj).hom.app _ ≫ (pushforwardCongr hb).inv.app _ ≫
        (pushforwardComp σ'' b').inv.app _) (U : Zj.Opens) (y : Γ(Lj, U)) :
    adjValue δ (b' ⁻¹ᵁ U) (η.app U y) =
      b.appLE (σj ⁻¹ᵁ U) (σ'' ⁻¹ᵁ b' ⁻¹ᵁ U) (preimage_preimage_eq hb U).le (adjValue β U y) :=
  app_app_eq_appLE hb η _ _ h U y

/-- An isomorphism of inverse images respecting the trivialisations gives transition maps keeping
the values. -/
theorem exists_transition (hi : σi ≫ mi = ji ≫ σ) (hj : σj ≫ mj = jj ≫ σ)
    (ha : σ'' ≫ a' = a ≫ σi) (hb : σ'' ≫ b' = b ≫ σj) (hm : b' ≫ mj = a' ≫ mi)
    (hk : b ≫ jj = a ≫ ji)
    (αi : (pullback σi).obj Li ≅ SheafOfModules.unit Ti.ringCatSheaf)
    (αj : (pullback σj).obj Lj ≅ SheafOfModules.unit Tj.ringCatSheaf)
    (e : (pullback a').obj Li ≅ (pullback b').obj Lj)
    (he : (pullback σ'').map e.hom ≫ (pullbackTrivialisation hb αj).hom =
      (pullbackTrivialisation ha αi).hom)
    (hr : σ ⁻¹ᵁ (a' ≫ mi).opensRange ≤ (a ≫ ji).opensRange) :
    ∃ t : ∀ W : Z.Opens, W ≤ (a' ≫ mi).opensRange →
        (Γ((pushforward mi).obj Li, W) →ₗ[Γ(Z, W)] Γ((pushforward mj).obj Lj, W)),
      (∀ {W W' : Z.Opens} (hW : W ≤ (a' ≫ mi).opensRange) (h : W' ≤ W) x,
        ((pushforward mj).obj Lj).res h (t W hW x) =
          t W' (h.trans hW) (((pushforward mi).obj Li).res h x)) ∧
      ∀ (W : Z.Opens) (hW : W ≤ (a' ≫ mi).opensRange) (hwi : σ ⁻¹ᵁ W ≤ ji.opensRange)
        (hwj : σ ⁻¹ᵁ W ≤ jj.opensRange) x,
        sectionValue hj αj.hom W hwj (t W hW x) = sectionValue hi αi.hom W hwi x := by
  let n := a' ≫ mi
  let Ni : Z.Modules := (pushforward n).obj ((pullback a').obj Li)
  let Nj : Z.Modules := (pushforward n).obj ((pullback b').obj Lj)
  let Qi : (pushforward mi).obj Li ⟶ Ni :=
    (pushforward mi).map ((pullbackPushforwardAdjunction a').unit.app Li) ≫
      (pushforwardComp a' mi).hom.app _
  let Qj : (pushforward mj).obj Lj ⟶ Nj :=
    (pushforward mj).map ((pullbackPushforwardAdjunction b').unit.app Lj) ≫
      (pushforwardComp b' mj).hom.app _ ≫ (pushforwardCongr hm).hom.app _
  let E : Ni ⟶ Nj := (pushforward n).map e.hom
  have hQj : ∀ W : Z.Opens, W ≤ n.opensRange → Function.Bijective (Qj.app W) := fun W hW ↦ by
    have hW' : W ≤ (b' ≫ mj).opensRange := by simp only [hm]; exact hW
    have h1 := bijective_pullbackUnit_app_preimage (a' := b') (mi := mj) Lj hW'
    have h2 : Function.Bijective (((pushforwardCongr hm).hom.app
        ((pullback b').obj Lj)).app W) := ConcreteCategory.bijective_of_isIso _
    exact h2.comp h1
  let lin : ∀ {M N : Z.Modules} (φ : M ⟶ N) (W : Z.Opens), Γ(M, W) →ₗ[Γ(Z, W)] Γ(N, W) :=
    fun φ W ↦
      { toFun := φ.app W, map_add' := map_add _, map_smul' := fun r x ↦ φ.app_smul r x }
  let t : ∀ W : Z.Opens, W ≤ n.opensRange →
      (Γ((pushforward mi).obj Li, W) →ₗ[Γ(Z, W)] Γ((pushforward mj).obj Lj, W)) := fun W hW ↦
    ((LinearEquiv.ofBijective (lin Qj W) (hQj W hW)).symm : _ →ₗ[Γ(Z, W)] _).comp (lin (Qi ≫ E) W)
  have ht : ∀ (W : Z.Opens) (hW : W ≤ n.opensRange) (x), Qj.app W (t W hW x) =
      E.app W (Qi.app W x) := fun W hW x ↦
    (LinearEquiv.ofBijective (lin Qj W) (hQj W hW)).apply_symm_apply _
  refine ⟨t, fun {W W'} hW h x ↦ (hQj W' (h.trans hW)).1 ?_,
    fun W hW hwi hwj x ↦ ?_⟩
  · rw [← res_app Qj h, ht W hW, ht W' (h.trans hW), res_app E, res_app Qi]
  · have hb' : ∀ (U : Zj.Opens) (y : Γ(Lj, U)),
        adjValue (pullbackTrivialisation hb αj).hom (b' ⁻¹ᵁ U)
            (((pullbackPushforwardAdjunction b').unit.app Lj).app U y) =
          b.appLE (σj ⁻¹ᵁ U) (σ'' ⁻¹ᵁ b' ⁻¹ᵁ U) (preimage_preimage_eq hb U).le
            (adjValue αj.hom U y) := by
      intro U y
      have := homEquiv_pullbackTrivialisation hb αj
      rw [Adjunction.homEquiv_unit (adj := pullbackPushforwardAdjunction b')] at this
      exact adjValue_unit_app hb _ _ _ this U y
    have ha' : ∀ (U : Zi.Opens) (y : Γ(Li, U)),
        adjValue (pullbackTrivialisation ha αi).hom (a' ⁻¹ᵁ U)
            (((pullbackPushforwardAdjunction a').unit.app Li).app U y) =
          a.appLE (σi ⁻¹ᵁ U) (σ'' ⁻¹ᵁ a' ⁻¹ᵁ U) (preimage_preimage_eq ha U).le
            (adjValue αi.hom U y) := by
      intro U y
      have := homEquiv_pullbackTrivialisation ha αi
      rw [Adjunction.homEquiv_unit (adj := pullbackPushforwardAdjunction a')] at this
      exact adjValue_unit_app ha _ _ _ this U y
    have hk' : σ ⁻¹ᵁ W ≤ (a ≫ ji).opensRange := (σ.preimage_mono hW).trans hr
    have hek : σ'' ⁻¹ᵁ n ⁻¹ᵁ W = (a ≫ ji) ⁻¹ᵁ σ ⁻¹ᵁ W := preimage_preimage_eq
      (σ := σ) (σ' := σ'') (m := n) (j := a ≫ ji)
      (by rw [← Category.assoc, ha, Category.assoc, hi, Category.assoc]) W
    refine (bijective_appLE (a ≫ ji) hk' hek.le hek.ge).1 ?_
    have key : adjValue (pullbackTrivialisation hb αj).hom (n ⁻¹ᵁ W) (Qj.app W (t W hW x)) =
        adjValue (pullbackTrivialisation ha αi).hom (n ⁻¹ᵁ W) (Qi.app W x) := by
      rw [ht W hW]
      exact adjValue_app _ e.hom _ he (n ⁻¹ᵁ W) _
    have hle : n ⁻¹ᵁ W ≤ b' ⁻¹ᵁ mj ⁻¹ᵁ W :=
      le_of_eq (by simp only [n, ← Scheme.Hom.comp_preimage, hm])
    refine Eq.trans ?_ (Eq.trans key ?_)
    · refine Eq.trans ?_ (adjValue_res (pullbackTrivialisation hb αj).hom hle
        (((pullbackPushforwardAdjunction b').unit.app Lj).app (mj ⁻¹ᵁ W) (t W hW x)))
      refine Eq.trans ?_ (congrArg (T''.presheaf.map (homOfLE (σ''.preimage_mono hle)).op)
        (hb' (mj ⁻¹ᵁ W) (t W hW x))).symm
      rw [← appLE_sectionValue hj αj.hom hwj, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE]
      simp only [hk]
    · refine (ha' (mi ⁻¹ᵁ W) x).trans ?_
      rw [← appLE_sectionValue hi αi.hom hwi, ← ConcreteCategory.comp_apply,
        Scheme.Hom.appLE_comp_appLE]
      rfl

end Transition

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
