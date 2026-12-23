import Canon.ClassicalLanglands.Picard.Rigidified
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGeometry.FiniteQuotient.Descent.Invertible
import Canon.Lemmas.SatakeTheory.RankOne.AlgebraicGeometry.FiniteQuotient.Descent.Unique

/-!
# Descent of a line bundle trivialised along a section

Let a finite group act freely on `P` and on `T`, with quotients `π : P ⟶ Q` and `q : T ⟶ S`, and
let `s : T ⟶ P` be an equivariant morphism over `s₀ : S ⟶ Q`. Isomorphisms of a line bundle on
`P` with its translates that respect a trivialisation along `s` satisfy the cocycle law as soon
as maps are determined along `s`; the invariant module is then trivialised along `s₀` by the
invariant values of its sections along `s`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isLinearisation_of_trivialised`.
* `AlgebraicGeometry.Scheme.Modules.exists_trivialised_descent`.
-/

universe u

open CategoryTheory TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {P Q T S : Scheme.{u}}

/-- The adjoint of a map on the base pulled back round a square. -/
theorem homEquiv_squareTransport_comp {s : S ⟶ P} {s' : T ⟶ Q} {m : Q ⟶ P} {f : T ⟶ S}
    (h : s' ≫ m = f ≫ s) {L : P.Modules}
    (a : (pullback s).obj L ⟶ SheafOfModules.unit S.ringCatSheaf) :
    (pullbackPushforwardAdjunction m).homEquiv L _
        ((pullbackPushforwardAdjunction s').homEquiv _ _
          (((pullbackComp s' m).app L ≪≫ (pullbackCongr h).app L ≪≫
              ((pullbackComp f s).app L).symm).hom ≫
            (pullback f).map a ≫ (pullbackUnitIso f).hom)) =
      (pullbackPushforwardAdjunction s).homEquiv L _ a ≫
        (pushforward s).map (unitToPushforward f) ≫ (pushforwardComp f s).hom.app _ ≫
          (pushforwardCongr h).inv.app _ ≫ (pushforwardComp s' m).inv.app _ := by
  simp -implicitDefEqProofs only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc]
  refine (homEquiv_pullbackComp_hom s' m ((pullbackCongr h).hom.app L ≫
    (pullbackComp f s).inv.app L ≫ (pullback f).map a ≫ (pullbackUnitIso f).hom)).trans ?_
  refine (congrArg (· ≫ _) ((homEquiv_pullbackCongr h _).trans (congrArg (· ≫ _)
    (homEquiv_pullbackComp_inv_comp f s a (pullbackUnitIso f).hom)))).trans ?_
  refine (congrArg (fun q => ((_ ≫ (pushforward s).map q ≫ _) ≫ _) ≫ _)
    (homEquiv_pullbackUnitIso f)).trans ?_
  simp only [Category.assoc]

/-- The value along `s` of a section pulled back from the quotient, as a section over the inverse
image of an open of the base. -/
def valueAlong {π : P ⟶ Q} {q : T ⟶ S} {s : T ⟶ P} {s₀ : S ⟶ Q} (hsq : s ≫ π = q ≫ s₀)
    {L : P.Modules} (e : (pullback s).obj L ≅ SheafOfModules.unit T.ringCatSheaf) (W : Q.Opens)
    (z : Γ(L, π ⁻¹ᵁ W)) : Γ(T, q ⁻¹ᵁ (s₀ ⁻¹ᵁ W)) :=
  T.presheaf.map (eqToHom (congrArg (· ⁻¹ᵁ W) hsq.symm)).op
    (((pullbackPushforwardAdjunction s).homEquiv _ _ e.hom).app (π ⁻¹ᵁ W) z)

variable {G : Type*} [Group G] {ρ : G →* Aut P} {σ : G →* Aut T} {π : P ⟶ Q} {q : T ⟶ S}
  {s : T ⟶ P} {s₀ : S ⟶ Q}
  (hnat : ∀ g, s ≫ (ρ g).hom = (σ g).hom ≫ s) {L : P.Modules}
  {e : (pullback s).obj L ≅ SheafOfModules.unit T.ringCatSheaf}
  {φ : ∀ g, (pullback (ρ g).hom).obj L ≅ L}
  (hφ : ∀ g, (pullback s).map (φ g).hom ≫ e.hom = (pullbackTrivialisation (hnat g) e).hom)

include hφ

/-- Isomorphisms with the translates that respect a trivialisation satisfy the cocycle law if maps
are determined along `s`. -/
theorem cocycle_of_trivialised {g h : G} (p : (ρ h).hom ≫ (ρ g).hom = (ρ (g * h)).hom)
    (hinj : Function.Injective
      fun a : (pullback (ρ h).hom).obj ((pullback (ρ g).hom).obj L) ⟶ L => (pullback s).map a) :
    (pullbackComp (ρ h).hom (ρ g).hom).inv.app L ≫
        (pullback (ρ h).hom).map (φ g).hom ≫ (φ h).hom =
      (pullbackCongr p).hom.app L ≫ (φ (g * h)).hom := by
  refine ((pullbackComp (ρ h).hom (ρ g).hom).app L).inv_comp_eq.2 (hinj ?_)
  dsimp only
  rw [← cancel_mono e.hom]
  have e₁ := pullback_map_pullbackTrivialisation (hnat h) (φ g).hom (hφ g)
  have e₂ := pullbackTrivialisation_comp (nm := (ρ (g * h)).hom) (gf := (σ (g * h)).hom)
    p (Scheme.hom_map_mul g h) (hnat g) (hnat h) (hnat (g * h)) e
  simp only [Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) (hφ h)).trans (e₁.trans (e₂.symm.trans ?_))
  simp -implicitDefEqProofs only [Functor.map_comp, Category.assoc, Iso.app_hom]
  rw [hφ (g * h)]

/-- Isomorphisms with the translates that respect a trivialisation form a linearisation if maps
are determined along `s`. -/
theorem isLinearisation_of_trivialised
    (hinj : ∀ g h, Function.Injective
      fun a : (pullback (ρ h).hom).obj ((pullback (ρ g).hom).obj L) ⟶ L => (pullback s).map a) :
    IsLinearisation ρ φ := fun g h =>
  cocycle_of_trivialised hnat hφ _ (hinj g h)

/-- The value along `s` of a translated section is the translated value. -/
theorem app_translateSection_of_trivialised (g : G) {U V : P.Opens} (h : V ≤ (ρ g).hom ⁻¹ᵁ U)
    (z : Γ(L, U)) (h' : s ⁻¹ᵁ V ≤ (σ g).hom ⁻¹ᵁ (s ⁻¹ᵁ U)) :
    ((pullbackPushforwardAdjunction s).homEquiv _ _ e.hom).app V (translateSection ρ φ g h z) =
      (σ g).hom.appLE _ _ h'
        (((pullbackPushforwardAdjunction s).homEquiv _ _ e.hom).app U z) := by
  let r := (pullbackPushforwardAdjunction s).homEquiv _ _ e.hom
  have h₀ : (pullbackPushforwardAdjunction (ρ g).hom).homEquiv _ _
      ((pullbackPushforwardAdjunction s).homEquiv _ _ ((pullback s).map (φ g).hom ≫ e.hom)) = _ :=
    (congrArg _ (congrArg _ (hφ g))).trans (homEquiv_pullbackTrivialisation (hnat g) e)
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit] at h₀
  have h₁ := ConcreteCategory.congr_hom (congrArg (fun t => Modules.Hom.app t U) h₀) z
  rw [← res_translateSection ρ φ g le_rfl h z]
  refine ((res_app r h _).symm).trans ?_
  have key : r.app ((ρ g).hom ⁻¹ᵁ U) (translateSection ρ φ g le_rfl z) =
      T.presheaf.map (eqToHom (congrArg (· ⁻¹ᵁ U) (hnat g))).op
        ((σ g).hom.app (s ⁻¹ᵁ U) (r.app U z)) := by
    refine Eq.trans ?_ h₁
    exact congrArg (fun t => r.app _ ((φ g).hom.app _ t)) (res_self _)
  refine (congrArg (fun t => ((pushforward s).obj _).res h t) key).trans ?_
  change (((σ g).hom.app (s ⁻¹ᵁ U) ≫ T.presheaf.map _) ≫
    T.presheaf.map (homOfLE (s.preimage_mono h)).op) (r.app U z) = _
  rw [Category.assoc, ← Functor.map_comp]
  rfl

variable [Finite G]

/-- The value along `s` of an invariant section comes from the quotient. -/
theorem exists_app_eq_valueAlong (hπ : Scheme.IsInvariantQuotient ρ π)
    (hq : Scheme.IsInvariantQuotient σ q) (hsq : s ≫ π = q ≫ s₀) (W : Q.Opens)
    (n : Γ(invariants hπ.comp_eq φ, W)) :
    ∃ a, q.app (s₀ ⁻¹ᵁ W) a = valueAlong hsq e W ((invariantsι hπ.comp_eq φ).app W n) := by
  have heq : q ⁻¹ᵁ (s₀ ⁻¹ᵁ W) = s ⁻¹ᵁ (π ⁻¹ᵁ W) := congrArg (· ⁻¹ᵁ W) hsq.symm
  refine hq.exists_app_eq _ _ (Scheme.IsStableOpen.mem_invariantSections.2 fun g => ?_)
  have h := congrArg (T.presheaf.map (eqToHom heq).op)
    (app_translateSection_of_trivialised hnat hφ g ((hπ.isStableOpen W) g)
      ((invariantsι hπ.comp_eq φ).app W n) (by rw [← heq]; exact (hq.isStableOpen _) g))
  rw [translateSection_invariantsι hπ.comp_eq φ g W n] at h
  refine Eq.trans ?_ h.symm
  simp only [valueAlong, Scheme.IsStableOpen.translate, ← ConcreteCategory.comp_apply,
    Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom
    (Scheme.Hom.map_appLE (σ g).hom ((hq.isStableOpen (s₀ ⁻¹ᵁ W)) g) (eqToHom heq).op) _

/-- A line bundle trivialised along `s`, isomorphic to its translates compatibly with the
trivialisation, descends to a line bundle trivialised along `s₀`. -/
theorem exists_trivialised_descent (hsq : s ≫ π = q ≫ s₀)
    (hπ : Scheme.IsInvariantQuotient ρ π) (hρ : Scheme.IsFreeAction ρ)
    (hq : Scheme.IsInvariantQuotient σ q) (hσ : Scheme.IsFreeAction σ) (hL : L.IsInvertible)
    (hlin : IsLinearisation ρ φ) :
    ∃ (N : Q.Modules) (_ : N.IsInvertible)
      (a : (pullback s₀).obj N ≅ SheafOfModules.unit S.ringCatSheaf) (i : (pullback π).obj N ≅ L),
      (pullback s).map i.hom ≫ e.hom = (pullbackTrivialisation hsq a).hom := by
  have := hπ.isAffineHom
  have := hL.isQuasicoherent
  let N := invariants hπ.comp_eq φ
  have hN : N.IsInvertible := isInvertible_invariants hπ hρ hlin hL
  have := isIso_pullbackInvariantsMap hπ hρ hlin
  let ι := invariantsι hπ.comp_eq φ
  let r := (pullbackPushforwardAdjunction s).homEquiv _ _ e.hom
  let v (U : P.Opens) (z : Γ(L, U)) : Γ(T, s ⁻¹ᵁ U) := r.app U z
  choose c hc using exists_app_eq_valueAlong hnat hφ hπ hq hsq
  have hc_add (W : Q.Opens) (n n' : Γ(N, W)) : c W (n + n') = c W n + c W n' := by
    refine hq.injective_app _ ?_
    rw [map_add, hc, hc, hc]
    simp only [valueAlong, map_add]
  let a : (pullback s₀).obj N ⟶ SheafOfModules.unit S.ringCatSheaf :=
    ((pullbackPushforwardAdjunction s₀).homEquiv _ _).symm <| homOfSections
      (N := (pushforward s₀).obj (SheafOfModules.unit _))
      (fun W => AddMonoidHom.mk' (c W) (hc_add W))
      (fun {W W'} h n => hq.injective_app _ <| by
        refine (hc W' _).trans ?_
        refine Eq.trans ?_ (ConcreteCategory.congr_hom
          (q.naturality (homOfLE (s₀.preimage_mono h)).op) (c W n)).symm
        refine Eq.trans ?_ (congrArg (T.presheaf.map _) (hc W n)).symm
        refine (congrArg (fun t => T.presheaf.map (eqToHom _).op (r.app (π ⁻¹ᵁ W') t))
          (res_app ι h n).symm).trans ?_
        refine (congrArg (T.presheaf.map (eqToHom _).op)
          (res_app r (π.preimage_mono h) _).symm).trans ?_
        change (T.presheaf.map (homOfLE (s.preimage_mono (π.preimage_mono h))).op ≫
            T.presheaf.map _) (r.app (π ⁻¹ᵁ W) (ι.app W n)) =
          (T.presheaf.map _ ≫ T.presheaf.map (homOfLE (q.preimage_mono (s₀.preimage_mono h))).op)
            (r.app (π ⁻¹ᵁ W) (ι.app W n))
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl)
      (fun W b n => hq.injective_app _ <| by
        refine (hc W _).trans ?_
        change _ = q.app (s₀ ⁻¹ᵁ W) (s₀.app W b * c W n)
        rw [map_mul, hc]
        refine (congrArg (fun t => T.presheaf.map (eqToHom _).op (r.app (π ⁻¹ᵁ W) t))
          (ι.app_smul b n)).trans ?_
        refine (congrArg (T.presheaf.map (eqToHom _).op)
          (r.app_smul (π.app W b) _)).trans ?_
        change T.presheaf.map _ (s.app (π ⁻¹ᵁ W) (π.app W b) *
          (v (π ⁻¹ᵁ W) (ι.app W n))) = _
        rw [map_mul]
        refine congrArg (· * _) ?_
        simp only [← ConcreteCategory.comp_apply, Scheme.Hom.app_eq_appLE,
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_map]
        simp only [hsq]
        rfl)
  let i := asIso (pullbackInvariantsMap hπ.comp_eq φ)
  let β := (pullback s).mapIso i ≪≫ e
  let γ := (pullbackComp s π).app N ≪≫ (pullbackCongr hsq).app N ≪≫
    ((pullbackComp q s₀).app N).symm
  have hβ : γ.hom ≫ (pullback q).map a ≫ (pullbackUnitIso q).hom = β.hom := by
    refine hom_ext_homEquiv ((homEquiv_squareTransport_comp hsq a).trans ?_)
    simp only [β, Iso.trans_hom, Functor.mapIso_hom, i, asIso_hom]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      pullbackInvariantsMap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine hom_ext _ _ fun W => ?_
    ext n
    change T.presheaf.map _ (q.app (s₀ ⁻¹ᵁ W) (c W n)) = r.app (π ⁻¹ᵁ W) _
    rw [hc]
    change (T.presheaf.map _ ≫ T.presheaf.map _)
      (v (π ⁻¹ᵁ W) (ι.app W n)) = _
    rw [← Functor.map_comp]
    exact ConcreteCategory.congr_hom (T.presheaf.map_id (Opposite.op (s ⁻¹ᵁ (π ⁻¹ᵁ W)))) _
  have : IsIso ((pullback q).map a) := by
    rw [show (pullback q).map a = γ.inv ≫ β.hom ≫ (pullbackUnitIso q).inv by simp [← hβ]]
    infer_instance
  have : IsIso a := by
    have := (hN.pullback s₀).isQuasicoherent
    have := (isInvertible_unit S).isQuasicoherent
    have := hq.isAffineHom
    refine isIso_of_bijective_app_affine a IsAffineOpen
      (fun y U hy => exists_isAffineOpen_mem_and_subset hy) fun W hW => ?_
    refine bijective_app_of_bijective_pullback_map q a hW (hW.preimage q) le_rfl ?_
      (ConcreteCategory.bijective_of_isIso _)
    rw [← Scheme.Hom.app_eq_appLE]
    let := (hq.isStableOpen W).sectionsAction
    let := (q.app W).hom.toAlgebra
    obtain ⟨_, _, _⟩ := hq.isInvariant_app W
    exact Algebra.IsInvariant.faithfullyFlat_of_free Γ(S, W)
      (hσ.span_smul_sub_eq_top (hq.isStableOpen W) (hW.preimage q))
  refine ⟨N, hN, asIso a, i, hβ.symm.trans ?_⟩
  simp -implicitDefEqProofs only [γ, pullbackTrivialisation, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, asIso_hom, Category.assoc]

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
