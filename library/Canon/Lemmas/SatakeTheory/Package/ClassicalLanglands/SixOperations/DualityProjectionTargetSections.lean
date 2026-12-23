import Canon.Lemmas.ClassicalLanglands.TopForm.DualityGenerator
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionTarget
import Mathlib.Tactic.Clean

/-!
# Composites of operators between functions and top forms

An operator `f⁻¹O_Y → O_X` composed after one from forms to functions on `Y`, and an operator from
forms to functions on `X` composed after one `f⁻¹ω_Y → ω_X`, are operators `f⁻¹ω_Y → O_X`. In
charts composing with the value on the coordinate derivations is bijective. Operators from forms
to functions already form a sheaf.

## Main definitions

* `ClassicalLanglands.transferFormComp`, `ClassicalLanglands.formTransferComp`: the composites.
* `ClassicalLanglands.dualityTargetEquiv`: sections of `D_X ⊗ ω⁻¹` are operators.

## Main results

* `ClassicalLanglands.bijective_transferFormComp_coordinate`
* `ClassicalLanglands.bijective_formTransferComp_coordinate`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

namespace OperatorSetting

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}} {f : X ⟶ Y} {S : OperatorSetting f k}

/-- The value of an operator on an open is that on a smaller one after restriction. -/
theorem apply_comp_resM {U : Opens X} (φ : S.operators U) (p : OperatorIndex f U) {W : Opens Y}
    (hW : W ≤ p.1.1) (h : p.1.2 ≤ (Opens.map f).obj W) :
    φ.1 ⟨(W, p.1.2), p.2.1, h⟩ ∘ₗ S.resM hW = φ.1 p :=
  LinearMap.ext fun m => ((φ.2.1 p ⟨(W, p.1.2), p.2.1, h⟩ hW le_rfl m).symm.trans (S.resN_id _))

/-- Restrictions compose. -/
theorem resM_comp_resM {V V' V'' : Opens Y} (h : V' ≤ V) (h' : V'' ≤ V') :
    S.resM h' ∘ₗ S.resM h = S.resM (h'.trans h) :=
  LinearMap.ext (S.resM_res h h')

end OperatorSetting

section Comp

variable {k L₀ M₀ M₁ M₂ N₀ N₁ L : Type*} [CommRing k] [AddCommGroup L₀] [AddCommGroup M₀]
  [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup L]
  [Module k L₀] [Module k M₀] [Module k M₁] [Module k M₂] [Module k N₀] [Module k N₁] [Module k L]
  {t : N₀ →ₗ[k] L} {t' : N₁ →ₗ[k] L} {r : N₀ →ₗ[k] N₁} {ψ : M₁ →ₗ[k] N₀} {ψ' : M₂ →ₗ[k] N₁}
  {a : M₀ →ₗ[k] M₁} {b : M₁ →ₗ[k] M₂} {c : M₀ →ₗ[k] M₂}

/-- Three maps in a row, after a change of the opens in between. -/
theorem comp_comp_eq_of_comp_eq (ht : t' ∘ₗ r = t) (hψ : r ∘ₗ ψ = ψ' ∘ₗ b) (hc : b ∘ₗ a = c) :
    t' ∘ₗ ψ' ∘ₗ c = t ∘ₗ ψ ∘ₗ a := by
  subst ht hc
  exact LinearMap.ext fun x => congrArg t' (LinearMap.congr_fun hψ (a x)).symm

/-- The same with a fourth map. -/
theorem comp_comp_comp_eq_of_comp_eq (ht : t' ∘ₗ r = t) (hψ : r ∘ₗ ψ = ψ' ∘ₗ b) (e : L₀ →ₗ[k] M₀) :
    (t' ∘ₗ ψ' ∘ₗ b) ∘ₗ a ∘ₗ e = t ∘ₗ (ψ ∘ₗ a) ∘ₗ e := by
  subst ht
  exact LinearMap.ext fun x => congrArg t' (LinearMap.congr_fun hψ (a (e x))).symm

/-- Two maps in a row. -/
theorem comp_comp_eq_comp (ht : t' ∘ₗ r = t) (hψ : r ∘ₗ ψ = ψ' ∘ₗ b) : t' ∘ₗ ψ' ∘ₗ b = t ∘ₗ ψ := by
  subst ht
  exact LinearMap.ext fun x => congrArg t' (LinearMap.congr_fun hψ x).symm

/-- A map after the inverse of an isomorphism, on a smaller open, and the isomorphism. -/
theorem comp_inverse_comp_eq {d : N₀ →ₗ[k] M₁} {e : N₁ →ₗ[k] M₂} (ht : t' ∘ₗ r = t)
    (he : b ∘ₗ d = e ∘ₗ r)
    {E : M₂ →ₗ[k] N₁} (hE : ∀ x, E (e x) = x) : (t' ∘ₗ E ∘ₗ b) ∘ₗ d = t := by
  subst ht
  exact LinearMap.ext fun x => congrArg t' ((congrArg E (LinearMap.congr_fun he x)).trans (hE _))

end Comp

section Glue

variable {k : Type*} [CommRing k] {X : TopCat.{u}} {A N : Opens X → Type*}
  [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)] [∀ U, AddCommGroup (N U)] [∀ U, Module k (N U)]

/-- Families of linear maps into a sheaf that agree where two of them are given glue. -/
theorem exists_gluedFamily {V : Opens X} (r : ∀ {U U' : Opens X}, U' ≤ U → A U →ₗ[k] A U')
    (s : ∀ {U U' : Opens X}, U' ≤ U → N U →ₗ[k] N U')
    (hr : ∀ {U U' U'' : Opens X} (h : U' ≤ U) (h' : U'' ≤ U') a, r h' (r h a) = r (h'.trans h) a)
    (hs : ∀ {U U' U'' : Opens X} (h : U' ≤ U) (h' : U'' ≤ U') b, s h' (s h b) = s (h'.trans h) b)
    (hN : ∀ (W : Opens X) (T : V → Opens X) (hT : ∀ x, T x ≤ W), (∀ y ∈ W, ∃ x, y ∈ T x) →
      ∀ a : ∀ x, N (T x), (∀ x y, s (inf_le_left : T x ⊓ T y ≤ T x) (a x) = s inf_le_right (a y)) →
        ∃! b, ∀ x, s (hT x) b = a x)
    {U : V → Opens X} (hU : ∀ x, x.1 ∈ U x) {Ψ : ∀ x (W : {W // W ≤ U x}), A W.1 →ₗ[k] N W.1}
    (hΨ : ∀ x W W' (hW : W ≤ U x) (h : W' ≤ W) (a : A W),
      s h (Ψ x ⟨W, hW⟩ a) = Ψ x ⟨W', h.trans hW⟩ (r h a))
    (h : ∀ x y W (h : W ≤ U x) (h' : W ≤ U y) (a : A W), Ψ x ⟨W, h⟩ a = Ψ y ⟨W, h'⟩ a) :
    ∃ F : ∀ W : {W // W ≤ V}, A W.1 →ₗ[k] N W.1,
      (∀ W W' (hW : W ≤ V) (h : W' ≤ W) (a : A W),
        s h (F ⟨W, hW⟩ a) = F ⟨W', h.trans hW⟩ (r h a)) ∧
      ∀ x W (hW : W ≤ V) (h : W ≤ U x) (a : A W), F ⟨W, hW⟩ a = Ψ x ⟨W, h⟩ a := by
  have key : ∀ (W : {W // W ≤ V}) (a : A W.1), ∃! b : N W.1, ∀ x,
      s (inf_le_left : W.1 ⊓ U x ≤ W.1) b = Ψ x ⟨W.1 ⊓ U x, inf_le_right⟩ (r inf_le_left a) := by
    refine fun W a => hN W.1 (fun x => W.1 ⊓ U x) (fun x => inf_le_left)
      (fun y hy => ⟨⟨y, W.2 hy⟩, hy, hU _⟩) _ fun x y => ?_
    rw [hΨ, hΨ, hr, hr]
    exact h _ _ _ _ _ _
  choose g hg hu using key
  have hF : ∀ x (W : {W // W ≤ V}) (h' : W.1 ≤ U x) (a : A W.1), g W a = Ψ x ⟨W.1, h'⟩ a :=
    fun x W h' a => (hu W a _ fun y => by
      rw [hΨ x W.1 _ h' inf_le_left]; exact h _ _ _ _ _ _).symm
  refine ⟨fun W => ⟨⟨g W, fun a a' => (hu W _ _ fun x => ?_).symm⟩,
      fun c a => (hu W _ _ fun x => ?_).symm⟩,
    fun W W' hW h' a => hu ⟨W', h'.trans hW⟩ _ _ fun x => ?_, fun x W hW h' a => hF x ⟨W, hW⟩ h' a⟩
  · simp only [map_add, hg]
  · simp only [map_smul, hg, RingHom.id_apply]
  · have e := congrArg (s (inf_le_inf_right (U x) h')) (hg ⟨W, hW⟩ a x)
    rw [hs, hΨ, hr] at e
    rw [hs, hr]
    exact e

end Glue

/-- A value of a dependent family at a point of a subtype, written as a pair. -/
theorem apply_mk_eq {α : Type*} {p : α → Prop} {A B : α → Type*}
    {G : ∀ s : Subtype p, A s.1 → B s.1} {s : Subtype p} (h : p s.1) {a : A s.1} {b : B s.1}
    (e : G s a = b) : G ⟨s.1, h⟩ a = b :=
  e

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

section Order

variable {X : Over (Spec (CommRingCat.of k))}

/-- An operator from forms to functions commutes with restriction. -/
theorem restrict_comp_formHom {U : X.left.Opens} (Ψ : formHomsOn X U)
    (W W' : {W : X.left.Opens // W ≤ U}) (h : W'.1 ≤ W.1) :
    (restrictSections X h).toLinearMap ∘ₗ Ψ.1 W = Ψ.1 W' ∘ₗ restrictFormLinear X h :=
  LinearMap.ext (Ψ.2.1 W W' h)

/-- The value of `formHomEval` on an open. -/
theorem formHomEval_mk {U S : X.left.Opens} (Ψ : FormHom X U) (W : {W : X.left.Opens // W ≤ U})
    (η : TopForm X W.1) (hS : S ≤ W.1) (a : Γ(X.left, S)) :
    formHomEval Ψ W η ⟨S, hS⟩ a = Ψ ⟨S, hS.trans W.2⟩ (a • TopForm.restrict hS η) := by
  obtain ⟨S, rfl⟩ : ∃ S' : {S' : X.left.Opens // S' ≤ W.1}, S = S'.1 := ⟨⟨S, hS⟩, rfl⟩
  exact apply_mk_eq (A := fun S => Γ(X.left, S)) (B := fun S => Γ(X.left, S))
    (G := fun S a => formHomEval Ψ W η S a) hS (formHomEval_apply Ψ W η S a)

/-- An operator from forms to functions commutes with restriction. -/
theorem formHom_restrict {U W W' : X.left.Opens} (Ψ : formHomsOn X U) (hW : W ≤ U) (h : W' ≤ W)
    (η : TopForm X W) : restrictSections X h (Ψ.1 ⟨W, hW⟩ η) =
      Ψ.1 ⟨W', h.trans hW⟩ (TopForm.restrict h η) := by
  obtain ⟨V, rfl⟩ : ∃ V : {V : X.left.Opens // V ≤ U}, W = V.1 := ⟨⟨W, hW⟩, rfl⟩
  obtain ⟨V', rfl⟩ : ∃ V' : {V : X.left.Opens // V ≤ U}, W' = V'.1 := ⟨⟨W', h.trans hW⟩, rfl⟩
  exact Ψ.2.1 V V' h η

/-- An operator from forms to functions has bounded order near every point. -/
theorem exists_order_formHom [Smooth X.hom] {U : X.left.Opens} (Ψ : formHomsOn X U) :
    ∀ x ∈ U, ∃ W : X.left.Opens, x ∈ W ∧ ∃ n, ∀ V : {V : X.left.Opens // V ≤ U}, V.1 ≤ W →
      IsOrderLE (formMulHom X V.1) (mulHom X V.1) n (Ψ.1 V) := by
  intro x hx
  obtain ⟨m, T, hT, hxT, haff, ⟨c⟩⟩ := exists_coordinateChart (U := U) (x := x) hx
  have hn : T ≤ dimensionLocus X m := hT.trans inf_le_right
  obtain ⟨T, rfl⟩ : ∃ V : {V : X.left.Opens // V ≤ U}, T = V.1 := ⟨⟨T, hT.trans inf_le_left⟩, rfl⟩
  let P := formHomsOn.eval Ψ T ((formCoordEquiv haff c hn le_rfl).symm 1)
  obtain ⟨W, hxW, n, hW⟩ := exists_order_operator P x hxT
  refine ⟨T.1 ⊓ W, ⟨hxT, hxW⟩, n, fun V hV => ?_⟩
  have hVT : V.1 ≤ T.1 := hV.trans inf_le_left
  let C : TopForm X V.1 →ₗ[k] Γ(X.left, V.1) :=
    (formCoordEquiv haff c hn hVT).toLinearMap.restrictScalars k
  have hC : IsOrderLE (formMulHom X V.1) (mulHom X V.1) 0 C :=
    isOrderLE_zero_iff.2 fun a η => (formCoordEquiv haff c hn hVT).map_smul a η
  have e : Ψ.1 V = P.1 ⟨V.1, hVT⟩ ∘ₗ C := LinearMap.ext fun η => by
    refine (congrArg (Ψ.1 V) ?_).trans (formHomEval_mk Ψ.1 T _ hVT (C η)).symm
    refine Eq.trans ?_ (congrArg ((formCoordEquiv haff c hn hVT η) • ·)
      ((formCoordEquiv_symm_restrict haff c hn le_rfl hVT 1).trans
        (congrArg _ (map_one (restrictSections X hVT))))).symm
    rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [e]
  exact (hW ⟨V.1, hVT⟩ (hV.trans inf_le_right)).comp hC

/-- Equal operators from forms to functions have equal values. -/
theorem formHom_congr {U U' V : X.left.Opens} {hU : V ≤ U} {hU' : V ≤ U'} {Ψ : formHomsOn X U}
    {Ψ' : formHomsOn X U'} (e : restrictFormHoms hU Ψ = restrictFormHoms hU' Ψ')
    {W : X.left.Opens} (h : W ≤ V) (η : TopForm X W) :
    Ψ.1 ⟨W, h.trans hU⟩ η = Ψ'.1 ⟨W, h.trans hU'⟩ η :=
  congrArg (fun Φ : formHomsOn X V => Φ.1 ⟨W, h⟩ η) e

/-- A family that is near every point an operator from forms to functions gives differential
operators. -/
theorem formHomEval_mem {V : X.left.Opens} (F : FormHom X V)
    (hnat : ∀ W W' (hW : W ≤ V) (h : W' ≤ W) (η : TopForm X W),
      restrictSections X h (F ⟨W, hW⟩ η) = F ⟨W', h.trans hW⟩ (TopForm.restrict h η))
    (W : {W : X.left.Opens // W ≤ V}) (η : TopForm X W.1)
    (hF : ∀ x ∈ W.1, ∃ U : X.left.Opens, x ∈ U ∧ ∃ Ψ : formHomsOn X U,
      ∀ S (hS : S ≤ V) (h : S ≤ U) (η : TopForm X S), F ⟨S, hS⟩ η = Ψ.1 ⟨S, h⟩ η) :
    formHomEval F W η ∈ differentialOperatorsOn X W.1 := by
  refine ⟨fun S S' h a => ?_, fun x hx => ?_⟩
  · refine (hnat S.1 S'.1 (S.2.trans W.2) h _).trans (congrArg (F _) ?_)
    exact (TopForm.restrict_smul h a _).trans
      (congrArg (restrictSections X h a • ·) (TopForm.restrict_restrict S.2 h η))
  · obtain ⟨U, hxU, Ψ, hΨ⟩ := hF x hx
    obtain ⟨W', h, hx', hW'⟩ : ∃ W' : {W' : X.left.Opens // W' ≤ U}, W'.1 ≤ W.1 ∧ x ∈ W'.1 ∧
      ∀ S ≤ W.1, S ≤ U → S ≤ W'.1 :=
      ⟨⟨W.1 ⊓ U, inf_le_right⟩, inf_le_left, ⟨hx, hxU⟩, fun S => le_inf⟩
    obtain ⟨T, hxT, n, hn⟩ := (formHomsOn.eval Ψ W' (TopForm.restrict h η)).2.2 x hx'
    refine ⟨T ⊓ U, ⟨hxT, hxU⟩, n, fun S hS => ?_⟩
    have e : formHomEval F W η S = formHomEval Ψ.1 W' (TopForm.restrict h η)
        ⟨S.1, hW' _ S.2 (hS.trans inf_le_right)⟩ :=
      LinearMap.ext fun a => (hΨ S.1 _ (hS.trans inf_le_right) _).trans
        ((congrArg (fun η' : TopForm X S.1 => Ψ.1 ⟨S.1, hS.trans inf_le_right⟩ (a • η'))
          (TopForm.restrict_restrict h (hW' _ S.2 (hS.trans inf_le_right)) η).symm).trans
            (formHomEval_mk Ψ.1 W' _ _ a).symm)
    rw [e]
    exact hn ⟨S.1, hW' _ S.2 (hS.trans inf_le_right)⟩ (hS.trans inf_le_left)

end Order

section Sections

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

variable (X) in
/-- Operators from forms to functions already form a sheaf. -/
theorem dualityTargetSection_bijective (V : X.left.Opens) :
    Function.Bijective (dualityTargetSection X V) := by
  refine ⟨dualityTargetSection_injective X V, fun t => ?_⟩
  choose U hU hxU Ψ hΨ using fun x : V => exists_dualityTargetSection_eq X t x.2
  have hΨΨ : ∀ x y : V, restrictFormHoms inf_le_left (Ψ x) =
      restrictFormHoms (inf_le_right : U x ⊓ U y ≤ U y) (Ψ y) := fun x y => by
    refine dualityTargetSection_injective X _ ?_
    rw [← restrictSection_dualityTargetSection, ← restrictSection_dualityTargetSection, hΨ, hΨ,
      LanglandsStatement.restrictSection_restrictSection,
      LanglandsStatement.restrictSection_restrictSection]
  obtain ⟨F, hnat, hF⟩ := exists_gluedFamily (V := V) (fun h => restrictFormLinear X h)
    (fun h => (restrictSections X h).toLinearMap) (fun h h' => TopForm.restrict_restrict h h')
    (fun h h' => restrictSections_restrictSections X h h')
    (fun W T hT hW a ha => X.left.sheaf.existsUnique_gluing' T W (fun x => homOfLE (hT x))
      (fun y hy => Opens.mem_iSup.2 (hW y hy)) a ha) hxU (Ψ := fun x => (Ψ x).1)
    (fun x W W' hW h η => formHom_restrict (Ψ x) hW h η)
    (fun x y W h h' η => formHom_congr (hΨΨ x y) (le_inf h h') η)
  refine ⟨⟨F, fun W W' h η => hnat W.1 W'.1 W.2 h η, fun W η => formHomEval_mem F hnat W η ?_⟩, ?_⟩
  · exact fun x hx => ⟨U ⟨x, W.2 hx⟩, hxU _, Ψ _, fun S hS h a => hF _ S hS h a⟩
  refine TopCat.Presheaf.IsSheaf.section_ext (dualityTarget X).isSheaf fun x hx =>
    ⟨U ⟨x, hx⟩, hU _, hxU _, ?_⟩
  refine (restrictSection_dualityTargetSection X (hU _) _).trans ?_
  refine (congrArg (dualityTargetSection X (U ⟨x, hx⟩)) ?_).trans (hΨ ⟨x, hx⟩)
  exact formHomsOn_ext fun W η => hF ⟨x, hx⟩ W.1 (W.2.trans (hU _)) W.2 η

variable (X) in
/-- The sections of `D_X ⊗ ω⁻¹` are the operators from forms to functions. -/
def dualityTargetEquiv (V : X.left.Opens) :
    formHomsOn X V ≃+ (dualityTarget X).val.obj (op V) :=
  AddEquiv.ofBijective (dualityTargetSection X V) (dualityTargetSection_bijective X V)

end Sections

variable {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

section TransferComp

variable [Smooth Y.hom] {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)

set_option linter.unusedSectionVars false

/-- An operator `f⁻¹O → O` after an operator from forms to functions of `Y`. -/
def transferFormComp (t : (functionSetting f).operators U) (Ψ : formHomsOn Y V) :
    (formToFunctionSetting f).operators U :=
  ⟨fun p => t.1 (OperatorSetting.shrink h p) ∘ₗ Ψ.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ ∘ₗ
      restrictFormLinear Y inf_le_left,
    fun p q hV hU η => by
      refine (t.2.1 (OperatorSetting.shrink h p) (OperatorSetting.shrink h q)
        (inf_le_inf_right _ hV) hU _).trans (congrArg (t.1 _) ?_)
      exact Ψ.2.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ ⟨q.1.1 ⊓ V, inf_le_right⟩ (inf_le_inf_right _ hV) _,
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := t.2.2 x hx
      obtain ⟨W', hW', n', hn'⟩ := exists_order_formHom Ψ (f.left x) (h hx)
      refine ⟨W ⊓ f.left ⁻¹ᵁ W', ⟨hW, hW'⟩, n + n', fun p hp => ?_⟩
      have hV : p.1.2 ≤ f.left ⁻¹ᵁ (p.1.1 ⊓ V ⊓ W') :=
        le_inf (le_inf p.2.2 (p.2.1.trans h)) (hp.trans inf_le_right)
      let q : OperatorIndex f.left.base U := ⟨⟨p.1.1 ⊓ V ⊓ W', p.1.2⟩, p.2.1, hV⟩
      have hle : p.1.1 ⊓ V ⊓ W' ≤ p.1.1 := inf_le_left.trans inf_le_left
      have e : t.1 (OperatorSetting.shrink h p) ∘ₗ Ψ.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ ∘ₗ
            restrictFormLinear Y inf_le_left =
          (t.1 q ∘ₗ Ψ.1 ⟨p.1.1 ⊓ V ⊓ W', inf_le_left.trans inf_le_right⟩) ∘ₗ
            restrictFormLinear Y hle :=
        LinearMap.ext fun η => by
          refine ((restrictSections_self X _ _).symm.trans
            (t.2.1 (OperatorSetting.shrink h p) q inf_le_left le_rfl _)).trans
              (congrArg (t.1 q) ?_)
          exact Ψ.2.1 ⟨p.1.1 ⊓ V, inf_le_right⟩
            ⟨p.1.1 ⊓ V ⊓ W', inf_le_left.trans inf_le_right⟩ inf_le_left _
      change IsOrderLE _ _ _ (t.1 (OperatorSetting.shrink h p) ∘ₗ
        Ψ.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ ∘ₗ restrictFormLinear Y inf_le_left)
      rw [e]
      exact IsOrderLE.comp_restriction ((formToFunctionSetting f).resM hle)
        ((formToFunctionSetting f).resA hle)
        ((formToFunctionSetting f).resM_smul hle)
        (fun a => (formToFunctionSetting f).qN_res hV hle a)
        ((hn q (hp.trans inf_le_left)).comp (hn' ⟨_, _⟩ inf_le_right))⟩

theorem add_transferFormComp (t t' : (functionSetting f).operators U) (Ψ : formHomsOn Y V) :
    transferFormComp f h (t + t') Ψ = transferFormComp f h t Ψ + transferFormComp f h t' Ψ :=
  OperatorSetting.operators_ext fun _ _ => rfl

theorem transferFormComp_add (t : (functionSetting f).operators U) (Ψ Ψ' : formHomsOn Y V) :
    transferFormComp f h t (Ψ + Ψ') = transferFormComp f h t Ψ + transferFormComp f h t Ψ' :=
  OperatorSetting.operators_ext fun _ _ => map_add (t.1 _) _ _

theorem transferFormComp_res {U' : X.left.Opens} (i : U' ≤ U)
    (t : (functionSetting f).operators U) (Ψ : formHomsOn Y V) :
    (formToFunctionSetting f).restrict i (transferFormComp f h t Ψ) =
      transferFormComp f (i.trans h) ((functionSetting f).restrict i t) Ψ :=
  Subtype.ext (funext fun _ => rfl)

theorem transferFormComp_postcompose (Q : differentialOperatorsOn X U)
    (t : (functionSetting f).operators U) (Ψ : formHomsOn Y V) :
    transferFormComp f h (transferPostcompose f Q t) Ψ =
      mixedPostcompose f Q (transferFormComp f h t Ψ) :=
  OperatorSetting.operators_ext fun _ _ => rfl

theorem transferFormComp_precompose (P : differentialOperatorsOn Y V)
    (t : (functionSetting f).operators U) (Ψ : formHomsOn Y V) :
    transferFormComp f h (transferPrecompose f h P t) Ψ =
      transferFormComp f h t (formHomPostcomp P Ψ) :=
  Subtype.ext (funext fun p => comp_comp_comp_eq_of_comp_eq
    (OperatorSetting.apply_comp_resM t (OperatorSetting.shrink h p) inf_le_left
      (OperatorSetting.shrink h (OperatorSetting.shrink h p)).2.2)
    (b := (restrictSections Y inf_le_left).toLinearMap)
    (LinearMap.ext (P.2.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ ⟨p.1.1 ⊓ V ⊓ V, inf_le_right⟩ inf_le_left)) _)

theorem transferFormComp_precomp (P : differentialOperatorsOn Y V)
    (t : (functionSetting f).operators U) (Ψ : formHomsOn Y V) :
    transferFormComp f h t (formHomPrecomp Y P Ψ) =
      mixedPrecompose f h P (transferFormComp f h t Ψ) :=
  Subtype.ext (funext fun p => (comp_comp_comp_eq_of_comp_eq
    (OperatorSetting.apply_comp_resM t (OperatorSetting.shrink h p) inf_le_left
      (OperatorSetting.shrink h (OperatorSetting.shrink h p)).2.2)
    (restrict_comp_formHom Ψ ⟨p.1.1 ⊓ V, inf_le_right⟩ ⟨p.1.1 ⊓ V ⊓ V, inf_le_right⟩ inf_le_left)
      _).symm)

theorem transferFormComp_restrictFormHoms {V' : Y.left.Opens} (hV : V' ≤ V)
    (h' : U ≤ f.left ⁻¹ᵁ V') (t : (functionSetting f).operators U) (Ψ : formHomsOn Y V) :
    transferFormComp f h' t (restrictFormHoms hV Ψ) = transferFormComp f h t Ψ :=
  Subtype.ext (funext fun p => comp_comp_eq_of_comp_eq
    (OperatorSetting.apply_comp_resM t (OperatorSetting.shrink h p) (inf_le_inf_left _ hV)
      (OperatorSetting.shrink h' p).2.2)
    (restrict_comp_formHom Ψ ⟨p.1.1 ⊓ V, inf_le_right⟩ ⟨p.1.1 ⊓ V', inf_le_right.trans hV⟩
      (inf_le_inf_left _ hV))
    ((formToFunctionSetting f).resM_comp_resM inf_le_left (inf_le_inf_left _ hV)))

/-- Over an open inside `V` the composite is that of the values. -/
theorem transferFormComp_apply_of_le (t : (functionSetting f).operators U) (Ψ : formHomsOn Y V)
    (p : OperatorIndex f.left.base U) (hp : p.1.1 ≤ V) :
    (transferFormComp f h t Ψ).1 p = t.1 p ∘ₗ Ψ.1 ⟨p.1.1, hp⟩ :=
  comp_comp_eq_comp (OperatorSetting.apply_comp_resM t p inf_le_left
    (OperatorSetting.shrink h p).2.2)
      (restrict_comp_formHom Ψ ⟨p.1.1, hp⟩ ⟨p.1.1 ⊓ V, inf_le_right⟩ inf_le_left)

end TransferComp

section FormTransferComp

variable [Smooth X.hom] {U V : X.left.Opens} (h : U ≤ V)

set_option linter.unusedSectionVars false

/-- An operator from forms to functions of `X` after an operator `f⁻¹ω → ω`. -/
def formTransferComp (l : (formSetting f).operators U) (Ψ : formHomsOn X V) :
    (formToFunctionSetting f).operators U :=
  ⟨fun p => Ψ.1 ⟨p.1.2, p.2.1.trans h⟩ ∘ₗ l.1 p,
    fun p q hV hU η => by
      refine (formHom_restrict Ψ (p.2.1.trans h) hU _).trans ?_
      exact congrArg (Ψ.1 _) (l.2.1 p q hV hU η),
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := l.2.2 x hx
      obtain ⟨W', hW', n', hn'⟩ := exists_order_formHom Ψ x (h hx)
      exact ⟨W ⊓ W', ⟨hW, hW'⟩, n' + n, fun p hp =>
        (IsOrderLE.change (pullbackSections f p.2.2) (fun _ => rfl) (fun _ => rfl)
          (hn' ⟨p.1.2, p.2.1.trans h⟩ (hp.trans inf_le_right))).comp
            (hn p (hp.trans inf_le_left))⟩⟩

theorem add_formTransferComp (l l' : (formSetting f).operators U) (Ψ : formHomsOn X V) :
    formTransferComp f h (l + l') Ψ = formTransferComp f h l Ψ + formTransferComp f h l' Ψ :=
  OperatorSetting.operators_ext fun _ _ => map_add (Ψ.1 _) _ _

theorem formTransferComp_add (l : (formSetting f).operators U) (Ψ Ψ' : formHomsOn X V) :
    formTransferComp f h l (Ψ + Ψ') = formTransferComp f h l Ψ + formTransferComp f h l Ψ' :=
  OperatorSetting.operators_ext fun _ _ => rfl

theorem formTransferComp_res {U' : X.left.Opens} (i : U' ≤ U)
    (l : (formSetting f).operators U) (Ψ : formHomsOn X V) :
    (formToFunctionSetting f).restrict i (formTransferComp f h l Ψ) =
      formTransferComp f (i.trans h) ((formSetting f).restrict i l) Ψ :=
  OperatorSetting.operators_ext fun _ _ => rfl

theorem formTransferComp_restrictFormHoms {V' : X.left.Opens} (hV : V' ≤ V) (h' : U ≤ V')
    (l : (formSetting f).operators U) (Ψ : formHomsOn X V) :
    formTransferComp f h' l (restrictFormHoms hV Ψ) = formTransferComp f h l Ψ :=
  OperatorSetting.operators_ext fun _ _ => rfl

theorem formTransferComp_formPostcompose (Q : differentialOperatorsOn X V)
    (l : (formSetting f).operators U) (Ψ : formHomsOn X V) :
    formTransferComp f h (formPostcompose f (transposeOn h Q) l) Ψ =
      formTransferComp f h l (formHomPrecomp X Q Ψ) :=
  OperatorSetting.operators_ext fun _ _ => rfl

theorem formTransferComp_formPrecompose [Smooth Y.hom] {V₀ : Y.left.Opens}
    (h₀ : U ≤ f.left ⁻¹ᵁ V₀) (P : differentialOperatorsOn Y V₀)
    (l : (formSetting f).operators U) (Ψ : formHomsOn X V) :
    formTransferComp f h (formPrecompose f h₀ P l) Ψ =
      mixedPrecompose f h₀ P (formTransferComp f h l Ψ) :=
  OperatorSetting.operators_ext fun _ _ => rfl

theorem formTransferComp_postcomp (Q : differentialOperatorsOn X V)
    (l : (formSetting f).operators U) (Ψ : formHomsOn X V) :
    formTransferComp f h l (formHomPostcomp Q Ψ) =
      mixedPostcompose f (restrictOperators X h Q) (formTransferComp f h l Ψ) :=
  OperatorSetting.operators_ext fun _ _ => rfl

end FormTransferComp

section Charts

/-- **Over a chart of the target, composing with the coordinate value is bijective.** -/
theorem bijective_transferFormComp_coordinate [Smooth Y.hom] {n : ℕ} {T : Y.left.Opens}
    (hT : IsAffineOpen T) (c : CoordinateSystem k Γ(Y.left, T) (Fin n))
    (hn : T ≤ dimensionLocus Y n) {U : X.left.Opens} (h : U ≤ f.left ⁻¹ᵁ T) :
    Function.Bijective fun t : (functionSetting f).operators U =>
      transferFormComp f h t (coordinateFormHom hT c hn) := by
  let E : ∀ V : Y.left.Opens, V ≤ T → Γ(Y.left, V) →ₗ[k] TopForm Y V := fun V hV =>
    (formCoordEquiv hT c hn hV).symm.toLinearMap.restrictScalars k
  refine ⟨fun t t' e => Subtype.ext (funext fun p => ?_), fun ψ => ?_⟩
  · have hq : ∀ s : (functionSetting f).operators U, s.1 (OperatorSetting.shrink h p) ∘ₗ
        (functionSetting f).resM inf_le_left = s.1 p := fun s =>
      OperatorSetting.apply_comp_resM s p inf_le_left (OperatorSetting.shrink h p).2.2
    refine (hq t).symm.trans (Eq.trans (congrArg (· ∘ₗ _) ?_) (hq t'))
    refine (LinearMap.cancel_right
      (g := (coordinateFormHom hT c hn).1 ⟨p.1.1 ⊓ T, inf_le_right⟩)
      (formCoordEquiv hT c hn inf_le_right).surjective).1 ?_
    have hc : ∀ s : (functionSetting f).operators U,
        (transferFormComp f h s (coordinateFormHom hT c hn)).1 (OperatorSetting.shrink h p) =
          s.1 (OperatorSetting.shrink h p) ∘ₗ
            (coordinateFormHom hT c hn).1 ⟨p.1.1 ⊓ T, inf_le_right⟩ := fun s =>
      transferFormComp_apply_of_le f h s (coordinateFormHom hT c hn) (OperatorSetting.shrink h p)
        inf_le_right
    exact (hc t).symm.trans ((congrArg (fun s : (formToFunctionSetting f).operators U =>
      s.1 (OperatorSetting.shrink h p)) e).trans (hc t'))
  · let F : (functionSetting f).Family U := fun p =>
      ψ.1 (OperatorSetting.shrink h p) ∘ₗ E (p.1.1 ⊓ T) inf_le_right ∘ₗ
        (restrictSections Y inf_le_left).toLinearMap
    have hF : F ∈ (functionSetting f).operators U := by
      refine ⟨fun p q hV hU a => ?_, fun x hx => ?_⟩
      · refine (ψ.2.1 (OperatorSetting.shrink h p) (OperatorSetting.shrink h q)
          (inf_le_inf_right _ hV) hU _).trans (congrArg (ψ.1 _) ?_)
        exact (formCoordEquiv_symm_restrict (V := (OperatorSetting.shrink h p).1.1)
          (V' := (OperatorSetting.shrink h q).1.1) hT c hn inf_le_right
            (inf_le_inf_right _ hV) _).trans (congrArg _
              ((restrictSections_restrictSections Y _ _ a).trans
                (restrictSections_restrictSections Y hV inf_le_left a).symm))
      · obtain ⟨W, hW, m, hm⟩ := ψ.2.2 x hx
        refine ⟨W, hW, m + 0, fun p hp => ?_⟩
        change IsOrderLE _ _ _ ((ψ.1 (OperatorSetting.shrink h p) ∘ₗ E (p.1.1 ⊓ T) inf_le_right) ∘ₗ
          (restrictSections Y inf_le_left).toLinearMap)
        exact IsOrderLE.comp_restriction ((functionSetting f).resM inf_le_left)
          ((functionSetting f).resA inf_le_left)
          ((functionSetting f).resM_smul inf_le_left)
          (fun a => (functionSetting f).qN_res (le_inf p.2.2 (p.2.1.trans h)) inf_le_left a)
          ((hm (OperatorSetting.shrink h p) hp).comp
            (isOrderLE_zero_iff.2 fun a b =>
              (formCoordEquiv hT c hn inf_le_right).symm.map_smul a b))
    refine ⟨⟨F, hF⟩, Subtype.ext (funext fun p => ?_)⟩
    have hq : ∀ s : (formToFunctionSetting f).operators U, s.1 (OperatorSetting.shrink h p) ∘ₗ
        (formToFunctionSetting f).resM inf_le_left = s.1 p := fun s =>
      OperatorSetting.apply_comp_resM s p inf_le_left (OperatorSetting.shrink h p).2.2
    refine (hq _).symm.trans (Eq.trans (congrArg (· ∘ₗ _) ?_) (hq ψ))
    refine (transferFormComp_apply_of_le f h ⟨F, hF⟩ (coordinateFormHom hT c hn)
      (OperatorSetting.shrink h p) inf_le_right).trans ?_
    exact comp_inverse_comp_eq (E := E (p.1.1 ⊓ T ⊓ T) inf_le_right)
      (b := (restrictSections Y inf_le_left).toLinearMap)
      (d := (coordinateFormHom hT c hn).1 ⟨p.1.1 ⊓ T, inf_le_right⟩)
      (e := (coordinateFormHom hT c hn).1 ⟨p.1.1 ⊓ T ⊓ T, inf_le_right⟩)
      (OperatorSetting.apply_comp_resM ψ (OperatorSetting.shrink h p) inf_le_left
        (OperatorSetting.shrink h (OperatorSetting.shrink h p)).2.2)
      (restrict_comp_formHom (coordinateFormHom hT c hn) ⟨p.1.1 ⊓ T, inf_le_right⟩
        ⟨p.1.1 ⊓ T ⊓ T, inf_le_right⟩ inf_le_left)
      (fun x => (formCoordEquiv hT c hn inf_le_right).symm_apply_apply x)

/-- **Over a chart of the source, composing with the coordinate value is bijective.** -/
theorem bijective_formTransferComp_coordinate [Smooth X.hom] {n : ℕ} {T : X.left.Opens}
    (hT : IsAffineOpen T) (c : CoordinateSystem k Γ(X.left, T) (Fin n))
    (hn : T ≤ dimensionLocus X n) {U : X.left.Opens} (h : U ≤ T) :
    Function.Bijective fun l : (formSetting f).operators U =>
      formTransferComp f h l (coordinateFormHom hT c hn) := by
  refine ⟨fun l l' e => OperatorSetting.operators_ext fun p η => ?_, fun ψ => ?_⟩
  · exact (formCoordEquiv hT c hn (p.2.1.trans h)).injective
      (congrArg (fun φ : (formToFunctionSetting f).operators U => φ.1 p η) e)
  · let E : ∀ p : OperatorIndex f.left.base U, Γ(X.left, p.1.2) →ₗ[k] TopForm X p.1.2 := fun p =>
      (formCoordEquiv hT c hn (p.2.1.trans h)).symm.toLinearMap.restrictScalars k
    refine ⟨⟨fun p => E p ∘ₗ ψ.1 p, fun p q hV hU η => ?_, fun x hx => ?_⟩,
      OperatorSetting.operators_ext fun p η =>
        (formCoordEquiv hT c hn (p.2.1.trans h)).apply_symm_apply _⟩
    · exact (formCoordEquiv_symm_restrict hT c hn (p.2.1.trans h) hU _).trans
        (congrArg _ (ψ.2.1 p q hV hU η))
    · obtain ⟨W, hW, m, hm⟩ := ψ.2.2 x hx
      exact ⟨W, hW, 0 + m, fun p hp => (IsOrderLE.change (rM := mulHom X p.1.2)
        (rN := formMulHom X p.1.2) (pullbackSections f p.2.2)
        (fun _ => rfl) (fun _ => rfl) (isOrderLE_zero_iff.2 fun a b =>
          (formCoordEquiv hT c hn (p.2.1.trans h)).symm.map_smul a b)).comp (hm p hp)⟩

end Charts

end SatakePackage.ClassicalLanglands

end
