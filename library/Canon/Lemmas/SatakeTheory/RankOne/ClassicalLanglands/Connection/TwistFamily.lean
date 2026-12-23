import Canon.Lemmas.ClassicalLanglands.Connection.AbelianCommutative
import Canon.Lemmas.ClassicalLanglands.Connection.ProductFunctions
import Canon.Lemmas.ClassicalLanglands.Connection.RigidifiedFamily
import Canon.Lemmas.ClassicalLanglands.Connection.UnitFamily
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Connection.OneForms

/-!
# Twists of the trivial family by one-forms

Twists by one one-form are isomorphic and tensor products add the one-forms. For an abelian
variety over an algebraically closed field every one-form with coefficients gives a twist, which
determines it, and a family on the trivial bundle is a twist.

## Main results

* `ClassicalLanglands.ConnectionLineBundle.IsTwistOfTrivial.Internal.of_hom`,
  `IsTwistOfTrivial.nonempty_hom_id`.
* `ClassicalLanglands.ConnectionLineBundle.IsTensor.Internal.isTwistOfTrivial`: additivity.
* `ClassicalLanglands.ConnectionLineBundle.Internal.exists_isTwistOfTrivial`,
  `IsTwistOfTrivial.Internal.unique`, `exists_isTwistOfTrivial_of_iso`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry TensorProduct

namespace SatakeTheory.RankOne.ClassicalLanglands.ConnectionLineBundle

open SatakeTheory.RankOne _root_.ClassicalLanglands _root_.ClassicalLanglands.ConnectionLineBundle

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

section General

variable {k : Type u} [CommRing k] {A T : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {L L₁ L₂ M : ConnectionLineBundle A T} {θ θ' : Γ(T.left, ⊤) ⊗[k] globalOneForms A}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
/-- A map over the identity carries a twist to a twist by the same one-form. -/
theorem IsTwistOfTrivial.Internal.of_hom (f : ConnectionLineBundle.Hom (𝟙 T) L M)
    (h : L.IsTwistOfTrivial θ) :
    M.IsTwistOfTrivial θ := by
  obtain ⟨s, hs, h0, hd⟩ := h
  let G := (A ◁ 𝟙 T).left
  have hG : G = 𝟙 _ := by simp [G]
  have hle : ∀ V : (A ⊗ T).left.Opens, V ≤ G ⁻¹ᵁ V := fun V => by
    rw [hG]
    exact le_rfl
  let s' : Γ(M.obj, G ⁻¹ᵁ ⊤) := pushApp G f.map ⊤ s
  have := f.isIso_map
  have hs' : IsGenerator M.obj s' := isGenerator_app_of_adjoint_isIso G f.map L.isInvertible hs
  refine ⟨(s' : Γ(M.obj, ⊤)), hs', ?_, fun U V hV P => ?_⟩
  · refine (f.map_atZero ⊤ s).trans ?_
    rw [h0]
    exact map_one _
  · have e1 : pushApp G f.map V (L.connection.act hV P (L.obj.res le_top s)) =
        M.connection.act _ P (pushApp G f.map V (L.obj.res le_top s)) :=
      f.isHorizontal.2 U V hV P _
    rw [show L.connection.act hV P (L.obj.res le_top s) =
      formValue hV P θ • L.obj.res le_top s from hd U V hV P, app_smul_pushforward] at e1
    have e2 := congrArg (M.obj.res (hle V)) e1
    have e3 : (A ⊗ T).left.presheaf.map (homOfLE (hle V)).op (G.app V (formValue hV P θ)) =
        formValue hV P θ := by
      have e : ∀ (G : (A ⊗ T).left ⟶ (A ⊗ T).left), G = 𝟙 _ → ∀ (i : V ≤ G ⁻¹ᵁ V)
          (r : Γ((A ⊗ T).left, V)),
          (A ⊗ T).left.presheaf.map (homOfLE i).op (G.app V r) = r := by
        rintro _ rfl i r
        exact ConcreteCategory.congr_hom ((A ⊗ T).left.presheaf.map_id (op V)) r
      exact e G hG _ _
    rw [res_smul, e3] at e2
    have e4 : M.obj.res (hle V) (pushApp G f.map V (L.obj.res le_top s)) =
        M.obj.res (le_top : V ≤ G ⁻¹ᵁ ⊤) s' := by
      rw [← res_app_pushforward G f.map (le_top : V ≤ ⊤) s, res_res]
      rfl
    exact (congrArg (M.connection.act hV P) e4.symm).trans
      ((M.connection.act_map _ (hle V) P _).symm.trans
        (e2.symm.trans (congrArg (formValue hV P θ • ·) e4)))

-- morphisms into a product are slow to unify

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
/-- Tensor products add the one-forms. -/
theorem IsTensor.Internal.isTwistOfTrivial (h : IsTensor L₁ L₂ L) (h₁ : L₁.IsTwistOfTrivial θ)
    (h₂ : L₂.IsTwistOfTrivial θ') : L.IsTwistOfTrivial (θ + θ') := by
  obtain ⟨β, hβ, hd, h0⟩ := h.exists_pairing
  obtain ⟨s, hs, hs0, hsd⟩ := h₁
  obtain ⟨t, ht, ht0, htd⟩ := h₂
  refine ⟨β ⊤ s t, hβ.isGenerator hs ht, by rw [h0, hs0, ht0, _root_.one_mul],
    fun U V hV P => ?_⟩
  refine (congrArg (L.connection.act hV P) (hβ.res (le_top : V ≤ ⊤) s t)).trans ?_
  refine (hd U V hV P _ _).trans ((congrArg₂ (· + ·)
    ((congrArg (fun x => β V x (L₂.obj.res le_top t)) (hsd U V hV P)).trans
      (hβ.smul_left V _ _ _))
    ((congrArg (β V (L₁.obj.res le_top s)) (htd U V hV P)).trans
      (hβ.smul_right V _ _ _))).trans ((_root_.add_smul _ _ _).symm.trans ?_))
  exact congrArg₂ (fun r x => r • x) ((formValue hV P).map_add θ θ').symm
    (hβ.res (le_top : V ≤ ⊤) s t).symm

/-- Twists by the same one-form differ by a map over the identity. -/
theorem IsTwistOfTrivial.nonempty_hom_id (h : L.IsTwistOfTrivial θ) (h' : M.IsTwistOfTrivial θ) :
    Nonempty (ConnectionLineBundle.Hom (𝟙 T) L M) := by
  obtain ⟨s, hs, hs0, hsd⟩ := h
  obtain ⟨t, ht, ht0, htd⟩ := h'
  obtain ⟨d, -, hd⟩ := exists_connectionAlong_unit A T
  obtain ⟨eL, heL⟩ := IsGenerator.exists_iso_unit (show IsGenerator L.obj s from hs)
  obtain ⟨eM, heM⟩ := IsGenerator.exists_iso_unit (show IsGenerator M.obj t from ht)
  let e := eL ≪≫ eM.symm
  let φ : ∀ V, Γ(L.obj, V) →+ Γ(M.obj, V) := fun V => (e.hom.app V).hom
  have hφs : φ ⊤ s = t := by
    refine Eq.trans (congrArg (eM.inv.app ⊤) heL) ?_
    refine Eq.trans (congrArg (eM.inv.app ⊤) heM).symm ?_
    exact congrArg (fun ψ : M.obj ⟶ M.obj => Scheme.Modules.Hom.app ψ ⊤ t) eM.hom_inv_id
  have hφ : ∀ (V : (A ⊗ T).left.Opens) (r : Γ((A ⊗ T).left, V)),
      φ V (r • L.obj.res le_top s) = r • M.obj.res le_top t := fun V r => by
    refine (Scheme.Modules.Hom.app_smul e.hom r _).trans (congrArg (r • ·) ?_)
    exact (ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality
      (homOfLE (le_top : V ≤ ⊤)).op) s).trans (congrArg (M.obj.res le_top) hφs)
  obtain ⟨f⟩ := nonempty_hom_self M
  refine ⟨⟨e.hom ≫ f.map, ?_, ⟨f.isHorizontal.1, fun U V hV P l => ?_⟩, fun V l => ?_⟩⟩
  · have := f.isIso_map
    rw [Adjunction.homEquiv_naturality_left_symm]
    infer_instance
  · obtain ⟨r, rfl⟩ := (hs V le_top).2 l
    refine (congrArg (pushApp (A ◁ 𝟙 T).left f.map V) ?_).trans (f.isHorizontal.2 U V hV P _)
    change φ V (L.connection.act hV P (r • L.obj.res le_top s)) =
      M.connection.act hV P (φ V (r • L.obj.res le_top s))
    let q : Γ((A ⊗ T).left, V) := d.act hV P r
    have hL : L.connection.act hV P (r • L.obj.res le_top s) =
        (q + r * formValue hV P θ) • L.obj.res le_top s :=
      (hd L.connection U V hV P r _).trans ((congrArg (fun x => q • L.obj.res le_top s + r • x)
        (hsd U V hV P)).trans ((congrArg (q • L.obj.res le_top s + ·) (smul_smul r _ _)).trans
          (_root_.add_smul _ _ _).symm))
    have hM : M.connection.act hV P (r • M.obj.res le_top t) =
        (q + r * formValue hV P θ) • M.obj.res le_top t :=
      (hd M.connection U V hV P r _).trans ((congrArg (fun x => q • M.obj.res le_top t + r • x)
        (htd U V hV P)).trans ((congrArg (q • M.obj.res le_top t + ·) (smul_smul r _ _)).trans
          (_root_.add_smul _ _ _).symm))
    exact (congrArg (φ V) hL).trans ((hφ _ _).trans (hM.symm.trans
      (congrArg (M.connection.act hV P) (hφ V r).symm)))
  · obtain ⟨r, rfl⟩ := (hs V le_top).2 l
    refine (f.map_atZero V _).trans (congrArg (pullSection (𝟙 T) _) ?_)
    change M.atZero V (φ V (r • L.obj.res le_top s)) = L.atZero V (r • L.obj.res le_top s)
    rw [hφ, atZero_smul, atZero_smul, ← atZero_res, ← atZero_res, hs0, ht0]

-- morphisms into a product are slow to unify

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
/-- Pulling a global function on `T` back to `A × T` and then to the identity section gives it
back. -/
theorem app_zeroSection_pullGlobal (x : Γ(T.left, ⊤)) :
    (zeroSection A T).left.app ⊤ (pullGlobal (A := A) ⊤ x) = x := by
  have h : ∀ g : T.left ⟶ T.left, g = 𝟙 _ → ∀ hle, g.appLE ⊤ ⊤ hle x = x := by
    rintro _ rfl hle
    simp [Scheme.Hom.appLE]
  refine (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE _) _).trans ?_
  refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE _ _ ⊤ ⊤ _ _ _) x).trans ?_
  refine h _ ?_ _
  rw [← Over.comp_left, lift_snd]
  rfl

end General

section Frame

variable {k : Type u} [Field k] {A T : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- A generator equal to one along the identity is unique when the functions on `A × T` are
pulled back from `T`. -/
theorem eq_of_atZero_eq_one
    (hA : Function.Surjective ((snd A T).left.app ⊤)) (L : ConnectionLineBundle A T)
    {s t : Γ(L.obj, ⊤)} (hs : IsGenerator L.obj s) (hs0 : L.atZero ⊤ s = 1)
    (ht0 : L.atZero ⊤ t = 1) : s = t := by
  obtain ⟨r, hr⟩ := (hs ⊤ le_rfl).2 t
  simp only [res_self] at hr
  obtain ⟨c, hc⟩ := hA r
  have hc' : pullGlobal (A := A) ⊤ c = r :=
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _) c).trans hc
  have e : (zeroSection A T).left.app ⊤ r = 1 := by
    rw [← hr, atZero_smul, hs0, _root_.mul_one] at ht0
    exact ht0
  rw [← hc', app_zeroSection_pullGlobal] at e
  rw [← hr, ← hc', e, map_one, one_smul]

variable (F : InvariantFrame A) [IsAlgClosed k] [IsAbelianVariety A] {L : ConnectionLineBundle A T}
  {θ θ' : Γ(T.left, ⊤) ⊗[k] globalOneForms A}

include F in
/-- A global generator equal to one along the identity, with constant derivatives along the
frame, makes a twist. -/
private theorem isTwistOfTrivial_of_frameAct {c : Fin F.rank → Γ(T.left, ⊤)}
    (hθ : F.oneFormsTensorEquiv T θ = c) {s : Γ(L.obj, ⊤)} (hs : IsGenerator L.obj s)
    (h0 : L.atZero ⊤ s = 1)
    (hd : ∀ i, F.frameAct L.connection i ⊤ s = pullGlobal (A := A) ⊤ (c i) • s) :
    L.IsTwistOfTrivial θ := by
  refine ⟨s, hs, h0, fun U V hV P => ?_⟩
  let φ : vectorFields A U →+ Γ(L.obj, V) :=
    (AddMonoidHom.eval (L.obj.res (le_top : V ≤ ⊤) s)).comp (L.connection.act hV)
  change φ P = formValue hV P θ • L.obj.res (le_top : V ≤ ⊤) s
  have e : formValue hV P θ =
      ∑ i, pullSection (fst A T) hV (F.coord U P i) * pullGlobal V (c i) :=
    (congrArg (fun Q => formValue hV Q θ) (F.sum_coord U P).symm).trans
      ((InvariantFrame.Internal.formValue_eq_sum F hV θ (F.coord U P)).trans
        (Finset.sum_congr rfl fun i _ =>
          congrArg (fun x => pullSection (fst A T) hV (F.coord U P i) * pullGlobal V x)
            (congrFun hθ i)))
  have hi : ∀ i, φ (F.fieldOn U i) = pullGlobal V (c i) • L.obj.res (le_top : V ≤ ⊤) s := fun i =>
    (L.connection.act_restrict le_top hV (F.field i) _).trans
      ((L.connection.act_map _ (le_top : V ≤ ⊤) (F.field i) s).symm.trans
        ((congrArg (L.obj.res le_top) (hd i)).trans ((res_smul _ _ _).trans
          (congrArg (· • L.obj.res (le_top : V ≤ ⊤) s)
            (InvariantFrame.map_pullSection (snd A T) _ le_top (c i))))))
  refine (congrArg φ (F.sum_coord U P).symm).trans ((map_sum φ _ _).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_smul.symm.trans (congrArg (· • L.obj.res (le_top : V ≤ ⊤) s) e.symm))))
  exact (L.connection.act_smul hV _ _ _).trans ((congrArg
    (pullSection (fst A T) hV (F.coord U P i) • ·) (hi i)).trans (smul_smul _ _ _))

include F in
/-- The derivatives of the generator of a twist along the frame are the coordinates. -/
private theorem IsTwistOfTrivial.exists_frameAct (h : L.IsTwistOfTrivial θ) :
    ∃ s : Γ(L.obj, ⊤), IsGenerator L.obj s ∧ L.atZero ⊤ s = 1 ∧ ∀ i,
      F.frameAct L.connection i ⊤ s =
        pullGlobal (A := A) ⊤ (F.oneFormsTensorEquiv T θ i) • s := by
  obtain ⟨s, hs, h0, hd⟩ := h
  refine ⟨s, hs, h0, fun i => ?_⟩
  have htop : (⊤ : (A ⊗ T).left.Opens) ≤ (fst A T).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  exact (congrArg (L.connection.act htop (F.field i)) (res_self s).symm).trans
    ((L.connection.act_restrict le_top htop (F.field i) _).symm.trans
      ((hd ⊤ ⊤ htop (restrictVectorField le_top (F.field i))).trans
        (congrArg₂ (fun r x => r • x) (InvariantFrame.Internal.formValue_field F htop θ i)
          (res_self s))))

omit L θ θ' in
include F in
/-- Adding constants to the derivatives along the frame gives a connection. -/
theorem exists_connection_add (L : ConnectionLineBundle A T) (c : Fin F.rank → Γ(T.left, ⊤)) :
    ∃ C : ConnectionAlong (fst A T) (snd A T) L.obj, ∀ i (W : (A ⊗ T).left.Opens) (l : Γ(L.obj, W)),
      F.frameAct C i W l = F.frameAct L.connection i W l + pullGlobal W (c i) • l := by
  have := IsAbelianVariety.isCommMonObj A
  let a : Fin F.rank → ∀ W : (A ⊗ T).left.Opens, Γ(L.obj, W) →+ Γ(L.obj, W) := fun i W =>
    F.frameAct L.connection i W + DistribSMul.toAddMonoidHom Γ(L.obj, W) (pullGlobal W (c i))
  have ha : ∀ i W (l : Γ(L.obj, W)),
      a i W l = F.frameAct L.connection i W l + pullGlobal W (c i) • l := fun _ _ _ => rfl
  have hder : ∀ i, IsDerivativeAlong (globalDerivation (F.lift T i)) L.obj (a i) := fun i => by
    convert (F.isDerivativeAlong_frameAct L.connection i).add_smul (pullGlobal ⊤ (c i)) using 1
    funext W
    exact congrArg (fun x => F.frameAct L.connection i W +
        DistribSMul.toAddMonoidHom Γ(L.obj, W) x)
      (InvariantFrame.map_pullSection (snd A T) _ le_top (c i)).symm
  have hconst : ∀ i j W (l : Γ(L.obj, W)), F.frameAct L.connection i W (pullGlobal W (c j) • l) =
      pullGlobal W (c j) • F.frameAct L.connection i W l := fun i j W l =>
    L.connection.act_const _ _ (c j) (F.field i) l
  obtain ⟨C, hC, -⟩ := F.existsUnique_connection a hder fun i j W l => by
    simp only [ha, map_add, smul_add, hconst, F.frameAct_comm L.connection i j,
      smul_comm (pullGlobal W (c i)) (pullGlobal W (c j))]
    abel
  exact ⟨C, fun i W l => (DFunLike.congr_fun (congrFun (hC i) W) l).trans (ha i W l)⟩

-- morphisms into a product are slow to unify

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
omit F in
/-- A family on a trivial bundle is a twist of the trivial family. -/
theorem exists_isTwistOfTrivial_of_iso
    (h : Nonempty (L.obj ≅ SheafOfModules.unit (A ⊗ T).left.ringCatSheaf)) :
    ∃ θ, L.IsTwistOfTrivial θ := by
  have := IsAbelianVariety.smooth A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  obtain ⟨e⟩ := h
  let s₀ := e.inv.app ⊤ (1 : Γ((A ⊗ T).left, ⊤))
  have hs₀ : IsGenerator L.obj s₀ := isGenerator_of_iso_unit e
  obtain ⟨u, hu⟩ := L.isUnit_atZero hs₀
  let p : Γ(T.left, ⊤) →+* Γ((A ⊗ T).left, ⊤) := pullGlobal ⊤
  have hp : ∀ x, (zeroSection A T).left.app ⊤ (p x) = x := app_zeroSection_pullGlobal
  let u' : Γ(T.left, ⊤)ˣ := u⁻¹
  let s := p (u' : Γ(T.left, ⊤)) • s₀
  have hs : IsGenerator L.obj s := hs₀.unit_smul (u'.isUnit.map p)
  have h0 : L.atZero ⊤ s = 1 := by
    rw [atZero_smul, hp, ← hu]
    exact u.inv_mul
  have hr : ∀ i, ∃ c, F.frameAct L.connection i ⊤ s = pullGlobal ⊤ c • s := fun i => by
    obtain ⟨r, hr⟩ := (hs ⊤ le_rfl).2 (F.frameAct L.connection i ⊤ s)
    obtain ⟨c, hc⟩ := (IsAbelianVariety.bijective_app_snd A T ⊤).2 r
    refine ⟨c, ?_⟩
    rw [← hr, res_self, ← hc]
    exact congrArg (· • s) (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _) c).symm
  choose c hc using hr
  exact ⟨(F.oneFormsTensorEquiv T).symm c,
    isTwistOfTrivial_of_frameAct F (LinearEquiv.apply_symm_apply _ c) hs h0 hc⟩

omit F in
/-- Every one-form with coefficients gives a twist of the trivial family. -/
theorem Internal.exists_isTwistOfTrivial (θ : Γ(T.left, ⊤) ⊗[k] globalOneForms A) :
    ∃ L : ConnectionLineBundle A T, L.IsTwistOfTrivial θ := by
  have := IsAbelianVariety.smooth A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  obtain ⟨O, hO, -⟩ := exists_unit (A := A) (T := T)
  obtain ⟨θ₀, hθ₀⟩ := exists_isTwistOfTrivial_of_iso (L := O) ⟨eqToIso hO⟩
  obtain ⟨s, hs, h0, hd⟩ := IsTwistOfTrivial.exists_frameAct F hθ₀
  let c := F.oneFormsTensorEquiv T θ
  let c₀ := F.oneFormsTensorEquiv T θ₀
  obtain ⟨C, hC⟩ := exists_connection_add F O (fun i => c i - c₀ i)
  refine ⟨⟨O.obj, O.isInvertible, C, O.rigidification, O.isIso_rigidification⟩, ?_⟩
  refine isTwistOfTrivial_of_frameAct F
    (L := ⟨O.obj, O.isInvertible, C, O.rigidification, O.isIso_rigidification⟩) (c := c) rfl hs h0
    fun i => ?_
  exact (hC i ⊤ s).trans ((congrArg (· + pullGlobal ⊤ (c i - c₀ i) • s) (hd i)).trans
    ((_root_.add_smul _ _ _).symm.trans (congrArg (· • s) ((map_add _ _ _).symm.trans
      (congrArg (pullGlobal ⊤) (add_sub_cancel _ _))))))

-- morphisms into a product are slow to unify

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
omit F in
/-- A twist determines its one-form. -/
theorem IsTwistOfTrivial.Internal.unique (h : L.IsTwistOfTrivial θ) (h' : L.IsTwistOfTrivial θ') :
    θ = θ' := by
  have := IsAbelianVariety.smooth A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  obtain ⟨s, hs, h0, hd⟩ := IsTwistOfTrivial.exists_frameAct F h
  obtain ⟨t, -, ht0, htd⟩ := IsTwistOfTrivial.exists_frameAct F h'
  obtain rfl := eq_of_atZero_eq_one (IsAbelianVariety.bijective_app_snd A T ⊤).2 L hs h0 ht0
  refine (F.oneFormsTensorEquiv T).injective (funext fun i => ?_)
  refine (IsAbelianVariety.bijective_app_snd A T ⊤).1 ?_
  have e := (hd i).symm.trans (htd i)
  rw [← res_self s] at e
  have e' := (hs ⊤ le_rfl).1 e
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _) _).symm.trans
    (e'.trans (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _) _))

end Frame

end SatakeTheory.RankOne.ClassicalLanglands.ConnectionLineBundle

end
