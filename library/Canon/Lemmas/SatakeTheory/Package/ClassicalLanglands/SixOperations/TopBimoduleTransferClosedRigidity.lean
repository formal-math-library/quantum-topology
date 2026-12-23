import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftRigidity
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.TopIdentification
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TopBimoduleTransferClosedLocal

/-!
# Rigidity of `D_{X→Y}` along an immersion

An endomorphism of the sections of `D_{X→Y}` on a chart adapted to an immersion which commutes
with the operators on both sides multiplies the pullback of functions by a function killed by the
coordinate derivations, so, on an irreducible chart over an algebraically closed field, by a
constant. Hence on the part `W` of `X` the automorphisms over non-empty irreducible opens of
charts are the non-zero constants, each once.

## Main results

* `RelativeBimodule.existsUnique_eq_scalar_of_rightGenerated`
* `SixOperations.ImmersionChart.existsUnique_eq_scalar_restrict`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra

namespace RelativeBimodule

open _root_.ClassicalLanglands.RelativeBimodule

variable {Z : TopCat.{u}} {S R : (Opens Z)ᵒᵖ ⥤ RingCat.{u}} {T : RelativeBimodule (𝟙 Z) S R}
  {k : Type u} [Field k] (β : k →+* S.obj (op ⊤))
  (hβ : ∀ (V : Opens Z) (c : k) (s : S.obj (op V)), Commute (constantOn β V c) s)

/-- Restricting a constant multiple gives the constant multiple of the restriction. -/
theorem res_constantOn {V V' : Opens Z} (i : V' ⟶ V) (a : k) (t : T.carrier.obj (op V)) :
    T.res i (constantOn β V a • t) = constantOn β V' a • T.res i t := by
  rw [T.res_smul, show (S.map i.op).hom (constantOn β V a) = constantOn β V' a from
    congr($((S.map_comp (homOfLE (le_top : V ≤ ⊤)).op i.op).symm) (β a))]

/-- **Automorphisms are constants once they are so on a generator.** Let the bimodule be a sheaf
generated from the right on `U₀` by `e`, on which the constants act faithfully. An automorphism on
a non-empty irreducible `U ⊆ U₀` which near every point multiplies `e` by a constant is a
non-zero constant, in one way. -/
theorem existsUnique_eq_scalar_of_rightGenerated (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)
    {U₀ : Opens Z} {e : T.carrier.obj (op U₀)} (hgen : T.IsRightGeneratedBy e)
    (hfaith : ∀ (W : Opens Z) (hW : W ≤ U₀), (W : Set Z).Nonempty → ∀ a b : k,
      constantOn β W a • T.res (homOfLE hW) e = constantOn β W b • T.res (homOfLE hW) e → a = b)
    {U : Opens Z} (hU : U ≤ U₀) (hirr : IsPreirreducible (U : Set Z))
    (hne : (U : Set Z).Nonempty) (φ : IsoOn T T U)
    (hloc : ∀ x ∈ U, ∃ (W : Opens Z) (hW : W ≤ U) (a : k), x ∈ W ∧
      φ.app W hW (T.res (homOfLE (hW.trans hU)) e) =
        constantOn β W a • T.res (homOfLE (hW.trans hU)) e) :
    ∃! a : kˣ, φ = IsoOn.scalar β hβ a U := by
  choose W hW a hxW ha using hloc
  obtain ⟨x₀, hx₀⟩ := hne
  have haeq : ∀ x hx, a x hx = a x₀ hx₀ := fun x hx => by
    obtain ⟨y, hy⟩ := hirr (W x hx) (W x₀ hx₀) (W x hx).isOpen (W x₀ hx₀).isOpen
      ⟨x, hx, hxW x hx⟩ ⟨x₀, hx₀, hxW x₀ hx₀⟩
    let O : Opens Z := W x hx ⊓ W x₀ hx₀
    refine hfaith O ((inf_le_left.trans (hW x hx)).trans hU) ⟨y, hy.2⟩ _ _ ?_
    have e₁ := congrArg (T.res (homOfLE (inf_le_left : O ≤ W x hx))) (ha x hx)
    have e₂ := congrArg (T.res (homOfLE (inf_le_right : O ≤ W x₀ hx₀))) (ha x₀ hx₀)
    rw [← φ.app_res, res_constantOn, ← res_comp] at e₁ e₂
    exact e₁.symm.trans e₂
  let lam := a x₀ hx₀
  have key : ∀ (V : Opens Z) (hV : V ≤ U) (t : T.carrier.obj (op V)),
      φ.app V hV t = constantOn β V lam • t := fun V hV t => by
    choose O hO hxO r hr using hgen (hV.trans hU) t
    refine res_ext hT (fun x : {x // x ∈ V} => O x.1 x.2 ⊓ W x.1 (hV x.2))
      (fun x => inf_le_left.trans (hO x.1 x.2))
      (fun x hx => ⟨⟨x, hx⟩, hxO x hx, hxW x (hV hx)⟩) fun x => ?_
    let O' : Opens Z := O x.1 x.2 ⊓ W x.1 (hV x.2)
    rw [← φ.app_res, res_constantOn]
    have ht := T.res_translate (inf_le_left : O' ≤ O x.1 x.2) (hr x.1 x.2)
    have e₁ := congrArg (T.res (homOfLE (inf_le_right : O' ≤ W x.1 (hV x.2)))) (ha x.1 (hV x.2))
    rw [← φ.app_res, res_constantOn, ← res_comp, haeq] at e₁
    rw [← ht]
    refine (φ.app_act (V := O') _ (W := O') (fun _ hy => hy) _ _).trans ?_
    refine Eq.trans ?_ (((T.act (U := O') (V := O') fun _ hy => hy) _).map_smul _ _)
    exact congrArg _ e₁
  have hlam : lam ≠ 0 := fun h0 => by
    have hv := key (W x₀ hx₀) (hW x₀ hx₀) (T.res (homOfLE ((hW x₀ hx₀).trans hU)) e)
    rw [h0, map_zero, zero_smul, AddEquiv.map_eq_zero_iff] at hv
    refine one_ne_zero (α := k) (hfaith _ ((hW x₀ hx₀).trans hU) ⟨x₀, hxW x₀ hx₀⟩ 1 0 ?_)
    rw [hv, smul_zero, smul_zero]
  refine ⟨Units.mk0 lam hlam, IsoOn.ext (funext fun V => funext fun hV =>
    AddEquiv.ext (key V hV)), fun b hb => Units.ext ?_⟩
  refine hfaith _ ((hW x₀ hx₀).trans hU) ⟨x₀, hxW x₀ hx₀⟩ _ _ ?_
  refine Eq.trans ?_ (key (W x₀ hx₀) (hW x₀ hx₀) _)
  rw [hb]
  rfl

section Restrict

open SixOperations.SheafRightQuotient

variable {Z : TopCat.{u}} {S R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {T : RelativeBimodule (𝟙 Z) S.obj R.obj} {k : Type u} [Field k]
  {α : ∀ V : (Opens Z)ᵒᵖ, k →+* S.obj.obj V}

/-- The constants of the ring on a part of the space. -/
private def restrictConstants (α : ∀ V : (Opens Z)ᵒᵖ, k →+* S.obj.obj V) (W : Opens Z) :
    k →+* (restrictSheafRing W S).obj.obj (op ⊤) :=
  α (op ((openImage W).obj ⊤))

/-- The constants of the ring on a part are those of the whole. -/
private theorem constantOn_restrict (hα : ∀ {V V' : (Opens Z)ᵒᵖ} (i : V ⟶ V') (a : k),
      S.obj.map i (α V a) = α V' a) (W : Opens Z)
    (V : Opens ((Opens.toTopCat Z).obj W)) (a : k) :
    constantOn (restrictConstants α W) V a = α (op ((openImage W).obj V)) a :=
  hα _ a

private theorem commute_constantOn_restrict (hα : ∀ {V V' : (Opens Z)ᵒᵖ} (i : V ⟶ V') (a : k),
      S.obj.map i (α V a) = α V' a)
    (hc : ∀ (V : (Opens Z)ᵒᵖ) (a : k) (s : S.obj.obj V), α V a * s = s * α V a) (W : Opens Z)
    (V : Opens ((Opens.toTopCat Z).obj W)) (a : k)
    (s : (restrictSheafRing W S).obj.obj (op V)) :
    Commute (constantOn (restrictConstants α W) V a) s := by
  rw [constantOn_restrict hα]
  exact hc _ a s

/-- **Automorphisms of a restricted bimodule are constants** once they are so near each point on a
section with restrictions `e` that generates from the right and has no constant multiples but the
obvious ones. -/
private theorem existsUnique_eq_scalar_restrictOpen (hα : ∀ {V V' : (Opens Z)ᵒᵖ} (i : V ⟶ V')
      (a : k), S.obj.map i (α V a) = α V' a) (W : Opens Z)
    (hβ : ∀ (V : Opens ((Opens.toTopCat Z).obj W)) (c : k)
      (s : (restrictSheafRing W S).obj.obj (op V)),
      Commute (constantOn (restrictConstants α W) V c) s)
    (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf) (e : ∀ V : Opens Z, T.carrier.obj (op V))
    (he : ∀ {V V' : Opens Z} (h : V' ≤ V), T.res (homOfLE h) (e V) = e V') {U₀ : Opens Z}
    (hgen : T.IsRightGeneratedBy (e U₀))
    (hfaith : ∀ V : Opens Z, (V : Set Z).Nonempty → ∀ a b : k,
      α (op V) a • e V = α (op V) b • e V → a = b)
    {U : Opens ((Opens.toTopCat Z).obj W)} (hU : U ≤ traceOpen W U₀)
    (hirr : IsPreirreducible (U : Set ((Opens.toTopCat Z).obj W)))
    (hne : (U : Set ((Opens.toTopCat Z).obj W)).Nonempty)
    (φ : IsoOn (T.restrictSheafOpen (id_comp_inclusion' W))
      (T.restrictSheafOpen (id_comp_inclusion' W)) U)
    (hloc : ∀ x ∈ U, ∃ (V : Opens ((Opens.toTopCat Z).obj W)) (hV : V ≤ U) (a : k), x ∈ V ∧
      (φ.app V hV (e ((openImage W).obj V)) : T.carrier.obj (op ((openImage W).obj V))) =
        α (op ((openImage W).obj V)) a • e ((openImage W).obj V)) :
    ∃! a : kˣ, φ = IsoOn.scalar (S := (restrictSheafRing W S).obj)
      (T' := T.restrictSheafOpen (id_comp_inclusion' W)) (restrictConstants α W) hβ a U := by
  have hres : ∀ {V : Opens ((Opens.toTopCat Z).obj W)} (hV : V ≤ traceOpen W U₀),
      ((T.restrictSheafOpen (id_comp_inclusion' W)).res (homOfLE hV)
        (T.res (homOfLE (openImage_obj_map_le W U₀)) (e U₀)) :
          T.carrier.obj (op ((openImage W).obj V))) = e ((openImage W).obj V) := fun {V} hV =>
    (congrArg (T.res ((openImage W).map (homOfLE hV))) (he (openImage_obj_map_le W U₀))).trans
      (he ((openImage W).map (homOfLE hV)).le)
  have hsmul : ∀ {V : Opens ((Opens.toTopCat Z).obj W)} (hV : V ≤ traceOpen W U₀) (a : k),
      (constantOn (restrictConstants α W) V a •
        (T.restrictSheafOpen (id_comp_inclusion' W)).res (homOfLE hV)
          (T.res (homOfLE (openImage_obj_map_le W U₀)) (e U₀)) :
            T.carrier.obj (op ((openImage W).obj V))) =
        α (op ((openImage W).obj V)) a • e ((openImage W).obj V) := fun {V} hV a =>
    congrArg₂ (fun (s : S.obj.obj (op ((openImage W).obj V)))
      (t : T.carrier.obj (op ((openImage W).obj V))) => s • t) (constantOn_restrict hα W V a)
        (hres hV)
  refine existsUnique_eq_scalar_of_rightGenerated (S := (restrictSheafRing W S).obj)
    (T := T.restrictSheafOpen (id_comp_inclusion' W)) (restrictConstants α W) hβ ?_
    (isRightGeneratedBy_restrictOpen W hgen) (fun V hV hVne a b h => ?_) hU hirr hne φ
    fun x hx => ?_
  · exact ((restrictModules W S).obj ⟨T.carrier, hT⟩).isSheaf
  · exact hfaith _ (hVne.image W.inclusion') a b ((hsmul hV a).symm.trans (h.trans (hsmul hV b)))
  · obtain ⟨V, hV, a, hxV, ha⟩ := hloc x hx
    exact ⟨V, hV, a, hxV, (congrArg (φ.app V hV) (hres (hV.trans hU))).trans
      (ha.trans (hsmul (hV.trans hU) a).symm)⟩

end Restrict

end RelativeBimodule

namespace SixOperations

open SheafRightQuotient _root_.ClassicalLanglands.SixOperations.SheafRightQuotient RelativeBimodule

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The constants in the operators on a part of `X`. -/
def restrictedScalars (W : X.left.Opens) :
    k →+* (restrictSheafRing W (differentialOperatorSheaf X)).obj.obj (op ⊤) :=
  restrictConstants (constantOperator X) W

/-- The constants are central in the operators on a part. -/
theorem commute_constantOn_restrictedScalars (W : X.left.Opens)
    (V : Opens ((Opens.toTopCat X.left.toTopCat).obj W)) (a : k)
    (s : (restrictSheafRing W (differentialOperatorSheaf X)).obj.obj (op V)) :
    Commute (constantOn (restrictedScalars W) V a) s :=
  commute_constantOn_restrict (map_constantOperator (X := X)) (constantOperator_comm (X := X)) W V a
    s

namespace ImmersionChart

variable {f : X ⟶ Y} [IsImmersion f.left] {r d : ℕ} (c : ImmersionChart f r d)

omit [IsImmersion f.left] in
/-- The value on `1` of a constant multiple of the pullback of functions. -/
theorem algebraMap_smul_pullbackOperator_apply_one {W : X.left.Opens} {V : Y.left.Opens}
    (hW : W ≤ f.left ⁻¹ᵁ V) (a : k) :
    ((show (differentialOperatorSheaf X).obj.obj (op W) from
        algebraMap k (differentialOperatorsOn X W) a) •
      (show (rightBimodule f).carrier.obj (op W) from pullbackOperator f W)).1
        ⟨(V, W), le_rfl, hW⟩ (1 : Γ(Y.left, V)) = algebraMap k Γ(X.left, W) a := by
  refine (transferLeftAction_pullbackOperator_apply f hW
    (algebraMap k (differentialOperatorsOn X W) a) 1).trans ?_
  refine (congrArg _ (map_one (pullbackSections f hW))).trans ?_
  exact (Algebra.algebraMap_eq_smul_one (A := Γ(X.left, W)) a).symm

omit [IsImmersion f.left] in
/-- The constants act faithfully on the pullback of functions over non-empty opens. -/
theorem eq_of_algebraMap_smul_pullbackOperator_eq {W : X.left.Opens}
    (hne : (W : Set X.left).Nonempty) {a b : k}
    (h : (show (differentialOperatorSheaf X).obj.obj (op W) from
        algebraMap k (differentialOperatorsOn X W) a) •
        (show (rightBimodule f).carrier.obj (op W) from pullbackOperator f W) =
      (show (differentialOperatorSheaf X).obj.obj (op W) from
        algebraMap k (differentialOperatorsOn X W) b) •
        (show (rightBimodule f).carrier.obj (op W) from pullbackOperator f W)) : a = b := by
  have hW : W ≤ f.left ⁻¹ᵁ (⊤ : Y.left.Opens) := fun _ _ => trivial
  have : Nonempty W := hne.to_subtype
  have e := congrArg (fun φ : (functionSetting f).operators W =>
    φ.1 ⟨(⊤, W), le_rfl, hW⟩ (1 : Γ(Y.left, ⊤))) h
  exact (algebraMap k Γ(X.left, W)).injective
    ((algebraMap_smul_pullbackOperator_apply_one hW a).symm.trans
      (e.trans (algebraMap_smul_pullbackOperator_apply_one hW b)))

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]

/-- **An endomorphism commuting with the operators on both sides multiplies the pullback of
functions by a constant**, on an irreducible chart. -/
theorem exists_map_pullbackOperator_eq [IsAlgClosed k] {S : X.left.Opens} (hS : S = c.source)
    [IsDomain Γ(X.left, S)]
    (Φ : (rightBimodule f).carrier.obj (op S) →+ (rightBimodule f).carrier.obj (op S))
    (hl : ∀ (s : (differentialOperatorSheaf X).obj.obj (op S)) φ, Φ (s • φ) = s • Φ φ)
    (hr : ∀ b φ, Φ ((rightBimodule f).rightMul b φ) = (rightBimodule f).rightMul b (Φ φ)) :
    ∃ a : k, Φ (pullbackOperator f S) =
      (show (differentialOperatorSheaf X).obj.obj (op S) from
        algebraMap k (differentialOperatorsOn X S) a) •
      (show (rightBimodule f).carrier.obj (op S) from pullbackOperator f S) := by
  subst hS
  let p : OperatorIndex f.left.base c.source := ⟨(c.target, c.source), le_rfl, le_rfl⟩
  let F : (functionSetting f).operators c.source := Φ (pullbackOperator f c.source)
  let γ : Γ(X.left, c.source) := F.1 p (1 : Γ(Y.left, c.target))
  have hmove : ∀ (s : differentialOperatorsOn X c.source)
      (P : differentialOperatorsOn Y c.target), c.Translates le_rfl s
        (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) le_rfl P) →
      ∀ a : Γ(Y.left, c.target),
        F.1 p (P.1 ⟨c.target, le_rfl⟩ a) = s.1 ⟨c.source, le_rfl⟩ (F.1 p a) := fun s P h a => by
    have e := h.smul_eq
    rw [res_pullbackOperator] at e
    have e' := (hl s _).symm.trans ((congrArg Φ e).trans (hr _ _))
    refine (rightMul_toGerms_apply le_rfl P F a).symm.trans ?_
    exact (congrArg (fun φ : (functionSetting f).operators c.source => φ.1 p a) e').symm
  have hF : ∀ a, F.1 p a = preimageSections f c.target a * γ := fun a => by
    have h := hmove _ _ (c.translates_mulOn a) 1
    refine Eq.trans (congrArg (F.1 p) ?_) (h.trans ?_)
    · exact ((mul_one (restrictSections Y (le_refl c.target) a)).trans
        (restrictSections_self Y _ a)).symm
    · exact congrArg (· * γ) (restrictSections_self X _ _)
  have hder : ∀ i, c.sourceCoord.deriv i γ = 0 := fun i => by
    have h := hmove _ _ (c.translates_op i) 1
    exact (differentialFrameOn_op_apply X c.isAffineOpen_source c.sourceCoord i γ).symm.trans
      (h.symm.trans ((congrArg (F.1 p) ((differentialFrameOn_op_apply Y c.isAffineOpen_target
        (c.coord.reindex finSumFinEquiv) (Fin.castAdd d i) (1 : Γ(Y.left, c.target))).trans
          (Derivation.map_one_eq_zero _))).trans (map_zero (F.1 p))))
  obtain ⟨a, ha⟩ := c.sourceCoord.exists_algebraMap_eq_of_deriv_eq_zero hder
  refine ⟨a, functionSetting_ext_affine f c.isAffineOpen_target le_rfl
    (LinearMap.ext fun (b : Γ(Y.left, c.target)) => ?_)⟩
  refine (hF b).trans ?_
  refine Eq.trans ?_ (transferLeftAction_pullbackOperator_apply f le_rfl
    (algebraMap k (differentialOperatorsOn X c.source) a) b).symm
  change preimageSections f c.target b * γ = a • preimageSections f c.target b
  rw [← ha, mul_comm, ← Algebra.smul_def]

/-- An automorphism on an irreducible open of a chart in a part is constant near each point. -/
theorem exists_app_pullbackOperator_eq [IsAlgClosed k] (W : X.left.Opens)
    {U : Opens ((Opens.toTopCat X.left.toTopCat).obj W)} (hU : U ≤ traceOpen W c.source)
    (hirr : IsPreirreducible (U : Set ((Opens.toTopCat X.left.toTopCat).obj W)))
    (φ : IsoOn ((rightBimodule f).restrictSheafOpen (id_comp_inclusion' W))
      ((rightBimodule f).restrictSheafOpen (id_comp_inclusion' W)) U)
    {x : (Opens.toTopCat X.left.toTopCat).obj W} (hx : x ∈ U) :
    ∃ (V : Opens ((Opens.toTopCat X.left.toTopCat).obj W)) (hV : V ≤ U) (a : k), x ∈ V ∧
      φ.app V hV (pullbackOperator f ((openImage (X := X.left.toTopCat) W).obj V)) =
        (show (differentialOperatorSheaf X).obj.obj
            (op ((openImage (X := X.left.toTopCat) W).obj V)) from
          algebraMap k (differentialOperatorsOn X _) a) •
        (show (rightBimodule f).carrier.obj
            (op ((openImage (X := X.left.toTopCat) W).obj V)) from pullbackOperator f _) := by
  obtain ⟨g, hxg, -, hgU⟩ := c.exists_basicOpen_preimage_le (V := ⊤)
    (W := (openImage (X := X.left.toTopCat) W).obj U) (hU hx) ⟨x, hx, rfl⟩ trivial
  let S := f.left ⁻¹ᵁ Y.left.basicOpen g
  obtain ⟨hS, hSU⟩ := exists_trace_eq W (W := U) (W' := S) hgU
  have hirr' : IsPreirreducible
      (SetLike.coe ((openImage (X := X.left.toTopCat) W).obj (traceOpen W S))) := by
    rw [hS]
    exact (hirr.image W.inclusion' W.inclusion'.hom.continuous.continuousOn).open_subset
      S.isOpen hgU
  have := isDomain_sections_of_irreducible _ hirr' ⟨x.1, by rw [hS]; exact hxg⟩
  obtain ⟨a, ha⟩ := (c.basicOpen g).exists_map_pullbackOperator_eq hS
    (φ.app (traceOpen W S) hSU).toAddMonoidHom
    (fun s t => φ.app_smul hSU s t)
    (fun b t => φ.app_act hSU (W := traceOpen W S) (fun _ hy => hy) b t)
  exact ⟨traceOpen W S, hSU, a, hxg, ha⟩

/-- **The automorphisms of `D_{X→Y}` on non-empty irreducible opens of a chart in a part `W` are
the non-zero constants.** -/
theorem existsUnique_eq_scalar_restrict [IsAlgClosed k] (W : X.left.Opens)
    {U : Opens ((Opens.toTopCat X.left.toTopCat).obj W)} (hU : U ≤ traceOpen W c.source)
    (hirr : IsPreirreducible (U : Set ((Opens.toTopCat X.left.toTopCat).obj W)))
    (hne : (U : Set ((Opens.toTopCat X.left.toTopCat).obj W)).Nonempty)
    (φ : IsoOn ((rightBimodule f).restrictSheafOpen (id_comp_inclusion' W))
      ((rightBimodule f).restrictSheafOpen (id_comp_inclusion' W)) U) :
    ∃! a : kˣ, φ = IsoOn.scalar (S := (restrictSheafRing W (differentialOperatorSheaf X)).obj)
      (T' := (rightBimodule f).restrictSheafOpen (id_comp_inclusion' W)) (restrictedScalars W)
      (commute_constantOn_restrictedScalars W) a U := by
  exact existsUnique_eq_scalar_restrictOpen (T := rightBimodule f) (α := constantOperator X)
    map_constantOperator W _ (isSheaf_transferBimodule f) (pullbackOperator f) res_pullbackOperator
    c.isRightGeneratedBy_pullbackOperator
    (fun V hV a b h => eq_of_algebraMap_smul_pullbackOperator_eq hV h) hU hirr hne φ
    fun x hx => c.exists_app_pullbackOperator_eq W hU hirr φ hx

end ImmersionChart

end SixOperations

end SatakePackage.ClassicalLanglands

end
