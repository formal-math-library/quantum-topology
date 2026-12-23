import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleRestriction

/-!
# Extending maps of D-modules across a closed fibre

Let `W` be an open subset meeting every affine open in a quasi-compact set, let `M` have no
non-zero quotient vanishing on `W` and `N` no non-zero section vanishing on `W`. Then every map
`M|W ⟶ N|W` of quasi-coherent D-modules extends uniquely to `M ⟶ N`: the sheaf of pairs that lie
on the graph over `W` projects isomorphically to `M`. So two modules with both properties that are
isomorphic over `W` are isomorphic, by a unique isomorphism that restricts to the given one: this
is how the symmetry of convolution is carried to the central fibre of the family.

## Main results

* `LanglandsSatake.injective_res_of_forall_mono`: no submodule means no section off `W`.
* `LanglandsSatake.hom_ext_of_over`, `LanglandsSatake.existsUnique_hom_over_eq`: the extension.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace ClassicalLanglands

namespace SatakePackage.LanglandsSatake

section Graphs

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {K M N : C}

variable [Preadditive C] [HasBinaryBiproduct M N] {i : K ⟶ M ⊞ N} {φ : F.obj M ⟶ F.obj N}

/-- If a subobject of `M ⊞ N` whose image lies on a graph projects isomorphically to `M` and `F` is
faithful on maps to `N`, the map with that graph lifts uniquely. -/
theorem existsUnique_map_eq_of_isIso [IsIso (i ≫ biprod.fst)]
    (hN : ∀ {P : C} {f g : P ⟶ N}, F.map f = F.map g → f = g)
    (h : F.map (i ≫ biprod.fst) ≫ φ = F.map (i ≫ biprod.snd)) : ∃! f : M ⟶ N, F.map f = φ := by
  have hmap : F.map (inv (i ≫ biprod.fst) ≫ i ≫ biprod.snd) = φ := by
    rw [F.map_comp, F.map_inv, IsIso.inv_comp_eq]
    exact h.symm
  exact ⟨_, hmap, fun g hg => hN (hg.trans hmap.symm)⟩

variable [Preadditive D] [F.Additive]

/-- A map of the images has a graph. -/
theorem exists_graph_map (φ : F.obj M ⟶ F.obj N) :
    ∃ s : F.obj M ⟶ F.obj (M ⊞ N),
      s ≫ F.map biprod.fst = 𝟙 (F.obj M) ∧ s ≫ F.map biprod.snd = φ := by
  refine ⟨F.map biprod.inl + φ ≫ F.map biprod.inr, ?_, ?_⟩
  · simp only [Preadditive.add_comp, Category.assoc]
    rw [← F.map_comp, ← F.map_comp, biprod.inl_fst, biprod.inr_fst, F.map_id, F.map_zero,
      comp_zero, add_zero]
  · simp only [Preadditive.add_comp, Category.assoc]
    rw [← F.map_comp, ← F.map_comp, biprod.inl_snd, biprod.inr_snd, F.map_zero, F.map_id, zero_add]
    exact Category.comp_id φ

/-- A subobject of `M ⊞ N` whose image lies on a graph projects injectively to `M` if `F` is
faithful on maps to `N`. -/
theorem mono_comp_fst_of_map [Mono i]
    (hN : ∀ {P : C} {f g : P ⟶ N}, F.map f = F.map g → f = g)
    (h : F.map (i ≫ biprod.fst) ≫ φ = F.map (i ≫ biprod.snd)) : Mono (i ≫ biprod.fst) := by
  refine Preadditive.mono_of_cancel_zero _ fun {P} g hg => ?_
  have h2 : g ≫ i ≫ biprod.snd = 0 := hN (by
    rw [F.map_comp, ← h, ← Category.assoc, ← F.map_comp, hg, F.map_zero, zero_comp, F.map_zero])
  rw [← cancel_mono i, zero_comp]
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [zero_comp, Category.assoc]; exact hg
  · rw [zero_comp, Category.assoc]; exact h2

end Graphs

section Sheaves

variable {X : Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {W : X.Opens}
  {M N : SheafOfModules.{u} R}

/-- Two maps that agree over `W` into a module whose sections are determined on `W` are equal. -/
theorem hom_ext_of_over
    (hN : ∀ V : X.Opens, Function.Injective
      (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    {f g : M ⟶ N}
    (h : (SheafOfModules.overFunctor _ W).map f = (SheafOfModules.overFunctor _ W).map g) :
    f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  obtain ⟨V⟩ := U
  apply hN V
  have e₁ := PresheafOfModules.naturality_apply f.val (homOfLE (inf_le_left : V ⊓ W ≤ V)).op x
  have e₂ := PresheafOfModules.naturality_apply g.val (homOfLE (inf_le_left : V ⊓ W ≤ V)).op x
  have e₃ := congr(($h).val.app (op (Over.mk (homOfLE (inf_le_right : V ⊓ W ≤ W))))
    (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op x))
  exact (e₁.symm.trans e₃).trans e₂

/-- Inside `W` the sections of an extended range are the images of the map over `W`. -/
theorem exists_overApp_eq_extendRangeι (s : M.over W ⟶ N.over W) [Mono s] {V : X.Opens}
    (hV : V ≤ W) (z : (SheafOfModules.extendRange s).val.obj (op V)) :
    ∃ x : M.val.obj (op V),
      (SheafOfModules.extendRangeι s).val.app (op V) z = SheafOfModules.overApp s hV x := by
  obtain ⟨x, hx⟩ := z.2
  refine ⟨M.val.map (homOfLE (le_inf le_rfl hV)).op x, ?_⟩
  rw [← SheafOfModules.overApp_map s inf_le_right hV (le_inf le_rfl hV) x, hx]
  simp [← PresheafOfModules.map_comp_apply, ← op_comp]
  rfl

/-- The first projection undoes a map over `W` that is a section of it. -/
theorem fst_overApp {s : M.over W ⟶ (M ⊞ N).over W}
    (hs : s ≫ (SheafOfModules.overFunctor _ W).map biprod.fst = 𝟙 (M.over W))
    {V : X.Opens} (hV : V ≤ W) (x : M.val.obj (op V)) :
    (biprod.fst : M ⊞ N ⟶ M).val.app (op V) (SheafOfModules.overApp s hV x) = x :=
  congr(($hs).val.app (op (Over.mk (homOfLE hV))) x)

/-- On the extended range of the graph of `φ` the second projection is `φ` of the first. -/
theorem map_fst_comp {φ : M.over W ⟶ N.over W} {s : M.over W ⟶ (M ⊞ N).over W} [Mono s]
    (hfst : s ≫ (SheafOfModules.overFunctor _ W).map biprod.fst = 𝟙 (M.over W))
    (hsnd : s ≫ (SheafOfModules.overFunctor _ W).map biprod.snd = φ) :
    (SheafOfModules.overFunctor _ W).map (SheafOfModules.extendRangeι s ≫ biprod.fst) ≫ φ =
      (SheafOfModules.overFunctor _ W).map (SheafOfModules.extendRangeι s ≫ biprod.snd) := by
  ext ⟨T⟩ z
  have hT : T.left ≤ W := leOfHom T.hom
  obtain ⟨x, hx⟩ := exists_overApp_eq_extendRangeι s hT z
  change φ.val.app (op T) ((biprod.fst : M ⊞ N ⟶ M).val.app (op T.left)
      ((SheafOfModules.extendRangeι s).val.app (op T.left) z)) =
    (biprod.snd : M ⊞ N ⟶ N).val.app (op T.left)
      ((SheafOfModules.extendRangeι s).val.app (op T.left) z)
  rw [hx, fst_overApp hfst hT]
  exact (congr(($hsnd).val.app (op T) x)).symm

/-- A map over `W` has a graph there. -/
theorem exists_graph_over (φ : M.over W ⟶ N.over W) :
    ∃ s : M.over W ⟶ (M ⊞ N).over W,
      s ≫ (SheafOfModules.overFunctor _ W).map biprod.fst = 𝟙 (M.over W) ∧
        s ≫ (SheafOfModules.overFunctor _ W).map biprod.snd = φ :=
  exists_graph_map (SheafOfModules.overFunctor R W) φ

/-- The extended range of a graph projects injectively to the first factor. -/
theorem mono_extendRangeι_comp_fst
    (hN : ∀ V : X.Opens, Function.Injective
      (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    {φ : M.over W ⟶ N.over W} {s : M.over W ⟶ (M ⊞ N).over W} [Mono s]
    (hfst : s ≫ (SheafOfModules.overFunctor _ W).map biprod.fst = 𝟙 (M.over W))
    (hsnd : s ≫ (SheafOfModules.overFunctor _ W).map biprod.snd = φ) :
    Mono (SheafOfModules.extendRangeι s ≫ biprod.fst) :=
  mono_comp_fst_of_map (SheafOfModules.overFunctor R W) (hom_ext_of_over hN)
    (map_fst_comp hfst hsnd)

/-- Over `W` every section of the first factor is a projection from the extended range of a
graph. -/
theorem over_map_cokernel_π_eq_zero {s : M.over W ⟶ (M ⊞ N).over W} [Mono s]
    (hfst : s ≫ (SheafOfModules.overFunctor _ W).map biprod.fst = 𝟙 (M.over W)) :
    (SheafOfModules.overFunctor R W).map
      (cokernel.π (SheafOfModules.extendRangeι s ≫ biprod.fst)) = 0 := by
  ext ⟨T⟩ x
  have hT : T.left ≤ W := leOfHom T.hom
  have hx : SheafOfModules.overApp s hT x ∈
      (SheafOfModules.extendRangeSubmodule s).obj (op T.left) :=
    ⟨M.val.map (homOfLE inf_le_left).op x,
      (SheafOfModules.overApp_map s hT inf_le_right inf_le_left x).symm⟩
  have hc := congr(($(cokernel.condition (SheafOfModules.extendRangeι s ≫ biprod.fst))).val.app
    (op T.left) (⟨_, hx⟩ : (SheafOfModules.extendRangeSubmodule s).obj (op T.left)))
  change (cokernel.π (SheafOfModules.extendRangeι s ≫ biprod.fst)).val.app (op T.left) x = 0
  refine (congrArg _ (fst_overApp hfst hT x).symm).trans ?_
  exact hc

/-- The extended range of a graph projects onto the first factor over `W`. -/
theorem isZero_over_cokernel {s : M.over W ⟶ (M ⊞ N).over W} [Mono s]
    (hfst : s ≫ (SheafOfModules.overFunctor _ W).map biprod.fst = 𝟙 (M.over W)) :
    IsZero ((cokernel (SheafOfModules.extendRangeι s ≫ biprod.fst)).over W) :=
  have := Functor.preservesEpimorphisms_of_adjunction
    (SheafOfModules.overPushforwardOverAdj.{u} (R := R) W)
  IsZero.of_epi_eq_zero _ (over_map_cokernel_π_eq_zero hfst)

/-- If the extended range of the graph of `φ` is `M`, then `φ` extends uniquely. -/
theorem existsUnique_hom_over_eq_of_isIso
    (hN : ∀ V : X.Opens, Function.Injective
      (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    {φ : M.over W ⟶ N.over W} {s : M.over W ⟶ (M ⊞ N).over W} [Mono s]
    (hfst : s ≫ (SheafOfModules.overFunctor _ W).map biprod.fst = 𝟙 (M.over W))
    (hsnd : s ≫ (SheafOfModules.overFunctor _ W).map biprod.snd = φ)
    [IsIso (SheafOfModules.extendRangeι s ≫ biprod.fst)] :
    ∃! f : M ⟶ N, (SheafOfModules.overFunctor _ W).map f = φ :=
  existsUnique_map_eq_of_isIso (SheafOfModules.overFunctor R W) (hom_ext_of_over hN)
    (map_fst_comp hfst hsnd)

end Sheaves

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

variable (hW : ∀ U : X.left.Opens, IsAffineOpen U → IsCompact ((U ⊓ W : X.left.Opens) : Set X.left))

include hW

/-- A quasi-coherent module without non-zero submodules vanishing on `W` has no non-zero section
vanishing on `W`. -/
theorem injective_res_of_forall_mono (hN : isQuasicoherentDModule X N)
    (h : ∀ (K : SheafOfModules.{u} (differentialOperatorSheaf X)) (i : K ⟶ N), Mono i →
      isQuasicoherentDModule X K → IsZero (K.over W) → IsZero K) (V : X.left.Opens) :
    Function.Injective (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) := by
  obtain ⟨O, hO, hOq⟩ : ∃ O : SheafOfModules.{u} (differentialOperatorSheaf X),
      IsZero O ∧ isQuasicoherentDModule X O := 
    (isQuasicoherentDModule X).exists_prop_of_containsZero
  have hOW : IsZero (O.over W) := (SheafOfModules.isZero_over_iff O).2 fun U _ =>
    subsingleton_of_forall_eq 0 fun x =>
      congr(($((IsZero.iff_id_eq_zero O).1 hO)).val.app (op U) x)
  let s : O.over W ⟶ N.over W := 0
  have : Mono s := ⟨fun g g' _ => hOW.eq_of_tgt g g'⟩
  have hmem : ∀ {U : X.left.Opens} (a : N.val.obj (op U)),
      a ∈ (SheafOfModules.extendRangeSubmodule s).obj (op U) →
        N.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op a = 0 := fun a ⟨x, hx⟩ => by
    rw [← hx, show x = 0 from ((SheafOfModules.isZero_over_iff O).1 hOW _ inf_le_right).elim _ _,
      SheafOfModules.overApp_zero]
    rfl
  have hK : IsZero (SheafOfModules.extendRange s) :=
    h _ (SheafOfModules.extendRangeι s) inferInstance
      (isQuasicoherentDModule_extendRange hW s hOq hN) ((SheafOfModules.isZero_over_iff _).2
        fun U hU => subsingleton_of_forall_eq 0 fun a => Subtype.ext (by
          have h1 : N.val.map (homOfLE (le_inf le_rfl hU : U ≤ U ⊓ W)).op
              (N.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op a.1) = a.1 :=
            ((PresheafOfModules.map_comp_apply N.val (homOfLE (inf_le_left : U ⊓ W ≤ U)).op
              (homOfLE (le_inf le_rfl hU : U ≤ U ⊓ W)).op a.1).symm.trans
              (congrArg (fun f => N.val.map f a.1) (Subsingleton.elim _ (𝟙 _)))).trans
                (ConcreteCategory.congr_hom (N.val.map_id _) a.1)
          refine h1.symm.trans ((congrArg _ (hmem a.1 a.2)).trans ?_)
          exact map_zero (N.val.map (homOfLE (le_inf le_rfl hU : U ≤ U ⊓ W)).op).hom))
  rw [injective_iff_map_eq_zero]
  intro a ha
  have ha' : a ∈ (SheafOfModules.extendRangeSubmodule s).obj (op V) :=
    ⟨0, (SheafOfModules.overApp_zero s _).trans ha.symm⟩
  exact congrArg Subtype.val (congr(($((IsZero.iff_id_eq_zero _).1 hK)).val.app (op V)
    (⟨a, ha'⟩ : (SheafOfModules.extendRangeSubmodule s).obj (op V))))

/-- **Maps extend across the complement of `W`.** -/
theorem existsUnique_hom_over_eq (hMq : isQuasicoherentDModule X M)
    (hNq : isQuasicoherentDModule X N)
    (hN : ∀ V : X.left.Opens, Function.Injective
      (N.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (hM : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule X Q → IsZero (Q.over W) → IsZero Q)
    (φ : M.over W ⟶ N.over W) :
    ∃! f : M ⟶ N, (SheafOfModules.overFunctor _ W).map f = φ := by
  obtain ⟨s, hfst, hsnd⟩ := exists_graph_over φ
  have : Mono s := mono_of_mono_fac hfst
  have : PreservesBinaryBiproduct (⟨M, hMq⟩ : DModule X) (⟨N, hNq⟩ : DModule X)
      (isQuasicoherentDModule X).ι :=
    preservesBinaryBiproduct_of_preservesBinaryProduct _
  have hsq : isQuasicoherentDModule X (SheafOfModules.extendRange s) :=
    isQuasicoherentDModule_extendRange hW s hMq
      ((isQuasicoherentDModule X).prop_of_iso
        ((isQuasicoherentDModule X).ι.mapBiprod (⟨M, hMq⟩ : DModule X) (⟨N, hNq⟩ : DModule X))
        (biprod (⟨M, hMq⟩ : DModule X) (⟨N, hNq⟩ : DModule X)).property)
  let p : SheafOfModules.extendRange s ⟶ M := SheafOfModules.extendRangeι s ≫ biprod.fst
  have : Mono p := mono_extendRangeι_comp_fst hN hfst hsnd
  have : Epi p := by
    refine Abelian.epi_of_cokernel_π_eq_zero p ((hM _ (cokernel.π p) inferInstance
      (isQuasicoherentDModule_cokernel p hsq hMq) ?_).eq_of_tgt _ _)
    exact isZero_over_cokernel hfst
  have : IsIso (SheafOfModules.extendRangeι s ≫ biprod.fst) := isIso_of_mono_of_epi p
  exact existsUnique_hom_over_eq_of_isIso hN hfst hsnd

end SatakePackage.LanglandsSatake

end
