import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.Sections
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Basic
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.LocallyConstant
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.OneStratum
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Constant sheaves on connected schemes are irreducible

On a connected scheme a locally constant étale sheaf is zero or has sections near every point. A
subsheaf of the constant sheaf of a field and the quotient by it have no point near which both have
sections, so one of the two is zero.

## Main results

* `RefinedNotions.StratifiedComplexes.isZero_or_nonzeroSet_eq_univ`
* `RefinedNotions.StratifiedComplexes.simple_constField`: the constant sheaf of a field is irreducible
  among the locally constant sheaves.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme
open ComplementaryLemmas (mem_smallEtaleTopology_iff)

noncomputable section

namespace RefinedNotions.StratifiedComplexes

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}

/-- Sections that agree near every point are equal. -/
theorem section_ext {U : X.Etale} {a b : F.obj.obj (op U)}
    (h : ∀ x : U.left, ∃ (V : X.Etale) (f : V ⟶ U), F.obj.map f.op a = F.obj.map f.op b ∧
      ∃ v, f.left v = x) : a = b :=
  (((isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose X.smallEtaleTopology
    (forget (ModuleCat.{u} R))).obj F).property).isSeparated _
      ((mem_smallEtaleTopology_iff (Presheaf.equalizerSieve a b)).2 h)).ext fun _ _ hf => hf

/-- The points near which a sheaf vanishes. -/
def zeroSet (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) : Set X :=
  {x | ∃ (V : X.Etale) (v : V.left), V.hom v = x ∧
    ∀ (W : X.Etale) (_ : W ⟶ V), Subsingleton (F.obj.obj (op W))}

/-- The points near which a sheaf has sections. -/
def nonzeroSet (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) : Set X :=
  {x | ∃ (V : X.Etale) (v : V.left), V.hom v = x ∧
    ∀ (W : X.Etale) (_ : W ⟶ V), Nonempty W.left → Nontrivial (F.obj.obj (op W))}

theorem isOpen_zeroSet : IsOpen (zeroSet F) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨V, v, rfl, h⟩
  exact ⟨Set.range V.hom, Set.range_subset_iff.2 fun w => ⟨V, w, rfl, h⟩,
    V.hom.isOpenMap.isOpen_range, v, rfl⟩

theorem isOpen_nonzeroSet : IsOpen (nonzeroSet F) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨V, v, rfl, h⟩
  exact ⟨Set.range V.hom, Set.range_subset_iff.2 fun w => ⟨V, w, rfl, h⟩,
    V.hom.isOpenMap.isOpen_range, v, rfl⟩

/-- Two étale neighbourhoods have a common one. -/
theorem exists_common {V V' : X.Etale} {v : V.left} {v' : V'.left} (h : V.hom v = V'.hom v') :
    ∃ (W : X.Etale) (f : W ⟶ V) (f' : W ⟶ V') (w : W.left), f.left w = v ∧ f'.left w = v' := by
  obtain ⟨w, h₁, h₂⟩ := Scheme.Pullback.exists_preimage_pullback v v' h
  exact ⟨Etale.mk (pullback.fst V.hom V'.hom ≫ V.hom),
    MorphismProperty.Over.homMk (pullback.fst V.hom V'.hom) rfl,
    MorphismProperty.Over.homMk (pullback.snd V.hom V'.hom) pullback.condition.symm, w, h₁, h₂⟩

theorem disjoint_zeroSet_nonzeroSet : Disjoint (zeroSet F) (nonzeroSet F) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨V, v, rfl, h⟩ ⟨V', v', hv, h'⟩
  obtain ⟨W, f, f', w, -⟩ := exists_common hv.symm
  exact not_subsingleton_iff_nontrivial.2 (h' W f' ⟨w⟩) (h W f)

/-- A locally constant sheaf vanishes near a point or has sections near it. -/
theorem zeroSet_union_nonzeroSet (h : F.IsLocallyConstantFinite) :
    zeroSet F ∪ nonzeroSet F = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨S, hS, hc⟩ := h (Etale.mk (𝟙 X))
  obtain ⟨V, f, hf, v, hv⟩ := (mem_smallEtaleTopology_iff S).1 hS x
  obtain ⟨M, hM, ⟨e⟩⟩ := hc f hf
  have hx : V.hom v = x := by
    rw [← hv, ← MorphismProperty.Over.w f]
    rfl
  have e' (W : X.Etale) (g : W ⟶ V) : F.obj.obj (op W) ≅
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M).obj.obj (op W) :=
    ((sheafToPresheaf _ _).mapIso e).app (op (Over.mk g))
  rcases subsingleton_or_nontrivial M with h0 | h0
  · exact .inl ⟨V, v, hx, fun W g => ModuleCat.subsingleton_of_isZero <| .of_iso
      (((sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op W)).map_isZero
        ((constantSheaf _ _).map_isZero (ModuleCat.isZero_of_subsingleton M))) (e' W g)⟩
  · refine .inr ⟨V, v, hx, fun W g _ => ?_⟩
    obtain ⟨i, r, hi⟩ := ComplementaryLemmas.AdicSheaves.exists_retract_constantSheaf_of_nonempty W M
    have : Mono i := mono_of_mono_fac hi
    exact ((e' W g).symm.toLinearEquiv.injective.comp
      ((ModuleCat.mono_iff_injective i).1 this)).nontrivial

/-- A sheaf that vanishes near every point is zero. -/
theorem isZero_of_zeroSet_eq_univ (h : zeroSet F = Set.univ) : IsZero F := by
  have (U : X.Etale) : Subsingleton (F.obj.obj (op U)) := ⟨fun a b => section_ext fun x => by
    obtain ⟨V, v, hv, h'⟩ := h.ge (Set.mem_univ (U.hom x))
    obtain ⟨W, f, f', w, hw, -⟩ := exists_common hv.symm
    have := h' W f'
    exact ⟨W, f, Subsingleton.elim _ _, w, hw⟩⟩
  exact (IsZero.iff_id_eq_zero F).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => (this U.unop).elim _ _))))

variable {k : Type u} [Field k]

/-- The constant sheaf of a field. -/
abbrev constField (k : Type u) [Field k] (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} k) :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{u} k)).obj (.of k k)

/-- The constant sections. -/
abbrev constSection (U : X.Etale) : k →ₗ[k] (constField k X).obj.obj (op U) :=
  ((toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (ModuleCat.of k k))).app (op U)).hom

/-- Sections of the constant sheaf are locally constant. -/
theorem exists_constSection {U : X.Etale} (t : (constField k X).obj.obj (op U)) (x : U.left) :
    ∃ (V : X.Etale) (f : V ⟶ U), (∃ v, f.left v = x) ∧
      ∃ c : k, constSection V c = (constField k X).obj.map f.op t := by
  obtain ⟨V, f, ⟨c, hc⟩, hv⟩ :=
    (mem_smallEtaleTopology_iff _).1 (Presheaf.imageSieve_mem X.smallEtaleTopology
      (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj (ModuleCat.of k k))) t) x
  exact ⟨V, f, hv, c, hc⟩

/-- Constant sections restrict to constant sections. -/
theorem map_constSection {U V : X.Etale} (f : V ⟶ U) (c : k) :
    (constField k X).obj.map f.op (constSection U c) = constSection V c :=
  (ConcreteCategory.congr_hom ((toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (ModuleCat.of k k))).naturality f.op) c).symm

/-- A subsheaf of the constant sheaf of a field and the quotient by it have no common support. -/
theorem disjoint_nonzeroSet {Y Z : Sheaf X.smallEtaleTopology (ModuleCat.{u} k)}
    (f : Y ⟶ constField k X) [Mono f] (g : constField k X ⟶ Z) [Epi g] (w : f ≫ g = 0) :
    Disjoint (nonzeroSet Y) (nonzeroSet Z) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨V, v, rfl, h⟩ ⟨V', v', hv, h'⟩
  obtain ⟨W, p, p', z, -⟩ := exists_common hv.symm
  have := h W p ⟨z⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : Y.obj.obj (op W))
  let t := f.hom.app (op W) y
  have ht : t ≠ 0 := fun h0 => hy ((ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (Mono (f.hom.app (op W)))) (h0.trans (map_zero _).symm))
  obtain ⟨U, q, ⟨u⟩, c, hc, hc0⟩ : ∃ (U : X.Etale) (q : U ⟶ W) (_ : Nonempty U.left) (c : k),
      constSection U c = (constField k X).obj.map q.op t ∧ c ≠ 0 := by
    by_contra! H
    refine ht (section_ext fun x => ?_)
    obtain ⟨U, q, ⟨u, hu⟩, c, hc⟩ := exists_constSection t x
    refine ⟨U, q, ?_, u, hu⟩
    rw [← hc, H U q ⟨u⟩ c hc, map_zero, map_zero]
  refine not_subsingleton_iff_nontrivial.2 (h' U (q ≫ p') ⟨u⟩) ((subsingleton_iff_forall_eq 0).2
    fun b => section_ext fun x => ?_)
  have hg := (Sheaf.isLocallySurjective_iff_epi' _ g).2 inferInstance
  obtain ⟨U₁, q₁, ⟨a, ha⟩, x₁, hx₁⟩ :=
    (mem_smallEtaleTopology_iff _).1 (Presheaf.imageSieve_mem X.smallEtaleTopology g.hom b) x
  obtain ⟨U₂, q₂, ⟨x₂, hx₂⟩, d, hd⟩ := exists_constSection a x₁
  refine ⟨U₂, q₂ ≫ q₁, ?_, x₂, (congrArg q₁.left hx₂).trans hx₁⟩
  have h₁ : Z.obj.map (q₂ ≫ q₁).op b = g.hom.app (op U₂) (constSection U₂ d) := by
    rw [hd, op_comp, Functor.map_comp, ModuleCat.comp_apply, ← ha]
    exact (ConcreteCategory.congr_hom (g.hom.naturality q₂.op) a).symm
  have h₂ : g.hom.app (op U₂) (constSection U₂ c) = 0 := by
    rw [← map_constSection (q₂ ≫ q₁) c, hc]
    have h₃ : g.hom.app (op W) t = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op W)) w) y
    refine (ConcreteCategory.congr_hom (g.hom.naturality (q₂ ≫ q₁).op) _).trans ?_
    refine (congrArg (Z.obj.map (q₂ ≫ q₁).op)
      (ConcreteCategory.congr_hom (g.hom.naturality q.op) t)).trans ?_
    exact (congrArg (fun z => Z.obj.map (q₂ ≫ q₁).op (Z.obj.map q.op z)) h₃).trans (by simp)
  rw [h₁, map_zero, ← div_mul_cancel₀ d hc0, ← smul_eq_mul, map_smul, map_smul, h₂, smul_zero]

theorem isLocallyConstantFinite_constField : (constField k X).IsLocallyConstantFinite :=
  ComplementaryLemmas.AdicSheaves.isLocallyConstantFinite_constantSheaf (R := k) X (.of k k)

theorem not_isZero_constField [Nonempty X] : ¬ IsZero (constField k X) := fun h => by
  have : Nonempty (Etale.mk (𝟙 X)).left := ‹_›
  obtain ⟨i, r, hi⟩ := ComplementaryLemmas.AdicSheaves.exists_retract_constantSheaf_of_nonempty
    (Etale.mk (𝟙 X)) (ModuleCat.of k k)
  have h0 : IsZero ((constField k X).obj.obj (op (Etale.mk (𝟙 X)))) :=
    ((sheafSections X.smallEtaleTopology (ModuleCat.{u} k)).obj (op (Etale.mk (𝟙 X)))).map_isZero h
  exact one_ne_zero (ConcreteCategory.congr_hom
    (hi.symm.trans (by rw [h0.eq_of_tgt i 0, zero_comp])) (1 : k))

/-- On a connected scheme a locally constant sheaf is zero or has sections near every point. -/
theorem isZero_or_nonzeroSet_eq_univ [PreconnectedSpace X] (h : F.IsLocallyConstantFinite) :
    IsZero F ∨ nonzeroSet F = Set.univ := by
  have hc : (zeroSet F)ᶜ = nonzeroSet F := IsCompl.compl_eq
    ⟨disjoint_zeroSet_nonzeroSet, codisjoint_iff.2 (zeroSet_union_nonzeroSet h)⟩
  have : IsClopen (zeroSet F) := ⟨isOpen_compl_iff.1 (hc ▸ isOpen_nonzeroSet), isOpen_zeroSet⟩
  rcases isClopen_iff.1 this with h | h
  · exact .inr (by rw [← hc, h, Set.compl_empty])
  · exact .inl (isZero_of_zeroSet_eq_univ h)

/-- On a connected scheme the constant sheaf of a field is irreducible. -/
theorem simple_constField [ConnectedSpace X] : Simple (C := ObjectProperty.FullSubcategory
    fun G : Sheaf X.smallEtaleTopology (ModuleCat.{u} k) => G.IsLocallyConstantFinite)
      ⟨constField k X, isLocallyConstantFinite_constField⟩ where
  mono_isIso_iff_nonzero {Y} f _ := by
    have hf : Mono f.hom := Preadditive.mono_of_kernel_zero <| by
      have := isLocallyConstantFinite_kernel f.hom Y.property isLocallyConstantFinite_constField
      let K : ObjectProperty.FullSubcategory fun G : Sheaf X.smallEtaleTopology (ModuleCat.{u} k) =>
        G.IsLocallyConstantFinite := ⟨_, this⟩
      let i : K ⟶ Y := ObjectProperty.homMk (kernel.ι f.hom)
      have : i ≫ f = 0 ≫ f :=
        ObjectProperty.hom_ext _ ((kernel.condition f.hom).trans zero_comp.symm)
      exact congrArg (·.hom) ((cancel_mono f).1 this)
    have h0 : IsIso f → f ≠ 0 := fun h h' => not_isZero_constField (k := k) (X := X) <| by
      have := (ObjectProperty.isIso_hom_iff _).2 h
      exact (IsZero.iff_id_eq_zero _).2 ((IsIso.inv_hom_id f.hom).symm.trans
        ((congrArg (inv f.hom ≫ ·) (congrArg (·.hom) h')).trans comp_zero))
    rcases isZero_or_nonzeroSet_eq_univ (isLocallyConstantFinite_cokernel f.hom Y.property
      isLocallyConstantFinite_constField) with h | h
    · have : Epi f.hom := Preadditive.epi_of_isZero_cokernel _ h
      have : IsIso f.hom := isIso_of_mono_of_epi _
      have : IsIso f := (ObjectProperty.isIso_hom_iff _).1 this
      exact ⟨h0, fun _ => this⟩
    · have hY : IsZero Y.obj := (isZero_or_nonzeroSet_eq_univ Y.property).resolve_right fun hY => by
        have := disjoint_nonzeroSet f.hom (cokernel.π f.hom) (cokernel.condition _)
        rw [h, hY, Set.univ_disjoint] at this
        exact Set.univ_nonempty.ne_empty this
      exact ⟨h0, fun hn => (hn (ObjectProperty.hom_ext _ (hY.eq_of_src _ _))).elim⟩

end RefinedNotions.StratifiedComplexes
