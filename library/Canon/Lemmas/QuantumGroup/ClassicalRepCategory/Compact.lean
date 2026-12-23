/-
The representations of a connected reductive group form a locally finitely presentable category.
-/
import Canon.Lemmas.PrTensor.ModuleCompact
import Canon.Lemmas.QuantumGroup.ClassicalRepCategory.Colimits
import Canon.Lemmas.QuantumGroup.ClassicalWeights
import Mathlib.CategoryTheory.Presentable.StrongGenerator

/-!
# Compact objects of `Rep(G)`

A linear map from a finite-dimensional object to an object of a filtered diagram that becomes a
morphism in the colimit is one at a later stage, since the failure to be one lies in a
finite-dimensional subobject.  So the finite-dimensional objects are compact, and they generate.

* `isLocallyFinitelyPresentable`: `Rep(G)` is locally finitely presentable.
* `isFinitelyPresentable_iff_finite`: an object is compact exactly when it is finite-dimensional.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace QuantumGroup.ClassicalRep

open ReductiveDatum.envelopingAlgebra

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] [CharZero k]

section Restrict

variable (V : ClassicalRep G k) (P : Submodule k V.V) (hP : ∀ a, ∀ w ∈ P, V.ρ a w ∈ P)

/-- The action on a stable subspace. -/
def restrictRep : G.envelopingAlgebra k →ₐ[k] Module.End k P where
  toFun a := (V.ρ a).restrict (hP a)
  map_one' := LinearMap.ext fun v => Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun v => Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun v => Subtype.ext (by simp)
  map_add' a b := LinearMap.ext fun v => Subtype.ext (by simp)
  commutes' c := LinearMap.ext fun v => Subtype.ext (by simp)

/-- The subobject on a stable subspace. -/
def restrict : ClassicalRep G k where
  V := P
  ρ := V.restrictRep P hP
  locallyFinite v := by
    obtain ⟨N, hv, hN, hNρ⟩ := V.locallyFinite v
    exact ⟨N.comap P.subtype, hv,
      Module.Finite.of_injective (P.subtype.restrict fun _ h => h) fun a b h =>
        Subtype.ext (Subtype.ext (congrArg Subtype.val h :)), fun a w hw => hNρ a _ hw⟩
  iSup_weightSpace := by
    refine eq_top_iff.2 fun w _ => ?_
    have h : P ≤ (⨆ x, weightSpace G k (V.restrictRep P hP) x).map P.subtype :=
      (le_iSup_inf_weightSpace V.ρ V.iSup_weightSpace P fun μ => hP _).trans <|
        iSup_le fun x z hz => ⟨⟨z, hz.1⟩, Submodule.mem_iSup_of_mem x (mem_weightSpace.2 fun μ =>
          Subtype.ext (mem_weightSpace.1 hz.2 μ)), rfl⟩
    obtain ⟨z, hz, hzw⟩ := h w.2
    exact (Subtype.ext hzw : z = w) ▸ hz

/-- The inclusion of a subobject. -/
def restrictι : V.restrict P hP ⟶ V :=
  ⟨P.subtype, fun _ => rfl⟩

end Restrict

/-- A bijective morphism is an isomorphism. -/
theorem isIso_of_bijective {X Y : ClassicalRep G k} (f : X ⟶ Y) (hf : Function.Bijective f.1) :
    IsIso f :=
  (isoOfLinearEquiv (LinearEquiv.ofBijective f.1 hf) f.2).isIso_hom

/-- The kernel of a morphism is stable. -/
theorem ker_stable {X Y : ClassicalRep G k} (f : X ⟶ Y) (a) :
    ∀ v ∈ LinearMap.ker f.1, X.ρ a v ∈ LinearMap.ker f.1 := fun v hv => by
  rw [LinearMap.mem_ker] at hv ⊢
  rw [f.2.apply, hv, map_zero]

/-- A monomorphism is injective. -/
theorem injective_of_mono {X Y : ClassicalRep G k} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.1 := by
  have h : X.restrictι _ (ker_stable f) = 0 := by
    rw [← cancel_mono f, zero_comp]
    exact hom_ext (LinearMap.ext fun v => v.2)
  exact LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun v hv =>
    LinearMap.congr_fun (congrArg Subtype.val h) ⟨v, hv⟩)

/-- Every finite-dimensional subspace of an object lies in a finite-dimensional subobject. -/
theorem exists_finite_subobject_of_fg (X : ClassicalRep G k) (S : Submodule k X.V) (hS : S.FG) :
    ∃ N : Submodule k X.V, S ≤ N ∧ Module.Finite k N ∧ ∀ a, ∀ w ∈ N, X.ρ a w ∈ N := by
  refine Submodule.fg_induction (motive := fun S _ => ∃ N : Submodule k X.V, S ≤ N ∧
      Module.Finite k N ∧ ∀ a, ∀ w ∈ N, X.ρ a w ∈ N) (fun v => ?_) ?_ S hS
  · obtain ⟨N, hv, hN, hNρ⟩ := X.locallyFinite v
    exact ⟨N, (Submodule.span_singleton_le_iff_mem v N).2 hv, hN, hNρ⟩
  · rintro S T - - ⟨N, hSN, hN, hNρ⟩ ⟨M, hTM, hM, hMρ⟩
    refine ⟨N ⊔ M, sup_le_sup hSN hTM, inferInstance, fun a u hu => ?_⟩
    obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    exact Submodule.add_mem_sup (hNρ a n hn) (hMρ a m hm)

/-- A linear map from a finite-dimensional object to an object of a filtered diagram that is a
morphism in the colimit becomes a morphism at a later stage. -/
theorem exists_hom_of_linearMap {J : Type u} [SmallCategory J] [IsFiltered J]
    {K : J ⥤ ClassicalRep G k} {s : Cocone K} (hs : IsColimit (forget.mapCocone s))
    {X : ClassicalRep G k} [Module.Finite k X.V] (f : X ⟶ s.pt) {j : J}
    (φ : X.V →ₗ[k] (K.obj j).V) (hφ : ∀ v, (s.ι.app j).1 (φ v) = f.1 v) :
    ∃ (l : J) (a : j ⟶ l) (g : X ⟶ K.obj l), ∀ v, g.1 v = (K.map a).1 (φ v) := by
  obtain ⟨N, hφN, hN, hNρ⟩ := exists_finite_subobject_of_fg (K.obj j) (LinearMap.range φ)
    (Module.Finite.iff_fg.1 inferInstance)
  let D : Submodule k (K.obj j).V := N ⊓ LinearMap.ker (s.ι.app j).1
  have hD : IsFinitelyPresentable.{u} (ModuleCat.of k D) :=
    (PrTensorLemmas.isFinitelyPresentable_iff_finite (R := k) _).2
      (inferInstanceAs (Module.Finite k D))
  obtain ⟨l, a, b, hab⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hs
    (X := ModuleCat.of k D) (i := j) (j := j)
    (ModuleCat.ofHom D.subtype) 0 (ModuleCat.hom_ext (LinearMap.ext fun w =>
      (LinearMap.mem_ker.1 w.2.2).trans (map_zero (s.ι.app j).1).symm))
  have hD0 : ∀ w ∈ D, (K.map a).1 w = 0 := fun w hw =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hab.trans zero_comp)) ⟨w, hw⟩
  have hφ' : ∀ v, φ v ∈ N := fun v => hφN ⟨v, rfl⟩
  refine ⟨l, a, ⟨(K.map a).1 ∘ₗ φ, fun c => LinearMap.ext fun v => ?_⟩, fun v => rfl⟩
  have h := hD0 (φ (X.ρ c v) - (K.obj j).ρ c (φ v)) ⟨sub_mem (hφ' _) (hNρ c _ (hφ' v)), by
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hφ, f.2.apply, (s.ι.app j).2.apply, hφ]
    exact sub_self _⟩
  rw [map_sub, sub_eq_zero, (K.map a).2.apply] at h
  exact h

/-- **A finite-dimensional object is compact.** -/
theorem isFinitelyPresentable_of_finite (X : ClassicalRep G k) [Module.Finite k X.V] :
    IsFinitelyPresentable.{u} X := by
  have := preservesColimits_forget G k
  have hX : IsFinitelyPresentable.{u} (forget.obj X) :=
    (PrTensorLemmas.isFinitelyPresentable_iff_finite (R := k) _).2
      (inferInstanceAs (Module.Finite k X.V))
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {s} hs => ⟨Types.FilteredColimit.isColimitOf _ _
    (fun (f : X ⟶ s.pt) => ?_) fun i j (g : X ⟶ K.obj i) (g' : X ⟶ K.obj j) h => ?_⟩⟩⟩⟩
  · have hU := isColimitOfPreserves forget hs
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hU (forget.map f)
    have hp' (v) : (s.ι.app j).1 (p.hom v) = f.1 v :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hp) v
    obtain ⟨l, a, g, hg⟩ := exists_hom_of_linearMap hU f p.hom hp'
    refine ⟨l, g, hom_ext (LinearMap.ext fun v => ?_)⟩
    have h := LinearMap.congr_fun (congrArg Subtype.val (s.w a)) (p.hom v)
    exact (hp' v).symm.trans (h.symm.trans (congrArg (s.ι.app l).1 (hg v).symm))
  · have hU := isColimitOfPreserves forget hs
    obtain ⟨l, a, b, hab⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hU
      (forget.map g) (forget.map g') (congrArg forget.map h)
    exact ⟨l, a, b, forget.map_injective
      ((forget.map_comp _ _).trans (hab.trans (forget.map_comp _ _).symm))⟩

variable (G k) in
/-- There is a small family of finite-dimensional objects such that every finite-dimensional
object is isomorphic to one of them. -/
theorem exists_small_finite : ∃ P : ObjectProperty (ClassicalRep G k),
    ObjectProperty.Small.{u} P ∧ (∀ X, P X → Module.Finite k X.V) ∧
      ∀ X : ClassicalRep G k, Module.Finite k X.V → ∃ Y, P Y ∧ Nonempty (X ≅ Y) := by
  -- the action on a finite-dimensional object in coordinates
  let T : Type u := Σ n : ℕ, G.envelopingAlgebra k → Module.End k (Fin n → k)
  let R : T → ClassicalRep G k → Prop := fun t X =>
    ∃ e : X.V ≃ₗ[k] (Fin t.1 → k), ∀ a v, e (X.ρ a v) = t.2 a (e v)
  let F : {t : T // ∃ X, R t X} → ClassicalRep G k := fun t => t.2.choose
  refine ⟨ObjectProperty.ofObj F, inferInstance, ?_, fun X hX => ?_⟩
  · rintro _ ⟨t⟩
    obtain ⟨e, -⟩ := t.2.choose_spec
    exact Module.Finite.equiv e.symm
  · let e := (Module.finBasis k X.V).equivFun
    let t : T := ⟨_, fun a => e.conj (X.ρ a)⟩
    have h : ∀ a v, e (X.ρ a v) = t.2 a (e v) := fun a v => by simp [t, LinearEquiv.conj_apply]
    have ht : ∃ X, R t X := ⟨X, e, h⟩
    obtain ⟨e', h'⟩ := ht.choose_spec
    refine ⟨F ⟨t, ht⟩, ⟨_⟩, ⟨isoOfLinearEquiv (e.trans e'.symm) fun a =>
      LinearMap.ext fun v => e'.injective ?_⟩⟩
    refine (e'.apply_symm_apply _).trans ((h a v).trans (Eq.trans ?_ (h' a _).symm))
    exact congrArg _ (e'.apply_symm_apply _).symm

/-- Every vector of an object lies in the image of a morphism from a finite-dimensional one. -/
theorem exists_finite_hom (X : ClassicalRep G k) (v : X.V) :
    ∃ (Y : ClassicalRep G k) (f : Y ⟶ X), Module.Finite k Y.V ∧ v ∈ LinearMap.range f.1 := by
  obtain ⟨N, hv, hN, hNρ⟩ := X.locallyFinite v
  exact ⟨X.restrict N hNρ, X.restrictι N hNρ, hN, ⟨v, hv⟩, rfl⟩

variable (G k) in
/-- A small family of finite-dimensional objects is a strong generator. -/
theorem exists_isStrongGenerator : ∃ P : ObjectProperty (ClassicalRep G k),
    ObjectProperty.Small.{u} P ∧ (∀ X, P X → Module.Finite k X.V) ∧ P.IsStrongGenerator := by
  obtain ⟨P, hP, hfin, hiso⟩ := exists_small_finite G k
  have hcov : ∀ (X : ClassicalRep G k) (v : X.V), ∃ Y, P Y ∧ ∃ f : Y ⟶ X,
      v ∈ LinearMap.range f.1 := fun X v => by
    obtain ⟨Y, f, hY, w, hw⟩ := exists_finite_hom X v
    obtain ⟨Z, hZ, ⟨e⟩⟩ := hiso Y hY
    exact ⟨Z, hZ, e.inv ≫ f, e.hom.1 w, (congrArg f.1 (LinearMap.congr_fun
      (congrArg Subtype.val e.hom_inv_id) w)).trans hw⟩
  refine ⟨P, hP, hfin, ObjectProperty.isStrongGenerator_iff.2 ⟨fun X Y f g h => ?_,
    fun X Y i _ hi => isIso_of_bijective i ⟨injective_of_mono i, fun y => ?_⟩⟩⟩
  · refine hom_ext (LinearMap.ext fun v => ?_)
    obtain ⟨Z, hZ, p, w, rfl⟩ := hcov X v
    exact LinearMap.congr_fun (congrArg Subtype.val (h Z hZ p)) w
  · obtain ⟨Z, hZ, p, w, rfl⟩ := hcov Y y
    obtain ⟨r, hr⟩ := hi Z hZ p
    exact ⟨r.1 w, LinearMap.congr_fun (congrArg Subtype.val hr) w⟩

variable (G k) in
/-- **`Rep(G)` is a locally finitely presentable category.** -/
theorem isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{u} (ClassicalRep G k) := by
  have := hasColimits G k
  obtain ⟨P, hP, hfin, hgen⟩ := exists_isStrongGenerator G k
  exact (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2 ⟨P, hP, hgen,
    fun X hX => have := hfin X hX; isFinitelyPresentable_of_finite X⟩

/-- **An object is compact exactly when it is finite-dimensional.** -/
theorem isFinitelyPresentable_iff_finite (X : ClassicalRep G k) :
    IsFinitelyPresentable.{u} X ↔ Module.Finite k X.V := by
  refine ⟨fun h => ?_, fun _ => isFinitelyPresentable_of_finite X⟩
  have := hasColimits G k
  have := preservesColimits_forget G k
  obtain ⟨P, hP, hfin, hgen⟩ := exists_isStrongGenerator G k
  let Q : ObjectProperty (ClassicalRep G k) := fun X => Module.Finite k X.V
  have hQ : ∀ (J : Type u) [SmallCategory J] (_ : HasCardinalLT (Arrow J) Cardinal.aleph0.{u}),
      Q.IsClosedUnderColimitsOfShape J := fun J _ hJ => ⟨fun Y ⟨c⟩ => by
    have : Finite (Arrow J) := (hasCardinalLT_aleph0_iff _).1 hJ
    have : Finite J := Finite.of_injective (fun j => Arrow.mk (𝟙 j)) fun i j h =>
      congrArg Arrow.leftFunc.obj h
    have hU := isColimitOfPreserves forget c.isColimit
    have h : (⊤ : Submodule k (forget.mapCocone (Cocone.mk Y c.ι)).pt).FG := by
      rw [← iSup_range_leg hU]
      refine Submodule.fg_iSup _ fun j => ?_
      have : Module.Finite k (c.diag.obj j).V := c.prop_diag_obj j
      exact Module.Finite.iff_fg.1 (Module.Finite.range _)
    exact ⟨h⟩⟩
  have : Q.IsClosedUnderIsomorphisms := ⟨fun {X Y} e h =>
    have : Module.Finite k X.V := h
    Module.Finite.of_surjective e.hom.1
      (ConcreteCategory.bijective_of_isIso (forget.map e.hom)).2⟩
  have h1 := IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hgen
    (κ := Cardinal.aleph0.{u}) fun X hX => have := hfin X hX; isFinitelyPresentable_of_finite X
  exact P.colimitsCardinalClosure_le _ hQ hfin _ (h1 ▸ h)

end QuantumGroup.ClassicalRep

end
