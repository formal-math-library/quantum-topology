import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Adjoints of compact-preserving functors between ind-completions of finite semisimple categories

A linear functor between ind-completions of finite semisimple categories that is cocontinuous and
preserves compact objects has a left and a right adjoint, and both are again linear, cocontinuous
and compact-preserving.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21; Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Proposition 3.4.1.
-/

universe w v u u'

namespace Canon

open CategoryTheory Limits Opposite

namespace IsIndFiniteSemisimple

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [IsIndFiniteSemisimple k M] {N : Type u'} [Category.{v} N] [Abelian N] [Linear k N]
  (F : M ⥤ N) [F.Additive]

include k

/-- A finite family of representatives of the simple objects. -/
theorem exists_finite_simple_family : ∃ (m : ℕ) (r : Fin m → M), (∀ s, Simple (r s)) ∧
    ∀ S : M, Simple S → ∃ s, Nonempty (r s ≅ S) := by
  have := finite_simpleClass (k := k) (M := M)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleClass M)
  refine ⟨m, fun s ↦ (e.symm s).rep, fun s ↦ inferInstance, fun S hS ↦ ⟨e (SimpleClass.mk S), ?_⟩⟩
  simpa using nonempty_iso_rep S

omit [Linear k N] in
/-- A cocontinuous additive functor out of the ind-completion of a finite semisimple category has
a right adjoint. -/
theorem isLeftAdjoint [PreservesColimitsOfSize.{v, v} F] : F.IsLeftAdjoint := by
  refine isLeftAdjoint_iff_hasTerminal_costructuredArrow.2 fun n ↦ ?_
  have := hasCoproducts (k := k) (M := M)
  obtain ⟨m, r, hr, hrep⟩ := exists_finite_simple_family k (M := M)
  let f : (Σ s : Fin m, (F.obj (r s) ⟶ n)) → M := fun a ↦ r a.1
  let hFR := isColimitCofanMkObjOfIsColimit F f _ (coproductIsCoproduct f)
  let ev : F.obj (∐ f) ⟶ n := Cofan.IsColimit.desc hFR fun a ↦ a.2
  have hev : ∀ a, F.map (Sigma.ι f a) ≫ ev = a.2 := fun a ↦ Cofan.IsColimit.fac hFR _ a
  let g : (Σ s : Fin m, {g : r s ⟶ ∐ f // F.map g ≫ ev = 0}) → M := fun a ↦ r a.1
  let φ : ∐ g ⟶ ∐ f := Sigma.desc fun a ↦ a.2.1
  have hφ : F.map φ ≫ ev = 0 := by
    let hFG := isColimitCofanMkObjOfIsColimit F g _ (coproductIsCoproduct g)
    refine Cofan.IsColimit.hom_ext hFG _ _ fun a ↦ ?_
    change F.map (Sigma.ι g a) ≫ F.map φ ≫ ev = F.map (Sigma.ι g a) ≫ 0
    rw [← F.map_comp_assoc, comp_zero]
    simpa [φ] using a.2.2
  let π := cokernel.π φ
  have hP := projective k (cokernel φ)
  have hI := projective k (Abelian.image φ)
  let σ : cokernel φ ⟶ ∐ f := Projective.factorThru (𝟙 _) π
  have hσ : σ ≫ π = 𝟙 _ := Projective.factorThru_comp _ _
  have hkill : ∀ {Z : M} (z : Z ⟶ ∐ f), z ≫ π = 0 → F.map z ≫ ev = 0 := fun {Z} z hz ↦ by
    have := projective k Z
    have h : Projective.factorThru (kernel.lift π z hz) (Abelian.factorThruImage φ) ≫ φ = z := by
      conv_lhs => arg 2; rw [← Abelian.image.fac φ]
      rw [Projective.factorThru_comp_assoc]
      exact kernel.lift_ι π z hz
    rw [← h, F.map_comp, Category.assoc, hφ, comp_zero]
  have hπ : F.map π ≫ F.map σ ≫ ev = ev := by
    have := hkill (𝟙 _ - π ≫ σ) (by simp [hσ])
    rw [F.map_sub, Preadditive.sub_comp, sub_eq_zero, F.map_id, Category.id_comp, F.map_comp,
      Category.assoc] at this
    exact this.symm
  let T : CostructuredArrow F n := CostructuredArrow.mk (F.map σ ≫ ev)
  have hex : ∀ {X : M} (h : F.obj X ⟶ n), ∃ x : X ⟶ cokernel φ, F.map x ≫ F.map σ ≫ ev = h := by
    intro X h
    obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
    choose s e using fun i ↦ hrep _ (hS i)
    let x : c.pt ⟶ ∐ f := Cofan.IsColimit.desc hc fun i ↦
      (e i).some.inv ≫ Sigma.ι f ⟨s i, F.map ((e i).some.hom ≫ c.inj i ≫ a.hom) ≫ h⟩
    refine ⟨a.inv ≫ x ≫ π, ?_⟩
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hπ,
      ← cancel_epi (F.map a.hom), ← F.map_comp_assoc, a.hom_inv_id, F.map_id, Category.id_comp]
    refine Cofan.IsColimit.hom_ext (Cofan.isColimitMapCoconeEquiv F _ c
      (isColimitOfPreserves F hc)) _ _ fun i ↦ ?_
    change F.map (c.inj i) ≫ _ = F.map (c.inj i) ≫ _
    rw [← F.map_comp_assoc, Cofan.IsColimit.fac, F.map_comp_assoc, hev]
    simp
  have huniq : ∀ {X : M} (x : X ⟶ cokernel φ), F.map x ≫ F.map σ ≫ ev = 0 → x = 0 := by
    intro X x hx
    obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
    rw [← cancel_epi a.hom, comp_zero]
    refine Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_
    obtain ⟨s, ⟨e⟩⟩ := hrep _ (hS i)
    rw [comp_zero, ← cancel_epi e.hom, comp_zero]
    let y : r s ⟶ ∐ f := (e.hom ≫ c.inj i ≫ a.hom ≫ x) ≫ σ
    have hy : F.map y ≫ ev = 0 := by simp [y, hx]
    have : y ≫ π = 0 := by
      have hg : Sigma.ι g ⟨s, y, hy⟩ ≫ φ = y := by simp [φ]
      rw [← hg, Category.assoc, cokernel.condition, comp_zero]
    simpa [y, hσ] using this
  have ht : IsTerminal T := IsTerminal.ofUniqueHom
    (fun A ↦ CostructuredArrow.homMk (hex A.hom).choose (hex A.hom).choose_spec)
    fun A x ↦ by
      refine CostructuredArrow.hom_ext _ _ (sub_eq_zero.1 (huniq _ ?_))
      rw [F.map_sub, Preadditive.sub_comp, sub_eq_zero]
      exact (CostructuredArrow.w x).trans (hex A.hom).choose_spec.symm
  exact ht.hasTerminal

variable [IsIndFiniteSemisimple k N] [F.Linear k] [PreservesColimitsOfSize.{v, v} F]

omit [IsIndFiniteSemisimple k M] [PreservesColimitsOfSize.{v, v} F] in
/-- The spaces of morphisms from an object to the value of a right adjoint at a compact object are
finite-dimensional, for compact-preserving functors. -/
theorem finite_hom_rightAdjoint (hF : IsCompactPreserving F) {R : N ⥤ M} [R.Additive]
    (adj : F ⊣ R) (X : M) (c : N) [hX : IsFinitelyPresentable.{v} X]
    [IsFinitelyPresentable.{v} c] : Module.Finite k (X ⟶ R.obj c) := by
  have := hF X hX
  have : Module.Finite k (F.obj X ⟶ (𝟭 N).obj c) := finite_hom k (F.obj X) c
  exact Module.Finite.of_injective
    ((Linear.rightComp k (F.obj X) (adj.counit.app c)) ∘ₗ F.mapLinearMap k)
    fun a b h ↦ (adj.homEquiv X c).symm.injective (by simpa [adj.homEquiv_counit] using h)

omit [PreservesColimitsOfSize.{v, v} F] in
/-- A right adjoint of a compact-preserving functor preserves compact objects. -/
theorem isCompactPreserving_rightAdjoint (hF : IsCompactPreserving F) {R : N ⥤ M} [R.Additive]
    (adj : F ⊣ R) : IsCompactPreserving R := by
  intro c hc
  obtain ⟨ι, S, d, hS, ⟨hd⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) (R.obj c)
  obtain ⟨m, r, hr, hrep⟩ := exists_finite_simple_family k (M := M)
  choose s e using fun i ↦ hrep _ (hS i)
  have : ∀ t, Finite {i // s i = t} := fun t ↦ by
    have := isFinitelyPresentable_simple (k := k) _ (hr t)
    have := finite_hom_rightAdjoint k F hF adj (r t) c
    let x : {i // s i = t} → (r t ⟶ R.obj c) := fun i ↦
      eqToHom (congrArg r i.2.symm) ≫ (e i.1).some.hom ≫ d.inj i.1 ≫ a.hom
    have hx : LinearIndependent k x := linearIndependent_iff'.2 fun F' l hl i hi ↦ by
      have h := congrArg (fun z ↦ z ≫ a.inv ≫ cofanProj hd i.1) hl
      simp only [Preadditive.sum_comp, zero_comp] at h
      rw [Finset.sum_eq_single i] at h
      · by_contra hl'
        have := hS i.1
        simp only [x, Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc,
          inj_cofanProj_self, Category.comp_id, smul_eq_zero, hl', false_or] at h
        have hiso : IsIso (0 : r t ⟶ S i.1) := h ▸ inferInstance
        exact id_nonzero (S i.1) (by simpa using (IsIso.inv_hom_id (0 : r t ⟶ S i.1)).symm)
      · intro j _ hj
        simp [x, inj_cofanProj_ne hd (fun h' ↦ hj (Subtype.ext h'))]
      · exact fun h' ↦ absurd hi h'
    exact hx.finite
  have : Finite ι := Finite.of_equiv _ (Equiv.sigmaFiberEquiv s)
  exact (isFinitelyPresentable_iff_exists_cofan k _).2 ⟨ι, ‹_›, S, d, hS, ⟨hd⟩, ⟨a⟩⟩

omit [F.Additive] [F.Linear k] [PreservesColimitsOfSize.{v, v} F] in
/-- A right adjoint of a compact-preserving functor preserves all small colimits. -/
theorem preservesColimits_rightAdjoint (hF : IsCompactPreserving F) {R : N ⥤ M} [R.Additive]
    (adj : F ⊣ R) : PreservesColimitsOfSize.{v, v} R := by
  have := hasCoproducts (k := k) (M := M)
  have := hasCoproducts (k := k) (M := N)
  have := hasColimits k (M := M)
  have := hasColimits k (M := N)
  refine preservesColimits_of_additive k R fun J ↦
    ⟨fun {K} ↦ ?_⟩
  let f : J → N := fun j ↦ K.obj ⟨j⟩
  suffices PreservesColimit (Discrete.functor f) R from
    preservesColimit_of_iso_diagram R (Discrete.natIso fun _ ↦ Iso.refl _ : Discrete.functor f ≅ K)
  let f' : J → M := fun j ↦ R.obj (f j)
  let π : ∀ j, ∐ f ⟶ f j := cofanProj (coproductIsCoproduct f)
  have hπ : ∀ j, sigmaComparison R f ≫ R.map (π j) =
      cofanProj (coproductIsCoproduct f') j := fun j ↦ by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [ι_comp_sigmaComparison_assoc, ← R.map_comp]
    by_cases h : i = j
    · subst h
      exact (congrArg R.map (inj_cofanProj_self _ i)).trans
        ((R.map_id _).trans (inj_cofanProj_self (coproductIsCoproduct f') i).symm)
    · exact (congrArg R.map (inj_cofanProj_ne _ h)).trans
        ((R.map_zero _ _).trans (inj_cofanProj_ne (coproductIsCoproduct f') h).symm)
  have : IsIso (sigmaComparison R f) := by
    refine isIso_of_bijective_simple k _ fun S hS ↦ ?_
    have := isFinitelyPresentable_simple (k := k) _ hS
    have := hF S ‹_›
    refine ⟨fun g g' h ↦ sub_eq_zero.1
      (eq_zero_of_comp_cofanProj (coproductIsCoproduct f') _ fun j ↦ ?_), fun h ↦ ?_⟩
    · rw [← hπ, ← Category.assoc, Preadditive.sub_comp]
      simp [show g ≫ sigmaComparison R f = g' ≫ sigmaComparison R f from h]
    · obtain ⟨t, ht⟩ := exists_finset_eq_sum_cofanProj (coproductIsCoproduct f)
        ((adj.homEquiv S (∐ f)).symm h)
      refine ⟨∑ j ∈ t, (h ≫ R.map (π j)) ≫ Sigma.ι f' j, ?_⟩
      change (∑ j ∈ t, (h ≫ R.map (π j)) ≫ Sigma.ι f' j) ≫ sigmaComparison R f = h
      have h' : h = adj.homEquiv S (∐ f) (∑ j ∈ t,
          (adj.homEquiv S (∐ f)).symm h ≫ π j ≫ Sigma.ι f j) :=
        ((adj.homEquiv S (∐ f)).apply_symm_apply h).symm.trans (congrArg _ ht)
      conv_rhs => rw [h']
      simp only [adj.homEquiv_unit, Preadditive.sum_comp, Functor.map_sum,
        Preadditive.comp_sum, Category.assoc, f', ι_comp_sigmaComparison, R.map_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [← (adj.homEquiv S (∐ f)).apply_symm_apply h, adj.homEquiv_unit]
      simp only [Category.assoc]
  exact PreservesCoproduct.of_iso_comparison R f

/-- Initial arrows from a compact object to a compact-preserving functor exist and are compact. -/
theorem exists_isInitial_structuredArrow (hF : IsCompactPreserving F) (n : N)
    [hn : IsFinitelyPresentable.{v} n] :
    ∃ T : StructuredArrow n F, Nonempty (IsInitial T) := by
  classical
  have := hasCoproducts (k := k) (M := M)
  have := hasCoproducts (k := k) (M := N)
  have := hasColimits k (M := M)
  have := hasColimits k (M := N)
  obtain ⟨m, r, hr, hrep⟩ := exists_finite_simple_family k (M := M)
  have hrc := fun s ↦ isFinitelyPresentable_simple (k := k) _ (hr s)
  have := fun s ↦ have := hF _ (hrc s); finite_hom k n (F.obj (r s))
  let b := fun s ↦ Module.finBasis k (n ⟶ F.obj (r s))
  let I := ULift.{v} (Σ s, Fin (Module.finrank k (n ⟶ F.obj (r s))))
  let f : I → M := fun i ↦ r i.down.1
  have := isFinitelyPresentable_of_cofan (coproductIsCoproduct f) fun i ↦ hrc _
  have hL₀ : IsFinitelyPresentable.{v} (∐ f) := this
  let pr := cofanProj (coproductIsCoproduct f)
  let co : n ⟶ F.obj (∐ f) := ∑ i : I, b i.down.1 i.down.2 ≫ F.map (Sigma.ι f i)
  have hco : ∀ i, co ≫ F.map (pr i) = b i.down.1 i.down.2 := fun i ↦ by
    rw [Preadditive.sum_comp, Finset.sum_eq_single i]
    · rw [Category.assoc, ← F.map_comp]
      erw [inj_cofanProj_self]
      simp [f]
    · intro j _ hj
      rw [Category.assoc, ← F.map_comp]
      erw [inj_cofanProj_ne (coproductIsCoproduct f) hj]
      simp
    · simp
  have := fun s ↦ finite_hom k (∐ f) (r s)
  let K := fun s ↦ LinearMap.ker ((Linear.leftComp k (F.obj (r s)) co) ∘ₗ F.mapLinearMap k
    (X := ∐ f) (Y := r s))
  let c := fun s ↦ Module.finBasis k (K s)
  have hfb := Abelian.hasFiniteBiproducts (C := M)
  let g : (Σ s, Fin (Module.finrank k (K s))) → M := fun j ↦ r j.1
  let φ : ∐ f ⟶ ⨁ g := biproduct.lift fun j ↦ (c j.1 j.2 : ∐ f ⟶ r j.1)
  have hφ : co ≫ F.map φ = 0 := by
    rw [show φ = ∑ j, (c j.1 j.2 : ∐ f ⟶ r j.1) ≫ biproduct.ι g j from biproduct.lift_eq,
      F.map_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [F.map_comp, ← Category.assoc,
      show co ≫ F.map (c j.1 j.2 : ∐ f ⟶ r j.1) = 0 from LinearMap.mem_ker.1 (c j.1 j.2).2,
      zero_comp]
  let ι := kernel.ι φ
  have hQ := projective k (cokernel ι)
  let s' : cokernel ι ⟶ ∐ f := Projective.factorThru (𝟙 _) (cokernel.π ι)
  have hs : s' ≫ cokernel.π ι = 𝟙 _ := Projective.factorThru_comp _ _
  let ρ : ∐ f ⟶ kernel φ := Abelian.monoLift ι (𝟙 _ - cokernel.π ι ≫ s') (by simp [hs])
  have hρι : ρ ≫ ι = 𝟙 _ - cokernel.π ι ≫ s' := Abelian.monoLift_comp _ _ _
  have hρ : ι ≫ ρ = 𝟙 _ := by
    rw [← cancel_mono ι, Category.assoc, hρι, Preadditive.comp_sub, Category.comp_id,
      cokernel.condition_assoc, zero_comp, sub_zero, Category.id_comp]
  have : IsFinitelyPresentable.{v} (kernel φ) :=
    have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
    (Retract.mk ι ρ hρ).isCardinalPresentable _
  have hcor : co ≫ F.map ρ ≫ F.map ι = co := by
    let t : cokernel ι ⟶ ⨁ g := cokernel.desc ι φ (kernel.condition φ)
    have : Mono t := inferInstanceAs (Mono (Abelian.factorThruCoimage φ))
    have hI := projective k (cokernel t)
    let t' : cokernel t ⟶ _ := Projective.factorThru (𝟙 _) (cokernel.π t)
    have ht' : t' ≫ cokernel.π t = 𝟙 _ := Projective.factorThru_comp _ _
    let v' : _ ⟶ cokernel ι := Abelian.monoLift t (𝟙 _ - cokernel.π t ≫ t') (by simp [ht'])
    have hv : t ≫ v' = 𝟙 _ := by
      rw [← cancel_mono t, Category.assoc, Abelian.monoLift_comp, Preadditive.comp_sub,
        Category.comp_id, cokernel.condition_assoc, zero_comp, sub_zero, Category.id_comp]
    have h : cokernel.π ι ≫ s' = φ ≫ v' ≫ s' := by
      calc cokernel.π ι ≫ s' = cokernel.π ι ≫ (t ≫ v') ≫ s' := by rw [hv, Category.id_comp]
        _ = φ ≫ v' ≫ s' := by simp [t]
    rw [← F.map_comp, hρι, F.map_sub, Preadditive.comp_sub, F.map_id, Category.comp_id, h,
      F.map_comp, ← Category.assoc, hφ, zero_comp, sub_zero]
  have hkill : ∀ s (y : ∐ f ⟶ r s), co ≫ F.map y = 0 → ι ≫ y = 0 := fun s y hy ↦ by
    have hcι : ∀ j, ι ≫ (c s j : ∐ f ⟶ r s) = 0 := fun j ↦ by
      have : (ι ≫ φ) ≫ biproduct.π g ⟨s, j⟩ = 0 := by rw [kernel.condition, zero_comp]
      rwa [Category.assoc, biproduct.lift_π] at this
    have h := congrArg (fun x : K s ↦ ((Linear.leftComp k (r s) ι) (x : ∐ f ⟶ r s)))
      ((c s).sum_repr ⟨y, LinearMap.mem_ker.2 hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Linear.leftComp_apply,
      hcι, smul_zero, Finset.sum_const_zero] at h
    exact h.symm
  let T : StructuredArrow n F := StructuredArrow.mk (co ≫ F.map ρ)
  have hex : ∀ {X : M} (h : n ⟶ F.obj X), ∃ x : kernel φ ⟶ X,
      (co ≫ F.map ρ) ≫ F.map x = h := by
    intro X h
    obtain ⟨J, S, d, hS, ⟨hd⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
    let hFd := Cofan.isColimitMapCoconeEquiv F _ d (isColimitOfPreserves F hd)
    obtain ⟨t, ht⟩ := exists_finset_eq_sum_cofanProj hFd (h ≫ F.map a.inv : n ⟶ F.obj d.pt)
    choose s e using fun j ↦ hrep _ (hS j)
    let z : ∀ j, ∐ f ⟶ S j := fun j ↦
      (∑ l, (b (s j)).repr (((h ≫ F.map a.inv : n ⟶ F.obj d.pt) ≫ cofanProj hFd j) ≫
          F.map (e j).some.inv) l • pr ⟨⟨s j, l⟩⟩) ≫ (e j).some.hom
    have hz : ∀ j, co ≫ F.map (z j) =
        (h ≫ F.map a.inv : n ⟶ F.obj d.pt) ≫ cofanProj hFd j := fun j ↦ by
      rw [F.map_comp, ← Category.assoc, F.map_sum, Preadditive.comp_sum]
      simp only [F.map_smul, Linear.comp_smul, hco]
      rw [(b (s j)).sum_repr, Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id,
        Category.comp_id]
    refine ⟨ι ≫ (∑ j ∈ t, z j ≫ d.inj j) ≫ a.hom, ?_⟩
    rw [F.map_comp, Category.assoc, ← Category.assoc (F.map ρ), ← Category.assoc co, hcor,
      F.map_comp, ← Category.assoc, F.map_sum, Preadditive.comp_sum]
    rw [← cancel_mono (F.map a.inv), Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
      Category.comp_id, ht]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [F.map_comp, ← Category.assoc, hz, Category.assoc]
    rfl
  have huniq : ∀ {X : M} (x : kernel φ ⟶ X), (co ≫ F.map ρ) ≫ F.map x = 0 → x = 0 := by
    intro X x hx
    obtain ⟨J, S, d, hS, ⟨hd⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) X
    rw [← cancel_mono a.inv, zero_comp]
    refine eq_zero_of_comp_cofanProj hd _ fun j ↦ ?_
    obtain ⟨s, ⟨e⟩⟩ := hrep _ (hS j)
    rw [← cancel_mono e.inv, zero_comp]
    have h := hkill s (ρ ≫ ((x ≫ a.inv) ≫ cofanProj hd j) ≫ e.inv) (by
      simp only [F.map_comp, Category.assoc] at hx ⊢
      rw [reassoc_of% hx, zero_comp])
    rwa [reassoc_of% hρ] at h
  exact ⟨T, ⟨IsInitial.ofUniqueHom
    (fun A ↦ StructuredArrow.homMk (hex A.hom).choose (hex A.hom).choose_spec)
    fun A x ↦ by
      refine StructuredArrow.hom_ext _ _ (sub_eq_zero.1 (huniq _ ?_))
      rw [F.map_sub, Preadditive.comp_sub, sub_eq_zero]
      exact (StructuredArrow.w x).trans (hex A.hom).choose_spec.symm⟩⟩

/-- A compact-preserving cocontinuous linear functor has a left adjoint. -/
theorem isRightAdjoint (hF : IsCompactPreserving F) : F.IsRightAdjoint := by
  refine isRightAdjoint_iff_hasInitial_structuredArrow.2 fun n ↦ ?_
  have := hasCoproducts (k := k) (M := M)
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨a⟩⟩ := exists_simple_cofan (k := k) n
  choose T hT using fun i ↦
    have := isFinitelyPresentable_simple (k := k) _ (hS i)
    exists_isInitial_structuredArrow k F hF (S i)
  let co : n ⟶ F.obj (∐ fun i ↦ (T i).right) :=
    a.inv ≫ Cofan.IsColimit.desc hc fun i ↦ (T i).hom ≫ F.map (Sigma.ι (fun i ↦ (T i).right) i)
  exact (IsInitial.ofUniqueHom (X := StructuredArrow.mk co)
    (fun A ↦ StructuredArrow.homMk
      (Sigma.desc fun i ↦
        ((hT i).some.to (StructuredArrow.mk (c.inj i ≫ a.hom ≫ A.hom))).right)
      (by
        dsimp [co]
        rw [Category.assoc, Iso.inv_comp_eq]
        refine Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_
        rw [Cofan.IsColimit.fac_assoc, Category.assoc, ← F.map_comp, Sigma.ι_desc]
        exact StructuredArrow.w ((hT i).some.to (StructuredArrow.mk (c.inj i ≫ a.hom ≫ A.hom)))))
    fun A x ↦ by
      refine StructuredArrow.hom_ext _ _ (Sigma.hom_ext _ _ fun i ↦ ?_)
      dsimp
      rw [Sigma.ι_desc]
      have hw : co ≫ F.map x.right = A.hom := StructuredArrow.w x
      let xr : (∐ fun i ↦ (T i).right) ⟶ A.right := x.right
      refine congrArg (fun y ↦ y.right) ((hT i).some.hom_ext (StructuredArrow.homMk
        (f' := StructuredArrow.mk (c.inj i ≫ a.hom ≫ A.hom))
        (Sigma.ι (fun i ↦ (T i).right) i ≫ xr) ?_) ((hT i).some.to _))
      simp [← hw, co, xr]).hasInitial

/-- A compact-preserving cocontinuous linear functor between ind-completions of finite semisimple
categories has a right and a left adjoint, both linear, cocontinuous and compact-preserving. -/
theorem exists_adjoints (hF : IsCompactPreserving F) :
    (∃ (R : N ⥤ M) (_ : R.Additive), R.Linear k ∧ PreservesColimitsOfSize.{v, v} R ∧
      IsCompactPreserving R ∧ Nonempty (F ⊣ R)) ∧
    ∃ (L : N ⥤ M) (_ : L.Additive), L.Linear k ∧ PreservesColimitsOfSize.{v, v} L ∧
      IsCompactPreserving L ∧ Nonempty (L ⊣ F) := by
  have := isLeftAdjoint k F
  have := isRightAdjoint k F hF
  refine ⟨?_, ?_⟩
  · let adj := Adjunction.ofIsLeftAdjoint F
    have := adj.right_adjoint_additive
    exact ⟨_, this, linear_of_rightAdjoint adj, preservesColimits_rightAdjoint k F hF adj,
      isCompactPreserving_rightAdjoint k F hF adj, ⟨adj⟩⟩
  · let adj := Adjunction.ofIsRightAdjoint F
    have hadd := adj.left_adjoint_additive
    have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
    have : F.IsCardinalAccessible Cardinal.aleph0.{v} := ⟨fun J _ _ ↦ inferInstance⟩
    exact ⟨_, hadd, linear_of_leftAdjoint adj, adj.leftAdjoint_preservesColimits, fun X hX ↦
      adj.isCardinalPresentable_leftAdjoint_obj _ X, ⟨adj⟩⟩

end IsIndFiniteSemisimple

end Canon
