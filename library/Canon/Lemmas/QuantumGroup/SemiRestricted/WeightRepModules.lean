/-
The weight modules of the semi-restricted quantum group of `sl(2)`: typical modules, degrees and
simple modules.
-/
import Canon.QuantumGroup.SemiRestricted
import Canon.ModifiedTrace
import Canon.RelativeModular.Spherical
import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfSimples
import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfSplit
import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfComparison
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Weight modules of the semi-restricted quantum group in generic degree

## Main results

* `QuantumGroup.SemiRestricted.WeightRep.hasDegree_typical`: the degree of `V_α`.
* `QuantumGroup.SemiRestricted.WeightRep.nonempty_typical_iso_iff`: the isomorphism classes.
* `QuantumGroup.SemiRestricted.WeightRep.simple_typical`: `V_α`, `α ∉ ℤ`, is a simple object.
* `QuantumGroup.SemiRestricted.WeightRep.exists_iso_typical_of_isSimple`: in a generic degree
  there are no other objects with scalar endomorphisms.
* `QuantumGroup.SemiRestricted.WeightRep.simple_iff_isSimple`: nor other simple objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace QuantumGroup

namespace SemiRestricted

namespace WeightRep

open UnrolledSl2 (rootQ)

variable {r : ℕ}

/-- The generators of `U_q sl(2)` at `q = exp (π i / r)` satisfy `HopfGenerators`. -/
theorem hopfGenerators (r : ℕ) : HopfGenerators r (QuantumSlTwo.E (rootQ r))
    (QuantumSlTwo.F (rootQ r)) (QuantumSlTwo.K (rootQ r)) (QuantumSlTwo.Kinv (rootQ r)) :=
  ⟨QuantumSlTwo.K_mul_Kinv _, QuantumSlTwo.Kinv_mul_K _, QuantumSlTwo.K_mul_E_mul_Kinv _,
    by rw [QuantumSlTwo.K_mul_F_mul_Kinv, inv_pow, zpow_neg]; norm_cast,
    QuantumSlTwo.comul_E _, QuantumSlTwo.comul_F _, QuantumSlTwo.comul_K _,
    QuantumSlTwo.counit_E _, QuantumSlTwo.counit_F _, QuantumSlTwo.counit_K _,
    QuantumSlTwo.adjoin_eq_top _⟩

/-- A representation is carried to `V_α` on the four generators. -/
abbrev Intertwines (α : ℂ) (M : Hopf.FDRep ℂ (QuantumSlTwo (rootQ r)))
    (Φ : (Fin r → ℂ) ≃ₗ[ℂ] M.V) : Prop :=
  ∀ x : Fin r → ℂ,
    M.ρ (QuantumSlTwo.E _) (Φ x) = Φ ((UnrolledSl2.typicalModule r α).obj.ρ UnrolledSl2.E x) ∧
    M.ρ (QuantumSlTwo.F _) (Φ x) = Φ ((UnrolledSl2.typicalModule r α).obj.ρ UnrolledSl2.F x) ∧
    M.ρ (QuantumSlTwo.K _) (Φ x) = Φ ((UnrolledSl2.typicalModule r α).obj.ρ UnrolledSl2.K x) ∧
    M.ρ (QuantumSlTwo.Kinv _) (Φ x) =
      Φ ((UnrolledSl2.typicalModule r α).obj.ρ UnrolledSl2.Kinv x)

/-- `V_α` on the four generators. -/
theorem intertwines_typical (r : ℕ) (α : ℂ) :
    Intertwines α (typical r α).obj (LinearEquiv.refl ℂ (Fin r → ℂ)) := fun x => by
  obtain ⟨h1, h2, h3, h4⟩ := toUnrolled_generators (q := rootQ r)
  exact ⟨LinearMap.congr_fun (congrArg (UnrolledSl2.typicalModule r α).obj.ρ h1) x,
    LinearMap.congr_fun (congrArg (UnrolledSl2.typicalModule r α).obj.ρ h2) x,
    LinearMap.congr_fun (congrArg (UnrolledSl2.typicalModule r α).obj.ρ h3) x,
    LinearMap.congr_fun (congrArg (UnrolledSl2.typicalModule r α).obj.ρ h4) x⟩

/-- The degree of a module is read on one representative of the class. -/
theorem hasDegree_of_eq {V : WeightRep r} {x : ℂ} {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hx : (x : ℂ ⧸ _) = g) (hV : V.obj.ρ (QuantumSlTwo.K _) ^ r =
      Complex.exp (Real.pi * Complex.I * x) • 1) : hasDegree r g V := fun y hy => by
  rw [hV, (exp_mul_eq_iff x y).mpr (hx.trans hy.symm)]

/-- A class outside `ℤ / 2ℤ` has no integral representative. -/
theorem ne_intCast_of_notMem {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) {x : ℂ}
    (hx : (x : ℂ ⧸ _) = g) (n : ℤ) : x ≠ n := fun h => hg ⟨n, by rw [← hx, h]⟩

/-- The parameter of a module of a generic degree is not an integer. -/
theorem parameter_ne_intCast {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) {α : ℂ}
    (hα : ((α + r - 1 : ℂ) : ℂ ⧸ _) = g) (n : ℤ) : α ≠ n := fun h =>
  ne_intCast_of_notMem hg hα (n + r - 1) (by rw [h]; push_cast; ring)

/-- An isomorphism of the underlying representations is one of weight modules. -/
noncomputable def isoOfObj {V W : WeightRep r} (e : V.obj ≅ W.obj) : V ≅ W :=
  ObjectProperty.isoMk _ e

/-- An isomorphism of weight modules is one of the underlying representations. -/
noncomputable def objIsoOfIso {V W : WeightRep r} (e : V ≅ W) : V.obj ≅ W.obj :=
  (ObjectProperty.ι _).mapIso e

/-- The degree of `V_α` is `α + r - 1`. -/
theorem hasDegree_typical [NeZero r] (α : ℂ) :
    hasDegree r ((α + r - 1 : ℂ) : ℂ ⧸ _) (typical r α) :=
  hasDegree_of_eq rfl
    (HopfGenerators.typical_properties (intertwines_typical r α) (NeZero.pos r)).2.2.2

/-- The isomorphism class of `V_α` depends only on `α` modulo `2r`. -/
theorem nonempty_typical_iso_add (hr : 0 < r) (α : ℂ) (n : ℤ) :
    Nonempty (typical r α ≅ typical r (α + 2 * r * n)) := by
  obtain ⟨hE, hK, -⟩ := typicalModule_rho_add hr.ne' α n
  let T : (typical r α).obj.V →ₗ[ℂ] (typical r (α + 2 * r * n)).obj.V :=
    (LinearEquiv.refl ℂ (Fin r → ℂ)).toLinearMap
  have hcomm : ∀ (a : QuantumSlTwo (rootQ r)) (u : UnrolledSl2 ℂ (rootQ r)),
      toUnrolled (rootQ r) a = u →
      (UnrolledSl2.typicalModule r α).obj.ρ u =
        (UnrolledSl2.typicalModule r (α + 2 * r * n)).obj.ρ u →
      T ∘ₗ (typical r α).obj.ρ a = (typical r (α + 2 * r * n)).obj.ρ a ∘ₗ T := by
    intro a u hau he
    refine LinearMap.ext fun x => ?_
    change (UnrolledSl2.typicalModule r α).obj.ρ (toUnrolled _ a) x =
      (UnrolledSl2.typicalModule r (α + 2 * r * n)).obj.ρ (toUnrolled _ a) x
    rw [hau, he]
  obtain ⟨h1, h2, h3, -⟩ := toUnrolled_generators (q := rootQ r)
  exact ⟨isoOfObj (Hopf.FDRep.isoOfLinearEquiv
    (LinearEquiv.refl ℂ (Fin r → ℂ)) ((hopfGenerators r).isRepHom_of_comm
      (hcomm _ _ h1 ((UnrolledSl2.highestWeightRep_E ..).trans
        ((congrArg Matrix.toLin' hE.symm).trans (UnrolledSl2.highestWeightRep_E ..).symm)))
      (hcomm _ _ h2 ((UnrolledSl2.highestWeightRep_F ..).trans
        (UnrolledSl2.highestWeightRep_F ..).symm))
      (hcomm _ _ h3 ((UnrolledSl2.highestWeightRep_K ..).trans
        ((congrArg Matrix.toLin' hK.symm).trans (UnrolledSl2.highestWeightRep_K ..).symm)))))⟩

/-- For `β` not an integer, `V_α ≅ V_β` exactly when `β ∈ α + 2rℤ`. -/
theorem nonempty_typical_iso_iff (hr : 0 < r) {α β : ℂ} (hβ : ∀ n : ℤ, β ≠ n) :
    Nonempty (typical r α ≅ typical r β) ↔ ∃ m : ℤ, β = α + 2 * r * m := by
  refine ⟨fun ⟨i⟩ => ?_, fun ⟨m, hm⟩ => hm ▸ nonempty_typical_iso_add hr α m⟩
  exact ((hopfGenerators r).nonempty_iso_typical_iff (intertwines_typical r α)
    (intertwines_typical r β) hr hβ).mp ⟨objIsoOfIso i⟩

/-- A module carried to `V_α` on the generators is isomorphic to it. -/
theorem nonempty_iso_typical_of_intertwines (hr : 0 < r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    {V : WeightRep r} {Φ : (Fin r → ℂ) ≃ₗ[ℂ] V.obj.V} (hV : Intertwines α V.obj Φ) :
    Nonempty (V ≅ typical r α) :=
  ((hopfGenerators r).nonempty_iso_typical_iff hV (intertwines_typical r α) hr hα).mpr
    ⟨0, by simp⟩ |>.map isoOfObj

/-- The endomorphisms of `V_α`, `α ∉ ℤ`, are the scalars. -/
theorem isSimple_typical (hr : 0 < r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    ModifiedTrace.IsSimple ℂ (typical r α) := by
  refine ⟨fun a b hab => ?_, fun T => ?_⟩
  · have h := congrFun (LinearMap.congr_fun
      (congrArg (fun T : typical r α ⟶ typical r α => T.hom.1) hab)
      (Pi.single (⟨0, hr⟩ : Fin r) (1 : ℂ))) ⟨0, hr⟩
    change a * (Pi.single (⟨0, hr⟩ : Fin r) (1 : ℂ) : Fin r → ℂ) ⟨0, hr⟩ =
      b * (Pi.single (⟨0, hr⟩ : Fin r) (1 : ℂ) : Fin r → ℂ) ⟨0, hr⟩ at h
    simpa using h
  · obtain ⟨a, ha⟩ := HopfGenerators.typical_end_scalar (intertwines_typical r α) hr hα T.hom
    exact ⟨a, ObjectProperty.hom_ext _ ha.symm⟩

/-- A module with scalar endomorphisms is not zero. -/
theorem nontrivial_of_isSimple {V : WeightRep r} (hV : ModifiedTrace.IsSimple ℂ V) :
    Nontrivial V.obj.V := by
  refine not_subsingleton_iff_nontrivial.mp fun _ => one_ne_zero (α := ℂ) (hV.1 ?_)
  exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))

/-- In a generic degree a module with scalar endomorphisms is some `V_γ`. -/
theorem exists_iso_typical_of_isSimple (hr : 0 < r) {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {V : WeightRep r} (hdeg : hasDegree r g V) (hV : ModifiedTrace.IsSimple ℂ V) :
    ∃ γ : ℂ, (∀ n : ℤ, γ ≠ n) ∧ ((γ + r - 1 : ℂ) : ℂ ⧸ _) = g ∧
      Nonempty (V ≅ typical r γ) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
  have := nontrivial_of_isSimple hV
  obtain ⟨γ, Φ, hγ, hγg, hΦ⟩ := (hopfGenerators r).exists_typical_of_end_scalar hr
    (QuantumSlTwo.E_mul_F_sub_F_mul_E _) V.obj V.property.2.1 V.property.2.2 V.property.1
    (ne_intCast_of_notMem hg rfl) (hdeg x rfl)
    fun T => (hV.2 (ObjectProperty.homMk T)).imp fun a ha =>
      (congrArg (fun S : V ⟶ V => S.hom) ha).symm
  exact ⟨γ, hγ, hγg, nonempty_iso_typical_of_intertwines hr hγ hΦ⟩

/-- Every weight module is a direct sum of finitely many homogeneous ones. -/
theorem exists_decomposition [NeZero r] (V : WeightRep r) :
    ∃ (n : ℕ) (g : Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (W : Fin n → WeightRep r)
      (b : Bicone W), b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, hasDegree r (g i) (W i) := by
  obtain ⟨n, g, N, π, ι, hsum, hone, horth, hN⟩ := (hopfGenerators r).exists_degree_splitting
    (NeZero.ne r) V.obj V.property.2.1 V.property.2.2 V.property.1
  let W : Fin n → WeightRep r := fun i => ⟨N i, (hN i).2.2.1, (hN i).1, (hN i).2.1⟩
  let p : ∀ i, V ⟶ W i := fun i => ObjectProperty.homMk (π i)
  let j : ∀ i, W i ⟶ V := fun i => ObjectProperty.homMk (ι i)
  refine ⟨n, fun i => (g i : ℂ ⧸ _), W,
    { pt := V, π := p, ι := j, ι_π := fun i i' => ?_ }, rfl,
    ⟨isBilimitOfTotal _ ?_⟩, fun i => hasDegree_of_eq rfl (hN i).2.2.2⟩
  · by_cases hii : i = i'
    · subst hii
      rw [dif_pos rfl, eqToHom_refl]
      exact ObjectProperty.hom_ext _ (hone i)
    · rw [dif_neg hii]
      exact ObjectProperty.hom_ext _ (horth i i' hii)
  · refine (ObjectProperty.ι _).map_injective ?_
    rw [Functor.map_sum]
    exact hsum

/-- In a generic degree every module is a direct sum of finitely many `V_γ`. -/
theorem exists_typical_decomposition' (hr : 0 < r) {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {V : WeightRep r} (hdeg : hasDegree r g V) :
    ∃ (n : ℕ) (γ : Fin n → ℂ) (b : Bicone fun i => typical r (γ i)),
      b.pt = V ∧ Nonempty b.IsBilimit ∧
        ∀ i, (∀ a : ℤ, γ i ≠ a) ∧ ((γ i + r - 1 : ℂ) : ℂ ⧸ _) = g := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨n, γ, N, π, ι, Φ, hsum, hone, horth, hN⟩ := (hopfGenerators r).exists_typical_splitting
    hr (QuantumSlTwo.E_mul_F_sub_F_mul_E _) V.obj V.property.2.1 V.property.2.2 V.property.1
    (ne_intCast_of_notMem hg rfl) (hdeg x rfl)
  have hiso : ∀ i, Nonempty (N i ≅ (typical r (γ i)).obj) := fun i =>
    ((hopfGenerators r).nonempty_iso_typical_iff (hN i).2 (intertwines_typical r (γ i)) hr
      (hN i).1.1).mpr ⟨0, by simp⟩
  let e := fun i => (hiso i).some
  let p : ∀ i, V ⟶ typical r (γ i) := fun i => ObjectProperty.homMk (π i ≫ (e i).hom)
  let j : ∀ i, typical r (γ i) ⟶ V := fun i => ObjectProperty.homMk ((e i).inv ≫ ι i)
  refine ⟨n, γ, { pt := V, π := p, ι := j, ι_π := fun i i' => ?_ }, rfl,
    ⟨isBilimitOfTotal _ ?_⟩, fun i => (hN i).1⟩
  · by_cases hii : i = i'
    · subst hii
      rw [dif_pos rfl, eqToHom_refl]
      refine ObjectProperty.hom_ext _ ?_
      change ((e i).inv ≫ ι i) ≫ π i ≫ (e i).hom = 𝟙 _
      rw [Category.assoc, reassoc_of% hone i, Iso.inv_hom_id]
    · rw [dif_neg hii]
      refine ObjectProperty.hom_ext _ ?_
      change ((e i).inv ≫ ι i) ≫ π i' ≫ (e i').hom = 0
      rw [Category.assoc, reassoc_of% horth i i' hii, zero_comp, comp_zero]
  · refine (ObjectProperty.ι _).map_injective ?_
    rw [Functor.map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum
    change (π i ≫ (e i).hom) ≫ (e i).inv ≫ ι i = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]

/-- A stable subspace of a weight module is a weight module. -/
theorem isWeightRep_sub (V : WeightRep r) (W : Submodule ℂ V.obj.V) (hW : V.obj.IsStable W) :
    isWeightRep r (V.obj.sub W hW) := by
  have hpow : ∀ (a : QuantumSlTwo (rootQ r)), V.obj.ρ a ^ r = 0 →
      (V.obj.sub W hW).ρ a ^ r = 0 := fun a ha => by
    rw [← map_pow] at ha ⊢
    exact LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun ha _)
  refine ⟨eq_top_iff.mpr fun w _ => ?_, hpow _ V.property.2.1, hpow _ V.property.2.2⟩
  have hwW : (show W from w).1 ∈
      W ⊓ ⨆ μ : ℂ, Module.End.genEigenspace (V.obj.ρ (QuantumSlTwo.K _)) μ 1 :=
    ⟨(show W from w).2, by rw [show (⨆ μ : ℂ, Module.End.genEigenspace
      (V.obj.ρ (QuantumSlTwo.K _)) μ 1) = ⊤ from V.property.1]; trivial⟩
  rw [Submodule.inf_iSup_genEigenspace (fun v hv => hW _ v hv)] at hwW
  have key : ∀ v ∈ ⨆ μ : ℂ, W ⊓ Module.End.genEigenspace (V.obj.ρ (QuantumSlTwo.K _)) μ 1,
      ∃ u : (V.obj.sub W hW).V, (Hopf.FDRep.subInclusion V.obj W hW).1 u = v ∧
        u ∈ ⨆ μ : ℂ, Module.End.eigenspace ((V.obj.sub W hW).ρ (QuantumSlTwo.K _)) μ := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | zero => exact ⟨0, map_zero _, Submodule.zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, rfl, hu⟩ := ha
      obtain ⟨u', rfl, hu'⟩ := hb
      exact ⟨u + u', map_add _ _ _, Submodule.add_mem _ hu hu'⟩
    | mem μ v hv =>
      exact ⟨(⟨v, hv.1⟩ : W), rfl, Submodule.mem_iSup_of_mem μ
        (Module.End.mem_eigenspace_iff.mpr (Subtype.ext (Module.End.mem_eigenspace_iff.mp hv.2)))⟩
  obtain ⟨u, hu, hu'⟩ := key _ hwW
  rwa [show u = w from Subtype.ext hu] at hu'

/-- A monomorphism of weight modules is injective. -/
theorem injective_of_mono {V W : WeightRep r} (f : V ⟶ W) [Mono f] : Function.Injective f.hom.1 := by
  let K : WeightRep r := ⟨_, isWeightRep_sub V _ (Hopf.FDRep.isStable_ker f.hom)⟩
  let u : K ⟶ V := ObjectProperty.homMk (Hopf.FDRep.subInclusion V.obj _ _)
  have hu : u = 0 := by
    refine (cancel_mono f).mp ?_
    rw [zero_comp]
    exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext fun w =>
      LinearMap.mem_ker.mp (show LinearMap.ker f.hom.1 from w).2))
  refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun v hv => ?_)
  exact LinearMap.congr_fun (congrArg (fun t : K ⟶ V => t.hom.1) hu)
    (⟨v, hv⟩ : LinearMap.ker f.hom.1)

/-- `V_α` is a simple object for `α` not an integer. -/
theorem simple_typical [NeZero r] {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) : Simple (typical r α) := by
  have hr : 0 < r := NeZero.pos r
  refine ⟨fun {Y} f _ => ⟨fun _ hf => ?_, fun hf => ?_⟩⟩
  · subst hf
    have h0 : (𝟙 (typical r α) : typical r α ⟶ typical r α) = 0 := by
      rw [← IsIso.inv_hom_id (0 : Y ⟶ typical r α), comp_zero]
    exact one_ne_zero (α := ℂ) ((isSimple_typical hr hα).1
      (show (1 : ℂ) • 𝟙 (typical r α) = (0 : ℂ) • 𝟙 _ by rw [h0, smul_zero, smul_zero]))
  · let S := LinearMap.range f.hom.1
    have hS : (typical r α).obj.IsStable S := Hopf.FDRep.isStable_range f.hom
    have htop : S = ⊤ := by
      obtain ⟨h1, h2, -, -⟩ := toUnrolled_generators (q := rootQ r)
      have key : ∀ (a : QuantumSlTwo (rootQ r)) (u : UnrolledSl2 ℂ (rootQ r)),
          toUnrolled (rootQ r) a = u →
          ∀ w ∈ S, (UnrolledSl2.typicalModule r α).obj.ρ u w ∈ S :=
        fun a u hau w hw => hau ▸ hS a w hw
      refine UnrolledSl2.highestWeightRep_eq_top_of_stable _
        (fun i hi hir => UnrolledSl2.hwCoeff_typical_ne_zero (Or.inl hα) hi hir) S
        (key _ _ h1) (key _ _ h2) fun hbot => hf ?_
      exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.range_eq_bot.mp hbot))
    let e := Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.ofBijective f.hom.1
      ⟨injective_of_mono f, LinearMap.range_eq_top.mp htop⟩) f.hom.2
    rw [show f = (isoOfObj e).hom from rfl]
    infer_instance

/-- In a generic degree the simple objects are the modules with scalar endomorphisms. -/
theorem simple_iff_isSimple [NeZero r] {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {V : WeightRep r} (hdeg : hasDegree r g V) : Simple V ↔ ModifiedTrace.IsSimple ℂ V := by
  have hr : 0 < r := NeZero.pos r
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · obtain ⟨n, γ, b, rfl, ⟨hb⟩, hγ⟩ := exists_typical_decomposition' hr hg hdeg
    rcases n with _ | n
    · exact absurd ((IsBilimit.total hb).symm.trans (by simp)) (id_nonzero b.pt)
    · have hne : b.ι 0 ≠ 0 := fun h0 => by
        have h := bicone_ι_π_self b 0
        rw [h0, zero_comp] at h
        exact one_ne_zero (α := ℂ) ((isSimple_typical hr (hγ 0).1).1
          (show (1 : ℂ) • 𝟙 (typical r (γ 0)) = (0 : ℂ) • 𝟙 _ by
            rw [← h, smul_zero, smul_zero]))
      have : Mono (b.ι 0) := mono_of_mono_fac (bicone_ι_π_self b 0)
      have : IsIso (b.ι 0) := isIso_of_mono_of_nonzero hne
      let e : typical r (γ 0) ≅ b.pt := asIso (b.ι 0)
      have hs := isSimple_typical hr (hγ 0).1
      refine ⟨fun a c hac => hs.1 ?_, fun T => ?_⟩
      · simpa using congrArg (fun t => e.hom ≫ t ≫ e.inv) hac
      · obtain ⟨a, ha⟩ := hs.2 (e.hom ≫ T ≫ e.inv)
        refine ⟨a, ?_⟩
        simpa using congrArg (fun t => e.inv ≫ t ≫ e.hom) ha
  · obtain ⟨γ, hγ, -, ⟨e⟩⟩ := exists_iso_typical_of_isSimple hr hg hdeg hV
    have := simple_typical (r := r) hγ
    exact Simple.of_iso e

end WeightRep

end SemiRestricted

end QuantumGroup
