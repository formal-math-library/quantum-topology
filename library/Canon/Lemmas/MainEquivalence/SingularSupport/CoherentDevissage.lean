import Canon.Lemmas.DerivedGeometry.DGModule.HomologyNerve
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.DGModule.TruncationCone
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.MainEquivalence.FieldPoints.ModuleHeart
import Canon.Lemmas.MainEquivalence.SingularSupport.ResidueDevissage

/-!
# Coherent modules over a dg algebra and one residue field

Let `T` be a property of semifree modules over a connective commutative dg algebra that passes to
shifts, and to the target of a map from its source and cone.  If `T` may be checked on the cones of
the scalars in a maximal ideal of the homology in degree zero, then it holds for all coherent
modules as soon as it holds for the residue field of this ideal.

## Main results

* `SatakeTheory.MainEquivalence.prop_heartModule`: finite modules over the homology in degree zero;
* `SatakeTheory.MainEquivalence.prop_of_isCoherent`: coherent modules.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.SemifreeModule
  CommDGAlgCat

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

section Heart

variable {M N : SemifreeModule R.1.obj} (hM : ∀ n ≠ 0, M.toDGModule.HomologyVanishes n)
  (hN : ∀ n ≠ 0, N.toDGModule.HomologyVanishes n)
include hM hN

/-- Every map on homology in degree zero comes from a map of modules. -/
theorem exists_homologyMap_eq
    (φ : M.toDGModule.homology 0 →ₗ[zeroHomology R.1] N.toDGModule.homology 0) :
    ∃ f : M.toDGModule ⟶ N.toDGModule, homologyMap f = φ := by
  obtain ⟨x, hx⟩ := (homologyZeroMap_bijective R.2.deg_eq_bot (fun n hn => hM n hn.ne)
    fun n hn => hN n hn.ne').2 φ
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨homOfCycle g, hx⟩

variable (f : M.toDGModule ⟶ N.toDGModule)

/-- The cone of a map that is injective on homology in degree zero has homology there alone. -/
theorem homologyVanishes_cone_of_injective (hf : Function.Injective (homologyMap f)) {n : ℤ}
    (hn : n ≠ 0) : (cone f).toDGModule.HomologyVanishes n := by
  refine homologyVanishes_cone_of_bijOn f (fun y hy => ⟨0, zero_mem _, ?_⟩) fun x hx hfx => ?_
  · rw [map_zero, zero_sub]
    exact neg_mem (hN n hn hy)
  · obtain h | h := eq_or_ne (n - 1) 0
    · rw [h] at hx hfx ⊢
      exact (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : M.toDGModule.cycles 0)).1
        ((map_eq_zero_iff _ hf).1 ((QuotientAddGroup.eq_zero_iff _).2 hfx))
    · exact hM _ h hx

/-- The cone of a map that is bijective on homology in degree zero has no homology. -/
theorem homologyVanishes_cone_of_bijective (hf : Function.Bijective (homologyMap f)) (n : ℤ) :
    (cone f).toDGModule.HomologyVanishes n := by
  obtain rfl | hn := eq_or_ne n 0
  · refine homologyVanishes_cone_of_bijOn f (fun y hy => ?_) fun x hx _ => hM _ (by norm_num) hx
    obtain ⟨c, hc⟩ := hf.2 (QuotientAddGroup.mk ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact ⟨x.1, x.2, AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 hc)⟩
  · exact homologyVanishes_cone_of_injective hM hN f hf.1 hn

omit hN in
/-- The homology in degree zero of the cone of a map is the cokernel. -/
theorem nonempty_homology_cone_equiv {W : Type*} [AddCommGroup W] [Module (zeroHomology R.1) W]
    {g : N.toDGModule.homology 0 →ₗ[zeroHomology R.1] W} (hg : Function.Surjective g)
    (hfg : Function.Exact (homologyMap f) g) :
    Nonempty (W ≃ₗ[zeroHomology R.1] (cone f).toDGModule.homology 0) := by
  have hι (y : N.toDGModule.carrier) : (coneIncl f).toLinearMap y = coneInl f y :=
    mapBasis_apply (M := N) (M' := cone f) _ _ _ y
  have hi : Function.Surjective (homologyMap (coneIncl f)) := fun c => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨ha, hb⟩ := cone_cycle_parts f x.2
    obtain ⟨e, he, hed⟩ := hM _ (by norm_num) hb
    rw [sub_add_cancel] at he
    have hy : coneFst f x.1 + f.toLinearMap e ∈ N.toDGModule.cycles 0 := by
      refine ⟨add_mem (coneFst_mem f x.2.1) (f.map_mem he), ?_⟩
      show N.toDGModule.d _ = 0
      rw [map_add, ← f.map_d, hed, ha]
    refine ⟨QuotientAddGroup.mk ⟨_, hy⟩, QuotientAddGroup.eq_iff_sub_mem.2
      (AddSubgroup.mem_addSubgroupOf.2 ⟨coneInr f e, coneInr_mem f (by simpa using he), ?_⟩)⟩
    show _ = (coneIncl f).toLinearMap (coneFst f x.1 + f.toLinearMap e) - x.1
    rw [hι, d_coneInr, hed, map_add]
    nth_rw 3 [← coneInl_add_coneInr f x.1]
    abel
  have hk : (homologyMap (coneIncl f)).ker = g.ker := by
    refine le_antisymm (fun c hc => ?_) fun c hc => ?_
    · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
      obtain ⟨x, hx, hxy⟩ := exists_cycle_of_coneIncl_mem_boundaries f
        ((QuotientAddGroup.eq_zero_iff (cyclesZeroMap (homCycleOfHom (coneIncl f)) y)).1 hc)
      exact (hfg _).2 ⟨QuotientAddGroup.mk ⟨x, hx⟩, QuotientAddGroup.eq_iff_sub_mem.2 hxy⟩
    · obtain ⟨b, rfl⟩ := (hfg c).1 hc
      have h := congrArg DGModule.homologyZeroMap (homClass_comp_coneIncl_eq_zero f)
      rw [map_zero] at h
      exact LinearMap.mem_ker.2 ((LinearMap.congr_fun (homologyMap_comp f _) b).symm.trans
        (LinearMap.congr_fun h b))
  exact ⟨(g.quotKerEquivOfSurjective hg).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hk.symm ≪≫ₗ
    (homologyMap (coneIncl f)).quotKerEquivOfSurjective hi⟩

end Heart

/-- The cone of an isomorphism has no homology. -/
theorem homologyVanishes_cone_of_inverse {M N : SemifreeModule R.1.obj}
    {g : homCycles M.toDGModule N.toDGModule 0} (h : homCycles N.toDGModule M.toDGModule 0)
    (hgh : ∀ x, g.1 (h.1 x) = x) (hhg : ∀ x, h.1 (g.1 x) = x) (n : ℤ) :
    (cone (homOfCycle g)).toDGModule.HomologyVanishes n := by
  refine homologyVanishes_cone_of_bijOn _ (fun y hy => ⟨h.1 y, ?_, ?_⟩) fun x hx hgx => ?_
  · exact add_zero n ▸ apply_mem_cycles h hy
  · rw [show (homOfCycle g).toLinearMap (h.1 y) = y from hgh y, sub_self]
    exact zero_mem _
  · exact hhg x ▸ add_zero (n - 1) ▸ apply_mem_boundaries h hgx

section Devissage

variable {T : SemifreeModule R.1.obj → Prop}
  (hT : ∀ {M N : SemifreeModule R.1.obj} (f : M.toDGModule ⟶ N.toDGModule), T M → T (cone f) → T N)
  (h₀ : ∀ M : SemifreeModule R.1.obj, (∀ n, M.toDGModule.HomologyVanishes n) → T M)
include hT h₀

/-- The property depends on the homology alone if this lives in degree zero. -/
theorem prop_of_homologyEquiv {M N : SemifreeModule R.1.obj}
    (hM : ∀ n ≠ 0, M.toDGModule.HomologyVanishes n)
    (hN : ∀ n ≠ 0, N.toDGModule.HomologyVanishes n)
    (e : M.toDGModule.homology 0 ≃ₗ[zeroHomology R.1] N.toDGModule.homology 0) (h : T M) : T N := by
  obtain ⟨f, hf⟩ := exists_homologyMap_eq hM hN e.toLinearMap
  exact hT f h (h₀ _ (homologyVanishes_cone_of_bijective hM hN f (hf ▸ e.bijective)))

/-- The property for cokernels, for the cones of maps that are injective on homology. -/
theorem prop_cone {V : ModuleCat.{u} (zeroHomology R.1)} {N : SemifreeModule R.1.obj}
    {M : SemifreeModule R.1.obj} (hM : ∀ n ≠ 0, M.toDGModule.HomologyVanishes n)
    (hN : ∀ n ≠ 0, N.toDGModule.HomologyVanishes n) {f : M.toDGModule ⟶ N.toDGModule}
    (hf : Function.Injective (homologyMap f))
    {g : N.toDGModule.homology 0 →ₗ[zeroHomology R.1] V} (hg : Function.Surjective g)
    (hfg : Function.Exact (homologyMap f) g) (h : T (heartModule R V)) : T (cone f) := by
  obtain ⟨e⟩ := nonempty_homology_cone_equiv hM f hg hfg
  exact prop_of_homologyEquiv hT h₀ (fun _ => homologyVanishes_heartModule R V)
    (fun _ => homologyVanishes_cone_of_injective hM hN f hf) ((heartModuleEquiv R V).trans e) h

variable [IsNoetherianRing (zeroHomology R.1)] {p : Ideal (zeroHomology R.1)} [p.IsMaximal]
  (hx : ∀ M : SemifreeModule R.1.obj, M.toDGModule.IsCoherent → ∀ a, toZeroHomology R.1 a ∈ p →
    T (cone (homOfCycle (scalarCycle M.toDGModule a))) → T M)
  (hp : T (heartModule R (.of _ (zeroHomology R.1 ⧸ p))))
include hx hp

/-- The property for finite modules over the homology in degree zero. -/
theorem prop_heartModule (V : ModuleCat.{u} (zeroHomology R.1))
    [Module.Finite (zeroHomology R.1) V] : T (heartModule R V) := by
  let q : ObjectProperty (ModuleCat.{u} (zeroHomology R.1)) := fun V => T (heartModule R V)
  have hv (V : ModuleCat.{u} (zeroHomology R.1)) (n : ℤ) (hn : n ≠ 0) :
      (heartModule R V).toDGModule.HomologyVanishes n := homologyVanishes_heartModule R V hn
  have : q.IsClosedUnderIsomorphisms := ⟨fun {V W} i h => prop_of_homologyEquiv hT h₀ (hv V) (hv W)
    ((heartModuleEquiv R V).trans (i.toLinearEquiv.trans (heartModuleEquiv R W).symm)) h⟩
  have : q.ContainsZero := ⟨⟨.of _ PUnit, ModuleCat.isZero_of_subsingleton _, h₀ _ fun n => by
    obtain rfl | hn := eq_or_ne n 0
    · exact (homologyVanishes_iff_subsingleton 0).2 (heartModuleEquiv R _).toEquiv.subsingleton
    · exact hv _ n hn⟩⟩
  refine prop_of_finite (q := q) (p := p) (fun S hS h₁ h₃ => ?_) (fun V _ x hxp hV h => ?_) hp V
  · let e₁ := heartModuleEquiv R S.X₁
    let e₂ := heartModuleEquiv R S.X₂
    obtain ⟨f, hf⟩ := exists_homologyMap_eq (hv S.X₁) (hv S.X₂)
      (e₂.symm.toLinearMap ∘ₗ S.f.hom ∘ₗ e₁.toLinearMap)
    refine hT f h₁ (prop_cone hT h₀ (hv S.X₁) (hv S.X₂) (g := S.g.hom ∘ₗ e₂.toLinearMap) ?_
      (hS.moduleCat_surjective_g.comp e₂.surjective) ?_ h₃)
    · rw [hf]
      exact e₂.symm.injective.comp (hS.moduleCat_injective_f.comp e₁.injective)
    · refine (Function.Exact.iff_of_ladder_linearEquiv (e₁ := e₁) (e₂ := e₂)
        (e₃ := LinearEquiv.refl _ _) (g₂₃ := S.g.hom) ?_ rfl).1
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
      rw [hf]
      ext c
      simp
  · let e := heartModuleEquiv R V
    obtain ⟨a, rfl⟩ : ∃ a, toZeroHomology R.1 a = x := Ideal.Quotient.mk_surjective x
    have ha (c : (heartModule R V).toDGModule.homology 0) :
        homologyMap (homOfCycle (scalarCycle (heartModule R V).toDGModule a)) c =
          toZeroHomology R.1 a • c := by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
      rfl
    refine hx _ ⟨⟨0, 0, fun n hn => hv V n (by omega)⟩, fun n => ?_⟩ a hxp
      (prop_cone hT h₀ (hv V) (hv V) (g := Submodule.mkQ _ ∘ₗ e.toLinearMap)
        ((injective_iff_map_eq_zero _).2 fun c hc => ?_)
        ((Submodule.mkQ_surjective _).comp e.surjective) (fun c => ?_) h)
    · obtain rfl | hn := eq_or_ne n 0
      · exact (hasFiniteHomology_iff_finite 0).2 (Module.Finite.equiv e.symm)
      · exact ⟨∅, by simp, fun x hx => AddSubgroup.mem_sup_right (hv V n hn hx)⟩
    · rw [ha] at hc
      exact e.map_eq_zero_iff.1 (hV _ ((e.map_smul _ c).symm.trans (hc ▸ map_zero e)))
    · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨fun ⟨v, _, hv⟩ => ⟨e.symm v, ?_⟩, fun ⟨c', hc'⟩ => ⟨e c', Submodule.mem_top, ?_⟩⟩
      · rw [ha]
        exact (e.symm.map_smul _ v).symm.trans (e.symm_apply_eq.2 hv)
      · rw [← hc', ha]
        exact (e.map_smul _ c').symm

variable (hs : ∀ (M : SemifreeModule R.1.obj) (n : ℤ), T M → T (M.shift n))
include hs

/-- The property for coherent modules with homology in one degree. -/
theorem prop_of_homologyVanishes {P : SemifreeModule R.1.obj} (hP : P.toDGModule.IsCoherent)
    {b : ℤ} (hb : ∀ n ≠ b, P.toDGModule.HomologyVanishes n) : T P := by
  let Q := P.shift (-b)
  obtain ⟨i, r, hri, hir⟩ := exists_shiftCycles P (-b)
  obtain ⟨i', r', hri', hir'⟩ := exists_shiftCycles Q b
  have hQ : Q.toDGModule.IsCoherent := isCoherent_shift hP _
  have hQ0 (n : ℤ) (hn : n ≠ 0) : Q.toDGModule.HomologyVanishes n :=
    .of_retract (neg_add_cancel (-b)) i r ((homComp_homClass _ _ _).trans
      (congrArg homClass (Subtype.ext (AddMonoidHom.ext hri)))) (hb _ (by simpa using hn))
  have : Module.Finite (zeroHomology R.1) (Q.toDGModule.homology 0) :=
    (hasFiniteHomology_iff_finite 0).1 (hQ.2 0)
  have hTQ : T Q := prop_of_homologyEquiv hT h₀ (fun _ => homologyVanishes_heartModule R _) hQ0
    (heartModuleEquiv R (.of _ (Q.toDGModule.homology 0))) (prop_heartModule hT h₀ hx hp _)
  exact hT _ (hs Q b hTQ) (h₀ _ (homologyVanishes_cone_of_inverse
    (g := ⟨i.1.comp i'.1, comp_mem_homCycles (by simp) i.2 i'.2⟩)
    ⟨r'.1.comp r.1, comp_mem_homCycles (by simp) r'.2 r.2⟩
    (fun x => (congrArg i.1 (hir' _)).trans (hir x))
    fun x => (congrArg r'.1 (hri _)).trans (hri' x)))

/-- **Dévissage of coherent modules to a residue field.** -/
theorem prop_of_isCoherent {M : SemifreeModule R.1.obj} (hM : M.toDGModule.IsCoherent) : T M := by
  obtain ⟨a, b, hab⟩ := hM.1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b < a + n := ⟨(b - a + 1).toNat, by omega⟩
  replace hab (i : ℤ) (hi : i < a ∨ a + n ≤ i) : M.toDGModule.HomologyVanishes i :=
    hab i (by omega)
  clear hn
  induction n generalizing M with
  | zero => exact h₀ M fun i => hab i (by omega)
  | succ n ih =>
    obtain ⟨P, f, hlow, hiso, hv, hcoh⟩ :=
      exists_semifree_connectiveCover M.toDGModule (a + n) R.2.deg_eq_bot
    refine hT f (prop_of_homologyVanishes hT h₀ hx hp hs (hcoh hM) (b := a + n) fun i hi => ?_)
      (ih (isCoherent_cone f (hcoh hM) hM) fun i hi => ?_)
    · obtain hi | hi := hi.lt_or_gt
      · exact hlow i hi
      · exact hv i (hab i (by omega))
    · obtain hi | hi := hi
      · exact homologyVanishes_cone f (hlow _ (by omega)) (hab i (.inl hi))
      refine homologyVanishes_cone_of_bijOn f (hiso i hi).1 ?_
      obtain h | rfl := hi.lt_or_eq
      · exact (hiso (i - 1) (by omega)).2
      · exact fun x hx _ => hlow _ (by omega) hx

end Devissage

end SatakeTheory.MainEquivalence
