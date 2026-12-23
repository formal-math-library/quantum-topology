/-
Equivalences of module categories that keep the underlying groups.
-/
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The underlying group as a fibre functor of module categories

An equivalence from the modules over a commutative ring to those over a principal ideal domain keeps
the underlying groups, because the image of the ring is free of rank one.

## Main result

* `ModuleCat.nonempty_forget_iso`
-/

universe u

open CategoryTheory

/-- Over a principal ideal domain a torsion-free module with a nonzero linear form is free of rank
one when its endomorphisms commute. -/
theorem LinearMap.nonempty_linearEquiv_of_commute {S P : Type*} [CommRing S] [IsDomain S]
    [IsPrincipalIdealRing S] [AddCommGroup P] [Module S P] [Module.IsTorsionFree S P]
    (h : ∀ a b : Module.End S P, Commute a b) {f : P →ₗ[S] S} (hf : f ≠ 0) :
    Nonempty (P ≃ₗ[S] S) := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    contrapose! hf
    exact LinearMap.ext hf
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h1 := LinearMap.congr_fun (h (f.smulRight q) (f.smulRight x)) x
    simp only [Module.End.mul_apply, smulRight_apply, map_smul, hq, smul_zero, zero_smul,
      smul_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (mul_ne_zero hx hx)
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (LinearMap.range f)).principal
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Submodule.span_zero_singleton] at ha
    exact hx ((Submodule.mem_bot S).1 (ha ▸ LinearMap.mem_range_self f x))
  exact ⟨(LinearEquiv.ofInjective f hinj).trans ((LinearEquiv.ofEq _ _ ha).trans
    (LinearEquiv.toSpanNonzeroSingleton S S a ha0).symm)⟩

namespace ModuleCat

/-- An equivalence from the modules over a commutative ring to the modules over a principal ideal
domain keeps the underlying groups, up to isomorphism. -/
theorem nonempty_forget_iso {R S : Type u} [CommRing R] [CommRing S] [IsDomain S]
    [IsPrincipalIdealRing S] (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.IsEquivalence] :
    Nonempty (F ⋙ forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u} ≅
      forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) := by
  have : F.Additive := F.additive_of_preserves_binary_products
  let P := F.obj (of R R)
  have : Module.Projective S P := by
    rw [IsProjective.iff_projective]
    exact (F.asEquivalence.map_projective_iff (of R R)).2
      ((IsProjective.iff_projective _).1 inferInstance)
  have hcomm (a b : Module.End S P) : Commute a b := by
    obtain ⟨a', ha⟩ := F.map_surjective (ofHom a : P ⟶ P)
    obtain ⟨b', hb⟩ := F.map_surjective (ofHom b : P ⟶ P)
    have hr (c : R →ₗ[R] R) (r : R) : c r = r * c 1 := by simpa using c.map_smul r 1
    have h : a' ≫ b' = b' ≫ a' := ModuleCat.hom_ext <| LinearMap.ext_ring <|
      (hr b'.hom _).trans ((mul_comm _ _).trans (hr a'.hom _).symm)
    have h1 : ofHom b ≫ ofHom a = (ofHom a ≫ ofHom b : P ⟶ P) := by
      rw [← ha, ← hb, ← F.map_comp, ← F.map_comp, h]
    exact congrArg ModuleCat.Hom.hom h1
  have hf : ∃ f : P →ₗ[S] S, f ≠ 0 := by
    let e := F.objObjPreimageIso (of S S)
    obtain ⟨n, hn⟩ : ∃ n : F.objPreimage (of S S), n ≠ 0 := by
      by_contra! h
      have h1 : 𝟙 (F.objPreimage (of S S)) = 0 := by
        ext n
        exact (h n)
      have h2 : 𝟙 (of S S) = 0 := by
        rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← F.map_id, h1, F.map_zero]
        simp
      exact one_ne_zero (congrArg (fun g => ModuleCat.Hom.hom g (1 : S)) h2)
    refine ⟨(F.map (ofHom (LinearMap.toSpanSingleton R _ n)) ≫ e.hom).hom, fun h => hn ?_⟩
    have h1 : F.map (ofHom (LinearMap.toSpanSingleton R _ n)) ≫ e.hom = 0 := ModuleCat.hom_ext h
    have h2 : F.map (ofHom (LinearMap.toSpanSingleton R _ n)) = F.map 0 := by
      rw [F.map_zero, ← cancel_mono e.hom, h1, Limits.zero_comp]
    have h3 := congrArg (fun g => ModuleCat.Hom.hom g (1 : R)) (F.map_injective h2)
    exact (one_smul R n).symm.trans h3
  obtain ⟨f, hf⟩ := hf
  obtain ⟨e⟩ := LinearMap.nonempty_linearEquiv_of_commute hcomm hf
  -- the image of the ring is free on one element
  let g (M : ModuleCat.{u} R) : M →+ F.obj M :=
    { toFun := fun m => (F.map (ofHom (LinearMap.toSpanSingleton R M m))).hom (e.symm 1)
      map_zero' := by
        rw [LinearMap.toSpanSingleton_zero, show ofHom (0 : R →ₗ[R] M) = 0 from rfl, F.map_zero]
        rfl
      map_add' := fun m m' => by
        rw [show ofHom (LinearMap.toSpanSingleton R M (m + m')) =
          ofHom (LinearMap.toSpanSingleton R M m) + ofHom (LinearMap.toSpanSingleton R M m') from
            ModuleCat.hom_ext (LinearMap.ext_ring (by simp)), F.map_add]
        rfl }
  have hg (M : ModuleCat.{u} R) : Function.Bijective (g M) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun m hm => ?_, fun y => ?_⟩
    · have h1 : F.map (ofHom (LinearMap.toSpanSingleton R M m)) = F.map 0 := by
        rw [F.map_zero]
        refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
        rw [← e.symm_apply_apply p, ← mul_one (e p), ← smul_eq_mul, map_smul, map_smul]
        exact (congrArg _ hm).trans (smul_zero _)
      exact (one_smul R m).symm.trans
        (congrArg (fun g => ModuleCat.Hom.hom g (1 : R)) (F.map_injective h1))
    · obtain ⟨a, ha⟩ := F.map_surjective
        (ofHom ((LinearMap.toSpanSingleton S (F.obj M) y).comp e.toLinearMap) : P ⟶ F.obj M)
      refine ⟨a.hom (1 : R), ?_⟩
      have h1 : ofHom (LinearMap.toSpanSingleton R M (a.hom (1 : R))) = a :=
        ModuleCat.hom_ext (LinearMap.ext_ring (one_smul R _))
      change (F.map (ofHom (LinearMap.toSpanSingleton R M (a.hom (1 : R))))).hom (e.symm 1) = y
      rw [h1, ha]
      change e (e.symm 1) • y = y
      rw [e.apply_symm_apply, one_smul]
  refine ⟨(NatIso.ofComponents (fun M => (AddEquiv.ofBijective (g M) (hg M)).toAddCommGrpIso)
    fun {M N} c => ?_).symm⟩
  ext m
  change (F.map (ofHom (LinearMap.toSpanSingleton R N (c.hom m)))).hom (e.symm 1) =
    (F.map c).hom ((F.map (ofHom (LinearMap.toSpanSingleton R M m))).hom (e.symm 1))
  rw [show ofHom (LinearMap.toSpanSingleton R N (c.hom m)) =
    ofHom (LinearMap.toSpanSingleton R M m) ≫ c from
      ModuleCat.hom_ext (LinearMap.ext_ring (by simp)), F.map_comp]
  rfl

end ModuleCat
