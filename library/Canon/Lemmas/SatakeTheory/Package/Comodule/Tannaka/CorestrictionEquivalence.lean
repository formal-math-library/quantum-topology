import Canon.Lemmas.SatakeTheory.Package.Comodule.Tannaka.Forgetful
import Canon.Lemmas.SatakeTheory.Package.Comodule.Tannaka.FunctorReconstruction

/-!
# Corestrictions that are equivalences of categories

Corestriction along a map of coalgebras `f` is an equivalence of the categories of
finite-dimensional comodules exactly when `f` is bijective. For affine groups: a homomorphism along
which restriction of representations is an equivalence is an isomorphism.

* `FDComod.bijective_of_isEquivalence_corestrict`, `FDComod.isEquivalence_corestrict`.
-/

open scoped TensorProduct

open CategoryTheory

universe u v w

noncomputable section

namespace SatakePackage.FDComod

open _root_.FDComod

variable {k : Type u} {A : Type v} {B : Type w} [Field k] [AddCommGroup A] [Module k A]
  [Coalgebra k A] [AddCommGroup B] [Module k B] [Coalgebra k B]

/-- A map of coalgebras along which corestriction is an equivalence is bijective. -/
theorem bijective_of_isEquivalence_corestrict (f : A →ₗc[k] B) [(corestrict f).IsEquivalence] :
    Function.Bijective f := by
  let E := (corestrict f).asEquivalence
  let e : ∀ N : FDComod k B, E.inverse.obj N ≃ₗ[k] N := fun N =>
    ((forgetModule (k := k) (A := B)).mapIso (E.counitIso.app N)).toLinearEquiv
  have he : ∀ {M N : FDComod k B} (g : M ⟶ N), Hom.toLinearMap g ∘ₗ (e M).toLinearMap =
      (e N).toLinearMap ∘ₗ Hom.toLinearMap (E.inverse.map g) := fun g =>
    (congrArg Hom.toLinearMap (E.counitIso.hom.naturality g)).symm
  obtain ⟨g, hg⟩ := exists_coalgHom_of_functor E.inverse e he
  have hfg : ∀ b, f (g b) = b := fun b => sub_eq_zero.1 <|
    (Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => by
      have h : (ψ ∘ₗ f.toLinearMap) ∘ₗ g.toLinearMap = ψ := act_injective fun N => by
        refine LinearMap.ext fun x => ?_
        obtain ⟨y, rfl⟩ := (e N).surjective x
        have h1 := LinearMap.congr_fun (act_comm (ψ ∘ₗ f.toLinearMap)
          (ofHom (N := corestrictObj g N) _ (hg N))) y
        have h2 := LinearMap.congr_fun (act_comm ψ (E.counitIso.hom.app N)) y
        simp only [← act_corestrictObj g] 
        refine h1.symm.trans (Eq.trans ?_ h2)
        rw [← act_corestrictObj f]
        rfl
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun h b
  have hgf : ∀ a, g (f a) = a := fun a => sub_eq_zero.1 <|
    (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => by
      have h : (φ ∘ₗ g.toLinearMap) ∘ₗ f.toLinearMap = φ := act_injective fun M => by
        refine LinearMap.ext fun x => ?_
        let η := Hom.toLinearMap (E.unitIso.hom.app M)
        have htri : ∀ y, e (corestrictObj f M) (η y) = y := fun y =>
          LinearMap.congr_fun (congrArg Hom.toLinearMap (E.functor_unitIso_comp M)) y
        have h1 := LinearMap.congr_fun (act_comm φ
          (ofHom (N := corestrictObj g (corestrictObj f M)) _ (hg (corestrictObj f M)))) (η x)
        have h2 := LinearMap.congr_fun (act_comm φ (E.unitIso.hom.app M)) x
        rw [← act_corestrictObj f, ← act_corestrictObj g]
        calc act φ (corestrictObj g (corestrictObj f M)) x
            = act φ (corestrictObj g (corestrictObj f M)) (e (corestrictObj f M) (η x)) := by
              rw [htri]
          _ = e (corestrictObj f M) (act φ (E.inverse.obj (corestrictObj f M)) (η x)) := h1.symm
          _ = e (corestrictObj f M) (η (act φ M x)) := congrArg _ h2.symm
          _ = act φ M x := htri _
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun h a
  exact Function.bijective_iff_has_inverse.2 ⟨g, hgf, hfg⟩

/-- Corestriction along a bijective map of coalgebras is an equivalence. -/
theorem isEquivalence_corestrict (f : A →ₗc[k] B) (hf : Function.Bijective f) :
    (corestrict f).IsEquivalence := by
  let u := CoalgEquiv.ofBijective hf
  have hsymm : ∀ φ : A →ₗ[k] k,
      (φ ∘ₗ (u.symm : B →ₗc[k] A).toLinearMap) ∘ₗ f.toLinearMap = φ :=
    fun φ => LinearMap.ext fun a => congrArg φ (u.symm_apply_apply a)
  refine
    { faithful := ⟨fun h => hom_ext (congrArg (Hom.toLinearMap (A := B)) h)⟩
      full := ⟨fun {M N} g => ?_⟩
      essSurj := ⟨fun N => ?_⟩ }
  · refine ⟨ofHom (M := M) (N := N) (Hom.toLinearMap (A := B) g)
      (mem_homSubmodule_of_forall_act_comm _ fun φ => ?_),
      hom_ext rfl⟩
    have h := act_comm (A := B) (φ ∘ₗ (u.symm : B →ₗc[k] A).toLinearMap)
      (M := corestrictObj f M) (N := corestrictObj f N) g
    rw [← hsymm φ]
    rw [act_corestrictObj, act_corestrictObj] at h
    exact h
  · let M := corestrictObj (u.symm : B →ₗc[k] A) N
    refine ⟨M, ⟨isoOfBijective (ofHom (M := corestrictObj f M) (N := N) LinearMap.id
      (mem_homSubmodule_of_forall_act_comm _ fun ψ => ?_)) Function.bijective_id⟩⟩
    rw [act_corestrictObj, act_corestrictObj, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.comp_assoc]
    exact congrArg (act · N) (LinearMap.ext fun b => congrArg ψ (u.apply_symm_apply b))

end SatakePackage.FDComod
