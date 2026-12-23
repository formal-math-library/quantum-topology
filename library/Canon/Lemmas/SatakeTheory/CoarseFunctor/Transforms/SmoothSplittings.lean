import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.RingTheory.UniversalSplitting
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.BundleSplittings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.UniversalPoints

/-!
# Splittings and bases of vector bundles are smooth

Splittings of vector bundles, and bases, are given by maps out of smooth algebras.

## Main results

* `SatakeTheory.Transforms.hasUniversalPoints_splittings`
* `SatakeTheory.Transforms.hasUniversalPoints_bundleFrames`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct

namespace SatakeTheory.Transforms

variable {k : Type u} [CommRing k] {r : ℕ}

/-- The change of base of a splitting that is given by a linear form. -/
private theorem map_splitting_eq_iff {x a b : BundlePoint k r} (m : BundlePoint.Hom x a)
    (T : BundlePoint.Hom a b) {v : a.module} {χ : a.module →ₗ[a.base] a.base} (hv : χ v = 1)
    {w : b.module} {ψ : b.module →ₗ[b.base] b.base} (hψ : ψ w = 1) :
    (splittings k r).map T ⟨(v, LinearMap.ker χ), isCompl_span_ker hv⟩ =
        ⟨(w, LinearMap.ker ψ), isCompl_span_ker hψ⟩ ↔
      T.map v = w ∧ ∀ p, T.base.hom (χ (m.map p)) = ψ (T.map (m.map p)) := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => Subtype.ext (Prod.ext h ?_)⟩
  · have h₁ : T.map v = w := congrArg (fun s => s.1.1) h
    have h₂ : Submodule.span b.base (T.map '' LinearMap.ker χ) = LinearMap.ker ψ :=
      congrArg (fun s => s.1.2) h
    refine ⟨h₁, fun p => ?_⟩
    have h₃ : ψ (T.map (m.map p - χ (m.map p) • v)) = 0 :=
      (h₂ ▸ Submodule.subset_span ⟨_, by simp [hv], rfl⟩ : _ ∈ LinearMap.ker ψ)
    rw [map_sub, T.map_smul, map_sub, map_smul, h₁, hψ, smul_eq_mul, mul_one] at h₃
    exact (sub_eq_zero.1 h₃).symm
  · let χ' : a.module →ₛₗ[T.base.hom.toRingHom] b.base :=
      { toFun := fun z => T.base.hom (χ z)
        map_add' := by simp
        map_smul' := by simp }
    have h₁ := m.eq_top_of_forall (P := LinearMap.eqLocus χ' (ψ.comp T.semilinearMap)) h'
    have h₂ : IsCompl (Submodule.span b.base {T.map v})
        (Submodule.span b.base (T.map '' LinearMap.ker χ)) :=
      ((splittings k r).map T ⟨(v, LinearMap.ker χ), isCompl_span_ker hv⟩).2.2
    refine eq_of_le_of_inf_le_of_sup_le (z := Submodule.span b.base {w}) (Submodule.span_le.2 ?_)
      (((inf_comm _ _).trans (isCompl_span_ker hψ).2.inf_eq_bot).trans_le bot_le)
      (le_top.trans ((sup_comm _ _).trans (h ▸ h₂.sup_eq_top)).ge)
    rintro _ ⟨z, hz, rfl⟩
    have h₃ : T.base.hom (χ z) = ψ (T.map z) := (h₁ ▸ Submodule.mem_top : z ∈ _)
    exact h₃.symm.trans ((congrArg T.base.hom hz).trans (map_zero _))

/-- The maps out of the universal splitting of a vector bundle. -/
private theorem existsUnique_extend {x y : BundlePoint k r} {B : Type u} [CommRing B]
    [Algebra k B] [Algebra x.base B] [IsScalarTower k x.base B] {v : B ⊗[x.base] x.module}
    {φ : x.module →ₗ[x.base] B}
    (hu : ∀ {C : Type u} [CommRing C] [Algebra x.base C] (w : C ⊗[x.base] x.module)
      (g : x.module →ₗ[x.base] C), g.liftBaseChange C w = 1 →
        ∃! t : B →ₐ[x.base] C, t.toLinearMap.rTensor x.module v = w ∧ t.toLinearMap ∘ₗ φ = g)
    (f : BundlePoint.Hom x y) {w : y.module} {ψ : y.module →ₗ[y.base] y.base} (hψ : ψ w = 1) :
    ∃! T : BundlePoint.Hom (x.extend B) y, x.toExtend B ≫ T = f ∧ T.map v = w ∧
      ∀ p, T.base.hom (φ p) = ψ (f.map p) := by
  let := f.base.hom.toRingHom.toAlgebra
  obtain ⟨θ, hθ⟩ := f.exists_linearEquiv
  let g : x.module →ₗ[x.base] y.base :=
    { toFun := fun p => ψ (f.map p)
      map_add' := by simp
      map_smul' := fun s p => by simp [f.map_smul]; rfl }
  have hg : g.liftBaseChange y.base = ψ ∘ₗ θ.toLinearMap := by
    ext p
    simp [g, hθ]
  obtain ⟨t, ⟨h₁, h₂⟩, h₃⟩ := hu (θ.symm w) g (by rw [hg]; simp [hψ])
  have hτ {T : BundlePoint.Hom (x.extend B) y} {τ : B →ₐ[x.base] y.base}
      (h : ∀ s, T.base.hom s = τ s) (hT : x.toExtend B ≫ T = f)
      (z : B ⊗[x.base] x.module) : T.map z = θ (τ.toLinearMap.rTensor x.module z) := by
    induction z with
    | zero => exact T.map.map_zero.trans (by simp)
    | add a b ha hb => exact (T.map.map_add a b).trans (by rw [ha, hb, map_add, map_add])
    | tmul s p =>
      have h6 : T.map ((1 : B) ⊗ₜ[x.base] p) = f.map p :=
        congrArg (fun h : BundlePoint.Hom x y => h.map p) hT
      rw [tmul_eq_smul_one_tmul]
      refine (T.map_smul s _).trans ?_
      rw [h6, ← tmul_eq_smul_one_tmul, LinearMap.rTensor_tmul]
      refine Eq.trans ?_ (congrArg θ (tmul_eq_smul_one_tmul _ _).symm)
      rw [map_smul, hθ]
      exact congrArg (· • f.map p) (h s)
  have : IsScalarTower k x.base y.base := .of_algebraMap_eq fun s => (f.base.hom.commutes s).symm
  obtain ⟨T, hT, hT'⟩ := (vectorBundles k r).exists_factor (x.toExtend B) f
    (CommAlgCat.ofHom (t.restrictScalars k))
    (CommAlgCat.hom_ext (AlgHom.ext fun s => (t.commutes s).symm))
  have hT₀ (s : B) : BundlePoint.Hom.base T s = t s := congrArg (fun f => f.hom s) hT
  refine ⟨T, ⟨hT', (hτ hT₀ hT' v).trans (by rw [h₁, LinearEquiv.apply_symm_apply]),
    fun p => (hT₀ _).trans (DFunLike.congr_fun h₂ p)⟩, fun T' ⟨h, h', h''⟩ => ?_⟩
  have e := h₃ { T'.base.hom with
    commutes' := fun s => congrArg (fun h : BundlePoint.Hom x y => h.base.hom s) h }
      ⟨θ.eq_symm_apply.2 ((hτ (fun _ => rfl) h v).symm.trans h'), LinearMap.ext h''⟩
  exact (vectorBundles k r).hom_ext_of_factor (x.toExtend B) (CommAlgCat.hom_ext
    (AlgHom.ext fun s => (DFunLike.congr_fun e s).trans (hT₀ s).symm)) (h.trans hT'.symm)

variable (k r)

/-- **Splittings** of vector bundles are affine and smooth over them. -/
theorem hasUniversalPoints_splittings :
    HasUniversalPoints (smoothMaps k) (elementsProj (vectorBundles k r) (splittings k r)) := by
  refine hasUniversalPoints_elementsProj fun (x : BundlePoint k r) => ?_
  have := x.finite
  have := x.projective
  obtain ⟨B, _, _, v, φ, hB, hv, hu⟩ := Module.exists_universalSplitting x.base x.module
  let : Algebra k B := Algebra.compHom B (algebraMap k x.base)
  have : IsScalarTower k x.base B := .of_algebraMap_eq fun _ => rfl
  let χ : (x.extend B).module →ₗ[(x.extend B).base] (x.extend B).base := φ.liftBaseChange B
  refine ⟨x.extend B, x.toExtend B, ⟨(v, LinearMap.ker χ), isCompl_span_ker hv⟩,
    (RingHom.smooth_algebraMap (R := x.base) (S := B)).2 hB, fun {y : BundlePoint k r} f w => ?_⟩
  obtain ⟨⟨w, K⟩, hw, hw'⟩ := w
  obtain ⟨ψ, hψ, rfl⟩ := exists_ker_eq_of_isCompl_span hw hw'
  refine (existsUnique_congr fun (T : BundlePoint.Hom _ _) => and_congr_right fun hT => ?_).1
    (existsUnique_extend hu f hψ)
  refine Iff.trans ?_ (map_splitting_eq_iff (x.toExtend B) T hv hψ).symm
  subst hT
  refine and_congr_right fun _ => forall_congr' fun p => ?_
  have h : φ.liftBaseChange B ((1 : B) ⊗ₜ[x.base] p) = φ p :=
    (φ.liftBaseChange_tmul B 1 p).trans (one_smul _ _)
  exact iff_of_eq (congrArg (fun s => T.base.hom s = _) h.symm)

/-- **Bases** of vector bundles are affine and smooth over them. -/
theorem hasUniversalPoints_bundleFrames :
    HasUniversalPoints (smoothMaps k) (elementsProj (vectorBundles k r) (bundleFrames k r)) := by
  induction r with
  | zero =>
    refine hasUniversalPoints_elementsProj fun (x : BundlePoint k 0) => ?_
    have := x.finite
    have := x.projective
    have : Subsingleton x.module :=
      Module.rankAtStalk_eq_zero_iff_subsingleton.1 (funext x.rankAtStalk_eq)
    exact ⟨x, 𝟙 x, ⟨Fin.elim0, fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩, RingHom.Smooth.id x.base, fun f _ =>
        ⟨f, ⟨Category.id_comp f, Subtype.ext (Subsingleton.elim _ _)⟩, fun g hg =>
          (Category.id_comp g).symm.trans hg.1⟩⟩
  | succ r ih =>
    obtain ⟨t, a, ha, h⟩ := exists_isCartesian_bundleFrames k r
    exact ha ▸ (ih.of_isCartesian h).comp (hasUniversalPoints_splittings k (r + 1))

end SatakeTheory.Transforms
