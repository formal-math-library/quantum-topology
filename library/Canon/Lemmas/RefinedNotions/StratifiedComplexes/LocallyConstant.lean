import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Frames
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The locally constant sheaves are an abelian subcategory

Over a noetherian ring the locally constant sheaves of modules with finite values on a site are
closed under kernels, cokernels and extensions.

## Main results

* `RefinedNotions.StratifiedComplexes.isLocallyConstantFinite_kernel`
* `RefinedNotions.StratifiedComplexes.isLocallyConstantFinite_cokernel`
* `RefinedNotions.StratifiedComplexes.isLocallyConstantFinite_extension`
-/

universe v₁ u₁ u

open CategoryTheory Limits Opposite

namespace RefinedNotions.StratifiedComplexes

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Type u} [CommRing R]

/-- A monomorphism of sheaves is injective on sections. -/
theorem injective_of_mono {F G : Sheaf J (ModuleCat.{u} R)} (f : F ⟶ G) [Mono f] (W : C) :
    Function.Injective (f.hom.app (op W)).hom :=
  (ModuleCat.mono_iff_injective
    ((sheafToPresheaf J _ ⋙ (evaluation _ (ModuleCat.{u} R)).obj (op W)).map f)).1 inferInstance

/-- Consecutive maps of a complex of sheaves compose to zero on sections. -/
theorem app_app_eq_zero (S : ShortComplex (Sheaf J (ModuleCat.{u} R))) {W : C}
    (s : S.X₁.obj.obj (op W)) :
    (S.g.hom.app (op W)).hom ((S.f.hom.app (op W)).hom s) = 0 :=
  congrArg (fun f => (f.hom.app (op W)).hom s) S.zero

/-- A map of sheaves takes the values of a frame locally to values of a frame. -/
theorem locally_forall_exists {F G : Sheaf J (ModuleCat.{u} R)} (φ : F ⟶ G) {V : C}
    {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    (a : M →ₗ[R] F.obj.obj (op V)) {b : N →ₗ[R] G.obj.obj (op V)} (hb : IsFrame G b) :
    Locally J V fun V' g => ∀ m, ∃ n, (φ.hom.app (op V')).hom (res F g (a m)) = res G g (b n) := by
  obtain ⟨k, x, hx⟩ := Module.Finite.exists_fin (R := R) (M := M)
  refine (Locally.forall_fin fun i =>
    hb.surj (𝟙 V) ((φ.hom.app (op V)).hom (a (x i)))).mono fun V' g hg m => ?_
  have h : Submodule.span R (Set.range x) ≤ (LinearMap.range (res G g ∘ₗ b)).comap
      ((φ.hom.app (op V')).hom ∘ₗ res F g ∘ₗ a) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := hg i
    refine ⟨n, ?_⟩
    rw [Category.comp_id] at hn
    exact hn.symm.trans (res_app φ g (a (x i))).symm
  obtain ⟨n, hn⟩ := h (hx ▸ Submodule.mem_top : m ∈ _)
  exact ⟨n, hn.symm⟩

variable [HasSheafify J (ModuleCat.{u} R)]

/-- Sections of a kernel. -/
theorem exists_of_exact {S : ShortComplex (Sheaf J (ModuleCat.{u} R))} (hS : S.Exact) [Mono S.f]
    {W : C} (t : S.X₂.obj.obj (op W)) (ht : (S.g.hom.app (op W)).hom t = 0) :
    ∃ s : S.X₁.obj.obj (op W), (S.f.hom.app (op W)).hom s = t := by
  let Γ : Sheaf J (ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
    sheafToPresheaf J _ ⋙ (evaluation _ _).obj (op W)
  have : PreservesFiniteLimits Γ := inferInstance
  have : Γ.Additive := ⟨rfl⟩
  have h := hS.map_of_mono_of_preservesKernel Γ inferInstance inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).1 h t ht

variable [J.HasSheafCompose (forget (ModuleCat.{u} R))]

/-- The kernel of a map of sheaves with frames has frames locally. -/
theorem locally_isFramed_kernel [IsNoetherianRing R]
    {S : ShortComplex (Sheaf J (ModuleCat.{u} R))} (hS : S.Exact) [Mono S.f] {V : C}
    (h₂ : IsFramed S.X₂ V) (h₃ : IsFramed S.X₃ V) :
    Locally J V fun V' _ => IsFramed S.X₁ V' := by
  obtain ⟨M, hM, a, ha⟩ := h₂
  obtain ⟨N, hN, b, hb⟩ := h₃
  refine (locally_forall_exists S.g a hb).mono fun V' g hg => ?_
  have ha' := ha.restrict g
  have hb' := hb.restrict g
  let A := res S.X₂ g ∘ₗ a
  let B := res S.X₃ g ∘ₗ b
  let f (W : C) := (S.f.hom.app (op W)).hom
  have hf (W : C) : Function.Injective (f W) := injective_of_mono S.f W
  let P : Submodule R (S.X₁.obj.obj (op V')) := (LinearMap.range A).comap (f V')
  have hP : Module.Finite R P := Module.Finite.of_injective
    (((f V').comp P.subtype).codRestrict (LinearMap.range A) fun x => x.2)
      fun x y h => Subtype.ext (hf V' (congrArg Subtype.val h))
  refine ⟨ModuleCat.of R P, hP, P.subtype, fun W k x hx => ?_, fun W k s => ?_⟩
  · obtain ⟨m, hm⟩ := x.2
    refine (ha'.inj k m ?_).imp_left fun h => Subtype.ext (hf V' ?_)
    · exact (congrArg (res S.X₂ k) hm).trans ((res_app S.f k x.1).symm.trans
        ((congrArg (f W) hx).trans (map_zero _)))
    · rw [← hm, h, map_zero]
      exact (map_zero (f V')).symm
  · refine (ha'.surj k (f W s)).mono fun W' j ⟨m, hm⟩ => ?_
    obtain ⟨n, hn⟩ := hg m
    have h0 : res S.X₃ (j ≫ k) (B n) = 0 := by
      refine (congrArg (res S.X₃ (j ≫ k)) hn.symm).trans ((res_app S.g (j ≫ k) (A m)).symm.trans ?_)
      refine (congrArg (S.g.hom.app (op W')).hom hm.symm).trans ((res_app S.g j (f W s)).trans ?_)
      exact (congrArg (res S.X₃ j) (app_app_eq_zero S s)).trans (map_zero _)
    obtain h0 | h0 := hb'.inj _ n h0
    · obtain ⟨x, hx⟩ := exists_of_exact hS (A m) (hn.trans (by rw [h0, map_zero, map_zero]))
      refine ⟨⟨x, m, hx.symm⟩, hf W' ?_⟩
      exact (res_app S.f j s).trans (hm.trans ((congrArg (res S.X₂ (j ≫ k)) hx.symm).trans
        (res_app S.f (j ≫ k) x).symm))
    · exact ⟨0, eq_of_bot _ h0 _ _⟩

variable [J.WEqualsLocallyBijective (ModuleCat.{u} R)]

/-- An epimorphism of sheaves is locally surjective. -/
theorem locally_of_epi {F G : Sheaf J (ModuleCat.{u} R)} (p : F ⟶ G) [Epi p] {W : C}
    (t : G.obj.obj (op W)) :
    Locally J W fun W' g => ∃ s : F.obj.obj (op W'), (p.hom.app (op W')).hom s = res G g t := by
  have := (Sheaf.isLocallySurjective_iff_epi' (A := ModuleCat.{u} R) p).2 inferInstance
  exact ⟨_, Presheaf.imageSieve_mem J p.hom t, fun W' g hg => hg⟩

/-- Exact sequences of sheaves are locally exact on sections. -/
theorem locally_of_exact {S : ShortComplex (Sheaf J (ModuleCat.{u} R))} (hS : S.Exact) {W : C}
    (t : S.X₂.obj.obj (op W)) (ht : (S.g.hom.app (op W)).hom t = 0) :
    Locally J W fun W' g =>
      ∃ s : S.X₁.obj.obj (op W'), (S.f.hom.app (op W')).hom s = res S.X₂ g t := by
  have h := (ShortComplex.exact_iff_epi_kernel_lift S).1 hS
  obtain ⟨x, hx⟩ := exists_of_exact (S := .mk _ _ (kernel.condition S.g))
    (ShortComplex.exact_kernel S.g) t ht
  refine (locally_of_epi (kernel.lift S.g S.f S.zero) x).mono fun W' g ⟨s, hs⟩ => ⟨s, ?_⟩
  have e := congrArg (fun f => (f.hom.app (op W')).hom s) (kernel.lift_ι S.g S.f S.zero)
  refine e.symm.trans ?_
  exact (congrArg (fun y => ((kernel.ι S.g).hom.app (op W')).hom y) hs).trans
    ((res_app (kernel.ι S.g) g x).trans (congrArg (res S.X₂ g) hx))

/-- The cokernel of a map of sheaves with frames has frames locally. -/
theorem locally_isFramed_cokernel {S : ShortComplex (Sheaf J (ModuleCat.{u} R))} (hS : S.Exact)
    [Epi S.g] {V : C} (h₁ : IsFramed S.X₁ V) (h₂ : IsFramed S.X₂ V) :
    Locally J V fun V' _ => IsFramed S.X₃ V' := by
  obtain ⟨M, hM, a, ha⟩ := h₁
  obtain ⟨N, hN, b, hb⟩ := h₂
  refine (locally_forall_exists S.f a hb).mono fun V' g hg => ?_
  have ha' := ha.restrict g
  have hb' := hb.restrict g
  let A := res S.X₁ g ∘ₗ a
  let B := res S.X₂ g ∘ₗ b
  let f (W : C) := (S.f.hom.app (op W)).hom
  let p (W : C) := (S.g.hom.app (op W)).hom
  let P : Submodule R (S.X₃.obj.obj (op V')) := LinearMap.range (p V' ∘ₗ B)
  refine ⟨ModuleCat.of R P, inferInstanceAs (Module.Finite R P), P.subtype, ?_, fun W k q => ?_⟩
  · rintro W k ⟨_, n, rfl⟩ hx
    replace hx : p W (res S.X₂ k (B n)) = 0 := (res_app S.g k (B n)).trans hx
    by_cases h0 : p V' (B n) = 0
    · exact .inl (Subtype.ext h0)
    refine .inr (Locally.bot_mem ((locally_of_exact hS _ hx).bind fun W' j ⟨s, hs⟩ =>
      (ha'.surj (j ≫ k) s).mono fun W'' i ⟨m, hm⟩ => ?_))
    obtain ⟨n', hn'⟩ := hg m
    refine (hb'.inj (i ≫ j ≫ k) (n - n') ?_).resolve_left fun h => h0 ?_
    · have h : res S.X₂ (i ≫ j ≫ k) (B n) = res S.X₂ (i ≫ j ≫ k) (B n') := by
        rw [← res_res, ← res_res, ← hs, ← res_app, hm, res_app]
        exact congrArg _ hn'
      rw [map_sub, map_sub]
      exact sub_eq_zero.2 h
    · rw [sub_eq_zero.1 h]
      exact (congrArg (p V') hn'.symm).trans (app_app_eq_zero S (A m))
  · refine (locally_of_epi S.g q).bind fun W' j ⟨t, ht⟩ =>
      (hb'.surj (j ≫ k) t).mono fun W'' i ⟨n, hn⟩ => ⟨⟨_, n, rfl⟩, ?_⟩
    rw [← res_res, ← ht, ← res_app, hn, res_app, Category.assoc]
    rfl

/-- The cokernel of a map of locally constant sheaves is locally constant. -/
theorem isLocallyConstantFinite_cokernel {F G : Sheaf J (ModuleCat.{u} R)} (φ : F ⟶ G)
    (hF : F.IsLocallyConstantFinite) (hG : G.IsLocallyConstantFinite) :
    (cokernel φ).IsLocallyConstantFinite :=
  isLocallyConstantFinite_iff.2 fun U => ((isLocallyConstantFinite_iff.1 hF U).and
    (isLocallyConstantFinite_iff.1 hG U)).bind fun _ _ h =>
      locally_isFramed_cokernel (S := .mk _ _ (cokernel.condition φ))
        (ShortComplex.exact_cokernel φ) h.1 h.2

variable [IsNoetherianRing R]

/-- An extension of sheaves with frames has frames locally. -/
theorem locally_isFramed_extension {S : ShortComplex (Sheaf J (ModuleCat.{u} R))}
    (hS : S.ShortExact) {V : C} (h₁ : IsFramed S.X₁ V) (h₃ : IsFramed S.X₃ V) :
    Locally J V fun V' _ => IsFramed S.X₂ V' := by
  obtain ⟨M, hM, a, ha⟩ := h₁
  obtain ⟨N, hN, b, hb⟩ := h₃
  have := hS.mono_f
  have := hS.epi_g
  let f (W : C) := (S.f.hom.app (op W)).hom
  let p (W : C) := (S.g.hom.app (op W)).hom
  obtain ⟨k, x, hx⟩ := Module.Finite.exists_fin (R := R) (M := N)
  let π : (Fin k → R) →ₗ[R] N := Fintype.linearCombination R x
  have hπ : Function.Surjective π := LinearMap.range_eq_top.1 (by
    rw [← hx]; exact Fintype.range_linearCombination R x)
  obtain ⟨l, y, hy⟩ := Module.Finite.exists_fin (R := R) (M := LinearMap.ker π)
  refine (Locally.forall_fin fun i => locally_of_epi S.g (b (x i))).bind fun V₁ g hg => ?_
  choose s hs using hg
  let σ : (Fin k → R) →ₗ[R] S.X₂.obj.obj (op V₁) := Fintype.linearCombination R s
  have hσ (r : Fin k → R) : p V₁ (σ r) = res S.X₃ g (b (π r)) := by
    refine LinearMap.congr_fun (f := p V₁ ∘ₗ σ) (g := res S.X₃ g ∘ₗ b ∘ₗ π)
      ((Pi.basisFun R (Fin k)).ext fun i => ?_) r
    simp only [LinearMap.comp_apply, Pi.basisFun_apply, σ, π,
      Fintype.linearCombination_apply_single, one_smul]
    exact hs i
  have hz (j : Fin l) : ∃ z, f V₁ z = σ (y j) :=
    exists_of_exact hS.exact _ ((hσ _).trans (by rw [(y j).2, map_zero, map_zero]))
  choose z hz using hz
  refine (Locally.forall_fin fun i => ha.surj g (z i)).mono fun V₂ h hm => ?_
  let A := res S.X₁ (h ≫ g) ∘ₗ a
  let B := res S.X₃ (h ≫ g) ∘ₗ b
  have ha' : IsFrame S.X₁ A := ha.restrict (h ≫ g)
  have hb' : IsFrame S.X₃ B := hb.restrict (h ≫ g)
  have hK (r : Fin k → R) (hr : π r = 0) : ∃ m, res S.X₂ h (σ r) = f V₂ (A m) := by
    have hle : Submodule.span R (Set.range y) ≤ (LinearMap.range (f V₂ ∘ₗ A)).comap
        (res S.X₂ h ∘ₗ σ ∘ₗ (LinearMap.ker π).subtype) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨m, hm⟩ := hm j
      refine ⟨m, (congrArg (f V₂) hm.symm).trans ((res_app S.f h (z j)).trans ?_)⟩
      exact congrArg (res S.X₂ h) (hz j)
    obtain ⟨m, hm⟩ := hle (hy ▸ Submodule.mem_top : (⟨r, hr⟩ : LinearMap.ker π) ∈ _)
    exact ⟨m, hm.symm⟩
  have hpσ (r : Fin k → R) : p V₂ (res S.X₂ h (σ r)) = B (π r) :=
    (res_app S.g h (σ r)).trans ((congrArg (res S.X₃ h) (hσ r)).trans (res_res S.X₃ h g _))
  let c : M × (Fin k → R) →ₗ[R] S.X₂.obj.obj (op V₂) := (f V₂ ∘ₗ A).coprod (res S.X₂ h ∘ₗ σ)
  let P := LinearMap.range c
  refine ⟨ModuleCat.of R P, inferInstanceAs (Module.Finite R P), P.subtype, ?_, fun W i t => ?_⟩
  · rintro W i ⟨_, ⟨m, r⟩, rfl⟩ h0
    have hc : c (m, r) = f V₂ (A m) + res S.X₂ h (σ r) := rfl
    have hpc : p V₂ (c (m, r)) = B (π r) := by
      rw [hc, map_add, hpσ]
      exact (congrArg (· + _) (app_app_eq_zero S (A m))).trans (zero_add _)
    have h1 : res S.X₃ i (B (π r)) = 0 := by
      rw [← hpc]
      exact (res_app S.g i _).symm.trans ((congrArg (p W) h0).trans (map_zero _))
    obtain h1 | h1 := hb'.inj i _ h1
    · obtain ⟨m', hm'⟩ := hK r h1
      have hc' : c (m, r) = f V₂ (A (m + m')) := by rw [hc, hm', map_add, map_add]
      refine (ha'.inj i (m + m') (injective_of_mono S.f W ?_)).imp_left fun h2 =>
        Subtype.ext (hc'.trans (by rw [h2, map_zero, map_zero]; rfl))
      refine (res_app S.f i _).trans ((congrArg (res S.X₂ i) hc'.symm).trans ?_)
      exact h0.trans (map_zero _).symm
    · exact .inr h1
  · refine (hb'.surj i (p W t)).bind fun W' j ⟨n, hn⟩ => ?_
    obtain ⟨r, rfl⟩ := hπ n
    obtain ⟨z', hz'⟩ := exists_of_exact hS.exact
      (res S.X₂ j t - res S.X₂ (j ≫ i) (res S.X₂ h (σ r))) (by
        rw [map_sub, sub_eq_zero]
        exact (res_app S.g j t).trans (hn.trans ((congrArg (res S.X₃ (j ≫ i)) (hpσ r)).symm.trans
          (res_app S.g (j ≫ i) _).symm)))
    refine (ha'.surj (j ≫ i) z').mono fun W'' q ⟨m, hm⟩ => ⟨⟨_, ⟨m, r⟩, rfl⟩, ?_⟩
    have h1 : res S.X₂ q (f W' z') = res S.X₂ (q ≫ j ≫ i) (f V₂ (A m)) :=
      (res_app S.f q z').symm.trans ((congrArg (f W'') hm).trans (res_app S.f (q ≫ j ≫ i) (A m)))
    have h2 : res S.X₂ j t = f W' z' + res S.X₂ (j ≫ i) (res S.X₂ h (σ r)) := by
      rw [← sub_eq_iff_eq_add]
      exact hz'.symm
    rw [← res_res, h2, map_add, h1, res_res, Category.assoc, ← map_add]
    rfl

/-- The kernel of a map of locally constant sheaves is locally constant. -/
theorem isLocallyConstantFinite_kernel {F G : Sheaf J (ModuleCat.{u} R)} (φ : F ⟶ G)
    (hF : F.IsLocallyConstantFinite) (hG : G.IsLocallyConstantFinite) :
    (kernel φ).IsLocallyConstantFinite :=
  isLocallyConstantFinite_iff.2 fun U => ((isLocallyConstantFinite_iff.1 hF U).and
    (isLocallyConstantFinite_iff.1 hG U)).bind fun _ _ h =>
      locally_isFramed_kernel (S := .mk _ _ (kernel.condition φ)) (ShortComplex.exact_kernel φ)
        h.1 h.2

/-- An extension of locally constant sheaves is locally constant. -/
theorem isLocallyConstantFinite_extension {S : ShortComplex (Sheaf J (ModuleCat.{u} R))}
    (hS : S.ShortExact) (h₁ : S.X₁.IsLocallyConstantFinite) (h₃ : S.X₃.IsLocallyConstantFinite) :
    S.X₂.IsLocallyConstantFinite :=
  isLocallyConstantFinite_iff.2 fun U => ((isLocallyConstantFinite_iff.1 h₁ U).and
    (isLocallyConstantFinite_iff.1 h₃ U)).bind fun _ _ h => locally_isFramed_extension hS h.1 h.2

end RefinedNotions.StratifiedComplexes
