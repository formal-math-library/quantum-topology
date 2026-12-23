import Canon.Lemmas.RingTheory.CohenMacaulay.Grade
import Canon.Lemmas.RingTheory.RegularLocal.Depth
import Canon.Lemmas.StatementNotions.GenusOne.DepthExact
import Canon.Lemmas.StatementNotions.GenusOne.FrobeniusModules
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Modules without self-extensions

Let `B` be a Frobenius algebra over a regular ring, such that finite `B`-modules have finite
projective dimension. A finite `B`-module has no self-extensions, if its endomorphisms are
projective over the base and its depth at every prime is large.

## Main results

* `StatementNotions.GenusOne.subsingleton_ext_range_of_forall_exists`: vanishing of extensions from a
  resolution.
* `StatementNotions.GenusOne.exact_lcomp`: exactness of the maps from a resolution.
* `StatementNotions.GenusOne.subsingleton_ext_self`: modules without self-extensions.
-/

noncomputable section

universe u

open CategoryTheory Abelian RingTheory.Sequence IsLocalRing LinearMap

namespace StatementNotions.GenusOne

section Resolution

variable {B : Type u} [Ring B]

/-- Finite modules over a Noetherian ring have resolutions by finite free modules. -/
theorem exists_finiteFree_resolution [IsNoetherianRing B] (Y : Type u) [AddCommGroup Y] [Module B Y]
    [Module.Finite B Y] : ∃ (M : ℕ → ModuleCat.{u} B) (m : ∀ j, M (j + 1) →ₗ[B] M j),
      Nonempty (Y ≃ₗ[B] M 0) ∧ (∀ j, ∃ n, Nonempty (M (j + 1) ≃ₗ[B] (Fin n → B))) ∧
        Function.Surjective (m 0) ∧ ∀ j, Function.Exact (m (j + 1)) (m j) := by
  let α := {N : ModuleCat.{u} B // Module.Finite B N}
  choose n f hf using fun N : α => have := N.2; Module.Finite.exists_fin' B N.1
  let Ω (j : ℕ) : α := Nat.rec ⟨ModuleCat.of B Y, inferInstance⟩
    (fun _ N => ⟨ModuleCat.of B (ker (f N)), inferInstance⟩) j
  let M : ℕ → ModuleCat.{u} B
    | 0 => ModuleCat.of B Y
    | j + 1 => ModuleCat.of B (Fin (n (Ω j)) → B)
  let m : ∀ j, M (j + 1) →ₗ[B] M j
    | 0 => f (Ω 0)
    | j + 1 => (ker (f (Ω j))).subtype ∘ₗ f (Ω (j + 1))
  refine ⟨M, m, ⟨.refl B Y⟩, fun j => ⟨n (Ω j), ⟨.refl B _⟩⟩, hf (Ω 0), fun j => ?_⟩
  have h1 (j : ℕ) : range (m (j + 1)) = ker (f (Ω j)) := by
    change range ((ker (f (Ω j))).subtype ∘ₗ f (Ω (j + 1))) = _
    rw [range_comp, range_eq_top.2 (hf _), Submodule.map_top, Submodule.range_subtype]
  have h2 : ker (m j) = ker (f (Ω j)) := by
    cases j with
    | zero => rfl
    | succ j => exact ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _)
  exact exact_iff.2 (h2.trans (h1 j).symm)

variable {M : ℕ → ModuleCat.{u} B} {m : ∀ j, M (j + 1) →ₗ[B] M j}

/-- Extensions vanish if maps on cycles extend. -/
theorem subsingleton_ext_range_of_forall_exists (hM : ∀ j, Module.Projective B (M (j + 1)))
    (hm : ∀ j, Function.Exact (m (j + 1)) (m j)) {Y : Type u} [AddCommGroup Y] [Module B Y]
    (h : ∀ j (ψ : M (j + 2) →ₗ[B] Y), ψ ∘ₗ m (j + 2) = 0 →
      ∃ χ : M (j + 1) →ₗ[B] Y, χ ∘ₗ m (j + 1) = ψ) (k j : ℕ) :
    Subsingleton (Ext (ModuleCat.of B (range (m j))) (ModuleCat.of B Y) (k + 1)) := by
  have hS (j : ℕ) := LinearMap.shortExact_shortComplexKer (m j).surjective_rangeRestrict
  have hP (j : ℕ) : Projective (m j).rangeRestrict.shortComplexKer.X₂ :=
    (IsProjective.iff_projective _).1 (hM j)
  have hk (j : ℕ) : ker (m j).rangeRestrict = range (m (j + 1)) := by
    rw [ker_rangeRestrict, (hm j).linearMap_ker_eq]
  induction k generalizing j with
  | zero =>
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have := hP j
    obtain ⟨y, rfl⟩ := precomp_extClass_surjective_of_projective_X₂ (ModuleCat.of B Y) (hS j) 0 x
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    let p : M (j + 2) →ₗ[B] ker (m j).rangeRestrict :=
      (m (j + 1)).codRestrict _ fun z => hk j ▸ ⟨z, rfl⟩
    obtain ⟨χ, hχ⟩ := h j (φ.hom ∘ₗ p) (LinearMap.ext fun z => by
      have h1 : p (m (j + 2) z) = 0 := Subtype.ext ((hm (j + 1)).apply_apply_eq_zero z)
      exact (congrArg φ.hom h1).trans (map_zero _))
    have h2 : φ = (m j).rangeRestrict.shortComplexKer.f ≫ ModuleCat.ofHom χ :=
      ModuleCat.hom_ext (LinearMap.ext fun ⟨z, hz⟩ => by
        obtain ⟨z, rfl⟩ := hk j ▸ hz
        exact (LinearMap.congr_fun hχ z).symm)
    rw [h2, ← Ext.mk₀_comp_mk₀]
    exact (hS j).extClass_comp_assoc (h := add_comm 1 0) _
  | succ k ih =>
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have := hP j
    obtain ⟨y, rfl⟩ := precomp_extClass_surjective_of_projective_X₂ (ModuleCat.of B Y) (hS j) _ x
    have : Subsingleton (Ext (ModuleCat.of B (ker (m j).rangeRestrict)) (ModuleCat.of B Y)
        (k + 1)) := by
      rw [hk]
      exact ih (j + 1)
    rw [Subsingleton.elim y 0, map_zero]

end Resolution

section Syzygies

variable {R : Type u} [CommRing R] {S : Submonoid R}

/-- Freeness of local syzygies passes to the kernel of a map from a finite flat module. -/
theorem syzygiesFree_of_exact [IsLocalRing (Localization S)] {K P N : Type u} [AddCommGroup K]
    [Module R K] [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Flat R P]
    [AddCommGroup N] [Module R N] {ι : K →ₗ[R] P} {p : P →ₗ[R] N} (hι : Function.Injective ι)
    (hp : Function.Surjective p) (hιp : Function.Exact ι p) {e : ℕ}
    (h : Module.SyzygiesFree (Localization S) (e + 1) (LocalizedModule S N)) :
    Module.SyzygiesFree (Localization S) e (LocalizedModule S K) := by
  have : Module.Finite (Localization S) (LocalizedModule S P) :=
    Module.Finite.of_isLocalizedModule S (LocalizedModule.mkLinearMap S P)
  have : Module.Free (Localization S) (LocalizedModule S P) := Module.free_of_flat_of_isLocalRing
  let b := (Module.finBasis (Localization S) (LocalizedModule S P)).equivFun
  refine (h _ (LocalizedModule.map S p ∘ₗ b.symm.toLinearMap)
    ((LocalizedModule.map_surjective S p hp).comp b.symm.surjective)).congr
      ((LinearEquiv.ofInjective (b.toLinearMap ∘ₗ LocalizedModule.map S ι)
        (b.injective.comp (LocalizedModule.map_injective S ι hι))).trans
          (LinearEquiv.ofEq _ _ (Submodule.ext fun x => ?_))).symm
  refine Iff.trans ?_ (LocalizedModule.map_exact S ι p hιp (b.symm x)).symm
  exact exists_congr fun y => (b.eq_symm_apply).symm

/-- Modules that are free at a localisation are projective up to scalars. -/
theorem IsProjectiveUpTo.of_free [IsNoetherianRing R] {K : Type u} [AddCommGroup K] [Module R K]
    [Module.Finite R K] (h : Module.Free (Localization S) (LocalizedModule S K)) :
    IsProjectiveUpTo S R K := by
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R K
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (LocalizedModule.map S π) LinearMap.id
    (LocalizedModule.map_surjective S π hπ)
  have := Module.finitePresentation_of_finite R K
  obtain ⟨g, s, hg⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S
    (LocalizedModule.mkLinearMap S (Fin m → R))
      (σ.restrictScalars R ∘ₗ LocalizedModule.mkLinearMap S K)
  obtain ⟨t, ht⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S
    (LocalizedModule.mkLinearMap S K) (π ∘ₗ g) (s • LinearMap.id) (LinearMap.ext fun x =>
      (LocalizedModule.map_mk S π (g x) 1).symm.trans <|
        (congrArg (LocalizedModule.map S π) (LinearMap.congr_fun hg x)).trans <|
          (map_smul_of_tower (LocalizedModule.map S π) s _).trans <|
            (congrArg (s • ·) (LinearMap.congr_fun hσ _)).trans
              (map_smul_of_tower (LocalizedModule.mkLinearMap S K) s x).symm)
  exact ⟨t * s, (t * s).2, m, (t : R) • g, π, fun x => by
    rw [mul_smul]
    exact (map_smul π _ _).trans (LinearMap.congr_fun ht x)⟩

end Syzygies

/-- Maps that vanish on the kernel of a surjective map factor through it. -/
theorem exists_comp_eq_of_ker_le {B P N Y : Type*} [Ring B] [AddCommGroup P] [Module B P]
    [AddCommGroup N] [Module B N] [AddCommGroup Y] [Module B Y] {f : P →ₗ[B] N}
    (hf : Function.Surjective f) {ψ : P →ₗ[B] Y} (h : ker f ≤ ker ψ) :
    ∃ χ : N →ₗ[B] Y, χ ∘ₗ f = ψ :=
  ⟨(ker f).liftQ ψ h ∘ₗ (f.quotKerEquivOfSurjective hf).symm.toLinearMap, LinearMap.ext fun x =>
    congrArg ((ker f).liftQ ψ h) (f.quotKerEquivOfSurjective_symm_apply hf x)⟩

section Projectors

variable {R B P N : Type*} [CommRing R] {S : Submonoid R} [Ring B] [Algebra R B] [AddCommGroup P]
  [Module R P] [Module B P] [IsScalarTower R B P] [AddCommGroup N] [Module R N] [Module B N]
  [IsScalarTower R B N] {f : P →ₗ[B] N}

/-- Up to scalars there is a projector to the kernel of a map with projective image. -/
theorem IsProjectiveUpTo.exists_projector (h : IsProjectiveUpTo S B (range f)) :
    ∃ s ∈ S, ∃ r : P →ₗ[B] ker f, ∀ x : ker f, r x = s • x := by
  obtain ⟨s, hs, n, ι, π, hπ⟩ := h
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property f.rangeRestrict π
    f.surjective_rangeRestrict
  have h1 (x : P) : f (σ (ι (f.rangeRestrict x))) = s • f x :=
    congrArg Subtype.val ((LinearMap.congr_fun hσ (ι (f.rangeRestrict x))).trans (hπ _))
  let r : P →ₗ[B] P := s • LinearMap.id - σ ∘ₗ ι ∘ₗ f.rangeRestrict
  have h2 (x : P) : f (r x) = 0 := by
    change f (s • x - σ (ι (f.rangeRestrict x))) = 0
    rw [map_sub, h1, map_smul_of_tower, sub_self]
  refine ⟨s, hs, r.codRestrict _ h2, fun x => Subtype.ext ?_⟩
  have h3 : f.rangeRestrict x = 0 := Subtype.ext x.2
  change s • (x : P) - σ (ι (f.rangeRestrict x)) = s • (x : P)
  rw [h3, map_zero, map_zero, sub_zero]

variable {P' : Type*} [AddCommGroup P'] [Module B P'] {g : P' →ₗ[B] P} (hg : Function.Exact g f)

include hg

/-- In a resolution by free modules the images stay projective up to scalars. -/
theorem IsProjectiveUpTo.range_of_exact {n : ℕ} (e : P ≃ₗ[B] (Fin n → B))
    (h : IsProjectiveUpTo S B (range f)) : IsProjectiveUpTo S B (range g) := by
  obtain ⟨s, hs, r, hr⟩ := h.exists_projector
  rw [← hg.linearMap_ker_eq]
  exact ⟨s, hs, n, e.toLinearMap ∘ₗ (ker f).subtype, r ∘ₗ e.symm.toLinearMap, fun x => by simp [hr]⟩

/-- Maps on the image of `g` extend up to scalars, if the image of `f` is projective up to
scalars. -/
theorem IsProjectiveUpTo.exists_comp_eq_smul (h : IsProjectiveUpTo S B (range f)) {Y : Type*}
    [AddCommGroup Y] [Module R Y] [Module B Y] [IsScalarTower R B Y] {ψ : P' →ₗ[B] Y}
    (hψ : ker g ≤ ker ψ) : ∃ s ∈ S, ∃ χ : P →ₗ[B] Y, χ ∘ₗ g = s • ψ := by
  obtain ⟨s, hs, r, hr⟩ := h.exists_projector
  obtain ⟨ψ', rfl⟩ := exists_comp_eq_of_ker_le g.surjective_rangeRestrict
    ((ker_rangeRestrict g).trans_le hψ)
  let e := LinearEquiv.ofEq _ _ hg.linearMap_ker_eq
  refine ⟨s, hs, ψ' ∘ₗ e.toLinearMap ∘ₗ r, LinearMap.ext fun x => ?_⟩
  exact (congrArg (ψ' ∘ₗ e.toLinearMap) (hr ⟨g x, hg.apply_apply_eq_zero x⟩)).trans
    (map_smul_of_tower (ψ' ∘ₗ e.toLinearMap) s _)

end Projectors

section Sequences

variable {R C : Type*} [CommRing R] (S : Submonoid R) [AddCommGroup C] [Module R C] {rs : List R}

/-- Flat modules have the regular sequences of the ring at a localisation. -/
theorem isWeaklyRegular_localizedModule_of_flat [Module.Flat R C] (h : IsWeaklyRegular R rs) :
    IsWeaklyRegular (LocalizedModule S C) rs :=
  (isWeaklyRegular_map_algebraMap_iff (Localization S) _ rs).1 <|
    (((TensorProduct.rid R C).isWeaklyRegular_congr rs).1
      (h.isWeaklyRegular_lTensor (M₂ := C))).of_isLocalizedModule _ S
        (LocalizedModule.mkLinearMap S C)

/-- Powers of a module have its regular sequences at a localisation. -/
theorem isWeaklyRegular_localizedModule_of_equiv_pi {Y : Type*} [AddCommGroup Y] [Module R Y]
    {n : ℕ} (e : C ≃ₗ[R] (Fin n → Y)) (h : IsWeaklyRegular (LocalizedModule S Y) rs) :
    IsWeaklyRegular (LocalizedModule S C) rs := by
  let g : C →ₗ[R] Fin n → LocalizedModule S Y :=
    (LinearMap.pi fun i => LocalizedModule.mkLinearMap S Y ∘ₗ LinearMap.proj i) ∘ₗ e.toLinearMap
  have : IsLocalizedModule S g := IsLocalizedModule.of_linearEquiv_right S _ e
  exact ((IsLocalizedModule.iso S g).isWeaklyRegular_congr rs).2 <|
    ((TensorProduct.piScalarRight R R _ (Fin n)).isWeaklyRegular_congr rs).1
      (h.isWeaklyRegular_rTensor (M₂ := Fin n → R))

end Sequences

section Complex

variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {M : ℕ → Type u}
  [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)] [∀ j, Module B (M j)]
  [∀ j, IsScalarTower R B (M j)] {m : ∀ j, M (j + 1) →ₗ[B] M j}
  (hm : ∀ j, Function.Exact (m (j + 1)) (m j))

include hm

/-- Freeness of local syzygies in a resolution by finite flat modules. -/
theorem syzygiesFree_range [∀ j, Module.Finite R (M (j + 1))] [∀ j, Module.Flat R (M (j + 1))]
    {S : Submonoid R} [IsLocalRing (Localization S)] (i : ℕ) {n : ℕ}
    (h : Module.SyzygiesFree (Localization S) (n + i) (LocalizedModule S (range (m 0)))) :
    Module.SyzygiesFree (Localization S) n (LocalizedModule S (range (m i))) := by
  induction i generalizing n with
  | zero => exact h
  | succ i ih =>
    refine syzygiesFree_of_exact (ι := (range (m (i + 1))).subtype.restrictScalars R)
      (p := (m i).rangeRestrict.restrictScalars R) (Submodule.subtype_injective _)
        (m i).surjective_rangeRestrict (fun x => ?_) (ih (n := n + 1) (by rwa [Nat.add_right_comm]))
    refine (Subtype.ext_iff.trans (hm i x)).trans ?_
    simp

variable [IsNoetherianRing R] [Module.Finite R B] [Module.Projective R B]

/-- Over a Frobenius algebra the images in a resolution are projective at a prime from some degree
on, which the depth bounds. -/
theorem isProjectiveUpTo_range (τ : B →ₗ[R] R)
    (hτ : ∀ f : B →ₗ[R] R, ∃! c : B, ∀ b, f b = τ (b * c))
    (hB : ∀ M : ModuleCat.{u} B, Module.Finite B M → ∃ n : ℕ, HasProjectiveDimensionLE M n)
    (hM : ∀ j, ∃ n, Nonempty (M (j + 1) ≃ₗ[B] (Fin n → B))) (ξ : Ideal R) [ξ.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime ξ)] {rs : List R} {e : ℕ} (hrs : ∀ r ∈ rs, r ∈ ξ)
    (he : ξ.height ≤ (rs.length + e : ℕ))
    (h : IsWeaklyRegular (LocalizedModule ξ.primeCompl (range (m 0))) rs) {j : ℕ} (hj : e ≤ j) :
    IsProjectiveUpTo ξ.primeCompl B (range (m j)) := by
  choose n b using hM
  have hfin (j : ℕ) : Module.Finite R (M (j + 1)) :=
    .equiv ((b j).some.restrictScalars R).symm
  have hflat (j : ℕ) : Module.Flat R (M (j + 1)) :=
    .of_linearEquiv (((b j).some.restrictScalars R).trans
      (DFinsupp.linearEquivFunOnFintype (M := fun _ : Fin (n j) => B)).symm)
  have hrange (j : ℕ) : Module.Finite R (range (m j)) :=
    .of_surjective ((m j).rangeRestrict.restrictScalars R) (m j).surjective_rangeRestrict
  induction j, hj using Nat.le_induction with
  | base =>
    have h1 := IsRegularLocalRing.syzygiesFree_of_isWeaklyRegular (R := Localization.AtPrime ξ)
      (M := LocalizedModule ξ.primeCompl (range (m 0)))
      (rs := rs.map (algebraMap R (Localization.AtPrime ξ))) (e := e) (fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ ξ r).2 (hrs r hr))
      ((isWeaklyRegular_map_algebraMap_iff _ _ rs).2 h) (by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height ξ, List.length_map]
        exact_mod_cast he)
    have h2 := syzygiesFree_range hm (S := ξ.primeCompl) e (n := 0) (by rwa [zero_add])
    have : IsNoetherianRing B := isNoetherian_of_tower R inferInstance
    have : Module.Finite B (range (m e)) := .of_restrictScalars_finite R B _
    obtain ⟨n, hn⟩ := hB (ModuleCat.of B (range (m e))) this
    exact .of_frobenius τ hτ hn (.of_free h2)
  | succ j _ ih => exact ih.range_of_exact (hm j) (b j).some

/-- The maps from a resolution to a module form an exact complex, if the depth at every prime is
large. -/
theorem exact_lcomp (hR : ∀ ξ : Ideal R, ∀ [ξ.IsPrime], IsRegularLocalRing (Localization.AtPrime ξ))
    (τ : B →ₗ[R] R) (hτ : ∀ f : B →ₗ[R] R, ∃! c : B, ∀ b, f b = τ (b * c))
    (hB : ∀ M : ModuleCat.{u} B, Module.Finite B M → ∃ n : ℕ, HasProjectiveDimensionLE M n)
    (hM : ∀ j, ∃ n, Nonempty (M (j + 1) ≃ₗ[B] (Fin n → B))) (h0 : Function.Surjective (m 0))
    {Y : Type u} [AddCommGroup Y] [Module R Y] [Module B Y] [IsScalarTower R B Y]
    [Module.Projective R (Y →ₗ[B] Y)] (ε : Y ≃ₗ[B] M 0)
    (hY : ∀ (ξ : Ideal R) [ξ.IsPrime], ∃ e : ℕ, (e = 0 ∨ (2 * e + 1 : ℕ) ≤ ξ.height) ∧
      ∃ rs : List R, (∀ r ∈ rs, r ∈ ξ) ∧ ξ.height ≤ (rs.length + e : ℕ) ∧
        IsWeaklyRegular (LocalizedModule ξ.primeCompl Y) rs) (i : ℕ) :
    Function.Exact (lcomp R Y (m i)) (lcomp R Y (m (i + 1))) := by
  refine exact_of_isWeaklyRegular (C := fun i => M i →ₗ[B] Y) (fun i => lcomp R Y (m i))
    (lcomp_injective_of_surjective _ h0) (fun i x => LinearMap.ext fun y =>
      (congrArg x ((hm i).apply_apply_eq_zero y)).trans (map_zero x)) (fun ξ hξ => ?_) i
  obtain ⟨e, he, rs, hrs, hlen, hreg⟩ := hY ξ
  have := hR ξ
  have hreg' : IsWeaklyRegular (LocalizedModule ξ.primeCompl (range (m 0))) rs :=
    isWeaklyRegular_localizedModule_of_equiv_pi _
      (((ε.trans (LinearEquiv.ofTop _ (range_eq_top.2 h0)).symm).restrictScalars R).symm.trans
        (LinearEquiv.funUnique (Fin 1) R Y).symm) hreg
  have hlocal (i : ℕ) (hi : i = 0 ∨ e < i) (x : M (i + 1) →ₗ[B] Y)
      (hx : lcomp R Y (m (i + 1)) x = 0) : ∃ s ∉ ξ, ∃ y, lcomp R Y (m i) y = s • x := by
    have hker : ker (m i) ≤ ker x := (hm i).linearMap_ker_eq.trans_le (range_le_ker_iff.2 hx)
    cases i with
    | zero =>
      obtain ⟨y, hy⟩ := exists_comp_eq_of_ker_le h0 hker
      exact ⟨1, ξ.one_notMem, y, hy.trans (one_smul R x).symm⟩
    | succ j =>
      exact (isProjectiveUpTo_range hm τ hτ hB hM ξ hrs hlen hreg'
        (by omega : e ≤ j)).exists_comp_eq_smul (hm j) hker
  obtain rfl | hpos := e.eq_zero_or_pos
  · exact ⟨0, fun i _ => hlocal i i.eq_zero_or_pos, fun i hi => absurd hi i.not_lt_zero⟩
  · replace he := he.resolve_left hpos.ne'
    refine ⟨e + 2, fun i hi => hlocal i (.inr (by omega)), fun i hi => ?_⟩
    cases i with
    | zero =>
      obtain ⟨rs', hrs', hlen', hreg'⟩ := IsRegularLocalRing.exists_isWeaklyRegular_of_le_height hR
        (J := ξ) (n := e + 2) fun q _ hq =>
          (Nat.cast_le.2 (by omega : e + 2 ≤ 2 * e + 1)).trans (he.trans (Ideal.height_mono hq))
      have : Module.Projective R (M 0 →ₗ[B] Y) := .of_equiv (ε.congrLeft Y R)
      exact ⟨rs', hrs', by omega, isWeaklyRegular_localizedModule_of_flat _ hreg'⟩
    | succ j =>
      obtain ⟨n, ⟨b⟩⟩ := hM j
      have hle : 2 * e + 1 ≤ rs.length + e := by exact_mod_cast he.trans hlen
      exact ⟨rs, hrs, by omega, isWeaklyRegular_localizedModule_of_equiv_pi _
        ((b.congrLeft Y R).trans (LinearEquiv.piRing B Y (Fin n) R)) hreg⟩

end Complex

/-- **Modules without self-extensions**: over a Frobenius algebra, a finite module has no
self-extensions, if its endomorphisms are projective over the base and its depth at every prime is
large. -/
theorem subsingleton_ext_self {R B Y : Type u} [CommRing R] [IsNoetherianRing R]
    (hR : ∀ ξ : Ideal R, ∀ [ξ.IsPrime], IsRegularLocalRing (Localization.AtPrime ξ)) [Ring B]
    [Algebra R B] [Module.Finite R B] [Module.Projective R B] (τ : B →ₗ[R] R)
    (hτ : ∀ f : B →ₗ[R] R, ∃! c : B, ∀ b, f b = τ (b * c))
    (hB : ∀ M : ModuleCat.{u} B, Module.Finite B M → ∃ n : ℕ, HasProjectiveDimensionLE M n)
    [AddCommGroup Y] [Module R Y] [Module B Y] [IsScalarTower R B Y] [Module.Finite B Y]
    [Module.Projective R (Y →ₗ[B] Y)]
    (hY : ∀ (ξ : Ideal R) [ξ.IsPrime], ∃ e : ℕ, (e = 0 ∨ (2 * e + 1 : ℕ) ≤ ξ.height) ∧
      ∃ rs : List R, (∀ r ∈ rs, r ∈ ξ) ∧ ξ.height ≤ (rs.length + e : ℕ) ∧
        IsWeaklyRegular (LocalizedModule ξ.primeCompl Y) rs) (i : ℕ) :
    Subsingleton (Ext (ModuleCat.of B Y) (ModuleCat.of B Y) (i + 1)) := by
  have : IsNoetherianRing B := isNoetherian_of_tower R inferInstance
  obtain ⟨M, m, ⟨ε⟩, hM, h0, hm⟩ := exists_finiteFree_resolution (B := B) Y
  let _ (j : ℕ) : Module R (M j) := Module.compHom (M j) (algebraMap R B)
  have _ (j : ℕ) : IsScalarTower R B (M j) := .of_algebraMap_smul fun _ _ => rfl
  have hex := exact_lcomp (M := fun j => M j) hm hR τ hτ hB hM h0 ε hY
  have := subsingleton_ext_range_of_forall_exists (Y := Y) (fun j => by
    obtain ⟨n, ⟨b⟩⟩ := hM j
    exact .of_equiv b.symm) hm (fun j ψ hψ => (hex (j + 1) ψ).1 hψ) i 0
  let e : ModuleCat.of B Y ≅ ModuleCat.of B (range (m 0)) :=
    (ε.trans (LinearEquiv.ofTop _ (range_eq_top.2 h0)).symm).toModuleIso
  refine subsingleton_of_forall_eq 0 fun x => ?_
  rw [← x.mk₀_id_comp, ← e.hom_inv_id, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Subsingleton.elim ((Ext.mk₀ e.inv).comp x (zero_add _)) 0, Ext.comp_zero]

end StatementNotions.GenusOne
