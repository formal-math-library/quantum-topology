import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.LocalizingCokernel
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.MayerVietoris
import Canon.Lemmas.LanglandsStatement.Semipurity.FrameExt
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OperatorRing
import Mathlib.Tactic.Clean

/-!
# The structure module from free sheaves on affine opens

A class of sheaves of left D-modules on a smooth quasi-compact separated scheme which is closed
under isomorphisms, extensions and cokernels of monomorphisms and contains the free sheaf on every
affine open with coordinates contains the structure module. Over a chart the right multiplications
by the derivations are a regular family on the free sheaf whose quotient is the extension by zero
of the functions, and Mayer–Vietoris sequences glue the charts.

## Main results

* `LanglandsSatake.prop_structureModule_of_free`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SheafOfModules LanglandsStatement

noncomputable section

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra ClassicalLanglands.opRing Abelian.hasFiniteBiproducts

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

theorem injective_of_surjective_comp {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (p : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hp : Function.Surjective p) (h : ∀ a, g (p a) = 0 → p a = 0) : Function.Injective g :=
  (injective_iff_map_eq_zero g).2 fun b hb => by
    obtain ⟨a, rfl⟩ := hp b
    exact h a hb

section Localizing

variable {U : X.left.Opens} {M Q : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] in
/-- A map of sheaves localizing on an affine open which is injective on the sections over it is
injective on the stalks at its points. -/
theorem mono_stalkAb_of_injective (hU : IsAffineOpen U)
    (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    (hQ : ((forgetAction X).obj Q).IsLocalizingOn U) (f : M ⟶ Q)
    (hf : Function.Injective (sectionsMapLinear f U)) {x : X.left} (hx : x ∈ U) :
    Mono ((stalkAb (differentialOperatorSheaf X) x).map f) := by
  let S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel f)
  have hK : IsZero ((stalkAb (differentialOperatorSheaf X) x).obj (kernel f)) := by
    refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => ?_⟩
    suffices h : ∀ t : (stalkAb (differentialOperatorSheaf X) x).obj (kernel f), t = 0 from
      (h a).trans (h b).symm
    intro t
    obtain ⟨V, hV, hxV, P, s, rfl⟩ :=
      exists_stalkGerm_eq_smul U hU (isLocalizingOn_kernel U hM hQ) hx t
    have h0 : sectionsMapLinear f U (sectionsMapLinear (kernel.ι f) U s) = 0 :=
      sectionsMapLinear_kernel_condition f U s
    have h1 : sectionsMapLinear (kernel.ι f) U s = 0 := hf (h0.trans (map_zero _).symm)
    have hs : s = 0 :=
      injective_sectionsMapLinear_kernel_ι f U (h1.trans (map_zero _).symm)
    have hz : P • restrictModule X (kernel f) hV s = 0 := by rw [hs, map_zero, smul_zero]
    exact (congrArg (stalkGerm (kernel f) V x hxV) hz).trans (map_zero _)
  exact (hS.map_of_mono_of_preservesKernel (stalkAb (differentialOperatorSheaf X) x)
    inferInstance inferInstance).mono_g (hK.eq_of_src _ _)

omit [CharZero k] in
/-- A map of sheaves localizing on an affine open, with zero stalks of the source outside it, is
a monomorphism when it is injective on the sections over the open. -/
theorem mono_of_injective (hU : IsAffineOpen U) (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    (hQ : ((forgetAction X).obj Q).IsLocalizingOn U)
    (h0 : ∀ x, x ∉ U → IsZero ((stalkAb (differentialOperatorSheaf X) x).obj M)) (f : M ⟶ Q)
    (hf : Function.Injective (sectionsMapLinear f U)) : Mono f := by
  refine Preadditive.mono_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => ?_
  by_cases hx : x ∈ U
  · have := mono_stalkAb_of_injective hU hM hQ f hf hx
    rw [← cancel_mono ((stalkAb (differentialOperatorSheaf X) x).map f), ← Functor.map_comp, hg,
      Functor.map_zero, Functor.map_zero, zero_comp]
  · exact (h0 x hx).eq_of_tgt _ _

omit [CharZero k] in
/-- The cokernel of a map of sheaves localizing on an affine open localizes there, and its
sections over the open are the quotient by the image. -/
theorem isLocalizingOn_cokernel (hU : IsAffineOpen U)
    (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    (hQ : ((forgetAction X).obj Q).IsLocalizingOn U) (f : M ⟶ Q) :
    ((forgetAction X).obj (cokernel f)).IsLocalizingOn U ∧
      Function.Surjective (sectionsMapLinear (cokernel.π f) U) ∧
      ∀ q, sectionsMapLinear (cokernel.π f) U q = 0 → ∃ m, sectionsMapLinear f U m = q := by
  let S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : (S.map (forgetAction X)).Exact := (ShortComplex.exact_cokernel f).map (forgetAction X)
  have : Epi (S.map (forgetAction X)).g := inferInstanceAs (Epi ((forgetAction X).map _))
  obtain ⟨hex, hsurj⟩ := Scheme.Modules.IsLocalizingOn.exact_sections hU hS hM hQ hU le_rfl
  exact ⟨Scheme.Modules.IsLocalizingOn.cokernel hU hS hM hQ, hsurj, fun q hq => (hex q).1 hq⟩

omit [CharZero k] in
theorem sectionsMapLinear_comp {R : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ Q)
    (g : Q ⟶ R) (s : sectionsModule X M U) :
    sectionsMapLinear (f ≫ g) U s = sectionsMapLinear g U (sectionsMapLinear f U s) :=
  rfl

omit [CharZero k] in
/-- A map to the extension by zero of a sheaf localizing on an affine open is invertible when it
is bijective on the sections over the open and the source has zero stalks outside it. -/
theorem isIso_of_bijective_sections (hU : IsAffineOpen U)
    (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    (h0 : ∀ x, x ∉ U → IsZero ((stalkAb (differentialOperatorSheaf X) x).obj M))
    (hQ : ((forgetAction X).obj Q).IsLocalizingOn U) (b : M ⟶ sectionsSupportedIn Q U)
    (hb : Function.Bijective (sectionsMapLinear (b ≫ sectionsSupportedInι Q U) U)) : IsIso b := by
  refine isIso_of_stalkAb b fun x => ?_
  by_cases hx : x ∈ U
  · have := isIso_stalkAb_sectionsSupportedInι Q hx
    have := mono_stalkAb_of_injective hU hM hQ (b ≫ sectionsSupportedInι Q U) hb.1 hx
    have := epi_stalkAb_of_surjective U hU hQ hb.2 hx
    have : IsIso ((stalkAb (differentialOperatorSheaf X) x).map (b ≫ sectionsSupportedInι Q U)) :=
      isIso_of_mono_of_epi _
    rw [Functor.map_comp] at this
    exact IsIso.of_isIso_comp_right _
      ((stalkAb (differentialOperatorSheaf X) x).map (sectionsSupportedInι Q U))
  · exact ⟨0, (h0 x hx).eq_of_src _ _, (isZero_stalkAb_sectionsSupportedIn _ hx).eq_of_src _ _⟩

end Localizing

variable (P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)))
  [P.IsClosedUnderIsomorphisms]
  (hcok : ∀ S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)), S.ShortExact →
    P S.X₁ → P S.X₂ → P S.X₃)

include hcok in
omit [CharZero k] [P.IsClosedUnderIsomorphisms] in
/-- **Quotients by a regular family.** If commuting endomorphisms of a member of the class that
localizes on an affine open and vanishes outside it are regular on the sections over the open,
then their common cokernel is in the class, localizes there and has the quotient as sections. -/
theorem exists_regular_quotient {U : X.left.Opens} (hU : IsAffineOpen U)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    (h0 : ∀ x, x ∉ U → IsZero ((stalkAb (differentialOperatorSheaf X) x).obj M)) (hP : P M)
    {n : ℕ} (f : Fin n → (M ⟶ M)) (hf : ∀ i j, f i ≫ f j = f j ≫ f i)
    (hreg : ∀ (j : Fin n) (m : sectionsModule X M U), sectionsMapLinear (f j) U m ∈
      (⨆ i : {i // i < j}, LinearMap.range (sectionsMapLinear (f i.1) U)) →
        m ∈ ⨆ i : {i // i < j}, LinearMap.range (sectionsMapLinear (f i.1) U))
    (l : ℕ) (hl : l ≤ n) :
    ∃ (Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (π : M ⟶ Q),
      P Q ∧ Epi π ∧ ((forgetAction X).obj Q).IsLocalizingOn U ∧
      (∀ x, x ∉ U → IsZero ((stalkAb (differentialOperatorSheaf X) x).obj Q)) ∧
      Function.Surjective (sectionsMapLinear π U) ∧
      (∀ m, sectionsMapLinear π U m = 0 →
        m ∈ ⨆ i : {i : Fin n // (i : ℕ) < l}, LinearMap.range (sectionsMapLinear (f i.1) U)) ∧
      (∀ i : {i : Fin n // (i : ℕ) < l}, f i.1 ≫ π = 0) ∧
      (∀ i, ∃ g : Q ⟶ Q, π ≫ g = f i ≫ π) ∧
      ∀ (T : SheafOfModules.{u} (differentialOperatorSheaf X)) (a : M ⟶ T),
        (∀ i, f i ≫ a = 0) → ∃ a' : Q ⟶ T, π ≫ a' = a := by
  induction l with
  | zero => exact ⟨M, 𝟙 M, hP, inferInstance, hM, h0, fun m => ⟨m, rfl⟩,
      fun m hm => (show m = 0 from hm) ▸ zero_mem _, fun i => absurd i.2 (by simp),
      fun i => ⟨f i, by simp⟩, fun T a _ => ⟨a, Category.id_comp a⟩⟩
  | succ l ih =>
    obtain ⟨Q, π, hPQ, hπ, hQ, hQ0, hsurj, hker, hzero, hdesc, hfac⟩ := ih (by omega)
    let j : Fin n := ⟨l, by omega⟩
    obtain ⟨g, hg⟩ := hdesc j
    have hinj : Function.Injective (sectionsMapLinear g U) := by
      refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
      obtain ⟨m, rfl⟩ := hsurj q
      rw [← sectionsMapLinear_comp, hg, sectionsMapLinear_comp] at hq
      have hm := hker _ hq
      have e : (⨆ i : {i : Fin n // i < j}, LinearMap.range (sectionsMapLinear (f i.1) U)) =
          ⨆ i : {i : Fin n // (i : ℕ) < l}, LinearMap.range (sectionsMapLinear (f i.1) U) := rfl
      have hm' := hreg j m (e ▸ hm)
      rw [e] at hm'
      refine Submodule.iSup_induction' _ (motive := fun m _ => sectionsMapLinear π U m = 0) ?_
        (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero]) hm'
      rintro i _ ⟨y, rfl⟩
      rw [← sectionsMapLinear_comp, hzero i]
      rfl
    have := mono_of_injective hU hQ hQ hQ0 g hinj
    obtain ⟨hC, hCsurj, hCker⟩ := isLocalizingOn_cokernel hU hQ hQ g
    refine ⟨cokernel g, π ≫ cokernel.π g,
      hcok (ShortComplex.mk g (cokernel.π g) (cokernel.condition g))
        { exact := ShortComplex.exact_cokernel g } hPQ hPQ,
      inferInstance, hC, fun x hx => ?_, fun c => ?_, fun m hm => ?_, fun i => ?_, fun i => ?_,
      fun T a ha => ?_⟩
    · have : Epi ((stalkAb (differentialOperatorSheaf X) x).map (cokernel.π g)) := inferInstance
      exact IsZero.of_epi ((stalkAb (differentialOperatorSheaf X) x).map (cokernel.π g)) (hQ0 x hx)
    · obtain ⟨q, rfl⟩ := hCsurj c
      obtain ⟨m, rfl⟩ := hsurj q
      exact ⟨m, rfl⟩
    · obtain ⟨q, hq⟩ := hCker _ hm
      obtain ⟨y, rfl⟩ := hsurj q
      rw [← sectionsMapLinear_comp, hg, sectionsMapLinear_comp] at hq
      have h := hker (m - sectionsMapLinear (f j) U y) (by
        rw [map_sub]
        exact sub_eq_zero.2 hq.symm)
      have hle : (⨆ i : {i : Fin n // (i : ℕ) < l},
          LinearMap.range (sectionsMapLinear (f i.1) U)) ≤
          ⨆ i : {i : Fin n // (i : ℕ) < l + 1}, LinearMap.range (sectionsMapLinear (f i.1) U) :=
        iSup_le fun i => le_iSup_of_le ⟨i.1, Nat.lt_succ_of_lt i.2⟩ le_rfl
      rw [← sub_add_cancel m (sectionsMapLinear (f j) U y)]
      exact add_mem (hle h) (Submodule.mem_iSup_of_mem
        (⟨j, Nat.lt_succ_self l⟩ : {i : Fin n // (i : ℕ) < l + 1}) ⟨y, rfl⟩)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 i.2 with h | h
      · rw [reassoc_of% hzero ⟨i.1, h⟩, zero_comp]
      · rw [show (i : Fin n) = j from Fin.ext h, ← Category.assoc, ← hg, Category.assoc,
          cokernel.condition, comp_zero]
    · obtain ⟨h, hh⟩ := hdesc i
      have hgh : g ≫ h = h ≫ g := by
        rw [← cancel_epi π, reassoc_of% hg, hh, reassoc_of% hh, hg, reassoc_of% hf j i]
      refine ⟨cokernel.map g g h h hgh, ?_⟩
      rw [Category.assoc, cokernel.π_desc, reassoc_of% hh]
    · obtain ⟨a', ha'⟩ := hfac T a ha
      refine ⟨cokernel.desc g a' ?_, by rw [Category.assoc, cokernel.π_desc, ha']⟩
      rw [← cancel_epi π, reassoc_of% hg, ha', ha j, comp_zero]

/-- A regular family transported along an equivalence: right multiplications by the lifts of a
frame, seen on a free module of rank one, are regular, and the operators killing a generator of the
trivial connection are in the left ideal they generate. -/
theorem regular_frame_transfer {R D : Type u} [CommRing R] [Ring D] {n : ℕ}
    (Φ : DifferentialFrame R D n) {M : Type u} [AddCommGroup M] [Module D M] (e : D ≃ₗ[D] M)
    (g : Fin n → (M →ₗ[D] M)) (hg : ∀ i Q, g i (e Q) = e (Q * Φ.op i)) {N : Type u}
    [AddCommGroup N] [Module D N] (ν : N) (hgen : Function.Bijective fun r : R => Φ.coeff r • ν)
    (hop : ∀ i, Φ.op i • ν = 0) :
    (∀ (j : Fin n) (m : M), g j m ∈ (⨆ i : {i // i < j}, LinearMap.range (g i.1)) →
      m ∈ ⨆ i : {i // i < j}, LinearMap.range (g i.1)) ∧
    ∀ Q : D, Q • ν = 0 → e Q ∈ ⨆ i, LinearMap.range (g i) := by
  obtain ⟨-, hk, hr⟩ := Semipurity.isRegularFamily_rightMul Φ
    (N := ModuleCat.of D N) hgen hop (1 : Equiv.Perm (Fin n))
  have hmap : ∀ i, LinearMap.range (g i) =
      (LinearMap.range (Semipurity.rightMul Φ i).hom).map e.toLinearMap := fun i => by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      obtain ⟨Q, rfl⟩ := e.surjective y
      exact ⟨_, ⟨Q, rfl⟩, (hg i Q).symm⟩
    · rintro _ ⟨_, ⟨Q, rfl⟩, rfl⟩
      exact ⟨e Q, hg i Q⟩
  refine ⟨fun j m hm => ?_, fun Q hQ => ?_⟩
  · obtain ⟨Q, rfl⟩ := e.surjective m
    simp only [hmap, ← Submodule.map_iSup] at hm ⊢
    obtain ⟨Q', hQ', he⟩ := Submodule.mem_map.1 hm
    obtain rfl : Q' = Q * Φ.op j := e.injective (he.trans (hg j Q))
    exact Submodule.mem_map_of_mem (hr j Q hQ')
  · simp only [hmap, ← Submodule.map_iSup]
    refine Submodule.mem_map_of_mem ?_
    exact (congrArg (Q ∈ ·) hk).mp (LinearMap.mem_ker.2 hQ)

/-- Over a chart the right multiplications by the derivations are regular on the free sheaf, and
the operators killing the constant function are in the left ideal they generate. -/
theorem regular_generatorMul [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    (∀ (j : Fin n) (m : sectionsModule X (freeOn (differentialOperatorSheaf X) U) U),
      sectionsMapLinear (generatorMul U ((differentialFrameOn X hU c).op j)) U m ∈
        (⨆ i : {i // i < j}, LinearMap.range
          (sectionsMapLinear (generatorMul U ((differentialFrameOn X hU c).op i.1)) U)) →
      m ∈ ⨆ i : {i // i < j}, LinearMap.range
        (sectionsMapLinear (generatorMul U ((differentialFrameOn X hU c).op i.1)) U)) ∧
    (∀ a : Γ(X.left, U), HSMul.hSMul (β := sectionsModule X (structureModule X) U)
      ((differentialFrameOn X hU c).coeff a) (1 : Γ(X.left, U)) = a) ∧
    (∀ i, HSMul.hSMul (β := sectionsModule X (structureModule X) U)
      ((differentialFrameOn X hU c).op i) (1 : Γ(X.left, U)) = 0) ∧
    ∀ R : differentialOperatorsOn X U,
      HSMul.hSMul (β := sectionsModule X (structureModule X) U) R (1 : Γ(X.left, U)) = 0 →
        R • (freeOnSection (differentialOperatorSheaf X) U :
            sectionsModule X (freeOn (differentialOperatorSheaf X) U) U) ∈
          ⨆ i : Fin n, LinearMap.range
            (sectionsMapLinear (generatorMul U ((differentialFrameOn X hU c).op i)) U) := by
  let Φ := differentialFrameOn X hU c
  let F := freeOn (differentialOperatorSheaf X) U
  let s₀ : sectionsModule X F U := freeOnSection _ U
  let f : Fin n → (F ⟶ F) := fun i => generatorMul U (Φ.op i)
  let e : differentialOperatorsOn X U ≃ₗ[differentialOperatorsOn X U] sectionsModule X F U :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ s₀)
      (bijective_smul_freeOnSection (R := differentialOperatorSheaf X) U)
  have hfe : ∀ (i : Fin n) (Q : differentialOperatorsOn X U),
      sectionsMapLinear (f i) U (e Q) = e (Q * Φ.op i) := fun i Q => by
    refine ((sectionsMapLinear (f i) U).map_smul Q s₀).trans ?_
    refine (congrArg (Q • ·) (sectionHom_app U (Φ.op i • s₀))).trans ?_
    exact smul_smul Q (Φ.op i) s₀
  let N : ModuleCat.{u} (differentialOperatorsOn X U) :=
    ModuleCat.of _ (sectionsModule X (structureModule X) U)
  let one : N := (1 : Γ(X.left, U))
  have hfun : ∀ a : Γ(X.left, U), Φ.coeff a • one = a := fun a => by
    rw [coe_differentialFrameOn_coeff]
    change restrictSections X le_rfl a * 1 = a
    rw [mul_one, restrictSections_self]
  have hop : ∀ i, Φ.op i • one = 0 := fun i => by
    have h : evalOperators X hU.isCompact (Φ.op i) = c.derivOperator i :=
      (AlgEquiv.ofBijective _ (evalOperators_bijective X hU c)).apply_symm_apply _
    change (evalOperators X hU.isCompact (Φ.op i)).1 (1 : Γ(X.left, U)) = 0
    rw [h]
    exact (c.deriv i).map_one_eq_zero
  obtain ⟨hreg, hker⟩ := regular_frame_transfer Φ e
    (fun i => sectionsMapLinear (f i) U) hfe one
    ⟨fun a b h => (hfun a).symm.trans (h.trans (hfun b)), fun a => ⟨a, hfun a⟩⟩ hop
  exact ⟨hreg, hfun, hop, fun R hR => hker R hR⟩

variable [Smooth X.hom] (hfree : ∀ {U : X.left.Opens}, IsAffineOpen U → ∀ {n : ℕ},
  CoordinateSystem k Γ(X.left, U) (Fin n) → P (freeOn (differentialOperatorSheaf X) U))

include hcok hfree in
/-- **A chart.** The extension by zero of the functions on an affine open with coordinates is in
the class. -/
theorem prop_sectionsSupportedIn_chart {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    P (sectionsSupportedIn (structureModule X) U) := zeta% clean% by
  obtain ⟨hreg, hfun, hop, hker₁⟩ := regular_generatorMul hU c
  let Φ := differentialFrameOn X hU c
  let F := freeOn (differentialOperatorSheaf X) U
  let s₀ : sectionsModule X F U := freeOnSection _ U
  let f : Fin n → (F ⟶ F) := fun i => generatorMul U (Φ.op i)
  have hf : ∀ i j, f i ≫ f j = f j ≫ f i := fun i j =>
    (generatorMul_mul U _ _).symm.trans
      ((congrArg (generatorMul U) (Φ.op_commute i j).eq).trans (generatorMul_mul U _ _))
  let e : differentialOperatorsOn X U ≃ₗ[differentialOperatorsOn X U] sectionsModule X F U :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ s₀)
      (bijective_smul_freeOnSection (R := differentialOperatorSheaf X) U)
  let one : sectionsModule X (structureModule X) U := (1 : Γ(X.left, U))
  obtain ⟨Q, π, hPQ, hπ, hQ, hQ0, hsurj, hker, hzero, -, hfac⟩ :=
    exists_regular_quotient P hcok hU (isLocalizingOn_freeOn U hU)
      (fun x hx => isZero_stalkAb_freeOn hx) (hfree hU c) f hf hreg n le_rfl
  let s : (sectionsSupportedIn (structureModule X) U).val.obj (op U) :=
    ⟨one, fun _ hy hyU => absurd hy hyU⟩
  let ι := sectionsSupportedInι (structureModule X) U
  let a : F ⟶ sectionsSupportedIn (structureModule X) U := sectionHom U s
  have hval : ∀ Q, sectionsMapLinear (a ≫ ι) U (e Q) = Q • one := fun Q =>
    ((sectionsMapLinear (a ≫ ι) U).map_smul Q s₀).trans
      (congrArg (Q • ·) (congrArg (sectionsMapLinear ι U) (sectionHom_app U s)))
  have ha : ∀ i, f i ≫ a = 0 := fun i => by
    refine (cancel_mono ι).1 ((sectionHom_ext U ?_).trans zero_comp.symm)
    refine (congrArg (sectionsMapLinear (a ≫ ι) U) (sectionHom_app U (Φ.op i • s₀))).trans ?_
    exact (hval (Φ.op i)).trans (hop i)
  obtain ⟨b, hb⟩ := hfac _ a ha
  have hO : ((forgetAction X).obj (structureModule X)).IsLocalizingOn U :=
    haveI : ((forgetAction X).obj (structureModule X)).IsQuasicoherent :=
      (DModule.structureSheaf X).property
    Scheme.Modules.isLocalizingOn_of_isAffineOpen hU
  have hbval : ∀ Q, sectionsMapLinear (b ≫ ι) U (sectionsMapLinear π U (e Q)) = Q • one :=
    fun Q => by
      refine Eq.trans ?_ (hval Q)
      exact congrArg (fun φ : F ⟶ structureModule X => sectionsMapLinear φ U (e Q))
        (show π ≫ b ≫ ι = a ≫ ι by rw [← Category.assoc, hb])
  have hbsurj : Function.Surjective (sectionsMapLinear (b ≫ ι) U) := fun y => by
    refine ⟨sectionsMapLinear π U (e (Φ.coeff (y : Γ(X.left, U)))), ?_⟩
    rw [hbval]
    exact hfun y
  have hkill : ∀ R, R • one = 0 → sectionsMapLinear π U (e R) = 0 := fun R hR' => by
    refine Submodule.iSup_induction' _ (motive := fun m _ => sectionsMapLinear π U m = 0) ?_
      (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero]) (hker₁ R hR')
    rintro i _ ⟨y, rfl⟩
    rw [← sectionsMapLinear_comp, hzero ⟨i, i.2⟩]
    rfl
  have hbinj : Function.Injective (sectionsMapLinear (b ≫ ι) U) := by
    refine injective_of_surjective_comp (sectionsMapLinear π U ∘ₗ e.toLinearMap)
      (sectionsMapLinear (b ≫ ι) U) (hsurj.comp e.surjective) fun R hR => ?_
    exact hkill R ((hbval R).symm.trans hR)
  have := isIso_of_bijective_sections hU hQ hQ0 hO b ⟨hbinj, hbsurj⟩
  exact P.prop_of_iso (asIso b) hPQ

variable (hext : ∀ S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)),
  S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)

include hcok hext in
omit [CharZero k] [Smooth X.hom] [P.IsClosedUnderIsomorphisms] in
/-- Mayer–Vietoris: a finite union of members of a family closed under intersections whose
extensions by zero are in the class is again such an open. -/
theorem prop_sectionsSupportedIn_sup (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hbot : P (sectionsSupportedIn M ⊥)) (C : Set X.left.Opens)
    (hinf : ∀ U ∈ C, ∀ V ∈ C, U ⊓ V ∈ C) (hC : ∀ U ∈ C, P (sectionsSupportedIn M U)) :
    ∀ (d : ℕ) (s : Finset X.left.Opens), s.card ≤ d → (∀ U ∈ s, U ∈ C) →
      P (sectionsSupportedIn M (s.sup id)) := by
  classical
  intro d
  induction d with
  | zero =>
    intro s hs _
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
    exact hbot
  | succ d ih =>
    intro s hs hsC
    rcases s.eq_empty_or_nonempty with rfl | ⟨U, hUs⟩
    · exact hbot
    have hcard : (s.erase U).card ≤ d := by
      have := Finset.card_erase_of_mem hUs
      omega
    have hV := ih (s.erase U) hcard fun V hV => hsC V (Finset.mem_of_mem_erase hV)
    have hUV : P (sectionsSupportedIn M (U ⊓ (s.erase U).sup id)) := by
      have e : U ⊓ (s.erase U).sup id = ((s.erase U).image (U ⊓ ·)).sup id := by
        rw [Finset.sup_inf_distrib_left, Finset.sup_image]
        rfl
      rw [e]
      refine ih _ (Finset.card_image_le.trans hcard) fun V hV => ?_
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
      exact hinf U (hsC U hUs) W (hsC W (Finset.mem_of_mem_erase hW))
    have hsum : P (sectionsSupportedIn M U ⊞ sectionsSupportedIn M ((s.erase U).sup id)) :=
      hext _ (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact (hC U (hsC U hUs)) hV
    have h := hcok _ (shortExact_mayerVietoris U ((s.erase U).sup id) M) hUV hsum
    have e : s.sup id = U ⊔ (s.erase U).sup id := by
      conv_lhs => rw [← Finset.insert_erase hUs, Finset.sup_insert]
      rfl
    rw [e]
    exact h

variable [QuasiCompact X.hom] [IsSeparated X.hom]

include hcok hext hfree in
/-- **Generation.** A class closed under extensions and cokernels of monomorphisms that contains
the zero module and the free sheaves on affine opens with coordinates contains the structure
module. -/
theorem prop_structureModule_of_free [P.ContainsZero] : P (structureModule X) := by
  classical
  let O := structureModule X
  have hbot : P (sectionsSupportedIn O ⊥) := by
    exact P.prop_of_isZero (isZero_of_stalkAb _ fun x =>
      isZero_stalkAb_sectionsSupportedIn O fun h => h)
  -- a quasi-compact open inside a chart
  have hchart : ∀ {U : X.left.Opens}, IsAffineOpen U → ∀ {n : ℕ},
      CoordinateSystem k Γ(X.left, U) (Fin n) → ∀ V ≤ U, IsCompact (V : Set X.left) →
        P (sectionsSupportedIn O V) := by
    intro U hU n c V hVU hV
    choose g hgV hxg using fun x : V => hU.exists_basicOpen_le (V := V) x (hVU x.2)
    obtain ⟨t, ht⟩ := hV.elim_finite_subcover
      (fun x : V => (X.left.basicOpen (g x) : Set X.left))
      (fun x => (X.left.basicOpen (g x)).isOpen) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxg ⟨x, hx⟩⟩
    have e : V = (t.image fun x => X.left.basicOpen (g x)).sup id := by
      refine le_antisymm (fun x hx => ?_) (Finset.sup_le fun W hW => ?_)
      · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
        exact SetLike.le_def.1 (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hy)) hxy
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hW
        exact hgV y
    rw [e]
    refine prop_sectionsSupportedIn_sup P hcok hext O hbot
      {W | ∃ g : Γ(X.left, U), W = X.left.basicOpen g} ?_ ?_ _ _ le_rfl fun W hW => ?_
    · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
      exact ⟨g * g', (X.left.basicOpen_mul g g').symm⟩
    · rintro _ ⟨g, rfl⟩
      exact prop_sectionsSupportedIn_chart P hcok hfree (hU.basicOpen g)
        (basicOpenCoordinates X hU g c)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hW
      exact ⟨_, rfl⟩
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  choose U hxU hU n hc using exists_isAffineOpen_coordinateSystem X
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.left))
    (fun x => (U x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩
  let C : Set X.left.Opens := {W | IsCompact (W : Set X.left) ∧ ∃ x, W ≤ U x}
  have h := prop_sectionsSupportedIn_sup P hcok hext O hbot C
    (fun V hV W hW => ⟨QuasiSeparatedSpace.inter_isCompact _ _ V.isOpen hV.1 W.isOpen hW.1,
      hV.2.imp fun x hx => inf_le_of_left_le hx⟩)
    (fun V ⟨hV, x, hx⟩ => hchart (hU x) (hc x).some V hx hV) _ (t.image U) le_rfl fun W hW => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hW
      exact ⟨(hU x).isCompact, x, le_rfl⟩
  have e : (t.image U).sup id = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact SetLike.le_def.1 (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hy)) hxy
  rw [e] at h
  have : IsIso (sectionsSupportedInι O ⊤) :=
    isIso_of_stalkAb _ fun x => isIso_stalkAb_sectionsSupportedInι O trivial
  exact P.prop_of_iso (asIso (sectionsSupportedInι O ⊤)) h

end SatakePackage.LanglandsSatake

end
