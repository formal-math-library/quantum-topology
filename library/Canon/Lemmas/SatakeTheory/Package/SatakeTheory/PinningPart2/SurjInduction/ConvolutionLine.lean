import Mathlib.RingTheory.LocalRing.Defs
import Canon.LanglandsStatement.Satake.PinnedEquivalence
import Canon.Lemmas.SatakeTheory.Package.Comodule.Tannaka.Forgetful
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightGrading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.LowestDegree

/-!
# The line of lowest classes of a product of objects of the Satake category

For a pinned equivalence `S` and irreducible representations `U`, `V`, `W` of highest weights
`θ + μ`, `θ`, `μ`, the member of `S V ⊗ S W` at a large level has at most one line of classes of
degree `-⟨θ + μ, 2ρ⟩`, and a map from that of `S U` sends every non-zero class there to a spanning
one. So a class there reaches as soon as a class of the product does.

## Main results

* `SatakeTheory.exists_component_totalPointPushforward`: classes of one degree in total cohomology.
* `SatakeTheory.exists_hom_lowestClass`: the map and the line.
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake HopfAlgebra

open scoped DirectSum

namespace SatakePackage.SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

section General

variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [HasExt.{u} C] (O : ℕ → C)

/-- The sum over the degrees of the products of the extensions of a family of objects. -/
abbrev extSum (k : Type u) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [HasExt.{u} C] (O : ℕ → C) (e : ℤ) : C ⥤ ModuleCat.{u} k :=
  moduleProduct fun n => IntExt.functor k (O n) ((n : ℤ) + e)

open Classical in
/-- The extensions of one member of a family of objects in one degree lie in the sum. -/
theorem exists_component_integerSum {T : C ⥤ ModuleCat.{u} k} {G : T.Grading ℤ}
    (hT : T = Functor.integerSum (extSum k O))
    (hG : HEq G (Functor.integerSumGrading (extSum k O))) {e : ℤ} {n s : ℕ}
    (hs : (s : ℤ) = n + e) :
    ∃ ι : ∀ M, Abelian.Ext (O n) M s →ₗ[k] T.obj M, (∀ M, Function.Injective (ι M)) ∧
      (∀ M v, ι M v ∈ G.part M e) ∧
      ∀ {M N} (g : M ⟶ N) v, (T.map g).hom (ι M v) =
        ι N (v.comp (Abelian.Ext.mk₀ g) (add_zero s)) := by
  subst hT
  obtain rfl := eq_of_heq hG
  have hm : ∀ m : { m : ℕ // (m : ℤ) = (n : ℤ) + e }, s = m.1 := fun m => by have := m.2; omega
  let a : ∀ M, Abelian.Ext (O n) M s →ₗ[k] IntExt (O n) M ((n : ℤ) + e) := fun M =>
    { toFun := fun v m => v.comp (Abelian.Ext.mk₀ (𝟙 M))
        (show s + 0 = m.1 by have := hm m; omega)
      map_add' := fun v w => funext fun m => Abelian.Ext.add_comp _ _ _ _
      map_smul' := fun c v => funext fun m => Abelian.Ext.smul_comp _ _ _ _ }
  let b : ∀ M, Abelian.Ext (O n) M s →ₗ[k] (extSum k O e).obj M := fun M =>
    (LinearMap.single k (fun n' : ℕ => IntExt (O n') M ((n' : ℤ) + e)) n).comp (a M)
  have hb : ∀ M v, b M v n = a M v := fun M v => Pi.single_eq_same _ _
  have hb0 : ∀ M v (n' : ℕ), n' ≠ n → b M v n' = 0 := fun M v n' h => Pi.single_eq_of_ne h _
  refine ⟨fun M => (DirectSum.lof k ℤ (fun e => ((extSum k O e).obj M : Type u)) e).comp
    (b M), fun M v w h => ?_, fun M v => ⟨b M v, rfl⟩, fun {M N} g v => ?_⟩
  · have h₁ := congrArg (fun x => x n)
      (DirectSum.of_injective (β := fun e => ((extSum k O e).obj M : Type u)) e h)
    have h₂ := congrFun ((hb M v).symm.trans (h₁.trans (hb M w))) ⟨s, hs⟩
    simpa [a] using h₂
  · refine (DirectSum.lmap_lof (R := k)
      (fun e => ((extSum k O e).map g).hom) e (b M v)).trans (congrArg _ ?_)
    funext n'
    funext m
    show (b M v n' m).comp (Abelian.Ext.mk₀ g) (add_zero m.1) = b N _ n' m
    rcases eq_or_ne n' n with rfl | hne
    · rw [hb, hb]
      simp [a, Abelian.Ext.comp_assoc_of_third_deg_zero]
    · rw [hb0 M v n' hne, hb0 N _ n' hne]
      exact Abelian.Ext.zero_comp _ _ _ _ _

open StableSystemCat in
/-- A map of systems injective on a descended functor is injective on what the functors at the
levels contain. -/
theorem eq_zero_of_injective_descend {R : Type*} [CommRing R] {C : ℕ → Type*}
    [∀ n, Category* (C n)] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
    {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
    (H : ∀ n, C n ⥤ ModuleCat.{u} k) (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)) [∀ n, IsIso (τ n)]
    {D : Type*} [Category* D] (G : D ⥤ StableSystemCat R F) {K : D ⥤ ModuleCat.{u} k}
    (hK : K = G ⋙ descend (R := R) H τ) {A B : D} {i : A ⟶ B}
    (hi : Function.Injective (K.map i).hom)
    (f : StableSystem.compatibleFamilies R (G.obj A) (G.obj B)) (hfi : germ f = G.map i) {n : ℕ}
    (hf : StableSystem.CompatibleFrom (G.obj A) (G.obj B) n f.1)
    (hA : StableSystem.start (G.obj A) ≤ n) (hB : StableSystem.start (G.obj B) ≤ n)
    {E : C n → Type*} [∀ M, AddCommGroup (E M)] [∀ M, Module k (E M)]
    {ι : ∀ M, E M →ₗ[k] (H n).obj M} (hι : ∀ M, Function.Injective (ι M))
    {c : ∀ {M N}, (M ⟶ N) → E M → E N}
    (hc : ∀ {M N} (g : M ⟶ N) v, ((H n).map g).hom (ι M v) = ι N (c g v)) {M N : C n}
    (hM : M = StableSystem.obj (G.obj A) n) (hN : N = StableSystem.obj (G.obj B) n) {g : M ⟶ N}
    (hg : HEq g (f.1 n)) {v : E M} (h0 : c g v = 0) : v = 0 := by
  subst hK hM hN
  obtain rfl := eq_of_heq hg
  refine hι _ ((bijective_levelPrecomp H τ G A hA).1 (hi ?_))
  rw [map_levelPrecomp H τ G i f hfi hf hA hB, hc, h0]
  simp only [map_zero]

end General

/-- The classes of degree `n + e` on the part of dimension `n` inside the total cohomology. -/
theorem exists_component_totalPointPushforward {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] {e : ℤ} {n s : ℕ}
    (hs : (s : ℤ) = n + e) :
    ∃ ι : ∀ M, Abelian.Ext (structureModuleOfDim X n) M s →ₗ[k] (totalPointPushforward X).obj M,
      (∀ M, Function.Injective (ι M)) ∧
      (∀ M v, ι M v ∈ (totalPointPushforwardGrading X).part M e) ∧
      ∀ {M N} (g : M ⟶ N) v, ((totalPointPushforward X).map g).hom (ι M v) =
        ι N (v.comp (Abelian.Ext.mk₀ g) (add_zero s)) :=
  exists_component_integerSum (structureModuleOfDim X) (T := totalPointPushforward X)
    (G := totalPointPushforwardGrading X) rfl HEq.rfl hs

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hGd : IsReductive k Hd) {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)}
  (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  (wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ))
  (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
    (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
    S β)

include hG hγ hwt hS in
omit [ConnectedSpace (PrimeSpectrum Hd)] in
/-- A degree with one weight goes into that weight space. -/
theorem map_cohomologyGrading_le_weightSpace (V : FDComod k Hd) {e : ℤ} {p : Module.Dual ℤ X}
    (hp : ∀ q : Module.Dual ℤ X, FDComod.weightSpace Pd.torus V q ≠ ⊥ → q P.twoRho = e → q = p) :
    ((ρ.cohomologyGrading P.toBorelTorus γ).part (S.obj V) e).map (β.hom.app V).hom ≤
      FDComod.weightSpace Pd.torus V p := by
  rw [← biSup_closureWeightPart_eq ρ P.toBorelTorus γ hG hγ (S.obj V) e, Submodule.map_iSup]
  refine iSup_le fun l => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hl => ?_
  have hq := hS.map_weight V l.toIntLinearMap
  rw [show l.toIntLinearMap.toAddMonoidHom = l from rfl, hwt] at hq
  rw [hq]
  by_cases h0 : FDComod.weightSpace Pd.torus V l.toIntLinearMap = ⊥
  · exact h0.le.trans bot_le
  · rw [hp _ h0 hl]
    exact le_rfl

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
include hγ in
omit [ConnectedSpace (PrimeSpectrum H)] [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided] in
/-- A map injective on cohomology is injective on the classes of each degree at a level. -/
theorem eq_zero_of_comp_eq_zero_of_injective {A B : ρ.SatakeCategory P.toBorelTorus} {f : A ⟶ B}
    (hf : Function.Injective ((ρ.cohomology P.toBorelTorus γ).map f).hom)
    (fs : StableSystem.compatibleFamilies k A.obj B.obj) (hfs : StableSystemCat.germ fs = f.hom)
    {b : ℕ} (hb : StableSystem.CompatibleFrom A.obj B.obj b fs.1)
    (hA : StableSystem.start A.obj ≤ b) (hB : StableSystem.start B.obj ≤ b) {n s : ℕ}
    (v : Abelian.Ext (structureModuleOfDim (ρ.latticeAmbient b k) n) (StableSystem.obj A.obj b) s)
    (h0 : v.comp (Abelian.Ext.mk₀ (fs.1 b)) (add_zero s) = 0) : v = 0 := by
  obtain ⟨ι, hι, -, hιn⟩ := exists_component_totalPointPushforward (ρ.latticeAmbient b k)
    (e := (s : ℤ) - n) (n := n) (s := s) (by omega)
  have := isIso_levelTransition ρ γ hγ
  exact eq_zero_of_injective_descend (fun n => totalPointPushforward (ρ.latticeAmbient n k))
    (ρ.levelTransition γ) (ρ.IsSatakeSystem P.toBorelTorus).ι (cohomology_eq_comp _ ρ γ) hf fs hfs
    hb hA hB hι (c := fun g v => v.comp (Abelian.Ext.mk₀ g) (add_zero s)) hιn rfl rfl HEq.rfl h0

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
include hG hγ hwt hS in
omit [ConnectedSpace (PrimeSpectrum Hd)] in
/-- In a degree with one weight the classes of a level inject into that weight space. -/
theorem exists_linearMap_weightSpace (V : FDComod k Hd) {A : ρ.SatakeCategory P.toBorelTorus}
    (i : A ≅ S.obj V) {p : Module.Dual ℤ X}
    (hp : ∀ q : Module.Dual ℤ X, FDComod.weightSpace Pd.torus V q ≠ ⊥ →
      q P.twoRho = p P.twoRho → q = p)
    {b : ℕ} (hA : StableSystem.start A.obj ≤ b) {n s : ℕ} (hs : (s : ℤ) = n + p P.twoRho) :
    ∃ L : Abelian.Ext (structureModuleOfDim (ρ.latticeAmbient b k) n)
        (StableSystem.obj A.obj b) s →ₗ[k] FDComod.weightSpace Pd.torus V p,
      Function.Injective L := by
  obtain ⟨ι, hι, hιe, -⟩ := exists_component_totalPointPushforward (ρ.latticeAmbient b k) hs
  refine ⟨((β.hom.app V).hom ∘ₗ ((ρ.cohomology P.toBorelTorus γ).map i.hom).hom ∘ₗ
    cohomologyLevel γ A hA ∘ₗ ι _).codRestrict _ fun x => ?_, fun x y hxy => ?_⟩
  · exact map_cohomologyGrading_le_weightSpace hG hγ wt hwt hS V hp
      (Submodule.mem_map_of_mem ((ρ.cohomologyGrading P.toBorelTorus γ).map_mem i.hom
        (cohomologyLevel_mem_cohomologyGrading ρ γ A hA _ (hιe _ x))))
  · exact hι (StableSystem.obj ((ρ.IsSatakeSystem P.toBorelTorus).ι.obj A) b)
      ((bijective_cohomologyLevel P.toBorelTorus ρ γ hγ A hA).1
        (((ρ.cohomology P.toBorelTorus γ).mapIso i).toLinearEquiv.injective
          ((β.app V).toLinearEquiv.injective (congrArg Subtype.val hxy))))

include hG hGd hdual hγ hwt hS in
/-- **The lowest classes of `S U` map to the line of those of `S V ⊗ S W`.** -/
theorem exists_hom_lowestClass {θ μ : Module.Dual ℤ X} {U V W : FDComod k Hd} [Simple U]
    [Simple V] [Simple W] (hU : Pd.IsHighestWeight U (θ + μ)) (hV : Pd.IsHighestWeight V θ)
    (hW : Pd.IsHighestWeight W μ) :
    ∃ N₁, ∀ b, N₁ ≤ b → ∀ n s : ℕ, (s : ℤ) + (θ + μ) P.twoRho = n →
      ∃ g : StableSystem.obj (S.obj U).obj b ⟶ StableSystem.obj (S.obj V ⊗ S.obj W).obj b,
        ∀ v : Abelian.Ext (structureModuleOfDim (ρ.latticeAmbient b k) n)
            (StableSystem.obj (S.obj U).obj b) s, v ≠ 0 →
          v.comp (Abelian.Ext.mk₀ g) (add_zero s) ≠ 0 ∧
          Module.finrank k (Abelian.Ext (structureModuleOfDim (ρ.latticeAmbient b k) n)
            (StableSystem.obj (S.obj V ⊗ S.obj W).obj b) s) = 1 := by
  obtain ⟨f₀, p, hf₀, hp, hrank, huniq⟩ := exists_hom_tensorObj_lowestDegree hG hGd hdual hU hV hW
  let μS := Functor.Monoidal.μIso S V W
  let f₁ : U ⟶ V ⊗ W := f₀
  let f : S.obj U ⟶ S.obj V ⊗ S.obj W := S.map f₁ ≫ μS.inv
  obtain ⟨fs, hfs⟩ := StableSystemCat.exists_germ_eq f.hom
  obtain ⟨m, hm⟩ := fs.2
  refine ⟨max m (max (StableSystem.start (S.obj U).obj)
    (StableSystem.start (S.obj V ⊗ S.obj W).obj)), fun b hb n s hs => ?_⟩
  have hA : StableSystem.start (S.obj U).obj ≤ b := by omega
  have hB : StableSystem.start (S.obj V ⊗ S.obj W).obj ≤ b := by omega
  let F := ρ.cohomology P.toBorelTorus γ
  let T := S.obj V ⊗ S.obj W
  have hFf : Function.Injective (F.map f).hom := by
    have h1 : Function.Injective (F.map (S.map f₁)).hom := by
      intro x y hxy
      have hn := β.hom.naturality f₁
      have key : ∀ z, f₁.1 ((β.hom.app U).hom z) =
          (β.hom.app (V ⊗ W)).hom ((F.map (S.map f₁)).hom z) := fun z =>
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hn) z).symm
      exact (β.app U).toLinearEquiv.injective
        (hf₀ ((key x).trans ((congrArg _ hxy).trans (key y).symm)))
    rw [Functor.map_comp]
    exact ((F.mapIso μS).symm.toLinearEquiv.injective).comp h1
  refine ⟨fs.1 b, fun v hv => ?_⟩
  have hne : v.comp (Abelian.Ext.mk₀ (fs.1 b)) (add_zero s) ≠ 0 := fun h0 => hv
    (eq_zero_of_comp_eq_zero_of_injective hγ hFf fs hfs (fun r hr => hm r (le_trans (by omega) hr))
      hA hB v h0)
  obtain ⟨L, hL⟩ := exists_linearMap_weightSpace hG hγ wt hwt hS (V.tensorObj W) μS huniq hB
    (n := n) (s := s) (by rw [hp]; omega)
  have : Module.Finite k (FDComod.weightSpace Pd.torus (V.tensorObj W) p) :=
    Module.finite_of_finrank_eq_succ hrank
  have := Module.Finite.of_injective L hL
  exact ⟨hne, le_antisymm ((LinearMap.finrank_le_finrank_of_injective hL).trans hrank.le)
    (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hne⟩)⟩

end SatakePackage.SatakeTheory

end
