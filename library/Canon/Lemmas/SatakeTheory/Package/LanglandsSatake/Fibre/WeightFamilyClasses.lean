import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightDescent

/-!
# The classes of a family on its open part

The open part of a family detects its classes when reading them at a fibre there does. Its
classes of one degree are restrictions of classes of that degree, so when the images of the
classes of the pairs reach those of the degrees that occur, every class of the family restricts
to such an image.

## Main results

* `LanglandsSatake.eq_zero_of_restrict_local`
* `LanglandsSatake.injective_restrict_comp_of_reading`
* `LanglandsSatake.restrictDModules_map_clopenProjection`
* `LanglandsSatake.exists_restrict_eq_of_readings`
* `LanglandsSatake.degreeClasses_eq_bot_of_pieces`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {V T : Over (Spec (CommRingCat.of k))} [Smooth V.hom]
  [Smooth T.hom] (j : V ⟶ T) [IsOpenImmersion j.left]

/-- **A class into a module determined on `D` vanishes when its restriction to `D` does.** -/
theorem eq_zero_of_restrict_local {D : T.left.Opens}
    (hD : ∀ W, IsAffineOpen W → IsAffineOpen (D ⊓ W)) (hj : j.left.opensRange = D)
    {O K : SheafOfModules.{u} (differentialOperatorSheaf T)} (hK : isQuasicoherentDModule T K)
    [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf T)).app K)] {m : ℕ} (a : Ext O K m)
    (h : a.mapExactFunctor (restrictDModules j) = 0) : a = 0 := by
  obtain ⟨C, g, f, hC, hgf⟩ := factorsOutside_of_restrict_local j hD hj hK le_rfl
    (U' := ⊤) (fun _ _ => trivial) a (h ▸ zero_mem (classesOutside ⊤ _ _ m))
  refine Ext.ext ?_
  rw [← hgf, eq_zero_of_supportOutside_of_isIso_unit
    (structureToDifferentialOperatorSheaf T) _ hD hK hC _ f, comp_zero, Ext.zero_hom]

/-- **The open part detects the families that a fibre there detects.** -/
theorem injective_restrict_comp_of_reading {D : T.left.Opens}
    (hD : ∀ W, IsAffineOpen W → IsAffineOpen (D ⊓ W)) (hj : j.left.opensRange = D)
    {O L K : SheafOfModules.{u} (differentialOperatorSheaf T)} (hK : isQuasicoherentDModule T K)
    [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf T)).app K)] (e : Ext L K 1)
    (he : ∀ n, Function.Injective fun x : Ext O L n => x.comp e (rfl : n + 1 = n + 1))
    {L' : SheafOfModules.{u} (differentialOperatorSheaf V)}
    (φ : (restrictDModules j).obj L ⟶ L') [IsIso φ] :
    Function.Injective fun (ξ : ∀ n, Ext O L n) n =>
      ((ξ n).mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ) (add_zero n) := by
  intro ξ ξ' h
  funext n
  refine he n (sub_eq_zero.1 (eq_zero_of_restrict_local j hD hj hK _ ?_))
  have h1 := congrArg (fun y => y.comp (Ext.mk₀ (inv φ)) (add_zero n)) (congrFun h n)
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
    Ext.comp_mk₀_id] at h1
  refine (((restrictDModules j).mapExtAddHom O K (n + 1)).map_sub _ _).trans (sub_eq_zero.2 ?_)
  simp only [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp]
  exact congrArg (fun x => x.comp (e.mapExactFunctor (restrictDModules j)) rfl) h1

omit [CharZero k] [Smooth V.hom] [Smooth T.hom] in
/-- Restriction to an open subscheme keeps what a module is zero on. -/
theorem isZeroOn_restrictDModules {M : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {A : T.left.Opens} (h : IsZeroOn M A) :
    IsZeroOn ((restrictDModules j).obj M) (j.left ⁻¹ᵁ A) := fun W hW =>
  h (j.left ''ᵁ W) (fun _ ⟨_, hy, hyx⟩ => hyx ▸ hW hy)

omit [CharZero k] [Smooth V.hom] [Smooth T.hom] in
/-- **Restriction carries the projection onto a part to that onto its inverse image.** -/
theorem restrictDModules_map_clopenProjection {W : T.left.Opens}
    (hW : IsClosed (W : Set T.left)) (M : SheafOfModules.{u} (differentialOperatorSheaf T)) :
    (restrictDModules j).map ((clopenProjection _ hW).app M) =
      (clopenProjection (differentialOperatorSheaf V) (W := j.left ⁻¹ᵁ W)
        (hW.preimage j.left.continuous)).app ((restrictDModules j).obj M) :=
  map_clopenProjection_of_isZeroOn (restrictDModules j) hW (hW.preimage j.left.continuous) M
    (isZeroOn_restrictDModules j (A := ⟨(W : Set T.left)ᶜ, hW.isOpen_compl⟩)
      (isZeroOn_extendFromOpen_of_disjoint (Opens.ext (Set.inter_compl_self _)) M))
    (isZeroOn_restrictDModules j (A := W)
      (isZeroOn_extendFromOpen_of_disjoint (Opens.ext (Set.compl_inter_self _)) M))

omit [CharZero k] in
/-- **Restriction to an open part keeps the degree of a family.** -/
theorem restrict_comp_mem_degreeClasses {O L : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {L' : SheafOfModules.{u} (differentialOperatorSheaf V)}
    (φ : (restrictDModules j).obj L ⟶ L') {e : ℤ} {ξ : ∀ n, Ext O L n}
    (hξ : ξ ∈ degreeClasses e O L) :
    (fun n => ((ξ n).mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ) (add_zero n)) ∈
      degreeClasses e ((restrictDModules j).obj O) L' := zeta% clean% by
  refine mem_degreeClasses_iff.2 (funext fun n => ?_)
  have hp : j.left ⁻¹ᵁ degreeLocus T e n = degreeLocus V e n := by
    have : SmoothOfRelativeDimension 0 j.left := inferInstance
    simpa using preimage_degreeLocus j 0 e n
  have hW := isClosed_degreeLocus (X := T) e n
  have hW' : IsClosed ((j.left ⁻¹ᵁ degreeLocus T e n : V.left.Opens) : Set V.left) :=
    hW.preimage j.left.continuous
  conv_rhs => rw [← mem_degreeClasses_iff.1 hξ]
  simp only [degreeProjection_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    restrictDModules_map_clopenProjection j hW, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, ← clopenProjection_congr hp hW']
  exact congrArg (fun f => Ext.comp _ (Ext.mk₀ f) (add_zero n))
    ((clopenProjection _ hW').naturality φ)

omit [CharZero k] in
/-- **Without pieces of degree `e` there are no classes of degree `e`**, when the pieces reach
every class. -/
theorem degreeClasses_eq_bot_of_pieces {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {A M : SheafOfModules.{u} (differentialOperatorSheaf X)} {H ι : Type*} [AddCommGroup H]
    [Module k H] (f : H →ₗ[k] ∀ n, Ext A M n) (hf : Function.Surjective f)
    (p : ι → Submodule k H) (hp : ⨆ i, p i = ⊤) (d : ι → ℤ)
    (hd : ∀ i, ∀ x ∈ p i, f x ∈ degreeClasses (d i) A M) {e : ℤ}
    (he : ∀ i, p i ≠ ⊥ → d i ≠ e) : degreeClasses e A M = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := hf y
  rw [← mem_degreeClasses_iff.1 hy]
  have hle : ⨆ i, p i ≤ LinearMap.ker (degreeProjection e A M ∘ₗ f) := iSup_le fun i z hz => by
    by_cases h0 : p i = ⊥
    · rw [h0, Submodule.mem_bot] at hz
      simp [hz]
    · exact degreeProjection_eq_zero (he i h0) (hd i z hz)
  exact hle (hp ▸ Submodule.mem_top)

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] (p : T ⟶ X)
  [SmoothOfRelativeDimension 1 p.left] (s : Γ(T.left, ⊤)) [(sliceImage p s).Additive]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  [Functor.Linear k (restrictDModules j)]

set_option maxHeartbeats 1000000 in
-- the readings are compared at each component
/-- **Every class of a family restricts to an image of classes of the pairs** when those reach
every class of the open part of the degrees that occur. -/
theorem exists_restrict_eq_of_readings {O L : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {O₁ A : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (γ : Ext O ((sliceImage p s).obj O₁) 1) (cls : Ext L ((sliceImage p s).obj A) 1)
    (hinj : ∀ n, Function.Injective fun x : Ext O L n => x.comp cls (rfl : n + 1 = n + 1))
    {H ι : Type*} [AddCommGroup H] [Module k H] (P : ι → Submodule k H) (hP : ⨆ i, P i = ⊤)
    (d : ι → ℤ) (g : H →ₗ[k] ∀ n, Ext O₁ A n) (hg : Function.Surjective g)
    (hgd : ∀ i, ∀ h ∈ P i, g h ∈ degreeClasses (d i) O₁ A)
    (f : (∀ n, Ext O L n) →ₗ[k] ∀ n, Ext O₁ A n) (hf : Function.Bijective f)
    (hread : ∀ ξ n, gysinClass (sliceImage p s) γ (add_comm 1 n) (f ξ n) = (ξ n).comp cls rfl)
    {L' : SheafOfModules.{u} (differentialOperatorSheaf V)}
    (φ : (restrictDModules j).obj L ⟶ L')
    (S : Submodule k (∀ n, Ext ((restrictDModules j).obj O) L' n))
    (hS : ∀ i, P i ≠ ⊥ → degreeClasses (d i - 1) _ L' ≤ S) (ξ : ∀ n, Ext O L n) :
    (fun n => ((ξ n).mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ) (add_zero n)) ∈ S := by
  let res : (∀ n, Ext O L n) →ₗ[k] ∀ n, Ext ((restrictDModules j).obj O) L' n :=
    { toFun := fun ξ n =>
        ((ξ n).mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ) (add_zero n)
      map_add' := fun x y => funext fun n => by simp [Ext.mapExactFunctor_add, Ext.add_comp]
      map_smul' := fun r x => funext fun n => by
        simp [Functor.mapExactFunctor_smul, Ext.smul_comp] }
  have key : ∀ i, ∀ z ∈ P i, ∀ η, f η = g z → res η ∈ S := fun i z hz η hη => by
    by_cases h0 : P i = ⊥
    · rw [h0, Submodule.mem_bot] at hz
      obtain rfl : η = 0 := hf.1 (hη.trans (by rw [hz, map_zero, map_zero]))
      rw [map_zero]
      exact zero_mem _
    · exact hS i h0 (restrict_comp_mem_degreeClasses j φ
        (mem_degreeClasses_of_reading p s γ cls (z := g z) (fun n => hη ▸ hread η n) hinj
          (hgd i z hz)))
  obtain ⟨h, hh⟩ := hg (f ξ)
  have hle : ⨆ i, P i ≤ (S.comap res).comap
      ((LinearEquiv.ofBijective f hf).symm.toLinearMap ∘ₗ g) := iSup_le fun i z hz =>
    key i z hz _ ((LinearEquiv.ofBijective f hf).apply_symm_apply (g z))
  have h1 : res ((LinearEquiv.ofBijective f hf).symm (g h)) ∈ S := hle (hP ▸ Submodule.mem_top)
  have he : (LinearEquiv.ofBijective f hf).symm (g h) = ξ :=
    hf.1 (((LinearEquiv.ofBijective f hf).apply_symm_apply (g h)).trans hh)
  rw [he] at h1
  exact h1

end SatakePackage.LanglandsSatake

end
