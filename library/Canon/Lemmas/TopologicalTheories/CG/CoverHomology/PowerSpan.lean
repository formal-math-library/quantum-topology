/-
Spans of translates over a power of the shift, and their transport.
-/
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.RationalSpan
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CyclicSpan

/-!
# Spans for the power of the shift and along equivariant maps

A bound by the translates of `b` classes under a shift gives one by those of `b q` classes under
its `q`-th power.  Equivariant maps carry bounds forward.

## Main results

* `FarTopology.CG.exists_ne_zero_expand_eq_mul`: every polynomial divides one in `X ^ q`.
* `FarTopology.CG.exists_translateSpan_power`: the power of the shift.
* `FarTopology.CG.overHom_aeval_mem_translateSpan`: from a covering over an open piece.
* `FarTopology.CG.surjective_preimageHomologyMap_of_push`: pushes into a smaller set.
-/

open CategoryTheory AlgebraicTopology SingularHomology CyclicCovering CassonGordon Polynomial Set
open scoped Polynomial unitInterval

noncomputable section

namespace FarTopology.CG

/-- Every nonzero integral polynomial divides a nonzero one in `X ^ q`. -/
theorem exists_ne_zero_expand_eq_mul {F : ℤ[X]} (hF : F ≠ 0) (q : ℕ) :
    ∃ f h : ℤ[X], f ≠ 0 ∧ Polynomial.expand ℤ q f = F * h := by
  let ι := Int.castRingHom ℚ
  have hι : Function.Injective ι := Int.cast_injective
  have hg : F.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι).2 hF
  have : Module.Finite ℚ (AdjoinRoot (F.map ι)) := (AdjoinRoot.powerBasis hg).finite
  obtain ⟨G, hG, hroot⟩ := IsIntegral.of_finite ℚ (AdjoinRoot.root (F.map ι) ^ q)
  obtain ⟨hb, hhb⟩ : F.map ι ∣ Polynomial.expand ℚ q G := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, Polynomial.expand_aeval]
    exact hroot
  obtain ⟨b, hb0, hbG⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) G
  obtain ⟨c, hc0, hch⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) hb
  replace hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hb0
  replace hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hc0
  set f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) G with hfdef
  set h := IsLocalization.integerNormalization (nonZeroDivisors ℤ) hb with hhdef
  rw [algebraMap_int_eq] at hbG hch
  refine ⟨Polynomial.C c * f, Polynomial.C b * h, fun h0 => ?_, ?_⟩
  · have h1 := congrArg (Polynomial.map ι) h0
    rw [Polynomial.map_mul, hbG, Polynomial.map_C, Polynomial.map_zero, zsmul_eq_mul] at h1
    simp only [mul_eq_zero, Polynomial.C_eq_zero, eq_intCast, Int.cast_eq_zero, hc0, hb0,
      hG.ne_zero, false_or, ι] at h1
  · refine Polynomial.map_injective ι hι ?_
    rw [Polynomial.map_expand, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, hbG,
      hch, Polynomial.map_C, Polynomial.map_C, map_mul, Polynomial.expand_C, map_zsmul, hhb,
      zsmul_eq_mul, zsmul_eq_mul, ← Polynomial.C_eq_intCast, ← Polynomial.C_eq_intCast]
    simp only [eq_intCast, ι]
    ring

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- Powers of the shift on homology are shifts. -/
theorem shiftHom_deck_pow (m k : ℕ) :
    shiftHom (deck hp 1) k ^ m = shiftHom (deck hp m) k := by
  induction m with
  | zero =>
    refine AddMonoidHom.ext fun x => ?_
    show x = shiftHom (deck hp (0 : ℕ)) k x
    rw [show deck hp (0 : ℕ) = ContinuousMap.id E from
      ContinuousMap.ext fun y => zero_vadd ℤ y]
    show x = ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ))).map
      (𝟙 (TopCat.of E))).hom x
    rw [CategoryTheory.Functor.map_id]
    rfl
  | succ m ih =>
    rw [pow_succ', ih]
    refine AddMonoidHom.ext fun x => ?_
    show shiftHom (deck hp 1) k (shiftHom (deck hp m) k x) = _
    rw [shiftHom_deck_deck, add_comm]
    rfl

/-- **The power of the shift.** -/
theorem exists_translateSpan_power {Y' : Type} [TopologicalSpace Y'] {E' : Type}
    [TopologicalSpace E'] [AddAction ℤ E'] {p' : E' → Y'} (hp' : IsAddQuotientCoveringMap p' ℤ)
    {q : ℕ} (hq : q ≠ 0) (e : C(E', E)) (e' : C(E, E')) (he : ∀ x, e' (e x) = x)
    (hee' : ∀ x, e (e' x) = x) (heq : ∀ x, e ((1 : ℤ) +ᵥ x) = (q : ℤ) +ᵥ e x) {b k : ℕ} {F : ℤ[X]}
    (hF : F ≠ 0) {c : Fin b → ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)}
    (hc : ∀ x, aeval (shiftHom (deck hp 1) k) F x ∈ translateSpan hp c) :
    ∃ (f : ℤ[X]) (c' : Fin (b * q) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E')), f ≠ 0 ∧
      ∀ x, aeval (shiftHom (deck hp' 1) k) f x ∈ translateSpan hp' c' := by
  obtain ⟨f, h, hf, hfh⟩ := exists_ne_zero_expand_eq_mul hF q
  let Φ : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B], C(A, B) →
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of A)) →+
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of B)) :=
    fun g => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom g)).hom.toAddMonoidHom
  have hcomp : ∀ {A B C' : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C']
      (g : C(A, B)) (g' : C(B, C')) x, Φ g' (Φ g x) = Φ (g'.comp g) x := fun g g' x => by
    simp only [Φ, TopCat.ofHom_comp, Functor.map_comp]
    rfl
  have hid : ∀ x, Φ (ContinuousMap.id E') x = x := fun x => by
    simp only [Φ, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
    rfl
  have hj : ∀ (j : ℤ) (x : E'), e (j +ᵥ x) = (q : ℤ) * j +ᵥ e x :=
    apply_vadd_of_equivariant heq
  have heshift : ∀ x, Φ e (shiftHom (deck hp' 1) k x) = shiftHom (deck hp (q : ℕ)) k (Φ e x) :=
    fun x => by
      show Φ e (Φ (deck hp' 1) x) = Φ (deck hp _) (Φ e x)
      rw [hcomp, hcomp]
      congr 2
      exact ContinuousMap.ext heq
  let c' : Fin (b * q) → _ := fun l => Φ e' (Φ (deck hp ((finProdFinEquiv.symm l).2 : ℕ))
    (c (finProdFinEquiv.symm l).1))
  refine ⟨f, c', hf, fun x => ?_⟩
  have hmem : aeval (shiftHom (deck hp 1) k) (Polynomial.expand ℤ q f) (Φ e x) ∈
      translateSpan hp c := by
    rw [hfh, map_mul]
    exact hc _
  rw [Polynomial.expand_aeval, shiftHom_deck_pow,
    ← map_aeval_apply (s := shiftHom (deck hp' 1) k) (Φ e) heshift] at hmem
  set y := aeval (shiftHom (deck hp' 1) k) f x
  have hy : y = Φ e' (Φ e y) := by
    rw [hcomp, show e'.comp e = ContinuousMap.id E' from ContinuousMap.ext he, hid]
  rw [hy]
  refine (AddSubgroup.map_le_iff_le_comap.2 ?_ : (translateSpan hp c).map (Φ e') ≤ _)
    (AddSubgroup.mem_map_of_mem (Φ e') hmem)
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨⟨l, j⟩, rfl⟩
  have hq' : (0 : ℤ) < q := by omega
  have hr0 := Int.emod_nonneg j hq'.ne'
  have hrq := Int.emod_lt_of_pos j hq'
  refine AddSubgroup.subset_closure
    ⟨(finProdFinEquiv (l, ⟨(j % q).toNat, by omega⟩), j / q), ?_⟩
  simp only [c', Equiv.symm_apply_apply]
  show Φ (deck hp' (j / q)) (Φ e' (Φ (deck hp _) (c l))) = Φ e' (Φ (deck hp j) (c l))
  rw [hcomp, hcomp, hcomp]
  congr 2
  refine ContinuousMap.ext fun y => ?_
  show (j / q : ℤ) +ᵥ e' ((((j % q).toNat : ℕ) : ℤ) +ᵥ y) = e' (j +ᵥ y)
  rw [← he ((j / q : ℤ) +ᵥ _), hj, hee', ← add_vadd, Int.toNat_of_nonneg hr0,
    Int.mul_ediv_add_emod]

/-- **From a covering over a piece.** -/
theorem overHom_aeval_mem_translateSpan {U : Set Y} {EA YA : Type} [TopologicalSpace EA]
    [TopologicalSpace YA] [AddAction ℤ EA] {pA : EA → YA}
    (hpA : IsAddQuotientCoveringMap pA ℤ) (κ : EA ≃ₜ ↥(p ⁻¹' U))
    (hκ : ∀ x, (κ ((1 : ℤ) +ᵥ x) : E) = (1 : ℤ) +ᵥ (κ x : E)) {b k : ℕ} {F : ℤ[X]}
    {c : Fin b → ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of EA)}
    (hc : ∀ x, aeval (shiftHom (deck hpA 1) k) F x ∈ translateSpan hpA c)
    (x : preimageHomology p U k) :
    overHom p U k (aeval (shiftOver hp U k) F x) ∈ translateSpan hp fun l =>
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' U), E)).comp
          (κ : C(EA, ↥(p ⁻¹' U)))))).hom (c l) := by
  set i : C(EA, E) := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' U), E)).comp
    (κ : C(EA, ↥(p ⁻¹' U))) with hi
  let Φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of EA)) →+ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom i)).hom.toAddMonoidHom
  have hij : ∀ (j : ℤ) x, i (j +ᵥ x) = j +ᵥ i x := fun j x => by
    have h := apply_vadd_of_equivariant (f := i) (q := 1) (fun x => hκ x) j x
    rwa [one_mul] at h
  have hcommj : ∀ (j : ℤ) x, Φ (shiftHom (deck hpA j) k x) = shiftHom (deck hp j) k (Φ x) := by
    intro j x
    have e : TopCat.ofHom (deck hpA j) ≫ TopCat.ofHom i =
        TopCat.ofHom i ≫ TopCat.ofHom (deck hp j) := by
      ext y
      exact hij j y
    have h := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map f).hom x) e
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  obtain ⟨z, hz⟩ : ∃ z, Φ z = overHom p U k x := by
    have e : TopCat.ofHom (κ.symm : C(↥(p ⁻¹' U), EA)) ≫ TopCat.ofHom i = subspaceι (p ⁻¹' U) := by
      ext y
      exact congrArg Subtype.val (κ.apply_symm_apply y)
    have h := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map f).hom x) e
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact ⟨_, h⟩
  rw [map_aeval_apply (overHom p U k) (overHom_shiftOver hp U k), ← hz,
    ← map_aeval_apply (s := shiftHom (deck hpA 1) k) Φ (hcommj 1)]
  refine (AddSubgroup.map_le_iff_le_comap.2 ?_ : (translateSpan hpA c).map Φ ≤ _)
    (AddSubgroup.mem_map_of_mem Φ (hc z))
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨⟨l, j⟩, rfl⟩
  exact AddSubgroup.subset_closure ⟨(l, j), (hcommj j (c l)).symm⟩

omit [AddAction ℤ E] in
/-- **A push into a smaller set.**  If a set of the base is pushed within itself into a subset,
the homology over the subset maps onto that over the set. -/
theorem surjective_preimageHomologyMap_of_push (hc : IsCoveringMap p) {U V : Set Y} (hUV : U ⊆ V)
    (R : C(I × V, V)) (h₀ : ∀ v, R (0, v) = v) (h₁ : ∀ v, (R (1, v) : Y) ∈ U) (k : ℕ) :
    Function.Surjective (preimageHomologyMap p hUV k) := fun x => by
  have hV : IsCoveringMap (V.restrictPreimage p) := hc.restrictPreimage V
  let F : C(I × ↥(p ⁻¹' V), V) := R.comp ⟨fun q => (q.1, V.restrictPreimage p q.2),
    continuous_fst.prodMk (hV.continuous.comp continuous_snd)⟩
  have hF₀ : ∀ e, F (0, e) = V.restrictPreimage p e := fun e => h₀ _
  let L := hV.liftHomotopy F (ContinuousMap.id _) hF₀
  have hL₀ : ∀ e, L (0, e) = e := hV.liftHomotopy_zero F (ContinuousMap.id _) hF₀
  have hL₁ : ∀ e, p (L (1, e) : E) ∈ U := fun e => by
    have h := congrArg Subtype.val
      (congrFun (hV.liftHomotopy_lifts F (ContinuousMap.id _) hF₀) (1, e))
    exact (show p (L (1, e) : E) = _ from h) ▸ h₁ _
  let r : C(↥(p ⁻¹' V), ↥(p ⁻¹' U)) := ⟨fun e => ⟨(L (1, e) : E), hL₁ e⟩, by fun_prop⟩
  refine ⟨(((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom r)).hom x, ?_⟩
  have hh : (ContinuousMap.id ↥(p ⁻¹' V)).Homotopic
      ((subspaceInclusion (preimage_mono (f := p) hUV)).hom.comp r) :=
    ⟨{ toContinuousMap := L, map_zero_left := hL₀, map_one_left := fun _ => rfl }⟩
  have h := congrArg (fun φ => φ.hom x) (singularHomologyFunctor_map_eq_of_homotopic
    (ModuleCat.of ℤ ℤ) k (f := TopCat.ofHom (ContinuousMap.id ↥(p ⁻¹' V)))
    (g := TopCat.ofHom r ≫ subspaceInclusion (preimage_mono (f := p) hUV)) hh)
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply,
    Functor.map_comp] at h
  exact h.symm

end FarTopology.CG

end
