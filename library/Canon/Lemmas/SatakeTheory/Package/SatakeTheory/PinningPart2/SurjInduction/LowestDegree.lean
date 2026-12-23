import Canon.Lemmas.ClassicalLanglands.Representation.StableLine
import Canon.Lemmas.LanglandsStatement.WeightParity
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.DegreeBridge
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.RepresentationStep

/-!
# The least degree of a tensor product

The degree of a weight of a representation of the dual group is its value at `2ρ`. Minus the
degree of the highest weight is the least degree of an irreducible representation, taken on one
line, so `V ⊗ W` has one line of degree `-⟨θ + μ, 2ρ⟩` for `V`, `W` of highest weights `θ`, `μ`, and
the irreducible representation of highest weight `θ + μ` maps into it injectively.

## Main results

* `RootPairing.Base.height_prod_reflection`: the element that inverts the positive roots changes
  the sign of the height.
* `SatakeTheory.exists_hom_tensorObj_lowestDegree`
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory Function HopfAlgebra Module RootPairing Finset

universe u v

namespace SatakePackage.RootPairing.Base

open _root_.RootPairing.Base

open RootPairing.Base.WeightRep (eq_zero_or_two_le_height)

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} [Fintype ι]
  [P.IsReduced] {b : P.Base}

/-- A root whose opposite is a sum of simple roots is not positive. -/
theorem not_isPos_of_neg_mem_closure {i : ι}
    (h : -P.root i ∈ AddSubmonoid.closure (P.root '' b.support)) : ¬ b.IsPos i := by
  intro hi
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have h1 := (eq_zero_or_two_le_height (b.root_mem_closure_of_isPos hi)).resolve_left (P.ne_zero i)
  have h2 := (eq_zero_or_two_le_height h).resolve_left (neg_ne_zero.2 (P.ne_zero i))
  simp only [WeightRep.height, map_neg, LinearMap.neg_apply] at h1 h2
  omega

open scoped Classical in
/-- **The element that inverts the positive roots changes the sign of the height.** -/
theorem height_prod_reflection {g : List b.support}
    (hg : ∀ i ∈ b.support, -(g.map fun j : b.support => P.reflection (j : ι)).prod (P.root i) ∈
      AddSubmonoid.closure (P.root '' b.support)) (x : X) :
    WeightRep.height b ((g.map fun j : b.support => P.reflection (j : ι)).prod x) =
      -WeightRep.height b x := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  set s := (g.map fun j : b.support => P.reflection (j : ι)).prod
  set σ := (g.map fun j : b.support => P.reflectionPerm (j : ι)).prod
  have key : ∀ (g : List b.support) (i : ι) (x : X),
      (g.map fun j : b.support => P.reflection (j : ι)).prod (P.root i) =
          P.root ((g.map fun j : b.support => P.reflectionPerm (j : ι)).prod i) ∧
        P.coroot' ((g.map fun j : b.support => P.reflectionPerm (j : ι)).prod i)
          ((g.map fun j : b.support => P.reflection (j : ι)).prod x) = P.coroot' i x := by
    intro g i x
    induction g with
    | nil => simp
    | cons a g ih =>
      simp only [List.map_cons, List.prod_cons, LinearEquiv.mul_apply, Equiv.Perm.mul_apply]
      rw [ih.1, root_reflectionPerm, coroot'_reflectionPerm_apply, P.reflection_same a,
        ih.2]
      exact ⟨rfl, rfl⟩
  have hcl : ∀ q ∈ AddSubmonoid.closure (P.root '' b.support),
      -s q ∈ AddSubmonoid.closure (P.root '' b.support) := by
    intro q hq
    induction hq using AddSubmonoid.closure_induction with
    | mem y hy => obtain ⟨i, hi, rfl⟩ := hy; exact hg i hi
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, neg_add]; exact add_mem hy hz
  have hflip : ∀ i, b.IsPos (σ i) ↔ ¬ b.IsPos i := by
    intro i
    constructor
    · intro h hi
      exact not_isPos_of_neg_mem_closure (b := b)
        ((key g i 0).1 ▸ hcl _ (b.root_mem_closure_of_isPos hi)) h
    · intro hi
      have hni := (IsPos.neg_iff_not b i).2 hi
      have hm := hcl _ (b.root_mem_closure_of_isPos hni)
      rw [RootPairing.indexNeg_neg, root_reflectionPerm, RootPairing.reflection_apply_self, map_neg,
          neg_neg,
        (key g i 0).1] at hm
      by_contra h
      refine not_isPos_of_neg_mem_closure (b := b) (i := P.reflectionPerm (σ i) (σ i)) ?_
        ((IsPos.neg_iff_not b _).2 h)
      rwa [root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
  have hsum : ∀ y : X, WeightRep.height b y = ∑ i ∈ univ.filter b.IsPos, P.coroot' i y := by
    intro y
    simp only [WeightRep.height, Base.twoRho, map_sum]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => b.isPos_flip_iff i) fun i _ => rfl
  have h1 : WeightRep.height b x = ∑ j ∈ univ.filter (fun j => ¬ b.IsPos j), P.coroot' j (s x) := by
    rw [hsum]
    exact Finset.sum_equiv σ (fun i => by simp [hflip]) fun i _ => ((key g i x).2).symm
  have h2 : WeightRep.height b (s x) +
      ∑ j ∈ univ.filter (fun j => ¬ b.IsPos j), P.coroot' j (s x) = 0 := by
    rw [hsum, Finset.sum_filter_add_sum_filter_not]
    refine Finset.sum_involution (fun i _ => P.reflectionPerm i i) (fun i _ => ?_)
      (fun i _ _ h => P.ne_zero i ?_) (fun i _ => Finset.mem_univ _)
      fun i _ => P.root.injective (by rw [root_reflectionPerm, RootPairing.reflection_apply_self,
        root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg])
    · rw [coroot'_reflectionPerm_apply, RootPairing.reflection_apply, map_sub, map_smul,
        show P.coroot' i (P.root i) = 2 from P.root_coroot_two i, smul_eq_mul]
      ring
    · have := congrArg P.root h
      rw [root_reflectionPerm, RootPairing.reflection_apply_self, neg_eq_iff_add_eq_zero, ← two_smul
          ℤ] at this
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  omega

end SatakePackage.RootPairing.Base

namespace SatakePackage.SatakeTheory

open SatakePackage.RootPairing.Base (height_prod_reflection)

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X} {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {Pd : Pinning k Hd (Module.Dual ℤ X)}

/-- **The line of least degree of `V ⊗ W`**, of degree `-⟨θ + μ, 2ρ⟩`, and a monomorphism into it
of the irreducible representation of highest weight `θ + μ`. -/
theorem exists_hom_tensorObj_lowestDegree (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P.IsDual Pd) {θ μ : Module.Dual ℤ X} {U V W : FDComod k Hd} [Simple U] [Simple V]
    [Simple W] (hU : Pd.IsHighestWeight U (θ + μ)) (hV : Pd.IsHighestWeight V θ)
    (hW : Pd.IsHighestWeight W μ) :
    ∃ (f : U ⟶ V.tensorObj W) (p : Module.Dual ℤ X), Injective f.1 ∧
      p P.twoRho = -(θ + μ) P.twoRho ∧
      finrank k (FDComod.weightSpace Pd.torus (V.tensorObj W) p) = 1 ∧
      ∀ q, FDComod.weightSpace Pd.torus (V.tensorObj W) q ≠ ⊥ → q P.twoRho = p P.twoRho →
        q = p := by
  classical
  have := hGd.1
  obtain ⟨ι, _, R, b, hR, hdeg⟩ := exists_dualBasedRootDatum_evalDegree_eq hG hdual
  obtain ⟨hred, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hGd hR
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ hR
  obtain ⟨b', T, hb', -, hT⟩ := F.exists_triangularFrame_borelLie (P := Pd.toBorelTorus)
  obtain rfl : b' = b := by
    have h : b'.support = b.support := Finset.coe_injective
      (R.root.injective.image_injective (hb'.image_support.trans hR.image_support.symm))
    cases b; cases b'; cases h; rfl
  have hh : ∀ q, Base.WeightRep.height b' q = q P.twoRho := fun q =>
    Int.cast_injective (α := k) (DFunLike.congr_fun hdeg q).symm
  obtain ⟨u, hu, hu0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hU
  obtain ⟨v, hv, hv0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hV
  obtain ⟨w, hw, hw0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hW
  obtain ⟨χ, ψ, x, y, z, f, hf, hx0, -, hy0, -, hz0, hzw, -, hline, hlow⟩ :=
    T.exists_hom_tensor_lowest hu hu0 hv hv0 hw hw0
  obtain ⟨g, hg⟩ := b'.exists_list_neg_root_mem_closure
  obtain ⟨⟨z', hz', hz0', -⟩, hlowU⟩ :=
    ((TriangularFrame.simple_iff_isSimple (F := T)).1 ‹Simple U›).exists_lowest hg hu hu0
  set χ₀ := (g.map fun j : b'.support => R.reflection (j : ι)).prod (θ + μ) with hχ₀
  have hχ : χ + ψ = χ₀ := by
    by_contra hne
    have hU' : (T.weightRep U).wt (χ + ψ) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨z, hzw.ge (Submodule.mem_span_singleton_self z), hz0⟩
    have h1 := hlowU _ hU' hne
    have h2 := hlow χ₀ ((Submodule.ne_bot_iff _).2
      ⟨f.1 z', ((TriangularFrame.mem_homSubmodule_iff (F := T)).1 f.2).1 χ₀ z' hz',
        fun h => hz0' (hf (h.trans (map_zero f.1).symm))⟩) (Ne.symm hne)
    exact lt_asymm h1 h2
  have hxy : x ⊗ₜ[k] y ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := Module.Projective.exists_dual_ne_zero k hx0
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero k hy0
    have h0 := congrArg (fun z => LinearMap.mul' k k (TensorProduct.map c d z)) h
    exact mul_ne_zero hc hd ((by simp : c x * d y = _).trans (h0.trans (by simp)))
  refine ⟨f, χ + ψ, hf, ?_, by rw [hline]; exact finrank_span_singleton hxy, fun q hq hqp => ?_⟩
  · rw [← hh, hχ, hχ₀, height_prod_reflection hg, hh]
  · by_contra hne
    have := hlow q hq hne
    rw [hh, hh] at this
    omega

end SatakePackage.SatakeTheory

end
