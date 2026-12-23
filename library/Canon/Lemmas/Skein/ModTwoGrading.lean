/-
The homology grading of the skein module: decomposition and naturality.
-/
import Canon.Skein.ModTwoGrading
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.DirectSum.Module

/-!
# The skein module as a sum of its homology degrees

The skein relations preserve the class modulo two of a framed link, so projecting a link to its
own degree gives commuting idempotents on the skein module: the graded parts are independent and
span it.  An orientation-preserving embedding sends the part of degree `[g]` into the part of
degree `[j_* g]`.

## Main results

* `Skein.SkeinModule.gradedPart_eq`: the degree is `Skein.FramedLink.modTwoClass`.
* `Skein.SkeinModule.exists_gradeProjection`: the projection onto one degree.
* `Skein.SkeinModule.isInternal_gradedPart`: the direct sum decomposition.
* `Skein.SkeinModule.map_mem_gradedPart`: naturality for embeddings.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]
  (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) (x : M)

namespace SkeinModule

/-- The product of the classes of loops represented by the cores of a link is the class of the
link. -/
theorem prod_modTwoClassOf_eq {L : FramedLink I M} {n : ℕ} {c : Fin n → C(Circle, M)}
    (hc : L.HasCores c) {γ : Fin n → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    ∏ i, ModTwoClass.of (γ i) = L.modTwoClass x :=
  Subtype.ext (funext fun α => by
    rw [Subgroup.val_finsetProd, Finset.prod_apply, FramedLink.modTwoClass_apply,
      hc.characterValue_eq hγ α]
    rfl)

/-- The part of degree `v` is spanned by the links whose class modulo two is `v`. -/
theorem gradedPart_eq (v : ModTwoClass M x) :
    gradedPart o R A x v =
      Submodule.span R (mk o R A '' {L : FramedLink I M | L.modTwoClass x = v}) := by
  refine congrArg (fun S => Submodule.span R (mk o R A '' S)) (Set.ext fun L => ?_)
  constructor
  · rintro ⟨n, c, γ, hc, hγ, h⟩
    exact (prod_modTwoClassOf_eq x hc hγ).symm.trans h
  · intro h
    obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop x
    exact ⟨n, c, γ, hc, hγ, (prod_modTwoClassOf_eq x hc hγ).trans h⟩

/-- A link lies in the part of its own class. -/
theorem mk_mem_gradedPart (L : FramedLink I M) :
    mk o R A L ∈ gradedPart o R A x (L.modTwoClass x) :=
  (gradedPart_eq o R A x _).symm ▸ Submodule.subset_span ⟨L, rfl, rfl⟩

/-- For each degree `v` there is a linear endomorphism of the skein module which keeps the class
of a link of degree `v` and kills the class of every other link. -/
theorem exists_gradeProjection (v : ModTwoClass M x) :
    ∃ P : SkeinModule o R A →ₗ[R] SkeinModule o R A, ∀ L : FramedLink I M,
      (L.modTwoClass x = v → P (mk o R A L) = mk o R A L) ∧
        (L.modTwoClass x ≠ v → P (mk o R A L) = 0) := by
  classical
  refine ⟨lift o R A (fun L => if L.modTwoClass x = v then mk o R A L else 0) (fun L L' h => ?_)
    (fun Lp L0 Li h => ?_) (fun L L' h => ?_), fun L => ⟨fun hL => ?_, fun hL => ?_⟩⟩
  · rw [FramedLink.modTwoClass_eq_of_isotopic h x, mk_eq_of_isotopic o R A h]
  · obtain ⟨h0, hi⟩ := FramedLink.modTwoClass_skeinTriple h x
    rw [h0, hi]
    split_ifs
    · exact mk_skeinTriple o R A h
    · simp
  · rw [FramedLink.modTwoClass_trivialUnion h x]
    split_ifs
    · exact mk_trivialUnion o R A h
    · simp
  · rw [lift_mk, if_pos hL]
  · rw [lift_mk, if_neg hL]

/-- The parts of the skein module in the different degrees span it. -/
theorem iSup_gradedPart : ⨆ v, gradedPart o R A x v = ⊤ := by
  rw [eq_top_iff, ← span_range_mk o R A, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  exact Submodule.mem_iSup_of_mem (L.modTwoClass x) (mk_mem_gradedPart o R A x L)

/-- The parts of the skein module in the different degrees are independent. -/
theorem iSupIndep_gradedPart : iSupIndep (gradedPart o R A x) := by
  intro v
  rw [Submodule.disjoint_def]
  intro a ha ha'
  obtain ⟨P, hP⟩ := exists_gradeProjection o R A x v
  have hkeep : gradedPart o R A x v ≤ LinearMap.eqLocus P LinearMap.id := by
    rw [gradedPart_eq, Submodule.span_le]
    rintro _ ⟨L, hL, rfl⟩
    exact (hP L).1 hL
  have hkill : (⨆ (w) (_ : w ≠ v), gradedPart o R A x w) ≤ LinearMap.ker P := by
    refine iSup₂_le fun w hw => ?_
    rw [gradedPart_eq, Submodule.span_le]
    rintro _ ⟨L, hL, rfl⟩
    exact (hP L).2 fun h => hw (hL.symm.trans h)
  have h1 : P a = a := hkeep ha
  have h2 : P a = 0 := hkill ha'
  exact h1.symm.trans h2

/-- The skein module is the internal direct sum of its parts in the classes modulo two. -/
theorem isInternal_gradedPart [DecidableEq (ModTwoClass M x)] :
    DirectSum.IsInternal (gradedPart o R A x) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_gradedPart o R A x, iSup_gradedPart o R A x⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M'] [ConnectedSpace M']
  (o' : Manifold.Orientation I' M')

/-- An orientation-preserving embedding `j` sends a link of the class `[g] ^ e` to a link of the
class `[j_* g] ^ e`, and so maps the graded part of the one class into that of the other. -/
theorem map_mem_gradedPart (j : C(M, M')) (hj : ContMDiff I I' ∞ j)
    (hinj : Function.Injective j) (ho : o.Preserves o' j) (g : FundamentalGroup M x) (e : ℕ)
    {a : SkeinModule o R A} (ha : a ∈ gradedPart o R A x (ModTwoClass.of g ^ e)) :
    map o o' R A j a ∈
      gradedPart o' R A (j x) (ModTwoClass.of (FundamentalGroup.map j x g) ^ e) := by
  refine (?_ : gradedPart o R A x (ModTwoClass.of g ^ e) ≤ Submodule.comap (map o o' R A j)
    (gradedPart o' R A (j x) (ModTwoClass.of (FundamentalGroup.map j x g) ^ e))) ha
  rw [gradedPart_eq, gradedPart_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, hL, rfl⟩
  obtain ⟨n, c, γ, ⟨b, hb, hLb, hcb⟩, hγ⟩ := L.exists_hasCores_forall_representsLoop x
  have hb' := hb.comp_of_preserves hj hinj ho
  have hS : j '' (L : Set M) = bandSet fun i p => j (b i p) := by
    rw [hLb]
    ext y
    simp only [bandSet, Set.mem_image, Set.mem_ofPred_eq]
    aesop
  let L' : FramedLink I' M' := ⟨j '' (L : Set M), n, _, hb', hS⟩
  have hmap : map o o' R A j (mk o R A L) = mk o' R A L' :=
    map_mk_of_coe_eq hj hinj ho rfl
  have hc' : L'.HasCores fun i => j.comp (c i) :=
    ⟨_, hb', hS, fun i s => congrArg j (hcb i s)⟩
  refine Submodule.subset_span ⟨L', Subtype.ext (funext fun β => ?_), hmap.symm⟩
  have hval := congrArg (fun v : ModTwoClass M x =>
    (v : (FundamentalGroup M x →* ℤˣ) → ℤˣ) (β.comp (FundamentalGroup.map j x))) hL
  simp only [FramedLink.modTwoClass_apply] at hval ⊢
  rw [hc'.characterValue_eq (fun i => (hγ i).map j) β]
  rw [(show L.HasCores c from ⟨b, hb, hLb, hcb⟩).characterValue_eq hγ] at hval
  exact hval

end SkeinModule

end Skein
