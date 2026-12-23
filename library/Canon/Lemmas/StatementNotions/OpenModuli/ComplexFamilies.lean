/-
Pullback and extension of smooth families of complex structures on a surface.
-/
import Canon.Lemmas.StableMappingClass.Classifying.FaceExtension
import Canon.Lemmas.StableMappingClass.Classifying.Families
import Canon.Lemmas.StatementNotions.OpenModuli.EmbeddingFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.EndomorphismFields
import Canon.Lemmas.StatementNotions.OpenModuli.PlaneComplex

/-!
# Families of complex structures

Smooth families of complex structures on the tangent planes of a surface are pulled back along
families of open embeddings. Those with a given orientation that agree with a given structure on a
set form a trivially fibrant simplicial set.

## Main definitions

* `StatementNotions.OpenModuli.pullbackEnd`: pullback of endomorphisms of tangent planes.
* `StatementNotions.OpenModuli.IsRelComplexFamily`: families fixed on a set.
* `StatementNotions.OpenModuli.complexClass`: these families over the extended simplices.

## Main results

* `StatementNotions.OpenModuli.IsComplexFamily.pullback`: families of complex structures pull back.
* `StatementNotions.OpenModuli.exists_isRelComplexFamily`: families given on the boundary extend.
* `StatementNotions.OpenModuli.trivialFibrations_toUnit_complexClass`.
-/

open Set Filter Topology Function Manifold Bundle ContinuousLinearMap CategoryTheory
open CartesianMonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {n : ℕ} {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  {J : ExtendedSimplex n → ∀ y : N, TangentSpace (𝓡∂ 2) y →L[ℝ] TangentSpace (𝓡∂ 2) y}
  {f : ExtendedSimplex n → M → N}

/-- The pullback of a family of endomorphisms of tangent planes along a family of maps. -/
def pullbackEnd (f : ExtendedSimplex n → M → N)
    (J : ExtendedSimplex n → ∀ y : N, TangentSpace (𝓡∂ 2) y →L[ℝ] TangentSpace (𝓡∂ 2) y)
    (b : ExtendedSimplex n) (x : M) : TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x :=
  (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b) x).inverse ∘L J b (f b x) ∘L mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b) x

/-- The maps are holomorphic for the pullback. -/
theorem mfderiv_pullbackEnd (hf : IsEmbeddingFamily f) (b : ExtendedSimplex n) (x : M)
    (v : TangentSpace (𝓡∂ 2) x) : mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b) x (pullbackEnd f J b x v) =
      J b (f b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b) x v) :=
  (hf.isInvertible_mfderiv b x).self_apply_inverse _

/-- **Families of complex structures pull back along families of open embeddings.** -/
theorem IsComplexFamily.pullback [IsManifold (𝓡∂ 2) ∞ M] [IsManifold (𝓡∂ 2) ∞ N]
    (hJ : IsComplexFamily J) (hf : IsEmbeddingFamily f) :
    IsComplexFamily (pullbackEnd f J) :=
  ⟨fun b x v => (hf.isInvertible_mfderiv b x).injective (by
    rw [mfderiv_pullbackEnd hf, mfderiv_pullbackEnd hf, hJ.comp_self, map_neg]), fun q₀ => by
    have hu := hf.contMDiff_uncurry
    exact contMDiffAt_conj_mfderiv (f := fun q : ExtendedSimplex n × M => f q.1) (g := Prod.snd)
      (σ := fun q => J q.1 (f q.1 q.2))
      ((hu.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt)
      contMDiffAt_snd (hf.isInvertible_mfderiv q₀.1 q₀.2)
      ((hJ.contMDiff.comp (contMDiff_fst.prodMk hu)).contMDiffAt)⟩

section Extension

/-- The two descriptions of the maps of extended simplices agree. -/
theorem extSimplexMap_eq {m l : ℕ} (θ : Fin (m + 1) → Fin (l + 1)) :
    HigherBord.ExtSimplex.map θ = ExtendedSimplex.map θ := by
  ext s i
  rw [HigherBord.ExtSimplex.map_val, HigherBord.ExtSimplex.pushforward_apply]
  exact (FunOnFinite.linearMap_apply_apply ℝ ℝ θ s.1 i).symm

variable [IsManifold (𝓡∂ 2) ∞ M]

/-- A smooth family of fields of endomorphisms of tangent planes. -/
def IsSmoothEnd (n : ℕ)
    (A : ∀ x : M, ExtendedSimplex n → TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) : Prop :=
  ContMDiff ((𝓡 n).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
    fun p : ExtendedSimplex n × M => TotalSpace.mk'
      (E := fun x : M => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
      (Plane →L[ℝ] Plane) p.2 (A p.2 p.1)

/-- The fields that anticommute with a complex structure and vanish on a set allow extensions from
the boundary. -/
theorem isExtensionClass_anti
    (J₀ : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) (K : Set M) :
    StableMappingClass.Classifying.IsExtensionClass
      (V := fun x : M => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
      fun l A => IsSmoothEnd l A ∧ (∀ x b v, A x b (J₀ x v) = -J₀ x (A x b v)) ∧
        ∀ x ∈ K, ∀ b, A x b = 0 where
  zero l := ⟨(contMDiff_zeroSection ℝ
    (fun x : M => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)).comp contMDiff_snd,
      by simp, by simp⟩
  add := by
    rintro l A B ⟨hA, hA', hAK⟩ ⟨hB, hB', hBK⟩
    refine ⟨fun q => contMDiffAt_of_conj (Φ := fun a b => a + b) (fun T a b => by ext; simp)
      (fun T => contDiffAt_fst.add contDiffAt_snd) hA.contMDiffAt hB.contMDiffAt,
      fun x b v => ?_, fun x hx b => by simp [hAK x hx, hBK x hx]⟩
    rw [add_apply, add_apply, hA', hB', map_add, neg_add]
  sub := by
    rintro l A B ⟨hA, hA', hAK⟩ ⟨hB, hB', hBK⟩
    refine ⟨fun q => contMDiffAt_of_conj (Φ := fun a b => a - b) (fun T a b => by ext; simp)
      (fun T => contDiffAt_fst.sub contDiffAt_snd) hA.contMDiffAt hB.contMDiffAt,
      fun x b v => ?_, fun x hx b => by simp [hAK x hx, hBK x hx]⟩
    rw [sub_apply, sub_apply, hA', hB', map_sub, neg_sub_neg, neg_sub]
  coord_smul := by
    rintro l A i ⟨hA, hA', hAK⟩
    refine ⟨fun q => ?_, fun x b v => ?_, fun x hx b => by simp [hAK x hx]⟩
    · have h := hA.contMDiffAt (x := q)
      rw [contMDiffAt_hom_bundle] at h ⊢
      have hi : ContMDiff ((𝓡 l).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
          fun q : ExtendedSimplex l × M => q.1.1 i :=
        ((contDiff_apply ℝ ℝ i).contMDiff.comp contMDiff_simplexVal).comp contMDiff_fst
      refine ⟨h.1, (hi.contMDiffAt.smul h.2).congr_of_eventuallyEq (.of_forall fun q' => ?_)⟩
      ext v
      simp [inCoordinates]
    · rw [smul_apply, smul_apply, hA', map_smul, smul_neg]
  comp_map := by
    rintro m l A f ⟨hA, hA', hAK⟩
    rw [extSimplexMap_eq]
    exact ⟨hA.comp (((contMDiff_simplexMap f).comp contMDiff_fst).prodMk contMDiff_snd),
      fun x b v => hA' x _ v, fun x hx b => hAK x hx _⟩

/-- A smooth family of complex structures with the orientation of `J₀` which agree with it on a
set. -/
structure IsRelComplexFamily
    (J₀ : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) (K : Set M)
    (J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) :
    Prop where
  isComplexFamily : IsComplexFamily J
  oriented : ∀ b x v, ∃ s t : ℝ, 0 < t ∧ J b x v = s • v + t • J₀ x v
  eq_of_mem : ∀ b, ∀ x ∈ K, J b x = J₀ x

variable {J₀ : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x} {K : Set M}

/-- **Complex structures given on the boundary of a simplex extend.** -/
theorem exists_isRelComplexFamily (hJ₀ : IsComplexFamily (n := 0) fun _ => J₀) {l : ℕ}
    {J : ExtendedSimplex (l + 1) → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ : ∀ j : Fin (l + 2),
      IsRelComplexFamily J₀ K fun b => J (ExtendedSimplex.map j.succAbove b)) :
    ∃ J', IsRelComplexFamily J₀ K J' ∧ ∀ (j : Fin (l + 2)) b, b.1 j = 0 → J' b = J b := by
  have hE : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hsq : ∀ x (v : TangentSpace (𝓡∂ 2) x), J₀ x (J₀ x v) = -v :=
    hJ₀.comp_self ⟨fun _ => 1, by simp⟩
  have hsm : ∀ m, IsSmoothEnd m fun x _ => J₀ x := fun m => hJ₀.contMDiff.comp
    ((contMDiff_const (c := ⟨fun _ => 1, by simp⟩)).prodMk contMDiff_snd)
  obtain ⟨ν, ⟨hν, hanti, hνK⟩, hνJ⟩ := (isExtensionClass_anti J₀ K).exists_eq_on_boundary (l := l)
    (fun x b => antiPart (E := Plane) (J₀ x) (J b x)) fun j => by
      rw [extSimplexMap_eq]
      refine ⟨fun q => contMDiffAt_of_conj (Φ := antiPart) antiPart_conj
        (fun T => contDiff_antiPart.contDiffAt) (hsm l).contMDiffAt
        (hJ j).isComplexFamily.contMDiff.contMDiffAt,
        fun x b v => antiPart_anti (E := Plane) (hsq x) v, fun x hx b => ?_⟩
      show antiPart (E := Plane) (J₀ x) (J _ x) = 0
      rw [(hJ j).eq_of_mem b x hx]
      exact antiPart_self (E := Plane) (hsq x)
  refine ⟨fun b x => ofAntiPart (E := Plane) (J₀ x) (ν x b), ⟨⟨fun b x v => ?_, fun q => ?_⟩,
    fun b x v => ?_, fun b x hx => ?_⟩, fun j b hb => funext fun x => ?_⟩
  · exact ofAntiPart_ofAntiPart hE (hsq x) (hanti x b) v
  · refine contMDiffAt_of_conj (Φ := ofAntiPart) ofAntiPart_conj (fun T => ?_)
      (hsm (l + 1)).contMDiffAt hν.contMDiffAt
    obtain ⟨c, hc, h⟩ := exists_comp_self_eq_smul hE (hsq q.2) (hanti q.2 q.1)
    exact contDiffAt_ofAntiPart (lt_of_lt_of_eq (by positivity : 0 < 1 + c) (congrArg (1 + ·)
      ((halfTrace_conj T (ν q.2 q.1)).trans (halfTrace_eq hE h)).symm))
  · exact ofAntiPart_oriented hE (hsq x) (hanti x b) v
  · rw [hνK x hx]
    exact ofAntiPart_zero _
  · refine (congrArg (ofAntiPart (E := Plane) (J₀ x)) (hνJ j x b hb)).trans ?_
    have h := HigherBord.ExtSimplex.map_faceProj j b hb
    rw [extSimplexMap_eq] at h
    rw [← h]
    exact ofAntiPart_antiPart hE (hsq x) ((hJ j).isComplexFamily.comp_self _ x)
      ((hJ j).oriented _ x)

/-- Pullback along a map of extended simplices. -/
theorem IsRelComplexFamily.comap {m : ℕ}
    {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (h : IsRelComplexFamily J₀ K J) (θ : Fin (m + 1) → Fin (n + 1)) :
    IsRelComplexFamily J₀ K fun b => J (ExtendedSimplex.map θ b) :=
  ⟨h.isComplexFamily.comap θ, fun _ => h.oriented _, fun _ => h.eq_of_mem _⟩

/-- The members of a family. -/
theorem IsRelComplexFamily.member
    {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (h : IsRelComplexFamily J₀ K J) (b : ExtendedSimplex n) :
    IsRelComplexFamily (n := 0) J₀ K fun _ => J b :=
  ⟨⟨fun _ => h.isComplexFamily.comp_self b, h.isComplexFamily.contMDiff.comp
    (contMDiff_const.prodMk contMDiff_snd)⟩, fun _ => h.oriented b, fun _ => h.eq_of_mem b⟩

variable (J₀ K) in
/-- The families over simplices of complex structures with the orientation of `J₀` which agree with
it on a set. -/
def complexClass : StableMappingClass.Classifying.FamilyClass M (Plane →L[ℝ] Plane) where
  good l J := IsRelComplexFamily (n := l) J₀ K fun b x => J x b
  good_map θ J h := by
    rw [extSimplexMap_eq]
    exact h.comap θ

/-- **The simplicial set of complex structures is trivially fibrant.** -/
theorem trivialFibrations_toUnit_complexClass (hJ₀ : IsComplexFamily (n := 0) fun _ => J₀) :
    SSet.trivialFibrations (toUnit (complexClass J₀ K).toSSet) := by
  refine (complexClass J₀ K).trivialFibrations_toUnit ⟨fun x _ => J₀ x, hJ₀,
    fun _ _ v => ⟨0, 1, one_pos, by simp⟩, fun _ _ _ => rfl⟩ fun l J hJ => ?_
  simp only [extSimplexMap_eq] at hJ
  obtain ⟨J', hJ', h⟩ := exists_isRelComplexFamily hJ₀ (J := fun b x => J x b) hJ
  exact ⟨fun x b => J' b x, hJ', fun j x b hb => congrFun (h j b hb) x⟩

end Extension

end StatementNotions.OpenModuli
