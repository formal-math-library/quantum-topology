/-
Families of diffeomorphisms of a surface relative to its boundary, as a simplicial group over the
mapping class group.
-/
import Canon.Lemmas.StableMappingClass.Bridge.CollarStraightening
import Canon.Lemmas.StableMappingClass.Classifying.SimplexPoint
import Canon.Lemmas.StableMappingClass.Classifying.SimplicialAction
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Families of diffeomorphisms of a surface fixed near the boundary

The smooth families over extended simplices of diffeomorphisms of a compact surface that are the
identity near the boundary form a simplicial group.  Every member of a family has the same mapping
class, and every mapping class occurs.

## Main definitions

* `StableMappingClass.Classifying.diffeoFamilies o l`: the group of families over the simplex.
* `StableMappingClass.Classifying.diffeoSimplicial o`: the simplicial group.
* `StableMappingClass.Classifying.familyClassHom o l`: the mapping class of a family.
* `StableMappingClass.Classifying.FillsDiffeoFamilies o`: families in the class of the identity
  given on the boundary hyperplanes extend.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Classifying

variable {l m : ℕ}

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  (o : Manifold.Orientation (𝓡∂ 2) S)

/-- A smooth family over the extended simplex of diffeomorphisms that are the identity near the
boundary, uniformly in the parameter. -/
structure IsDiffeoFamily (f : ExtSimplex l → nearFixing o) : Prop where
  /-- The family is smooth. -/
  contMDiff : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) (𝓡∂ 2) ∞
    fun w : S × (Fin (l + 1) → ℝ) => (f (simplexPoint w.2) : S ≃ₜ S) w.1
  /-- It is the identity near the boundary, uniformly in the parameter. -/
  near : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, ∀ᶠ w in 𝓝 (b, s), (f w.2 : S ≃ₜ S) w.1 = w.1

variable {o}

omit [T2Space S] [CompactSpace S] in
/-- A family is continuous. -/
theorem IsDiffeoFamily.continuous {f : ExtSimplex l → nearFixing o} (hf : IsDiffeoFamily o f) :
    Continuous fun w : S × ExtSimplex l => (f w.2 : S ≃ₜ S) w.1 := by
  have h := hf.contMDiff.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
      Continuous fun w : S × ExtSimplex l => (w.1, w.2.1))
  simpa [Function.comp_def, simplexPoint_val] using h

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The inverses of a family vary continuously. -/
theorem continuous_symm_family {A : Type*} [TopologicalSpace A] {f : A → S ≃ₜ S}
    (hf : Continuous fun w : S × A => f w.2 w.1) :
    Continuous fun w : S × A => (f w.2).symm w.1 := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have e : (fun w : S × A => (f w.2).symm w.1) ⁻¹' C =
      Prod.snd '' ((C ×ˢ univ) ∩ ({z | (f z.2.2) z.1 = z.2.1} : Set (S × S × A))) := by
    ext ⟨p, a⟩
    constructor
    · intro h
      exact ⟨((f a).symm p, p, a), ⟨⟨h, trivial⟩, (f a).apply_symm_apply p⟩, rfl⟩
    · rintro ⟨⟨q, p', a'⟩, ⟨⟨hq, -⟩, he⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
      show (f a').symm p' ∈ C
      rw [← show f a' q = p' from he, Homeomorph.symm_apply_apply]
      exact hq
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ ((hC.prod isClosed_univ).inter
    (isClosed_eq (hf.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      (continuous_fst.comp continuous_snd)))

omit [T2Space S] [CompactSpace S] in
/-- Members of the group of diffeomorphisms have bijective differentials. -/
theorem bijective_mfderiv_of_mem_diffeoGroup {f : S ≃ₜ S}
    (hf : f ∈ Surface.diffeoGroup o (∅ : Set S)) (x : S) :
    Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x) := by
  let D : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
    ⟨f.toEquiv, Surface.contMDiff_of_mem_diffeoGroup hf,
      Surface.contMDiff_symm_of_mem_diffeoGroup hf⟩
  exact (D.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- The inverses of a smooth family of diffeomorphisms form one. -/
theorem IsDiffeoFamily.inv {f : ExtSimplex l → nearFixing o} (hf : IsDiffeoFamily o f) :
    IsDiffeoFamily o f⁻¹ := by
  refine ⟨?_, fun b hb s => ?_⟩
  · set I := (𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)
    set g : S × (Fin (l + 1) → ℝ) → S × (Fin (l + 1) → ℝ) :=
      fun w => ((f (simplexPoint w.2) : S ≃ₜ S) w.1, w.2)
    set g' : S × (Fin (l + 1) → ℝ) → S × (Fin (l + 1) → ℝ) :=
      fun w => ((f (simplexPoint w.2) : S ≃ₜ S).symm w.1, w.2)
    have hc : Continuous g' :=
      (continuous_symm_family (f := fun v => (f (simplexPoint v) : S ≃ₜ S))
        hf.contMDiff.continuous).prodMk continuous_snd
    have hd : ∀ w, Bijective (mfderiv I I g w) := fun w => by
      set L : EuclideanSpace ℝ (Fin 2) × (Fin (l + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv I (𝓡∂ 2) (fun w => (f (simplexPoint w.2) : S ≃ₜ S) w.1) w
      have h₁ : mfderiv I I g w = L.prod (ContinuousLinearMap.snd ℝ _ _) :=
        (((hf.contMDiff.mdifferentiable (by simp)) w).hasMFDerivAt.prodMk
          (hasMFDerivAt_snd w)).mfderiv
      have hs := bijective_mfderiv_of_mem_diffeoGroup (nearFixing_le (f (simplexPoint w.2)).2) w.1
      have hslice : mfderiv (𝓡∂ 2) (𝓡∂ 2) (f (simplexPoint w.2) : S ≃ₜ S) w.1 =
          L.comp (ContinuousLinearMap.inl ℝ _ _) :=
        (((hf.contMDiff.mdifferentiable (by simp)) w).hasMFDerivAt.comp w.1
          ((hasMFDerivAt_id w.1).prodMk (hasMFDerivAt_const w.2 w.1))).mfderiv
      rw [hslice] at hs
      rw [h₁]
      have hl : ∀ u v, L (u, v) = L (u, 0) + L (0, v) := fun u v => by rw [← map_add]; simp
      refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
      · obtain ⟨hz₁, hz₂⟩ := Prod.ext_iff.1 hz
        obtain ⟨u, v⟩ := z
        obtain rfl : v = 0 := hz₂
        exact Prod.ext ((injective_iff_map_eq_zero _).1 hs.1 u hz₁) rfl
      · obtain ⟨y, v⟩ := z
        have hs' : Surjective fun u : EuclideanSpace ℝ (Fin 2) => L (u, 0) := hs.2
        obtain ⟨u, hu⟩ := hs' (y - L (0, v))
        exact ⟨(u, v), Prod.ext ((hl u v).trans (by
          rw [show L (u, 0) = y - L (0, v) from hu, sub_add_cancel])) rfl⟩
    have hgg' : ∀ w, g (g' w) = w := fun w =>
      Prod.ext ((f (simplexPoint w.2) : S ≃ₜ S).apply_symm_apply w.1) rfl
    refine fun w => ?_
    by_cases hp : w.1 ∈ (𝓡∂ 2).boundary S
    · -- near the boundary the inverses are the identity
      have hc' : Continuous fun z : S × (Fin (l + 1) → ℝ) => (z.1, simplexPoint z.2) :=
        continuous_fst.prodMk (continuous_simplexPoint.comp continuous_snd)
      refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      filter_upwards [(hc'.continuousAt (x := w)).eventually (hf.near w.1 hp (simplexPoint w.2))]
        with z hz
      show (f (simplexPoint z.2) : S ≃ₜ S).symm z.1 = z.1
      exact (Homeomorph.symm_apply_eq _).2 hz.symm
    · -- elsewhere the inverse function theorem
      have hq : I.IsInteriorPoint (g' w) := by
        have h₁ : (g' w).1 ∉ (𝓡∂ 2).boundary S := fun hb => hp (by
          have h := (hf.near _ hb (simplexPoint w.2)).self_of_nhds
          rw [← show (f (simplexPoint w.2) : S ≃ₜ S) (g' w).1 = w.1 from congrArg Prod.fst (hgg' w),
            h]
          exact hb)
        show g' w ∈ I.interior _
        rw [ModelWithCorners.interior_prod]
        exact ⟨((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right h₁,
          BoundarylessManifold.isInteriorPoint⟩
      have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hq
        (Eventually.of_forall fun z => (hf.contMDiff.prodMk contMDiff_snd) z) (hd (g' w))
      have hinv := hloc.localInverse_contMDiffAt
      change ContMDiffAt I I ∞ _ (g (g' w)) at hinv
      rw [hgg' w] at hinv
      refine (contMDiffAt_fst.comp w hinv).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.eventually hloc.localInverse_eventuallyEq_left] with z hz
      change hloc.localInverse (g (g' z)) = g' z at hz
      rw [hgg' z] at hz
      exact congrArg Prod.fst hz.symm
  · filter_upwards [hf.near b hb s] with w hw
    show (f w.2 : S ≃ₜ S).symm w.1 = w.1
    exact (Homeomorph.symm_apply_eq _).2 hw.symm

variable (o) in
/-- The group of smooth families of diffeomorphisms over the extended simplex. -/
def diffeoFamilies (l : ℕ) : Subgroup (ExtSimplex l → nearFixing o) where
  carrier := {f | IsDiffeoFamily o f}
  one_mem' := ⟨contMDiff_fst, fun _ _ _ => Eventually.of_forall fun _ => rfl⟩
  mul_mem' {f g} hf hg := ⟨hf.contMDiff.comp (hg.contMDiff.prodMk contMDiff_snd), fun b hb s => by
    filter_upwards [hf.near b hb s, hg.near b hb s] with w hfw hgw
    show (f w.2 : S ≃ₜ S) ((g w.2 : S ≃ₜ S) w.1) = w.1
    rw [hgw, hfw]⟩
  inv_mem' hf := hf.inv

/-- Pullback of families along a map of extended simplices. -/
def pullbackFamily (θ : Fin (m + 1) → Fin (l + 1)) :
    diffeoFamilies o l →* diffeoFamilies o m where
  toFun f := ⟨fun s => f.1 (ExtSimplex.map θ s), by
    refine ⟨?_, fun b hb s => ?_⟩
    · have h : ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞
          fun v => ExtSimplex.pushforward θ (simplexPoint v).1 :=
        ((ExtSimplex.pushforward θ).contDiff.comp contDiff_simplexPoint).contMDiff
      refine (f.2.contMDiff.comp (contMDiff_fst.prodMk (h.comp contMDiff_snd))).congr fun w => ?_
      show _ = (f.1 (simplexPoint (ExtSimplex.map θ (simplexPoint w.2)).1) : S ≃ₜ S) w.1
      rw [simplexPoint_val]
    · have h : Continuous fun w : S × ExtSimplex m => (w.1, ExtSimplex.map θ w.2) :=
        continuous_fst.prodMk ((ExtSimplex.continuous_map θ).comp continuous_snd)
      exact (h.continuousAt (x := (b, s))).eventually (f.2.near b hb (ExtSimplex.map θ s))⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (o)

/-- The simplicial group of smooth families of diffeomorphisms. -/
def diffeoSimplicial : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} where
  obj d := GrpCat.of (diffeoFamilies o d.unop.len)
  map θ := GrpCat.ofHom (pullbackFamily θ.unop.toOrderHom)
  map_id d := by
    refine GrpCat.hom_ext (MonoidHom.ext fun f => ?_)
    exact Subtype.ext (funext fun s => congrArg f.1 (ExtSimplex.map_id s))
  map_comp θ θ' := by
    refine GrpCat.hom_ext (MonoidHom.ext fun f => ?_)
    exact Subtype.ext (funext fun s => congrArg f.1
      (ExtSimplex.map_comp (⇑θ'.unop.toOrderHom) (⇑θ.unop.toOrderHom) s))

/-- The mapping class of a diffeomorphism that is the identity near the boundary. -/
def classHom : nearFixing o →* Surface.Mod o (∅ : Set S) :=
  (QuotientGroup.mk' _).comp (Subgroup.inclusion nearFixing_le)

variable {o}

/-- The members of a family have one mapping class. -/
theorem classHom_eq (f : diffeoFamilies o l) (s s' : ExtSimplex l) :
    classHom o (f.1 s) = classHom o (f.1 s') := by
  refine Surface.Mod.mk_eq_mk_iff.2 ⟨fun t => (f.1 (simplexPoint (s.1 + t • (s'.1 - s.1))) :
    S ≃ₜ S), fun t => nearFixing_le (f.1 _).2, ?_, ?_, ?_⟩
  · have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞ fun t => s.1 + t • (s'.1 - s.1) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
    exact f.2.contMDiff.comp (contMDiff_snd.prodMk (h.comp contMDiff_fst))
  · show (f.1 (simplexPoint (s.1 + (0 : ℝ) • (s'.1 - s.1))) : S ≃ₜ S) = (f.1 s : S ≃ₜ S)
    rw [zero_smul, add_zero, simplexPoint_val]
  · show (f.1 (simplexPoint (s.1 + (1 : ℝ) • (s'.1 - s.1))) : S ≃ₜ S) = (f.1 s' : S ≃ₜ S)
    rw [one_smul, add_sub_cancel, simplexPoint_val]

variable (o)

/-- The mapping class of a family, read at the first vertex. -/
def familyClassHom (l : ℕ) : diffeoFamilies o l →* Surface.Mod o (∅ : Set S) :=
  (classHom o).comp
    ((Pi.evalMonoidHom (fun _ : ExtSimplex l => nearFixing o) (ExtSimplex.vertex 0)).comp
      (diffeoFamilies o l).subtype)

variable {o}

/-- The mapping class is unchanged by pullback. -/
theorem familyClassHom_pullbackFamily (θ : Fin (m + 1) → Fin (l + 1)) (f : diffeoFamilies o l) :
    familyClassHom o m (pullbackFamily θ f) = familyClassHom o l f :=
  classHom_eq f _ _

/-- Every mapping class is the class of a vertex. -/
theorem familyClassHom_surjective : Surjective (familyClassHom o 0) := fun φ => by
  obtain ⟨f, hf⟩ := exists_mem_nearFixing_mk_eq φ
  refine ⟨⟨fun _ => f, (Surface.contMDiff_of_mem_diffeoGroup (nearFixing_le f.2)).comp
    contMDiff_fst, fun b hb s => ?_⟩, hf⟩
  have h : Continuous fun w : S × ExtSimplex 0 => w.1 := continuous_fst
  exact (h.continuousAt (x := (b, s))).eventually (f.2.2 b hb)

variable (o)

/-- Families in the class of the identity given on all boundary hyperplanes of an extended
simplex, compatibly, extend to one on the simplex. -/
def FillsDiffeoFamilies : Prop :=
  ∀ (l : ℕ) (g : ExtSimplex (l + 1) → nearFixing o),
    (∀ j : Fin (l + 2), IsDiffeoFamily o (fun s => g (ExtSimplex.map j.succAbove s)) ∧
      ∀ s, classHom o (g (ExtSimplex.map j.succAbove s)) = 1) →
    ∃ f : diffeoFamilies o (l + 1), (∀ s, classHom o (f.1 s) = 1) ∧
      ∀ (j : Fin (l + 2)) (s : ExtSimplex (l + 1)), s.1 j = 0 → f.1 s = g s

end StableMappingClass.Classifying
