/-
Filling systems of surfaces with several components.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.CutCompact
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.CutOpen

/-!
# Filling systems and components

A class of arcs of a surface that consists of disjoint clopen parts is a class of arcs of one of the
parts. So a filling system of the surface is a family of filling systems of the parts.

## Main definitions

* `StatementNotions.OpenModuli.partArcs`: the arcs of a part as arcs of the surface.
* `StatementNotions.OpenModuli.partStrips`: the strips that lie in a part.
* `StatementNotions.OpenModuli.fillingSystemsEquiv`: filling systems are families of filling systems.

## Main results

* `StatementNotions.OpenModuli.bijective_partArcs`: the classes of arcs.
* `StatementNotions.OpenModuli.isFillingSystem_iff_forall`: the filling systems.
-/

open Set Function Topology TopologicalSpace Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The image of a connected space lies in one clopen part. -/
theorem forall_mem_of_preconnectedSpace {Z P : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    [TopologicalSpace P] {V : Opens P} (hV : IsClosed (V : Set P)) {f : Z → P} (hf : Continuous f)
    {z₀ : Z} (h : f z₀ ∈ V) (z : Z) : f z ∈ V :=
  (IsClopen.eq_univ ⟨hV.preimage hf, V.isOpen.preimage hf⟩ ⟨z₀, h⟩).ge (mem_univ z)

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]

/-- The arcs of an open part of a surface as arcs of the surface. -/
abbrev partArcs (V : Opens P) : ArcClass ((𝓡∂ 2).boundary V) → ArcClass ((𝓡∂ 2).boundary P) :=
  mapArcs (isLocalDiffeomorph_subtype_val V)

/-- The strips of a family that lie in an open part, as strips of this part. -/
def partStrips {ι : Type*} (l : ι → Strip P) (V : Opens P) (i : {i // range (l i).toFun ⊆ V}) :
    Strip V where
  toFun z := ⟨(l i).toFun z, i.2 ⟨z, rfl⟩⟩
  isLocalDiffeomorph z := .of_comp_left
    ((l i).isLocalDiffeomorph.contMDiff.continuous.subtype_mk _).continuousAt
    (isLocalDiffeomorph_subtype_val V _) ((l i).isLocalDiffeomorph z)
  injective _ _ h := (l i).injective (congrArg Subtype.val h)

/-- A strip that meets an open and closed part lies in it. -/
theorem Strip.range_subset {V : Opens P} (hV : IsClosed (V : Set P)) (κ : Strip P) {z : halfAnnulus}
    (h : κ.toFun z ∈ V) : range κ.toFun ⊆ V := by
  have : PreconnectedSpace halfAnnulus := ⟨by
    have h := isSimplyConnected_between le_rfl (by norm_num : (1 : ℝ) < 8) le_rfl
    rw [show between 1 8 = univ from eq_univ_of_forall fun z => z.2] at h
    exact h.isPathConnected.isConnected.isPreconnected⟩
  exact range_subset_iff.2 (forall_mem_of_preconnectedSpace hV
    κ.isLocalDiffeomorph.contMDiff.continuous h)

variable {A : Type*} {U : A → Opens P} (hU : ∀ a, IsClosed (U a : Set P))
  (hd : Pairwise fun a b => Disjoint (U a : Set P) (U b)) (hc : ∀ x, ∃ a, x ∈ U a)

include hU hd hc

/-- Every class of arcs is a class of one part. -/
theorem bijective_partArcs :
    Bijective fun p : Σ a, ArcClass ((𝓡∂ 2).boundary (U a)) => partArcs (U p.1) p.2 := by
  have hb : ∀ a (x : U a), x ∈ (𝓡∂ 2).boundary (U a) ↔ (x : P) ∈ (𝓡∂ 2).boundary P := fun a x => by
    rw [ModelWithCorners.boundary_open, mem_preimage]
  constructor
  · rintro ⟨a, A⟩ ⟨b, B⟩ h
    obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
    obtain ⟨δ, rfl⟩ := ZerothHomotopy.mk_surjective B
    obtain ⟨Γ⟩ : Joined _ _ := Quotient.exact h
    let H : C(I × I, P) := ⟨fun z => (Γ z.1).1 z.2, by fun_prop⟩
    have h0 : ∀ t, H (0, t) = γ.1 t := fun t => by simp [H]
    have h1 : ∀ t, H (1, t) = δ.1 t := fun t => by simp [H]
    have hH := forall_mem_of_preconnectedSpace (hU a) H.continuous (z₀ := (0, 0)) (by
      rw [h0]
      exact (γ.1 0).2)
    obtain rfl : a = b := by
      by_contra hab
      exact disjoint_left.1 (hd hab) (hH (1, 0)) (by
        rw [h1]
        exact (δ.1 0).2)
    refine congrArg (Sigma.mk a) (ArcClass.mk_eq_mk_of_homotopy
      ⟨fun z => ⟨H z, hH z⟩, H.continuous.subtype_mk _⟩ (fun t => Subtype.ext (h0 t))
      (fun t => Subtype.ext (h1 t)) fun t => ?_)
    exact ⟨(hb _ _).2 (Γ t).2.1, (hb _ _).2 (Γ t).2.2⟩
  · intro A
    obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
    obtain ⟨a, ha⟩ := hc (γ.1 0)
    have h := forall_mem_of_preconnectedSpace (hU a) γ.1.continuous ha
    exact ⟨⟨a, .mk ⟨⟨fun t => ⟨γ.1 t, h t⟩, γ.1.continuous.subtype_mk _⟩, (hb _ _).2 γ.2.1,
      (hb _ _).2 γ.2.2⟩⟩, rfl⟩

/-- The classes of one part in a family of classes of all parts. -/
theorem preimage_iUnion_image_partArcs (T : ∀ a, Set (ArcClass ((𝓡∂ 2).boundary (U a)))) (a : A) :
    partArcs (U a) ⁻¹' ⋃ b, partArcs (U b) '' T b = T a := by
  refine Subset.antisymm (fun C hC => ?_) fun C hC => mem_iUnion.2 ⟨a, C, hC, rfl⟩
  obtain ⟨b, C', hC', h⟩ := mem_iUnion.1 hC
  obtain ⟨rfl, h⟩ := Sigma.mk.inj ((bijective_partArcs hU hd hc).1 (a₁ := ⟨b, C'⟩) (a₂ := ⟨a, C⟩) h)
  exact eq_of_heq h ▸ hC'

/-- A set of classes is a family of sets of classes of the parts. -/
theorem iUnion_image_preimage_partArcs (B : Set (ArcClass ((𝓡∂ 2).boundary P))) :
    ⋃ a, partArcs (U a) '' (partArcs (U a) ⁻¹' B) = B := by
  refine Subset.antisymm (iUnion_subset fun a => image_preimage_subset _ _) fun C hC => ?_
  obtain ⟨⟨a, C'⟩, rfl⟩ := (bijective_partArcs hU hd hc).2 C
  exact mem_iUnion.2 ⟨a, C', hC, rfl⟩

/-- Every strip lies in exactly one part. -/
theorem bijective_partStrips {ι : Type*} (l : ι → Strip P) :
    Bijective fun p : Σ a, {i // range (l i).toFun ⊆ U a} => p.2.1 := by
  have z := middlePoint 0
  constructor
  · rintro ⟨a, i, hi⟩ ⟨b, j, hj⟩ (rfl : i = j)
    obtain rfl : a = b := by
      by_contra hab
      exact disjoint_left.1 (hd hab) (hi ⟨z, rfl⟩) (hj ⟨z, rfl⟩)
    rfl
  · intro i
    obtain ⟨a, ha⟩ := hc ((l i).toFun z)
    exact ⟨⟨a, i, (l i).range_subset (hU a) ha⟩, rfl⟩

/-- The arcs of one part among those of strips of all parts. -/
theorem preimage_arcClasses_sigmaStrips {κ : A → Type*} (l : ∀ a, κ a → Strip (U a)) (a : A) :
    partArcs (U a) ⁻¹' arcClasses (sigmaStrips l) = arcClasses (l a) := by
  rw [← preimage_iUnion_image_partArcs hU hd hc (fun a => arcClasses (l a)) a, arcClasses,
    iUnion_sigma]
  exact congrArg _ (iUnion_congr fun b => (mapArcs_arcClasses _ Subtype.val_injective (l b)).symm)

/-- The arcs of a part among those of strips. -/
theorem preimage_arcClasses {ι : Type*} (l : ι → Strip P) (a : A) :
    partArcs (U a) ⁻¹' arcClasses l = arcClasses (partStrips l (U a)) := by
  rw [← preimage_arcClasses_sigmaStrips hU hd hc (fun b => partStrips l (U b)) a, arcClasses,
    ← (bijective_partStrips hU hd hc l).2.iUnion_comp]
  rfl

/-- The constant arcs of a part. -/
theorem preimage_constantArcs (a : A) :
    partArcs (U a) ⁻¹' constantArcs ((𝓡∂ 2).boundary P) =
      constantArcs ((𝓡∂ 2).boundary (U a)) := by
  rw [← preimage_iUnion_image_partArcs hU hd hc (fun a => constantArcs ((𝓡∂ 2).boundary (U a))) a]
  refine congrArg _ (Subset.antisymm ?_ (iUnion_subset fun b =>
    ArcClass.image_constantArcs_subset _ _))
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨b, hb⟩ := hc x
  refine mem_iUnion.2 ⟨b, _, ⟨⟨⟨x, hb⟩, ?_⟩, rfl⟩, rfl⟩
  rwa [ModelWithCorners.boundary_open]

variable [T2Space P]

/-- Strips form a cut system if those in each part do. -/
theorem isCutSystem_iff_forall {ι : Type*} [Finite ι] (l : ι → Strip P) :
    IsCutSystem l ↔ ∀ a, IsCutSystem (partStrips l (U a)) := by
  let e := Equiv.ofBijective _ (bijective_partStrips hU hd hc l)
  have := Finite.of_equiv _ e.symm
  rw [← isCutSystem_sigma_iff hd hU hc]
  exact ⟨fun h => h.comp_equiv e, fun h => by
    convert! h.comp_equiv e.symm
    exact funext fun i => congrArg l (e.apply_symm_apply i).symm⟩

/-- **Filling systems and components.** -/
theorem isFillingSystem_iff_forall [Finite A] {ι : Type*} (l : ι → Strip P)
    (B : Set (ArcClass ((𝓡∂ 2).boundary P))) :
    IsFillingSystem l B ↔
      ∀ a, IsFillingSystem (partStrips l (U a)) (partArcs (U a) ⁻¹' B) := by
  constructor
  · rintro ⟨n, κ, hκ, rfl⟩ a
    rw [preimage_union, preimage_union, preimage_constantArcs hU hd hc,
      preimage_arcClasses hU hd hc, preimage_arcClasses hU hd hc]
    exact ((isCutSystem_iff_forall hU hd hc κ).1 hκ a).isFillingSystem _
  · intro h
    choose n κ hκ hB using h
    have h1 := ((isCutSystem_sigma_iff hd hU hc).2 hκ).isFillingSystem l
    convert! h1
    rw [← iUnion_image_preimage_partArcs hU hd hc B,
      ← iUnion_image_preimage_partArcs hU hd hc (_ ∪ _)]
    refine iUnion_congr fun a => congrArg _ ?_
    rw [hB, preimage_union, preimage_union, preimage_constantArcs hU hd hc,
      preimage_arcClasses hU hd hc, preimage_arcClasses_sigmaStrips hU hd hc]

/-- The filling systems of a surface are the families of filling systems of its parts. -/
def fillingSystemsEquiv [Finite A] {ι : Type*} (l : ι → Strip P) :
    {B // IsFillingSystem l B} ≃o ∀ a, {B // IsFillingSystem (partStrips l (U a)) B} where
  toFun B a := ⟨partArcs (U a) ⁻¹' B.1, (isFillingSystem_iff_forall hU hd hc l B.1).1 B.2 a⟩
  invFun T := ⟨⋃ a, partArcs (U a) '' (T a).1, (isFillingSystem_iff_forall hU hd hc l _).2 fun a =>
    (preimage_iUnion_image_partArcs hU hd hc (fun a => (T a).1) a).symm ▸ (T a).2⟩
  left_inv B := Subtype.ext (iUnion_image_preimage_partArcs hU hd hc B.1)
  right_inv T := funext fun a =>
    Subtype.ext (preimage_iUnion_image_partArcs hU hd hc (fun a => (T a).1) a)
  map_rel_iff' {B C} := by
    refine ⟨fun h => ?_, fun h a => preimage_mono h⟩
    have h1 : ⋃ a, partArcs (U a) '' (partArcs (U a) ⁻¹' B.1) ⊆
        ⋃ a, partArcs (U a) '' (partArcs (U a) ⁻¹' C.1) := iUnion_mono fun a => image_mono (h a)
    rwa [iUnion_image_preimage_partArcs hU hd hc, iUnion_image_preimage_partArcs hU hd hc] at h1

end StatementNotions.OpenModuli
