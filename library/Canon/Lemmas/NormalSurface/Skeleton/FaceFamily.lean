/-
Families of maps of the faces, glued to a family of maps of the boundary of a tetrahedron.
-/
import Canon.Lemmas.NormalSurface.Skeleton.EdgeIsotopy
import Canon.Lemmas.NormalSurface.TetrahedronExtension
import Mathlib.Analysis.Complex.Tietze

/-!
# Families of face maps

A continuous family of face maps with given values on the sides can be moved to a relabelled
face, and four of them, one for each face, glue to a family of maps of the boundary of the
tetrahedron, which extends continuously over the tetrahedron.

## Main definitions

* `NormalSurface.IsFaceFamily`: a continuous family of face maps with given values on the sides.
* `NormalSurface.transportFamily`: the family moved by a relabelling.

## Main results

* `NormalSurface.exists_boundaryFamily`: the four families glued and extended.
* `NormalSurface.exists_paired`: choices on the pairs of an involution.
* `NormalSurface.IsArcLayout.encard_inter_edgeOf`: the points of a layout on an edge.
-/

open Set

namespace NormalSurface

/-- Objects chosen on one member of each pair of an involution without fixed points. -/
theorem exists_paired {F X : Type*} (p : F → F) (hp : ∀ f, p (p f) = f) (hne : ∀ f, p f ≠ f)
    {P : F → X → Prop} {C : F → X → X → Prop} (h₁ : ∀ f, ∃ x, P f x)
    (h₂ : ∀ f x, P f x → ∃ y, P (p f) y ∧ C f x y)
    (hsymm : ∀ f x y, C f x y → C (p f) y x) :
    ∃ x : F → X, ∀ f, P f (x f) ∧ C f (x f) (x (p f)) := by
  classical
  choose y hy using h₁
  choose z hzP hzC using fun f => h₂ f (y f) (hy f)
  let r : F → F → Prop := WellOrderingRel
  let first : F → Prop := fun f => r f (p f)
  have hex : ∀ f, first (p f) ↔ ¬first f := fun f => by
    show r (p f) (p (p f)) ↔ ¬r f (p f)
    rw [hp]
    refine ⟨fun h h' => Std.Asymm.asymm _ _ h h', fun h => ?_⟩
    rcases trichotomous_of r f (p f) with h' | h' | h'
    · exact absurd h' h
    · exact absurd h'.symm (hne f)
    · exact h'
  let x : F → X := fun f => if first f then y f else z (p f)
  have hfirst : ∀ f, first f → x f = y f ∧ x (p f) = z f := fun f hf =>
    ⟨if_pos hf, by simp only [x, if_neg (mt (hex f).1 (not_not.2 hf)), hp]⟩
  refine ⟨x, fun f => ?_⟩
  by_cases hf : first f
  · obtain ⟨e₁, e₂⟩ := hfirst f hf
    rw [e₁, e₂]
    exact ⟨hy f, hzC f⟩
  · obtain ⟨e₁, e₂⟩ := hfirst (p f) ((hex f).2 hf)
    rw [hp] at e₂
    rw [e₁, e₂]
    have h1 := hzP (p f)
    have h2 := hsymm _ _ _ (hzC (p f))
    rw [hp] at h1 h2
    exact ⟨h1, h2⟩

/-- A relabelling carries a face onto a face. -/
theorem permPoint_mem_faceSet_iff (σ : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4))
    (a : Fin 4) : permPoint σ x ∈ faceSet (σ a) ↔ x ∈ faceSet a :=
  iff_of_eq (congrArg (· = (0 : ℝ)) (permPoint_apply σ x a))

/-- A relabelling carries the boundary of a face onto that of a face. -/
theorem permPoint_mem_faceBoundary_iff (σ : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4))
    (a : Fin 4) : permPoint σ x ∈ faceBoundary (σ a) ↔ x ∈ faceBoundary a := by
  refine and_congr (permPoint_mem_faceSet_iff σ x a) ⟨?_, ?_⟩
  · rintro ⟨i, hi, h0⟩
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact ⟨j, fun e => hi (by rw [e]), by rwa [permPoint_apply] at h0⟩
  · rintro ⟨i, hi, h0⟩
    exact ⟨σ i, σ.injective.ne hi, by rwa [permPoint_apply]⟩

/-- The inverse relabelling. -/
theorem permPoint_inv (σ : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    permPoint σ⁻¹ x = (permPoint σ).symm x := by
  refine DFunLike.ext _ _ fun i => ?_
  show (x : Fin 4 → ℝ) (σ⁻¹.symm i) = (x : Fin 4 → ℝ) (σ i)
  rfl

variable {K : Type*} [TopologicalSpace K] {a : Fin 4}
  {e e' : K → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
  {Φ : K → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}

/-- A continuous family of maps of the face `a` with the values `e` on its sides. -/
structure IsFaceFamily (a : Fin 4) (e Φ : K → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) :
    Prop where
  /-- Each is a face map. -/
  isFaceMap : ∀ s, IsFaceMap a (Φ s)
  /-- They depend continuously on the parameter. -/
  continuousOn : ContinuousOn (fun p : K × stdSimplex ℝ (Fin 4) => Φ p.1 p.2) (univ ×ˢ faceSet a)
  /-- They have the given values on the sides. -/
  eqOn : ∀ s, EqOn (Φ s) (e s) (faceBoundary a)

/-- A family moved by a relabelling of the corners. -/
def transportFamily (σ : Equiv.Perm (Fin 4))
    (Φ : K → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)) :
    K → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) :=
  fun s y => permPoint σ (Φ s ((permPoint σ).symm y))

/-- A moved family is a family of the relabelled face. -/
theorem IsFaceFamily.transport (h : IsFaceFamily a e Φ) (σ : Equiv.Perm (Fin 4))
    (he : ∀ s, ∀ x ∈ faceBoundary a, e' s (permPoint σ x) = permPoint σ (e s x)) :
    IsFaceFamily (σ a) e' (transportFamily σ Φ) := by
  have hmem : ∀ y ∈ faceSet (σ a), (permPoint σ).symm y ∈ faceSet a := fun y hy => by
    rwa [← permPoint_mem_faceSet_iff σ _ a, Homeomorph.apply_symm_apply]
  refine ⟨fun s => ⟨?_, ⟨fun y hy => ?_, fun y hy z hz hyz => ?_, fun y hy => ?_⟩,
    fun y hy i => ?_⟩, ?_, fun s y hy => ?_⟩
  · exact (permPoint σ).continuous.comp_continuousOn
      ((h.isFaceMap s).continuousOn.comp (permPoint σ).symm.continuous.continuousOn hmem)
  · exact (permPoint_mem_faceSet_iff σ _ a).2 ((h.isFaceMap s).bijOn.mapsTo (hmem y hy))
  · exact (permPoint σ).symm.injective
      ((h.isFaceMap s).bijOn.injOn (hmem y hy) (hmem z hz) ((permPoint σ).injective hyz))
  · obtain ⟨x, hx, hxy⟩ := (h.isFaceMap s).bijOn.surjOn (hmem y hy)
    refine ⟨permPoint σ x, (permPoint_mem_faceSet_iff σ x a).2 hx, ?_⟩
    show permPoint σ (Φ s ((permPoint σ).symm (permPoint σ x))) = y
    rw [Homeomorph.symm_apply_apply, hxy, Homeomorph.apply_symm_apply]
  · obtain ⟨j, rfl⟩ := σ.surjective i
    show (permPoint σ _ : Fin 4 → ℝ) (σ j) = 0 ↔ _
    rw [permPoint_apply, (h.isFaceMap s).apply_eq_zero_iff _ (hmem y hy)]
    conv_rhs => rw [← (permPoint σ).apply_symm_apply y, permPoint_apply]
  · exact (permPoint σ).continuous.comp_continuousOn (h.continuousOn.comp
      (continuous_fst.prodMk ((permPoint σ).symm.continuous.comp continuous_snd)).continuousOn
      fun p hp => ⟨mem_univ _, hmem _ hp.2⟩)
  · have hy' : (permPoint σ).symm y ∈ faceBoundary a := by
      rwa [← permPoint_mem_faceBoundary_iff σ _ a, Homeomorph.apply_symm_apply]
    show permPoint σ (Φ s _) = e' s y
    rw [h.eqOn s hy', ← he s _ hy', Homeomorph.apply_symm_apply]

variable [CompactSpace K] [T2Space K]

/-- **The families of the four faces glue and extend over the tetrahedron.** -/
theorem exists_boundaryFamily {Φ : Fin 4 → K → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (h : ∀ a, IsFaceFamily a e (Φ a)) :
    ∃ b : C(K × stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)),
      (∀ a s, ∀ x ∈ faceSet a, b (s, x) = Φ a s x) ∧
      (∀ s, BijOn (fun x => b (s, x)) simplexBoundary simplexBoundary) ∧
      ∀ s, ∀ x ∈ simplexBoundary, ∀ i,
        (b (s, x) : Fin 4 → ℝ) i = 0 ↔ (x : Fin 4 → ℝ) i = 0 := by
  classical
  have hagree : ∀ a a' s x, x ∈ faceSet a → x ∈ faceSet a' → Φ a s x = Φ a' s x := by
    intro a a' s x hx hx'
    by_cases haa : a = a'
    · rw [haa]
    · rw [(h a).eqOn s ⟨hx, a', Ne.symm haa, hx'⟩, (h a').eqOn s ⟨hx', a, haa, hx⟩]
  let f : K × stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun p =>
    if hp : ∃ a, p.2 ∈ faceSet a then Φ hp.choose p.1 p.2 else p.2
  have hf : ∀ a s x, x ∈ faceSet a → f (s, x) = Φ a s x := fun a s x hx => by
    have hp : ∃ a, x ∈ faceSet a := ⟨a, hx⟩
    simp only [f, dif_pos hp]
    exact hagree _ _ s x hp.choose_spec hx
  have hcl : ∀ a, IsClosed (faceSet a) := fun a =>
    isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const
  have hcl' : IsClosed (simplexBoundary) := by
    rw [show simplexBoundary = ⋃ a, faceSet a by ext x; simp [simplexBoundary, faceSet]]
    exact isClosed_iUnion_of_finite hcl
  have hfc : ContinuousOn f (univ ×ˢ simplexBoundary) := by
    refine ((locallyFinite_of_finite _).continuousOn_iUnion
      (fun a => isClosed_univ.prod (hcl a))
      fun a => ((h a).continuousOn).congr fun p hp => hf a p.1 p.2 hp.2).mono fun p hp => ?_
    obtain ⟨a, ha⟩ := hp.2
    exact mem_iUnion.2 ⟨a, mem_univ _, ha⟩
  obtain ⟨Θ, -⟩ := isBallPair_tetrahedron
  have : TietzeExtension (stdSimplex ℝ (Fin 4)) :=
    TietzeExtension.of_homeo ((Homeomorph.Set.univ _).symm.trans Θ)
  obtain ⟨b, hb⟩ := ContinuousMap.exists_restrict_eq
    ((isClosed_univ (X := K)).prod hcl') ⟨_, hfc.domRestrict⟩
  have hb' : ∀ a s x, x ∈ faceSet a → b (s, x) = Φ a s x := fun a s x hx =>
    (congrArg (fun g : C((univ ×ˢ simplexBoundary : Set _), stdSimplex ℝ (Fin 4)) =>
      g ⟨(s, x), mem_univ s, a, hx⟩) hb).trans (hf a s x hx)
  have hzero : ∀ s, ∀ x ∈ simplexBoundary, ∀ i,
      (b (s, x) : Fin 4 → ℝ) i = 0 ↔ (x : Fin 4 → ℝ) i = 0 := by
    rintro s x ⟨a, ha⟩ i
    rw [hb' a s x ha]
    exact ((h a).isFaceMap s).apply_eq_zero_iff x ha i
  refine ⟨b, hb', fun s => ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩, hzero⟩
  · obtain ⟨a, ha⟩ := hx
    exact ⟨a, (hzero s x ⟨a, ha⟩ a).2 ha⟩
  · obtain ⟨a, ha⟩ := hx
    have hxy' : b (s, x) = b (s, y) := hxy
    have hy' : y ∈ faceSet a := (hzero s y hy a).1 (hxy' ▸ (hzero s x ⟨a, ha⟩ a).2 ha)
    rw [hb' a s x ha, hb' a s y hy'] at hxy'
    exact ((h a).isFaceMap s).bijOn.injOn ha hy' hxy'
  · obtain ⟨a, ha⟩ := hy
    obtain ⟨x, hx, rfl⟩ := ((h a).isFaceMap s).bijOn.surjOn ha
    exact ⟨x, ⟨a, hx⟩, hb' a s x hx⟩

variable {n : Fin 4 → ℕ} {L : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}

/-- **A layout has on an edge the ends of the arcs at its two ends.** -/
theorem IsArcLayout.encard_inter_edgeOf (h : IsArcLayout a n L) {b c : Fin 4} (hba : b ≠ a)
    (hca : c ≠ a) (hcb : c ≠ b) :
    (layoutUnion n L ∩ edgeOf b c).encard = ((n b + n c : ℕ) : ℕ∞) := by
  have hex : ∀ q : Fin (n b) ⊕ Fin (n c), ∃ u,
      u ∈ q.elim (fun i : Fin (n b) => L b i) (fun i : Fin (n c) => L c i) ∩ edgeOf b c := by
    rintro (i | i)
    · exact ((h.isCornerArc b i i.2).existsUnique_end hca hcb).exists
    · rw [edgeOf_comm]
      exact ((h.isCornerArc c i i.2).existsUnique_end hba hcb.symm).exists
  choose u hu using hex
  have hset : layoutUnion n L ∩ edgeOf b c = range u := by
    ext y
    constructor
    · rintro ⟨hy, hye⟩
      obtain ⟨d, i, hi, hyi⟩ := mem_layoutUnion.1 hy
      rcases h.corner_of_mem_edgeOf hi hyi hye with rfl | rfl
      · exact ⟨.inl ⟨i, hi⟩,
          ((h.isCornerArc d i hi).existsUnique_end hca hcb).unique (hu (.inl ⟨i, hi⟩)) ⟨hyi, hye⟩⟩
      · have hui := hu (.inr ⟨i, hi⟩)
        rw [edgeOf_comm] at hye hui
        exact ⟨.inr ⟨i, hi⟩,
          ((h.isCornerArc d i hi).existsUnique_end hba hcb.symm).unique hui ⟨hyi, hye⟩⟩
    · rintro ⟨q, rfl⟩
      refine ⟨?_, (hu q).2⟩
      rcases q with i | i
      · exact mem_layoutUnion.2 ⟨b, i, i.2, (hu (.inl i)).1⟩
      · exact mem_layoutUnion.2 ⟨c, i, i.2, (hu (.inr i)).1⟩
  have hinj : Function.Injective u := by
    intro p q hpq
    have hp := (hu p).1
    rw [hpq] at hp
    have hq := (hu q).1
    rcases p with i | i <;> rcases q with j | j
    · by_contra hne
      exact Set.disjoint_left.1 (h.disjoint b i i.2 b j j.2 fun e => hne
        (congrArg Sum.inl (Fin.ext (Prod.mk.inj e).2))) hp hq
    · exact absurd hq (Set.disjoint_left.1 (h.disjoint b i i.2 c j j.2 fun e =>
        hcb (Prod.mk.inj e).1.symm) hp)
    · exact absurd hq (Set.disjoint_left.1 (h.disjoint c i i.2 b j j.2 fun e =>
        hcb (Prod.mk.inj e).1) hp)
    · by_contra hne
      exact Set.disjoint_left.1 (h.disjoint c i i.2 c j j.2 fun e => hne
        (congrArg Sum.inr (Fin.ext (Prod.mk.inj e).2))) hp hq
  rw [hset, ← image_univ, hinj.injOn.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

end NormalSurface
