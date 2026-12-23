/-
Acyclicity of the complexes of interleaved loops of the free model.
-/
import Canon.Lemmas.StableMappingClass.Connectivity.InterleavedLink
import Canon.Lemmas.StableMappingClass.FreeModel.Intersection
import Canon.Lemmas.StableMappingClass.FreeModel.LoopArcs
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Interleaved loops in the free model

An independent system is a finite set of elements with pairwise unlinked translates and
independent classes.  Fix one, `p`, the protected loops.  The sets of loops lying above the ends of
`p` that form with it an independent system and whose ends are interleaved make a complex, acyclic
up to
`⌊(g - #p - 3) / 2⌋`; so are, one vertex less, those lying before a given one.  The geometric
inputs are hypotheses: the arc model's genus, the acyclicity of loops and pairs, and that a system
cuts nothing exactly when its classes are independent.

## Main definitions

* `StableMappingClass.FreeModel.IsIndependentSystem`,
  `StableMappingClass.FreeModel.interleavedFaces`.
-/

namespace StableMappingClass.FreeModel

open Chord Connectivity Finset Surface Surface.Johnson
open Connectivity.ArcModel
open scoped Classical

attribute [local instance] ribbonLinearOrder

variable {g : ℕ}

/-- Elements whose chords at `1` have unlinked translates and independent classes. -/
def IsIndependentSystem (s : Finset (FreeGroup (Fin g ⊕ Fin g))) : Prop :=
  (∀ x ∈ s, ∀ y ∈ s, ∀ u, ¬Linked u (u * x) 1 y) ∧
    LinearIndepOn ℚ homClass (s : Set (FreeGroup (Fin g ⊕ Fin g)))

/-- Interleaved loops above the protected ones, forming an independent system with them. -/
def interleavedFaces (p : Finset (FreeGroup (Fin g ⊕ Fin g))) :
    Set (Finset (FreeGroup (Fin g ⊕ Fin g))) :=
  {s | IsIndependentSystem (s ∪ p) ∧
    (∀ x ∈ s, ∀ e ∈ p, ribbonKey e < ribbonKey x ∧ ribbonKey e⁻¹ < ribbonKey x) ∧
    (∀ x ∈ s, ∀ y ∈ s, ribbonKey x < ribbonKey y⁻¹) ∧
    ∀ x ∈ s, ∀ y ∈ s, ribbonKey x < ribbonKey y → ribbonKey x⁻¹ < ribbonKey y⁻¹}

/-- An independent system does not hold an element with its inverse. -/
theorem IsIndependentSystem.inv_notMem {s : Finset (FreeGroup (Fin g ⊕ Fin g))}
    (h : IsIndependentSystem s) {x : FreeGroup (Fin g ⊕ Fin g)} (hx : x ∈ s) : x⁻¹ ∉ s := by
  intro hx'
  have hne : x ≠ x⁻¹ := by
    intro he
    have h0 := congrArg homClass he
    rw [homClass_inv] at h0
    exact h.2.ne_zero hx (self_eq_neg.1 h0)
  have := linearIndepOn_iff.1 h.2 (Finsupp.single x (1 : ℚ) + Finsupp.single x⁻¹ 1)
    (add_mem (Finsupp.single_mem_supported ℚ 1 hx) (Finsupp.single_mem_supported ℚ 1 hx'))
    (by simp)
  have h1 := congrArg (fun l => l x) this
  simp [hne.symm] at h1

/-- A loop without exponents has no class. -/
theorem homClass_eq_zero {x : FreeGroup (Fin g ⊕ Fin g)} (h : expo x = 0) : homClass x = 0 := by
  funext i
  simp [homClass, h]

variable {hg : 0 < g}

/-- Two ends of arcs of one system have disjoint chord orbits. -/
theorem compat_of_isSystem {ρ : Finset (loopData hg).Arc} (hρ : (loopData hg).IsSystem ρ)
    {d e : (loopData hg).Dart} (hd : (loopData hg).arc d ∈ ρ) (he : (loopData hg).arc e ∈ ρ) :
    (loopData hg).Compat ((loopData hg).arc d) ((loopData hg).arc e) := fun _ hc _ hf =>
  (isSystem_chordsOf _ hρ).not_crosses _ ⟨_, hd, hc⟩ _ ⟨_, he, hf⟩

/-- The ends of an independent system: one for each element, on different and disjoint arcs. -/
theorem IsIndependentSystem.exists_darts (hg : 0 < g) {s : Finset (FreeGroup (Fin g ⊕ Fin g))}
    (hs : IsIndependentSystem s) : ∃ D : Finset (loopData hg).Dart, D.image loopOf = s ∧
      Set.InjOn (loopData hg).arc D ∧ (loopData hg).IsSystem (D.image (loopData hg).arc) ∧
      LinearIndepOn ℚ (homClass ∘ loopOf) (D : Set (loopData hg).Dart) := by
  refine ⟨s.preimage loopOf loopOf_injective.injOn, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_image, mem_preimage]
    refine ⟨fun ⟨d, hd, he⟩ => he ▸ hd, fun hx => ?_⟩
    obtain ⟨d, hd⟩ := exists_loopOf_eq (hg := hg)
      (isArcChord_of_expo_ne_zero hg (fun h0 => hs.2.ne_zero hx (homClass_eq_zero h0))
        (hs.1 x hx x hx))
    exact ⟨d, hd ▸ hx, hd⟩
  · intro d hd e he h
    rcases (loopData hg).eq_or_eq_rev d e h with rfl | rfl
    · rfl
    · simp only [coe_preimage, Set.mem_preimage, mem_coe, loopOf_rev] at hd he
      exact absurd he (hs.inv_notMem hd)
  · intro a ha b hb _
    obtain ⟨d, hd, rfl⟩ := mem_image.1 ha
    obtain ⟨e, he, rfl⟩ := mem_image.1 hb
    exact compat_iff.2 (hs.1 _ (mem_preimage.1 hd) _ (mem_preimage.1 he))
  · exact (hs.2.mono (Set.image_subset_iff.2 (by simp))).comp_of_image loopOf_injective.injOn

variable {gen : Set (FreeGroup (Fin g ⊕ Fin g)) → ℕ}
  {hgen : IsRegionGenus (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ gen}
  {hbound : ∃ B, ∀ ρ, (loopData hg).IsSystem ρ → ρ.card ≤ B}

variable (hg hgen hbound) in
/-- The arc model of the free model. -/
noncomputable abbrev loopModel : ArcModel :=
  { arcModel (isSurface_freeGroup hg) hgen hbound with toArcData := loopData hg }

variable (hloop : (loopModel hg hgen hbound).LoopsAcyclic AcyclicUpTo)
  (hpairs : (loopModel hg hgen hbound).PairsAcyclicOrSlide)
  (hstay : ∀ D : Finset (loopData hg).Dart, Set.InjOn (loopData hg).arc D →
    (loopData hg).IsSystem (D.image (loopData hg).arc) →
    ((loopModel hg hgen hbound).Stays ∅ (D.image (loopData hg).arc) ↔
      LinearIndepOn ℚ (homClass ∘ loopOf) (D : Set (loopData hg).Dart)))
  (hgenus : g ≤ gen Set.univ)

/-- The gap above all ends of a system at the point. -/
noncomputable def topGap (ρ : Finset (loopData hg).Arc) : (loopData hg).Gap :=
  let o := Quotient.mk (orbitSetoid ⊤ Set.univ) ⟨(1 : FreeGroup (Fin g ⊕ Fin g)), trivial⟩
  (o, (loopData hg).ends ρ o)

/-- The top gap is a gap. -/
theorem isGap_topGap (ρ : Finset (loopData hg).Arc) : (loopData hg).IsGap ρ (topGap ρ) :=
  ⟨Subset.rfl, fun _ _ _ hf _ => hf⟩

/-- An end lies in the top gap exactly when it is above all ends of the system. -/
theorem gapOf_eq_topGap {ρ : Finset (loopData hg).Arc} {d : (loopData hg).Dart} :
    (loopData hg).gapOf ρ d = topGap ρ ↔ ∀ e, (loopData hg).arc e ∈ ρ → e < d := by
  have ho : (loopData hg).origin d = (topGap ρ).1 := pt_eq _ _
  simp only [ArcData.gapOf, topGap] at ho ⊢
  rw [ho, Prod.ext_iff, eq_self_iff_true, true_and, filter_eq_self]
  exact ⟨fun h e he => h e (ArcData.mem_ends.2 ⟨he, pt_eq _ _⟩), fun h e he =>
    h e (ArcData.mem_ends.1 he).1⟩

/-- The empty system has one region, the whole surface. -/
theorem gapSet_empty {G : (loopData hg).Gap} :
    gapSet (∅ : Finset (loopData hg).Arc) G = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun z => ⟨trivial, fun y hy => ?_, fun c hc => ?_⟩
  · obtain ⟨a, ha, -⟩ := hy
    exact absurd ha (notMem_empty a)
  · obtain ⟨a, ha, -⟩ := hc
    exact absurd ha (notMem_empty a)

include hgenus in
/-- The region above a system that cuts nothing has genus at least `g` less the number of
arcs. -/
theorem le_genus_topGap {ρ : Finset (loopData hg).Arc} (hρ : (loopData hg).IsSystem ρ)
    (hst : (loopModel hg hgen hbound).Stays ∅ ρ) :
    g ≤ (loopModel hg hgen hbound).genus ρ
      ((loopModel hg hgen hbound).region ρ (topGap ρ)) + ρ.card := by
  refine hgenus.trans ?_
  have h := (genus_le_add_of_stays hρ (empty_subset ρ) hst (isGap_topGap ρ)).trans
    (Nat.add_le_add_left (card_le_card sdiff_subset) _)
  refine le_trans (le_of_eq ?_) h
  change gen Set.univ = orbitGenus gen (setOrbit ⊤ (gapSet ∅ _))
  refine .trans ?_
    (congrArg (fun R => orbitGenus gen (setOrbit ⊤ R)) (gapSet_empty (hg := hg))).symm
  refine (orbitGenus_setOrbit hgen (hρ.mono (empty_subset ρ)) ?_).symm
  refine ⟨⟨subset_rfl, fun a _ b _ c hc => ?_⟩, fun _ hS _ => hS.1⟩
  obtain ⟨v, hv, -⟩ := hc
  exact absurd hv (notMem_empty v)

/-- The element at the lower end of an arc. -/
noncomputable def lowLoop (v : (loopModel hg hgen hbound).Arc) : FreeGroup (Fin g ⊕ Fin g) :=
  loopOf (hg := hg) ((loopModel hg hgen hbound).lowEnd v)

/-- An arc is determined by its lower element. -/
theorem lowLoop_injective :
    Function.Injective (lowLoop (hg := hg) (hgen := hgen) (hbound := hbound)) :=
  (loopOf_injective (hg := hg)).comp (lowEnd_injective (M := loopModel hg hgen hbound))

/-- The element at the upper end is the inverse. -/
theorem loopOf_highEnd (v : (loopModel hg hgen hbound).Arc) :
    loopOf (hg := hg) ((loopModel hg hgen hbound).highEnd v) = (lowLoop v)⁻¹ :=
  loopOf_rev _

/-- The orders of loops by their lower and by their upper ends, in keys. -/
theorem before_iff {v w : (loopModel hg hgen hbound).Arc} :
    ((loopModel hg hgen hbound).LowBefore v w ↔
        ribbonKey (lowLoop v) < ribbonKey (lowLoop w)) ∧
      ((loopModel hg hgen hbound).HighBefore v w ↔
        ribbonKey (lowLoop v)⁻¹ < ribbonKey (lowLoop w)⁻¹) := by
  refine ⟨loopOf_lt_iff (hg := hg), (loopOf_lt_iff (hg := hg)).trans ?_⟩
  rw [loopOf_highEnd, loopOf_highEnd]

variable {p : Finset (FreeGroup (Fin g ⊕ Fin g))} {Dp : Finset (loopData hg).Dart}
  (hp : IsIndependentSystem p) (hDp : Dp.image loopOf = p) (hDinj : Set.InjOn (loopData hg).arc Dp)

include hp hstay hDp hDinj in
/-- The interleaved systems above the protected loops are the interleaved faces. -/
theorem image_interleaved :
    Finset.image lowLoop ''
      {τ | τ ∈ (loopModel hg hgen hbound).noSeqSystems (Dp.image (loopData hg).arc)
          (topGap (Dp.image (loopData hg).arc)) ∧
        ∀ u ∈ τ, ∀ v ∈ τ, Ordered.InOrder (loopModel hg hgen hbound).LowBefore
          (loopModel hg hgen hbound).HighBefore u v} = interleavedFaces p := by
  set ρ := Dp.image (loopData hg).arc with hρdef
  have hρ : (loopData hg).IsSystem ρ := by
    intro a ha b hb _
    obtain ⟨d, hd, rfl⟩ := mem_image.1 ha
    obtain ⟨e, he, rfl⟩ := mem_image.1 hb
    exact compat_iff.2 (hp.1 _ (hDp ▸ mem_image_of_mem _ hd) _ (hDp ▸ mem_image_of_mem _ he))
  have hli : LinearIndepOn ℚ (homClass ∘ loopOf) (Dp : Set (loopData hg).Dart) :=
    (hp.2.mono (by rw [← hDp, coe_image])).comp_of_image loopOf_injective.injOn
  have hstρ : (loopModel hg hgen hbound).Stays ∅ ρ := (hstay Dp hDinj hρ).2 hli
  have hend : ∀ e : (loopData hg).Dart, (loopData hg).arc e ∈ ρ →
      loopOf e ∈ p ∨ (loopOf e)⁻¹ ∈ p := by
    intro e he
    obtain ⟨d, hd, hde⟩ := mem_image.1 he
    rcases (loopData hg).eq_or_eq_rev d e hde with rfl | rfl
    · exact Or.inl (hDp ▸ mem_image_of_mem _ hd)
    · refine Or.inr (hDp ▸ ?_)
      rw [loopOf_rev, inv_inv]
      exact mem_image_of_mem _ hd
  have hpend : ∀ x ∈ p, ∃ e : (loopData hg).Dart, (loopData hg).arc e ∈ ρ ∧ loopOf e = x := by
    intro x hx
    rw [← hDp] at hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact ⟨e, mem_image_of_mem _ he, rfl⟩
  have habove : ∀ d : (loopData hg).Dart, (loopData hg).gapOf ρ d = topGap ρ ↔
      ∀ e ∈ p, ribbonKey e < ribbonKey (loopOf d) ∧ ribbonKey e⁻¹ < ribbonKey (loopOf d) := by
    intro d
    rw [gapOf_eq_topGap]
    constructor
    · intro h x hx
      obtain ⟨e, he, rfl⟩ := hpend x hx
      refine ⟨loopOf_lt_iff.1 (h e he), ?_⟩
      rw [← loopOf_rev]
      exact loopOf_lt_iff.1 (h _ (by rwa [(loopData hg).arc_rev]))
    · intro h e he
      refine loopOf_lt_iff.2 ?_
      rcases hend e he with hx | hx
      · exact (h _ hx).1
      · simpa using (h _ hx).2
  ext s
  constructor
  · rintro ⟨τ, ⟨hτ, hord⟩, rfl⟩
    obtain ⟨⟨⟨hdisj, hs, hj⟩, hst⟩, hno⟩ := hτ
    have hgap : ∀ v ∈ τ, (loopData hg).gapOf ρ ((loopModel hg hgen hbound).lowEnd v) = topGap ρ :=
        fun v hv => by
      obtain ⟨d, hd, h₁, h₂⟩ := hj v hv
      rw [mem_singleton] at h₁ h₂
      rcases eq_lowEnd_or_eq_highEnd hd with rfl | rfl
      · exact h₁
      · rw [ArcModel.highEnd, (loopModel hg hgen hbound).rev_rev] at h₂
        exact h₂
    have harc : ∀ v, (loopData hg).arc ((loopModel hg hgen hbound).lowEnd v) = v := fun v =>
      arc_lowEnd (M := loopModel hg hgen hbound) (v := v)
    let D : Finset (loopData hg).Dart := τ.image (loopModel hg hgen hbound).lowEnd ∪ Dp
    have hD : D.image (loopData hg).arc = ρ ∪ τ := by
      rw [image_union, image_image, union_comm]
      congr 1
      simp [Function.comp_def, harc]
    have hinj : Set.InjOn (loopData hg).arc (D : Set (loopData hg).Dart) := by
      intro d hd e he h
      simp only [D, coe_union, coe_image, Set.mem_union, Set.mem_image, mem_coe] at hd he
      rcases hd with ⟨v, hv, rfl⟩ | hd <;> rcases he with ⟨w, hw, rfl⟩ | he
      · rw [harc, harc] at h
        rw [h]
      · rw [harc] at h
        exact absurd (h ▸ mem_image_of_mem _ he) (Finset.disjoint_left.1 hdisj hv)
      · rw [harc] at h
        exact absurd (h ▸ mem_image_of_mem _ hd) (Finset.disjoint_left.1 hdisj hw)
      · exact hDinj hd he h
    have himage : D.image loopOf = τ.image lowLoop ∪ p := by
      rw [image_union, image_image, hDp]
      rfl
    refine ⟨⟨fun x hx y hy => ?_, ?_⟩, fun x hx e he => ?_, fun x hx y hy => ?_,
      fun x hx y hy h => ?_⟩
    · rw [← himage] at hx hy
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hx
      obtain ⟨e, he, rfl⟩ := mem_image.1 hy
      exact compat_iff.1 (compat_of_isSystem hs (hD ▸ mem_image_of_mem _ hd)
        (hD ▸ mem_image_of_mem _ he))
    · rw [← himage, coe_image]
      refine ((hstay D hinj (hD.symm ▸ hs)).1 (hD.symm ▸ ?_)).image_of_comp
      exact hstρ.trans hst (empty_subset _) subset_union_left
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      exact (habove _).1 (hgap v hv) e he
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      rw [← loopOf_highEnd]
      refine loopOf_lt_iff.1 (lt_of_le_of_ne (not_lt.1 fun h =>
        hno v hv w hw (inSeq_iff.2 (Or.inl h))) fun h => ?_)
      have hvw : v = w := by rw [← arc_lowEnd (v := v), h, arc_highEnd]
      exact lowEnd_lt_highEnd.ne (hvw ▸ h)
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      exact before_iff.2.1 ((hord v hv w hw).1.1 (before_iff.1.2 h))
  · rintro ⟨hsys, hab, hlo, hmono⟩
    obtain ⟨D, hDs, hinj, hDsys, hDli⟩ := hsys.exists_darts hg
    let Ds := D.filter fun d => loopOf d ∈ s
    have hlow : ∀ d ∈ Ds, (loopModel hg hgen hbound).lowEnd ((loopData hg).arc d) = d :=
        fun d hd => by
      refine (eq_lowEnd rfl (loopOf_lt_iff.2 ?_)).symm
      have h' : loopOf ((loopData hg).rev d) = (loopOf d)⁻¹ := loopOf_rev d
      rw [h']
      exact hlo _ (mem_filter.1 hd).2 _ (mem_filter.1 hd).2
    have hDsplit : D = Ds ∪ Dp := by
      ext d
      have h₁ : d ∈ D ↔ loopOf d ∈ s ∪ p := by
        rw [← hDs, mem_image]
        exact ⟨fun h => ⟨d, h, rfl⟩, fun ⟨e, he, h⟩ => loopOf_injective h ▸ he⟩
      have h₂ : d ∈ Dp ↔ loopOf d ∈ p := by
        rw [← hDp, mem_image]
        exact ⟨fun h => ⟨d, h, rfl⟩, fun ⟨e, he, h⟩ => loopOf_injective h ▸ he⟩
      simp only [Ds, mem_union, mem_filter, h₁, h₂]
      tauto
    have hρτ : ρ ∪ Ds.image (loopData hg).arc = D.image (loopData hg).arc := by
      rw [hDsplit, image_union, union_comm]
    have hsD : Ds.image loopOf = s := by
      ext x
      simp only [Ds, mem_image, mem_filter]
      refine ⟨fun ⟨d, hd, he⟩ => he ▸ hd.2, fun hx => ?_⟩
      obtain ⟨d, hd, rfl⟩ := mem_image.1 (hDs.symm ▸ mem_union_left p hx)
      exact ⟨d, ⟨hd, hx⟩, rfl⟩
    have hjoin : ∀ d ∈ Ds, (loopData hg).gapOf ρ d = topGap ρ ∧
        (loopData hg).gapOf ρ ((loopData hg).rev d) = topGap ρ := by
      intro d hd
      have hx : loopOf d ∈ s := (mem_filter.1 hd).2
      refine ⟨(habove d).2 fun e he => hab _ hx e he, (habove _).2 fun e he => ?_⟩
      have hlt := hlo _ hx _ hx
      have h' : loopOf ((loopData hg).rev d) = (loopOf d)⁻¹ := loopOf_rev d
      rw [h']
      exact ⟨(hab _ hx e he).1.trans hlt, (hab _ hx e he).2.trans hlt⟩
    refine ⟨Ds.image (loopData hg).arc, ⟨⟨⟨⟨?_, hρτ ▸ hDsys, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · refine Finset.disjoint_left.2 fun v hv hv' => ?_
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hv
      exact lt_irrefl d (gapOf_eq_topGap.1 (hjoin d hd).1 d hv')
    · intro v hv
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hv
      exact ⟨d, rfl, mem_singleton.2 (hjoin d hd).1, mem_singleton.2 (hjoin d hd).2⟩
    · refine Stays.right ?_ (hρτ ▸ hDsys) (empty_subset _) subset_union_left
      rw [hρτ]
      exact (hstay D hinj hDsys).2 hDli
    · intro v hv w hw hseq
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hv
      obtain ⟨e, he, rfl⟩ := mem_image.1 hw
      rcases inSeq_iff.1 hseq with h | h <;> replace h := (loopOf_lt_iff (hg := hg)).1 h <;>
        rw [loopOf_highEnd, lowLoop, hlow d hd, hlow e he] at h
      · exact lt_asymm h (hlo _ (mem_filter.1 hd).2 _ (mem_filter.1 he).2)
      · exact lt_asymm h (hlo _ (mem_filter.1 he).2 _ (mem_filter.1 hd).2)
    · intro v hv w hw
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hv
      obtain ⟨e, he, rfl⟩ := mem_image.1 hw
      simp only [Ordered.InOrder, before_iff.1, before_iff.2, lowLoop, hlow d hd, hlow e he]
      have hds : loopOf d ∈ s := (mem_filter.1 hd).2
      have hes : loopOf e ∈ s := (mem_filter.1 he).2
      have key : ∀ x ∈ s, ∀ y ∈ s,
          (ribbonKey x < ribbonKey y ↔ ribbonKey x⁻¹ < ribbonKey y⁻¹) := fun x hx y hy =>
        ⟨hmono x hx y hy, fun h => ((lt_trichotomy (ribbonKey x) (ribbonKey y)).resolve_right
          fun h' => h'.elim (fun he => h.ne (by rw [ribbonKey_injective he]))
            fun hgt => lt_asymm h (hmono y hy x hx hgt))⟩
      exact ⟨key _ hds _ hes, key _ hes _ hds⟩
    · rw [image_image, ← hsD]
      exact image_congr fun d hd => by simp only [Function.comp_apply, lowLoop, hlow d hd]

include hloop hpairs hstay hgenus hp in
/-- **Interleaved loops above protected ones are acyclic** up to `⌊(g - #p - 3) / 2⌋`. -/
theorem acyclic_interleavedFaces : Acyclic (interleavedFaces p) ((g - p.card + 1) / 2) := by
  obtain ⟨Dp, hDp, hDinj, hρ, hli⟩ := hp.exists_darts hg
  rw [← image_interleaved hstay hp hDp hDinj]
  refine Acyclic.image (Acyclic.mono
    (acyclic_interleaved hloop hpairs hρ (isGap_topGap _)) ?_) lowLoop_injective.injOn
  have h := le_genus_topGap (hgen := hgen) (hbound := hbound) hgenus hρ ((hstay Dp hDinj hρ).2 hli)
  have hcard : (Dp.image (loopData hg).arc).card = p.card := by
    rw [card_image_of_injOn hDinj, ← hDp, card_image_of_injective _ loopOf_injective]
  omega

include hloop hpairs hstay hgenus hp in
/-- **Interleaved loops before a given one are acyclic** up to `⌊(g - #p - 4) / 2⌋`. -/
theorem acyclic_interleavedFaces_before {y : FreeGroup (Fin g ⊕ Fin g)}
    (hy : {y} ∈ interleavedFaces p) :
    Acyclic {s | y ∉ s ∧ insert y s ∈ interleavedFaces p ∧
      ∀ x ∈ s, ribbonKey x < ribbonKey y} ((g - p.card) / 2) := by
  obtain ⟨Dp, hDp, hDinj, hρ, hli⟩ := hp.exists_darts hg
  have him := image_interleaved (hgen := hgen) (hbound := hbound) hstay hp hDp hDinj
  rw [← him] at hy
  obtain ⟨τ₀, hτ₀, hτy⟩ := hy
  obtain ⟨v, hv, hvy⟩ := mem_image.1 (hτy.symm ▸ mem_singleton_self y :
    y ∈ τ₀.image lowLoop)
  obtain rfl : τ₀ = {v} := eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => lowLoop_injective
    ((mem_singleton.1 (hτy ▸ mem_image_of_mem lowLoop hw)).trans hvy.symm)⟩
  have hK : {s | y ∉ s ∧ insert y s ∈ interleavedFaces p ∧
      ∀ x ∈ s, ribbonKey x < ribbonKey y} =
      Finset.image lowLoop ''
        {τ | v ∉ τ ∧ insert v τ ∈ (loopModel hg hgen hbound).noSeqSystems
            (Dp.image (loopData hg).arc) (topGap (Dp.image (loopData hg).arc)) ∧
          (∀ u ∈ insert v τ, ∀ w ∈ insert v τ, Ordered.InOrder
            (loopModel hg hgen hbound).LowBefore (loopModel hg hgen hbound).HighBefore u w) ∧
          ∀ u ∈ τ, (loopModel hg hgen hbound).LowBefore u v} := by
    ext s
    constructor
    · rintro ⟨hys, hs, hlt⟩
      rw [← him] at hs
      obtain ⟨τ, ⟨hτ, hord⟩, hτs⟩ := hs
      have hvτ : v ∈ τ := by
        obtain ⟨w, hw, hwy⟩ := mem_image.1 (hτs.symm ▸ mem_insert_self y s :
          y ∈ τ.image lowLoop)
        rwa [← lowLoop_injective (hwy.trans hvy.symm)]
      have hes : (τ.erase v).image lowLoop = s := by
        rw [image_erase lowLoop_injective, hτs, hvy, erase_insert hys]
      refine ⟨τ.erase v, ⟨notMem_erase _ _, by rwa [insert_erase hvτ],
        by rwa [insert_erase hvτ], fun u hu => before_iff.1.2 ?_⟩, hes⟩
      rw [hvy]
      exact hlt _ (hes ▸ mem_image_of_mem _ hu)
    · rintro ⟨τ, ⟨hvτ, hτ, hord, hlt⟩, rfl⟩
      refine ⟨fun hmem => ?_, ?_, fun x hx => ?_⟩
      · obtain ⟨w, hw, hwy⟩ := mem_image.1 hmem
        exact hvτ (lowLoop_injective (hwy.trans hvy.symm) ▸ hw)
      · rw [← him]
        exact ⟨insert v τ, ⟨hτ, hord⟩, by rw [image_insert, hvy]⟩
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
        exact hvy ▸ before_iff.1.1 (hlt w hw)
  rw [hK]
  refine Acyclic.image (Acyclic.mono
    (acyclic_interleavedBefore hloop hpairs hρ (isGap_topGap _) hτ₀.1) ?_) lowLoop_injective.injOn
  have h := le_genus_topGap (hgen := hgen) (hbound := hbound) hgenus hρ ((hstay Dp hDinj hρ).2 hli)
  have hcard : (Dp.image (loopData hg).arc).card = p.card := by
    rw [card_image_of_injOn hDinj, ← hDp, card_image_of_injective _ loopOf_injective]
  omega

end StableMappingClass.FreeModel
