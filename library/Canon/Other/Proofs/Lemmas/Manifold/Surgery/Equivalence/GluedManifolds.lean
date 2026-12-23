import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Relation

/-!
# Manifolds glued along collars exist and are unique

If one gluing of two collared pieces gives a closed manifold, so does every gluing whose map
respects the orientations. Two gluings are diffeomorphic, preserving orientation, if a
diffeomorphism of the first piece carries one gluing map to the other at the positive end.

## Main results

* `Canon.IsGluedAlong.gluedManifold`, `Canon.IsGluedAlong.isGluedAlong_gluedManifold`
* `Canon.IsGluedAlong.isSurgeryEquivalent_of_comparison`
* `Canon.IsGluedAlong.isSurgeryEquivalent_self`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [Nonempty F]
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [IsManifold (𝓡 3) ∞ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
  [IsManifold (𝓡 3) ∞ B]
  {oA : ManifoldOrientation (𝓡 3) A} {oB : ManifoldOrientation (𝓡 3) B}
  {CA : F × ℝ → A} {CB : F × ℝ → B} {M N : ClosedOrientedManifold 3}

namespace IsGlueData

variable {φ : F → F} {jA : A → M.carrier} {jB : B → M.carrier}

omit [Nonempty F] [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The first piece as an open embedding. -/
theorem isOpenEmbedding_left (g : IsGlueData oA oB CA CB φ jA jB) : IsOpenEmbedding jA :=
  IsLocalHomeomorph.isOpenEmbedding_of_injective g.isLocalDiffeomorph_left.isLocalHomeomorph
    g.injective_left

omit [Nonempty F] [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The second piece as an open embedding. -/
theorem isOpenEmbedding_right (g : IsGlueData oA oB CA CB φ jA jB) : IsOpenEmbedding jB :=
  IsLocalHomeomorph.isOpenEmbedding_of_injective g.isLocalDiffeomorph_right.isLocalHomeomorph
    g.injective_right

end IsGlueData

/-- The part of a piece which is not at positive times of the collar. -/
def lowerPart (C : F × ℝ → A) : Set A := (C '' (univ ×ˢ Ioi 0))ᶜ

namespace IsCollar

omit [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B] in
/-- The space glued along collars is Hausdorff. -/
theorem t2Space_openGluing [T2Space A] [T2Space B] (hA : IsCollar CA) (hB : IsCollar CB)
    (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) : T2Space (OpenGluing (collarMap hA hB ψ)) := by
  have hs := collarMap_source hA hB ψ
  have ht := collarMap_target hA hB ψ
  refine OpenGluing.t2Space fun a ha b hb =>
    ⟨(CA '' (univ ×ˢ Ici 0))ᶜ, (hA.isClosed_ends 0).isOpen_compl.mem_nhds
        fun h' => ha (ht.symm ▸ image_subset_range _ _ h'),
      (CB '' (univ ×ˢ Ici 0))ᶜ, (hB.isClosed_ends 0).isOpen_compl.mem_nhds
        fun h' => hb (hs.symm ▸ image_subset_range _ _ h'),
      fun x hx hxs hU => ?_⟩
  rw [hs] at hxs
  obtain ⟨⟨p, t⟩, rfl⟩ := hxs
  have ht' : t < 0 := not_le.1 fun h' => hx ⟨(p, t), ⟨mem_univ _, h'⟩, rfl⟩
  exact hU ⟨(ψ p, -t), ⟨mem_univ _, neg_nonneg.2 ht'.le⟩, (collarMap_apply hA hB ψ p t).symm⟩

omit [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B] in
/-- The space glued along collars is compact if the lower parts of the pieces are. -/
theorem compactSpace_openGluing (hA : IsCollar CA) (hB : IsCollar CB)
    (hKA : IsCompact (lowerPart CA)) (hKB : IsCompact (lowerPart CB))
    (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) : CompactSpace (OpenGluing (collarMap hA hB ψ)) := by
  have hs := collarMap_source hA hB ψ
  refine OpenGluing.compactSpace hKA hKB fun x => ?_
  obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
  · by_cases ha : a ∈ CA '' (univ ×ˢ Ioi 0)
    · obtain ⟨⟨q, s⟩, ⟨-, hq : 0 < s⟩, rfl⟩ := ha
      refine .inr ⟨CB (ψ.symm q, -s), ?_, ?_⟩
      · rintro ⟨⟨q', s'⟩, ⟨-, hs' : 0 < s'⟩, e⟩
        have := congrArg Prod.snd (hB.injective e)
        simp only at this
        linarith
      · exact (OpenGluing.left_eq_right_iff.2
          ⟨hs ▸ mem_range_self _, by rw [collarMap_apply]; simp⟩).symm
    · exact .inl ⟨a, ha, rfl⟩
  · exact .inr ⟨b, fun h' => hb (hs.symm ▸ image_subset_range _ _ h'), rfl⟩

/-- A closed manifold made by gluing collared pieces is glued along its map. -/
theorem isGluedAlong_openGluing (hA : IsCollar CA) (hB : IsCollar CB) (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hψ : ∀ b ∈ (collarMap hA hB ψ).source, PreservesOrientationAt oB oA (collarMap hA hB ψ) b)
    [T2Space (OpenGluing (collarMap hA hB ψ))] [CompactSpace (OpenGluing (collarMap hA hB ψ))] :
    IsGluedAlong
      { carrier := OpenGluing (collarMap hA hB ψ), orientation := OpenGluing.orientation hψ }
      oA oB CA CB ψ := by
  have hs := collarMap_source hA hB ψ
  refine ⟨OpenGluing.left _, OpenGluing.right _,
    { isLocalDiffeomorph_left := OpenGluing.isLocalDiffeomorph_left
      isLocalDiffeomorph_right := OpenGluing.isLocalDiffeomorph_right
      injective_left := OpenGluing.left_injective
      injective_right := OpenGluing.right_injective
      preservesOrientation_left := OpenGluing.isOrientationPreserving_left hψ
      preservesOrientation_right := OpenGluing.isOrientationPreserving_right hψ
      cover := eq_univ_iff_forall.2 fun x =>
        (OpenGluing.exists_left_or_right x).imp id fun ⟨b, _, e⟩ => ⟨b, e⟩
      eq_iff := fun a b => OpenGluing.left_eq_right_iff.trans ⟨?_, ?_⟩ }⟩
  · rintro ⟨hb, rfl⟩
    rw [hs] at hb
    obtain ⟨⟨p, t⟩, rfl⟩ := hb
    exact ⟨p, t, rfl, collarMap_apply hA hB ψ p t⟩
  · rintro ⟨p, t, rfl, rfl⟩
    exact ⟨hs ▸ mem_range_self _, collarMap_apply hA hB ψ p t⟩

end IsCollar

namespace IsGluedAlong

variable (hA : IsCollar CA) (hB : IsCollar CB) {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}

include hA hB in
omit [Nonempty F] in
/-- In a glued manifold the lower parts of the pieces are compact. -/
theorem isCompact_lowerPart (h : IsGluedAlong M oA oB CA CB φ) :
    IsCompact (lowerPart CA) ∧ IsCompact (lowerPart CB) := by
  obtain ⟨jA, jB, g⟩ := h
  have hcl : ∀ x, x ∈ range jA ∪ range jB := eq_univ_iff_forall.1 g.cover
  have eA : jA '' lowerPart CA = (jB '' (CB '' (univ ×ˢ Ici 0))ᶜ)ᶜ := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
      obtain ⟨p, t, rfl, rfl⟩ := (g.eq_iff a b).1 e.symm
      by_cases ht : t < 0
      · exact ha ⟨(φ p, -t), ⟨mem_univ _, neg_pos.2 ht⟩, rfl⟩
      · exact hb ⟨(p, t), ⟨mem_univ _, not_lt.1 ht⟩, rfl⟩
    · intro hx
      rcases hcl x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · refine ⟨a, fun ha => hx ?_, rfl⟩
        obtain ⟨⟨q, s⟩, ⟨-, hs : 0 < s⟩, rfl⟩ := ha
        refine ⟨CB (φ.symm q, -s), ?_, ?_⟩
        · rintro ⟨⟨q', s'⟩, ⟨-, hs' : 0 ≤ s'⟩, e⟩
          have := congrArg Prod.snd (hB.injective e)
          simp only at this
          linarith
        · exact ((g.eq_iff _ _).2 ⟨φ.symm q, -s, rfl, by simp⟩).symm
      · by_cases hb : b ∈ CB '' (univ ×ˢ Ici 0)
        · obtain ⟨⟨p, t⟩, ⟨-, ht : 0 ≤ t⟩, rfl⟩ := hb
          refine ⟨CA (φ p, -t), ?_, (g.eq_iff _ _).2 ⟨p, t, rfl, rfl⟩⟩
          rintro ⟨⟨q, s⟩, ⟨-, hs : 0 < s⟩, e⟩
          have := congrArg Prod.snd (hA.injective e)
          simp only at this
          linarith
        · exact absurd ⟨b, hb, rfl⟩ hx
  have eB : jB '' lowerPart CB = (jA '' (CA '' (univ ×ˢ Ici 0))ᶜ)ᶜ := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩ ⟨a, ha, e⟩
      obtain ⟨p, t, rfl, rfl⟩ := (g.eq_iff a b).1 e
      by_cases ht : 0 < t
      · exact hb ⟨(p, t), ⟨mem_univ _, ht⟩, rfl⟩
      · exact ha ⟨(φ p, -t), ⟨mem_univ _, neg_nonneg.2 (not_lt.1 ht)⟩, rfl⟩
    · intro hx
      rcases hcl x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · by_cases ha : a ∈ CA '' (univ ×ˢ Ici 0)
        · obtain ⟨⟨q, s⟩, ⟨-, hs : 0 ≤ s⟩, rfl⟩ := ha
          refine ⟨CB (φ.symm q, -s), ?_,
            ((g.eq_iff _ _).2 ⟨φ.symm q, -s, rfl, by simp⟩).symm⟩
          rintro ⟨⟨q', s'⟩, ⟨-, hs' : 0 < s'⟩, e⟩
          have := congrArg Prod.snd (hB.injective e)
          simp only at this
          linarith
        · exact absurd ⟨a, ha, rfl⟩ hx
      · refine ⟨b, fun hb => hx ?_, rfl⟩
        obtain ⟨⟨p, t⟩, ⟨-, ht : 0 < t⟩, rfl⟩ := hb
        refine ⟨CA (φ p, -t), ?_, (g.eq_iff _ _).2 ⟨p, t, rfl, rfl⟩⟩
        rintro ⟨⟨q, s⟩, ⟨-, hs : 0 ≤ s⟩, e⟩
        have := congrArg Prod.snd (hA.injective e)
        simp only at this
        linarith
  constructor
  · exact g.isOpenEmbedding_left.isInducing.isCompact_iff.2 (eA ▸
      (g.isOpenEmbedding_right.isOpenMap _
        (hB.isClosed_ends 0).isOpen_compl).isClosed_compl.isCompact)
  · exact g.isOpenEmbedding_right.isInducing.isCompact_iff.2 (eB ▸
      (g.isOpenEmbedding_left.isOpenMap _
        (hA.isClosed_ends 0).isOpen_compl).isClosed_compl.isCompact)

include hA hB in
/-- If some gluing gives a closed manifold, every gluing map gives a Hausdorff compact space. -/
theorem t2Space_and_compactSpace_openGluing [T2Space A] [T2Space B]
    (h : IsGluedAlong M oA oB CA CB φ) (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) :
    T2Space (OpenGluing (collarMap hA hB ψ)) ∧ CompactSpace (OpenGluing (collarMap hA hB ψ)) :=
  ⟨hA.t2Space_openGluing hB ψ,
    hA.compactSpace_openGluing hB (h.isCompact_lowerPart hA hB).1 (h.isCompact_lowerPart hA hB).2 ψ⟩

/-- The manifold glued by a map which respects the orientations, when some gluing of the pieces
gives a closed manifold. -/
def gluedManifold [T2Space A] [T2Space B] (h : IsGluedAlong M oA oB CA CB φ)
    (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hψ : ∀ b ∈ (collarMap hA hB ψ).source, PreservesOrientationAt oB oA (collarMap hA hB ψ) b) :
    ClosedOrientedManifold 3 :=
  haveI := (h.t2Space_and_compactSpace_openGluing hA hB ψ).1
  haveI := (h.t2Space_and_compactSpace_openGluing hA hB ψ).2
  { carrier := OpenGluing (collarMap hA hB ψ), orientation := OpenGluing.orientation hψ }

include hA hB in
/-- The glued manifold is glued along its map. -/
theorem isGluedAlong_gluedManifold [T2Space A] [T2Space B] (h : IsGluedAlong M oA oB CA CB φ)
    (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hψ : ∀ b ∈ (collarMap hA hB ψ).source, PreservesOrientationAt oB oA (collarMap hA hB ψ) b) :
    IsGluedAlong (h.gluedManifold hA hB ψ hψ) oA oB CA CB ψ := by
  have := (h.t2Space_and_compactSpace_openGluing hA hB ψ).1
  have := (h.t2Space_and_compactSpace_openGluing hA hB ψ).2
  exact hA.isGluedAlong_openGluing hB ψ hψ

/-- A diffeomorphism of the first piece which carries one gluing to the other at the positive
end gives a diffeomorphism of the glued manifolds. -/
theorem isSurgeryEquivalent_of_comparison {φ φ' : F → F} (hB : IsCollar CB)
    (h : IsGluedAlong M oA oB CA CB φ) (h' : IsGluedAlong N oA oB CA CB φ')
    {D : A → A} (hDb : Bijective D) (hDl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ D)
    (hDo : ∀ a, PreservesOrientationAt oA oA D a) {c : ℝ}
    (hD : ∀ p t, c ≤ t → D (CA (φ p, t)) = CA (φ' p, t)) :
    IsSurgeryEquivalent M N := by
  classical
  obtain ⟨jA, jB, g⟩ := h
  obtain ⟨kA, kB, g'⟩ := h'
  have : Nonempty A := ⟨CA (Classical.arbitrary _, 0)⟩
  have : Nonempty B := ⟨CB (Classical.arbitrary _, 0)⟩
  let f : M.carrier → N.carrier := fun x =>
    if x ∈ range jA then kA (D (invFun jA x)) else kB (invFun jB x)
  have hfA : ∀ a, f (jA a) = kA (D a) := fun a => by
    change ite _ _ _ = _
    rw [if_pos (mem_range_self a), leftInverse_invFun g.injective_left]
  have hfB : ∀ b, b ∉ range CB → f (jB b) = kB b := fun b hb => by
    change ite _ _ _ = _
    rw [if_neg, leftInverse_invFun g.injective_right]
    rintro ⟨a, e⟩
    obtain ⟨p, t, rfl, -⟩ := (g.eq_iff a b).1 e
    exact hb (mem_range_self _)
  have hsplit : ∀ x, (∃ a, jA a = x) ∨ ∃ b ∉ range CB, jB b = x := by
    intro x
    rcases eq_univ_iff_forall.1 g.cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact .inl ⟨a, rfl⟩
    · by_cases hb : b ∈ range CB
      · obtain ⟨⟨p, t⟩, rfl⟩ := hb
        exact .inl ⟨_, (g.eq_iff _ _).2 ⟨p, t, rfl, rfl⟩⟩
      · exact .inr ⟨b, hb, rfl⟩
  have hsplit' : ∀ a b, b ∉ range CB → kA a ≠ kB b := fun a b hb e => by
    obtain ⟨p, t, rfl, -⟩ := (g'.eq_iff a b).1 e
    exact hb (mem_range_self _)
  have hbij : Bijective f := by
    constructor
    · intro x y e
      rcases hsplit x with ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ <;>
        rcases hsplit y with ⟨a', rfl⟩ | ⟨b', hb', rfl⟩
      · rw [hfA, hfA] at e
        rw [hDb.injective (g'.injective_left e)]
      · rw [hfA, hfB b' hb'] at e
        exact absurd e (hsplit' _ _ hb')
      · rw [hfA, hfB b hb] at e
        exact absurd e.symm (hsplit' _ _ hb)
      · rw [hfB b hb, hfB b' hb'] at e
        rw [g'.injective_right e]
    · intro y
      rcases eq_univ_iff_forall.1 g'.cover y with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · obtain ⟨a₀, rfl⟩ := hDb.surjective a
        exact ⟨jA a₀, hfA a₀⟩
      · by_cases hb : b ∈ range CB
        · obtain ⟨⟨p, t⟩, rfl⟩ := hb
          obtain ⟨a₀, ha₀⟩ := hDb.surjective (CA (φ' p, -t))
          exact ⟨jA a₀, by rw [hfA, ha₀]; exact (g'.eq_iff _ _).2 ⟨p, t, rfl, rfl⟩⟩
        · exact ⟨jB b, hfB b hb⟩
  have hBeq : ∀ b, b ∉ range CB → f ∘ jB =ᶠ[𝓝 b] kB := fun b hb => by
    filter_upwards [(hB.isClosed_ends (-c)).isOpen_compl.mem_nhds
      fun h' => hb (image_subset_range _ _ h')] with y hy
    by_cases hyr : y ∈ range CB
    · obtain ⟨⟨p, t⟩, rfl⟩ := hyr
      have ht : c ≤ -t := by
        have : ¬-c ≤ t := fun h' => hy ⟨(p, t), ⟨mem_univ _, h'⟩, rfl⟩
        linarith [not_le.1 this]
      rw [comp_apply, ← (g.eq_iff _ _).2 ⟨p, t, rfl, rfl⟩, hfA, hD p (-t) ht]
      exact (g'.eq_iff _ _).2 ⟨p, t, rfl, rfl⟩
    · exact hfB y hyr
  refine ⟨0, _, _, f, isSurgeryExchange_elim0 hbij (fun x => ?_) fun x => ?_⟩
  · rcases hsplit x with ⟨a, rfl⟩ | ⟨b, hb, rfl⟩
    · refine (g.isLocalDiffeomorph_left a).of_comp_right ?_
      rw [show f ∘ jA = kA ∘ D from funext hfA]
      exact (hDl a).comp _ _ (g'.isLocalDiffeomorph_left _)
    · exact (g.isLocalDiffeomorph_right b).of_comp_right
        ((g'.isLocalDiffeomorph_right b).congr_of_eventuallyEq (hBeq b hb))
  · rcases hsplit x with ⟨a, rfl⟩ | ⟨b, hb, rfl⟩
    · have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (jA a) := by
        refine (g.isLocalDiffeomorph_left a).of_comp_right ?_
        rw [show f ∘ jA = kA ∘ D from funext hfA]
        exact (hDl a).comp _ _ (g'.isLocalDiffeomorph_left _)
      refine PreservesOrientationAt.of_comp_right (g.preservesOrientation_left a) ?_
        (hl.mdifferentiableAt (by simp)) ((g.isLocalDiffeomorph_left a).mdifferentiableAt (by simp))
      rw [show f ∘ jA = kA ∘ D from funext hfA]
      exact PreservesOrientationAt.comp (g := kA) (g'.preservesOrientation_left _) (hDo a)
        ((g'.isLocalDiffeomorph_left _).mdifferentiableAt (by simp))
        ((hDl a).mdifferentiableAt (by simp))
    · refine PreservesOrientationAt.of_comp_right (g.preservesOrientation_right b) ?_
        (((g.isLocalDiffeomorph_right b).of_comp_right
          ((g'.isLocalDiffeomorph_right b).congr_of_eventuallyEq (hBeq b hb))).mdifferentiableAt
            (by simp))
        ((g.isLocalDiffeomorph_right b).mdifferentiableAt (by simp))
      exact PreservesOrientationAt.congr (f := kB) (g'.preservesOrientation_right b) (hBeq b hb)

/-- Two manifolds glued along the same map are orientation-preservingly diffeomorphic. -/
theorem isSurgeryEquivalent_self {φ : F → F} (hB : IsCollar CB)
    (h : IsGluedAlong M oA oB CA CB φ) (h' : IsGluedAlong N oA oB CA CB φ) :
    IsSurgeryEquivalent M N :=
  h.isSurgeryEquivalent_of_comparison hB h' bijective_id
    (Diffeomorph.refl (𝓡 3) A ∞).isLocalDiffeomorph (fun _ => preservesOrientationAt_id _)
    (c := 0) fun _ _ _ => rfl

end IsGluedAlong

end Canon
