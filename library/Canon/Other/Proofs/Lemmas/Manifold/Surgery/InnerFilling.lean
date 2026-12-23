import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Mathlib.Topology.Separation.Hausdorff

/-!
# Surgery inside a tube

Some tubes of a family lie inside a tube `τ` as copies of tubes in the standard solid torus. The
filling of the family contains every filling of the inner tubes; when the latter is again a solid
torus, whose meridian is a curve of slope `s` on the boundary, the filling of the family is the
filling of `τ` and the other tubes, with `s` on `τ`.

## Main definitions

* `Canon.FillsToSlope`: surgery on tubes in the solid torus gives a solid torus with a meridian of
  a given slope.

## Main results

* `Canon.IsDehnFillingBy.exists_inner_map`: the filling of inner tubes inside that of the family.
* `Canon.IsDehnFillingBy.exists_replace`: the filling of the family as one of fewer tubes.
-/

noncomputable section

open Set Topology

namespace Canon

open SolidTorus

variable {ι κ X N : Type*} [Finite ι] [Finite κ] [TopologicalSpace X] [TopologicalSpace N]

omit [Finite ι] in
theorem IsTubeFamily.isClosed_tubeExterior {T : ι → SolidTorus → X} (hT : IsTubeFamily T) :
    IsClosed (tubeExterior T) := by
  simp only [tubeExterior, isClosed_compl_iff]
  refine isOpen_iUnion fun i => ?_
  have h := (hT.isTube i).isClosed_knotExterior
  simpa only [tubeExterior, Set.iUnion_const, isClosed_compl_iff] using h

/-- A homeomorphism of the solid torus given on the boundary takes no other point to it. -/
theorem exists_boundaryMap_of_apply_eq {Ψ : SolidTorus ≃ₜ SolidTorus} {β : Torus ≃ₜ Torus}
    (hΨ : ∀ t, Ψ (boundaryMap t) = boundaryMap (β t)) {p : SolidTorus} {x : Torus}
    (hp : Ψ p = boundaryMap x) : ∃ t, p = boundaryMap t :=
  ⟨β.symm x, Ψ.injective (by rw [hp, hΨ, β.apply_symm_apply])⟩

variable {T : ι → SolidTorus → X} {hT : IsTubeFamily T} {t : ι → Slope}
  {j : tubeExterior T → N} {h : ι → SolidTorus → N}
  {τ : SolidTorus → X} {χ : κ → SolidTorus → SolidTorus} {em : κ ↪ ι}
  {hχ : IsTubeFamily χ} {P : Type*} [TopologicalSpace P] {j₀ : tubeExterior χ → P}
  {h₀ : κ → SolidTorus → P}

omit [Finite ι] [Finite κ] [TopologicalSpace N] in
/-- The exterior of the inner tubes goes to the exterior of the family. -/
theorem apply_mem_tubeExterior (hτ : IsTube τ) (hin : ∀ k, T (em k) = τ ∘ χ k)
    (hout : ∀ i ∉ range em, Disjoint (range (T i)) (range τ)) (q : tubeExterior χ) :
    τ q ∈ tubeExterior T := by
  simp only [tubeExterior, mem_compl_iff, mem_iUnion, not_exists]
  rintro i ⟨p, hp, e⟩
  by_cases hi : i ∈ range em
  · obtain ⟨k, rfl⟩ := hi
    rw [hin] at e
    have hq : χ k p = q := hτ.isEmbedding.injective e
    exact q.2 (mem_iUnion.2 ⟨k, p, hp, hq⟩)
  · exact disjoint_left.1 (hout i hi) ⟨p, rfl⟩ ⟨q, e.symm⟩

namespace IsDehnFillingBy

/-- The filling of the inner tubes embeds in the filling of the family, over the inclusion of
their exterior, onto the image of the exterior and the solid tori of the inner tubes. -/
theorem exists_inner_map [T2Space N] (hf : IsDehnFillingBy hT.boundaryTorus t j h)
    (hτ : IsTube τ) (hin : ∀ k, T (em k) = τ ∘ χ k)
    (hout : ∀ i ∉ range em, Disjoint (range (T i)) (range τ))
    (hg : IsDehnFillingBy hχ.boundaryTorus (t ∘ em) j₀ h₀) :
    ∃ F : P → N, IsClosedEmbedding F ∧
      (∀ q, F (j₀ q) = j ⟨τ q, apply_mem_tubeExterior hτ hin hout q⟩) ∧
      (∀ k, range (F ∘ h₀ k) = range (h (em k))) ∧
      range F = (j '' (Subtype.val ⁻¹' range τ)) ∪ ⋃ k, range (h (em k)) := by
  set ι₀ : tubeExterior χ → tubeExterior T := fun q => ⟨τ q, apply_mem_tubeExterior hτ hin hout q⟩
  have hι : Continuous ι₀ := (hτ.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
  have hιi : Function.Injective ι₀ := fun a b e =>
    Subtype.ext (hτ.isEmbedding.injective (congrArg Subtype.val e :))
  have he : ∀ k x, ι₀ (hχ.boundaryTorus k x) = hT.boundaryTorus (em k) x := fun k x =>
    Subtype.ext (congrFun (hin k) (boundaryMap x)).symm
  choose φ hφ using hg.exists_gluingMap
  choose φ' hφ' using fun k => hf.exists_gluingMap (em k)
  choose Ψ hΨ using fun k => exists_extension_of_isRepresentedBy
    (hg.isRepresentedBy_gluingMap k (hφ k)) (hf.isRepresentedBy_gluingMap (em k) (hφ' k))
  have hc : ∀ k p a, h₀ k p = j₀ a → h (em k) (Ψ k p) = (j ∘ ι₀) a := fun k p a hpa =>
    hg.apply_extension_eq (h' := fun k => h (em k)) (hφ k)
      (fun x => (congrArg j (he k (φ' k x))).trans (hφ' k x)) (hΨ k) hpa
  obtain ⟨F, hFj, hFh⟩ := hg.exists_map_of_continuous (hf.isClosedEmbedding.continuous.comp hι)
    (fun k => (hf.isClosedEmbedding_solidTorus (em k)).continuous) Ψ hc
  have hcov : ∀ x : P, (∃ a, j₀ a = x) ∨ ∃ k p, h₀ k p = x := fun x => by
    simpa using (hg.union_eq_univ ▸ mem_univ x : x ∈ range j₀ ∪ ⋃ k, range (h₀ k))
  have hmix : ∀ a k p, F (h₀ k p) = F (j₀ a) → h₀ k p = j₀ a := by
    intro a k p e
    have hm : h (em k) (Ψ k p) ∈ h (em k) '' SolidTorus.boundary :=
      hf.inter_eq (em k) ▸ ⟨⟨ι₀ a, by rw [← hFh, e, hFj]; rfl⟩, mem_range_self _⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hm
    obtain ⟨y, rfl⟩ := exists_boundaryMap_of_apply_eq
      (Ψ := Ψ k) (β := (φ k).trans (φ' k).symm) (hΨ k)
      ((hf.isClosedEmbedding_solidTorus (em k)).injective hx).symm
    have hb : j₀ (hχ.boundaryTorus k (φ k y)) = h₀ k (boundaryMap y) := hφ k y
    rw [← hb, hFj, hFj] at e
    rw [← hb, hιi (hf.isClosedEmbedding.injective e)]
  have hinj : Function.Injective F := by
    intro x y e
    rcases hcov x with ⟨a, rfl⟩ | ⟨k, p, rfl⟩ <;> rcases hcov y with ⟨b, rfl⟩ | ⟨l, r, rfl⟩
    · rw [hFj, hFj] at e
      rw [hιi (hf.isClosedEmbedding.injective e)]
    · exact (hmix a l r e.symm).symm
    · exact hmix b k p e
    · rw [hFh, hFh] at e
      obtain rfl : k = l := by
        by_contra hkl
        exact disjoint_left.1 (hf.disjoint (em.injective.ne hkl)) ⟨_, rfl⟩ ⟨_, e.symm⟩
      rw [(Ψ k).injective ((hf.isClosedEmbedding_solidTorus (em k)).injective e)]
  have : CompactSpace P := ⟨by
    have := isCompact_iff_compactSpace.1 hχ.isClosed_tubeExterior.isCompact
    rw [← hg.union_eq_univ]
    exact (isCompact_range hg.isClosedEmbedding.continuous).union
      (isCompact_iUnion fun k => isCompact_range (hg.isClosedEmbedding_solidTorus k).continuous)⟩
  have hk : ∀ k, range (F ∘ h₀ k) = range (h (em k)) := fun k => by
    rw [show F ∘ h₀ k = h (em k) ∘ Ψ k from funext (hFh k), (Ψ k).surjective.range_comp]
  refine ⟨F, F.continuous.isClosedEmbedding hinj, hFj, hk, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rcases hcov y with ⟨a, rfl⟩ | ⟨k, p, rfl⟩
    · exact .inl ⟨ι₀ a, mem_range_self _, (hFj a).symm⟩
    · exact .inr (mem_iUnion.2 ⟨k, Ψ k p, (hFh k p).symm⟩)
  · rintro (⟨a, ⟨q, hq⟩, rfl⟩ | hx)
    · have hqχ : q ∈ tubeExterior χ := by
        simp only [tubeExterior, mem_compl_iff, mem_iUnion, not_exists]
        rintro k ⟨p, hp, rfl⟩
        exact a.2 (mem_iUnion.2 ⟨em k, p, hp, by rw [hin k]; exact hq⟩)
      exact ⟨j₀ ⟨q, hqχ⟩, (hFj _).trans (congrArg j (Subtype.ext hq))⟩
    · obtain ⟨k, hk'⟩ := mem_iUnion.1 hx
      rw [← hk k] at hk'
      obtain ⟨p, rfl⟩ := hk'
      exact mem_range_self _

end IsDehnFillingBy

/-- Surgery along the slopes `t` on the tubes `χ` in the solid torus gives a solid torus, whose
boundary is that of the old one and whose meridian is a curve of slope `s` there. -/
def FillsToSlope (hχ : IsTubeFamily χ) (t : κ → Slope) (s : Slope) : Prop :=
  ∃ (j₀ : tubeExterior χ → SolidTorus) (h₀ : κ → SolidTorus → SolidTorus) (A : Torus ≃ₜ Torus),
    IsDehnFillingBy hχ.boundaryTorus t j₀ h₀ ∧ s.IsRepresentedBy (A '' meridian) ∧
      (∀ k, range (χ k) ⊆ openPart) ∧
      ∀ x (q : tubeExterior χ), (q : SolidTorus) = boundaryMap (A x) → j₀ q = boundaryMap x

/-- The tube `τ` with the tubes of the family outside `em`. -/
def replaceTubes (T : ι → SolidTorus → X) (τ : SolidTorus → X) (em : κ ↪ ι) :
    Option {i // i ∉ range em} → SolidTorus → X :=
  fun o => o.elim τ fun i => T i

omit [Finite ι] [Finite κ] [TopologicalSpace N] in
/-- The tube and the outer tubes are a family. -/
theorem isTubeFamily_replaceTubes (hT : IsTubeFamily T) (hτ : IsTube τ)
    (hout : ∀ i ∉ range em, Disjoint (range (T i)) (range τ)) :
    IsTubeFamily (replaceTubes T τ em) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i)
    exacts [hτ, hT.isTube i]
  · rintro (_ | i) (_ | l) hne
    exacts [absurd rfl hne, (hout l l.2).symm, hout i i.2,
      hT.disjoint fun e => hne (congrArg some (Subtype.ext e))]

namespace IsDehnFillingBy

/-- If surgery on the inner tubes gives a solid torus, the filling of the family is the filling
of the tube and of the outer tubes, by maps equal to the old ones outside the tube. -/
theorem exists_replace [T2Space N] (hf : IsDehnFillingBy hT.boundaryTorus t j h)
    (hτ : IsTube τ) (hin : ∀ k, T (em k) = τ ∘ χ k)
    (hout : ∀ i ∉ range em, Disjoint (range (T i)) (range τ)) {s : Slope}
    (hs : FillsToSlope hχ (t ∘ em) s) :
    ∃ (j' : tubeExterior (replaceTubes T τ em) → N) (h' : SolidTorus → N),
      IsDehnFillingBy (isTubeFamily_replaceTubes hT hτ hout).boundaryTorus
        (fun o => o.elim s fun i => t i) j' (fun o => o.elim h' fun i => h i) ∧
      ∀ (q : tubeExterior (replaceTubes T τ em)) (hq : (q : X) ∈ tubeExterior T),
        j' q = j ⟨q, hq⟩ := by
  obtain ⟨j₀, h₀, A, hg, hA, hχin, hbd⟩ := hs
  obtain ⟨F, hF, hFj, hFk, hFr⟩ := hf.exists_inner_map hτ hin hout hg
  set T' := replaceTubes T τ em
  have hT' : IsTubeFamily T' := isTubeFamily_replaceTubes hT hτ hout
  have hsub : tubeExterior T' ⊆ tubeExterior T := by
    intro x hx hx'
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx'
    by_cases hi : i ∈ range em
    · obtain ⟨k, rfl⟩ := hi
      exact hx (mem_iUnion.2 ⟨none, χ k p, hχin k ⟨p, rfl⟩, (congrFun (hin k) p).symm⟩)
    · exact hx (mem_iUnion.2 ⟨some ⟨i, hi⟩, p, hp, rfl⟩)
  set j' : tubeExterior T' → N := j ∘ Set.inclusion hsub
  have hb : ∀ x, boundaryMap (A x) ∈ tubeExterior χ := fun x hx => by
    obtain ⟨k, p, -, hp⟩ := mem_iUnion.1 hx
    exact boundaryMap_notMem_openPart (A x) (hp ▸ hχin k ⟨p, rfl⟩)
  have hglue : ∀ x, F (boundaryMap x) = j' (hT'.boundaryTorus none (A x)) := fun x => by
    rw [← hbd x ⟨_, hb x⟩ rfl, hFj]
    rfl
  have hj' : IsClosedEmbedding j' := hf.isClosedEmbedding.comp
    ⟨Topology.IsEmbedding.inclusion hsub, by
      rw [Set.range_inclusion]
      exact hT'.isClosed_tubeExterior.preimage continuous_subtype_val⟩
  have hemb : ∀ o, IsEmbedding (hT'.boundaryTorus o) := fun o =>
    ((hT'.isTube o).isEmbedding.comp
      (continuous_boundaryMap.isClosedEmbedding boundaryMap_injective).isEmbedding).codRestrict _ _
  have himage : j' '' range (hT'.boundaryTorus none) = F '' SolidTorus.boundary := by
    rw [SolidTorus.boundary, ← range_comp, ← range_comp]
    exact (A.surjective.range_comp _).symm.trans
      (congrArg range (funext fun x => (hglue x).symm))
  have houter : ∀ (i : {i // i ∉ range em}) x,
      j' (hT'.boundaryTorus (some i) x) = j (hT.boundaryTorus i x) := fun _ _ => rfl
  refine ⟨j', F, ?_, fun q hq => rfl⟩
  refine ⟨hemb, hj', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    exacts [hF, hf.isClosedEmbedding_solidTorus i]
  · have key : ∀ i : {i // i ∉ range em}, Disjoint (range F) (range (h i)) := fun i => by
      rw [hFr, disjoint_union_left, disjoint_iUnion_left]
      refine ⟨disjoint_left.2 ?_, fun k => hf.disjoint fun e => i.2 ⟨k, e⟩⟩
      rintro _ ⟨a, ha, rfl⟩ hi
      have hm : j a ∈ h i '' SolidTorus.boundary := hf.inter_eq i ▸ ⟨⟨a, rfl⟩, hi⟩
      rw [← hf.image_torus i] at hm
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hm
      rw [← hf.isClosedEmbedding.injective hx] at ha
      exact disjoint_left.1 (hout i i.2) ⟨_, rfl⟩ ha
    rintro (_ | i) (_ | l) hne
    exacts [absurd rfl hne, key l, (key i).symm,
      hf.disjoint fun e => hne (congrArg some (Subtype.ext e))]
  · refine eq_univ_of_forall fun x => ?_
    rcases (hf.union_eq_univ ▸ mem_univ x : x ∈ range j ∪ ⋃ i, range (h i)) with ⟨a, rfl⟩ | hx
    · by_cases ha : (a : X) ∈ tubeExterior T'
      · exact .inl ⟨⟨a, ha⟩, rfl⟩
      · obtain ⟨_ | i, p, hp, e⟩ := mem_iUnion.1 (not_not.1 ha)
        · refine .inr (mem_iUnion.2 ⟨none, ?_⟩)
          show j a ∈ range F
          rw [hFr]
          exact .inl ⟨a, ⟨p, e⟩, rfl⟩
        · exact absurd (mem_iUnion.2 ⟨i.1, p, hp, e⟩ : (a : X) ∈ ⋃ l, T l '' openPart) a.2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      refine .inr (mem_iUnion.2 ?_)
      by_cases hm : i ∈ range em
      · obtain ⟨k, rfl⟩ := hm
        refine ⟨none, ?_⟩
        show x ∈ range F
        rw [hFr]
        exact .inr (mem_iUnion.2 ⟨k, hi⟩)
      · exact ⟨some ⟨i, hm⟩, hi⟩
  · rintro (_ | i)
    · refine subset_antisymm ?_ (subset_inter ?_ (image_subset_range _ _))
      · rintro x ⟨⟨a, rfl⟩, ha⟩
        change _ ∈ range F at ha
        rw [hFr] at ha
        have hnot : ∀ p, p ∈ openPart → τ p ≠ a := fun p hp e =>
          a.2 (mem_iUnion.2 ⟨none, p, hp, e⟩)
        rcases ha with ⟨b, ⟨p, hp⟩, hb'⟩ | ha
        · obtain rfl := hf.isClosedEmbedding.injective hb'
          rcases (openPart_union_range_boundaryMap ▸ mem_univ p :
            p ∈ openPart ∪ range boundaryMap) with hp' | ⟨y, rfl⟩
          · exact absurd hp (hnot p hp')
          · refine ⟨boundaryMap (A.symm y), mem_range_self _, (hglue _).trans ?_⟩
            rw [A.apply_symm_apply]
            exact congrArg j (Subtype.ext hp)
        · obtain ⟨k, hk⟩ := mem_iUnion.1 ha
          have hm : j' a ∈ h (em k) '' SolidTorus.boundary :=
            hf.inter_eq (em k) ▸ ⟨⟨_, rfl⟩, hk⟩
          rw [← hf.image_torus] at hm
          obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hm
          have := congrArg Subtype.val (hf.isClosedEmbedding.injective hy)
          change T (em k) (boundaryMap y) = a at this
          rw [hin] at this
          exact absurd this (hnot _ (hχin k ⟨_, rfl⟩))
      · show F '' SolidTorus.boundary ⊆ range j'
        rw [← himage]
        exact image_subset_range _ _
    · refine subset_antisymm ?_ ?_
      · rintro x ⟨⟨a, rfl⟩, hx⟩
        show _ ∈ h i '' SolidTorus.boundary
        rw [← hf.inter_eq i]
        exact ⟨⟨_, rfl⟩, hx⟩
      · rintro x hx
        refine ⟨?_, image_subset_range _ _ hx⟩
        change x ∈ h i '' SolidTorus.boundary at hx
        rw [← hf.image_torus i] at hx
        obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hx
        exact ⟨hT'.boundaryTorus (some i) y, houter i y⟩
  · rintro (_ | i)
    · exact himage
    · show _ = h i '' SolidTorus.boundary
      rw [← hf.image_torus i, ← range_comp, ← range_comp]
      exact congrArg range (funext (houter i))
  · rintro (_ | i)
    · show s.IsRepresentedBy _
      convert hA using 1
      ext x
      have hx : j' (hT'.boundaryTorus none x) = F (boundaryMap (A.symm x)) := by
        rw [hglue, A.apply_symm_apply]
      show j' (hT'.boundaryTorus none x) ∈ (F ∘ boundaryMap) '' meridian ↔ _
      rw [hx]
      refine (Function.Injective.mem_set_image (f := F ∘ boundaryMap)
        (hF.injective.comp boundaryMap_injective) (a := A.symm x)).trans ?_
      exact ⟨fun e => ⟨_, e, A.apply_symm_apply x⟩, fun ⟨y, hy, e⟩ => by simpa [← e] using hy⟩
    · exact hf.meridian_slope i

end IsDehnFillingBy

end Canon

end
