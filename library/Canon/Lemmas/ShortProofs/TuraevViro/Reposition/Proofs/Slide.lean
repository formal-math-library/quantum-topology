/-
A slide realised on a surface with a planar model, the new star lowered.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.PathSpine
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.Chord

/-!
# A slide on a surface with a planar model

A triangulated surface with a planar model has a spine in the closed lower half and a crosscut of
its cell which an isotopy lowers with that half.  A disc of labels with a path of inner edges
between the ends of the crosscut gives a triangulation of the surface with the spine unmoved and
the path as a chord, and one isotopy fixed on the circles lowers the chord and the paths of the
spine.

## Main results

* `exists_slide_lowered`: the statement.
-/

open Set Function Metric Manifold BordismB AbstractSimplicialComplex TriangulationB TuraevViro
  TuraevViro.Surfaces
open scoped Topology Manifold unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

/-- A path of the spine has the same curve in a triangulation with the points of the spine. -/
theorem isPathCurve_of_samePoints {M : Type*} [TopologicalSpace M] {V : Type*} [LinearOrder V]
    {T T' : TriangulationB M} {ρ : Fin T.numVertices → V} {ρ' : Fin T'.numVertices → V}
    {E : Set (Finset V)} (h : SamePoints T T' ρ ρ' E) {m : ℕ} (hm : 0 < m)
    {v : Fin (m + 1) → Fin T.numVertices} {v' : Fin (m + 1) → Fin T'.numVertices}
    (hlab : ∀ a, ρ (v a) = ρ' (v' a))
    (hE : ∀ a : Fin m, ({ρ (v a.castSucc), ρ (v a.succ)} : Finset V) ∈ E)
    (hface : ∀ a : Fin m, ({v' a.castSucc, v' a.succ} : Finset _) ∈ T'.complex.faces) {α : ℝ → M}
    (hα : IsPathCurve (L := T.complex) T.toHomeomorph v α) :
    IsPathCurve (L := T'.complex) T'.toHomeomorph v' α := fun t ht => by
  have hy' := pathPoint_mem_stdRealization hm hface ht
  obtain ⟨hy, e⟩ := hα t ht
  refine ⟨hy', e.trans ?_⟩
  obtain ⟨a, s, hs, hts⟩ := exists_param hm ht
  let z : stdSimplex ℝ (Fin 2) := ⟨![1 - s, s],
    Fin.forall_fin_two.2 ⟨by simp [hs.2], by simp [hs.1]⟩, by simp⟩
  have hz : ∀ {k : ℕ} (u : Fin (m + 1) → Fin k),
      (stdSimplex.map ![u a.castSucc, u a.succ] z : Fin k → ℝ) = pathPoint u t := fun {k} u => by
    rw [pathPoint_eq u a hs hts]
    have hz : (z : Fin 2 → ℝ) = Pi.single 0 (1 - s) + Pi.single 1 s := by
      funext b
      fin_cases b
      · simp [z]
        rfl
      · simp [z]
        rfl
    show affineImage _ (z : Fin 2 → ℝ) = _
    rw [hz, affineImage_add, affineImage_single, affineImage_single]
    simp
  refine ((congrArg T.toHomeomorph (Subtype.ext (hz v).symm)).trans
    (h _ _ _ _ (hlab a.castSucc) (hlab a.succ) (hE a) z ((hz v).symm ▸ hy)
      ((hz v').symm ▸ hy'))).trans (congrArg T'.toHomeomorph (Subtype.ext (hz v')))

variable {N : ClosedOrientedManifold 1} {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier} {V : Type*} [LinearOrder V]
  {Q : ∀ T : SurfaceTriangulation reversed S p, (Fin T.triangulation.numVertices → V) → Prop}

open Classical in
/-- **A slide realised with the star lowered.**  The crosscut `c` runs between the vertices `i`
and `j` of the rim and `P` lowers it with the closed lower half, where the paths `v` of the spine
run.  Some triangulation of the surface has the property, the disc `D₂` with the labels and the
same points on the spine, and one isotopy fixed on the circles lowers the chord and the paths. -/
theorem exists_slide_lowered [Infinite V] [PreconnectedSpace S.carrier] [T2Space S.carrier]
    {F : S.carrier → ℂ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 F) (hFi : Injective F)
    (hFd : ∀ z, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) F z))
    {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    (hρ : StrictMono ρ) {U : Type*} [Fintype U] [DecidableEq U] {w : List U}
    {D : Finset (Finset U)} (hd : Disc w D) {π : U → Fin T.triangulation.numVertices}
    (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hone : ∃ s ∈ sides w, ∀ s' ∈ sides w,
      ({π s'.1, π s'.2} : Finset (Fin T.triangulation.numVertices)) = {π s.1, π s.2} → s' = s)
    {q : (U → ℝ) → ℂ} (hq : IsCoordinates q w D) {χ : ℂ → S.carrier} (hcell : IsCell χ)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ T.triangulation.complex.stdRealization,
      χ (q y) = T.triangulation.toHomeomorph ⟨_, hy⟩)
    {κ : S.carrier → ℂ} {k : ℕ} {cen rad : Fin k → ℝ}
    (hcirc : rimPoints κ cen rad ⊆ χ '' sphere 0 1)
    {c : ℝ → ℂ} (hc : IsCrosscut c) {i j : U} (hi : i ∈ w) (hj : j ∈ w)
    (hc0 : c 0 = q (Pi.single i 1)) (hc1 : c 1 = q (Pi.single j 1))
    {P : I → S.carrier → S.carrier} (hP : IsIsotopyFixing (rimPoints κ cen rad) P)
    (hdown : ∀ z, z ∉ rimPoints κ cen rad → (κ z).im ≤ 0 → (κ (P 1 z)).im < 0)
    {o x : S.carrier} (hlow : IsLowerArc κ cen rad o x (P 1 ∘ χ ∘ c))
    {N' : ℕ} {m : Fin N' → ℕ} (hm : ∀ l, 0 < m l)
    {v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices} (hv : ∀ l, Injective (v l))
    (hside : ∀ l (a : Fin (m l)), ∃ s ∈ sides w,
      ({π s.1, π s.2} : Finset _) = {v l a.castSucc, v l a.succ})
    {α : Fin N' → ℝ → S.carrier}
    (hαv : ∀ l, IsPathCurve (L := T.triangulation.complex) T.triangulation.toHomeomorph (v l) (α l))
    {e' : Fin N' → S.carrier} (hα : ∀ l, IsLowerArc κ cen rad o (e' l) (α l))
    (ho : o ∈ rimPoints κ cen rad) (he' : ∀ l, e' l ∈ rimPoints κ cen rad)
    {U₂ : Type*} [Fintype U₂] [DecidableEq U₂] {e : U → U₂} {D₂ : Finset (Finset U₂)}
    (he : Injective e) (hd₂ : Disc (w.map e) D₂) {lab₂ : U₂ → V}
    (hlab₂ : IsImmersed lab₂ (w.map e) D₂) (hlabe : ∀ u ∈ w, lab₂ (e u) = ρ (π u)) {n : ℕ}
    (hn : 2 ≤ n) {v₂ : Fin (n + 1) → U₂} (hv₂ : Injective v₂) (hv0 : v₂ 0 = e i)
    (hvn : v₂ (Fin.last n) = e j) (hin : ∀ a, a ≠ 0 → a ≠ Fin.last n → v₂ a ∉ w.map e)
    (hedge : ∀ a : Fin n, ∃ t ∈ D₂, v₂ a.castSucc ∈ t ∧ v₂ a.succ ∈ t)
    (hflip : IsFlipStable Q (rimImage (ρ ∘ π) w)) (hmerge : IsMergeStable Q (rimImage (ρ ∘ π) w))
    (hQ : Q T ρ) :
    ∃ (T' : SurfaceTriangulation reversed S p) (ρ' : Fin T'.triangulation.numVertices → V)
      (π' : U₂ → Fin T'.triangulation.numVertices)
      (v' : ∀ l, Fin (m l + 1) → Fin T'.triangulation.numVertices) (β : ℝ → S.carrier)
      (R : I → S.carrier → S.carrier), StrictMono ρ' ∧ Q T' ρ' ∧ IsImmersed π' (w.map e) D₂ ∧
      (∀ s, s ∈ T'.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D₂, s ⊆ t.image π') ∧
      (∀ t ∈ D₂, ∀ u ∈ t, ρ' (π' u) = lab₂ u) ∧ (∀ u ∈ w, ρ' (π' (e u)) = ρ (π u)) ∧
      SamePoints T.triangulation T'.triangulation ρ ρ'
        {y | ∃ s ∈ sides (w.map (ρ ∘ π)), y = {s.1, s.2}} ∧
      (∀ l a, ρ' (v' l a) = ρ (v l a)) ∧
      (∀ l, IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph
        (v' l) (α l)) ∧
      IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph (π' ∘ v₂) β ∧
      IsIsotopyFixing (rimPoints κ cen rad) R ∧ IsLowerArc κ cen rad o x (R 1 ∘ β) ∧
      (∀ l, IsLowerArc κ cen rad o (e' l) (R 1 ∘ α l)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, β s ∉ χ '' sphere 0 1 := by
  obtain ⟨T', ρ', π', G, β, hρ', hQ', hπ', hD', hin', hlab, hsame, hG, hβ, hGβ⟩ :=
    exists_realised_chord hF hFi hFd hρ hd hπ hD hturn hone hq hcell hχ hc hi hj hc0 hc1 he hd₂
      hlab₂ hlabe hn hv₂ hv0 hvn hin hedge hflip hmerge hQ
  have hP' : IsIsotopyFixing (rimPoints κ cen rad) fun t => P t ∘ G t :=
    hP.comp ⟨hG.continuous, hG.bijective, hG.zero, fun t z hz => hG.fixed t z (hcirc hz)⟩
  -- the vertices of the paths in the new triangulation
  have hmem : ∀ l a, ∃ u ∈ w, π u = v l a := fun l a => by
    obtain ⟨b, hb⟩ : ∃ b : Fin (m l), a = b.castSucc ∨ a = b.succ := by
      rcases eq_or_ne a (Fin.last _) with rfl | hne
      · exact ⟨⟨m l - 1, Nat.sub_lt (hm l) one_pos⟩, Or.inr (Fin.ext
          (show m l = m l - 1 + 1 by have := hm l; omega))⟩
      · exact ⟨⟨a, Fin.val_lt_last hne⟩, Or.inl rfl⟩
    obtain ⟨s, hs, hsv⟩ := hside l b
    obtain ⟨h1, h2⟩ := mem_of_mem_sides hs
    have : v l a ∈ ({π s.1, π s.2} : Finset _) := by
      rw [hsv]
      rcases hb with rfl | rfl <;> simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h'
    exacts [⟨s.1, h1, h'.symm⟩, ⟨s.2, h2, h'.symm⟩]
  choose u hu huv using hmem
  have hv' : ∀ l a, ρ' (π' (e (u l a))) = ρ (v l a) := fun l a => by
    rw [hlab _ (hu l a), huv]
  have hkeep : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (P 1 ∘ G 1) (α l t) = P 1 (α l t) := fun l t ht =>
    congrArg (P 1) (hG.fixed 1 _
      ((hαv l).mem_image_sphere hq hd hχ (hm l) (hv l) (hside l) ht))
  refine ⟨T', ρ', π', fun l a => π' (e (u l a)), β, fun t => P t ∘ G t, hρ', hQ', hπ', hD', hin',
    hlab, hsame, hv', fun l => ?_, hβ, hP', ?_, fun l => ?_, fun s hs => ?_⟩
  · refine isPathCurve_of_samePoints hsame (hm l) (fun a => (hv' l a).symm) (fun a => ?_)
      (fun a => ?_) (hαv l)
    · obtain ⟨s, hs, hsv⟩ := hside l a
      refine ⟨(ρ (π s.1), ρ (π s.2)), by rw [sides_map]; exact List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
      have := congrArg (Finset.image ρ) hsv
      simpa only [Finset.image_insert, Finset.image_singleton] using this.symm
    · obtain ⟨s, hs, hsv⟩ := hside l a
      have hs' : (e s.1, e s.2) ∈ sides (w.map e) := by
        rw [sides_map]
        exact List.mem_map.2 ⟨s, hs, rfl⟩
      obtain ⟨t, ht, h1, h2⟩ := hd₂.exists_mem_side hs'
      refine (hD' _).2 ⟨Finset.insert_nonempty _ _, t, ht, ?_⟩
      have key : ({π' (e (u l a.castSucc)), π' (e (u l a.succ))} : Finset _) =
          {π' (e s.1), π' (e s.2)} := by
        refine Finset.image_injective hρ'.injective ?_
        simp only [Finset.image_insert, Finset.image_singleton, hlab _ (hu l _), huv,
          hlab _ (mem_of_mem_sides hs).1, hlab _ (mem_of_mem_sides hs).2]
        have := congrArg (Finset.image ρ) hsv
        simpa only [Finset.image_insert, Finset.image_singleton] using this.symm
      rw [key]
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image_of_mem π' h1, Finset.mem_image_of_mem π' h2⟩
  · have hev : ∀ t ∈ Icc (0 : ℝ) 1, (P 1 ∘ G 1) (β t) = (P 1 ∘ χ ∘ c) t := fun t ht =>
      congrArg (P 1) (hGβ t ht)
    refine ⟨hlow.continuousOn.congr fun t ht => hev t ht,
      fun t ht t' ht' he'' => hlow.injOn ht ht' ((hev t ht).symm.trans (he''.trans (hev t' ht'))),
      (hev 0 (left_mem_Icc.2 zero_le_one)).trans hlow.left,
      (hev 1 (right_mem_Icc.2 zero_le_one)).trans hlow.right, fun t ht => ?_⟩
    simp only [comp_apply] at hev ⊢
    rw [hev t (Ioo_subset_Icc_self ht)]
    exact hlow.inner t ht
  · refine ⟨((hP.continuous.comp (Continuous.prodMk_right 1)).comp_continuousOn
        (hα l).continuousOn).congr fun t ht => hkeep l t ht,
      fun t ht t' ht' he'' => (hα l).injOn ht ht'
        ((hP.bijective 1).1 ((hkeep l t ht).symm.trans (he''.trans (hkeep l t' ht')))),
      (hkeep l 0 (left_mem_Icc.2 zero_le_one)).trans
        (by rw [(hα l).left, hP.fixed 1 _ ho]),
      (hkeep l 1 (right_mem_Icc.2 zero_le_one)).trans
        (by rw [(hα l).right, hP.fixed 1 _ (he' l)]), fun t ht => ?_⟩
    have hk := hkeep l t (Ioo_subset_Icc_self ht)
    simp only [comp_apply] at hk ⊢
    rw [hk]
    obtain ⟨h1, h2⟩ := (hα l).inner t ht
    exact ⟨fun hmem => h1
      (((hP.bijective 1).1 (hP.fixed 1 _ hmem) : P 1 (α l t) = α l t) ▸ hmem), (hdown _ h1 h2).le⟩
  · intro hs'
    obtain ⟨z, hz, hzβ⟩ := hs'
    have heq : β s = χ (c s) := by
      rw [← hzβ, ← hG.fixed 1 _ (mem_image_of_mem χ hz), hzβ, hGβ s (Ioo_subset_Icc_self hs)]
    exact Set.disjoint_left.1 hcell.disjoint (mem_image_of_mem χ (hc.inner s hs))
      ⟨z, hz, hzβ.trans heq⟩

end ShortProofs.TuraevViroExtended
