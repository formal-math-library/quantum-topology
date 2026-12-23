import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Knot.Manifold.ProperLink

/-!
# Moving proper links by maps

A map that is smooth, injective and immersive on an open set, keeps interior points interior and
is the identity near boundary points takes links in that set to links and isotopies in it to
isotopies. A smooth family of such maps gives an isotopy of the image of one link.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}

variable (J) in
/-- A map that may be applied to the links in an open set: smooth, injective and immersive there,
it keeps interior points interior and is the identity near the boundary points of the set. -/
structure IsMoveOn (O : Set M) (R : M → M) : Prop where
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn J J ∞ R O
  injOn : InjOn R O
  injective_mfderiv : ∀ x ∈ O, Injective (mfderiv J J R x)
  interior : ∀ x ∈ O, J.IsInteriorPoint x → J.IsInteriorPoint (R x)
  boundary : ∀ x ∈ O, J.IsBoundaryPoint x → R =ᶠ[𝓝 x] id

namespace IsMoveOn

variable {O : Set M} {R : M → M}

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- The identity is a move on every open set. -/
theorem refl (hO : IsOpen O) : IsMoveOn J O (id : M → M) :=
  ⟨hO, contMDiffOn_id, injOn_id _, fun x _ => by rw [mfderiv_id]; exact injective_id,
    fun _ _ h => h, fun _ _ _ => EventuallyEq.rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- A smaller open set. -/
theorem mono (hR : IsMoveOn J O R) {O' : Set M} (hO' : IsOpen O') (h : O' ⊆ O) :
    IsMoveOn J O' R :=
  ⟨hO', hR.contMDiffOn.mono h, hR.injOn.mono h, fun x hx => hR.injective_mfderiv x (h hx),
    fun x hx => hR.interior x (h hx), fun x hx => hR.boundary x (h hx)⟩

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
lemma contMDiffAt (hR : IsMoveOn J O R) {x : M} (hx : x ∈ O) : ContMDiffAt J J ∞ R x :=
  hR.contMDiffOn.contMDiffAt (hR.isOpen.mem_nhds hx)

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
lemma mdifferentiableAt (hR : IsMoveOn J O R) {x : M} (hx : x ∈ O) :
    MDifferentiableAt J J R x :=
  (hR.contMDiffAt hx).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
lemma isBoundaryPoint_iff (hR : IsMoveOn J O R) {x : M} (hx : x ∈ O) :
    J.IsBoundaryPoint (R x) ↔ J.IsBoundaryPoint x := by
  constructor
  · intro h
    by_contra hb
    exact (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 h
      (hR.interior x hx (by
        by_contra hi
        exact hb ((J.isBoundaryPoint_iff_not_isInteriorPoint _).2 hi)))
  · intro h
    rw [show R x = x from (hR.boundary x hx h).self_of_nhds]
    exact h

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- Two moves compose. -/
theorem comp {O' : Set M} {R' : M → M} (hR' : IsMoveOn J O' R') (hR : IsMoveOn J O R) :
    IsMoveOn J (O ∩ R ⁻¹' O') (R' ∘ R) where
  isOpen := hR.contMDiffOn.continuousOn.isOpen_inter_preimage hR.isOpen hR'.isOpen
  contMDiffOn := hR'.contMDiffOn.comp (hR.contMDiffOn.mono inter_subset_left) fun _ h => h.2
  injOn := fun x hx y hy h => hR.injOn hx.1 hy.1 (hR'.injOn hx.2 hy.2 h)
  injective_mfderiv x hx := by
    rw [mfderiv_comp x (hR'.mdifferentiableAt hx.2) (hR.mdifferentiableAt hx.1)]
    exact (hR'.injective_mfderiv _ hx.2).comp (hR.injective_mfderiv x hx.1)
  interior x hx h := hR'.interior _ hx.2 (hR.interior x hx.1 h)
  boundary x hx h := by
    have he := hR.boundary x hx.1 h
    have hb : J.IsBoundaryPoint (R x) := (hR.isBoundaryPoint_iff hx.1).2 h
    have h2 := hR'.boundary _ hx.2 hb
    have hRx : R x = x := he.self_of_nhds
    rw [hRx] at h2
    filter_upwards [he, h2] with y hy hy'
    simp [hy, hy']

end IsMoveOn

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- The velocity within a set of a curve moved by a map with injective differential is not
zero. -/
lemma mfderivWithin_comp_ne_zero {R : M → M} {γ : ℝ → M} {S : Set ℝ} {t : ℝ}
    (hu : UniqueMDiffWithinAt 𝓘(ℝ) S t) (hR : MDifferentiableAt J J R (γ t))
    (hRi : Injective (mfderiv J J R (γ t))) (hγ : MDifferentiableWithinAt 𝓘(ℝ) J γ S t)
    (h0 : mfderivWithin 𝓘(ℝ) J γ S t (1 : ℝ) ≠ 0) :
    mfderivWithin 𝓘(ℝ) J (R ∘ γ) S t (1 : ℝ) ≠ 0 := by
  rw [mfderiv_comp_mfderivWithin t hR hγ hu]
  exact fun h => h0 (hRi (h.trans (map_zero _).symm))

/-- A move takes a family of components in its set that forms a link to one that forms a link. -/
theorem IsProperLinkFamily.map {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}
    (hL : IsProperLinkFamily J circle arc) {O : Set M} {R : M → M} (hR : IsMoveOn J O R)
    (hc : ∀ i t, circle i t ∈ O) (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arc i t ∈ O) :
    IsProperLinkFamily J (fun i t => R (circle i t)) fun i t => R (arc i t) := by
  obtain ⟨⟨hcs, hcp, hcv, hci, has, hav, hab, hat⟩, hinjc, hinja, hdis⟩ := hL
  refine ⟨⟨fun i t => ?_, fun i t => congrArg R (hcp i t), fun i t => ?_, fun i t => ?_,
    fun i => hR.contMDiffOn.comp (has i) fun t ht => ha i t ht, fun i t ht => ?_,
    fun i t ht => ?_, fun i t ht => ?_⟩, fun i j s t h => hinjc i j s t ?_,
    fun i j s hs t ht h => hinja i j s hs t ht ?_, fun i j s t ht h => hdis i j s t ht ?_⟩
  · exact (hR.contMDiffAt (hc i t)).comp t (hcs i t)
  · intro h
    refine mfderivWithin_comp_ne_zero (S := univ) (γ := circle i) (uniqueMDiffWithinAt_univ _)
      (hR.mdifferentiableAt (hc i t)) (hR.injective_mfderiv _ (hc i t))
      ((hcs i).mdifferentiable (by simp) t).mdifferentiableWithinAt ?_ ?_
    · rw [mfderivWithin_univ]; exact hcv i t
    · rw [mfderivWithin_univ]; exact h
  · exact hR.interior _ (hc i t) (hci i t)
  · exact mfderivWithin_comp_ne_zero ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
      (hR.mdifferentiableAt (ha i t ht)) (hR.injective_mfderiv _ (ha i t ht))
      (((has i) t ht).mdifferentiableWithinAt (by simp)) (hav i t ht)
  · rw [hR.isBoundaryPoint_iff (ha i t ht)]
    exact hab i t ht
  · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hb : J.IsBoundaryPoint (arc i t) :=
      (hab i t htI).2 (by rcases ht with rfl | rfl <;> simp)
    have he := hR.boundary _ (ha i t htI) hb
    have hev : (fun s => R (arc i s)) =ᶠ[𝓝[Icc 0 1] t] arc i :=
      (((has i) t htI).continuousWithinAt.eventually he).mono fun s hs => hs
    show ¬IsTangentToBoundary J (R (arc i t))
      (mfderivWithin 𝓘(ℝ) J (fun s => R (arc i s)) (Icc 0 1) t (1 : ℝ))
    rw [hev.mfderivWithin_eq he.self_of_nhds, he.self_of_nhds]
    exact hat i t ht
  · exact hR.injOn (hc i s) (hc j t) h
  · exact hR.injOn (ha i s hs) (ha j t ht) h
  · exact hR.injOn (hc i s) (ha j t ht) h

namespace ProperLink

variable {L L' : ProperLink J M c a} {O : Set M} {R : M → M}

lemma circle_mem (L : ProperLink J M c a) (i : Fin c) (t : ℝ) : L.circle i t ∈ L.image :=
  Or.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)

lemma arc_mem (L : ProperLink J M c a) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    L.arc i t ∈ L.image :=
  Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)

/-- The link moved by a map. -/
def map (L : ProperLink J M c a) (hR : IsMoveOn J O R) (hO : L.image ⊆ O) :
    ProperLink J M c a :=
  ⟨fun i t => R (L.circle i t), fun i t => R (L.arc i t),
    L.isProperLinkFamily.map hR (fun i t => hO (L.circle_mem i t))
      fun i _ ht => hO (L.arc_mem i ht)⟩

/-- The moved link covers the image of the link. -/
lemma image_map (hR : IsMoveOn J O R) (hO : L.image ⊆ O) :
    (L.map hR hO).image = R '' L.image := by
  simp only [image, map, image_union, image_iUnion, range_comp', image_image]

/-- Links with the same points at the same parameters are isotopic. -/
theorem isIsotopic_of_eqOn (hc : ∀ i t, L.circle i t = L'.circle i t)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.arc i t = L'.arc i t) : L.IsIsotopic L' :=
  .rel _ _ ⟨fun i q => L.circle i q.2, fun i q => L.arc i q.2,
    fun i => (L.isProperLinkFamily.toIsProperImmersionFamily.1 i).comp
      contDiff_snd.contMDiff,
    fun i => (L.isProperLinkFamily.toIsProperImmersionFamily.2.2.2.2.1 i).comp
      contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2,
    fun _ => L.isProperLinkFamily, fun _ _ => ⟨rfl, rfl⟩, fun i t => ⟨rfl, hc i t⟩,
    fun i t ht => ⟨rfl, ha i t ht⟩⟩

/-- A move takes an isotopy in its set to an isotopy. -/
theorem isIsotopic_map_of_family (hR : IsMoveOn J O R) (hL : L.image ⊆ O) (hL' : L'.image ⊆ O)
    {Φ : Fin c → ℝ × ℝ → M} {Ψ : Fin a → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (Φ i))
    (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (Ψ i) (univ ×ˢ Icc 0 1))
    (hfam : ∀ u, IsProperLinkFamily J (fun i t => Φ i (u, t)) fun i t => Ψ i (u, t))
    (hend : ∀ i u, Ψ i (u, 0) = L.arc i 0 ∧ Ψ i (u, 1) = L.arc i 1)
    (hΦ01 : ∀ i t, Φ i (0, t) = L.circle i t ∧ Φ i (1, t) = L'.circle i t)
    (hΨ01 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = L.arc i t ∧ Ψ i (1, t) = L'.arc i t)
    (hOΦ : ∀ i q, Φ i q ∈ O) (hOΨ : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, Ψ i q ∈ O) :
    (L.map hR hL).IsIsotopic (L'.map hR hL') := by
  refine .rel _ _ ⟨fun i q => R (Φ i q), fun i q => R (Ψ i q),
    fun i q => (hR.contMDiffAt (hOΦ i q)).comp q (hΦ i q),
    fun i => hR.contMDiffOn.comp (hΨ i) fun q hq => hOΨ i q hq,
    fun u => (hfam u).map hR (fun i t => hOΦ i _) fun i t ht => hOΨ i _ ⟨mem_univ _, ht⟩,
    fun i u => ⟨?_, ?_⟩, fun i t => ⟨?_, ?_⟩, fun i t ht => ⟨?_, ?_⟩⟩
  · exact congrArg R (hend i u).1
  · exact congrArg R (hend i u).2
  · exact congrArg R (hΦ01 i t).1
  · exact congrArg R (hΦ01 i t).2
  · exact congrArg R (hΨ01 i t ht).1
  · exact congrArg R (hΨ01 i t ht).2

/-- A smooth family of moves moves one link by an isotopy. -/
theorem isIsotopic_map_family {R : ℝ → M → M} (hR : ∀ s, IsMoveOn J O (R s)) (hL : L.image ⊆ O)
    (hsm : ContMDiffOn (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M => R p.1 p.2) (univ ×ˢ O)) :
    (L.map (hR 0) hL).IsIsotopic (L.map (hR 1) hL) := by
  obtain ⟨hcs, -, -, -, has, -, hab, -⟩ := L.isProperLinkFamily.toIsProperImmersionFamily
  have hend : ∀ i s, ∀ t ∈ ({0, 1} : Set ℝ), R s (L.arc i t) = L.arc i t := fun i s t ht => by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    exact ((hR s).boundary _ (hL (L.arc_mem i htI))
      ((hab i t htI).2 (by rcases ht with rfl | rfl <;> simp))).self_of_nhds
  refine .rel _ _ ⟨fun i q => R q.1 (L.circle i q.2), fun i q => R q.1 (L.arc i q.2),
    fun i q => ?_, fun i => ?_,
    fun u => L.isProperLinkFamily.map (hR u) (fun i t => hL (L.circle_mem i t))
      fun i _ ht => hL (L.arc_mem i ht),
    fun i u => ⟨?_, ?_⟩, fun i t => ⟨rfl, rfl⟩, fun i t _ => ⟨rfl, rfl⟩⟩
  · have hmem : (q.1, L.circle i q.2) ∈ (univ : Set ℝ) ×ˢ O := ⟨mem_univ _, hL (L.circle_mem i _)⟩
    exact (hsm.contMDiffAt ((isOpen_univ.prod (hR 0).isOpen).mem_nhds hmem)).comp q
      (contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((hcs i _).comp q contDiff_snd.contMDiff.contMDiffAt))
  · exact hsm.comp (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((has i).comp contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2))
      fun q hq => ⟨mem_univ _, hL (L.arc_mem i hq.2)⟩
  · exact (hend i u 0 (by simp)).trans (hend i 0 0 (by simp)).symm
  · exact (hend i u 1 (by simp)).trans (hend i 0 1 (by simp)).symm

end ProperLink

end Canon
