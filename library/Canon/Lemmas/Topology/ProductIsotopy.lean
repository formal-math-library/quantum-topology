/-
Isotopies of a part of a space that is locally a factor extend to the space.
-/
import Canon.Lemmas.Topology.ControlledIsotopy
import Mathlib.Topology.UrysohnsLemma

/-!
# Isotopies along a factor

Let a subset `M` of a space be locally one of the copies of the first factor of a product.  An
isotopy of `M` with small compact support extends to an isotopy of the space that keeps all copies
of the first factor: it is slowed down away from `M`.  So a local property of homeomorphisms along
`M` is reached by isotopies of the space if it is reached by isotopies of `M`.

## Main definition

* `DecompositionSpace.IsProductAlong`: the space is a product near a point, with `M` a factor.

## Main results

* `DecompositionSpace.exists_supportedIsotopy_of_isCompact`: families of bijections as isotopies.
* `DecompositionSpace.SupportedIsotopy.exists_extension`,
  `DecompositionSpace.SupportedIsotopy.exists_restriction`: isotopies and open parts.
* `DecompositionSpace.exists_isotopy_of_product`: isotopies of a factor.
* `DecompositionSpace.hasStepsOff_of_product`: properties along a factor.
-/

open Set Function Filter Topology
open scoped unitInterval

namespace DecompositionSpace

open Manifold3.SmoothUniqueness

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]

/-- A continuous family of bijections that starts at the identity and rests outside a compact set is
an isotopy. -/
theorem exists_supportedIsotopy_of_isCompact [T2Space X] {K : Set X} (hK : IsCompact K)
    {T : I → X → X} (hT : Continuous fun p : I × X => T p.1 p.2) (hb : ∀ s, Bijective (T s))
    (h0 : ∀ x, T 0 x = x) (hoff : ∀ s, ∀ x ∉ K, T s x = x) :
    ∃ Φ : SupportedIsotopy X K, ∀ s x, Φ.slice s x = T s x := by
  let f : I × X → I × X := fun p => (p.1, T p.1 p.2)
  have hf : Continuous f := continuous_fst.prodMk hT
  have hfb : Bijective f := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · obtain ⟨s, x⟩ := p
      obtain ⟨t, y⟩ := q
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hpq
      exact Prod.ext rfl ((hb s).1 h2)
    · obtain ⟨x, hx⟩ := (hb q.1).2 q.2
      exact ⟨(q.1, x), Prod.ext rfl hx⟩
  have hid : EqOn f id (closure (univ ×ˢ Kᶜ)) :=
    EqOn.closure (fun p hp => Prod.ext rfl (hoff p.1 p.2 hp.2)) hf continuous_id
  have hcl : IsClosedMap f := fun Z hZ => by
    have h1 : f '' Z = f '' (Z ∩ univ ×ˢ K) ∪ Z ∩ closure (univ ×ˢ Kᶜ) := by
      rw [← (hid.mono inter_subset_right).image_eq_self (s := Z ∩ closure (univ ×ˢ Kᶜ)),
        ← image_union, ← inter_union_distrib_left]
      refine congrArg _ (inter_eq_left.2 fun p _ => ?_).symm
      by_cases hp : p.2 ∈ K
      · exact .inl ⟨trivial, hp⟩
      · exact .inr (subset_closure ⟨trivial, hp⟩)
    rw [h1]
    exact (((isCompact_univ.prod hK).inter_left hZ).image hf).isClosed.union
      (hZ.inter isClosed_closure)
  exact ⟨⟨(Equiv.ofBijective f hfb).toHomeomorphOfContinuousClosed hf hcl, fun _ => rfl,
    fun x => Prod.ext rfl (h0 x), fun s x hx => Prod.ext rfl (hoff s x hx)⟩, fun _ _ => rfl⟩

/-- An isotopy of an open part with compact support extends to the whole space. -/
theorem SupportedIsotopy.exists_extension [T2Space X] {c : W → X} (hc : IsOpenEmbedding c)
    {K : Set W} (hK : IsCompact K) (Φ : SupportedIsotopy W K) :
    ∃ Ψ : SupportedIsotopy X (c '' K), ∀ s w, Ψ.slice s (c w) = c (Φ.slice s w) := by
  classical
  let G (T : I → W → W) (s : I) (x : X) : X := if h : ∃ w, c w = x then c (T s h.choose) else x
  have hG : ∀ T s w, G T s (c w) = c (T s w) := fun T s w => by
    have h : ∃ w', c w' = c w := ⟨w, rfl⟩
    rw [show G T s (c w) = c (T s h.choose) from dif_pos h, hc.injective h.choose_spec]
  have hG' : ∀ T s x, x ∉ range c → G T s x = x := fun T s x hx => dif_neg hx
  have hinv : ∀ T T' : I → W → W, (∀ s w, T' s (T s w) = w) → ∀ s x, G T' s (G T s x) = x :=
    fun T T' h s x => by
      by_cases hx : x ∈ range c
      · obtain ⟨w, rfl⟩ := hx
        rw [hG, hG, h]
      · rw [hG' T s x hx, hG' T' s x hx]
  let S (s : I) (w : W) : W := Φ.slice s w
  have hS : ∀ s w, G S s (c w) = c (Φ.slice s w) := hG S
  have hoff : ∀ s, ∀ x ∉ c '' K, G S s x = x := fun s x hx => by
    by_cases hx' : x ∈ range c
    · obtain ⟨w, rfl⟩ := hx'
      rw [hS, Φ.slice_of_notMem s fun h => hx (mem_image_of_mem c h)]
    · exact hG' S s x hx'
  have hcont : Continuous fun p : I × X => G S p.1 p.2 := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p.2 ∈ range c
    · obtain ⟨w, hw⟩ := hp
      rw [show p = Prod.map id c (p.1, w) from Prod.ext rfl hw.symm,
        ← (IsOpenEmbedding.id.prodMap hc).continuousAt_iff]
      exact (hc.continuous.comp Φ.track.continuous.snd).continuousAt.congr
        (Eventually.of_forall fun q => (hS q.1 q.2).symm)
    · refine continuousAt_snd.congr ?_
      filter_upwards [((hK.image hc.continuous).isClosed.isOpen_compl.preimage
        continuous_snd).mem_nhds fun h => hp (image_subset_range c K h)] with q hq
      exact (hoff q.1 q.2 hq).symm
  have h0 : ∀ x, G S 0 x = x := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨w, rfl⟩ := hx
      rw [hS, Φ.slice_zero]
    · exact hG' S 0 x hx
  obtain ⟨Ψ, hΨ⟩ := exists_supportedIsotopy_of_isCompact (hK.image hc.continuous) hcont
    (fun s => bijective_iff_has_inverse.2 ⟨G (fun s w => (Φ.slice s).symm w) s,
      hinv _ _ (fun s w => (Φ.slice s).symm_apply_apply w) s,
      hinv _ _ (fun s w => (Φ.slice s).apply_symm_apply w) s⟩) h0 hoff
  exact ⟨Ψ, fun s w => (hΨ s (c w)).trans (hS s w)⟩

/-- An isotopy with support in an open part restricts to the open part. -/
theorem SupportedIsotopy.exists_restriction {c : W → X} (hc : IsOpenEmbedding c) {C : Set X}
    (hC : C ⊆ range c) (Φ : SupportedIsotopy X C) :
    ∃ φ : SupportedIsotopy W (c ⁻¹' C), ∀ s w, c (φ.slice s w) = Φ.slice s (c w) := by
  have hmem : ∀ s w, Φ.slice s (c w) ∈ range c := fun s w => Φ.slice_mem hC s ⟨w, rfl⟩
  have hmem' : ∀ s w, (Φ.slice s).symm (c w) ∈ range c := fun s w => by
    by_contra hn
    have h := Φ.slice_of_notMem s fun h => hn (hC h)
    rw [Homeomorph.apply_symm_apply] at h
    exact hn (h ▸ ⟨w, rfl⟩)
  choose f hf using hmem
  choose g hg using hmem'
  refine ⟨⟨⟨⟨fun q => (q.1, f q.1 q.2), fun q => (q.1, g q.1 q.2), fun q => Prod.ext rfl
    (hc.injective ?_), fun q => Prod.ext rfl (hc.injective ?_)⟩, ?_, ?_⟩, fun _ => rfl,
    fun w => Prod.ext rfl (hc.injective ?_), fun s w hw => Prod.ext rfl (hc.injective ?_)⟩, hf⟩
  · show c (g q.1 (f q.1 q.2)) = c q.2
    rw [hg, hf, Homeomorph.symm_apply_apply]
  · show c (f q.1 (g q.1 q.2)) = c q.2
    rw [hf, hg, Homeomorph.apply_symm_apply]
  · exact continuous_fst.prodMk (hc.isInducing.continuous_iff.2
      ((Φ.track.continuous.comp (continuous_id.prodMap hc.continuous)).snd.congr fun q =>
        (hf q.1 q.2).symm))
  · exact continuous_fst.prodMk (hc.isInducing.continuous_iff.2
      ((Φ.track.symm.continuous.comp (continuous_id.prodMap hc.continuous)).snd.congr fun q =>
        (hg q.1 q.2).symm))
  · exact (hf 0 w).trans (Φ.slice_zero _)
  · exact (hf s w).trans (Φ.slice_of_notMem s hw)

variable {ι : Type*}

/-- Near `x` the space is a product in which `M` is one of the copies of the first factor and the
sets `D i` are unions of such copies. -/
def IsProductAlong (M : Set X) (D : ι → Set X) (x : X) : Prop :=
  ∃ (E Z : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace Z) (c : E × Z → X) (z₀ : Z),
    IsOpenEmbedding c ∧ x ∈ range c ∧ (∀ u z, c (u, z) ∈ M ↔ z = z₀) ∧
      ∀ i u v z, c (u, z) ∈ D i ↔ c (v, z) ∈ D i

variable [T2Space X] [LocallyCompactSpace X] {M : Set X} {D : ι → Set X}

/-- **Isotopies of a factor**: let `M` be one of the copies of the first factor of an open part
`E × Z` of the space.  An isotopy of `M` with compact support in that part is the restriction of an
isotopy of the space with compact support near that of the first, and this keeps every set that is a
union of copies of the first factor. -/
theorem exists_isotopy_of_product {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    {c : E × Z → X} {z₀ : Z} (hc : IsOpenEmbedding c) (hcM : ∀ u z, c (u, z) ∈ M ↔ z = z₀)
    (hcD : ∀ i u v z, c (u, z) ∈ D i ↔ c (v, z) ∈ D i) {C : Set M} (hC : IsCompact C)
    (φ : SupportedIsotopy M C) (hCc : ∀ x ∈ C, (x : X) ∈ range c) {U : Set X} (hU : IsOpen U)
    (hCU : ∀ x ∈ C, (x : X) ∈ U) :
    ∃ (K : Set X) (Φ : SupportedIsotopy X K), IsCompact K ∧ K ⊆ U ∧ Φ.Keeps D ∧
      ∀ s (x : M), Φ.slice s x = φ.slice s x := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨u₀⟩⟩
  · exact ⟨∅, .refl, isCompact_empty, empty_subset _, fun _ _ _ => Iff.rfl, fun s x =>
      congrArg Subtype.val (φ.slice_of_notMem s fun hx => by
        obtain ⟨q, _⟩ := hCc x hx
        exact hE.elim q.1).symm⟩
  let j (u : E) : M := ⟨c (u, z₀), (hcM u z₀).2 rfl⟩
  have hj : IsOpenEmbedding j := by
    refine .of_continuous_injective_isOpenMap ((hc.continuous.comp
      (Continuous.prodMk_left z₀)).subtype_mk _) (fun u v huv => congrArg Prod.fst
        (hc.injective (congrArg Subtype.val huv))) fun O hO => ?_
    refine ⟨c '' (O ×ˢ univ), hc.isOpenMap _ (hO.prod isOpen_univ), Set.ext fun x => ?_⟩
    constructor
    · rintro ⟨⟨u, z⟩, ⟨hu, -⟩, hx⟩
      have hz : z = z₀ := (hcM u z).1 (hx ▸ x.2)
      subst hz
      exact ⟨u, hu, Subtype.ext hx⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u, z₀), ⟨hu, trivial⟩, rfl⟩
  have hCj : C ⊆ range j := fun x hx => by
    obtain ⟨⟨u, z⟩, hu⟩ := hCc x hx
    have hz : z = z₀ := (hcM u z).1 (hu ▸ x.2)
    subst hz
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨ψ, hψ⟩ := φ.exists_restriction hj hCj
  have hK : IsCompact (j ⁻¹' C) := hj.isInducing.isCompact_preimage' hC hCj
  have : LocallyCompactSpace (E × Z) := hc.locallyCompactSpace
  have : T2Space (E × Z) := hc.isEmbedding.t2Space
  have hz : IsClosedEmbedding fun z : Z => (u₀, z) :=
    LeftInverse.isClosedEmbedding (f := Prod.snd) (fun _ => rfl) continuous_snd (by fun_prop)
  have : LocallyCompactSpace Z := hz.locallyCompactSpace
  have : T2Space Z := hz.isEmbedding.t2Space
  obtain ⟨v, w, hv, hw, hKv, hzw, hvw⟩ := generalized_tube_lemma hK (isCompact_singleton (x := z₀))
    (hU.preimage hc.continuous) fun q ⟨hq, hq'⟩ => by
      obtain rfl : q.2 = z₀ := hq'
      exact hCU _ hq
  obtain ⟨N, hN, hzN, hNw⟩ := exists_compact_subset hw (hzw rfl)
  obtain ⟨ρ, hρ₁, hρ₀, -, hρ⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := z₀)) isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (singleton_subset_iff.2 hzN))
  -- the isotopy on the copy of `E` over `z` runs with the speed `ρ z`
  let r (s : I) (z : Z) : I := s * ⟨ρ z, hρ z⟩
  have hr : Continuous fun q : I × (E × Z) => r q.1 q.2.2 :=
    continuous_fst.mul ((ρ.continuous.comp continuous_snd.snd).subtype_mk _)
  let Ψ : SupportedIsotopy (E × Z) ((j ⁻¹' C) ×ˢ N) :=
    { track :=
        { toFun q := (q.1, (ψ.slice (r q.1 q.2.2) q.2.1, q.2.2))
          invFun q := (q.1, ((ψ.slice (r q.1 q.2.2)).symm q.2.1, q.2.2))
          left_inv q := Prod.ext rfl (Prod.ext (Homeomorph.symm_apply_apply _ _) rfl)
          right_inv q := Prod.ext rfl (Prod.ext (Homeomorph.apply_symm_apply _ _) rfl)
          continuous_toFun := continuous_fst.prodMk
            ((ψ.track.continuous.comp (hr.prodMk continuous_snd.fst)).snd.prodMk continuous_snd.snd)
          continuous_invFun := continuous_fst.prodMk
            ((ψ.track.symm.continuous.comp (hr.prodMk continuous_snd.fst)).snd.prodMk
              continuous_snd.snd) }
      fst_track _ := rfl
      track_zero q := Prod.ext rfl (Prod.ext (by
        show ψ.slice (0 * _) q.1 = q.1
        rw [zero_mul, ψ.slice_zero]) rfl)
      track_of_notMem s q hq := Prod.ext rfl (Prod.ext (by
        show ψ.slice (r s q.2) q.1 = q.1
        by_cases hu : q.1 ∈ j ⁻¹' C
        · have h0 : ρ q.2 = 0 := hρ₀ fun h => hq ⟨hu, interior_subset h⟩
          rw [show r s q.2 = 0 from Subtype.ext (by simp [r, h0]), ψ.slice_zero]
        · exact ψ.slice_of_notMem _ hu) rfl) }
  obtain ⟨Φ, hΦ⟩ := Ψ.exists_extension hc (hK.prod hN)
  have hoff : ∀ s, ∀ x ∉ range c, Φ.slice s x = x := fun s x hx =>
    Φ.slice_of_notMem s fun h => hx (image_subset_range _ _ h)
  refine ⟨_, Φ, (hK.prod hN).image hc.continuous, image_subset_iff.2
    ((prod_mono hKv hNw).trans hvw), fun s i x => ?_, fun s x => ?_⟩
  · by_cases hx : x ∈ range c
    · obtain ⟨⟨u, z⟩, rfl⟩ := hx
      rw [hΦ]
      exact hcD i _ _ z
    · rw [hoff s x hx]
  · by_cases hx : (x : X) ∈ range c
    · obtain ⟨⟨u, z⟩, hu⟩ := hx
      have hz : z = z₀ := (hcM u z).1 (hu ▸ x.2)
      subst hz
      obtain rfl : j u = x := Subtype.ext hu
      rw [← hψ]
      refine (hΦ s (u, z)).trans ?_
      show c (ψ.slice (r s z) u, z) = c (ψ.slice s u, z)
      rw [show r s z = s from Subtype.ext (by simp [r, hρ₁ rfl])]
    · rw [hoff s x hx, φ.slice_of_notMem s fun h => hx (hCc x h)]

/-- **Properties along a factor**: let the space be a product along the set `M`, and let a property
of maps along `M` be reached on compact subsets of `M` by isotopies of `M` with small supports.
Then it is reached by isotopies of the space that keep the sets `D i`. -/
theorem hasStepsOff_of_product {Y : Type*} {reg : (X → Y) → X → Prop} {F : Set X} {h : X → Y}
    (hMF : IsClosed (M ∪ F)) (hd : Disjoint M F) (hM : ∀ f, ∀ x ∉ M, reg f x)
    (hprod : ∀ x ∈ M, IsProductAlong M D x)
    (hs : ∀ Θ : SupportedIsotopy X Fᶜ, Θ.Keeps D → ∀ P R U : Set M, IsClosed P →
      (∀ x ∈ P, reg (h ∘ Θ.slice 1) x) → IsCompact R → IsOpen U → R ⊆ U →
        ∃ (C : Set M) (φ : SupportedIsotopy M C), IsCompact C ∧ C ⊆ U ∧ ∀ g : X → X,
          (∀ x : M, g x = φ.slice 1 x) → ∀ x ∈ P ∪ R, reg (h ∘ Θ.slice 1 ∘ g) x) :
    HasStepsOff reg F D h := by
  classical
  intro Θ P R U hΘ hP hPF hPr hR hU hRU hUF
  have hR' : IsCompact {x : M | (x : X) ∈ R} := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    convert hR.inter_right hMF using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, .inl y.2⟩
    · rintro ⟨hx, hx' | hx'⟩
      · exact ⟨⟨x, hx'⟩, hx, rfl⟩
      · exact (disjoint_left.1 hUF (hRU hx) hx').elim
  have hP' : IsClosed {x : M | (x : X) ∈ P} := by
    convert hP.preimage (continuous_subtype_val (p := (· ∈ M))) using 1
    ext x
    exact ⟨.inl, fun h => h.resolve_right (disjoint_left.1 hd x.2)⟩
  choose E Z _ _ c z₀ hc hxc hcM hcD using hprod
  have hO : ∀ x : M, IsOpen {y : M | (y : X) ∈ range (c x x.2) ∩ U} := fun x =>
    ((hc x x.2).isOpen_range.inter hU).preimage continuous_subtype_val
  choose! t ht htc htO using fun (x : M) (hx : (x : X) ∈ R) =>
    exists_mem_nhds_isClosed_subset ((hO x).mem_nhds ⟨hxc x x.2, hRU hx⟩)
  obtain ⟨T, hTR, hT⟩ := hR'.elim_nhds_subcover t ht
  -- one piece after the other
  suffices key : ∀ s ⊆ T, ∃ (C : Set X) (Φ : SupportedIsotopy X C), IsCompact C ∧ C ⊆ U ∧
      Φ.Keeps D ∧ ∀ x : M, (x : X) ∈ P ∨ (x : X) ∈ R ∧ x ∈ ⋃ i ∈ s, t i →
        reg (h ∘ Θ.slice 1 ∘ Φ.slice 1) x by
    obtain ⟨C, Φ, hC, hCU, hΦ, hr⟩ := key T subset_rfl
    refine ⟨C, Φ, hC, hCU, hΦ, fun x hx => ?_⟩
    by_cases hxM : x ∈ M
    · exact hr ⟨x, hxM⟩ (hx.imp id fun h => ⟨h, hT h⟩)
    · exact hM _ x hxM
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨∅, .refl, isCompact_empty, empty_subset _, fun _ _ _ => Iff.rfl, fun x hx =>
      hPr x (hx.resolve_right fun h => by simpa using h.2)⟩
  | insert a s _ ih =>
    intro hsT
    obtain ⟨C, Φ, hC, hCU, hΦ, hr⟩ := ih ((Finset.subset_insert a s).trans hsT)
    have ha : (a : X) ∈ R := hTR a (hsT (Finset.mem_insert_self a s))
    have hUF' : U ⊆ Fᶜ := fun x hx => disjoint_left.1 hUF hx
    let Θ' := (supportedIsotopyMono Φ (hCU.trans hUF')).trans Θ
    have hΘ' : ∀ r x, Θ'.slice r x = Θ.slice r (Φ.slice r x) := fun r x =>
      (supportedIsotopyMono Φ (hCU.trans hUF')).trans_slice Θ r x
    have hΘ₁ : h ∘ Θ'.slice 1 = h ∘ Θ.slice 1 ∘ Φ.slice 1 :=
      funext fun x => congrArg h (hΘ' 1 x)
    obtain ⟨K, φ, hK, hKU, hφ⟩ := hs Θ' (fun r i x => by rw [hΘ', hΘ, hΦ])
      ({x : M | (x : X) ∈ P} ∪ {x : M | (x : X) ∈ R} ∩ ⋃ i ∈ s, t i)
      ({x : M | (x : X) ∈ R} ∩ t a) _
      (hP'.union (hR'.isClosed.inter (s.finite_toSet.isClosed_biUnion fun i hi => htc i
        (hTR i (hsT (Finset.mem_insert_of_mem hi))))))
      (fun x hx => hΘ₁ ▸ hr x hx) (hR'.inter_right (htc a ha)) (hO a)
      (inter_subset_right.trans (htO a ha))
    obtain ⟨K', Φ', hK', hKU', hΦD', hΦ'⟩ := exists_isotopy_of_product (hc a a.2) (hcM a a.2)
      (hcD a a.2) hK φ (fun x hx => (hKU hx).1) hU fun x hx => (hKU hx).2
    let Ψ := (supportedIsotopyMono Φ' subset_union_right).trans
      (supportedIsotopyMono Φ (subset_union_left (t := K')))
    have hΨ : ∀ r x, Ψ.slice r x = Φ.slice r (Φ'.slice r x) := fun r x =>
      (supportedIsotopyMono Φ' subset_union_right).trans_slice
        (supportedIsotopyMono Φ (subset_union_left (t := K'))) r x
    refine ⟨C ∪ K', Ψ, hC.union hK', union_subset hCU hKU', fun r i x => by rw [hΨ, hΦ, hΦD'],
      fun x hx => ?_⟩
    have h1 : h ∘ Θ.slice 1 ∘ Ψ.slice 1 = h ∘ Θ'.slice 1 ∘ Φ'.slice 1 :=
      funext fun x => congrArg h ((congrArg _ (hΨ 1 x)).trans (hΘ' 1 _).symm)
    rw [h1]
    refine hφ _ (hΦ' 1) x ?_
    rw [Finset.set_biUnion_insert] at hx
    rcases hx with hx | ⟨hx, hx' | hx'⟩
    · exact .inl (.inl hx)
    · exact .inr ⟨hx, hx'⟩
    · exact .inl (.inr ⟨hx, hx'⟩)

end DecompositionSpace
