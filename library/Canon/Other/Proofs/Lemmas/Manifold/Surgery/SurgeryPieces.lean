import Canon.Other.Proofs.Lemmas.Manifold.Bordism.PieceInverse
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedConnected
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeValues
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides

/-!
# The components of a surgery along one tube

Surgery along one tube of a closed manifold changes the component that holds the tube and no
other: the components of the two manifolds correspond one to one, the gluing map restricts to
surgery between the two components at the tube and to diffeomorphisms between the others.

## Main results

* `Canon.IsFramedSurgeryGluing.exists_pieces`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {X Y X' Y' : ClosedOrientedManifold 2} [IsEmpty X.carrier] [IsEmpty Y.carrier]
  [IsEmpty X'.carrier] [IsEmpty Y'.carrier] {B : Bordism X Y} {B' : Bordism X' Y'}
  {θ : Fin 1 → Circle × ℂ → B.carrier} {ρ : Fin 1 → Circle × ℂ → B'.carrier}
  {Ψ : B.carrier → B'.carrier}

/-- The components of a manifold and of the surgery along one tube correspond; the gluing map
restricts to surgery between the two components at the tube and to orientation preserving
diffeomorphisms between the others. -/
theorem IsFramedSurgeryGluing.exists_pieces
    (h : IsFramedSurgeryGluing B.orientation B'.orientation θ ρ Ψ) {n n' : ℕ}
    {A : Fin n → ClosedOrientedManifold 3} {e : ∀ i, (A i).carrier → B.carrier}
    (hA : ∀ i, ConnectedSpace (A i).carrier)
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (e i))
    (ho : ∀ i, IsOrientationPreserving (A i).orientation B.orientation (e i))
    (hb : Bijective fun p : Σ i, (A i).carrier => e p.1 p.2)
    {A' : Fin n' → ClosedOrientedManifold 3} {χ : ∀ i, (A' i).carrier → B'.carrier}
    (hA' : ∀ i, ConnectedSpace (A' i).carrier)
    (hd' : ∀ i, IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (χ i))
    (ho' : ∀ i, IsOrientationPreserving (A' i).orientation B'.orientation (χ i))
    (hb' : Bijective fun p : Σ i, (A' i).carrier => χ p.1 p.2) :
    ∃ (i₀ : Fin n) (σ : Fin n ≃ Fin n') (g : ∀ i, (A i).carrier → (A' (σ i)).carrier)
      (θ₀ : Fin 1 → Circle × ℂ → (A i₀).carrier) (ρ₀ : Fin 1 → Circle × ℂ → (A' (σ i₀)).carrier),
      IsFramedSurgeryGluing (A i₀).orientation (A' (σ i₀)).orientation θ₀ ρ₀ (g i₀) ∧
      (∀ j p, e i₀ (θ₀ j p) = θ j p) ∧
      (∀ i z, e i z ∉ coreCircle (θ 0) → χ (σ i) (g i z) = Ψ (e i z)) ∧
      (∀ i p, θ 0 p ∈ range (e i) → i = i₀) ∧
      ∀ i, i ≠ i₀ → ∃ G : (A i).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (A' (σ i)).carrier,
        ⇑G = g i ∧ IsOrientationPreserving (A i).orientation (A' (σ i)).orientation G := by
  classical
  have hi : ∀ i, Injective (e i) := fun i a b he =>
    eq_of_heq (Sigma.mk.inj (hb.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨i, b⟩) he)).2
  have hi' : ∀ i, Injective (χ i) := fun i a b he =>
    eq_of_heq (Sigma.mk.inj (hb'.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨i, b⟩) he)).2
  have hsame : ∀ {i k} {a : (A i).carrier} {b : (A k).carrier}, e i a = e k b → i = k :=
    fun {i k a b} he => congrArg Sigma.fst (hb.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨k, b⟩) he)
  have hsame' : ∀ {i k} {a : (A' i).carrier} {b : (A' k).carrier}, χ i a = χ k b → i = k :=
    fun {i k a b} he => congrArg Sigma.fst (hb'.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨k, b⟩) he)
  have hclE : ∀ i, IsClopen (range (e i)) := fun i =>
    ⟨(isCompact_range (hd i).contMDiff.continuous).isClosed, (hd i).isOpen_range⟩
  have hcl' : ∀ i, IsClopen (range (χ i)) := fun i =>
    ⟨(isCompact_range (hd' i).contMDiff.continuous).isClosed, (hd' i).isOpen_range⟩
  -- the component of the tube
  have hθe : IsOpenEmbedding (θ 0) := (h.link.tube 0).isOpenEmbedding
  have hρe : IsOpenEmbedding (ρ 0) := h.newTube_isOpenEmbedding 0
  obtain ⟨⟨i₀, a₀⟩, ha₀⟩ := hb.2 (θ 0 (1, 0))
  have hr : range (θ 0) ⊆ range (e i₀) :=
    (isPreconnected_range hθe.continuous).subset_isClopen (hclE i₀)
      ⟨_, mem_range_self ((1 : Circle), (0 : ℂ)), a₀, ha₀⟩
  have honly : ∀ i p, θ 0 p ∈ range (e i) → i = i₀ := fun i p ⟨a, ha⟩ => by
    obtain ⟨b, hb'⟩ := hr (mem_range_self p)
    exact hsame (ha.trans hb'.symm)
  have hC : (⋃ j, coreCircle (θ j)) = coreCircle (θ 0) := Set.ext fun _ => by simp [Fin.exists_fin_one]
  have hC' : (⋃ j, coreCircle (ρ j)) = coreCircle (ρ 0) := Set.ext fun _ => by simp [Fin.exists_fin_one]
  let U : Set B.carrier := (coreCircle (θ 0))ᶜ
  have hUo : IsOpen U := (isCompact_range (hθe.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hCon : ContMDiffOn (collarModel 2) (collarModel 2) ∞ Ψ U := by
    show ContMDiffOn _ _ ∞ Ψ (coreCircle (θ 0))ᶜ
    rw [← hC]; exact h.contMDiffOn
  have hsm : ∀ p ∈ U, ContMDiffAt (collarModel 2) (collarModel 2) ∞ Ψ p := fun p hp =>
    hCon.contMDiffAt (hUo.mem_nhds hp)
  have hor : ∀ p ∈ U, PreservesOrientationAt B.orientation B'.orientation Ψ p := fun p hp =>
    h.orientation p fun j hj => hp (Subsingleton.elim j 0 ▸ hj)
  have hinj : InjOn Ψ U := by
    show InjOn Ψ (coreCircle (θ 0))ᶜ
    rw [← hC]; exact h.injOn
  have himg : Ψ '' U = (coreCircle (ρ 0))ᶜ := by
    show Ψ '' (coreCircle (θ 0))ᶜ = _
    rw [← hC, ← hC']
    exact h.image_compl
  have hloc : ∀ p ∈ U, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ Ψ p := fun p hp =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
      (B.isInteriorPoint_of_isEmpty p) (B'.isInteriorPoint_of_isEmpty _) (hUo.mem_nhds hp)
      hCon (PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        (F := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) (hor p hp))
  have hoff : ∀ {i}, i ≠ i₀ → ∀ z, e i z ∈ U := fun {i} hne z ⟨c, hc⟩ =>
    hne (honly i _ ⟨z, hc.symm⟩)
  -- where the pieces go
  let R : Fin n → Set B'.carrier := fun i =>
    if i = i₀ then Ψ '' (range (e i₀) ∩ U) ∪ coreCircle (ρ 0) else Ψ '' range (e i)
  have hmem : ∀ i z, e i z ∈ U → Ψ (e i z) ∈ R i := fun i z hz => by
    by_cases hne : i = i₀
    · subst i
      simp only [R, if_true]
      exact .inl ⟨_, ⟨mem_range_self z, hz⟩, rfl⟩
    · simp only [R, if_neg hne]
      exact ⟨_, mem_range_self z, rfl⟩
  have hrange_off : ∀ {i}, i ≠ i₀ → range (e i) ⊆ U := fun {i} hne p ⟨z, hz⟩ => hz ▸ hoff hne z
  have hRopen : ∀ i, i ≠ i₀ → IsOpen (R i) := fun i hne => by
    simp only [R, if_neg hne]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hpΦ, hΦ⟩ := hloc p (hrange_off hne hp)
    refine mem_of_superset ?_ (image_mono (inter_subset_left (t := Φ.source)))
    rw [Set.EqOn.image_eq (hΦ.mono inter_subset_right)]
    exact (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      ((hclE i).2.inter Φ.open_source) inter_subset_right).mem_nhds
        ⟨p, ⟨hp, hpΦ⟩, (hΦ hpΦ).symm⟩
  have hRclosed : ∀ i, i ≠ i₀ → IsClosed (R i) := fun i hne => by
    simp only [R, if_neg hne]
    rw [← range_comp]
    refine (isCompact_range (continuous_iff_continuousAt.2 fun z => ?_)).isClosed
    exact ((hsm _ (hoff hne z)).continuousAt).comp (hd i).contMDiff.continuous.continuousAt
  have hdisj : ∀ i k, i ≠ k → Disjoint (R i) (R k) := by
    have hoffR : ∀ i k, i ≠ i₀ → i ≠ k → Disjoint (R i) (R k) := fun i k hi₀ hik => by
      refine disjoint_left.2 fun q hq hq' => ?_
      simp only [R, if_neg hi₀] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hpU := hrange_off hi₀ hp
      by_cases hk : k = i₀
      · simp only [R, if_pos hk] at hq'
        rcases hq' with ⟨p', ⟨hp', hp'U⟩, hpp⟩ | hc
        · obtain rfl := hinj hp'U hpU hpp
          obtain ⟨a, ha⟩ := hp
          obtain ⟨b, hb₂⟩ := hp'
          exact hik ((hsame (ha.trans hb₂.symm)).trans hk.symm)
        · exact himg.subset (mem_image_of_mem Ψ hpU) hc
      · simp only [R, if_neg hk] at hq'
        obtain ⟨p', hp', hpp⟩ := hq'
        obtain rfl := hinj (hrange_off hk hp') hpU hpp
        obtain ⟨a, ha⟩ := hp
        obtain ⟨b, hb₂⟩ := hp'
        exact hik (hsame (ha.trans hb₂.symm))
    intro i k hik
    by_cases hi₀ : i = i₀
    · exact (hoffR k i (fun hk => hik (hi₀.trans hk.symm)) hik.symm).symm
    · exact hoffR i k hi₀ hik
  have hcov : ∀ q, ∃ i, q ∈ R i := fun q => by
    by_cases hq : q ∈ coreCircle (ρ 0)
    · exact ⟨i₀, by simp only [R, if_true]; exact .inr hq⟩
    · obtain ⟨p, hp, rfl⟩ := himg.ge hq
      obtain ⟨⟨i, z⟩, rfl⟩ := hb.2 p
      exact ⟨i, hmem i z hp⟩
  have hRcl : ∀ i, IsClopen (R i) := fun i => by
    by_cases hne : i = i₀
    · subst i
      have hc : (R i₀)ᶜ = ⋃ k ∈ ({i₀}ᶜ : Set (Fin n)), R k := by
        ext q
        simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
        exact ⟨fun hq => (hcov q).imp fun k hk => ⟨fun he => hq (he ▸ hk), hk⟩,
          fun ⟨k, hk, hqk⟩ hq => disjoint_left.1 (hdisj k i₀ hk) hqk hq⟩
      refine ⟨isOpen_compl_iff.1 ?_, isClosed_compl_iff.1 ?_⟩
      · rw [hc]; exact isOpen_biUnion fun k hk => hRopen k hk
      · rw [hc]; exact (Set.toFinite _).isClosed_biUnion fun k hk => hRclosed k hk
    · exact ⟨hRclosed i hne, hRopen i hne⟩
  -- the exterior in the component of the tube
  let θ₀ : Fin 1 → Circle × ℂ → (A i₀).carrier := fun j => invFun (e i₀) ∘ θ j
  have heθ : ∀ j p, e i₀ (θ₀ j p) = θ j p := fun j p =>
    invFun_eq (hr (Subsingleton.elim j 0 ▸ mem_range_self p))
  have hinv : ∀ w ∈ range (e i₀), _ := fun w hw =>
    isLocalDiffeomorphAt_and_preservesOrientationAt_invFun (hi i₀) (hd i₀) (ho i₀) hw
  have hrj : ∀ j, range (θ j) ⊆ range (e i₀) := fun j => Subsingleton.elim j 0 ▸ hr
  have hT : IsFramedLinkTubes (A i₀).orientation θ₀ := by
    refine ⟨fun j => (h.link.tube j).comp_of_range_subset (hrj j) (fun u hu v hv huv => ?_)
      (fun u hu => (hinv u hu).1) (fun u hu => (hinv u hu).2),
      fun j k hjk => absurd (Subsingleton.elim j k) hjk, inferInstance⟩
    exact (invFun_eq hu).symm.trans ((congrArg (e i₀) huv).trans (invFun_eq hv))
  have hTU : ∀ {z}, z ∈ coresExterior θ₀ ↔ e i₀ z ∈ U := fun {z} => by
    refine not_congr ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨j, s, hs⟩ := mem_iUnion.1 hc
      exact ⟨s, Subsingleton.elim j 0 ▸ (heθ j (s, 0)).symm.trans (congrArg (e i₀) hs)⟩
    · obtain ⟨s, hs⟩ := hc
      exact mem_iUnion.2 ⟨0, s, hi i₀ ((heθ 0 (s, 0)).trans hs)⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z, z ∈ coresExterior θ₀ :=
    (dense_compl_iUnion_coreCircle fun j => (hT.tube j).isOpenEmbedding).nonempty
  have hconn : ∀ i, IsPreconnected (R i) := fun i => by
    by_cases hne : i = i₀
    · subst i
      simp only [R, if_true]
      have hpre : IsPreconnected (Ψ '' (range (e i₀) ∩ U)) := by
        have he : range (e i₀) ∩ U = e i₀ '' coresExterior θ₀ := by
          ext p
          exact ⟨fun ⟨⟨z, hz⟩, hp⟩ => ⟨z, hTU.2 (hz.symm ▸ hp), hz⟩,
            fun ⟨z, hz, hp⟩ => ⟨⟨z, hp⟩, hp ▸ hTU.1 hz⟩⟩
        have := hA i₀
        rw [he, ← image_comp]
        exact ((hT.isPathConnected_compl_cores hz₀).isConnected.isPreconnected).image _
          fun z hz => ((hsm _ (hTU.1 hz)).continuousAt.comp
            (hd i₀).contMDiff.continuous.continuousAt).continuousWithinAt
      refine hpre.subset_closure subset_union_left (union_subset subset_closure ?_)
      rintro _ ⟨s, rfl⟩
      refine mem_closure_of_tendsto (f := fun t : ℝ => ρ 0 (s, (t : ℂ)))
        (b := 𝓝[≠] (0 : ℝ)) ?_ (eventually_mem_nhdsWithin.mono fun t ht => ?_)
      · exact ((hρe.continuous.comp (continuous_const.prodMk Complex.continuous_ofReal)).tendsto'
          _ _ (by simp)).mono_left nhdsWithin_le_nhds
      have hne' : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
      have hm : ρ 0 (s, (t : ℂ)) ∉ coreCircle (ρ 0) := fun ⟨c, hc⟩ =>
        hne' (congrArg Prod.snd (hρe.injective hc)).symm
      obtain ⟨p, hp, hpe⟩ := himg.ge hm
      obtain ⟨⟨k, z⟩, rfl⟩ := hb.2 p
      refine ⟨e k z, ⟨?_, hp⟩, hpe⟩
      -- the point comes from the punctured tube
      have hex : exchangeCircles (exchangeCircles (s, (t : ℂ))) = (s, (t : ℂ)) :=
        exchangeCircles_exchangeCircles (p := (s, (t : ℂ))) hne'
      have hx0 : (exchangeCircles (s, (t : ℂ))).2 ≠ 0 := by simpa [exchangeCircles] using hne'
      have hglue := h.gluing 0 (exchangeCircles (s, (t : ℂ))).1 _ hx0
      rw [Prod.mk.eta, hex] at hglue
      show e k z ∈ range (e i₀)
      have he := hinj hp (fun ⟨c, hc⟩ => hx0 (congrArg Prod.snd (hθe.injective hc)).symm)
        (hpe.trans hglue.symm)
      rw [show e k z = _ from he]
      exact hr (mem_range_self _)
    · simp only [R, if_neg hne]
      have := hA i
      rw [← range_comp]
      exact isPreconnected_range (continuous_iff_continuousAt.2 fun z =>
        (hsm _ (hoff hne z)).continuousAt.comp (hd i).contMDiff.continuous.continuousAt)
  have hRne : ∀ i, (R i).Nonempty := fun i => by
    by_cases hne : i = i₀
    · subst i
      exact ⟨_, hmem i₀ z₀ (hTU.1 hz₀)⟩
    · obtain ⟨z⟩ := (hA i).toNonempty
      exact ⟨_, hmem i z (hoff hne z)⟩
  have hone : ∀ i, ∃ k, R i = range (χ k) := fun i => by
    obtain ⟨q, hq⟩ := hRne i
    obtain ⟨⟨k, y⟩, hy⟩ := hb'.2 q
    have := hA' k
    exact ⟨k, ((hconn i).subset_isClopen (hcl' k) ⟨q, hq, y, hy⟩).antisymm
      ((isPreconnected_range (hd' k).contMDiff.continuous).subset_isClopen (hRcl i)
        ⟨q, ⟨y, hy⟩, hq⟩)⟩
  choose s hs using hone
  have hsb : Bijective s := by
    refine ⟨fun i k hik => by_contra fun hne => ?_, fun k => ?_⟩
    · obtain ⟨q, hq⟩ := hRne i
      exact disjoint_left.1 (hdisj i k hne) hq ((hs k).symm ▸ hik ▸ (hs i) ▸ hq)
    · obtain ⟨y⟩ := (hA' k).toNonempty
      obtain ⟨i, hi₁⟩ := hcov (χ k y)
      rw [hs i] at hi₁
      obtain ⟨y', hy'⟩ := hi₁
      exact ⟨i, hsame' hy'⟩
  let σ : Fin n ≃ Fin n' := Equiv.ofBijective s hsb
  have : ∀ k, Nonempty (A' k).carrier := fun k => (hA' k).toNonempty
  let g : ∀ i, (A i).carrier → (A' (σ i)).carrier := fun i z => invFun (χ (σ i)) (Ψ (e i z))
  have hgχ : ∀ i z, e i z ∈ U → χ (σ i) (g i z) = Ψ (e i z) := fun i z hz =>
    invFun_eq ((hs i).subset (hmem i z hz))
  have hinv' : ∀ i, ∀ w ∈ range (χ (σ i)), _ := fun i w hw =>
    isLocalDiffeomorphAt_and_preservesOrientationAt_invFun (hi' _) (hd' (σ i)) (ho' _) hw
  have hmaps : ∀ i z, e i z ∈ U → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g i) z ∧
      PreservesOrientationAt (A i).orientation (A' (σ i)).orientation (g i) z := fun i z hz => by
    obtain ⟨hl, hp⟩ := hinv' i _ ((hs i).subset (hmem i z hz))
    have h₁ : IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ (Ψ ∘ e i) z :=
      (hd i z).comp (K := collarModel 2) (P := B'.carrier) (hloc _ hz)
    refine ⟨h₁.comp (K := 𝓡 3) (P := (A' (σ i)).carrier) hl, ?_⟩
    exact hp.comp (f := Ψ ∘ e i)
      (PreservesOrientationAt.comp (g := Ψ) (f := e i) (hor _ hz) (ho i z)
        ((hloc _ hz).mdifferentiableAt (by simp)) ((hd i).mdifferentiable (by simp) z))
      (hl.mdifferentiableAt (by simp)) (h₁.mdifferentiableAt (by simp))
  -- the surgery between the two components at the tube
  have hρR : range (ρ 0) ⊆ range (χ (σ i₀)) := by
    refine (isPreconnected_range hρe.continuous).subset_isClopen (hcl' _)
      ⟨_, mem_range_self ((1 : Circle), (0 : ℂ)), (hs i₀).subset ?_⟩
    simp only [R, if_true]
    exact .inr ⟨1, rfl⟩
  let ρ₀ : Fin 1 → Circle × ℂ → (A' (σ i₀)).carrier := fun j => invFun (χ (σ i₀)) ∘ ρ j
  have hχρ : ∀ j p, χ (σ i₀) (ρ₀ j p) = ρ j p := fun j p =>
    invFun_eq (hρR (Subsingleton.elim j 0 ▸ mem_range_self p))
  have hglue : IsFramedSurgeryGluing (A i₀).orientation (A' (σ i₀)).orientation θ₀ ρ₀ (g i₀) := by
    have hρd : ∀ j, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (ρ₀ j) := fun j p =>
      (h.newTube_isLocalDiffeomorph j p).comp _ _
        (hinv' i₀ _ (hρR (Subsingleton.elim j 0 ▸ mem_range_self p))).1
    refine { link := hT, newTube_isOpenEmbedding := fun j => ?_,
             newTube_isLocalDiffeomorph := hρd,
             newTube_disjoint := fun j k hjk => absurd (Subsingleton.elim j k) hjk,
             contMDiffOn := fun z hz => ((hmaps i₀ z (hTU.1 hz)).1.contMDiffAt).contMDiffWithinAt,
             injOn := ?_, image_compl := ?_,
             orientation := fun z hz => (hmaps i₀ z (hTU.1 fun hc =>
               let ⟨j, hj⟩ := mem_iUnion.1 hc; hz j hj)).2,
             gluing := fun j c u hu => ?_ }
    · exact .of_continuous_injective_isOpenMap (hρd j).contMDiff.continuous (fun p p' hp =>
        (h.newTube_isOpenEmbedding j).injective
          ((hχρ j p).symm.trans ((congrArg (χ _) hp).trans (hχρ j p')))) (hρd j).isOpenMap
    · exact fun z hz z' hz' hzz' => hi i₀ (hinj (hTU.1 hz) (hTU.1 hz')
        (((hgχ i₀ z (hTU.1 hz)).symm.trans (congrArg _ hzz')).trans (hgχ i₀ z' (hTU.1 hz'))))
    · ext w
      refine ⟨?_, fun hw => ?_⟩
      · rintro ⟨z, hz, rfl⟩ hc
        obtain ⟨j, c, hc⟩ := mem_iUnion.1 hc
        refine himg.subset (mem_image_of_mem Ψ (hTU.1 hz)) ⟨c, ?_⟩
        show ρ 0 (c, 0) = Ψ (e i₀ z)
        rw [← hgχ i₀ z (hTU.1 hz), ← hc, Subsingleton.elim j 0]
        exact (hχρ 0 _).symm
      · have hm : χ (σ i₀) w ∈ R i₀ := (hs i₀).superset (mem_range_self w)
        simp only [R, if_true] at hm
        rcases hm with ⟨_, ⟨⟨z, rfl⟩, hz⟩, he⟩ | ⟨c, hc⟩
        · exact ⟨z, hTU.2 hz, hi' _ ((hgχ i₀ z hz).trans he)⟩
        · exact (hw (mem_iUnion.2 ⟨0, c, hi' _ ((hχρ 0 (c, 0)).trans hc)⟩)).elim
    · show invFun (χ (σ i₀)) (Ψ (e i₀ (θ₀ j (c, u)))) = _
      rw [heθ j, h.gluing j c u hu]
      rfl
  refine ⟨i₀, σ, g, θ₀, ρ₀, hglue, heθ, hgχ, honly, fun i hne => ?_⟩
  have hgl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (g i) := fun z => (hmaps i z (hoff hne z)).1
  have hgb : Bijective (g i) := by
    refine ⟨fun a b hab => hi i (hinj (hoff hne a) (hoff hne b) ?_), fun y => ?_⟩
    · exact ((hgχ i a (hoff hne a)).symm.trans (congrArg _ hab)).trans (hgχ i b (hoff hne b))
    · have hm : χ (σ i) y ∈ R i := (hs i).superset (mem_range_self y)
      simp only [R, if_neg hne] at hm
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hm
      exact ⟨z, hi' _ ((hgχ i z (hoff hne z)).trans hz)⟩
  exact ⟨hgl.diffeomorphOfBijective hgb, rfl, fun z => (hmaps i z (hoff hne z)).2⟩

end Canon

end
