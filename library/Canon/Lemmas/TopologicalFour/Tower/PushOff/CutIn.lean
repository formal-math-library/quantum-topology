/-
Replacing a tube over finitely many disjoint coordinate patches of its surface.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Cut-in of tubes

Finitely many injective local diffeomorphisms `c j` of open sets of a model space into a surface
have disjoint images, and over each of them a map `g j` of patch times fibre is given which
agrees outside a compact set of the patch with a tube `F`.  Then the maps fit together with `F`
to a smooth map, and it is an immersion where they are.

## Main results

* `TopologicalFour.exists_cutIn`: the new tube.
* `TopologicalFour.exists_cutInFamily`: the same for a family of tubes.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour

variable {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [T2Space A]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- **Cut-in.** A tube `F` and maps `g j` over patches `c j '' O j` with disjoint images, which
agree with `F` outside compact sets `K j` of the patches, give one smooth map `G`: it is `g j`
over the patch `j` and `F` outside the images of the `K j`, and its differential is injective at
every point where those of `F` and the `g j` are. -/
theorem exists_cutIn {F : A × W → M} (hF : ContMDiff (IA.prod 𝓘(ℝ, W)) IM ∞ F) {J : Type*}
    [Finite J] {c : J → V → A} {O : J → Set V} (hO : ∀ j, IsOpen (O j))
    (hc : ∀ j, ∀ u ∈ O j, IsLocalDiffeomorphAt 𝓘(ℝ, V) IA ∞ (c j) u)
    (hinj : ∀ j, InjOn (c j) (O j))
    (hdisj : Pairwise fun i j => Disjoint (c i '' O i) (c j '' O j))
    {g : J → V × W → M}
    (hg : ∀ j, ∀ u ∈ O j, ∀ w, ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, W)) IM ∞ (g j) (u, w))
    {K : J → Set V} (hK : ∀ j, IsCompact (K j)) (hKO : ∀ j, K j ⊆ O j)
    (heq : ∀ j, ∀ u ∈ O j, u ∉ K j → ∀ w, g j (u, w) = F (c j u, w)) :
    ∃ G : A × W → M, ContMDiff (IA.prod 𝓘(ℝ, W)) IM ∞ G ∧
      (∀ j, ∀ u ∈ O j, ∀ w, G (c j u, w) = g j (u, w)) ∧
      (∀ p w, (∀ j, p ∉ c j '' K j) → G (p, w) = F (p, w)) ∧
      ∀ p w,
        (∀ j, ∀ u ∈ O j, c j u = p →
          Injective (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, W)) IM (g j) (u, w))) →
        ((∀ j, p ∉ c j '' O j) → Injective (mfderiv (IA.prod 𝓘(ℝ, W)) IM F (p, w))) →
        Injective (mfderiv (IA.prod 𝓘(ℝ, W)) IM G (p, w)) := by
  classical
  let G : A × W → M := fun q =>
    if h : ∃ j, q.1 ∈ c j '' O j then g h.choose (invFunOn (c h.choose) (O h.choose) q.1, q.2)
    else F q
  have hleft : ∀ j, ∀ u ∈ O j, invFunOn (c j) (O j) (c j u) = u := fun j u hu =>
    (hinj j).leftInvOn_invFunOn hu
  have hval : ∀ j, ∀ u ∈ O j, ∀ w, G (c j u, w) = g j (u, w) := fun j u hu w => by
    have h : ∃ i, c j u ∈ c i '' O i := ⟨j, mem_image_of_mem _ hu⟩
    have hj : h.choose = j := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) h.choose_spec (mem_image_of_mem _ hu)
    show dite (∃ i, c j u ∈ c i '' O i) _ _ = _
    rw [dif_pos h, hj, hleft j u hu]
  have hout : ∀ p w, (∀ j, p ∉ c j '' K j) → G (p, w) = F (p, w) := fun p w hp => by
    by_cases h : ∃ j, p ∈ c j '' O j
    · obtain ⟨j, u, hu, rfl⟩ := h
      rw [hval j u hu, heq j u hu fun hu' => hp j (mem_image_of_mem _ hu')]
    · exact dif_neg h
  -- near a point of a patch the new map is `g j` read through the inverse of the patch
  have hinv : ∀ j, ∀ u ∈ O j,
      IsLocalDiffeomorphAt IA 𝓘(ℝ, V) ∞ (invFunOn (c j) (O j)) (c j u) := fun j u hu =>
    Manifold.isLocalDiffeomorphAt_invFunOn (hO j) (hinj j) hu (hc j u hu)
  have hnear : ∀ j, ∀ u ∈ O j, ∀ w, G =ᶠ[𝓝 (c j u, w)]
      fun q => g j (invFunOn (c j) (O j) q.1, q.2) := fun j u hu w => by
    have ho : IsOpen (c j '' O j) :=
      Manifold.isOpen_image_of_isLocalDiffeomorphAt (hO j) (hc j)
    filter_upwards [(ho.preimage continuous_fst).mem_nhds (show (c j u, w).1 ∈ c j '' O j from
      mem_image_of_mem _ hu)] with q hq
    obtain ⟨v, hv, hv'⟩ := hq
    obtain ⟨q₁, q₂⟩ := q
    obtain rfl : c j v = q₁ := hv'
    rw [hval j v hv, hleft j v hv]
  have hfar : ∀ p w, (∀ j, p ∉ c j '' O j) → G =ᶠ[𝓝 (p, w)] F := fun p w hp => by
    have hcl : IsClosed (⋃ j, c j '' K j) :=
      isClosed_iUnion_of_finite fun j => ((hK j).image_of_continuousOn fun u hu =>
        (hc j u (hKO j hu)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    filter_upwards [(hcl.isOpen_compl.preimage continuous_fst).mem_nhds
      (show (p, w).1 ∈ (⋃ j, c j '' K j)ᶜ by
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        exact fun j => fun hj => hp j (image_mono (hKO j) hj))] with q hq
    simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists] at hq
    exact hout q.1 q.2 hq
  have hread : ∀ j, ∀ u ∈ O j, ∀ w, ContMDiffAt (IA.prod 𝓘(ℝ, W)) (𝓘(ℝ, V).prod 𝓘(ℝ, W)) ∞
      (fun q : A × W => (invFunOn (c j) (O j) q.1, q.2)) (c j u, w) := fun j u hu w =>
    ((hinv j u hu).contMDiffAt.comp (c j u, w) contMDiffAt_fst).prodMk contMDiffAt_snd
  refine ⟨G, fun q => ?_, hval, hout, fun p w hgd hFd => ?_⟩
  · obtain ⟨p, w⟩ := q
    by_cases h : ∃ j, p ∈ c j '' O j
    · obtain ⟨j, u, hu, rfl⟩ := h
      refine ((show ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, W)) IM ∞ (g j)
        (invFunOn (c j) (O j) (c j u), w) by rw [hleft j u hu]; exact hg j u hu w).comp
        (c j u, w) (hread j u hu w)).congr_of_eventuallyEq (hnear j u hu w)
    · exact (hF _).congr_of_eventuallyEq (hfar p w (not_exists.1 h))
  · by_cases h : ∃ j, p ∈ c j '' O j
    · obtain ⟨j, u, hu, rfl⟩ := h
      rw [(hnear j u hu w).mfderiv_eq]
      set r : A × W → V × W := fun q => (invFunOn (c j) (O j) q.1, q.2) with hr
      have hru : r (c j u, w) = (u, w) := Prod.ext (hleft j u hu) rfl
      have h1 : MDifferentiableAt (𝓘(ℝ, V).prod 𝓘(ℝ, W)) IM (g j) (r (c j u, w)) := by
        rw [hru]
        exact (hg j u hu w).mdifferentiableAt (by simp)
      rw [show (fun q : A × W => g j (invFunOn (c j) (O j) q.1, q.2)) = g j ∘ r from rfl,
        mfderiv_comp (c j u, w) (f := r) h1 ((hread j u hu w).mdifferentiableAt (by simp))]
      refine (show Injective (mfderiv _ IM (g j) (r (c j u, w))) by
        rw [hru]; exact hgd j u hu rfl).comp ?_
      rw [show r = Prod.map (invFunOn (c j) (O j)) id from rfl,
        mfderiv_prodMap ((hinv j u hu).mdifferentiableAt (by simp)) mdifferentiableAt_id,
        mfderiv_id]
      intro a b hab
      obtain ⟨hab1, hab2⟩ := Prod.ext_iff.1 hab
      exact Prod.ext (((hinv j u hu).mfderivToContinuousLinearEquiv (by simp)).injective hab1) hab2
    · rw [(hfar p w (not_exists.1 h)).mfderiv_eq]
      exact hFd (not_exists.1 h)

/-- **Cut-in for families.** The same for finitely many patches spread over a family of tubes:
the patch `c j` lies on the surface `idx j`. -/
theorem exists_cutInFamily {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
    [∀ i, ChartedSpace HA (S i)] [∀ i, T2Space (S i)] {F : ∀ i, S i × W → M}
    (hF : ∀ i, ContMDiff (IA.prod 𝓘(ℝ, W)) IM ∞ (F i)) {J : Type*} [Finite J] {idx : J → ι}
    {c : ∀ j, V → S (idx j)} {O : J → Set V} (hO : ∀ j, IsOpen (O j))
    (hc : ∀ j, ∀ u ∈ O j, IsLocalDiffeomorphAt 𝓘(ℝ, V) IA ∞ (c j) u)
    (hinj : ∀ j, InjOn (c j) (O j))
    (hdisj : ∀ j k, ∀ u ∈ O j, ∀ v ∈ O k,
      (⟨idx j, c j u⟩ : Σ i, S i) = ⟨idx k, c k v⟩ → j = k)
    {g : J → V × W → M}
    (hg : ∀ j, ∀ u ∈ O j, ∀ w, ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, W)) IM ∞ (g j) (u, w))
    {K : J → Set V} (hK : ∀ j, IsCompact (K j)) (hKO : ∀ j, K j ⊆ O j)
    (heq : ∀ j, ∀ u ∈ O j, u ∉ K j → ∀ w, g j (u, w) = F (idx j) (c j u, w)) :
    ∃ G : ∀ i, S i × W → M, (∀ i, ContMDiff (IA.prod 𝓘(ℝ, W)) IM ∞ (G i)) ∧
      (∀ j, ∀ u ∈ O j, ∀ w, G (idx j) (c j u, w) = g j (u, w)) ∧
      (∀ x : Σ i, S i, (∀ j, ∀ u ∈ K j, x ≠ ⟨idx j, c j u⟩) →
        ∀ w, G x.1 (x.2, w) = F x.1 (x.2, w)) ∧
      ∀ x : Σ i, S i, ∀ w,
        (∀ j, ∀ u ∈ O j, x = ⟨idx j, c j u⟩ →
          Injective (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, W)) IM (g j) (u, w))) →
        ((∀ j, ∀ u ∈ O j, x ≠ ⟨idx j, c j u⟩) →
          Injective (mfderiv (IA.prod 𝓘(ℝ, W)) IM (F x.1) (x.2, w))) →
        Injective (mfderiv (IA.prod 𝓘(ℝ, W)) IM (G x.1) (x.2, w)) := by
  -- the patches of one surface
  let c' : ∀ i, {j // idx j = i} → V → S i := fun i j u => j.2 ▸ c j.1 u
  have hc' : ∀ j u, c' (idx j) ⟨j, rfl⟩ u = c j u := fun _ _ => rfl
  have hsig : ∀ i (j : {j // idx j = i}) u,
      (⟨idx j.1, c j.1 u⟩ : Σ i, S i) = ⟨i, c' i j u⟩ := by
    rintro i ⟨j, rfl⟩ u
    rfl
  have key : ∀ i, ∃ G : S i × W → M, ContMDiff (IA.prod 𝓘(ℝ, W)) IM ∞ G ∧
      (∀ j : {j // idx j = i}, ∀ u ∈ O j.1, ∀ w, G (c' i j u, w) = g j.1 (u, w)) ∧
      (∀ p w, (∀ j : {j // idx j = i}, p ∉ c' i j '' K j.1) → G (p, w) = F i (p, w)) ∧
      ∀ p w,
        (∀ j : {j // idx j = i}, ∀ u ∈ O j.1, c' i j u = p →
          Injective (mfderiv (𝓘(ℝ, V).prod 𝓘(ℝ, W)) IM (g j.1) (u, w))) →
        ((∀ j : {j // idx j = i}, p ∉ c' i j '' O j.1) →
          Injective (mfderiv (IA.prod 𝓘(ℝ, W)) IM (F i) (p, w))) →
        Injective (mfderiv (IA.prod 𝓘(ℝ, W)) IM G (p, w)) := fun i =>
    exists_cutIn (hF i) (c := c' i) (O := fun j => O j.1) (g := fun j => g j.1)
      (K := fun j => K j.1) (fun j => hO j.1)
      (by rintro ⟨j, rfl⟩; exact hc j) (by rintro ⟨j, rfl⟩; exact hinj j)
      (fun j k hjk => disjoint_left.2 (by
        rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
        exact hjk (Subtype.ext (hdisj k.1 j.1 v hv u hu
          (by rw [hsig i k v, hsig i j u, huv]))).symm))
      (fun j => hg j.1) (fun j => hK j.1) (fun j => hKO j.1)
      (by rintro ⟨j, rfl⟩; exact heq j)
  choose G hG hval hout himm using key
  refine ⟨G, hG, fun j u hu w => hval _ ⟨j, rfl⟩ u hu w, ?_, ?_⟩
  · rintro ⟨i, p⟩ hx w
    exact hout i p w fun j ⟨u, hu, hup⟩ => hx j.1 u hu (by rw [hsig i j u, hup])
  · rintro ⟨i, p⟩ w hgd hFd
    exact himm i p w (fun j u hu hup => hgd j.1 u hu (by rw [hsig i j u, hup]))
      fun hp => hFd fun j u hu hx => by
        obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx
        exact hp ⟨j, rfl⟩ ⟨u, hu, (eq_of_heq hx).symm⟩

end TopologicalFour
