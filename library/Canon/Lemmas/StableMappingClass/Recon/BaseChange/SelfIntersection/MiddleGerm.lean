/-
The part of a self-intersection which deforms away.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GermCover
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Cover
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Germ
import Canon.Lemmas.StableMappingClass.Recon.Detection.StratumClass

/-!
# A part of a self-intersection which deforms away

Let the fibre product of `ξ` with itself consist of a closed set `D`, the diagonal and the graph
of an involution, and a closed set `C` disjoint from `D` over the range of an injective `L`.  If
`ξ ∘ L` deforms to a map with no solution of the equation near `D`, the part of the class of the
graph near `D` is exact over the range of `L`.  So its product with a cocycle carried over that
range has on cycles the value of the germ at `C` alone.

Route: the part near `D` pulled back along `L × id` is the end of a cocycle on the deformation
whose other end is zero; descent along `L × id` makes it exact near the range.

## Main results

* `StableMappingClass.Recon.linearCombination_eq_zero_of_cover`: small simplices.
* `StableMappingClass.Recon.exists_endpoint_of_deformation`: the end of the deformation is null.
* `StableMappingClass.Recon.exists_killsRelCycles_middle`: the part near `D` is exact.
* `StableMappingClass.Recon.linearCombination_cup_eq_of_exact_part`,
  `exists_germ_of_exact_part`: the germ at `C` has the value.
-/

open AlgebraicTopology Set Topology
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {W : Type u} [TopologicalSpace W]

/-- **A cocycle vanishing on the members of an open cover is zero on cycles.** -/
theorem linearCombination_eq_zero_of_cover {k : ℕ} {ξ : singularCochain W ℂ k} (𝒰 : Set (Set W))
    (h𝒰 : ∀ V ∈ 𝒰, IsOpen V) (hcov : ∀ x, ∃ V ∈ 𝒰, x ∈ V)
    (hd : singularCoboundary ℂ W ℂ k ξ = 0) (hv : ∀ V ∈ 𝒰, IsVanishingOn ξ V)
    {z : singularChain W k} (hz : singularChainBoundary W k z = 0) :
    Finsupp.linearCombination ℤ ξ z = 0 := by
  have hc : ⋃ V ∈ 𝒰, interior V = univ := eq_univ_of_forall fun x => by
    obtain ⟨V, hV, hx⟩ := hcov x
    exact mem_biUnion hV ((h𝒰 V hV).interior_eq.symm ▸ hx)
  have hsmall : IsVanishingOnSmall 𝒰 ξ := fun σ ⟨V, hV, hσ⟩ =>
    hv V hV σ fun t => hσ ⟨t, rfl⟩
  obtain ⟨-, h₀, h₁⟩ := exists_small_cochain_operators (R := ℂ) (A := ℂ) hc
  rcases k with _ | j
  · rw [h₀ ξ hsmall hd]
    simp
  · obtain ⟨ζ, -, rfl⟩ := h₁ j ξ hsmall hd
    rw [linearCombination_singularCoboundary_eq, hz, map_zero]

/-- A cocycle vanishing on a set into which a homotopic map goes pulls back to one killing
cycles. -/
theorem killsRelCycles_transport_of_homotopic {A : Type u} [TopologicalSpace A] {k : ℕ}
    {v : singularCochain W ℂ k} (hd : singularCoboundary ℂ W ℂ k v = 0) {V : Set W}
    (hv : IsVanishingOn v V) {f g : C(A, W)} (h : f.Homotopic g) (hg : ∀ a, g a ∈ V) :
    KillsRelCycles univ univ (singularCochainTransport ℂ f k v) :=
  killsRelCycles_transport_of_pullback (φ := ⟨v, mem_singularCocycles_iff.2 hd⟩) <|
    (DFunLike.congr_fun (singularCohomologyRingMap_eq_of_homotopic ℂ h) _).trans
      (pullback_of_mk_eq_zero hv hg)

section Middle

variable {X P Y Lam : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace P]
  [CompactSpace P] [T2Space P] [TopologicalSpace Y] [TopologicalSpace Lam]

omit [CompactSpace X] [CompactSpace P] in
/-- **The end of the deformation is null**: a cocycle on `X × P` which agrees near the two graphs
of `L` with the pull-back of `T`, vanishes off them and kills cycles. -/
theorem exists_endpoint_of_deformation {ξ : C(P, Y)} {k : ℕ} {T : singularCochain (Y × P) ℂ k}
    (hT : IsVanishingOn T {w | w.1 ≠ ξ w.2}) (hdT : singularCoboundary ℂ (Y × P) ℂ k T = 0)
    {L : C(X, P)} {σ : C(P, P)} {Φ : C(X × Lam, Y)} {t₀ t₁ : Lam} [T2Space Lam] (ht : t₁ ≠ t₀)
    (hpath : Joined t₀ t₁) (hΦ : ∀ x, Φ (x, t₀) = ξ (L x)) {O : Set (P × (X × Lam))}
    (hO : IsOpen O) (hmem : ∀ x, (L x, (x, t₀)) ∈ O ∧ (σ (L x), (x, t₀)) ∈ O)
    (hsol : ∀ w ∈ O, ξ w.1 = Φ w.2 → w.2.2 = t₀ ∧ (w.1 = L w.2.1 ∨ w.1 = σ (L w.2.1))) :
    ∃ w : singularCochain (X × P) ℂ k, singularCoboundary ℂ (X × P) ℂ k w = 0 ∧
      KillsRelCycles univ univ w ∧
      IsVanishingOn (w - singularCochainTransport ℂ
        ((ξ.comp L).prodMap (ContinuousMap.id P)) k T) {p | (p.2, (p.1, t₀)) ∈ O} ∧
      IsVanishingOn w {p | ¬(p.2 = L p.1 ∨ p.2 = σ (L p.1))} := by
  let G : C((X × Lam) × P, Y × P) := Φ.prodMap (ContinuousMap.id P)
  let O' : Set ((X × Lam) × P) := (fun v => (v.2, v.1)) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (continuous_snd.prodMk continuous_fst)
  let K : Set ((X × Lam) × P) := {v | v.1.2 = t₀ ∧ (v.2 = L v.1.1 ∨ v.2 = σ (L v.1.1))}
  have hK : IsClosed K := by
    have h₁ : Continuous fun v : (X × Lam) × P => L v.1.1 :=
      L.continuous.comp (continuous_fst.comp continuous_fst)
    exact (isClosed_eq (continuous_snd.comp continuous_fst) continuous_const).inter
      ((isClosed_eq continuous_snd h₁).union (isClosed_eq continuous_snd (σ.continuous.comp h₁)))
  have hKO : K ⊆ O' := by
    rintro ⟨⟨x, t⟩, b⟩ ⟨rfl : t = t₀, hb⟩
    obtain rfl | rfl : b = L x ∨ b = σ (L x) := hb
    exacts [(hmem x).1, (hmem x).2]
  obtain ⟨v, hv, hvu, hv0⟩ := exists_glue_of_eq hO' hK.isOpen_compl
    (c := singularCochainTransport ℂ G k T) (c' := 0)
    (by rw [← singularCochainTransport_singularCoboundary, hdT, map_zero]
        exact isVanishingOn_zero _ _)
    (by rw [map_zero]; exact isVanishingOn_zero _ _)
    (by
      rw [sub_zero]
      refine (isVanishingOn_transport G hT).mono fun v hv he => hv.2 ?_
      exact hsol _ hv.1 he.symm)
  rw [sub_zero] at hv0
  have hdv : singularCoboundary ℂ ((X × Lam) × P) ℂ k v = 0 :=
    isVanishingOn_univ_iff.1 <| hv.mono fun p _ => (em (p ∈ K)).imp (fun h => hKO h) id
  let ι : Lam → C(X × P, (X × Lam) × P) := fun t =>
    ((ContinuousMap.id X).prodMk (ContinuousMap.const X t)).prodMap (ContinuousMap.id P)
  have hhom : (ι t₀).Homotopic (ι t₁) := by
    obtain ⟨γ⟩ := hpath
    exact ⟨⟨⟨fun p => ((p.2.1, γ p.1), p.2.2), by fun_prop⟩,
      fun p => congrArg (fun t => ((p.1, t), p.2)) γ.source,
      fun p => congrArg (fun t => ((p.1, t), p.2)) γ.target⟩⟩
  refine ⟨singularCochainTransport ℂ (ι t₀) k v, ?_,
    killsRelCycles_transport_of_homotopic hdv hv0 hhom fun p hp => ht hp.1, ?_,
    (isVanishingOn_transport (ι t₀) hv0).mono fun p hp hpK => hp hpK.2⟩
  · rw [← singularCochainTransport_singularCoboundary, hdv, map_zero]
  · have he : singularCochainTransport ℂ (ι t₀) k (singularCochainTransport ℂ G k T) =
        singularCochainTransport ℂ ((ξ.comp L).prodMap (ContinuousMap.id P)) k T := by
      rw [singularCochainTransport_comp]
      refine congrArg (fun g : C(X × P, Y × P) => singularCochainTransport ℂ g k T) ?_
      exact ContinuousMap.ext fun p => Prod.ext (hΦ p.1) rfl
    rw [← he, ← map_sub]
    exact isVanishingOn_transport (ι t₀) hvu

/-- **The part near the diagonal and the graph is exact over the range**: a cocycle carried by
them there, and equal off `C` to the pull-back of one supported on the graph. -/
theorem exists_killsRelCycles_middle {ξ : C(P, Y)} {k : ℕ} (hk : k ≠ 0)
    {T : singularCochain (Y × P) ℂ k}
    (hT : IsVanishingOn T {w | w.1 ≠ ξ w.2}) (hdT : singularCoboundary ℂ (Y × P) ℂ k T = 0)
    {L : C(X, P)} (hL : Function.Injective L) {σ : C(P, P)} {C : Set (P × P)} (hC : IsClosed C)
    (hS : ∀ w : P × P, ξ w.1 = ξ w.2 → (w.2 = w.1 ∨ w.2 = σ w.1) ∨ w ∈ C)
    (hCD : ∀ w ∈ C, w.1 ∈ range L → w.2 ≠ w.1 ∧ w.2 ≠ σ w.1)
    (hX : ∀ p : X × P, IsAcyclicAt p) (hW : ∀ w : P × P, IsAcyclicAt w)
    {Φ : C(X × Lam, Y)} {t₀ t₁ : Lam} [T2Space Lam] (ht : t₁ ≠ t₀) (hpath : Joined t₀ t₁)
    (hΦ : ∀ x, Φ (x, t₀) = ξ (L x)) {O : Set (P × (X × Lam))} (hO : IsOpen O)
    (hmem : ∀ x, (L x, (x, t₀)) ∈ O ∧ (σ (L x), (x, t₀)) ∈ O)
    (hsol : ∀ w ∈ O, ξ w.1 = Φ w.2 → w.2.2 = t₀ ∧ (w.1 = L w.2.1 ∨ w.1 = σ (L w.2.1))) :
    ∃ (c : singularCochain (P × P) ℂ k) (N : Set (P × P)), IsOpen N ∧
      range L ×ˢ univ ⊆ N ∧ IsVanishingOn c {w | w.2 = w.1 ∨ w.2 = σ w.1}ᶜ ∧
      IsVanishingOn (c - singularCochainTransport ℂ (ξ.prodMap (ContinuousMap.id P)) k T) (N \ C) ∧
      KillsRelCycles univ N c := by
  set D : Set (P × P) := {w | w.2 = w.1 ∨ w.2 = σ w.1} with hD
  have hDc : IsClosed D := (isClosed_eq continuous_snd continuous_fst).union
    (isClosed_eq continuous_snd (σ.continuous.comp continuous_fst))
  let F : Set P := Prod.fst '' (C ∩ D)
  have hF : IsClosed F := ((hC.inter hDc).isCompact.image continuous_fst).isClosed
  let W₀ : Set (P × P) := Prod.fst ⁻¹' Fᶜ
  have hW₀ : IsOpen W₀ := hF.isOpen_compl.preimage continuous_fst
  have hW₀CD : ∀ w ∈ W₀, w ∈ D → w ∉ C := fun w hw hwD hwC => hw ⟨w, ⟨hwC, hwD⟩, rfl⟩
  have hLW₀ : ∀ (x : X) (b : P), (L x, b) ∈ W₀ := by
    rintro x b ⟨⟨a, b'⟩, ⟨hwC, hwD⟩, rfl : a = L x⟩
    exact hwD.elim (hCD _ hwC ⟨x, rfl⟩).1 (hCD _ hwC ⟨x, rfl⟩).2
  set u := singularCochainTransport ℂ (ξ.prodMap (ContinuousMap.id P)) k T with hu
  have hdu : singularCoboundary ℂ (P × P) ℂ k u = 0 := by
    rw [hu, ← singularCochainTransport_singularCoboundary, hdT, map_zero]
  have huS : IsVanishingOn u {w | ξ w.1 ≠ ξ w.2} := isVanishingOn_transport _ hT
  -- the part near `D`
  obtain ⟨c, hc, hcu, hc0⟩ := exists_glue_of_eq (hW₀.sdiff hC) hDc.isOpen_compl (c := u) (c' := 0)
    (by rw [hdu]; exact isVanishingOn_zero _ _) (by rw [map_zero]; exact isVanishingOn_zero _ _)
    (by
      rw [sub_zero]
      exact huS.mono fun w hw he => (hS w he).elim hw.2 hw.1.2)
  rw [sub_zero] at hc0
  have hcW₀ : IsRelCocycleOn univ W₀ c := isRelCocycleOn_univ_iff.2 <| hc.mono fun w hw =>
    (em (w ∈ D)).imp (fun h => ⟨hw, hW₀CD w hw h⟩) id
  -- the pull-back to `X × P`
  let f : C(X × P, P × P) := L.prodMap (ContinuousMap.id P)
  obtain ⟨w, hdw, hwk, hwT, hw0⟩ :=
    exists_endpoint_of_deformation hT hdT ht hpath hΦ hO hmem hsol
  let O₀ : Set (X × P) := {p | (p.2, (p.1, t₀)) ∈ O}
  have hO₀ : IsOpen O₀ := hO.preimage
    (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
  have hf : KillsRelCycles univ univ (singularCochainTransport ℂ f k c) := by
    intro z hz hdz
    refine (sub_eq_zero.1 ((linearCombination_sub_cochain _ _ z).symm.trans ?_)).trans
      (hwk z hz hdz)
    refine linearCombination_eq_zero_of_cover
      {O₀ ∩ f ⁻¹' (W₀ \ C), f ⁻¹' Dᶜ} ?_ (fun p => ?_) ?_ ?_
      (eq_zero_of_mem_sdiff_univ hdz)
    · rintro V (rfl | rfl)
      exacts [hO₀.inter ((hW₀.sdiff hC).preimage f.continuous),
        hDc.isOpen_compl.preimage f.continuous]
    · by_cases hp : f p ∈ D
      · refine ⟨_, Or.inl rfl, ?_, hLW₀ _ _, hW₀CD _ (hLW₀ _ _) hp⟩
        obtain ⟨x, q⟩ := p
        obtain rfl | rfl : q = L x ∨ q = σ (L x) := hp
        exacts [(hmem x).1, (hmem x).2]
      · exact ⟨_, Or.inr rfl, hp⟩
    · rw [map_sub, ← singularCochainTransport_singularCoboundary, hdw, sub_zero]
      exact isVanishingOn_univ_iff.1 <|
        (isVanishingOn_transport f hcW₀.2).mono fun p _ => hLW₀ _ _
    · rintro V (rfl | rfl)
      · have h₁ := (isVanishingOn_transport f hcu).mono
          (T := O₀ ∩ f ⁻¹' (W₀ \ C)) inter_subset_right
        rw [map_sub, hu, singularCochainTransport_comp,
          show (ξ.prodMap (ContinuousMap.id P)).comp f =
            (ξ.comp L).prodMap (ContinuousMap.id P) from rfl] at h₁
        have := h₁.sub (hwT.mono inter_subset_left)
        rwa [sub_sub_sub_cancel_right] at this
      · exact (isVanishingOn_transport f hc0).sub <| hw0.mono fun p hp hpD => hp hpD
  -- descent
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨N, hN, hRN, hkill⟩ := exists_killsRelCycles_of_pullback_germ f
    (S := range f) (S₁ := ∅) (isCompact_range f.continuous) isClosed_empty sdiff_subset
    (fun p q _ he => Prod.ext (hL (congrArg Prod.fst he)) (congrArg Prod.snd he : _))
    (fun w _ => hW w) hX (i := i) (by rw [inter_empty, preimage_empty]; exact isExactNear_empty i)
    hW₀ (range_subset_iff.2 fun p => hLW₀ _ _) (fun p => hLW₀ _ _) hcW₀ isOpen_empty
    (by rw [inter_empty]) (killsRelCycles_empty _) hf
  refine ⟨c, N ∩ W₀, hN.inter hW₀, ?_, hc0, hcu.mono fun w hw => ⟨hw.1.2, hw.2⟩,
    hkill.mono inter_subset_left⟩
  rintro ⟨a, b⟩ ⟨⟨x, rfl⟩, -⟩
  exact ⟨hRN ⟨(x, b), rfl⟩, hLW₀ x b⟩

end Middle

/-- **The value on cycles.**  The product of the supported cocycle with `φ` has the value of a
supported cocycle which is that product near the rest, and vanishes near `D` and off `R`. -/
theorem linearCombination_cup_eq_of_exact_part {b l : ℕ} (hke : Even (b + 1))
    {S C D R N U₁ U₂ : Set W} (hSc : IsClosed S) (hC : IsClosed C) (hR : IsClosed R)
    (hN : IsOpen N) (hRN : R ⊆ N) (hCS : C ⊆ S) (hU₁ : IsOpen U₁) (hU₁N : U₁ ⊆ N ∩ Dᶜ)
    (hU₂ : IsOpen U₂) (hU₂N : U₂ ⊆ N \ C) (hSR : ∀ x ∈ S, x ∈ R → x ∈ U₁ ∨ x ∈ U₂)
    {u uD : singularCochain W ℂ (b + 1)} (hu : IsRelCocycleOn S univ u)
    (hDv : IsVanishingOn uD Dᶜ) (hDu : IsVanishingOn (uD - u) (N \ C))
    (hDk : KillsRelCycles univ N uD) {φ : singularCochain W ℂ l}
    (hdφ : singularCoboundary ℂ W ℂ l φ = 0) (hφ : IsVanishingOn φ Rᶜ)
    {v : singularCochain W ℂ (b + l + 1)} (hdv : singularCoboundary ℂ W ℂ (b + l + 1) v = 0)
    (hv₁ : IsVanishingOn (v - cochainCupAux (LinearMap.mul ℂ ℂ) (b + 1) l (b + l + 1) u φ) U₁)
    (hv₂ : IsVanishingOn v U₂) (hvR : IsVanishingOn v Rᶜ) (hv0 : IsVanishingOn v Sᶜ)
    {z : singularChain W (b + l + 1)} (hz : singularChainBoundary W (b + l + 1) z = 0) :
    Finsupp.linearCombination ℤ v z = Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℂ ℂ) (b + 1) l (b + l + 1) u φ) z := by
  obtain ⟨β, -, hβ⟩ := hDk.exists_primitive
  let p := cochainCupAux (LinearMap.mul ℂ ℂ) b l (b + l) β φ
  let ζ := restrictCochain N p
  let μ : singularCochain W ℂ (b + 1) →ₗ[ℂ] singularCochain W ℂ l →ₗ[ℂ]
      singularCochain W ℂ (b + l + 1) := cochainCupAux (LinearMap.mul ℂ ℂ) (b + 1) l (b + l + 1)
  have hp : singularCoboundary ℂ W ℂ (b + l) p =
      μ (singularCoboundary ℂ W ℂ b β) φ := by
    rw [singularCoboundary_cochainCupAux, hdφ, map_zero, smul_zero, add_zero]
  have hζN : IsVanishingOn (singularCoboundary ℂ W ℂ (b + l) ζ - μ uD φ) N := by
    have h₁ := (isVanishingOn_restrictCochain_sub (W := N) p).singularCoboundary ℂ
    have h₂ := hβ.cochainCupAux_left (LinearMap.mul ℂ ℂ) l (b + l + 1) φ
    rw [map_sub, hp] at h₁
    rw [map_sub, LinearMap.sub_apply] at h₂
    have := h₁.sub h₂
    simpa [μ, ζ] using this
  have hζR : IsVanishingOn (singularCoboundary ℂ W ℂ (b + l) ζ) Rᶜ :=
    IsVanishingOn.singularCoboundary ℂ <| isVanishingOn_restrictCochain <|
      (hφ.cochainCupAux_right (LinearMap.mul ℂ ℂ) b (b + l) β).mono inter_subset_right
  have hd : singularCoboundary ℂ W ℂ (b + l + 1)
      (μ u φ - v - singularCoboundary ℂ W ℂ (b + l) ζ) = 0 := by
    have h' : singularCoboundary ℂ W ℂ (b + l + 1) (μ u φ) = 0 := by
      refine isVanishingOn_univ_iff.1 ?_
      obtain ⟨_, -, -, -, hv', -⟩ := isGermExtension_of_cocycle (a := b + 1)
        (b := l) (n := b + l + 1) (by omega) hke hu
        (isRelCocycleOn_univ_iff.2 (by rw [hdφ]; exact isVanishingOn_zero _ univ))
      exact hv'.2
    rw [map_sub, map_sub, h', hdv, singularCoboundary_singularCoboundary, sub_zero, sub_zero]
  have h0 := linearCombination_eq_zero_of_cover {U₁, U₂, Rᶜ, Sᶜ ∩ (N \ C)} ?_ (fun x => ?_) hd
    ?_ hz
  · rwa [linearCombination_sub_cochain, linearCombination_singularCoboundary_eq, hz, map_zero,
      sub_zero, linearCombination_sub_cochain, sub_eq_zero, eq_comm] at h0
  · rintro V (h | h | h | h) <;> rw [h]
    exacts [hU₁, hU₂, hR.isOpen_compl, hSc.isOpen_compl.inter (hN.sdiff hC)]
  · by_cases hxR : x ∈ R
    · by_cases hxS : x ∈ S
      · rcases hSR x hxS hxR with h | h
        exacts [⟨U₁, .inl rfl, h⟩, ⟨U₂, .inr (.inl rfl), h⟩]
      · exact ⟨_, .inr (.inr (.inr rfl)), hxS, hRN hxR, fun h => hxS (hCS h)⟩
    · exact ⟨_, .inr (.inr (.inl rfl)), hxR⟩
  · rintro V (h | h | h | h) <;> rw [h]
    · -- near the rest
      have h₃ := hζN.mono (T := U₁) fun x hx => (hU₁N hx).1
      have h₄ := (hDv.cochainCupAux_left (LinearMap.mul ℂ ℂ) l (b + l + 1) φ).mono
        (T := U₁) fun x hx => (hU₁N hx).2
      intro σ hσ
      have e₁ := hv₁ σ hσ
      have e₃ := h₃ σ hσ
      have e₄ := h₄ σ hσ
      simp only [μ, Pi.sub_apply] at e₁ e₃ e₄ ⊢
      linear_combination -e₁ - e₃ - e₄
    · -- near `D`
      have h₃ := hζN.mono (T := U₂) fun x hx => (hU₂N hx).1
      have h₄ := (hDu.cochainCupAux_left (LinearMap.mul ℂ ℂ) l (b + l + 1) φ).mono (T := U₂) hU₂N
      rw [map_sub, LinearMap.sub_apply] at h₄
      intro σ hσ
      have e₁ := hv₂ σ hσ
      have e₃ := h₃ σ hσ
      have e₄ := h₄ σ hσ
      simp only [μ, Pi.sub_apply] at e₁ e₃ e₄ ⊢
      linear_combination -e₁ - e₃ - e₄
    · exact ((hφ.cochainCupAux_right (LinearMap.mul ℂ ℂ) (b + 1) (b + l + 1) u).sub hvR).sub hζR
    · have h₁ := hv0.mono (T := Sᶜ ∩ (N \ C)) inter_subset_left
      have h₃ := hζN.mono (T := Sᶜ ∩ (N \ C)) (inter_subset_right.trans sdiff_subset)
      have h₄ := (hDu.cochainCupAux_left (LinearMap.mul ℂ ℂ) l (b + l + 1) φ).mono
        (T := Sᶜ ∩ (N \ C)) inter_subset_right
      rw [map_sub, LinearMap.sub_apply] at h₄
      intro σ hσ
      have e₁ := h₁ σ hσ
      have e₃ := h₃ σ hσ
      have e₄ := h₄ σ hσ
      simp only [μ, Pi.sub_apply] at e₁ e₃ e₄ ⊢
      linear_combination -e₁ - e₃ - e₄

/-- **The germ at the rest has the value.**  When the part near `D` of a supported cocycle is
exact over `R`, its product with a cocycle vanishing off `R` has on cycles the value of an
extension of a germ which is that cocycle near the rest `C` and vanishes near `D` and off `R`. -/
theorem exists_germ_of_exact_part [CompactSpace W] [T2Space W] {k l n : ℕ} (hk : k ≠ 0)
    (hke : Even k) (hn : k + l = n) {S C D R N : Set W} (hSc : IsClosed S) (hC : IsClosed C)
    (hD : IsClosed D) (hR : IsClosed R) (hCS : C ⊆ S) (hS : S ⊆ D ∪ C)
    (hCDR : Disjoint (C ∩ R) (D ∩ R)) (hN : IsOpen N) (hRN : R ⊆ N)
    {u uD : singularCochain W ℂ k} (hu : IsRelCocycleOn S univ u) (hDv : IsVanishingOn uD Dᶜ)
    (hDu : IsVanishingOn (uD - u) (N \ C)) (hDk : KillsRelCycles univ N uD)
    {φ : singularCochain W ℂ l} (hdφ : singularCoboundary ℂ W ℂ l φ = 0)
    (hφ : IsVanishingOn φ Rᶜ) :
    ∃ (c : singularCochain W ℂ l) (v : singularCochain W ℂ n), IsGermExtension u S c v ∧
      (∀ z, singularChainBoundary W n z = 0 → Finsupp.linearCombination ℤ v z =
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) k l n u φ) z) ∧
      (∃ M, IsOpen M ∧ D ∪ Rᶜ ⊆ M ∧ IsVanishingOn c M) ∧
      ∀ (Z : Type u) [TopologicalSpace Z] (f : C(Z, W)), (∀ p, f p ∈ C) →
        ∀ z : singularChain Z l, singularChainBoundary Z l z = 0 →
          Finsupp.linearCombination ℤ (singularCochainTransport ℂ f l c) z =
            Finsupp.linearCombination ℤ (singularCochainTransport ℂ f l φ) z := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain rfl : n = b + l + 1 := by omega
  obtain ⟨V₁, V₂, hV₁, hV₂, hCV, hDV, hV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hC.inter hR).isCompact (hD.inter hR).isCompact hCDR
  let U₁ : Set W := V₁ ∩ N ∩ Dᶜ
  let U₂ : Set W := V₂ ∩ N ∩ Cᶜ
  have hU₁ : IsOpen U₁ := (hV₁.inter hN).inter hD.isOpen_compl
  have hU₂ : IsOpen U₂ := (hV₂.inter hN).inter hC.isOpen_compl
  have hC₁ : ∀ x ∈ C, x ∈ R → x ∈ U₁ := fun x hx hxR => ⟨⟨hCV ⟨hx, hxR⟩, hRN hxR⟩,
    fun hxD => disjoint_left.1 hCDR ⟨hx, hxR⟩ ⟨hxD, hxR⟩⟩
  have hD₂ : ∀ x ∈ D, x ∈ R → x ∈ U₂ := fun x hx hxR => ⟨⟨hDV ⟨hx, hxR⟩, hRN hxR⟩,
    fun hxC => disjoint_left.1 hCDR ⟨hxC, hxR⟩ ⟨hx, hxR⟩⟩
  -- the germ
  obtain ⟨c, hc, hcφ, hc0⟩ := exists_glue_of_eq hU₁ (hU₂.union hR.isOpen_compl)
    (c := φ) (c' := 0) (by rw [hdφ]; exact isVanishingOn_zero _ _)
    (by rw [map_zero]; exact isVanishingOn_zero _ _)
    (by
      rw [sub_zero]
      exact hφ.mono fun x hx => hx.2.resolve_left fun h =>
        disjoint_left.1 hV hx.1.1.1 h.1.1)
  rw [sub_zero] at hc0
  set N' : Set W := U₁ ∪ (U₂ ∪ Rᶜ)
  have hSN' : S ⊆ N' := fun x hx => by
    by_cases hxR : x ∈ R
    · exact (hS hx).elim (fun h => .inr (.inl (hD₂ x h hxR))) fun h => .inl (hC₁ x h hxR)
    · exact .inr (.inr hxR)
  have hN' : IsOpen N' := hU₁.union (hU₂.union hR.isOpen_compl)
  have hcoc : IsRelCocycleOn univ N' c := isRelCocycleOn_univ_iff.2 hc
  obtain ⟨v, hdv, hv0, hvN', hvz⟩ := exists_extension_cup hSc hN' hSN'
    (n := b + l + 1) (by omega) hke hu hcoc
  refine ⟨c, v, ⟨N', hN', hSN', hcoc,
      ⟨hv0.mono fun x hx => hx.2, by rw [hdv]; exact isVanishingOn_zero _ _⟩,
      killsRelCycles_of_isVanishingOn hvN'⟩, fun z hz => ?_,
    ⟨U₂ ∪ Rᶜ, hU₂.union hR.isOpen_compl, union_subset
      (fun x hx => (em (x ∈ R)).imp (hD₂ x hx) id) subset_union_right, hc0⟩, ?_⟩
  · refine linearCombination_cup_eq_of_exact_part hke hSc hC hR hN hRN hCS hU₁
      (fun x hx => ⟨hx.1.2, hx.2⟩) hU₂ (fun x hx => ⟨hx.1.2, hx.2⟩)
      (fun x hx hxR => (hS hx).elim (fun h => .inr (hD₂ x h hxR)) fun h => .inl (hC₁ x h hxR))
      hu hDv hDu hDk hdφ hφ hdv ?_
      (hvz U₂ (subset_union_left.trans subset_union_right) (hc0.mono subset_union_left))
      (hvz Rᶜ (subset_union_right.trans subset_union_right) (hc0.mono subset_union_right)) hv0 hz
    have h₁ := (hvN'.mono (T := U₁) subset_union_left).add
      (hcφ.cochainCupAux_right (LinearMap.mul ℂ ℂ) (b + 1) (b + l + 1) u)
    rwa [map_sub, sub_add_sub_cancel] at h₁
  · intro Z _ f hf z hz
    rw [← sub_eq_zero, ← linearCombination_sub_cochain]
    refine linearCombination_eq_zero_of_cover {f ⁻¹' U₁, f ⁻¹' Rᶜ} ?_ (fun p => ?_) ?_ ?_ hz
    · rintro V (rfl | rfl)
      exacts [hU₁.preimage f.continuous, hR.isOpen_compl.preimage f.continuous]
    · by_cases hp : f p ∈ R
      exacts [⟨_, .inl rfl, hC₁ _ (hf p) hp⟩, ⟨_, .inr rfl, hp⟩]
    · rw [map_sub, ← singularCochainTransport_singularCoboundary,
        ← singularCochainTransport_singularCoboundary, hdφ, map_zero, sub_zero]
      exact isVanishingOn_univ_iff.1 <|
        (isVanishingOn_transport f hc).mono fun p _ => hSN' (hCS (hf p))
    · rintro V (rfl | rfl)
      · exact map_sub (singularCochainTransport ℂ f l) c φ ▸ isVanishingOn_transport f hcφ
      · exact (isVanishingOn_transport f (hc0.mono subset_union_right)).sub
          (isVanishingOn_transport f hφ)

end StableMappingClass.Recon
