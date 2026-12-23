/-
A class exact on a cover which is injective off a small set is exact near the set covered.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GermDimension
import Canon.Lemmas.StableMappingClass.Recon.Detection.PointGerm

/-!
# Descent of exactness along a cover

Let `f` map a compact space onto a compact set `S` and be injective over `S` off a closed set
`S₁` near which, and near whose preimage, the cocycles of the two degrees concerned are exact.
Off `S₁` the pull-back is bijective on germs, so a cocycle exact above is exact near `S`: this
is the Mayer–Vietoris argument for a compact neighbourhood of `S₁` and a compact set off it.

## Main definitions

* `StableMappingClass.Recon.GermTarget.ofMap`: the target of a map.

## Main results

* `StableMappingClass.Recon.exists_killsRelCycles_of_primitive_germ`: the descent for a germ with
  compatible primitives.
* `StableMappingClass.Recon.exists_killsRelCycles_of_pullback_germ`: the descent for germs
  exact near the small set.
-/

open AlgebraicTopology Set Topology
open StableMappingClass.Moduli

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X] {P : Type v} [TopologicalSpace P]

namespace GermTarget

/-- A space over `X`, supported everywhere, with all its cochains. -/
abbrev ofMap (f : C(P, X)) : GermTarget.{u, v} X where
  carrier := P
  proj := f
  supp := univ
  isClosed_supp := isClosed_univ
  avg _ := LinearMap.id
  avg_avg _ _ := rfl
  avg_coboundary _ _ := rfl
  avg_vanishing h := h
  avg_vanishing_supp h := h

variable [T2Space X] [CompactSpace P]

/-- Neighbourhoods of a fibre contain the preimages of neighbourhoods. -/
theorem exists_nhd_preimage_subset (f : C(P, X)) {K : Set X} {U : Set P} (hU : IsOpen U)
    (h : f ⁻¹' K ⊆ U) : ∃ N, IsOpen N ∧ K ⊆ N ∧ f ⁻¹' N ⊆ U :=
  ⟨(f '' Uᶜ)ᶜ, ((hU.isClosed_compl.isCompact).image f.continuous).isClosed.isOpen_compl,
    fun _ hx ⟨p, hp, hpx⟩ => hp (h (hpx.symm ▸ hx : f p ∈ K)),
    fun p hp => by_contra fun hpU => hp ⟨p, hpU, rfl⟩⟩

/-- Over a point with one preimage the target of a map is pure for the unit. -/
theorem isPureAt_ofMap (f : C(P, X)) {p : P} (hfib : ∀ q, f q = f p → q = p)
    (hP : IsAcyclicAt p) : (ofMap f).IsPureAt (fun _ => (1 : ℂ) : singularCochain P ℂ 0) (f p) := by
  have hnhd : ∀ U : Set P, IsOpen U → p ∈ U → ∃ N, IsOpen N ∧ f p ∈ N ∧ f ⁻¹' N ⊆ U := by
    intro U hU hpU
    obtain ⟨N, hN, hpN, hNU⟩ := exists_nhd_preimage_subset f (K := {f p}) hU
      fun q hq => by rwa [hfib q hq]
    exact ⟨N, hN, hpN rfl, hNU⟩
  refine ⟨fun N hN hxN k hk w hw => ?_, fun N hN hxN w hw => ?_, fun N hN hxN h => ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    obtain ⟨U, hU, hpU, -, hkill⟩ := hP.exists_null (f ⁻¹' N) (hN.preimage f.continuous) hxN i w
      hw.2
    obtain ⟨N', hN', hxN', hsub⟩ := hnhd U hU hpU
    exact ⟨N' ∩ N, hN'.inter hN, ⟨hxN', hxN⟩, inter_subset_right,
      hkill.mono fun q hq => hsub hq.1⟩
  · obtain ⟨U, r, hU, hpU, -, hr⟩ := hP.exists_const (f ⁻¹' N) (hN.preimage f.continuous) hxN w
      hw.2
    obtain ⟨N', hN', hxN', hsub⟩ := hnhd U hU hpU
    refine ⟨N' ∩ N, r, hN'.inter hN, ⟨hxN', hxN⟩, inter_subset_right,
      killsRelCycles_of_isVanishingOn ?_⟩
    have e : r • (fun _ => (1 : ℂ) : singularCochain P ℂ 0) = fun _ => r :=
      funext fun _ => mul_one r
    rw [e]
    exact hr.mono fun q hq => hsub hq.1
  · have := h.isVanishingOn_zero (SingularSimplex.vertexAt p) fun t => by
      rw [toMap_vertexAt_apply]; exact hxN
    exact one_ne_zero this

end GermTarget

/-- The image of a primitive differs from one of the image by a cocycle. -/
theorem GermMap.isCocycle_sub_of_primitive {D : GermTarget.{u, v} X} {s : ℕ} {V : Set X}
    (Φ : GermMap D s V) {i : ℕ} {N M : Set X} (hN : N ⊆ M) (hM : M ⊆ V)
    {u : singularCochain X ℂ (i + 1)} {β : singularCochain X ℂ i}
    (hβ : IsVanishingOn (u - singularCoboundary ℂ X ℂ i β) N)
    {γ : singularCochain D.carrier ℂ (s + i)} (hγa : D.avg (s + i) γ = γ)
    (hγS : IsVanishingOn γ (D.proj ⁻¹' M \ D.supp))
    (hγ : IsVanishingOn (Φ.toFun (i + 1) u - singularCoboundary ℂ D.carrier ℂ (s + i) γ)
      (D.proj ⁻¹' M)) :
    D.IsCocycle N (Φ.toFun i β - γ) := by
  refine ⟨by rw [map_sub, Φ.avg_apply, hγa],
    ((Φ.vanishing_supp i β).mono (sdiff_subset_sdiff_left (preimage_mono (hN.trans hM)))).sub
      (hγS.mono (sdiff_subset_sdiff_left (preimage_mono hN))), ?_⟩
  have h := ((hγ.mono (preimage_mono hN)).sub (Φ.vanishing (hN.trans hM) hβ)).sub
    ((Φ.coboundary i β).mono (preimage_mono (hN.trans hM)))
  rw [map_sub]
  rw [map_sub] at h
  intro σ hσ
  have h' := h σ hσ
  simp only [Pi.sub_apply] at h' ⊢
  linear_combination h'

variable [T2Space X] [CompactSpace P]

/-- **Descent for germs with a primitive.**  A cocycle `c` near `S` whose pull-back along a map
onto `S`, injective over `S` off `S₁`, has a primitive is exact near `S` when near `S ∩ S₁` it has
a primitive whose pull-back agrees with that one up to a null cochain. -/
theorem exists_killsRelCycles_of_primitive_germ (f : C(P, X)) {S S₁ : Set X}
    (hS : IsCompact S) (hS₁ : IsClosed S₁) (hcov : S \ S₁ ⊆ range f)
    (hinj : ∀ p q : P, f p ∈ S \ S₁ → f q = f p → q = p) (hX : ∀ x ∈ S, IsAcyclicAt x)
    (hP : ∀ p : P, IsAcyclicAt p) {i : ℕ} {N₀ : Set X}
    (hN₀ : IsOpen N₀) (hSN₀ : S ⊆ N₀) (hfN₀ : ∀ p, f p ∈ N₀) {c : singularCochain X ℂ (i + 1)}
    (hc : IsRelCocycleOn univ N₀ c) {N₁ : Set X} (hN₁ : IsOpen N₁) (hSN₁ : S ∩ S₁ ⊆ N₁)
    {β₁ : singularCochain X ℂ i} (hβ₁ : IsVanishingOn (c - singularCoboundary ℂ X ℂ i β₁) N₁)
    {γ₀ : singularCochain P ℂ i}
    (hγ₀ : IsVanishingOn (singularCochainTransport ℂ f (i + 1) c -
      singularCoboundary ℂ P ℂ i γ₀) univ)
    (hγ₁ : KillsRelCycles univ (f ⁻¹' N₁) (singularCochainTransport ℂ f i β₁ - γ₀)) :
    ∃ N, IsOpen N ∧ S ⊆ N ∧ KillsRelCycles univ N c := by
  set D := GermTarget.ofMap f
  let τ : singularCochain D.carrier ℂ 0 := fun _ => 1
  have hτ : IsRelCocycleOn univ univ τ := isRelCocycleOn_univ_iff.2 fun σ _ => by
    rw [singularCoboundary_apply, Fin.sum_univ_two]
    simp [τ]
  let Φ : GermMap D 0 univ :=
    GermMap.cupPull D (V := univ) Even.zero τ hτ fun _ _ => rfl
  have hU₀ : f ⁻¹' N₀ = univ := eq_univ_of_forall hfN₀
  have hbij : ∀ j K, IsCompact K → K ⊆ S \ S₁ →
      Φ.IsInjectiveAt K j ∧ Φ.IsSurjectiveAt K j := fun j =>
    Φ.isBijectiveAt_of_forall_singleton (T := S \ S₁) (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
      (j := j) fun x hx k _ => by
        obtain ⟨p, rfl⟩ := hcov hx
        exact GermMap.cupPull_isBijectiveAt_singleton Even.zero hτ (fun _ _ => rfl) (hX _ hx.1)
          (GermTarget.isPureAt_ofMap f (fun q hq => hinj p q hx hq) (hP p)) k
  let γ : singularCochain D.carrier ℂ (0 + i) :=
    cochainCupAux (LinearMap.mul ℂ ℂ) 0 i (0 + i) τ γ₀
  have hγa : D.avg (0 + i) γ = γ := rfl
  have hγS : IsVanishingOn γ (D.proj ⁻¹' univ \ D.supp) := isVanishingOn_sdiff_univ γ _
  have hγ : IsVanishingOn (Φ.toFun (i + 1) c - singularCoboundary ℂ D.carrier ℂ (0 + i) γ)
      (D.proj ⁻¹' univ) := by
    have h := (hγ₀.cochainCupAux_right (LinearMap.mul ℂ ℂ) 0 (0 + (i + 1)) τ).add
      (isVanishingOn_coboundary_cup Even.zero hτ.2 γ₀)
    rw [map_sub, sub_add_sub_cancel] at h
    exact h
  have hnull' : KillsRelCycles univ univ (Φ.toFun (i + 1) c) :=
    killsRelCycles_of_primitive (T := Φ.toFun (i + 1) c) (isVanishingOn_sdiff_univ γ _) hγ
  -- near the small set
  have hn₁ : D.IsNull N₁ (Φ.toFun i β₁ - γ) := by
    have h := killsRelCycles_cup_right Even.zero isClosed_univ (hτ.mono (subset_univ _))
      hγ₁
    rw [map_sub] at h
    exact h
  have hco₁ := Φ.isCocycle_sub_of_primitive (subset_univ N₁) Subset.rfl hβ₁ hγa hγS hγ
  -- a compact neighbourhood of the small set in `S` and a compact set off it
  obtain ⟨O₁, O₂, hO₁, hO₂, hSO₁, hSO₂, hO⟩ := SeparatedNhds.of_isCompact_isCompact
    (hS.inter_right hS₁) (hS.diff hN₁)
    (disjoint_left.2 fun x hx hx' => hx'.2 (hSN₁ hx))
  have hA : IsCompact (S \ O₁) := hS.diff hO₁
  have hB : IsCompact (S \ O₂) := hS.diff hO₂
  have hAT : S \ O₁ ⊆ S \ S₁ := fun x hx => ⟨hx.1, fun h => hx.2 (hSO₁ ⟨hx.1, h⟩)⟩
  -- off the small set
  obtain ⟨N₂, hN₂, hAN₂, hN₂₀, hk₂⟩ := (hbij (i + 1) _ hA hAT).1 N₀ hN₀
    (sdiff_subset.trans hSN₀) (subset_univ _) c hc
    (show D.IsNull N₀ _ by rw [GermTarget.IsNull, hU₀]; exact hnull')
  obtain ⟨β₂, -, hβ₂⟩ := hk₂.exists_primitive
  obtain ⟨N₃, e, hN₃, hAN₃, hN₃N₂, he, hn₂⟩ := (hbij i _ hA hAT).2 N₂ hN₂ hAN₂ (subset_univ _) _
    (Φ.isCocycle_sub_of_primitive (subset_univ N₂) Subset.rfl hβ₂ hγa hγS hγ)
  have hβ₂' : IsVanishingOn (c - singularCoboundary ℂ X ℂ i (β₂ - e)) N₃ := by
    rw [map_sub]
    have := (hβ₂.mono hN₃N₂).add he.2
    rwa [sub_add] at this
  have hn₂' : D.IsNull N₃ (Φ.toFun i (β₂ - e) - γ) := by rwa [map_sub, sub_right_comm]
  -- the difference
  have hcoc : IsRelCocycleOn univ (N₃ ∩ N₁) (β₂ - e - β₁) := by
    refine isRelCocycleOn_univ_iff.2 ?_
    have := (hβ₁.mono (T := N₃ ∩ N₁) inter_subset_right).sub
      (hβ₂'.mono (T := N₃ ∩ N₁) inter_subset_left)
    rw [sub_sub_sub_cancel_left, ← map_sub] at this
    exact this
  have hdiff : D.IsNull (N₃ ∩ N₁) (Φ.toFun i (β₂ - e - β₁)) := by
    rw [map_sub, ← sub_sub_sub_cancel_right _ _ γ]
    exact killsRelCycles_sub (hn₂'.mono inter_subset_left) (hn₁.mono inter_subset_right)
  have hBN : S \ O₂ ⊆ N₁ := fun x hx => by_contra fun h => hx.2 (hSO₂ ⟨hx.1, h⟩)
  obtain ⟨M, hM, hABM, -, hkill⟩ := (hbij i _ (hA.inter hB) (inter_subset_left.trans hAT)).1 _
    (hN₃.inter hN₁) (inter_subset_inter hAN₃ hBN) (subset_univ _) _ hcoc hdiff
  obtain ⟨W₁, W₂, hW₁, hW₂, hAW, hBW, hW₁N, hW₂N, hW⟩ :=
    exists_shrink hA hB hN₃ hAN₃ hN₁ hBN hM hABM
  refine ⟨W₁ ∪ (W₂ ∩ N₀), hW₁.union (hW₂.inter hN₀), fun x hx => ?_,
    KillsRelCycles.union_of_primitives isClosed_univ hW₁ (hW₂.inter hN₀)
      (hc.mono (union_subset (hW₁N.trans (hN₃N₂.trans hN₂₀)) inter_subset_right))
      (isVanishingOn_sdiff_univ (β₂ - e) W₁) (hβ₂'.mono hW₁N) (isVanishingOn_sdiff_univ β₁ _)
      (hβ₁.mono (inter_subset_left.trans hW₂N))
      (hkill.mono ((inter_subset_inter_right _ inter_subset_left).trans hW))⟩
  by_cases h : x ∈ O₁
  · exact Or.inr ⟨hBW ⟨hx, disjoint_left.1 hO h⟩, hSN₀ hx⟩
  · exact Or.inl (hAW ⟨hx, h⟩)

/-- **Descent for germs.**  A cocycle near `S` which is exact near the small set `S ∩ S₁` and
whose pull-back along a map onto `S`, injective over `S` off `S₁`, is exact is exact near `S` when
the germs above the small set vanish in the degree below. -/
theorem exists_killsRelCycles_of_pullback_germ (f : C(P, X)) {S S₁ : Set X}
    (hS : IsCompact S) (hS₁ : IsClosed S₁) (hcov : S \ S₁ ⊆ range f)
    (hinj : ∀ p q : P, f p ∈ S \ S₁ → f q = f p → q = p) (hX : ∀ x ∈ S, IsAcyclicAt x)
    (hP : ∀ p : P, IsAcyclicAt p) {i : ℕ} (h₁' : IsExactNear (f ⁻¹' (S ∩ S₁)) i) {N₀ : Set X}
    (hN₀ : IsOpen N₀) (hSN₀ : S ⊆ N₀) (hfN₀ : ∀ p, f p ∈ N₀) {c : singularCochain X ℂ (i + 1)}
    (hc : IsRelCocycleOn univ N₀ c) {N₁ : Set X} (hN₁ : IsOpen N₁) (hSN₁ : S ∩ S₁ ⊆ N₁)
    (hk₁ : KillsRelCycles univ N₁ c)
    (hfc : KillsRelCycles univ univ (singularCochainTransport ℂ f (i + 1) c)) :
    ∃ N, IsOpen N ∧ S ⊆ N ∧ KillsRelCycles univ N c := by
  obtain ⟨β₁, -, hβ₁⟩ := hk₁.exists_primitive
  obtain ⟨γ₀, -, hγ₀⟩ := hfc.exists_primitive
  have hco : IsRelCocycleOn univ (f ⁻¹' N₁) (singularCochainTransport ℂ f i β₁ - γ₀) := by
    refine isRelCocycleOn_univ_iff.2 ?_
    rw [map_sub, ← singularCochainTransport_singularCoboundary]
    have h := (hγ₀.mono (subset_univ (f ⁻¹' N₁))).sub (isVanishingOn_transport f hβ₁)
    rw [map_sub, sub_sub_sub_cancel_left] at h
    exact h
  obtain ⟨U, hU, hSU, -, hkU⟩ := h₁' (f ⁻¹' N₁) (hN₁.preimage f.continuous) (preimage_mono hSN₁)
    _ hco
  obtain ⟨N, hN, hSN, hNU⟩ := GermTarget.exists_nhd_preimage_subset f hU hSU
  exact exists_killsRelCycles_of_primitive_germ f hS hS₁ hcov hinj hX hP hN₀ hSN₀ hfN₀ hc
    (hN₁.inter hN) (subset_inter hSN₁ hSN) (hβ₁.mono inter_subset_left) hγ₀
    (hkU.mono fun p hp => hNU hp.2)

end StableMappingClass.Recon
