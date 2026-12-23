/-
Cocycles near compact sets and maps between them.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Relative
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.UniverseTransfer

/-!
# Cocycles near compact sets

A target of germs over a space `X` is a space `Y` over `X` with a closed set, the support, and a
projection of its cochains, for instance the average over a finite group acting over `X`.  A
cochain of `X` goes to such a target by a map which commutes with the coboundary over an open set
and lands in the projected cochains vanishing off the support, for instance a pull-back or the
product with a fixed class supported on a closed set.

## Main definitions

* `StableMappingClass.Recon.GermTarget X`: the targets, with their cocycles and null cocycles on
  open sets.
* `StableMappingClass.Recon.GermMap D s V`: the maps, of degree `s`, over an open set `V`.

## Main results

* `StableMappingClass.Recon.exists_shrink`: separation of neighbourhoods of two compact sets.
* `StableMappingClass.Recon.exists_glue`: cocycles agreeing up to coboundaries glue.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X]

/-- A space over `X` with a support and a projection of its cochains. -/
structure GermTarget (X : Type u) [TopologicalSpace X] where
  /-- The space. -/
  carrier : Type v
  [topologicalSpace : TopologicalSpace carrier]
  /-- The map to `X`. -/
  proj : C(carrier, X)
  /-- The support. -/
  supp : Set carrier
  /-- The support is closed. -/
  isClosed_supp : IsClosed supp
  /-- The projection of the cochains. -/
  avg : ∀ j, singularCochain carrier ℂ j →ₗ[ℂ] singularCochain carrier ℂ j
  /-- It is a projection. -/
  avg_avg : ∀ j w, avg j (avg j w) = avg j w
  /-- It commutes with the coboundary. -/
  avg_coboundary : ∀ j w,
    avg (j + 1) (singularCoboundary ℂ carrier ℂ j w) = singularCoboundary ℂ carrier ℂ j (avg j w)
  /-- It is local over `X`. -/
  avg_vanishing : ∀ {j : ℕ} {w : singularCochain carrier ℂ j} {N : Set X},
    IsVanishingOn w (proj ⁻¹' N) → IsVanishingOn (avg j w) (proj ⁻¹' N)
  /-- It keeps the cochains vanishing off the support. -/
  avg_vanishing_supp : ∀ {j : ℕ} {w : singularCochain carrier ℂ j} {N : Set X},
    IsVanishingOn w (proj ⁻¹' N \ supp) → IsVanishingOn (avg j w) (proj ⁻¹' N \ supp)

@[reducible] instance (D : GermTarget.{u, v} X) : TopologicalSpace D.carrier :=
  D.topologicalSpace

namespace GermTarget

variable (D : GermTarget.{u, v} X) {N N' : Set X} {m : ℕ}

/-- A projected cocycle over `N` vanishing off the support. -/
def IsCocycle (N : Set X) (w : singularCochain D.carrier ℂ m) : Prop :=
  D.avg m w = w ∧ IsRelCocycleOn D.supp (D.proj ⁻¹' N) w

/-- A cochain which is null over `N`. -/
def IsNull (N : Set X) (w : singularCochain D.carrier ℂ m) : Prop :=
  KillsRelCycles D.supp (D.proj ⁻¹' N) w

variable {D}

/-- A null cochain is null on smaller sets. -/
theorem IsNull.mono {w : singularCochain D.carrier ℂ m} (h : D.IsNull N w) (hN : N' ⊆ N) :
    D.IsNull N' w :=
  KillsRelCycles.mono h (preimage_mono hN)

/-- A cocycle is one on smaller sets. -/
theorem IsCocycle.mono {w : singularCochain D.carrier ℂ m} (h : D.IsCocycle N w) (hN : N' ⊆ N) :
    D.IsCocycle N' w :=
  ⟨h.1, h.2.mono (preimage_mono hN)⟩

/-- A projected null cochain of positive degree has a projected primitive. -/
theorem IsNull.exists_primitive {w : singularCochain D.carrier ℂ (m + 1)} (h : D.IsNull N w)
    (hw : D.avg (m + 1) w = w) :
    ∃ β : singularCochain D.carrier ℂ m, D.avg m β = β ∧
      IsVanishingOn β (D.proj ⁻¹' N \ D.supp) ∧
      IsVanishingOn (w - singularCoboundary ℂ D.carrier ℂ m β) (D.proj ⁻¹' N) := by
  obtain ⟨β, hβ, hd⟩ := KillsRelCycles.exists_primitive h
  refine ⟨D.avg m β, D.avg_avg m β, D.avg_vanishing_supp hβ, ?_⟩
  have := D.avg_vanishing hd
  rwa [map_sub, hw, D.avg_coboundary] at this

variable (D)

/-- Primitives on two open sets of a cocycle of their union differ by a cocycle. -/
theorem isCocycle_sub_primitive {w : singularCochain D.carrier ℂ (m + 1)} {β β' : singularCochain
    D.carrier ℂ m} (hβa : D.avg m β = β) (hβS : IsVanishingOn β (D.proj ⁻¹' N \ D.supp))
    (hβ : IsVanishingOn (w - singularCoboundary ℂ D.carrier ℂ m β) (D.proj ⁻¹' N))
    (hβ'a : D.avg m β' = β') (hβ'S : IsVanishingOn β' (D.proj ⁻¹' N' \ D.supp))
    (hβ' : IsVanishingOn (w - singularCoboundary ℂ D.carrier ℂ m β') (D.proj ⁻¹' N')) :
    D.IsCocycle (N ∩ N') (β - β') := by
  refine ⟨by rw [map_sub, hβa, hβ'a],
    (hβS.mono fun y hy => ⟨hy.1.1, hy.2⟩).sub (hβ'S.mono fun y hy => ⟨hy.1.2, hy.2⟩), ?_⟩
  rw [map_sub]
  have := (hβ'.mono (T := D.proj ⁻¹' (N ∩ N')) fun y hy => hy.2).sub
    (hβ.mono (T := D.proj ⁻¹' (N ∩ N')) fun y hy => hy.1)
  rwa [sub_sub_sub_cancel_left] at this

end GermTarget

/-- A map of degree `s` from the cochains of `X` to those of a target, over `V`. -/
structure GermMap (D : GermTarget.{u, v} X) (s : ℕ) (V : Set X) where
  /-- The map. -/
  toFun : ∀ j, singularCochain X ℂ j →ₗ[ℂ] singularCochain D.carrier ℂ (s + j)
  /-- Its values are projected. -/
  avg_apply : ∀ j w, D.avg (s + j) (toFun j w) = toFun j w
  /-- It is local. -/
  vanishing : ∀ {j : ℕ} {w : singularCochain X ℂ j} {N : Set X}, N ⊆ V →
    IsVanishingOn w N → IsVanishingOn (toFun j w) (D.proj ⁻¹' N)
  /-- Its values vanish off the support. -/
  vanishing_supp : ∀ j w, IsVanishingOn (toFun j w) (D.proj ⁻¹' V \ D.supp)
  /-- It commutes with the coboundary over `V`. -/
  coboundary : ∀ j w, IsVanishingOn (toFun (j + 1) (singularCoboundary ℂ X ℂ j w) -
    singularCoboundary ℂ D.carrier ℂ (s + j) (toFun j w)) (D.proj ⁻¹' V)

/-- The difference of two null cochains is null. -/
theorem killsRelCycles_sub {S W : Set X} {k : ℕ} {T T' : singularCochain X ℂ k}
    (h : KillsRelCycles S W T) (h' : KillsRelCycles S W T') : KillsRelCycles S W (T - T') :=
  fun z hz hdz => by rw [linearCombination_sub_cochain, h z hz hdz, h' z hz hdz, sub_zero]

/-- A cochain with a primitive vanishing off `S` kills the relative cycles. -/
theorem killsRelCycles_of_primitive {S W : Set X} {k : ℕ} {T : singularCochain X ℂ (k + 1)}
    {β : singularCochain X ℂ k} (hβ : IsVanishingOn β (W \ S))
    (hd : IsVanishingOn (T - singularCoboundary ℂ X ℂ k β) W) : KillsRelCycles S W T := by
  intro z hz hdz
  have := IsVanishingOn.linearCombination_eq_zero hd hz
  rwa [linearCombination_sub_cochain, linearCombination_singularCoboundary_eq (R := ℂ),
    IsVanishingOn.linearCombination_eq_zero hβ hdz, sub_zero] at this

/-- In the absolute case there is nothing off the support. -/
theorem isVanishingOn_sdiff_univ {k : ℕ} (T : singularCochain X ℂ k) (W : Set X) :
    IsVanishingOn T (W \ univ) := fun σ hσ => by
  obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin (k + 1))) := inferInstance
  exact absurd (mem_univ _) (hσ t).2

/-- An absolute cocycle. -/
theorem isRelCocycleOn_univ_iff {k : ℕ} {W : Set X} {T : singularCochain X ℂ k} :
    IsRelCocycleOn univ W T ↔ IsVanishingOn (singularCoboundary ℂ X ℂ k T) W :=
  ⟨And.right, fun h => ⟨isVanishingOn_sdiff_univ T W, h⟩⟩

namespace GermMap

variable {D : GermTarget.{u, v} X} {s : ℕ} {V N : Set X} (Φ : GermMap D s V) {j : ℕ}

/-- The image of a cocycle is a cocycle. -/
theorem isCocycle_apply (hN : N ⊆ V) {w : singularCochain X ℂ j}
    (hw : IsRelCocycleOn univ N w) : D.IsCocycle N (Φ.toFun j w) := by
  refine ⟨Φ.avg_apply j w,
    (Φ.vanishing_supp j w).mono (sdiff_subset_sdiff_left (preimage_mono hN)), ?_⟩
  have := (Φ.vanishing hN hw.2).sub ((Φ.coboundary j w).mono (preimage_mono hN))
  rw [sub_sub_cancel] at this
  exact this

/-- The image of a null cochain is null. -/
theorem isNull_apply (hN : N ⊆ V) {w : singularCochain X ℂ j}
    (hw : KillsRelCycles univ N w) : D.IsNull N (Φ.toFun j w) := by
  rcases j with _ | i
  · exact killsRelCycles_of_isVanishingOn (Φ.vanishing hN hw.isVanishingOn_zero)
  obtain ⟨β, -, hβ⟩ := hw.exists_primitive
  refine killsRelCycles_of_primitive (T := Φ.toFun (i + 1) w) (β := Φ.toFun i β)
    ((Φ.vanishing_supp i β).mono (sdiff_subset_sdiff_left (preimage_mono hN))) ?_
  have := (Φ.vanishing hN hβ).add ((Φ.coboundary i β).mono (preimage_mono hN))
  rw [map_sub, sub_add_sub_cancel] at this
  exact this

end GermMap

/-- **Separation.**  Neighbourhoods of two compact sets shrink to neighbourhoods meeting in a
given neighbourhood of their intersection. -/
theorem exists_shrink [T2Space X] {A B N₁ N₂ M : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hN₁ : IsOpen N₁) (hAN : A ⊆ N₁) (hN₂ : IsOpen N₂) (hBN : B ⊆ N₂) (hM : IsOpen M)
    (hAB : A ∩ B ⊆ M) :
    ∃ W₁ W₂ : Set X, IsOpen W₁ ∧ IsOpen W₂ ∧ A ⊆ W₁ ∧ B ⊆ W₂ ∧ W₁ ⊆ N₁ ∧ W₂ ⊆ N₂ ∧
      W₁ ∩ W₂ ⊆ M := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hAU, hBU, hU⟩ := SeparatedNhds.of_isCompact_isCompact
    (hA.diff hM) (hB.diff hM)
    (disjoint_left.2 fun x hxA hxB => hxA.2 (hAB ⟨hxA.1, hxB.1⟩))
  refine ⟨N₁ ∩ (U₁ ∪ M), N₂ ∩ (U₂ ∪ M), hN₁.inter (hU₁.union hM), hN₂.inter (hU₂.union hM),
    fun x hx => ⟨hAN hx, ?_⟩, fun x hx => ⟨hBN hx, ?_⟩, inter_subset_left, inter_subset_left, ?_⟩
  · by_cases h : x ∈ M
    exacts [Or.inr h, Or.inl (hAU ⟨hx, h⟩)]
  · by_cases h : x ∈ M
    exacts [Or.inr h, Or.inl (hBU ⟨hx, h⟩)]
  · rintro x ⟨⟨-, h₁ | h₁⟩, -, h₂ | h₂⟩
    · exact absurd h₂ (disjoint_left.1 hU h₁)
    all_goals assumption

/-- Cocycles agreeing on the intersection glue. -/
theorem exists_glue_of_eq {W W' : Set X} (hW : IsOpen W) (hW' : IsOpen W') {k : ℕ}
    {c c' : singularCochain X ℂ k} (hc : IsVanishingOn (singularCoboundary ℂ X ℂ k c) W)
    (hc' : IsVanishingOn (singularCoboundary ℂ X ℂ k c') W')
    (hcc : IsVanishingOn (c - c') (W ∩ W')) :
    ∃ d : singularCochain X ℂ k, IsVanishingOn (singularCoboundary ℂ X ℂ k d) (W ∪ W') ∧
      IsVanishingOn (d - c) W ∧ IsVanishingOn (d - c') W' := by
  classical
  let e : singularCochain X ℂ k := fun σ =>
    if ∀ t, SingularSimplex.toMap σ t ∈ W then c σ else c' σ
  have he : IsVanishingOn (e - c) W := fun σ hσ => by
    simp only [e, Pi.sub_apply, if_pos hσ, sub_self]
  have he' : IsVanishingOn (e - c') W' := fun σ hσ => by
    simp only [e, Pi.sub_apply]
    split_ifs with hσW
    · exact hcc σ fun t => ⟨hσW t, hσ t⟩
    · exact sub_self _
  have hde : IsVanishingOn (singularCoboundary ℂ X ℂ k e) W := by
    have := (he.singularCoboundary ℂ).add hc
    rwa [map_sub, sub_add_cancel] at this
  have hde' : IsVanishingOn (singularCoboundary ℂ X ℂ k e) W' := by
    have := (he'.singularCoboundary ℂ).add hc'
    rwa [map_sub, sub_add_cancel] at this
  obtain ⟨d, hd, hdW, hdW'⟩ := exists_isVanishingOn_coboundary_union hW hW' e hde hde'
  refine ⟨d, hd, ?_, ?_⟩
  · have := hdW.add he
    rwa [sub_add_sub_cancel] at this
  · have := hdW'.add he'
    rwa [sub_add_sub_cancel] at this

/-- **Gluing.**  Cocycles agreeing up to coboundaries on the intersection glue. -/
theorem exists_glue {W W' : Set X} (hW : IsOpen W) (hW' : IsOpen W') {k : ℕ}
    {c c' : singularCochain X ℂ k} (hc : IsRelCocycleOn univ W c)
    (hc' : IsRelCocycleOn univ W' c') (hcc : KillsRelCycles univ (W ∩ W') (c - c')) :
    ∃ d : singularCochain X ℂ k, IsRelCocycleOn univ (W ∪ W') d ∧
      KillsRelCycles univ W (d - c) ∧ KillsRelCycles univ W' (d - c') := by
  rcases k with _ | i
  · obtain ⟨d, hd, h, h'⟩ := exists_glue_of_eq hW hW' hc.2 hc'.2 hcc.isVanishingOn_zero
    exact ⟨d, isRelCocycleOn_univ_iff.2 hd, killsRelCycles_of_isVanishingOn h,
      killsRelCycles_of_isVanishingOn h'⟩
  obtain ⟨ν, -, hν⟩ := hcc.exists_primitive
  obtain ⟨d, hd, h, h'⟩ := exists_glue_of_eq hW hW' hc.2
    (c' := c' + singularCoboundary ℂ X ℂ i ν)
    (by rw [map_add, singularCoboundary_singularCoboundary, add_zero]; exact hc'.2)
    (by rwa [← sub_sub])
  refine ⟨d, isRelCocycleOn_univ_iff.2 hd, killsRelCycles_of_isVanishingOn h,
    killsRelCycles_of_primitive (β := ν) (isVanishingOn_sdiff_univ ν W') ?_⟩
  rwa [sub_sub]

end StableMappingClass.Recon
