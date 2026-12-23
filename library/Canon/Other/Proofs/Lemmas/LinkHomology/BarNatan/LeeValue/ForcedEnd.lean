import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Cycle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Inverse

/-!
# Maps that force the colouring at an end

A chain map between formal brackets forces the colouring at its source, for colourings of the two
ends, when no other canonical colouring there gives it a value at the colouring of its target; at
its target likewise. Such maps compose and values multiply next to them; between canonical
colourings the vanishing of a value depends on the map up to homotopy and sign only.

## Main definitions

* `Canon.LinkHomology.IsSourceForced`, `Canon.LinkHomology.IsTargetForced`.

## Main results

* `Canon.LinkHomology.IsSourceForced.comp`, `Canon.LinkHomology.IsTargetForced.comp`;
* `Canon.LinkHomology.IsSourceForced.colourPairing_comp`,
  `Canon.LinkHomology.IsTargetForced.colourPairing_comp`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' D'' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hD'' : (ofLinkDiagram D'').IsPlanar}

/-- At the colouring `k'` of the target only `k` gives the map a value. -/
def IsSourceForced (k : PointColouring D) (k' : PointColouring D')
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') : Prop :=
  ∀ (C : (ofLinkDiagram D).Layer 0) (C' : (ofLinkDiagram D').Layer 0) (l : PointColouring D),
    IsCanonicalColour D C.1 l → IsCanonicalColour D' C'.1 k' →
      colourEntry l k' (chainEntry ℤ hD hD' φ 0 C C') ≠ 0 → l = k

/-- From the colouring `k` of the source only `k'` gives the map a value. -/
def IsTargetForced (k : PointColouring D) (k' : PointColouring D')
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') : Prop :=
  ∀ (C : (ofLinkDiagram D).Layer 0) (C' : (ofLinkDiagram D').Layer 0) (l : PointColouring D'),
    IsCanonicalColour D C.1 k → IsCanonicalColour D' C'.1 l →
      colourEntry k l (chainEntry ℤ hD hD' φ 0 C C') ≠ 0 → l = k'

variable {k : PointColouring D} {k' : PointColouring D'} {k'' : PointColouring D''}
  {φ φ' : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
  {ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D'').bracket ℤ hD''}

/-- A composite has a value only through a canonical colouring giving both maps one. -/
theorem exists_canonical_of_comp_ne_zero {r : ℤ} {B : (ofLinkDiagram D).Layer r}
    {B'' : (ofLinkDiagram D'').Layer r} (hk : IsCanonicalColour D B.1 k)
    (hk'' : IsCanonicalColour D'' B''.1 k'')
    (h : colourEntry k k'' (chainEntry ℤ hD hD'' (φ ≫ ψ) r B B'') ≠ 0) :
    ∃ (C : (ofLinkDiagram D').Layer r) (l : PointColouring D'), IsCanonicalColour D' C.1 l ∧
      colourEntry k l (chainEntry ℤ hD hD' φ r B C) ≠ 0 ∧
        colourEntry l k'' (chainEntry ℤ hD' hD'' ψ r C B'') ≠ 0 := by
  classical
  rw [colourEntry_comp_eq_sum_canonical φ ψ hk hk''] at h
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
  exact ⟨C, l, (Finset.mem_filter.1 hl).2, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

/-- Between canonical colourings maps equal up to homotopy and sign vanish together. -/
theorem colourEntry_ne_zero_congr
    (h : Nonempty (Homotopy φ φ') ∨ Nonempty (Homotopy φ (-φ'))) {r : ℤ}
    {B : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r}
    (hk : IsCanonicalColour D B.1 k) (hk' : IsCanonicalColour D' B'.1 k')
    (hne : colourEntry k k' (chainEntry ℤ hD hD' φ' r B B') ≠ 0) :
    colourEntry k k' (chainEntry ℤ hD hD' φ r B B') ≠ 0 := by
  rcases h with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · rwa [IsCanonicalColour.colourEntry_eq_of_homotopy h hk hk']
  · rw [IsCanonicalColour.colourEntry_eq_of_homotopy h hk hk']
    exact fun e => hne (neg_eq_zero.1 ((map_neg _ _).symm.trans e))

/-- The identity forces the colouring at both ends. -/
theorem isSourceForced_id : IsSourceForced k k (𝟙 ((ofLinkDiagram D).bracket ℤ hD)) :=
  fun _ _ _ hl hk hne => by_contra fun h =>
    hne (colourEntry_id_eq_zero hl.toIsColoured hk.toIsColoured h)

/-- The identity forces the colouring at both ends. -/
theorem isTargetForced_id : IsTargetForced k k (𝟙 ((ofLinkDiagram D).bracket ℤ hD)) :=
  fun _ _ _ hk hl hne => by_contra fun h =>
    hne (colourEntry_id_eq_zero hk.toIsColoured hl.toIsColoured (Ne.symm h))

theorem IsSourceForced.comp (hφ : IsSourceForced k k' φ) (hψ : IsSourceForced k' k'' ψ) :
    IsSourceForced k k'' (φ ≫ ψ) := fun C C'' l hl hk'' hne => by
  obtain ⟨C', m, hm, h₁, h₂⟩ := exists_canonical_of_comp_ne_zero hl hk'' hne
  obtain rfl := hψ C' C'' m hm hk'' h₂
  exact hφ C C' l hl hm h₁

theorem IsTargetForced.comp (hφ : IsTargetForced k k' φ) (hψ : IsTargetForced k' k'' ψ) :
    IsTargetForced k k'' (φ ≫ ψ) := fun C C'' l hk hl hne => by
  obtain ⟨C', m, hm, h₁, h₂⟩ := exists_canonical_of_comp_ne_zero hk hl hne
  obtain rfl := hφ C C' m hk hm h₁
  exact hψ C' C'' l hm hl h₂

variable {B : (ofLinkDiagram D).Layer 0} {B' : (ofLinkDiagram D').Layer 0}
  {B'' : (ofLinkDiagram D'').Layer 0}

/-- Values multiply when a map that forces its source follows. -/
theorem IsSourceForced.colourPairing_comp (hψ : IsSourceForced k' k'' ψ)
    (hk : IsCanonicalColour D B.1 k) (hk' : IsCanonicalColour D' B'.1 k')
    (hk'' : IsCanonicalColour D'' B''.1 k'') :
    colourPairing (hk.colourCycle hD) (hk''.colourCycle hD'') (φ ≫ ψ) =
      colourPairing (hk.colourCycle hD) (hk'.colourCycle hD') φ *
        colourPairing (hk'.colourCycle hD') (hk''.colourCycle hD'') ψ :=
  hk.colourPairing_comp hk' hk'' φ ψ fun C l hl _ hne => hψ C B'' l hl hk'' hne

/-- Values multiply when a map that forces its target comes first. -/
theorem IsTargetForced.colourPairing_comp (hφ : IsTargetForced k k' φ)
    (hk : IsCanonicalColour D B.1 k) (hk' : IsCanonicalColour D' B'.1 k')
    (hk'' : IsCanonicalColour D'' B''.1 k'') :
    colourPairing (hk.colourCycle hD) (hk''.colourCycle hD'') (φ ≫ ψ) =
      colourPairing (hk.colourCycle hD) (hk'.colourCycle hD') φ *
        colourPairing (hk'.colourCycle hD') (hk''.colourCycle hD'') ψ :=
  hk.colourPairing_comp hk' hk'' φ ψ fun C l hl hne _ => hφ B C l hk hl hne

end Canon.LinkHomology

end
