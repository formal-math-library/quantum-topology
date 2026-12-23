/-
Complexes with levels over other rings.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MatrixHomology

/-!
# Complexes with levels over other rings

A map of rings turns a complex over the first one into a complex over the second one.  Close
complexes stay close, except for their actions: these commute with the maps on the homology only.

## Main definitions

* `MonopoleFloer.LevelComplex.mapEntries φ F`: the linear map whose entries are the images of those
  of `F`.
* `MonopoleFloer.LevelComplex.map φ K`: the complex with these maps.

## Main result

* `MonopoleFloer.LevelComplex.IsClose.map`: close complexes stay close.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {G G' G'' : Type*}

/-- The linear map whose entries are the images of those of `F`. -/
def mapEntries : ((G →₀ R) →ₗ[R] (G' →₀ R)) →+ ((G →₀ R') →ₗ[R'] (G' →₀ R')) where
  toFun F := linearCombination R' fun x => (F (single x 1)).mapRange φ φ.map_zero
  map_zero' := lhom_ext' fun x => LinearMap.ext_ring <| by simp
  map_add' F F' := lhom_ext' fun x => LinearMap.ext_ring <| by
    simp [mapRange_add (map_add φ)]

theorem mapEntries_single (F : (G →₀ R) →ₗ[R] (G' →₀ R)) (x : G) :
    mapEntries φ F (single x 1) = (F (single x 1)).mapRange φ φ.map_zero := by
  simp [mapEntries]

theorem mapEntries_mapRange (F : (G →₀ R) →ₗ[R] (G' →₀ R)) (v : G →₀ R) :
    mapEntries φ F (v.mapRange φ φ.map_zero) = (F v).mapRange φ φ.map_zero := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [mapRange_add (map_add φ), map_add, hv, hw, map_add, mapRange_add (map_add φ)]
  | single x r =>
    have h1 : single x r = r • single x 1 := by simp
    have h2 : (single x (φ r) : G →₀ R') = φ r • single x 1 := by simp
    rw [mapRange_single, h2, map_smul, mapEntries_single, h1, map_smul]
    ext y
    simp

theorem mapEntries_comp (F : (G →₀ R) →ₗ[R] (G' →₀ R)) (F' : (G' →₀ R) →ₗ[R] (G'' →₀ R)) :
    mapEntries φ (F' ∘ₗ F) = mapEntries φ F' ∘ₗ mapEntries φ F :=
  lhom_ext' fun x => LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, lsingle_apply, mapEntries_single, mapEntries_mapRange]

theorem mapEntries_sub (F F' : (G →₀ R) →ₗ[R] (G' →₀ R)) :
    mapEntries φ (F - F') = mapEntries φ F - mapEntries φ F' :=
  lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => by simp [mapEntries_single]

theorem mapEntries_id : mapEntries φ (.id : (G →₀ R) →ₗ[R] (G →₀ R)) = .id :=
  lhom_ext' fun x => LinearMap.ext_ring <| by simp [mapEntries_single]

variable {φ} in
/-- Maps which agree on the chains of some generators. -/
theorem mapEntries_congr {F F' : (G →₀ R) →ₗ[R] (G' →₀ R)} {s : Set G}
    (h : ∀ x ∈ supported R R s, F x = F' x) {x} (hx : x ∈ supported R' R' s) :
    mapEntries φ F x = mapEntries φ F' x := by
  rw [supported_eq_span_single] at hx
  refine LinearMap.eqOn_span ?_ hx
  rintro _ ⟨y, hy, rfl⟩
  change mapEntries φ F (single y 1) = mapEntries φ F' (single y 1)
  rw [mapEntries_single, mapEntries_single, h _ (single_mem_supported R 1 hy)]

variable {φ} in
/-- The images of the chains of some generators. -/
theorem mapEntries_mem {F : (G →₀ R) →ₗ[R] (G' →₀ R)} {s : Set G} {t : Set G'}
    (h : ∀ x ∈ supported R R s, F x ∈ supported R R t) {x} (hx : x ∈ supported R' R' s) :
    mapEntries φ F x ∈ supported R' R' t := by
  suffices supported R' R' s ≤ (supported R' R' t).comap (mapEntries φ F) from this hx
  rw [supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩ z hz
  rw [Finset.mem_coe, mapEntries_single] at hz
  exact h _ (single_mem_supported R 1 hy) (support_mapRange hz)

variable {N : ℕ} {K K' : LevelComplex N R}

/-- The complex over another ring. -/
def map (K : LevelComplex N R) : LevelComplex N R' where
  Generator := K.Generator
  degree := K.degree
  level := K.level
  differential := mapEntries φ K.differential
  action := mapEntries φ K.action
  differential_mem x := by
    rw [mapEntries_single]
    exact fun y hy => K.differential_mem x (support_mapRange hy)
  action_mem x := by
    rw [mapEntries_single]
    exact fun y hy => K.action_mem x (support_mapRange hy)
  differential_differential x := by
    have h : K.differential ∘ₗ K.differential = 0 := LinearMap.ext K.differential_differential
    rw [← LinearMap.comp_apply, ← mapEntries_comp, h, map_zero, LinearMap.zero_apply]
  action_differential x := by
    have h : K.action ∘ₗ K.differential = K.differential ∘ₗ K.action :=
      LinearMap.ext K.action_differential
    rw [← LinearMap.comp_apply, ← mapEntries_comp, h, mapEntries_comp, LinearMap.comp_apply]

variable {φ} {S : Set ℤ} {c η : ℝ}

private theorem IsChainMap.map {F : (K.Generator →₀ R) →ₗ[R] (K'.Generator →₀ R)}
    (hF : IsChainMap K K' S c η F) :
    IsChainMap (K.map φ).withoutAction (K'.map φ).withoutAction S c η (mapEntries φ F) where
  mem_chains hk _ hx := mapEntries_mem (fun _ => hF.mem_chains hk) hx
  map_differential hk hk' x hx := by
    have h := mapEntries_congr (φ := φ) (F := F ∘ₗ K.differential) (F' := K'.differential ∘ₗ F)
      (fun _ => hF.map_differential hk hk') hx
    rwa [mapEntries_comp, mapEntries_comp] at h
  map_action _ _ _ _ _ := ⟨0, zero_mem _, by
    change mapEntries φ F 0 - 0 = mapEntries φ K'.differential 0
    rw [map_zero, map_zero, sub_zero]⟩
  mem_chainsBelow hk _ ha _ hx := mapEntries_mem (fun _ => hF.mem_chainsBelow hk ha) hx

private theorem IsHomotopy.map {T H : (K.Generator →₀ R) →ₗ[R] (K.Generator →₀ R)}
    (hH : IsHomotopy K S c η T H) :
    IsHomotopy (K.map φ).withoutAction S c η (mapEntries φ T) (mapEntries φ H) where
  mem_chains hk hk' _ hx := mapEntries_mem (fun _ => hH.mem_chains hk hk') hx
  sub_eq hk hk' hk'' x hx := by
    have h := mapEntries_congr (φ := φ) (F := T - .id)
      (F' := K.differential ∘ₗ H + H ∘ₗ K.differential) (fun _ => hH.sub_eq hk hk' hk'') hx
    rwa [mapEntries_sub, mapEntries_id, map_add, mapEntries_comp, mapEntries_comp] at h
  mem_chainsBelow hk hk' _ ha _ hx := mapEntries_mem (fun _ => hH.mem_chainsBelow hk hk' ha) hx

/-- **Close complexes** stay close over other rings, without their actions. -/
theorem IsClose.map (h : IsClose S c η K K') :
    IsClose S c η (K.map φ).withoutAction (K'.map φ).withoutAction := by
  obtain ⟨F, F', H, H', hF, hF', hH, hH'⟩ := h
  exact ⟨_, _, _, _, hF.map, hF'.map, mapEntries_comp φ F F' ▸ hH.map,
    mapEntries_comp φ F' F ▸ hH'.map⟩

end MonopoleFloer.LevelComplex
