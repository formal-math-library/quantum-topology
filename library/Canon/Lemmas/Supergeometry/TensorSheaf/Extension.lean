import Canon.Lemmas.Supergeometry.BumpFunctions
import Canon.Lemmas.Supergeometry.Frames
import Canon.Lemmas.Supergeometry.Summand

/-!
# Extension of sections by zero

Let `a` be a function on a supermanifold that vanishes on an open set `O` which, together with `W`,
covers the supermanifold.  Then `a` times a section on `W ⊓ U` extends by zero to a section on `U`.

## Main definitions

* `Supermanifold.ModuleSheaf.extend`: the extension, a continuous linear map.

## Main results

* `Supermanifold.ModuleSheaf.smul_extend_smul`: for even `a`, the extension is linear over the
  functions on `W ⊓ U` up to a factor `a`.
* `Supermanifold.ModuleSheaf.Bilinear.app_extend`: for even `a`, bilinear maps are compatible with
  the extensions up to a factor `a`.
* `Supermanifold.ModuleSheaf.exists_finset_seminorm_eq_zero`: continuous seminorms are seminorms on
  finitely many members of a cover.
* `Supermanifold.exists_even_bump`: such even functions exist, equal to one near a given point.
-/

open TopologicalSpace
open scoped Topology

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}} {W O : Opens S.space} {a : S.functions ⊤}

namespace ModuleSheaf

variable (V : ModuleSheaf S) (hO : W ⊔ O = ⊤) (ha : S.restrict (le_top : O ≤ ⊤) a = 0)
  (U : Opens S.space)

/-- The multiplication of sections by a function is continuous. -/
theorem continuous_const_smul (b : S.functions U) : Continuous fun x : V.sections U => b • x := by
  let _ : TopologicalSpace (S.functions U) := functionsTopology S U
  exact (V.continuous_smul U).comp (continuous_const.prodMk continuous_id)

include hO in
/-- Sections that agree on `W` and on `O` are equal. -/
theorem ext_sup {x y : V.sections U}
    (h : V.restrict (inf_le_right : W ⊓ U ≤ U) x = V.restrict inf_le_right y)
    (h' : V.restrict (inf_le_right : O ⊓ U ≤ U) x = V.restrict inf_le_right y) : x = y :=
  V.ext_cover inf_le_right inf_le_right (by rw [← inf_sup_right, hO, top_inf_eq]) h h'

include hO ha in
theorem exists_extend (x : V.sections (W ⊓ U)) : ∃ z : V.sections U,
    V.restrict (inf_le_right : W ⊓ U ≤ U) z = S.restrict (le_top : W ⊓ U ≤ ⊤) a • x ∧
      V.restrict (inf_le_right : O ⊓ U ≤ U) z = 0 :=
  V.exists_glue_two inf_le_right inf_le_right (by rw [← inf_sup_right, hO, top_inf_eq]) (by
    rw [V.restrict_smul, S.restrict_restrict, map_zero,
      ← S.restrict_restrict (inf_le_right.trans inf_le_left : W ⊓ U ⊓ (O ⊓ U) ≤ O) le_top, ha,
      map_zero (S.restrict _).toAlgHom, zero_smul])

/-- The product of `a` and a section on `W ⊓ U`, extended by zero to `U`. -/
def extend : V.sections (W ⊓ U) →L[ℝ] V.sections U where
  toFun x := (V.exists_extend hO ha U x).choose
  map_add' x y := by
    have h := (V.exists_extend hO ha U x).choose_spec
    have h' := (V.exists_extend hO ha U y).choose_spec
    have h'' := (V.exists_extend hO ha U (x + y)).choose_spec
    refine V.ext_sup hO U ?_ ?_
    · rw [h''.1, map_add, h.1, h'.1, smul_add]
    · rw [h''.2, map_add, h.2, h'.2, add_zero]
  map_smul' r x := by
    have h := (V.exists_extend hO ha U x).choose_spec
    have h' := (V.exists_extend hO ha U (r • x)).choose_spec
    refine V.ext_sup hO U ?_ ?_
    · rw [h'.1, map_smul, h.1, RingHom.id_apply, smul_comm]
    · rw [h'.2, map_smul, h.2, smul_zero]
  cont := V.continuous_of_near fun s hs => by
    rcases (hO.ge (trivial : s ∈ (⊤ : Opens S.space))) with h | h
    · refine ⟨W ⊓ U, inf_le_right, ⟨h, hs⟩, ?_⟩
      simp only [(V.exists_extend hO ha U _).choose_spec.1]
      exact V.continuous_const_smul _ _
    · refine ⟨O ⊓ U, inf_le_right, ⟨h, hs⟩, ?_⟩
      simp only [(V.exists_extend hO ha U _).choose_spec.2]
      exact continuous_const

theorem restrict_extend (x : V.sections (W ⊓ U)) :
    V.restrict (inf_le_right : W ⊓ U ≤ U) (V.extend hO ha U x) =
      S.restrict (le_top : W ⊓ U ≤ ⊤) a • x :=
  (V.exists_extend hO ha U x).choose_spec.1

theorem restrict_extend_eq_zero (x : V.sections (W ⊓ U)) :
    V.restrict (inf_le_right : O ⊓ U ≤ U) (V.extend hO ha U x) = 0 :=
  (V.exists_extend hO ha U x).choose_spec.2

variable {U}

/-- Extensions are compatible with restrictions. -/
theorem restrict_extend_of_le {U' : Opens S.space} (h : U' ≤ U) (x : V.sections (W ⊓ U)) :
    V.restrict h (V.extend hO ha U x) =
      V.extend hO ha U' (V.restrict (inf_le_inf_left W h) x) := by
  refine V.ext_sup hO U' ?_ ?_
  · rw [V.restrict_extend, V.restrict_restrict, ← V.restrict_restrict (inf_le_inf_left W h)
      inf_le_right, V.restrict_extend, V.restrict_smul, S.restrict_restrict]
  · rw [V.restrict_extend_eq_zero, V.restrict_restrict, ← V.restrict_restrict
      (inf_le_inf_left O h) inf_le_right, V.restrict_extend_eq_zero, map_zero]

/-- The extension of a restriction is the product with `a`. -/
theorem extend_restrict (z : V.sections U) :
    V.extend hO ha U (V.restrict inf_le_right z) = S.restrict (le_top : U ≤ ⊤) a • z := by
  refine V.ext_sup hO U ?_ ?_
  · rw [V.restrict_extend, V.restrict_smul, S.restrict_restrict]
  · rw [V.restrict_extend_eq_zero, V.restrict_smul, S.restrict_restrict,
      ← S.restrict_restrict (inf_le_left : O ⊓ U ≤ O) le_top, ha, map_zero (S.restrict _).toAlgHom,
      zero_smul]

/-- For even `a` the extension respects the gradings. -/
theorem parity_extend (ha' : (S.functions ⊤).parity a = a) (x : V.sections (W ⊓ U)) :
    V.parity U (V.extend hO ha U x) = V.extend hO ha U (V.parity _ x) := by
  refine V.ext_sup hO U ?_ ?_
  · rw [V.restrict_parity, V.restrict_extend, V.parity_smul, ← (S.restrict _).map_parity, ha',
      V.restrict_extend]
  · rw [V.restrict_parity, V.restrict_extend_eq_zero, map_zero, V.restrict_extend_eq_zero]

/-- For even `a` the extension is linear over the functions on `W ⊓ U` up to a factor `a`. -/
theorem smul_extend_smul (ha' : (S.functions ⊤).parity a = a) (b : S.functions (W ⊓ U))
    (x : V.sections (W ⊓ U)) :
    S.restrict (le_top : U ≤ ⊤) a • V.extend hO ha U (b • x) =
      (show S.functions U from (functionsSheaf S).extend hO ha U b) • V.extend hO ha U x := by
  refine V.ext_sup hO U ?_ ?_
  · rw [V.restrict_smul, V.restrict_smul, V.restrict_extend, V.restrict_extend,
      show S.restrict (inf_le_right : W ⊓ U ≤ U) ((functionsSheaf S).extend hO ha U b) =
        S.restrict (le_top : W ⊓ U ≤ ⊤) a * b from (functionsSheaf S).restrict_extend hO ha U b,
      S.restrict_restrict, smul_smul _ b, smul_smul, smul_smul,
      (S.functions _).even_comm _ (_ * b) (by rw [← (S.restrict _).map_parity, ha'])]
  · rw [V.restrict_smul, V.restrict_smul, V.restrict_extend_eq_zero, V.restrict_extend_eq_zero,
      smul_zero, smul_zero]

/-- Bilinear maps are linear over the even functions in the second argument. -/
theorem Bilinear.app_even_smul {V V' V'' : ModuleSheaf S} (m : Bilinear V V' V'')
    {b : S.functions U} (hb : (S.functions U).parity b = b) (x y) :
    m.app U x (b • y) = b • m.app U x y := by
  have h₀ : evenPart b = b := by
    rw [evenPart, hb, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have h₁ : oddComponent b = 0 := by rw [oddComponent, hb, sub_self, smul_zero]
  rw [m.app_smul_right, h₀, h₁, zero_smul, add_zero]

/-- For even `a` bilinear maps are compatible with the extensions up to a factor `a`. -/
theorem Bilinear.app_extend {V V' V'' : ModuleSheaf S} (m : Bilinear V V' V'')
    (ha' : (S.functions ⊤).parity a = a) (x : V.sections (W ⊓ U)) (y : V'.sections (W ⊓ U)) :
    m.app U (V.extend hO ha U x) (V'.extend hO ha U y) =
      S.restrict (le_top : U ≤ ⊤) a • V''.extend hO ha U (m.app _ x y) := by
  refine V''.ext_sup hO U ?_ ?_
  · rw [← m.natural, V.restrict_extend, V'.restrict_extend, m.app_smul_left,
      m.app_even_smul (by rw [← (S.restrict _).map_parity, ha']), V''.restrict_smul,
      V''.restrict_extend, S.restrict_restrict]
  · rw [← m.natural, V.restrict_extend_eq_zero, map_zero, LinearMap.zero_apply, V''.restrict_smul,
      V''.restrict_extend_eq_zero, smul_zero]

/-- A continuous seminorm of the sections on `U` vanishes on the sections that vanish on finitely
many members of a cover. -/
theorem exists_finset_seminorm_eq_zero {ι : Type u} {N : ι → Opens S.space} (hU : U ≤ iSup N)
    {p : Seminorm ℝ (V.sections U)} (hp : Continuous p) : ∃ M : Finset ι, ∀ x : V.sections U,
      (∀ i ∈ M, V.restrict (inf_le_right : N i ⊓ U ≤ U) x = 0) → p x = 0 := by
  have h : {x | p x < 1} ∈ 𝓝 (0 : V.sections U) :=
    hp.continuousAt.eventually_lt continuousAt_const (by rw [map_zero]; exact one_pos)
  rw [(V.isInducing_restrict_cover (fun i => (inf_le_right : N i ⊓ U ≤ U)) fun s hs =>
    (Opens.mem_iSup.1 (hU hs)).imp fun _ hi => ⟨hi, hs⟩).nhds_eq_comap, nhds_pi] at h
  obtain ⟨G, hG, hGp⟩ := h
  obtain ⟨M, t, ht, htG⟩ := Filter.mem_pi'.1 hG
  refine ⟨M, fun x hx => ?_⟩
  by_contra h0
  have h1 : p ((p x)⁻¹ • x) < 1 := hGp (htG fun i hi => by
    have := mem_of_mem_nhds (ht i)
    rw [map_zero] at this
    beta_reduce
    rwa [map_smul, hx i hi, smul_zero])
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 (apply_nonneg p x)),
    inv_mul_cancel₀ h0] at h1
  exact h1.false

end ModuleSheaf

/-- For every point of an open set `W` there is an even function which is one near the point and
zero on an open set that covers the supermanifold together with `W`. -/
theorem exists_even_bump {x : S.space} (hx : x ∈ W) :
    ∃ (a : S.functions ⊤) (V O : Opens S.space), (S.functions ⊤).parity a = a ∧ x ∈ V ∧
      W ⊔ O = ⊤ ∧ S.restrict (le_top : V ≤ ⊤) a = 1 ∧ S.restrict (le_top : O ≤ ⊤) a = 0 := by
  obtain ⟨a, V, O, hV, -, hO, h₁, h₀⟩ := exists_bump hx
  refine ⟨evenPart a, V, O, ?_, hV, hO, ?_, ?_⟩
  · rw [evenPart, map_smul, map_add, (S.functions _).parity_parity, add_comm]
  · rw [map_evenPart, h₁, evenPart, map_one, ← two_smul ℝ, smul_smul]
    norm_num
  · rw [map_evenPart, h₀, evenPart, map_zero, add_zero, smul_zero]

end Supermanifold

end
