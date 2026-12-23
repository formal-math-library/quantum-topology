import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Order

open TensorProduct Module FilteredPhiNModule

noncomputable section

namespace FilteredPhiNModuleSanity

/-- The Galois group `Gal(ℚ₂/ℚ₂)`. -/
abbrev Gal := ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]

/-- The (discrete) topology of the finite group `Gal`. -/
instance : TopologicalSpace Gal := ⊥

instance : DiscreteTopology Gal := ⟨rfl⟩

lemma gal_smul (g : Gal) (a : ℚ_[2]) : g • a = a := g.commutes a

lemma hGal :
    ∀ (g : Gal) (a : ℚ_[2]), algebraMap ℚ_[2] ℚ_[2] (g • a) = g • algebraMap ℚ_[2] ℚ_[2] a :=
  fun g a => by simp

/-- The trivial semilinear action of `Gal` on a `ℚ₂`-space. -/
def trivAct (D : Type) [AddCommGroup D] [Module ℚ_[2] D] (g : Gal) :
    D →ₛₗ[MulSemiringAction.toRingHom Gal ℚ_[2] g] D where
  toFun d := d
  map_add' _ _ := rfl
  map_smul' a d := by
    show a • d = (g • a) • d
    rw [gal_smul]

/-- The filtration with a single jump at `h`: `Fil^i = V` for `i ≤ h`, `0` for `i > h`. -/
def jumpFil {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (h i : ℤ) : Submodule K V :=
  if i ≤ h then ⊤ else ⊥

/-- The rank-one filtered module `D = ℚ₂`, `φ = a`, `N = 0`, trivial `G`, Hodge jump at `h`. -/
def rankOne (a : ℚ_[2]) (ha : a ≠ 0) (h : ℤ) :
    FilteredPhiNModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal ℚ_[2] where
  phi := a • LinearMap.id
  phi_injective x y hxy := by simpa [ha] using hxy
  monodromy := 0
  monodromy_phi d := by simp
  act := trivAct ℚ_[2]
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl
  fil := jumpFil h
  fil_antitone i j hij := by
    unfold jumpFil; split_ifs <;> first | omega | exact le_rfl | exact le_top
  iSup_fil := eq_top_iff.2 (le_iSup_of_le h (by simp [jumpFil]))
  iInf_fil := eq_bot_iff.2 (iInf_le_of_le (h + 1) (by simp [jumpFil]))
  map_mem_fil g i x hx := by
    unfold jumpFil at *
    split_ifs at * with hi
    · exact Submodule.mem_top
    · rw [Submodule.mem_bot] at *; subst hx; exact map_zero _

/-- The group `C₂ = S₂` of order two, acting trivially on `ℚ₂`. -/
abbrev C₂ := Equiv.Perm (Fin 2)

instance : MulSemiringAction C₂ ℚ_[2] where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

lemma c2_smul (g : C₂) (a : ℚ_[2]) : g • a = a := rfl

lemma hC₂ :
    ∀ (g : C₂) (a : ℚ_[2]), algebraMap ℚ_[2] ℚ_[2] (g • a) = g • algebraMap ℚ_[2] ℚ_[2] a :=
  fun _ _ => rfl

/-- The nontrivial element of `C₂`. -/
abbrev τ₂ : C₂ := Equiv.swap 0 1

lemma sign_τ₂ : Equiv.Perm.sign τ₂ = -1 := Equiv.Perm.sign_swap (by decide)

/-- `D = ℚ₂`, `φ = 1`, `N = 0`, with `g ∈ C₂` acting by its sign (`τ₂` acts by `-1`). -/
def signModule : PhiNGModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] where
  phi := LinearMap.id
  phi_injective _ _ h := h
  monodromy := 0
  monodromy_phi _ := by simp
  act g :=
    { toFun := fun d => ((Equiv.Perm.sign g : ℤ) : ℚ_[2]) * d
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun a d => by
        show ((Equiv.Perm.sign g : ℤ) : ℚ_[2]) * (a * d) =
          a * (((Equiv.Perm.sign g : ℤ) : ℚ_[2]) * d)
        ring }
  act_one d := by simp
  act_mul g h d := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Units.val_mul, Int.cast_mul]
    ring
  act_phi _ _ := rfl
  act_monodromy _ _ := by simp

/-- The monodromy example `D = ℚ₂²`, `φ = diag(1, 2)`, `N(x, y) = (y, 0)`, trivial `G`. -/
def monodromyExample : PhiNGModule 2 (RingHom.id ℚ_[2]) Gal (ℚ_[2] × ℚ_[2]) where
  phi := LinearMap.prodMap LinearMap.id ((2 : ℚ_[2]) • LinearMap.id)
  phi_injective u w huw :=
    Prod.ext (by simpa using congrArg Prod.fst huw) (by simpa using congrArg Prod.snd huw)
  monodromy := LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2] ∘ₗ LinearMap.snd ℚ_[2] ℚ_[2] ℚ_[2]
  monodromy_phi d := by ext <;> simp
  act := trivAct (ℚ_[2] × ℚ_[2])
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl

/-- The two-step filtration of `ℚ²`: `Fil^i = ℚ²` (`i ≤ 0`), `ℚ (1, 0)` (`i = 1`), `0` (`i ≥ 2`). -/
def twoStepFil (i : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if i ≤ 0 then ⊤ else if i = 1 then ℚ ∙ ((1 : ℚ), (0 : ℚ)) else ⊥

lemma jumpFil_of_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {h i : ℤ}
    (hi : i ≤ h) : jumpFil (K := K) (V := V) h i = ⊤ := if_pos hi

lemma jumpFil_of_lt {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {h i : ℤ}
    (hi : h < i) : jumpFil (K := K) (V := V) h i = ⊥ := if_neg (not_le.2 hi)

lemma tH_jumpFil_top {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : finrank K V = 1) (h : ℤ) : tH (jumpFil (K := K) (V := V) h) ⊤ = h := by
  unfold tH
  rw [finsum_eq_single _ h]
  · rw [jumpFil_of_le le_rfl, jumpFil_of_lt (lt_add_one h), top_inf_eq, top_inf_eq, finrank_top,
      finrank_bot, hV]
    simp
  · intro i hi
    rcases lt_trichotomy i h with hlt | rfl | hgt
    · rw [jumpFil_of_le hlt.le, jumpFil_of_le (by omega : i + 1 ≤ h)]; simp
    · exact absurd rfl hi
    · rw [jumpFil_of_lt hgt, jumpFil_of_lt (by omega : h < i + 1)]; simp

lemma tH_bot {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (F : ℤ → Submodule K V) :
    tH F ⊥ = 0 := by
  have : ∀ i : ℤ, i * ((finrank K ↥(⊥ ⊓ F i) : ℤ) - finrank K ↥(⊥ ⊓ F (i + 1))) = 0 :=
    fun i => by rw [bot_inf_eq, bot_inf_eq, finrank_bot]; simp
  simp only [tH, this, finsum_zero]

lemma finrank_twoStepFil (i : ℤ) :
    finrank ℚ (twoStepFil i) = if i ≤ 0 then 2 else if i = 1 then 1 else 0 := by
  by_cases h0 : i ≤ 0
  · rw [if_pos h0, show twoStepFil i = ⊤ from if_pos h0, finrank_top, Module.finrank_prod,
      Module.finrank_self]
  · by_cases h1 : i = 1
    · rw [if_neg h0, if_pos h1, show twoStepFil i = ℚ ∙ ((1 : ℚ), (0 : ℚ)) by
        simp [twoStepFil, h1]]
      exact finrank_span_singleton (by simp)
    · rw [if_neg h0, if_neg h1, show twoStepFil i = ⊥ by simp [twoStepFil, h0, h1], finrank_bot]

lemma finrank_tensor_self : finrank ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]) = 1 :=
  (TensorProduct.lid ℚ_[2] ℚ_[2]).finrank_eq.trans (Module.finrank_self ℚ_[2])

lemma val_two : (2 : ℚ_[2]).valuation = 1 := by
  simp

/-- A `(φ, N, G)`-module with `N ≠ 0` exists: `φ = diag(1, 2)`, `N(x, y) = (y, 0)` satisfies
`N φ = p φ N` with `p = 2`. -/
theorem exists_phiNGModule_monodromy_ne_zero :
    ∃ M : PhiNGModule 2 (RingHom.id ℚ_[2]) Gal (ℚ_[2] × ℚ_[2]), M.monodromy ≠ 0 :=
  ⟨{ phi := LinearMap.prodMap LinearMap.id ((2 : ℚ_[2]) • LinearMap.id)
     phi_injective := fun u w huw =>
       Prod.ext (by simpa using congrArg Prod.fst huw) (by simpa using congrArg Prod.snd huw)
     monodromy := LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2] ∘ₗ LinearMap.snd ℚ_[2] ℚ_[2] ℚ_[2]
     monodromy_phi := fun d => by ext <;> simp
     act := trivAct (ℚ_[2] × ℚ_[2])
     act_one := fun _ => rfl
     act_mul := fun _ _ _ => rfl
     act_phi := fun _ _ => rfl
     act_monodromy := fun _ _ => rfl },
   fun h => by simpa using LinearMap.congr_fun h (0, 1)⟩

/-- Non-instance: no filtered module on `D = ℚ₂` has `Fil^0 = 0` and `Fil^1 = D_L` (the filtration
is decreasing, not increasing). -/
theorem not_exists_fil_zero_bot_fil_one_top :
    ¬ ∃ M : FilteredPhiNModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal ℚ_[2],
      M.fil 0 = ⊥ ∧ M.fil 1 = ⊤ := by
  rintro ⟨M, h0, h1⟩
  have h := M.fil_antitone (show (0 : ℤ) ≤ 1 by norm_num)
  rw [h0, h1] at h
  have h2 : (1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) = 0 :=
    (Submodule.eq_bot_iff _).1 (top_le_iff.1 h).symm _ Submodule.mem_top
  have h3 := congrArg (TensorProduct.lid ℚ_[2] ℚ_[2]) h2
  simp at h3

lemma subsingleton_tensor_unit : Subsingleton (ℚ_[2] ⊗[ℚ_[2]] Unit) :=
  (TensorProduct.lid ℚ_[2] Unit).toEquiv.subsingleton

/-- Degenerate case: `D = 0` carries a filtered `(φ, N, G)`-module structure. -/
theorem filtered_zero_nonempty :
    Nonempty (FilteredPhiNModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal Unit) :=
  haveI := subsingleton_tensor_unit
  ⟨{ phi := LinearMap.id
     phi_injective := fun a b _ => Subsingleton.elim a b
     monodromy := 0
     monodromy_phi := fun _ => Subsingleton.elim _ _
     act := fun _ => 0
     act_one := fun _ => Subsingleton.elim _ _
     act_mul := fun _ _ _ => Subsingleton.elim _ _
     act_phi := fun _ _ => Subsingleton.elim _ _
     act_monodromy := fun _ _ => Subsingleton.elim _ _
     fil := fun _ => ⊥
     fil_antitone := fun _ _ _ => le_rfl
     iSup_fil := by
       rw [iSup_const]
       exact Submodule.eq_top_iff'.2 fun x => by rw [Subsingleton.elim x 0]; exact zero_mem _
     iInf_fil := iInf_const
     map_mem_fil := fun _ _ x _ => by rw [Submodule.mem_bot]; exact Subsingleton.elim _ _ }⟩

/-- Non-instance (`act_one`, `act_mul`): the involution `τ₂ ∈ C₂` cannot act on `D = ℚ₂` by `2`
(`τ₂² = 1` would force `4 = 1`). -/
theorem not_exists_act_two :
    ¬ ∃ M : PhiNGModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2], ∀ d, M.act τ₂ d = 2 * d := by
  rintro ⟨M, hM⟩
  have h := M.act_mul τ₂ τ₂ 1
  rw [Equiv.swap_mul_self, M.act_one, hM, hM] at h
  norm_num at h

/-- Non-instance (`act_monodromy`): with `N(x, y) = (y, 0)`, the action `τ₂ ↦ diag(1, -1)` does not
commute with `N`. -/
theorem not_exists_act_not_commuting_monodromy :
    ¬ ∃ M : PhiNGModule 2 (RingHom.id ℚ_[2]) C₂ (ℚ_[2] × ℚ_[2]),
      M.monodromy = LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2] ∘ₗ LinearMap.snd ℚ_[2] ℚ_[2] ℚ_[2] ∧
        ∀ d, M.act τ₂ d = (d.1, -d.2) := by
  rintro ⟨M, hN, hM⟩
  have h := M.act_monodromy τ₂ (0, 1)
  rw [hN, hM, hM] at h
  have h' := congrArg Prod.fst h
  norm_num at h'

/-- Non-instance (`map_mem_fil`): with `τ₂` swapping the coordinates of `D = ℚ₂²`, the filtration
with `Fil^1 = L · (1, 0)` is not `G`-stable. -/
theorem not_exists_fil_not_stable :
    ¬ ∃ M : FilteredPhiNModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] hC₂ (ℚ_[2] × ℚ_[2]),
      (∀ d, M.act τ₂ d = (d.2, d.1)) ∧
        M.fil 1 = ℚ_[2] ∙ ((1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] ((1 : ℚ_[2]), (0 : ℚ_[2]))) := by
  rintro ⟨M, hM, hF⟩
  have h := M.map_mem_fil τ₂ 1 _ (hF ▸ Submodule.mem_span_singleton_self _)
  rw [TensorProduct.map_tmul, hM, hF] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have h' := congrArg (fun x => (TensorProduct.lid ℚ_[2] (ℚ_[2] × ℚ_[2]) x).2) hc
  simp [PhiNGModule.galoisSemilinear, c2_smul] at h'

/-- A nontrivial `G`-action is allowed: `C₂` acting on `D = ℚ₂` by the sign. -/
theorem signModule_act_τ₂ : signModule.act τ₂ 1 = -1 := by
  simp [signModule]

/-- The filtration of a nonzero filtered module is not constantly `D_L` (it is separated). -/
theorem fil_not_const_top (M : FilteredPhiNModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal ℚ_[2]) :
    ¬ ∀ i, M.fil i = ⊤ := by
  intro h
  have h1 : (⊤ : Submodule ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2])) = ⊥ := by
    rw [← M.iInf_fil]; simp [h]
  have h2 : (1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] (1 : ℚ_[2]) = 0 :=
    (Submodule.eq_bot_iff _).1 h1 _ Submodule.mem_top
  have h3 := congrArg (TensorProduct.lid ℚ_[2] ℚ_[2]) h2
  simp at h3

/-- `Fil^a V ⊗ Fil^b V' ⊆ Fil^{a+b}(V ⊗ V')`. -/
theorem tmul_mem_tensorFil {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (F : ℤ → Submodule K V) (F' : ℤ → Submodule K V')
    {a b : ℤ} {x : V} {y : V'} (hx : x ∈ F a) (hy : y ∈ F' b) :
    x ⊗ₜ[K] y ∈ tensorFil F F' (a + b) := by
  refine Submodule.mem_iSup_of_mem a ?_
  have : a + b - a = b := by omega
  rw [this]
  exact Submodule.apply_mem_map₂ _ hx hy

/-- For the unit object, `Fil^1(L ⊗ L) = 0` (the unit is concentrated in degree `0`). -/
theorem tensorFil_unitFil_one : tensorFil (unitFil (K := ℚ)) (unitFil (K := ℚ)) 1 = ⊥ := by
  refine iSup_eq_bot.2 fun a => ?_
  unfold unitFil
  split_ifs <;> first | omega | simp

/-- The identity of the unit object lies in `Fil^0 Hom(L, L)` but not in `Fil^1 Hom(L, L)`. -/
theorem id_mem_homFil_unitFil :
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈ homFil unitFil unitFil 0 ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∉ homFil unitFil unitFil 1 := by
  simp only [homFil, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.applyₗ_apply_apply,
    LinearMap.id_apply, zero_add]
  refine ⟨fun j x hx => hx, fun H => ?_⟩
  have := H 0 1 (by simp [unitFil])
  simp [unitFil] at this

/-- The unit filtration is `L` in degree `0` and `0` in degree `1`. -/
theorem unitFil_zero_one : unitFil (K := ℚ) 0 = ⊤ ∧ unitFil (K := ℚ) 1 = ⊥ := by
  simp [unitFil]

/-- The dual of a line with Hodge jump `h` has jump `-h`. -/
theorem dualFil_jumpFil (h : ℤ) :
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈ dualFil (jumpFil h) (-h) ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∉ dualFil (jumpFil h) (-h + 1) := by
  simp only [dualFil, homFil, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.applyₗ_apply_apply, LinearMap.id_apply]
  refine ⟨fun j x hx => ?_, fun H => ?_⟩
  · unfold jumpFil at hx
    unfold unitFil
    split_ifs at hx ⊢ <;> omega
  · have := H h 1 (by simp [jumpFil])
    rw [show -h + 1 + h = 1 by ring] at this
    simp [unitFil] at this

/-- The dual of the unit object is the unit object: `id ∈ Fil^0 L*`, `id ∉ Fil^1 L*`. -/
theorem dualFil_unitFil :
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈ dualFil unitFil 0 ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∉ dualFil unitFil 1 := by
  simp only [dualFil, homFil, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.applyₗ_apply_apply, LinearMap.id_apply, zero_add]
  refine ⟨fun j x hx => hx, fun H => ?_⟩
  have := H 0 1 (by simp [unitFil])
  simp [unitFil] at this

/-- The identity of a filtered space is strict. -/
theorem isStrict_id {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : ℤ → Submodule K V) : IsStrict F F LinearMap.id := fun i => by simp

/-- The identity `ℚ → ℚ` from the jump-`0` line to the jump-`1` line is a bijective morphism
of filtered spaces which is not strict. -/
theorem not_isStrict_id_jumpFil :
    ¬ IsStrict (jumpFil (K := ℚ) (V := ℚ) 0) (jumpFil 1) LinearMap.id := by
  intro h
  have h1 : (1 : ℚ) ∈ (jumpFil (K := ℚ) (V := ℚ) 0 1).map LinearMap.id := by
    rw [h 1]; simp [jumpFil]
  simp [jumpFil] at h1

/-- The Hodge polygon starts at the origin. -/
theorem hodgePolygon_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : ℤ → Submodule K V) : hodgePolygon F 0 = 0 := by
  have hle : ∀ i, (finrank K (F i) : ℝ) ≤ finrank K V := fun i => by
    exact_mod_cast Submodule.finrank_le (F i)
  have : ∀ i : ℤ, (i : ℝ) * (min 0 ((finrank K V : ℝ) - finrank K (F (i + 1)))
      - min 0 ((finrank K V : ℝ) - finrank K (F i))) = 0 := fun i => by
    rw [min_eq_left (sub_nonneg.2 (hle _)), min_eq_left (sub_nonneg.2 (hle _))]; ring
  simp only [hodgePolygon, this, finsum_zero]

/-- Hodge jumps `0, 1` on `ℚ²`: the polygon has slope `0` first, so its value at `1` is `0`. -/
theorem hodgePolygon_twoStepFil_one : hodgePolygon twoStepFil 1 = 0 := by
  have : ∀ i : ℤ, (i : ℝ) * (min 1 ((finrank ℚ (ℚ × ℚ) : ℝ) - finrank ℚ (twoStepFil (i + 1)))
      - min 1 ((finrank ℚ (ℚ × ℚ) : ℝ) - finrank ℚ (twoStepFil i))) = 0 := fun i => by
    rw [finrank_twoStepFil, finrank_twoStepFil, Module.finrank_prod, Module.finrank_self]
    rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · rw [if_pos (by omega : i + 1 ≤ 0), if_pos hlt.le]; ring
    · norm_num
    · rcases eq_or_lt_of_le (show 1 ≤ i by omega) with rfl | hgt1
      · norm_num [min_def]
      · rw [if_neg (by omega : ¬ i + 1 ≤ 0), if_neg (by omega : ¬ i + 1 = 1),
          if_neg (by omega : ¬ i ≤ 0), if_neg (by omega : ¬ i = 1)]; ring
  simp only [hodgePolygon, this, finsum_zero]

/-- Hodge jumps `0, 1` on `ℚ²`: the polygon ends at `(2, t_H) = (2, 1)`. -/
theorem hodgePolygon_twoStepFil_two : hodgePolygon twoStepFil 2 = 1 := by
  unfold hodgePolygon
  rw [finsum_eq_single _ 1]
  · rw [finrank_twoStepFil, finrank_twoStepFil, Module.finrank_prod, Module.finrank_self]
    norm_num
  · intro i hi
    rw [finrank_twoStepFil, finrank_twoStepFil, Module.finrank_prod, Module.finrank_self]
    rcases lt_trichotomy i 1 with hlt | rfl | hgt
    · rcases lt_or_eq_of_le (show i ≤ 0 by omega) with hlt0 | rfl
      · rw [if_pos (by omega : i + 1 ≤ 0), if_pos hlt0.le]; ring
      · norm_num
    · exact absurd rfl hi
    · rw [if_neg (by omega : ¬ i + 1 ≤ 0), if_neg (by omega : ¬ i + 1 = 1),
        if_neg (by omega : ¬ i ≤ 0), if_neg (by omega : ¬ i = 1)]; ring

/-- `t_N` of a scalar `a` on an `n`-dimensional `ℚ₂`-space is `n · v(a)`. -/
theorem tN_smul_eq {W : Type*} [AddCommGroup W] [Module ℚ_[2] W] [Module.Finite ℚ_[2] W]
    {τ : ℚ_[2] →+* ℚ_[2]} (a : ℚ_[2]) (ha : a ≠ 0) (ψ : W →ₛₗ[τ] W) (hψ : ∀ x, ψ x = a • x) :
    tN Padic.addValuation ψ = finrank ℚ_[2] W * a.valuation := by
  have key : (Matrix.of fun i j =>
      (Module.finBasis ℚ_[2] W).repr (ψ (Module.finBasis ℚ_[2] W j)) i) =
      a • (1 : Matrix (Fin (finrank ℚ_[2] W)) (Fin (finrank ℚ_[2] W)) ℚ_[2]) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hψ]
    · simp [hψ, Finsupp.single_apply, h, Ne.symm h]
  simp only [tN, key, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rw [Padic.addValuation.apply (pow_ne_zero _ ha), Padic.valuation_pow, WithTop.untopD_coe]

/-- The rank-one module `φ = a`, Hodge jump `h`, is weakly admissible iff `v(a) = h`. -/
theorem isWeaklyAdmissible_rankOne_iff (a : ℚ_[2]) (ha : a ≠ 0) (h : ℤ) :
    IsWeaklyAdmissible Padic.addValuation (rankOne a ha h) ↔ a.valuation = h := by
  have hD : tH (rankOne a ha h).fil ⊤ = h := tH_jumpFil_top finrank_tensor_self h
  have hN : ∀ (W : Submodule ℚ_[2] ℚ_[2]) (hW : ∀ d ∈ W, (rankOne a ha h).phi d ∈ W),
      tN Padic.addValuation ((rankOne a ha h).phi.restrict hW) = finrank ℚ_[2] W * a.valuation :=
    fun W hW => tN_smul_eq a ha _ (fun x => by ext; simp [rankOne])
  have hN' : tN Padic.addValuation (rankOne a ha h).phi = a.valuation := by
    rw [tN_smul_eq a ha (rankOne a ha h).phi (fun x => by simp [rankOne]), Module.finrank_self]
    simp
  constructor
  · rintro ⟨-, h1, -⟩
    rw [hD, hN'] at h1
    exact h1.symm
  · intro hv
    refine ⟨fun d => isOpen_discrete _, by rw [hD, hN', hv], fun W hW _ _ => ?_⟩
    rw [hN W hW]
    rcases Ideal.eq_bot_or_top W with rfl | rfl
    · rw [Submodule.baseChange_bot, tH_bot]; simp
    · rw [Submodule.baseChange_top, hD, finrank_top, Module.finrank_self, hv]; simp

lemma tN_two_restrict (W : Submodule ℚ_[2] ℚ_[2])
    (hW : ∀ d ∈ W, ((2 : ℚ_[2]) • LinearMap.id : ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2]) d ∈ W) :
    (tN Padic.addValuation
      (((2 : ℚ_[2]) • LinearMap.id : ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2]).restrict hW) : ℝ) =
      finrank ℚ_[2] W := by
  rw [tN_smul_eq 2 two_ne_zero
    (((2 : ℚ_[2]) • LinearMap.id : ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2]).restrict hW) (fun x => by ext; simp),
    val_two]
  simp

/-- Newton polygon of the rank-one isocrystal `φ = 2` (slope `v(2) = 1`): value `1` at `1`. -/
theorem newtonPolygon_two_one :
    newtonPolygon Padic.addValuation
      ((2 : ℚ_[2]) • LinearMap.id : ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2]) 1 = 1 := by
  unfold newtonPolygon
  refine le_antisymm (csInf_le ⟨1, ?_⟩ ?_) (le_csInf ⟨1, ?_⟩ ?_)
  · rintro y ⟨W₁, W₂, h₁, h₂, c, -, -, hx, rfl⟩
    rw [tN_two_restrict, tN_two_restrict]; linarith
  · exact ⟨⊤, ⊤, fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top, 0, le_rfl,
      zero_le_one, by simp [finrank_top], by rw [tN_two_restrict]; simp [finrank_top]⟩
  · exact ⟨⊤, ⊤, fun _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top, 0, le_rfl,
      zero_le_one, by simp [finrank_top], by rw [tN_two_restrict]; simp [finrank_top]⟩
  · rintro y ⟨W₁, W₂, h₁, h₂, c, -, -, hx, rfl⟩
    rw [tN_two_restrict, tN_two_restrict]; linarith

/-- The Newton polygon of the rank-one isocrystal `φ = 2` starts at the origin. -/
theorem newtonPolygon_two_zero :
    newtonPolygon Padic.addValuation
      ((2 : ℚ_[2]) • LinearMap.id : ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2]) 0 = 0 := by
  unfold newtonPolygon
  have hbot : ∀ d ∈ (⊥ : Submodule ℚ_[2] ℚ_[2]),
      ((2 : ℚ_[2]) • LinearMap.id : ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2]) d ∈ (⊥ : Submodule ℚ_[2] ℚ_[2]) :=
    fun d hd => by simp_all
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ?_) (le_csInf ⟨0, ?_⟩ ?_)
  · rintro y ⟨W₁, W₂, h₁, h₂, c, -, -, hx, rfl⟩
    rw [tN_two_restrict, tN_two_restrict]; linarith
  · exact ⟨⊥, ⊥, hbot, hbot, 0, le_rfl, zero_le_one, by simp, by rw [tN_two_restrict]; simp⟩
  · exact ⟨⊥, ⊥, hbot, hbot, 0, le_rfl, zero_le_one, by simp, by rw [tN_two_restrict]; simp⟩
  · rintro y ⟨W₁, W₂, h₁, h₂, c, -, -, hx, rfl⟩
    rw [tN_two_restrict, tN_two_restrict]; linarith

/-- `φ = diag(1, 2)` on `ℚ₂²` (slopes `0` and `1`). -/
abbrev phi12 : ℚ_[2] × ℚ_[2] →ₗ[ℚ_[2]] ℚ_[2] × ℚ_[2] :=
  LinearMap.prodMap LinearMap.id ((2 : ℚ_[2]) • LinearMap.id)

lemma tN_eq_det {W : Type*} [AddCommGroup W] [Module ℚ_[2] W] [Module.Finite ℚ_[2] W]
    (ψ : W →ₗ[ℚ_[2]] W) :
    tN Padic.addValuation ψ = (Padic.addValuation (LinearMap.det ψ)).untopD 0 := by
  unfold tN
  rw [← LinearMap.det_toMatrix (Module.finBasis ℚ_[2] W)]
  congr 3
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

lemma tN_phi12_nonneg (W : Submodule ℚ_[2] (ℚ_[2] × ℚ_[2])) (hW : ∀ d ∈ W, phi12 d ∈ W) :
    0 ≤ tN Padic.addValuation (phi12.restrict hW) := by
  have hle : finrank ℚ_[2] W ≤ 2 := by
    simpa [Module.finrank_prod] using Submodule.finrank_le W
  interval_cases h : finrank ℚ_[2] W
  · rw [tN_eq_det, LinearMap.det_eq_one_of_finrank_eq_zero h]; simp
  · obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (phi12.restrict hW)
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) (fun hW0 => by
      rw [hW0, finrank_bot] at h; exact absurd h (by norm_num))
    have hcw : phi12 w = c • w := congrArg Subtype.val (LinearMap.congr_fun hc ⟨w, hwW⟩)
    obtain ⟨x, y⟩ := w
    simp only [phi12, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.smul_apply,
      Prod.smul_mk, Prod.mk.injEq, smul_eq_mul] at hcw
    have hc12 : c = 1 ∨ c = 2 := by
      rcases eq_or_ne x 0 with hx | hx
      · have hy : y ≠ 0 := fun hy => hw0 (by simp [hx, hy])
        exact Or.inr (mul_right_cancel₀ hy hcw.2).symm
      · exact Or.inl (mul_right_cancel₀ hx (by rw [one_mul]; exact hcw.1)).symm
    have hc0 : c ≠ 0 := by rcases hc12 with rfl | rfl <;> norm_num
    rw [tN_smul_eq c hc0 _ (fun z => by rw [hc]; rfl), h]
    rcases hc12 with rfl | rfl
    · simp
    · rw [val_two]; norm_num
  · have hW2 : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [h, Module.finrank_prod, Module.finrank_self])
    subst hW2
    rw [tN_eq_det]
    have hdet : LinearMap.det (phi12.restrict hW) = 2 := by
      rw [← LinearMap.det_conj (phi12.restrict hW) (Submodule.topEquiv)]
      have : (Submodule.topEquiv : (⊤ : Submodule ℚ_[2] (ℚ_[2] × ℚ_[2])) ≃ₗ[ℚ_[2]] _).toLinearMap ∘ₗ
          phi12.restrict hW ∘ₗ (Submodule.topEquiv.symm).toLinearMap = phi12 :=
        LinearMap.ext fun _ => rfl
      rw [this, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
        Module.finrank_self]
      norm_num
    rw [hdet, Padic.addValuation.apply two_ne_zero, val_two]
    simp

/-- Newton polygon of `φ = diag(1, 2)` (slopes `0, 1`): the lower hull has `P_N(1) = 0`, not the
chord value `1/2` through the endpoints `(0, 0)` and `(2, 1)`. -/
theorem newtonPolygon_phi12_one : newtonPolygon Padic.addValuation phi12 1 = 0 := by
  unfold newtonPolygon
  have hA : ∀ d ∈ LinearMap.range (LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2]),
      phi12 d ∈ LinearMap.range (LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2]) := by
    rintro _ ⟨x, rfl⟩; exact ⟨x, by simp [phi12]⟩
  have hA1 : finrank ℚ_[2] (LinearMap.range (LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2])) = 1 := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  have hA0 : tN Padic.addValuation (phi12.restrict hA) = 0 := by
    rw [tN_smul_eq 1 one_ne_zero _ (fun z => by
      obtain ⟨_, t, rfl⟩ := z
      exact Subtype.ext (Prod.ext (by simp [phi12]) (by simp [phi12])))]
    simp
  have hlow : ∀ y ∈ {y | ∃ (W₁ W₂ : Submodule ℚ_[2] (ℚ_[2] × ℚ_[2])) (h₁ : ∀ d ∈ W₁, phi12 d ∈ W₁)
      (h₂ : ∀ d ∈ W₂, phi12 d ∈ W₂) (c : ℝ), 0 ≤ c ∧ c ≤ 1 ∧
        (1 : ℝ) = (1 - c) * (finrank ℚ_[2] W₁ : ℝ) + c * (finrank ℚ_[2] W₂ : ℝ) ∧
        y = (1 - c) * (tN Padic.addValuation (phi12.restrict h₁) : ℝ) +
          c * (tN Padic.addValuation (phi12.restrict h₂) : ℝ)}, (0 : ℝ) ≤ y := by
    rintro y ⟨W₁, W₂, h₁, h₂, c, hc0, hc1, -, rfl⟩
    have t₁ : (0 : ℝ) ≤ tN Padic.addValuation (phi12.restrict h₁) := by
      exact_mod_cast tN_phi12_nonneg W₁ h₁
    have t₂ : (0 : ℝ) ≤ tN Padic.addValuation (phi12.restrict h₂) := by
      exact_mod_cast tN_phi12_nonneg W₂ h₂
    exact add_nonneg (mul_nonneg (by linarith) t₁) (mul_nonneg hc0 t₂)
  have hmem : (0 : ℝ) ∈ {y | ∃ (W₁ W₂ : Submodule ℚ_[2] (ℚ_[2] × ℚ_[2]))
      (h₁ : ∀ d ∈ W₁, phi12 d ∈ W₁) (h₂ : ∀ d ∈ W₂, phi12 d ∈ W₂) (c : ℝ), 0 ≤ c ∧ c ≤ 1 ∧
        (1 : ℝ) = (1 - c) * (finrank ℚ_[2] W₁ : ℝ) + c * (finrank ℚ_[2] W₂ : ℝ) ∧
        (0 : ℝ) = (1 - c) * (tN Padic.addValuation (phi12.restrict h₁) : ℝ) +
          c * (tN Padic.addValuation (phi12.restrict h₂) : ℝ)} :=
    ⟨_, _, hA, hA, 0, le_rfl, zero_le_one, by rw [hA1]; norm_num, by rw [hA0]; norm_num⟩
  exact le_antisymm (csInf_le ⟨0, hlow⟩ hmem) (le_csInf ⟨0, hmem⟩ hlow)

/-- The slope-`0` line `ℚ₂ · e₁` of `ℚ₂²`. -/
abbrev lineE1 : Submodule ℚ_[2] (ℚ_[2] × ℚ_[2]) := ℚ_[2] ∙ ((1 : ℚ_[2]), (0 : ℚ_[2]))

/-- The filtration of `ℚ₂ ⊗ ℚ₂²`: `Fil^i = D_L` (`i ≤ 0`), `L·(1 ⊗ e₁)` (`i = 1`), `0` (`i ≥ 2`). -/
def e1Fil (i : ℤ) : Submodule ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] (ℚ_[2] × ℚ_[2])) :=
  if i ≤ 0 then ⊤ else if i = 1 then lineE1.baseChange ℚ_[2] else ⊥

lemma lineE1_baseChange : lineE1.baseChange ℚ_[2] =
    ℚ_[2] ∙ ((1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] ((1 : ℚ_[2]), (0 : ℚ_[2]))) := by
  rw [Submodule.baseChange_span, Set.image_singleton]
  rfl

lemma finrank_lineE1_baseChange : finrank ℚ_[2] (lineE1.baseChange ℚ_[2]) = 1 := by
  rw [lineE1_baseChange]
  refine finrank_span_singleton fun h => ?_
  have := congrArg (TensorProduct.lid ℚ_[2] _) h
  simp at this

lemma finrank_tensor_prod : finrank ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] (ℚ_[2] × ℚ_[2])) = 2 := by
  rw [(TensorProduct.lid ℚ_[2] _).finrank_eq, Module.finrank_prod, Module.finrank_self]

lemma e1Fil_of_le {i : ℤ} (hi : i ≤ 0) : e1Fil i = ⊤ := if_pos hi

lemma e1Fil_one : e1Fil 1 = lineE1.baseChange ℚ_[2] := rfl

lemma e1Fil_of_two_le {i : ℤ} (hi : 2 ≤ i) : e1Fil i = ⊥ := by
  rw [e1Fil, if_neg (by omega), if_neg (by omega)]

lemma gal_map_eq (g : Gal) (x : ℚ_[2] ⊗[ℚ_[2]] (ℚ_[2] × ℚ_[2])) :
    TensorProduct.map (PhiNGModule.galoisSemilinear ℚ_[2] hGal g)
      (trivAct (ℚ_[2] × ℚ_[2]) g) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b d =>
    simp only [TensorProduct.map_tmul, PhiNGModule.galoisSemilinear, LinearMap.coe_mk,
      AddHom.coe_mk, gal_smul]
    rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- `D = ℚ₂²`, `φ = diag(1, 2)`, `N = 0`, trivial `G`, `Fil^1 = L·(1 ⊗ e₁)`: the Hodge jumps
`0, 1` sit on the wrong lines (`e₁` has Newton slope `0` but Hodge weight `1`). -/
def slopeMismatch :
    FilteredPhiNModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal (ℚ_[2] × ℚ_[2]) where
  phi := phi12
  phi_injective u w huw :=
    Prod.ext (by simpa using congrArg Prod.fst huw) (by simpa using congrArg Prod.snd huw)
  monodromy := 0
  monodromy_phi d := by simp only [LinearMap.zero_apply, map_zero, smul_zero]
  act := trivAct (ℚ_[2] × ℚ_[2])
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl
  fil := e1Fil
  fil_antitone i j hij := by
    unfold e1Fil; split_ifs <;> first | omega | exact le_rfl | exact le_top | exact bot_le
  iSup_fil := eq_top_iff.2 (le_iSup_of_le 0 (by simp [e1Fil]))
  iInf_fil := eq_bot_iff.2 (iInf_le_of_le 2 (by simp [e1Fil]))
  map_mem_fil g i x hx := by
    convert hx using 1
    exact gal_map_eq g x

lemma tH_e1Fil (X : Submodule ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] (ℚ_[2] × ℚ_[2]))) (a : ℤ)
    (hX : ∀ i, (finrank ℚ_[2] ↥(X ⊓ e1Fil i) : ℤ) = if i ≤ 0 then a else if i = 1 then 1 else 0) :
    tH e1Fil X = 1 := by
  unfold tH
  rw [finsum_eq_single _ 1]
  · rw [hX, hX]; norm_num
  · intro i hi
    rw [hX, hX]
    split_ifs <;> first | omega | simp_all

/-- Non-instance (the subobject clause): `slopeMismatch` is discrete with `t_H(D) = t_N(D) = 1`, but
the `φ`-stable line `W = ℚ₂ · e₁` has `t_H(W) = 1 > 0 = t_N(W)`, so it is not weakly admissible. -/
theorem exists_tH_eq_tN_not_isWeaklyAdmissible :
    ∃ M : FilteredPhiNModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal (ℚ_[2] × ℚ_[2]),
      tH M.fil ⊤ = tN Padic.addValuation M.phi ∧ ¬ IsWeaklyAdmissible Padic.addValuation M := by
  have hW : ∀ d ∈ lineE1, slopeMismatch.phi d ∈ lineE1 := fun d hd => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hd
    exact Submodule.mem_span_singleton.2 ⟨c, by simp [slopeMismatch, phi12]⟩
  have hD : tH slopeMismatch.fil ⊤ = 1 := by
    refine tH_e1Fil ⊤ 2 fun i => ?_
    rw [top_inf_eq]
    rcases (show i ≤ 0 ∨ i = 1 ∨ 2 ≤ i by omega) with h | rfl | h
    · rw [e1Fil_of_le h, if_pos h, finrank_top, finrank_tensor_prod]; rfl
    · rw [e1Fil_one, finrank_lineE1_baseChange]; rfl
    · rw [e1Fil_of_two_le h, if_neg (by omega), if_neg (by omega), finrank_bot]; rfl
  have hWL : tH slopeMismatch.fil (lineE1.baseChange ℚ_[2]) = 1 := by
    refine tH_e1Fil _ 1 fun i => ?_
    rcases (show i ≤ 0 ∨ i = 1 ∨ 2 ≤ i by omega) with h | rfl | h
    · rw [e1Fil_of_le h, if_pos h, inf_top_eq, finrank_lineE1_baseChange]; rfl
    · rw [e1Fil_one, inf_idem, finrank_lineE1_baseChange]; rfl
    · rw [e1Fil_of_two_le h, if_neg (by omega), if_neg (by omega), inf_bot_eq, finrank_bot]; rfl
  have hN : tN Padic.addValuation slopeMismatch.phi = 1 := by
    change tN Padic.addValuation phi12 = 1
    rw [tN_eq_det, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
      Module.finrank_self, pow_one, one_mul, mul_one, Padic.addValuation.apply two_ne_zero,
      val_two]
    rfl
  have hNW : tN Padic.addValuation (slopeMismatch.phi.restrict hW) = 0 := by
    rw [tN_smul_eq 1 one_ne_zero _ (fun z => by
      obtain ⟨_, hz⟩ := z
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact Subtype.ext (Prod.ext (by simp [slopeMismatch, phi12])
        (by simp [slopeMismatch, phi12])))]
    simp
  refine ⟨slopeMismatch, by rw [hD, hN], ?_⟩
  rintro ⟨-, -, h⟩
  have := h lineE1 hW (fun d _ => zero_mem _) (fun g d hd => hd)
  rw [hWL, hNW] at this
  exact absurd this (by norm_num)

/-- The monodromy example is semi-stable over `K` (inertia `G`) without good reduction. -/
theorem monodromyExample_semistable_not_goodReduction :
    monodromyExample.IsSemistableOver ⊤ ∧ ¬ monodromyExample.HasGoodReductionOver ⊤ := by
  refine ⟨⟨fun d => isOpen_discrete _, fun g _ d => rfl⟩, fun h => ?_⟩
  have := LinearMap.congr_fun h.2 (0, 1)
  simp [monodromyExample] at this

/-- A rank-one module with `N = 0` has good reduction. -/
theorem rankOne_hasGoodReduction (h : ℤ) :
    (rankOne 2 two_ne_zero h).HasGoodReductionOver ⊤ :=
  ⟨⟨fun _ => isOpen_discrete _, fun _ _ _ => rfl⟩, rfl⟩

/-- The discrete topology on `C₂`. -/
abbrev c2Discrete : TopologicalSpace C₂ := ⊥

/-- The indiscrete topology on `C₂`. -/
abbrev c2Indiscrete : TopologicalSpace C₂ := ⊤

section Discrete

attribute [local instance] c2Discrete

/-- The sign module is semi-stable over the trivial subgroup (discrete `C₂`). -/
theorem signModule_isSemistableOver_bot : signModule.IsSemistableOver ⊥ := by
  have : DiscreteTopology C₂ := ⟨rfl⟩
  refine ⟨fun d => isOpen_discrete _, fun g hg d => ?_⟩
  rw [Subgroup.mem_bot.1 hg]
  exact signModule.act_one d

/-- Non-instance: `I = C₂` acts nontrivially (by `-1`), so the sign module is not semi-stable
over `I = ⊤`. -/
theorem signModule_not_isSemistableOver_top : ¬ signModule.IsSemistableOver ⊤ := by
  rintro ⟨-, h⟩
  have := h τ₂ trivial 1
  rw [signModule_act_τ₂] at this
  norm_num at this

end Discrete

section Indiscrete

attribute [local instance] c2Indiscrete

/-- Non-instance: for the indiscrete topology on `C₂` the stabiliser `{1}` of `1 ∈ D` is not open,
so the sign module is not discrete, hence not semi-stable even over `I = ⊥`. -/
theorem signModule_not_isSemistableOver_bot_indiscrete : ¬ signModule.IsSemistableOver ⊥ := by
  rintro ⟨h, -⟩
  rcases (TopologicalSpace.isOpen_top_iff _).1 (h 1) with h0 | h1
  · have : (1 : C₂) ∈ {g : C₂ | signModule.act g 1 = 1} := signModule.act_one 1
    rw [h0] at this
    exact this
  · have : τ₂ ∈ {g : C₂ | signModule.act g 1 = 1} := h1 ▸ Set.mem_univ _
    simp only [Set.mem_ofPred_eq, signModule_act_τ₂] at this
    norm_num at this

end Indiscrete

/-- The base change of `rankOne a h` along `ℚ₂ → ℚ₂` (`σ' = id`, `L' = ℚ₂`). -/
abbrev bcRankOne (a : ℚ_[2]) (ha : a ≠ 0) (h : ℤ) :=
  (rankOne a ha h).baseChange ℚ_[2] (RingHom.id ℚ_[2]) (fun _ => rfl) hGal (fun _ _ => rfl)
    hGal hGal

lemma bc_phi (a : ℚ_[2]) (ha : a ≠ 0) (h : ℤ) (x : ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]) :
    (bcRankOne a ha h).phi x = a • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    simp [FilteredPhiNModule.baseChange, PhiNGModule.baseChange, PhiNGModule.baseChangeSemilinear,
      PhiNGModule.frobeniusSemilinear, rankOne]
    rw [← smul_eq_mul, TensorProduct.tmul_smul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

lemma bc_fil (a : ℚ_[2]) (ha : a ≠ 0) (h i : ℤ) : (bcRankOne a ha h).fil i = jumpFil h i := by
  have htop : Submodule.span ℚ_[2] (FilteredPhiNModule.baseChangeIncl (L₀ := ℚ_[2]) ℚ_[2] ℚ_[2]
      ℚ_[2] ℚ_[2] '' (⊤ : Submodule ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]))) = ⊤ := by
    rw [eq_top_iff, ← (bcRankOne a ha h).iSup_fil]
    exact iSup_le fun k => Submodule.span_mono (Set.image_mono le_top)
  change Submodule.span ℚ_[2] (FilteredPhiNModule.baseChangeIncl (L₀ := ℚ_[2]) ℚ_[2] ℚ_[2]
      ℚ_[2] ℚ_[2] '' (jumpFil h i : Submodule ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]))) = jumpFil h i
  rcases le_or_gt i h with hi | hi
  · rw [jumpFil_of_le hi, jumpFil_of_le hi]; exact htop
  · rw [jumpFil_of_lt hi, jumpFil_of_lt hi]; simp

/-- On the assembled base change: `L₀' ⊗ rankOne a h` is weakly admissible iff
`v(a) = h` (base change preserves `t_H` and `t_N`). -/
theorem isWeaklyAdmissible_baseChange_rankOne_iff (a : ℚ_[2]) (ha : a ≠ 0) (h : ℤ) :
    IsWeaklyAdmissible Padic.addValuation (bcRankOne a ha h) ↔ a.valuation = h := by
  have hV : finrank ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2])) = 1 :=
    (TensorProduct.lid ℚ_[2] _).finrank_eq.trans finrank_tensor_self
  have hfil : (bcRankOne a ha h).fil = jumpFil h := funext (bc_fil a ha h)
  have hD : tH (bcRankOne a ha h).fil ⊤ = h := by rw [hfil]; exact tH_jumpFil_top hV h
  have hN : ∀ (W : Submodule ℚ_[2] (ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]))
      (hW : ∀ d ∈ W, (bcRankOne a ha h).phi d ∈ W),
      tN Padic.addValuation ((bcRankOne a ha h).phi.restrict hW) =
        finrank ℚ_[2] W * a.valuation :=
    fun W hW => tN_smul_eq a ha _ (fun x => Subtype.ext (bc_phi a ha h x))
  have hN' : tN Padic.addValuation (bcRankOne a ha h).phi = a.valuation := by
    rw [tN_smul_eq a ha _ (bc_phi a ha h), finrank_tensor_self]; simp
  constructor
  · rintro ⟨-, h1, -⟩
    rw [hD, hN'] at h1
    exact h1.symm
  · intro hv
    refine ⟨fun d => isOpen_discrete _, by rw [hD, hN', hv], fun W hW _ _ => ?_⟩
    rw [hN W hW]
    have hW1 : finrank ℚ_[2] W ≤ 1 := finrank_tensor_self ▸ Submodule.finrank_le W
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hW1 with h0 | h1
    · obtain rfl := Submodule.finrank_eq_zero.1 h0
      rw [Submodule.baseChange_bot, tH_bot, finrank_bot]; simp
    · obtain rfl := Submodule.eq_top_of_finrank_eq (h1.trans finrank_tensor_self.symm)
      rw [Submodule.baseChange_top, hD, finrank_top, finrank_tensor_self, hv]; simp

/-- The base change of the monodromy example is still semi-stable without good reduction
(`N̂ = 1 ⊗ N ≠ 0`). -/
theorem baseChange_monodromyExample_semistable_not_goodReduction :
    (monodromyExample.baseChange (RingHom.id ℚ_[2]) (fun _ => rfl) hGal
        (fun _ _ => rfl)).IsSemistableOver ⊤ ∧
      ¬ (monodromyExample.baseChange (RingHom.id ℚ_[2]) (fun _ => rfl) hGal
        (fun _ _ => rfl)).HasGoodReductionOver ⊤ := by
  refine ⟨⟨fun d => isOpen_discrete _, fun g _ x => ?_⟩, ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp [PhiNGModule.baseChange, PhiNGModule.baseChangeSemilinear,
        PhiNGModule.frobeniusSemilinear, monodromyExample, trivAct]
      exact congrArg (· ⊗ₜ[ℚ_[2]] d) (g.commutes c)
    | add x y hx hy => rw [map_add, hx, hy]
  · rintro ⟨-, h⟩
    have := congrArg (TensorProduct.lid ℚ_[2] _)
      (LinearMap.congr_fun h ((1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] ((0 : ℚ_[2]), (1 : ℚ_[2]))))
    simp [PhiNGModule.baseChange, monodromyExample] at this

end FilteredPhiNModuleSanity
