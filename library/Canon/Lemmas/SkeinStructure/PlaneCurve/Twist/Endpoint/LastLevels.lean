/-
The members of the chains over one ideal, level by level.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.LastChains
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.CutSwap
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Start.Chains

/-!
# Levels over an ideal

The lifts of the levels of a flag of `W / x W` to the long window grow by lifts of the vectors of
each content, the lift of zero is `x` times that of everything, and their multiples by `x ^ e`
lose the dimension of the kernel of `x ^ e`.

## Main results

* `SkeinStructure.PlaneCurve.finrank_map_lastLift`: the dimensions.
* `SkeinStructure.PlaneCurve.lastLift_levelSpan_eq_sup`: one step in the levels.
* `SkeinStructure.PlaneCurve.map_lastLift_bot`: the lift of zero.
-/

open Set Module Matrix

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {n L L' e : ℕ} {W : Submodule ℂ (Fin L' × Fin n → ℂ)}
  {φ : Matrix (Fin n) (Fin L' × Fin n) ℂ} {U : Submodule ℂ (Fin n → ℂ)}

/-- A period up is one multiple of `x`. -/
theorem periodic_add_self {D : ℕ} (F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ)) {u : ℕ}
    (hu : u < D) :
    periodic L n D F (u + D) = (periodic L n D F u).map (mulX L n) := by
  rw [periodic_lt F hu]
  simp only [periodic, dif_pos (Nat.zero_lt_of_lt hu), Nat.add_mod_right, Nat.mod_eq_of_lt hu,
    Nat.add_div_right u (Nat.zero_lt_of_lt hu), Nat.div_eq_of_lt hu, Nat.zero_add, pow_one]

/-- Membership in the lift of a level. -/
theorem mem_lastLift {h : L' ≤ L} {v : Fin L × Fin n → ℂ} :
    v ∈ lastLift h W φ U ↔ restrictLevel n h v ∈ W ∧ φ *ᵥ restrictLevel n h v ∈ U :=
  Iff.rfl

/-- The lift is monotone in the level. -/
theorem lastLift_mono (h : L' ≤ L) {U' : Submodule ℂ (Fin n → ℂ)} (hU : U ≤ U') :
    lastLift h W φ U ≤ lastLift h W φ U' :=
  Submodule.comap_mono (inf_le_inf_left _ (Submodule.comap_mono hU))

/-- The kernel of a power of `x` lies in every lift. -/
theorem ker_pow_le_lastLift (h : L' ≤ L) (he : L' + e ≤ L) :
    LinearMap.ker (mulX L n ^ e) ≤ lastLift h W φ U := fun v hv => by
  have hr := LinearMap.mem_ker.1 (ker_mulX_pow_le_ker_restrictLevel h he hv)
  rw [mem_lastLift, hr, Matrix.mulVec_zero]
  exact ⟨zero_mem _, zero_mem _⟩

/-- The kernel of `x ^ e` has dimension `e n`. -/
theorem finrank_ker_mulX_pow (he : e ≤ L) :
    finrank ℂ (LinearMap.ker (mulX L n ^ e)) = e * n := by
  have hker : LinearMap.ker (mulX L n ^ e) =
      LinearMap.ker (restrictLevel n (show L - e ≤ L by omega)) := by
    refine le_antisymm (ker_mulX_pow_le_ker_restrictLevel _ (by omega)) fun v hv => ?_
    refine LinearMap.mem_ker.2 (funext fun p => ?_)
    rw [mulX_pow_apply, Pi.zero_apply]
    split_ifs with hp
    · exact congrFun (LinearMap.mem_ker.1 hv) (⟨p.1 - e, by have := p.1.isLt; omega⟩, p.2)
    · rfl
  have h := (restrictLevel n (show L - e ≤ L by omega)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (restrictLevel_surjective _), finrank_top,
    finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  rw [hker]
  have : (L - e) * n + e * n = L * n := by rw [← Nat.add_mul, Nat.sub_add_cancel he]
  omega

/-- **The dimension of a member over an ideal.** -/
theorem finrank_map_lastLift (h : L' ≤ L) (he : L' + e ≤ L)
    {g : Matrix (Fin L' × Fin n) (Fin n) ℂ} (hg : ∀ z, g *ᵥ z ∈ W) (hφ : φ * g = 1) :
    finrank ℂ ((lastLift h W φ U).map (mulX L n ^ e)) + n + e * n + L' * n =
      finrank ℂ W + finrank ℂ U + L * n := by
  have h₁ := finrank_map_add_finrank_ker (mulX L n ^ e)
    (ker_pow_le_lastLift (W := W) (φ := φ) (U := U) h he)
  have h₂ := finrank_comap_restrictLevel h (W ⊓ U.comap φ.toLin')
  rw [finrank_ker_mulX_pow (by omega)] at h₁
  have hgu : ∀ z, φ *ᵥ (g *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, hφ, Matrix.one_mulVec]
  have hS := (φ.toLin'.domRestrict (W ⊓ U.comap φ.toLin')).finrank_range_add_finrank_ker
  have hW := (φ.toLin'.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hS hW
  have hrS : (W ⊓ U.comap φ.toLin').map φ.toLin' = U := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_right) fun z hz => ?_
    exact ⟨g *ᵥ z, ⟨hg z, by simpa [hgu] using hz⟩, by simp [hgu]⟩
  have hrW : W.map φ.toLin' = ⊤ := eq_top_iff.2 fun z _ => ⟨g *ᵥ z, hg z, by simp [hgu]⟩
  have hkS : finrank ℂ ((LinearMap.ker φ.toLin').comap (W ⊓ U.comap φ.toLin').subtype) =
      finrank ℂ ((LinearMap.ker φ.toLin').comap W.subtype) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
      ← Submodule.finrank_map_subtype_eq W, Submodule.map_comap_subtype, inf_assoc,
      inf_eq_right.2 (show LinearMap.ker φ.toLin' ≤ U.comap φ.toLin' from LinearMap.ker_le_comap _)]
  rw [hrS, hkS] at hS
  rw [hrW, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin] at hW
  have hS' : finrank ℂ U + finrank ℂ ((LinearMap.ker φ.toLin').comap W.subtype) =
      finrank ℂ ↥(W ⊓ U.comap φ.toLin') := hS
  have h₁' : finrank ℂ ↥((lastLift h W φ U).map (mulX L n ^ e)) + e * n =
      finrank ℂ ↥((W ⊓ U.comap φ.toLin').comap (restrictLevel n h)) := h₁
  have h₂' : finrank ℂ ↥((W ⊓ U.comap φ.toLin').comap (restrictLevel n h)) + L' * n =
      finrank ℂ ↥(W ⊓ U.comap φ.toLin') + L * n := h₂
  have hW' : n + finrank ℂ ((LinearMap.ker φ.toLin').comap W.subtype) = finrank ℂ W := hW
  linarith

variable {μ : YoungDiagram}

/-- **One step in the levels.** The lift of a level is that of the next one and the lifts of the
vectors of its content. -/
theorem lastLift_levelSpan_eq_sup (h : L' ≤ L) (b : Basis μ.cells ℂ (Fin n → ℂ))
    {s : μ.cells → Fin L × Fin n → ℂ} (hs : ∀ p, restrictLevel n h (s p) ∈ W)
    (hφs : ∀ p, φ *ᵥ restrictLevel n h (s p) = b p) (c : ℤ) :
    lastLift h W φ (levelSpan μ 1 b c) =
      Submodule.span ℂ (s '' {p | content p.1 = c}) ⊔
        lastLift h W φ (levelSpan μ 1 b (c + 1)) := by
  refine le_antisymm (fun v hv => ?_) (sup_le ?_ (lastLift_mono h (levelSpan_anti b (by omega))))
  · obtain ⟨hvW, hvU⟩ := mem_lastLift.1 hv
    let π := φ.toLin' ∘ₗ restrictLevel n h
    have hsplit : levelSpan μ 1 b c = Submodule.span ℂ (π '' (s '' {p | content p.1 = c})) ⊔
        levelSpan μ 1 b (c + 1) := by
      have hset : {p : μ.cells | c ≤ 1 * content p.1} =
          {p | content p.1 = c} ∪ {p | c + 1 ≤ 1 * content p.1} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_union, one_mul]
        omega
      rw [levelSpan, hset, image_union, Submodule.span_union, image_image]
      simp only [π, LinearMap.comp_apply, Matrix.toLin'_apply, hφs]
      rfl
    rw [hsplit, Submodule.span_image] at hvU
    obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, hxy⟩ := Submodule.mem_sup.1 hvU
    have hxW : restrictLevel n h x ∈ W :=
      (Submodule.span_le.2 (Set.image_subset_iff.2 fun p _ => hs p) :
        Submodule.span ℂ (s '' {p | content p.1 = c}) ≤ W.comap (restrictLevel n h)) hx
    refine Submodule.mem_sup.2 ⟨x, hx, v - x, mem_lastLift.2 ⟨?_, ?_⟩, add_sub_cancel _ _⟩
    · rw [map_sub]
      exact sub_mem hvW hxW
    · rw [map_sub, Matrix.mulVec_sub, ← hxy]
      simpa [π] using hy
  · rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    exact mem_lastLift.2 ⟨hs p, hφs p ▸ mem_levelSpan_self b (by simpa using hp.ge)⟩

section Ideal

variable {f : Polynomial (PowerSeries ℂ)} {l L : ℕ}
  {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)}
  {g : Matrix (Fin (l + 1) × Fin f.natDegree) (Fin f.natDegree) ℂ}
  {φ : Matrix (Fin f.natDegree) (Fin (l + 1) × Fin f.natDegree) ℂ}
  {a : End ℂ (Fin f.natDegree → ℂ)} {η : Dual ℂ (Fin f.natDegree → ℂ)}

/-- **The lift of zero** is `x` times the lift of everything. -/
theorem lastLift_bot (hW : W ∈ idealSubspaces f l) (hF : IdealFrame f l W g φ a η)
    (h : l + 1 ≤ L) :
    lastLift h W φ ⊥ = (lastLift h W φ ⊤).map (mulX L f.natDegree) := by
  refine le_antisymm (fun v hv => ?_) ?_
  · obtain ⟨hvW, hv0⟩ := mem_lastLift.1 hv
    obtain ⟨w, hw, hwv⟩ := (hF.map_eq_zero_iff _ hvW).1 (by simpa using hv0)
    have hker : v - mulX L f.natDegree (extendLevel f.natDegree L (l + 1) w) ∈
        LinearMap.ker (restrictLevel f.natDegree h) := by
      rw [LinearMap.mem_ker, map_sub, restrictLevel_mulX, restrictLevel_extendLevel, hwv, sub_self]
    obtain ⟨u, hu, huv⟩ := ker_restrictLevel_succ_le h hker
    refine ⟨extendLevel f.natDegree L (l + 1) w + u, mem_lastLift.2 ⟨?_, trivial⟩, by
      rw [map_add, huv]; abel⟩
    rw [map_add, restrictLevel_extendLevel]
    refine add_mem hw (ker_mulX_le hW.1 hW.2.2 (LinearMap.mem_ker.2 (funext fun p => ?_)))
    rw [mulX, LinearMap.pi_apply, Pi.zero_apply]
    split_ifs with hp
    · exact congrFun (LinearMap.mem_ker.1 hu) (⟨p.1 - 1, by have := p.1.isLt; omega⟩, p.2)
    · rfl
  · rintro _ ⟨s, hs, rfl⟩
    refine mem_lastLift.2 ⟨?_, ?_⟩
    · rw [restrictLevel_mulX]
      exact hW.1 hs.1
    · rw [restrictLevel_mulX, Submodule.mem_bot]
      exact (hF.map_eq_zero_iff _ (hW.1 hs.1)).2 (Submodule.mem_map_of_mem hs.1)

/-- In the shifted members, the lift of zero is one step above that of everything. -/
theorem map_lastLift_bot (hW : W ∈ idealSubspaces f l) (hF : IdealFrame f l W g φ a η)
    (h : l + 1 ≤ L) (e : ℕ) :
    (lastLift h W φ ⊥).map (mulX L f.natDegree ^ e) =
      (lastLift h W φ ⊤).map (mulX L f.natDegree ^ (e + 1)) := by
  rw [lastLift_bot hW hF h, ← Submodule.map_comp, pow_succ, Module.End.mul_eq_comp]

end Ideal

end SkeinStructure.PlaneCurve

end
