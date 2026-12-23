/-
The chains of a flag over one ideal at the last index of the sweep.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.LastPositions
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Orbit.Pieces
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Levels
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.FrameBasic
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.LevelFlags
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.TupleComponent

/-!
# Chains over one ideal

At `t = (D - 1) / D` a chain lies over one ideal `W`: the member of degree `u` is `x ^ (n - 1)`
times the preimage of the level `u` of a flag of `W / x W` for `u ≤ n`, and `x ^ n` times that of
the level `u - D` above.  The ideal and the flag are read back from the chain by preimages.

## Main definitions

* `SkeinStructure.PlaneCurve.lastChain`: the chain of a flag over an ideal.
* `SkeinStructure.PlaneCurve.lastIdeal`, `SkeinStructure.PlaneCurve.lastFlag`: the inverse.

## Main results

* `SkeinStructure.PlaneCurve.lastIdeal_lastChain`, `SkeinStructure.PlaneCurve.lastFlag_lastChain`.
-/

open Set Module Matrix

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {n L L' : ℕ} {μ : YoungDiagram}

/-- A vector of a short window in a longer one, with zeros above. -/
def extendLevel (n L L' : ℕ) : (Fin L' × Fin n → ℂ) →ₗ[ℂ] Fin L × Fin n → ℂ :=
  LinearMap.pi fun p => if h : (p.1 : ℕ) < L' then LinearMap.proj (⟨p.1, h⟩, p.2) else 0

/-- A vector extended by zeros restricts to itself. -/
theorem restrictLevel_extendLevel (h : L' ≤ L) (v : Fin L' × Fin n → ℂ) :
    restrictLevel n h (extendLevel n L L' v) = v := by
  funext p
  simp [restrictLevel_apply, extendLevel, p.1.isLt]

/-- The vectors killed by `x ^ e` lie above the short window. -/
theorem ker_mulX_pow_le_ker_restrictLevel (h : L' ≤ L) {e : ℕ} (he : L' + e ≤ L) :
    LinearMap.ker (mulX L n ^ e) ≤ LinearMap.ker (restrictLevel n h) := by
  intro v hv
  refine LinearMap.mem_ker.2 (funext fun p => ?_)
  have hp := p.1.isLt
  have hz := congrFun (LinearMap.mem_ker.1 hv) (⟨p.1 + e, by omega⟩, p.2)
  rw [mulX_pow_apply, if_pos (by simp only; omega)] at hz
  rw [restrictLevel_apply, Pi.zero_apply]
  rw [Pi.zero_apply] at hz
  refine Eq.trans (congrArg (fun a => v (a, p.2)) (Fin.ext ?_)) hz
  simp

/-- The union of the members of a flag of content at least `c`. -/
def flagLevel (μ : YoungDiagram) (P : Submodule ℂ (μ.cells × Fin n → ℂ)) (c : ℤ) :
    Submodule ℂ (Fin n → ℂ) :=
  ⨆ (q : μ.cells) (_ : c ≤ content q.1), P.map (LinearMap.funLeft ℂ ℂ (Prod.mk q))

/-- The level of the flag in the degree `u`. -/
def lastLevel (n D u : ℕ) : ℤ :=
  if u ≤ n then (u : ℤ) else (u : ℤ) - D

/-- The power of `x` in the degree `u`. -/
def lastShift (n u : ℕ) : ℕ :=
  if u ≤ n then n - 1 else n

/-- The preimage in the long window of the part of `W` whose class lies in `U`. -/
def lastLift (h : L' ≤ L) (W : Submodule ℂ (Fin L' × Fin n → ℂ))
    (φ : Matrix (Fin n) (Fin L' × Fin n) ℂ) (U : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (Fin L × Fin n → ℂ) :=
  (W ⊓ U.comap φ.toLin').comap (restrictLevel n h)

/-- The chain of a flag over an ideal. -/
def lastChain (h : L' ≤ L) (D : ℕ) (W : Submodule ℂ (Fin L' × Fin n → ℂ))
    (φ : Matrix (Fin n) (Fin L' × Fin n) ℂ) (P : Submodule ℂ (μ.cells × Fin n → ℂ)) :
    Submodule ℂ (Fin D × (Fin L × Fin n) → ℂ) :=
  tupleSubspace fun u : Fin D =>
    (lastLift h W φ (flagLevel μ P (lastLevel n D u))).map (mulX L n ^ lastShift n u)

/-- The member of degree `u` of a chain. -/
def chainMember (D : ℕ) (P : Submodule ℂ (Fin D × (Fin L × Fin n) → ℂ)) (u : ℕ) :
    Submodule ℂ (Fin L × Fin n → ℂ) :=
  if h : u < D then flagMember (⟨u, h⟩ : Fin D) P else ⊥

/-- The ideal under a chain. -/
def lastIdeal (D L' : ℕ) (P : Submodule ℂ (Fin D × (Fin L × Fin n) → ℂ)) :
    Submodule ℂ (Fin L' × Fin n → ℂ) :=
  (chainMember D P (n + 1)).comap ((mulX L n ^ n) ∘ₗ extendLevel n L L')

/-- The flag of a chain, in the frame `g` of its ideal. -/
def lastFlag (μ : YoungDiagram) (D : ℕ) (g : Matrix (Fin L' × Fin n) (Fin n) ℂ)
    (P : Submodule ℂ (Fin D × (Fin L × Fin n) → ℂ)) : Submodule ℂ (μ.cells × Fin n → ℂ) :=
  tupleSubspace fun q : μ.cells =>
    (chainMember D P (cellResidue D (D - 1) q.1)).comap
      ((mulX L n ^ lastShift n (cellResidue D (D - 1) q.1)) ∘ₗ extendLevel n L L' ∘ₗ g.toLin')

/-- The member of degree `u` of a tuple is its component. -/
theorem chainMember_tupleSubspace {D u : ℕ} (F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ))
    (hu : u < D) : chainMember D (tupleSubspace F) u = F ⟨u, hu⟩ := by
  rw [chainMember, dif_pos hu, flagMember_tupleSubspace]

/-- The levels of a flag given by a basis. -/
theorem flagLevel_tupleSubspace (b : Basis μ.cells ℂ (Fin n → ℂ)) (c : ℤ) :
    flagLevel μ (tupleSubspace fun q : μ.cells => levelSpan μ 1 b (1 * content q.1)) c =
      levelSpan μ 1 b c := by
  simp only [flagLevel, map_funLeft_tupleSubspace]
  refine le_antisymm (iSup₂_le fun q hq => levelSpan_anti b (by simpa using hq))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem
    (by simpa only [Set.mem_ofPred_eq, one_mul] using hq) (mem_levelSpan_self b le_rfl))

/-- The preimage of a member of a chain over an ideal in the short window. -/
theorem extend_mem_map_lastLift_iff (h : L' ≤ L) {W : Submodule ℂ (Fin L' × Fin n → ℂ)}
    {φ : Matrix (Fin n) (Fin L' × Fin n) ℂ} (U : Submodule ℂ (Fin n → ℂ)) {e : ℕ}
    (he : L' + e ≤ L) (w : Fin L' × Fin n → ℂ) :
    (mulX L n ^ e) (extendLevel n L L' w) ∈ (lastLift h W φ U).map (mulX L n ^ e) ↔
      w ∈ W ∧ φ *ᵥ w ∈ U := by
  have hmem : ∀ v, v ∈ lastLift h W φ U ↔
      restrictLevel n h v ∈ W ∧ φ *ᵥ restrictLevel n h v ∈ U := fun v => Iff.rfl
  refine ⟨?_, fun hw => Submodule.mem_map_of_mem ((hmem _).2 (by
    rw [restrictLevel_extendLevel]; exact hw))⟩
  rintro ⟨s, hs, he'⟩
  have hr := ker_mulX_pow_le_ker_restrictLevel h he
    (show s - extendLevel n L L' w ∈ _ by rw [LinearMap.mem_ker, map_sub, he', sub_self])
  rw [LinearMap.mem_ker, map_sub, restrictLevel_extendLevel, sub_eq_zero] at hr
  exact hr ▸ (hmem s).1 hs

variable {D : ℕ}

/-- Above every content the level is everything. -/
theorem levelSpan_eq_top {V : Type} [AddCommGroup V] [Module ℂ V] (b : Basis μ.cells ℂ V) {c : ℤ}
    (h : ∀ p : μ.cells, c ≤ 1 * content p.1) : levelSpan μ 1 b c = ⊤ := by
  rw [levelSpan, show {p : μ.cells | c ≤ 1 * content p.1} = univ from eq_univ_of_forall h,
    image_univ, b.span_eq]

/-- The level of the residue of a cell is its content. -/
theorem lastLevel_cellResidue (hn : μ.cells.card ≤ n) (hD : 2 * n + 2 ≤ D) {p : ℕ × ℕ}
    (hp : p ∈ μ.cells) : lastLevel n D (cellResidue D (D - 1) p) = content p := by
  have hc := abs_lt.1 (abs_content_lt_card hp)
  have hr := cellResidue_last (D := D) (by omega) hp
  rw [lastLevel]
  split_ifs at hr ⊢ <;> omega

/-- The ideal is read back from its chains. -/
theorem lastIdeal_lastChain (h : L' ≤ L) (hL : L' + n ≤ L) (hD : n + 1 < D)
    (hn : μ.cells.card ≤ n) (hD' : 2 * n + 2 ≤ D) (W : Submodule ℂ (Fin L' × Fin n → ℂ))
    (φ : Matrix (Fin n) (Fin L' × Fin n) ℂ) (b : Basis μ.cells ℂ (Fin n → ℂ)) :
    lastIdeal D L' (lastChain h D W φ
      (tupleSubspace fun q : μ.cells => levelSpan μ 1 b (1 * content q.1))) = W := by
  ext w
  rw [lastIdeal, Submodule.mem_comap, lastChain, chainMember_tupleSubspace _ hD,
    LinearMap.comp_apply, lastShift, if_neg (by simp), lastLevel, if_neg (by simp),
    extend_mem_map_lastLift_iff h _ hL, flagLevel_tupleSubspace, levelSpan_eq_top b fun p => ?_]
  · simp
  · have := abs_lt.1 (abs_content_lt_card p.2)
    simp only [one_mul]
    omega

/-- The flag is read back from its chain. -/
theorem lastFlag_lastChain (h : L' ≤ L) (hL : L' + n ≤ L) (hn : μ.cells.card ≤ n)
    (hD : 2 * n + 2 ≤ D) (W : Submodule ℂ (Fin L' × Fin n → ℂ))
    {g : Matrix (Fin L' × Fin n) (Fin n) ℂ} {φ : Matrix (Fin n) (Fin L' × Fin n) ℂ}
    (hg : ∀ z, g *ᵥ z ∈ W) (hφ : φ * g = 1) (b : Basis μ.cells ℂ (Fin n → ℂ)) :
    lastFlag μ D g (lastChain h D W φ
        (tupleSubspace fun q : μ.cells => levelSpan μ 1 b (1 * content q.1))) =
      tupleSubspace fun q : μ.cells => levelSpan μ 1 b (1 * content q.1) := by
  refine congrArg tupleSubspace (funext fun q => ?_)
  ext z
  have hs : lastShift n (cellResidue D (D - 1) q.1) ≤ n := by
    rw [lastShift]
    split <;> omega
  rw [Submodule.mem_comap, lastChain, chainMember_tupleSubspace _
    (cellResidue_lt (by omega) q.1), LinearMap.comp_apply, LinearMap.comp_apply,
    extend_mem_map_lastLift_iff h _ (by simp only; omega), flagLevel_tupleSubspace,
    lastLevel_cellResidue hn hD q.2, one_mul, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hφ,
    Matrix.one_mulVec]
  exact and_iff_right (hg z)

end SkeinStructure.PlaneCurve

end
