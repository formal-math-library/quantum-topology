/-
The refinement of a frame by its levels.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.GoodFrame

/-!
# The refinement of a frame by its levels

A frame at the index `J`, read at the positions moved by the signed contents, spans a chain at the
neighbouring index.  When the order of the positions is kept, the coarse chain below it is the
chain of the frame.

## Main definitions

* `SkeinStructure.PlaneCurve.levelPosition`, `SkeinStructure.PlaneCurve.levelSpanAt`,
  `SkeinStructure.PlaneCurve.levelChain`.

## Main results

* `SkeinStructure.PlaneCurve.coarsen_levelChain`.
* `SkeinStructure.PlaneCurve.pow_comb_mem_levelSpanAt_iff`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The chain of shifted vectors at shifted positions is the chain itself above the vectors left
out. -/
theorem chainSpan_shift {L n D : ℕ} {C : Type*} {β : C → Fin L × Fin n → ℂ} {r : C → ℤ}
    (ε : C → ℕ) {u : ℤ} (h : ∀ p (q : ℕ), u ≤ q * D + r p → ε p ≤ q) :
    chainSpan L n D (fun p => (mulX L n ^ ε p) (β p)) (fun p => r p + ε p * D) u =
      chainSpan L n D β r u := by
  refine le_antisymm (chainSpan_le_iff.2 fun q p hq => ?_) (chainSpan_le_iff.2 fun q p hq => ?_)
  · rw [← Module.End.mul_apply, ← pow_add]
    exact pow_mem_chainSpan _ p (by push_cast; linarith)
  · have hε := h p q hq
    rw [← Nat.sub_add_cancel hε, pow_add, Module.End.mul_apply]
    exact pow_mem_chainSpan (β := fun p => (mulX L n ^ ε p) (β p)) (q - ε p) p
      (by rw [Nat.cast_sub hε]; linarith)

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D J l : ℕ} {σ : ℤ}

/-- The position of a cell moved by its signed content. -/
def levelPosition (μ : YoungDiagram) (D J : ℕ) (σ : ℤ) (p : μ.cells) : ℤ :=
  cellResidue D J p.1 + σ * content p.1

/-- The members of the chain of a frame at the moved positions. -/
def levelSpanAt (f : Polynomial (PowerSeries ℂ)) (μ : YoungDiagram) (D J l : ℕ) (σ : ℤ)
    (β : μ.cells → ChainWindow f l → ℂ) (u : ℤ) : Submodule ℂ (ChainWindow f l → ℂ) :=
  chainSpan (chainBound f.natDegree l) f.natDegree D β (levelPosition μ D J σ) u

/-- The chain of a frame at the moved positions. -/
def levelChain (f : Polynomial (PowerSeries ℂ)) (μ : YoungDiagram) (D J l : ℕ) (σ : ℤ)
    (β : μ.cells → ChainWindow f l → ℂ) : Submodule ℂ (Fin D × ChainWindow f l → ℂ) :=
  tupleSubspace fun u : Fin D => levelSpanAt f μ D J l σ β (u : ℕ)

variable {β : μ.cells → ChainWindow f l → ℂ}

/-- A position of a cell. -/
theorem dvd_position (hD : 0 < D) (q : ℤ) (p : μ.cells) :
    (D : ℤ) ∣ (q * D + cellResidue D J p.1) + J * content p.1 := by
  rw [add_assoc]
  exact dvd_add (dvd_mul_left _ _) (dvd_cellResidue_add hD _)

/-- Two contents are at distance at most `2 n`. -/
theorem abs_content_sub_le (hμ : μ.cells.card = f.natDegree) (p : μ.cells) {m : ℤ}
    (hm : |m| ≤ f.natDegree) : |m - content p.1| ≤ 2 * (f.natDegree : ℤ) := by
  have h := abs_content_lt_card p.2
  rw [hμ] at h
  rw [abs_le] at hm ⊢
  rw [abs_lt] at h
  omega

/-- A position below another stays below after moving. -/
theorem add_lt_of_position_lt (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) {V m : ℤ} (hm : |m| ≤ f.natDegree)
    (hV : (D : ℤ) ∣ V + J * m) (q : ℤ) (p : μ.cells) (h : q * D + cellResidue D J p.1 < V) :
    q * D + levelPosition μ D J σ p < V + σ * m := by
  have := hord (by rw [abs_sub_comm]; exact abs_content_sub_le hμ p hm) (dvd_position hD q p) hV h
  rw [levelPosition]
  linarith

/-- A position above another stays above after moving. -/
theorem add_lt_of_lt_position (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) {V m : ℤ} (hm : |m| ≤ f.natDegree)
    (hV : (D : ℤ) ∣ V + J * m) (q : ℤ) (p : μ.cells) (h : V < q * D + cellResidue D J p.1) :
    V + σ * m < q * D + levelPosition μ D J σ p := by
  have := hord (abs_content_sub_le hμ p hm) hV (dvd_position hD q p) h
  rw [levelPosition]
  linarith

/-- The moved residues lie in `(-D, D)`, and are positive where the residue is. -/
theorem levelPosition_bounds (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) (p : μ.cells) :
    -(D : ℤ) < levelPosition μ D J σ p ∧ levelPosition μ D J σ p < D ∧
      (0 < cellResidue D J p.1 → 0 < levelPosition μ D J σ p) := by
  have h0 : |(0 : ℤ)| ≤ f.natDegree := by simp
  have hlt := (cellResidue_bounds (J := J) hD p).2
  refine ⟨?_, ?_, fun hpos => ?_⟩
  · simpa using add_lt_of_lt_position hord hD hμ (V := -(D : ℤ)) h0 (by simp) 0 p
      (by have := (cellResidue_bounds (J := J) hD p).1; omega)
  · simpa using add_lt_of_position_lt hord hD hμ (V := (D : ℤ)) h0 (by simp) 0 p
      (by simpa using hlt)
  · simpa using add_lt_of_lt_position hord hD hμ (V := 0) h0 (by simp) 0 p (by simpa using hpos)

/-- The members of the periodic extension of a refined chain. -/
theorem periodic_levelChain (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) (u : ℕ) :
    periodic (chainBound f.natDegree l) f.natDegree D
        (fun v => (levelChain f μ D J l σ β).map (LinearMap.funLeft ℂ ℂ (Prod.mk v))) u =
      levelSpanAt f μ D J l σ β (u : ℤ) := by
  simp only [levelChain, map_funLeft_tupleSubspace, levelSpanAt]
  exact periodic_chainSpan hD (fun p => (levelPosition_bounds hord hD hμ p).2.1) u

/-- The members above the position `V` lie above its moves. -/
theorem frameSpan_le_levelSpanAt (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) {V m : ℤ} (hm : |m| ≤ f.natDegree)
    (hV : (D : ℤ) ∣ V + J * m) :
    frameSpan f μ D J l β (V + 1) ≤ levelSpanAt f μ D J l σ β (V + σ * m + 1) :=
  chainSpan_le_iff.2 fun q p hq => pow_mem_chainSpan q p
    (add_lt_of_lt_position hord hD hμ hm hV q p (Int.lt_iff_add_one_le.2 hq))

/-- The members above a moved position lie above the position. -/
theorem levelSpanAt_le_frameSpan (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) {V m W : ℤ} (hm : |m| ≤ f.natDegree)
    (hV : (D : ℤ) ∣ V + J * m) (hW : V + σ * m ≤ W) :
    levelSpanAt f μ D J l σ β W ≤ frameSpan f μ D J l β V := by
  refine chainSpan_le_iff.2 fun q p hq => pow_mem_chainSpan q p (not_lt.1 fun hlt => ?_)
  have := add_lt_of_position_lt hord hD hμ hm hV q p hlt
  linarith

/-- **The coarse chain below a refined chain** is the chain of the frame. -/
theorem coarsen_levelChain (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree)
    (hker : LinearMap.ker (mulX (chainBound f.natDegree l) f.natDegree) ≤
      frameSpan f μ D J l β D) :
    coarsen f μ D J l σ (levelChain f μ D J l σ β) = frameChain f μ D J l β := by
  refine congrArg tupleSubspace (funext fun v => ?_)
  have hsup : (⨆ (q : ℕ) (p : μ.cells) (_ : (v : ℕ) ≤ q * D + cellResidue D J p.1),
      periodic (chainBound f.natDegree l) f.natDegree D
        (fun u => (levelChain f μ D J l σ β).map (LinearMap.funLeft ℂ ℂ (Prod.mk u)))
        ((D : ℤ) + q * D + cellResidue D J p.1 + σ * content p.1).toNat) =
      frameSpan f μ D J l β ((v : ℕ) + D) := by
    have hnn : ∀ (q : ℕ) (p : μ.cells),
        0 ≤ (D : ℤ) + q * D + cellResidue D J p.1 + σ * content p.1 := fun q p => by
      have h := (levelPosition_bounds hord hD hμ p).1
      rw [levelPosition] at h
      have : (0 : ℤ) ≤ (q : ℤ) * D := by positivity
      omega
    refine le_antisymm (iSup_le fun q => iSup_le fun p => iSup_le fun hqp => ?_)
      (chainSpan_le_iff.2 fun q p hq => ?_)
    · rw [periodic_levelChain hord hD hμ, Int.toNat_of_nonneg (hnn q p)]
      refine (levelSpanAt_le_frameSpan hord hD hμ (V := ((q : ℤ) + 1) * D + cellResidue D J p.1)
        (m := content p.1) ?_ (dvd_position hD _ p) (le_of_eq (by ring))).trans
        (chainSpan_anti ?_)
      · have := abs_content_lt_card p.2
        rw [hμ] at this
        omega
      · have : ((v : ℕ) : ℤ) ≤ (q : ℤ) * D + cellResidue D J p.1 := by exact_mod_cast hqp
        linarith
    · rcases q with _ | q
      · have := (cellResidue_bounds (J := J) hD p).2
        simp only [Nat.cast_zero, zero_mul, zero_add] at hq
        omega
      refine Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem
        (by push_cast at hq; exact_mod_cast (show ((v : ℕ) : ℤ) ≤ q * D + cellResidue D J p.1 by
          linarith)) ?_))
      rw [periodic_levelChain hord hD hμ, Int.toNat_of_nonneg (hnn q p)]
      exact pow_mem_chainSpan _ p (le_of_eq (by rw [levelPosition]; push_cast; ring))
  rw [hsup, frameSpan, chainSpan_add_period fun p => by
    have := (cellResidue_bounds (J := J) hD p).2
    omega, Submodule.comap_map_eq, sup_eq_left.2 (hker.trans (chainSpan_anti (by omega)))]
  rfl

/-- **Membership of leading parts.** The product with `x ^ q`, `q ≤ 1`, of a combination at one
residue lies in a moved member exactly when its cells have the levels for it. -/
theorem pow_comb_mem_levelSpanAt_iff (hβ : IsFrame f μ D J l β)
    (hD : 0 < D) (hJ : J ≤ D) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree) {q v : ℕ} (hq : q ≤ 1) (hv : v < D) {w : μ.cells → ℂ}
    (hw : w ∈ gradePiece (frameDegree μ D J) (v : ZMod D)) (t : ℤ) :
    (mulX (chainBound f.natDegree l) f.natDegree ^ q) (Fintype.linearCombination ℂ β w) ∈
        levelSpanAt f μ D J l σ β ((q * D + v : ℕ) + t) ↔
      ∀ p : μ.cells, w p ≠ 0 → t ≤ σ * content p.1 := by
  classical
  have hpos : ∀ p : μ.cells, w p ≠ 0 →
      levelPosition μ D J σ p = v + σ * content p.1 := fun p hp => by
    rw [levelPosition, not_ne_iff.1 fun h => hp ((mem_gradePiece_natCast_iff hD hv).1 hw p h)]
  refine ⟨fun hmem p₀ hp₀ => not_lt.1 fun hlt => hp₀ ?_, fun h => pow_comb_mem_chainSpan
    fun p hp => by rw [hpos p hp]; push_cast; linarith [h p hp]⟩
  set L := chainBound f.natDegree l
  set W : ℤ := ((q * D + v : ℕ) : ℤ) + t
  -- the member in the first two periods
  let M : Submodule ℂ (ChainWindow f l → ℂ) :=
    Submodule.span ℂ (β '' {p | W ≤ levelPosition μ D J σ p}) ⊔
      (Submodule.span ℂ (β '' {p | W ≤ D + levelPosition μ D J σ p})).map (mulX L f.natDegree) ⊔
      frameSpan f μ D J l β (2 * D)
  have hle : levelSpanAt f μ D J l σ β W ≤ M := chainSpan_le_iff.2 fun k p hk => by
    rcases k with _ | _ | k
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span ⟨p, by simpa using hk, by simp⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        ⟨β p, Submodule.subset_span ⟨p, by simpa using hk, rfl⟩, by simp [L]⟩)
    · refine Submodule.mem_sup_right (pow_mem_chainSpan _ p ?_)
      have := (cellResidue_bounds (J := J) hD p).1
      have : (0 : ℤ) ≤ (k : ℤ) * D := by positivity
      push_cast
      linarith
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hle hmem)
  obtain ⟨y₀, hy₀, y₁, ⟨y₁, hy₁, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a₀, ha₀, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hy₀
  obtain ⟨a₁, ha₁, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hy₁
  have hcomb : ∀ a : μ.cells →₀ ℂ, Finsupp.linearCombination ℂ β a =
      Fintype.linearCombination ℂ β a := fun a => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.linearCombination_apply]
  simp only [hcomb] at hyz
  have hker := hβ.ker_le hD hJ hn hμ
  have hz' : z ∈ (frameSpan f μ D J l β D).map (mulX L f.natDegree) := by
    rw [frameSpan, ← chainSpan_add_period fun p => by
      have := (cellResidue_bounds (J := J) hD p).2
      omega, ← two_mul]
    exact hz
  obtain ⟨z, hz₀, rfl⟩ := hz'
  have hind : ∀ a : μ.cells → ℂ,
      Fintype.linearCombination ℂ β a ∈ frameSpan f μ D J l β D → a = 0 := fun a ha =>
    eq_zero_of_sum_smul_mem_chainSpan (chainBound_pos _ _) ((Fintype.card_coe μ.cells).trans hμ)
      (fun p => cellResidue_bounds hD p) hker (by rwa [← Fintype.linearCombination_apply])
  have hxD : ∀ u ∈ frameSpan f μ D J l β 0,
      mulX L f.natDegree u ∈ frameSpan f μ D J l β D := fun u hu => by
    have := map_pow_chainSpan_le 1 _ (Submodule.mem_map_of_mem hu)
    simpa [frameSpan] using this
  have hmem0 : ∀ a : μ.cells → ℂ,
      Fintype.linearCombination ℂ β a ∈ frameSpan f μ D J l β 0 := fun a => by
    simpa [frameSpan] using pow_comb_mem_chainSpan (L := L) (β := β)
      (r := fun p => (cellResidue D J p.1 : ℤ)) (q := 0) (a := a) (T := (0 : ℤ)) (D := D)
      fun p _ => by simp
  have hle0 : frameSpan f μ D J l β D ≤ frameSpan f μ D J l β 0 := chainSpan_anti (by omega)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with rfl | rfl
  · have h0 : w - ⇑a₀ = 0 := hind _ <| by
      rw [map_sub]
      simp only [pow_zero, Module.End.one_apply] at hyz
      rw [← hyz, add_assoc, add_sub_cancel_left, ← map_add]
      exact hxD _ (add_mem (hmem0 _) (hle0 hz₀))
    have h1 := (Finsupp.mem_supported ℂ a₀).1 ha₀
      (Finsupp.mem_support_iff.2 fun h => hp₀ ((sub_eq_zero.1 (congrFun h0 p₀)).trans h))
    rw [Set.mem_ofPred_eq, hpos p₀ hp₀] at h1
    simp only [W] at h1
    push_cast at h1
    linarith
  · simp only [pow_one] at hyz
    rw [add_assoc, ← map_add] at hyz
    have ha0 : (⇑a₀ : μ.cells → ℂ) = 0 := hind _ <| by
      rw [eq_sub_of_add_eq hyz, ← map_sub]
      exact hxD _ (sub_mem (hmem0 _) (add_mem (hmem0 _) (hle0 hz₀)))
    rw [ha0, map_zero, zero_add] at hyz
    have h0 : w - ⇑a₁ = 0 := hind _ <| by
      rw [map_sub]
      have hd : Fintype.linearCombination ℂ β w - (Fintype.linearCombination ℂ β ⇑a₁ + z) ∈
          LinearMap.ker (mulX L f.natDegree) := by
        rw [LinearMap.mem_ker, map_sub, hyz, sub_self]
      have := add_mem (hker hd) hz₀
      rwa [show ∀ x y z : ChainWindow f l → ℂ, x - (y + z) + z = x - y from
        fun x y z => by abel] at this
    have h1 := (Finsupp.mem_supported ℂ a₁).1 ha₁
      (Finsupp.mem_support_iff.2 fun h => hp₀ ((sub_eq_zero.1 (congrFun h0 p₀)).trans h))
    rw [Set.mem_ofPred_eq, hpos p₀ hp₀] at h1
    simp only [W] at h1
    push_cast at h1
    linarith

end SkeinStructure.PlaneCurve

end
