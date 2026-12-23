/-
A tight lifted regluing has no sheet on its points.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.KeptOutside
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingValue
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SheetChains

/-!
# No sheet on the points

Suppose that the points of a regluing carry a sheet, and give the lifted segments its values.
The changes of the segments of value one across the faces and the chains of the tetrahedra close
up; moved into the first copy, the chains close up the changes of the kept layer.  So the curves
where the kept layer ends are finite: on an infinite one the two sums differ by one.  Then both
closed chains bound finite weights.  At the translates of a kept name outside all finite sides
both weights are zero, but their sums over the translates differ by one.

## Main definitions

* `NormalSurfaces.Haken.Naming.Regluing.valueWeight`, `visitWeight`: the weights of the segments
  of value one and of the kept pieces in the first copy.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.not_exists_sheet`: there is no sheet.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- The counts of chains add. -/
theorem sideCount_add_sum {ι : Type*} (c : Fin 3 → CellFlag x × ℕ → ZMod 2) (s : Finset ι)
    (d : ι → Fin 3 → CellFlag x × ℕ → ZMod 2) (k : Fin 3) (y : CellFlag x) :
    N.sideCount (c + ∑ i ∈ s, d i) k y = N.sideCount c k y + ∑ i ∈ s, N.sideCount (d i) k y := by
  simp only [sideCount, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

namespace Regluing

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} (hκ : ∀ f, κ f * κ (g.partner f) = 1)
  {u : τ → Fin 4 → ZMod 2} {R : N.Regluing u}
  {c : Bool × CellFlag (liftCoordinates G x) × ℕ → G}

/-- Sums over all translates do not see translations. -/
private theorem finsum_sum_mul (𝒯 : Finset (τ × G)) (F : τ × G → G → ZMod 2)
    (hF : ∀ T ∈ 𝒯, (Function.support (F T)).Finite) :
    ∑ᶠ k, ∑ T ∈ 𝒯, F T (T.2 * k) = ∑ᶠ k, ∑ T ∈ 𝒯, F T k := by
  rw [finsum_sum_comm 𝒯 (fun k T => F T (T.2 * k)) fun T hT =>
      ((hF T hT).preimage (mul_right_injective T.2).injOn :),
    finsum_sum_comm 𝒯 (fun k T => F T k) hF]
  exact Finset.sum_congr rfl fun T _ => finsum_comp_equiv (Equiv.mulLeft T.2) (f := F T)

/-- The curves where the lifted kept layer ends go to such curves. -/
theorem mem_keptEnds_translate (k : G) (p : CellFlag (liftCoordinates G x) × ℕ)
    (h : translateRegion k p ∈ (R.lift hκ).keptEnds) : p ∈ (R.lift hκ).keptEnds :=
  ⟨(N.isTrace_translate hκ k p).1 h.1, h.2⟩

open scoped Classical in
/-- The segments of value one at the points and at the middles of the arcs. -/
noncomputable def valueWeight (R : N.Regluing u)
    (c : Bool × CellFlag (liftCoordinates G x) × ℕ → G) (m : Fin 3)
    (y : CellFlag (liftCoordinates G x)) : ZMod 2 :=
  if m = 2 then 0 else (N.lift hκ).nameValue ((R.lift hκ).markValue c false 1) m y

open scoped Classical in
/-- The kept pieces of the first copy. -/
noncomputable def visitWeight (R : N.Regluing u) (m : Fin 3)
    (y : CellFlag (liftCoordinates G x)) : ZMod 2 :=
  if m = 2 ∧ y.tetrahedron.2 = 1 then
    (N.lift hκ).nameValue (fun p => if (R.lift hκ).mem false p = true then 1 else 0) 2 y
  else 0

/-- The change of the end or of the face stays in the tetrahedron. -/
theorem tetrahedron_flips (j : Fin 3) (hj : j ≠ 2) (y : CellFlag x) :
    (flips g hx j y).tetrahedron = y.tetrahedron := by
  obtain rfl | rfl := (by decide : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1) j hj
  · rfl
  · rw [(flips_apply y).2.1]
    exact tetrahedron_flagAt y.edge _ _ _ y.index y.index_lt_edgeCount

/-- The two cells at a side, for the weights with nothing on the pieces. -/
theorem sum_erase_eq (F : Fin 3 → ZMod 2) (h : F 2 = 0) :
    (∑ m ∈ Finset.univ.erase 0, F m) + ∑ m ∈ Finset.univ.erase 1, F m =
      ∑ m ∈ Finset.univ.erase 2, F m := by
  rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide]
  simp [h, add_comm]

/-- The kept pieces of the first copy are a weight. -/
theorem visitWeight_inv (m j : Fin 3) (hj : j ≠ m) (y : CellFlag (liftCoordinates G x)) :
    R.visitWeight hκ m (flips (liftGluing g κ hκ) (lift_matching hκ hx) j y) =
      R.visitWeight hκ m y := by
  unfold visitWeight
  by_cases hm : m = 2
  · subst hm
    rw [tetrahedron_flips j hj, nameValue_flips (fun p q h => by rw [(R.lift hκ).patch false p q h])
      hj]
  · simp [hm]

/-- The kept pieces of the first copy are finitely many. -/
theorem finite_visitWeight [Finite τ] (m : Fin 3) :
    (Function.support (R.visitWeight hκ m)).Finite :=
  (Set.finite_range fun φ : CellFlag x => liftFlag φ (1 : G)).subset fun y hy => by
    by_cases h : m = 2 ∧ y.tetrahedron.2 = 1
    · exact ⟨flagBelow y, eq_of_flagBelow rfl h.2.symm⟩
    · exact absurd (if_neg h) hy

variable (hc : (R.lift hκ).IsSegmentValue c)
  (heq : ∀ k ℓ p, c (ℓ, translateRegion k p) = k * c (ℓ, p))

include hc in
/-- The segments of value one are a weight. -/
theorem valueWeight_inv (m j : Fin 3) (hj : j ≠ m) (y : CellFlag (liftCoordinates G x)) :
    R.valueWeight hκ c m (flips (liftGluing g κ hκ) (lift_matching hκ hx) j y) =
      R.valueWeight hκ c m y := by
  classical
  unfold valueWeight
  by_cases hm : m = 2
  · simp [hm]
  rw [if_neg hm, if_neg hm, nameValue, nameValue]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      m = 0 ∧ j = 1 ∨ m = 0 ∧ j = 2 ∨ m = 1 ∧ j = 0 ∨ m = 1 ∧ j = 2 := by revert m j; decide
  · rw [(flips_apply y).2.1]
    exact hc.markValue_sideFlip false 1 y
  · rw [(flips_apply y).2.2]
    show _ = (R.lift hκ).markValue c false 1 (y, flagHeight (N.lift hκ).point y)
    rw [show flagHeight ((N.lift hκ).names (cellName 0))
        ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) y) =
        flagHeight (N.lift hκ).point y from ((N.lift hκ).flagHeight_arc_sheetFlip y).2]
    exact hc.markValue_sheetFlip false 1 (surrounds_self y (N.lift hκ).arc (N.lift hκ).point).2
  · rw [(flips_apply y).1]
    exact hc.markValue_endFlip false 1 y
  · rw [(flips_apply y).2.2]
    show _ = (R.lift hκ).markValue c false 1 (y, flagHeight (N.lift hκ).arc y)
    rw [show flagHeight ((N.lift hκ).names (cellName 1))
        ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) y) =
        flagHeight (N.lift hκ).arc y from ((N.lift hκ).flagHeight_arc_sheetFlip y).1]
    exact hc.markValue_sheetFlip false 1 (surrounds_self y (N.lift hκ).arc (N.lift hκ).point).1

include heq in
/-- The segments of value one at names are finitely many. -/
theorem finite_valueWeight [Finite τ] :
    {y | ∃ m, R.valueWeight hκ c m y ≠ 0}.Finite := by
  classical
  refine ((finite_markValue (R := R) hκ heq).image Prod.fst).subset ?_
  rintro y ⟨m, hm⟩
  unfold valueWeight at hm
  by_cases h : m = 2
  · exact absurd (if_pos h) hm
  · rw [if_neg h] at hm
    exact ⟨(y, _), ⟨(N.lift hκ).isRegion_flagHeight _ y, hm⟩, rfl⟩

/-- The changes across the faces, side by side. -/
theorem sideCount_valueChain (j : Fin 3) (y : CellFlag (liftCoordinates G x)) :
    (N.lift hκ).sideCount (R.valueChain hκ c) j y =
      if j = 2 then ∑ m ∈ Finset.univ.erase j, R.valueWeight hκ c m y else 0 := by
  classical
  by_cases hj : j = 2
  · subst hj
    rw [if_pos rfl, Finset.sum_congr rfl fun m hm =>
      show R.valueWeight hκ c m y = _ from if_neg (Finset.ne_of_mem_erase hm), ← sideCount_change]
    exact Finset.sum_congr rfl fun v _ => by simp [valueChain]
  · rw [if_neg hj]
    exact Finset.sum_eq_zero fun v _ => if_neg fun e => hj e.1

open scoped Classical in
/-- The changes of the kept layer in the first copy, side by side. -/
theorem sideCount_visitChain (j : Fin 3) (y : CellFlag (liftCoordinates G x)) :
    (N.lift hκ).sideCount (R.visitChain hκ) j y =
      if j ≠ 2 ∧ y.tetrahedron.2 = 1 then ∑ m ∈ Finset.univ.erase j,
        (N.lift hκ).nameValue (fun p => if (R.lift hκ).mem false p = true then 1 else 0) m y
      else 0 := by
  by_cases h : j ≠ 2 ∧ y.tetrahedron.2 = 1
  · rw [if_pos h, ← sideCount_change]
    exact Finset.sum_congr rfl fun v _ => by simp [visitChain, h]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun v _ => if_neg fun e => h ⟨e.2.1, e.1⟩

include heq in
open scoped Classical in
/-- Over each kept name below one segment has value one. -/
theorem sum_valueWeight_translate {m : Fin 3} (hm : m ≠ 2) (𝒯 : Finset (τ × G))
    (h𝒯 : ∀ y, R.valueWeight hκ c m y ≠ 0 → y.tetrahedron ∈ 𝒯)
    {y : CellFlag (liftCoordinates G x)} (hy : y.tetrahedron.2 = 1) :
    ∑ T ∈ 𝒯 with y.tetrahedron.1 = T.1, R.valueWeight hκ c m (Haken.translate T.2 y) =
      (N.lift hκ).nameValue (fun p => if (R.lift hκ).mem false p = true then 1 else 0) m y := by
  set v := flagHeight ((N.lift hκ).names (cellName m)) y with hv
  have hval : ∀ k : G, R.valueWeight hκ c m (Haken.translate k y) =
      if (R.lift hκ).mem false (y, v) = true ∧ k * c (false, y, v) = 1 then 1 else 0 := fun k => by
    rw [valueWeight, if_neg hm, nameValue, N.flagHeight_translate hκ, ← hv, markValue]
    refine if_congr (and_congr Iff.rfl ?_) rfl rfl
    rw [show (Haken.translate k y, v) = translateRegion k (y, v) from rfl, heq]
  show _ = if (R.lift hκ).mem false (y, v) = true then 1 else 0
  simp only [hval]
  by_cases hm' : (R.lift hκ).mem false (y, v) = true
  · set k₀ := (c (false, y, v))⁻¹ with hk₀
    have hmem : (y.tetrahedron.1, k₀) ∈ 𝒯 := by
      have h := h𝒯 (Haken.translate k₀ y)
        (by rw [hval, if_pos ⟨hm', inv_mul_cancel _⟩]; exact one_ne_zero)
      rwa [tetrahedron_translate, hy, mul_one] at h
    rw [if_pos hm', Finset.sum_eq_single (y.tetrahedron.1, k₀),
      if_pos ⟨hm', inv_mul_cancel _⟩]
    · exact fun T hT hne => if_neg fun e =>
        hne (Prod.ext (Finset.mem_filter.1 hT).2.symm (mul_eq_one_iff_eq_inv.1 e.2))
    · exact fun h => absurd
        (Finset.mem_filter (p := fun T : τ × G => y.tetrahedron.1 = T.1).2 ⟨hmem, rfl⟩) h
  · rw [if_neg hm']
    exact Finset.sum_eq_zero fun T _ => if_neg fun e => hm' e.1

variable (hsurf : IsExactSurface (endPerm (liftCoordinates G x))
    (TetrahedralGluing.sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)))

include hc heq hsurf in
/-- **With values the curves where the kept layer ends are finite.** -/
theorem finite_traceClass_of_value [Finite τ] (hT : (R.lift hκ).IsTight)
    (p : CellFlag (liftCoordinates G x) × ℕ) (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hj : jumpsIn ((R.lift hκ).mem false) p) : ((N.lift hκ).traceClass p).Finite := by
  classical
  by_contra hinf
  obtain ⟨q, hpq, hq⟩ := exists_crossesSide_of_infinite hp hinf
  have hjq : jumpsIn ((R.lift hκ).mem false) q := ((R.lift hκ).jumpsIn_congr hpq false).1 hj
  let 𝒯 := ((finite_markedEnds (R := R) hκ heq).image fun r => r.1.tetrahedron).toFinset
  have h𝒯 : ∀ r ∈ R.markedEnds hκ c, r.1.tetrahedron ∈ 𝒯 := fun r hr =>
    (Set.Finite.mem_toFinset _).2 ⟨r, hr, rfl⟩
  choose w hw hwe using fun T => exists_endChain hκ hc hT hsurf T
  have key : ∀ {C : Fin 3 → CellFlag (liftCoordinates G x) × ℕ → ZMod 2},
      (N.lift hκ).IsTraceChain (R.lift hκ).keptEnds C → (∀ r, chainEnds C r = 0) →
        ∀ k, C 2 (translateRegion k q) = 0 := by
    intro C hC h0 k
    obtain ⟨S, hS, -, -, hstep, hmem⟩ := hC.exists_curves_of_cycle h0
    by_contra hne
    have hk : (N.lift hκ).CrossesKind 2 (translateRegion k q) :=
      (crossesKind_translate hκ k 2 q).2 hq
    refine hinf ((hS.preimage (translateRegion_injective k).injOn).subset fun r hr => ?_)
    exact (mem_iff_of_traceSetoid hstep (N.traceSetoid_translate hκ k
      (Setoid.trans' _ (Setoid.symm' _ hpq) hr))).1 ((hmem 2 _ hk).1 hne)
  have h₀ := key ((isTraceChain_valueChain hκ hc heq).add
      (IsTraceChain.sum 𝒯 fun T _ => hw T))
    (chainEnds_valueChain_add hκ hc 𝒯 h𝒯 hwe)
  have h₁ := key ((isTraceChain_visitChain hκ).add (IsTraceChain.sum 𝒯 fun T _ =>
      (hw T).translate hκ T.2 (mem_keptEnds_translate hκ T.2)))
    (chainEnds_visitChain_add hκ heq 𝒯 h𝒯 hwe)
  simp only [Pi.add_apply, Finset.sum_apply] at h₀ h₁
  set a := c (false, traceSide q (presentSide ((R.lift hκ).mem false) q)) with ha
  have hval : ∀ k, R.valueChain hκ c 2 (translateRegion k q) = if k = a⁻¹ then 1 else 0 :=
    fun k => by
      rw [valueChain_eq hκ hc]
      refine if_congr ⟨fun h => ?_, fun h => ⟨rfl, (crossesKind_translate hκ k 2 q).2 hq, hjq, ?_⟩⟩
        rfl rfl
      · have e := h.2.2.2
        rw [value_translateRegion hκ heq] at e
        exact mul_eq_one_iff_eq_inv.1 e
      · rw [value_translateRegion hκ heq, h, inv_mul_cancel]
  have hsupp : ∀ T ∈ 𝒯, (Function.support fun k => w T 2 (translateRegion k q)).Finite :=
    fun T _ => Set.Finite.subset (((hw T).finite.image Prod.snd).preimage
      (f := fun k => translateRegion k q) fun k _ l _ h => mul_right_cancel
        (congrArg (fun r : CellFlag (liftCoordinates G x) × ℕ => r.1.tetrahedron.2) h))
      fun k hk => ⟨(2, _), hk, rfl⟩
  have e := finsum_sum_mul 𝒯 (fun T k => w T 2 (translateRegion k q)) hsupp
  refine one_ne_zero (α := ZMod 2) ?_
  calc (1 : ZMod 2) = ∑ᶠ k, R.valueChain hκ c 2 (translateRegion k q) := by
        rw [finsum_eq_single _ a⁻¹ fun k hk => (hval k).trans (if_neg hk), hval, if_pos rfl]
    _ = ∑ᶠ k, ∑ T ∈ 𝒯, w T 2 (translateRegion k q) :=
        finsum_congr fun k => CharTwo.add_eq_zero.1 (h₀ k)
    _ = ∑ᶠ k, ∑ T ∈ 𝒯, w T 2 (translateRegion (T.2 * k) q) := e.symm
    _ = 0 := by
        refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
        have h := h₁ k
        rw [show R.visitChain hκ 2 (translateRegion k q) = 0 from if_neg fun e => e.2.1 rfl,
          zero_add] at h
        simpa only [translateRegion_mul] using h

variable (hinf : ∀ φ : CellFlag (liftCoordinates G x),
    {ψ | flagSetoid (endPerm (liftCoordinates G x))
      (TetrahedralGluing.sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) φ ψ}.Infinite)
  (hsc : IsFlipSimplyConnected ![endPerm (liftCoordinates G x),
      TetrahedralGluing.sidePerm (liftCoordinates G x),
      (liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)])

include hc heq hsc in
open scoped Classical in
/-- **The weight of one tetrahedron.** -/
theorem exists_tetrahedronWeight [Finite τ] {T : τ × G}
    {w : Fin 3 → CellFlag (liftCoordinates G x) × ℕ → ZMod 2}
    (hw : (N.lift hκ).IsTraceChain (R.lift hκ).keptEnds w)
    (hwe : ∀ r, chainEnds w r = if r.1.tetrahedron = T ∧ r ∈ R.markedEnds hκ c then 1 else 0) :
    ∃ U, IsSideWeight (flips (liftGluing g κ hκ) (lift_matching hκ hx))
      (fun j y => (N.lift hκ).sideCount w j y + if y.tetrahedron = T ∧ j ≠ 2 then
        ∑ m ∈ Finset.univ.erase j, R.valueWeight hκ c m y else 0) U := by
  set L := flips (liftGluing g κ hκ) (lift_matching hκ hx)
  refine exists_isSideWeight (L := L) (fun j y => ?_) (fun j y => ?_) hsc _ ?_ (fun j y => ?_)
    fun y => ?_
  · fin_cases j
    exacts [((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).invol₀ y,
      ((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).invol₁ y,
      ((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).invol₂ y]
  · fin_cases j
    exacts [((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).ne₀ y,
      ((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).ne₁ y,
      ((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).ne₂ y]
  · refine (hw.finite_sideCount.union
      (Set.finite_univ.prod (finite_valueWeight (R := R) hκ heq))).subset fun i hi => ?_
    by_contra hne
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_or,
      not_exists, not_not] at hne
    exact hi (by simp [hne.1, hne.2])
  · refine congrArg₂ (· + ·) (hw.sideCount_flip j y) ?_
    by_cases hj : j = 2
    · simp [hj]
    rw [tetrahedron_flips j hj y, Finset.sum_congr rfl fun m hm =>
      valueWeight_inv hκ hc m j (Finset.ne_of_mem_erase hm).symm y]
  · rw [Finset.sum_add_distrib, sum_sideCount]
    by_cases hy : y.tetrahedron = T
    · rw [show ∀ F : Fin 3 → ZMod 2, (∑ j, if y.tetrahedron = T ∧ j ≠ 2 then F j else 0) =
          F 0 + F 1 from fun F => by simp [Fin.sum_univ_three, hy],
        sum_erase_eq (fun m => R.valueWeight hκ c m y) (if_pos rfl)]
      have e := sideCount_valueChain (c := c) (R := R) hκ 2 y
      rw [if_pos rfl] at e
      rw [← e, sideCount, Finset.sum_congr rfl fun v _ => show chainEnds w (y, v) = _ from
        (hwe (y, v)).trans ((if_congr (and_iff_right hy) rfl rfl).trans
          ((if_congr (and_iff_right rfl).symm rfl rfl).trans (valueChain_eq hκ hc 2 (y, v)).symm))]
      exact CharTwo.add_self_eq_zero _
    · rw [Finset.sum_eq_zero fun v _ => (hwe (y, v)).trans (if_neg fun e => hy e.1), zero_add]
      exact Finset.sum_eq_zero fun j _ => if_neg fun e => hy e.1

include hc heq in
open scoped Classical in
/-- The weights of the tetrahedra close up the segments of value one. -/
theorem isSideWeight_value [Finite τ] (𝒯 : Finset (τ × G))
    (h𝒯 : ∀ i y, R.valueWeight hκ c i y ≠ 0 → y.tetrahedron ∈ 𝒯)
    {w : τ × G → Fin 3 → CellFlag (liftCoordinates G x) × ℕ → ZMod 2}
    {U : τ × G → Fin 3 → CellFlag (liftCoordinates G x) → ZMod 2}
    (hU : ∀ T ∈ 𝒯, IsSideWeight (flips (liftGluing g κ hκ) (lift_matching hκ hx))
      (fun j y => (N.lift hκ).sideCount (w T) j y + if y.tetrahedron = T ∧ j ≠ 2 then
        ∑ m ∈ Finset.univ.erase j, R.valueWeight hκ c m y else 0) (U T)) :
    IsSideWeight (flips (liftGluing g κ hκ) (lift_matching hκ hx))
      ((N.lift hκ).sideCount (R.valueChain hκ c + ∑ T ∈ 𝒯, w T))
      (R.valueWeight hκ c + ∑ T ∈ 𝒯, U T) := by
  have h₁ : IsSideWeight (flips (liftGluing g κ hκ) (lift_matching hκ hx))
      (fun j y => ∑ i ∈ Finset.univ.erase j, R.valueWeight hκ c i y) (R.valueWeight hκ c) :=
    ⟨valueWeight_inv hκ hc, fun i => (finite_valueWeight (R := R) hκ heq).subset
      fun y hy => ⟨i, hy⟩, fun _ _ => rfl⟩
  have h := h₁.add (IsSideWeight.sum 𝒯 hU)
  refine ⟨h.inv, h.finite, fun j y => (h.sides j y).trans ?_⟩
  rw [sideCount_add_sum, sideCount_valueChain]
  simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
  by_cases hj : j = 2
  · simp [hj]
  · rw [if_neg hj, zero_add, add_comm (∑ T ∈ 𝒯, (N.lift hκ).sideCount (w T) j y), ← add_assoc]
    have hY : (∑ i ∈ Finset.univ.erase j, R.valueWeight hκ c i y) =
        ∑ T ∈ 𝒯, if y.tetrahedron = T ∧ j ≠ 2 then
          ∑ i ∈ Finset.univ.erase j, R.valueWeight hκ c i y else 0 := by
      simp only [hj, ne_eq, not_false_eq_true, and_true, Finset.sum_ite_eq]
      by_cases hy : y.tetrahedron ∈ 𝒯
      · rw [if_pos hy]
      · rw [if_neg hy]
        exact Finset.sum_eq_zero fun i _ => by_contra fun h => hy (h𝒯 i y h)
    rw [← hY, CharTwo.add_self_eq_zero, zero_add]

include heq in
open scoped Classical in
/-- Moved into the first copy, the segments of value one are the kept layer there. -/
theorem sum_tetrahedronWeight (𝒯 : Finset (τ × G))
    (h𝒯 : ∀ i y, R.valueWeight hκ c i y ≠ 0 → y.tetrahedron ∈ 𝒯) (j : Fin 3)
    (y : CellFlag (liftCoordinates G x)) :
    (∑ T ∈ 𝒯, if (Haken.translate T.2 y).tetrahedron = T ∧ j ≠ 2 then
        ∑ m ∈ Finset.univ.erase j, R.valueWeight hκ c m (Haken.translate T.2 y) else 0) =
      (∑ m ∈ Finset.univ.erase j, R.visitWeight hκ m y) +
        (N.lift hκ).sideCount (R.visitChain hκ) j y := by
  rw [sideCount_visitChain]
  by_cases h : j ≠ 2 ∧ y.tetrahedron.2 = 1
  · obtain ⟨hj, hy⟩ := h
    have hcond : ∀ T : τ × G, ((Haken.translate T.2 y).tetrahedron = T ∧ j ≠ 2) ↔
        y.tetrahedron.1 = T.1 := fun T => by
      simp [tetrahedron_translate, hy, hj, Prod.ext_iff]
    simp only [hcond, ← Finset.sum_filter]
    rw [if_pos ⟨hj, hy⟩, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m = 2
    · subst hm
      rw [visitWeight, if_pos ⟨rfl, hy⟩, CharTwo.add_self_eq_zero]
      exact Finset.sum_eq_zero fun T _ => if_pos rfl
    · rw [visitWeight, if_neg fun e => hm e.1, zero_add,
        sum_valueWeight_translate hκ heq hm 𝒯 (h𝒯 m) hy]
  · have hT : ∀ T : τ × G, ¬ ((Haken.translate T.2 y).tetrahedron = T ∧ j ≠ 2) := fun T e =>
      h ⟨e.2, mul_eq_left.1 (congrArg Prod.snd e.1 :)⟩
    rw [if_neg h, add_zero]
    refine (Finset.sum_eq_zero fun T _ => if_neg (hT T)).trans
      (Finset.sum_eq_zero fun m hm => if_neg fun e => h ⟨fun hj => ?_, e.2⟩).symm
    exact Finset.ne_of_mem_erase hm (e.1.trans hj.symm)

include heq in
open scoped Classical in
/-- Moved into the first copy they close up the kept pieces there. -/
theorem isSideWeight_visit [Finite τ] (𝒯 : Finset (τ × G))
    (h𝒯 : ∀ i y, R.valueWeight hκ c i y ≠ 0 → y.tetrahedron ∈ 𝒯)
    {w : τ × G → Fin 3 → CellFlag (liftCoordinates G x) × ℕ → ZMod 2}
    {U : τ × G → Fin 3 → CellFlag (liftCoordinates G x) → ZMod 2}
    (hU : ∀ T ∈ 𝒯, IsSideWeight (flips (liftGluing g κ hκ) (lift_matching hκ hx))
      (fun j y => (N.lift hκ).sideCount (w T) j y + if y.tetrahedron = T ∧ j ≠ 2 then
        ∑ m ∈ Finset.univ.erase j, R.valueWeight hκ c m y else 0) (U T)) :
    IsSideWeight (flips (liftGluing g κ hκ) (lift_matching hκ hx))
      ((N.lift hκ).sideCount
        (R.visitChain hκ + ∑ T ∈ 𝒯, fun j p => w T j (translateRegion T.2 p)))
      (R.visitWeight hκ + ∑ T ∈ 𝒯, fun i y => U T i (Haken.translate T.2 y)) := by
  have h₁ : IsSideWeight (flips (liftGluing g κ hκ) (lift_matching hκ hx))
      (fun j y => ∑ i ∈ Finset.univ.erase j, R.visitWeight hκ i y) (R.visitWeight hκ) :=
    ⟨visitWeight_inv hκ, finite_visitWeight hκ, fun _ _ => rfl⟩
  have hmove : ∀ T ∈ 𝒯, IsSideWeight (flips (liftGluing g κ hκ) (lift_matching hκ hx))
      (fun j y => (N.lift hκ).sideCount (w T) j (Haken.translate T.2 y) +
        if (Haken.translate T.2 y).tetrahedron = T ∧ j ≠ 2 then
          ∑ m ∈ Finset.univ.erase j, R.valueWeight hκ c m (Haken.translate T.2 y) else 0)
      (fun i y => U T i (Haken.translate T.2 y)) := fun T hT =>
    ⟨fun i j hij y =>
      (congrArg (U T i) (flips_translate hκ (hx := hx) T.2 j y).symm).trans
        ((hU T hT).inv i j hij _),
      fun i => ((hU T hT).finite i).preimage (translate_injective T.2).injOn,
      fun j y => (hU T hT).sides j (Haken.translate T.2 y)⟩
  have h := h₁.add (IsSideWeight.sum 𝒯 hmove)
  refine ⟨h.inv, h.finite, fun j y => (h.sides j y).trans ?_⟩
  rw [sideCount_add_sum]
  simp only [sideCount_translate, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
  rw [sum_tetrahedronWeight hκ heq 𝒯 h𝒯 j y,
    add_left_comm (∑ T ∈ 𝒯, (N.lift hκ).sideCount (w T) j (Haken.translate T.2 y)), ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add, add_comm]

include hsurf hinf hsc in
/-- A weight closing up kept ends is zero outside. -/
theorem weight_eq_zero_of_isOutside {C : Fin 3 → CellFlag (liftCoordinates G x) × ℕ → ZMod 2}
    {W : Fin 3 → CellFlag (liftCoordinates G x) → ZMod 2}
    (hC : (N.lift hκ).IsTraceChain (R.lift hκ).keptEnds C) (h0 : ∀ r, chainEnds C r = 0)
    (hW : IsSideWeight (flips (liftGluing g κ hκ) (lift_matching hκ hx))
      ((N.lift hκ).sideCount C) W) {m : Fin 3} {ψ : CellFlag (liftCoordinates G x)}
    (hout : ∀ k, (R.lift hκ).IsOutside
      (translateRegion k (ψ, flagHeight ((N.lift hκ).names (cellName m)) ψ))) (k : G) :
    W m (Haken.translate k ψ) = 0 := by
  obtain ⟨S, f, hS, hSJ, hstep, hf, hfw⟩ := exists_isSideWeight_of_cycle hsurf hsc hC h0
  rw [hW.unique hinf hfw, nameValue, N.flagHeight_translate hκ]
  exact if_neg (Bool.not_eq_true _ ▸ hout k S f hS (fun p hp => hSJ hp) hstep hf)

include hc heq hsurf hinf hsc in
/-- Values of a tight lifted regluing with a kept layer are contradictory. -/
theorem false_of_segmentValue [Finite τ] (hT : (R.lift hκ).IsTight)
    (hkept : ∃ r, N.IsRegion r.1 r.2 ∧ R.mem false r = true) : False := by
  classical
  obtain ⟨s, ψ, hb, hout⟩ := exists_keptHeight_outside hκ hinf hsurf hsc hT hkept
    (finite_traceClass_of_value hκ hc heq hsurf hT)
  obtain ⟨m, rfl⟩ : ∃ m, cellName m = s :=
    ⟨cellName s, (by decide : ∀ s : Fin 3, cellName (cellName s) = s) s⟩
  set U₁ := R.valueWeight hκ c with hU₁
  set V := R.visitWeight hκ with hV
  let 𝒯 := (((finite_markedEnds (R := R) hκ heq).image fun r => r.1.tetrahedron).union
    ((finite_valueWeight (R := R) hκ heq).image fun y => y.tetrahedron)).toFinset
  have h𝒯 : ∀ r ∈ R.markedEnds hκ c, r.1.tetrahedron ∈ 𝒯 := fun r hr =>
    (Set.Finite.mem_toFinset _).2 (Or.inl ⟨r, hr, rfl⟩)
  have hU₁𝒯 : ∀ i y, U₁ i y ≠ 0 → y.tetrahedron ∈ 𝒯 := fun i y hy =>
    (Set.Finite.mem_toFinset _).2 (Or.inr ⟨y, ⟨i, hy⟩, rfl⟩)
  choose w hw hwe using fun T => exists_endChain hκ hc hT hsurf T
  choose U hU using fun T => exists_tetrahedronWeight hκ hc heq hsc (hw T) (hwe T)
  have hW₀ := isSideWeight_value hκ hc heq 𝒯 hU₁𝒯 fun T _ => hU T
  have hW₁ := isSideWeight_visit hκ heq 𝒯 hU₁𝒯 fun T _ => hU T
  have e₀ := weight_eq_zero_of_isOutside hκ hsurf hinf hsc
    ((isTraceChain_valueChain hκ hc heq).add
      (IsTraceChain.sum 𝒯 fun T _ => hw T))
    (chainEnds_valueChain_add hκ hc 𝒯 h𝒯 hwe) hW₀ hout
  have e₁ := weight_eq_zero_of_isOutside hκ hsurf hinf hsc
    ((isTraceChain_visitChain hκ).add (IsTraceChain.sum 𝒯 fun T _ =>
      (hw T).translate hκ T.2 (mem_keptEnds_translate hκ T.2)))
    (chainEnds_visitChain_add hκ heq 𝒯 h𝒯 hwe) hW₁ hout
  simp only [Pi.add_apply, Finset.sum_apply] at e₀ e₁
  have hsum : ∑ᶠ k, U₁ m (Haken.translate k ψ) = ∑ᶠ k, V m (Haken.translate k ψ) := by
    rw [finsum_congr fun k => CharTwo.add_eq_zero.1 (e₀ k),
      finsum_congr fun k => CharTwo.add_eq_zero.1 (e₁ k)]
    simp only [← translate_mul]
    refine (finsum_sum_mul 𝒯 (fun T k => U T m (Haken.translate k ψ)) fun T _ => ?_).symm
    refine ((hU T).finite m).preimage (f := fun k => Haken.translate k ψ) fun k _ l _ h => ?_
    exact mul_right_cancel
      (congrArg (fun y : CellFlag (liftCoordinates G x) => y.tetrahedron.2) h)
  refine one_ne_zero (α := ZMod 2) ?_
  set v := flagHeight ((N.lift hκ).names (cellName m)) ψ with hv
  have hmem : ∀ k, (R.lift hκ).mem false (Haken.translate k ψ, v) = true := fun _ => hb
  by_cases hm : m = 2
  · subst hm
    have hU0 : ∀ k, U₁ 2 (Haken.translate k ψ) = 0 := fun k => if_pos rfl
    have hV0 : ∀ k, k ≠ ψ.tetrahedron.2⁻¹ → V 2 (Haken.translate k ψ) = 0 := fun k hk =>
      if_neg fun e => hk (mul_eq_one_iff_eq_inv.1 e.2)
    rw [finsum_eq_zero_of_forall_eq_zero hU0, finsum_eq_single _ _ hV0] at hsum
    rw [hsum, hV, visitWeight, if_pos ⟨rfl, inv_mul_cancel _⟩, nameValue,
      N.flagHeight_translate hκ, ← hv, if_pos (hmem _)]
  · have hval : ∀ k, U₁ m (Haken.translate k ψ) = if k * c (false, ψ, v) = 1 then 1 else 0 :=
      fun k => by
        rw [hU₁, valueWeight, if_neg hm, nameValue, N.flagHeight_translate hκ, ← hv, markValue]
        refine if_congr ((and_iff_right (hmem k)).trans ?_) rfl rfl
        rw [show (Haken.translate k ψ, v) = translateRegion k (ψ, v) from rfl, heq]
    have hV0 : ∀ k, V m (Haken.translate k ψ) = 0 := fun k => if_neg fun e => hm e.1
    rw [finsum_eq_zero_of_forall_eq_zero hV0,
      finsum_eq_single _ (c (false, ψ, v))⁻¹ fun k hk => (hval k).trans (if_neg fun e =>
        hk (mul_eq_one_iff_eq_inv.1 e))] at hsum
    rwa [hval, if_pos (inv_mul_cancel _)] at hsum

omit hc heq in
include hsurf hinf hsc in
/-- **A regluing with a tight lift and a kept layer has no sheet on its points.** -/
theorem not_exists_sheet [Finite τ] {e : Perm R.Node} (he : R.IsPairing e)
    (hT : (R.lift hκ).IsTight) (hkept : ∃ r, N.IsRegion r.1 r.2 ∧ R.mem false r = true) :
    ¬ ∃ V : R.Node → G, (∀ m, V (e m) = V m) ∧ (∀ m, V (R.sidePerm m) = V m) ∧
      ∀ m, V (R.sheetPerm m) = V m * κ (m.1.2.tetrahedron, m.1.2.face) := by
  rintro ⟨V, hVe, hside, hsheet⟩
  obtain ⟨c, hc, heq⟩ := he.exists_segmentValue hκ hVe hside hsheet
  exact false_of_segmentValue hκ hc heq hsurf hinf hsc hT hkept

end Regluing

end NormalSurfaces.Haken.Naming
