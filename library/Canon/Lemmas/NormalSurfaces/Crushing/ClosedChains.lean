/-
The central cells on closed chains as truncated triangles times lines.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.ChainSpots

/-!
# The regions of closed chains

Every prism of a closed chain is the product of a truncated triangle and an interval by its flags,
and consecutive products agree at their ends.  So the line times the truncated triangle covers the
region of the chain, a unit of the line being one turn, and two points have one image exactly when
they differ by turns and the relabelling of these turns.

## Main definitions and results

* `NormalSurfaces.IsCentralData.chainMap`, `NormalSurfaces.chainRegion`.
* `NormalSurfaces.IsCentralData.continuousOn_chainMap`,
  `NormalSurfaces.IsCentralData.image_chainMap`, `NormalSurfaces.IsCentralData.chainMap_eq_iff`.
* `NormalSurfaces.IsCentralData.image_chainMap_sides`: horizontal part and strips.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {q : τ → Option (Fin 3)}
  {x : τ × Fin 10 → ℕ} {η ε : ℝ}

variable (g q x η ε) in
/-- The prisms along the chain through a face. -/
def chainRegion (p : τ × Fin 4) : Set g.space :=
  {z | ∃ (m : ℤ) (y : stdSimplex ℝ (Fin 4)),
    y ∈ centralPrism x η ε ((chainShift g q ^ m) p).1 (faceKind q ((chainShift g q ^ m) p))
        ((chainShift g q ^ m) p).2 ∧
      Quot.mk g.Glued ⟨((chainShift g q ^ m) p).1, y⟩ = z}

namespace IsCentralData

variable (H : IsCentralData g q x η ε)
include H

variable (p : τ × Fin 4)

/-- The piece of the chain map over the step `m`. -/
noncomputable def chainPiece (m : ℤ) (z : (Fin 3 → ℝ) × ℝ) : g.space :=
  Quot.mk g.Glued ⟨((chainShift g q ^ m) p).1, H.prismSpot ((chainShift g q ^ m) p)
    (hexCoord p.2 (chainWalk g q p m).2 z.1 (chainPeriod g q p * z.2 - m))⟩

/-- The map of a truncated triangle times a line to the chain, one unit being one turn. -/
noncomputable def chainMap (z : (Fin 3 → ℝ) × ℝ) : g.space :=
  H.chainPiece p ⌊(chainPeriod g q p : ℝ) * z.2⌋ z

variable {p}

/-- Consecutive pieces agree at their common end. -/
theorem chainPiece_succ (hp : IsClosedChain g q p) (m : ℤ) {h : Fin 3 → ℝ}
    (hh : h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4}) {s : ℝ}
    (hs : (chainPeriod g q p : ℝ) * s = m + 1) :
    H.chainPiece p m (h, s) = H.chainPiece p (m + 1) (h, s) := by
  classical
  set F := (chainShift g q ^ m) p with hFdef
  set F' := (chainShift g q ^ (m + 1)) p with hF'def
  have hF : q F.1 ≠ none := hp m
  have hF' : q F'.1 ≠ none := hp (m + 1)
  set b := squareMate (faceKind q F) F.2 with hb
  have hnext : g.partner (F.1, b) = F' := by
    rw [hF'def, add_comm, zpow_add, zpow_one, Perm.mul_apply, ← hFdef, chainShift_apply,
      chainStep, chainTurn_eq hF]
  set vm := g.vertexMap (F.1, b) with hvm
  have hstep : stepMap g q F = vm * swap F.2 b := by
    rw [stepMap, turnMap, chainTurn_eq hF]
  set ρ := (chainWalk g q p m).2 with hρ
  have hρ' : (chainWalk g q p (m + 1)).2 = stepMap g q F * ρ := by
    rw [chainWalk_succ, chainWalk_fst, ← hFdef]
  have hρc : ρ p.2 = F.2 := chainWalk_apply p m
  have hw : hexCoord p.2 ρ h 1 ∈ {y | y ∈ productPlane F.2 ∧ ∀ i, 0 ≤ productForm F.2 i y} :=
    hexCoord_mem hρc hh ⟨zero_le_one, le_rfl⟩
  have hwc : hexCoord p.2 ρ h 1 F.2 = 1 := by rw [← hρc, hexCoord_self]
  have hface : vm b = F'.2 := by
    show g.vertexMap (F.1, b) b = _
    rw [show b = ((F.1, b) : τ × Fin 4).2 from rfl, g.vertexMap_self, hnext]
  have hvc : (stepMap g q F) F.2 = F'.2 := by
    rw [hstep, Perm.mul_apply, swap_apply_left, hface]
  let φ : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
    LinearMap.pi fun i => if i = F'.2 then 0 else LinearMap.proj ((stepMap g q F)⁻¹ i)
  obtain ⟨z, hz, hz'⟩ := cellMap_agree (h := isCornerModel_product F.2)
    (h' := H.facePrismModel hF) (h₂ := isCornerModel_product F'.2) (h₂' := H.facePrismModel hF')
    (exitFrame F.2 b) (entryFrame F'.2) vm hface φ (LinearMap.funLeft ℝ ℝ ⇑vm⁻¹)
    (fun e => funext fun i => by
      obtain ⟨e, he⟩ := e
      obtain ⟨j, rfl⟩ := (vm * e).surjective i
      show φ (productPoint 1 (swap F.2 b * e)) ((vm * e) j) =
        productPoint 0 (vm * e) ((vm * e) j)
      simp only [φ, LinearMap.pi_apply]
      split_ifs with hj
      · have h0 : j = 0 := (vm * e).injective (hj.trans (by simp [he, hface]))
        subst h0
        rw [productPoint_apply]
        simp
      · rw [LinearMap.proj_apply, hstep, mul_inv_rev, Perm.mul_apply,
          show vm⁻¹ ((vm * e) j) = e j by simp, Perm.inv_def, symm_swap,
          show swap F.2 b (e j) = (swap F.2 b * e) j from rfl, productPoint_apply,
          productPoint_apply]
        have hj0 : j ≠ 0 := fun h0 => hj (by subst h0; simp [he, hface])
        fin_cases j <;> simp_all)
    (fun e => funext fun i => by
      obtain ⟨e, he⟩ := e
      show rimVertex x η ε F.1 (swap F.2 b * (swap F.2 b * e)) (vm⁻¹ i) =
        rimVertex x η ε F'.1 (vm * e) i
      rw [← mul_assoc, swap_mul_self, one_mul, ← hnext]
      have h := rimVertex_glued (η := η) (ε := ε) (t := F.1) (e := e) H.flat (vm⁻¹ i)
      simp only [he, ← hvm, Perm.inv_def, Equiv.apply_symm_apply] at h ⊢
      exact h.symm)
    ⟨_, hw⟩ (by simp [productForm, hwc])
  -- the two pieces
  have hz1 : (z : Fin 4 → ℝ) = hexCoord p.2 (chainWalk g q p (m + 1)).2 h 0 := by
    rw [hz, hρ']
    funext i
    obtain ⟨a, rfl⟩ := (stepMap g q F * ρ).surjective i
    simp only [φ, LinearMap.pi_apply]
    rcases Fin.eq_self_or_eq_succAbove p.2 a with rfl | ⟨a, rfl⟩
    · rw [hexCoord_self, if_pos (by rw [Perm.mul_apply, hρc, hvc])]
      rfl
    · rw [hexCoord_succAbove, if_neg fun e => Fin.succAbove_ne p.2 a (by
        refine (stepMap g q F * ρ).injective ?_
        rw [e, Perm.mul_apply, hρc, hvc])]
      simp [hexCoord_succAbove]
  have hmemz : hexCoord p.2 (chainWalk g q p (m + 1)).2 h 0 ∈
      {y | y ∈ productPlane F'.2 ∧ ∀ i, 0 ≤ productForm F'.2 i y} := hz1 ▸ z.2
  simp only [chainPiece]
  rw [show (chainPeriod g q p : ℝ) * s - m = 1 by rw [hs]; ring,
    show (chainPeriod g q p : ℝ) * s - ((m + 1 : ℤ) : ℝ) = 0 by rw [hs]; push_cast; ring]
  refine Quot.sound ⟨b, ?_, congrArg Prod.fst hnext, fun i => ?_⟩
  · show (H.prismSpot F (hexCoord p.2 ρ h 1) : Fin 4 → ℝ) b = 0
    have h0 := ((H.prismSpot_spec hF hw).2 (.inl true)).2 (by simp [productForm, hwc])
    simpa [prismForm] using h0
  · show (H.prismSpot F' (hexCoord p.2 (chainWalk g q p (m + 1)).2 h 0) : Fin 4 → ℝ) (vm i) =
      (H.prismSpot F (hexCoord p.2 ρ h 1) : Fin 4 → ℝ) i
    rw [H.coe_prismSpot hF' hmemz, H.coe_prismSpot hF hw,
      show (⟨_, hmemz⟩ : {y | y ∈ productPlane F'.2 ∧ ∀ i, 0 ≤ productForm F'.2 i y}) = z from
        Subtype.ext hz1.symm, hz']
    simp [LinearMap.funLeft_apply]

/-- On its interval the chain map is the piece. -/
theorem chainMap_eq_piece (hp : IsClosedChain g q p) {m : ℤ} {z : (Fin 3 → ℝ) × ℝ}
    (hh : z.1 ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4})
    (hs : (chainPeriod g q p : ℝ) * z.2 ∈ Icc (m : ℝ) (m + 1)) :
    H.chainMap p z = H.chainPiece p m z := by
  rcases hs.2.lt_or_eq with h | h
  · rw [chainMap, Int.floor_eq_iff.2 ⟨hs.1, h⟩]
  · rw [chainMap, show ⌊(chainPeriod g q p : ℝ) * z.2⌋ = m + 1 by
      rw [h, ← Int.cast_one, ← Int.cast_add, Int.floor_intCast]]
    exact (H.chainPiece_succ hp m hh h).symm

omit H in
/-- The coordinates over a step. -/
theorem piece_mem (m : ℤ) {z : (Fin 3 → ℝ) × ℝ}
    (hh : z.1 ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4})
    (hs : (chainPeriod g q p : ℝ) * z.2 ∈ Icc (m : ℝ) (m + 1)) :
    hexCoord p.2 (chainWalk g q p m).2 z.1 (chainPeriod g q p * z.2 - m) ∈
      {y | y ∈ productPlane ((chainShift g q ^ m) p).2 ∧
        ∀ i, 0 ≤ productForm ((chainShift g q ^ m) p).2 i y} :=
  hexCoord_mem (chainWalk_apply p m) hh ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **The chain map is continuous.** -/
theorem continuousOn_chainMap (hp : IsClosedChain g q p) :
    ContinuousOn (H.chainMap p)
      ({w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4} ×ˢ univ) := by
  set n : ℝ := ((chainPeriod g q p : ℕ) : ℝ)
  let K : ℤ → Set ((Fin 3 → ℝ) × ℝ) := fun m =>
    {z | z.1 ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4} ∧ n * z.2 ∈ Icc (m : ℝ) (m + 1)}
  have hhex : IsClosed {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ (3 / 4 : ℝ)} := by
    simp only [ofPred_and, ofPred_forall, ofPred_mem_eq]
    exact (isClosed_stdSimplex ℝ (Fin 3)).inter
      (isClosed_iInter fun a => isClosed_le (continuous_apply a) continuous_const)
  have hK : ∀ m, IsClosed (K m) := fun m =>
    (hhex.preimage continuous_fst).inter (isClosed_Icc.preimage (by fun_prop))
  have hloc : LocallyFinite K := by
    have hI : LocallyFinite fun m : ℤ => Icc (m : ℝ) (m + 1) := fun u => by
      refine ⟨Ioo (u - 1) (u + 1), Ioo_mem_nhds (by linarith) (by linarith),
        (Set.finite_Icc (⌊u⌋ - 2) (⌊u⌋ + 2)).subset ?_⟩
      rintro m ⟨v, hv, hv'⟩
      have := Int.floor_le u
      have := Int.lt_floor_add_one u
      constructor
      · exact Int.cast_le (R := ℝ).1 (by push_cast; linarith [hv.2, hv'.1])
      · exact Int.cast_le (R := ℝ).1 (by push_cast; linarith [hv.1, hv'.2])
    exact (hI.preimage_continuous (g := fun z : (Fin 3 → ℝ) × ℝ => n * z.2) (by fun_prop)).subset
      fun m z hz => hz.2
  refine ContinuousOn.mono (hloc.continuousOn_iUnion hK fun m => ?_) fun z hz =>
    mem_iUnion.2 ⟨⌊n * z.2⌋, hz.1, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  refine ContinuousOn.congr ?_ fun z hz => H.chainMap_eq_piece hp hz.1 hz.2
  refine (continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))
    (i := ((chainShift g q ^ m) p).1))).comp_continuousOn ?_
  exact (H.continuousOn_prismSpot (hp m)).comp
    (((continuous_hexCoord p.2 _).comp (by fun_prop :
      Continuous fun z : (Fin 3 → ℝ) × ℝ => (z.1, n * z.2 - (m : ℝ)))).continuousOn)
    fun z hz => piece_mem m hz.1 hz.2

/-- **Every reading of a point of the chain is a spot.** -/
theorem exists_chain_reading (hp : IsClosedChain g q p) {t : τ} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ centralCells x η ε t q)
    (h : Quot.mk g.Glued ⟨t, y⟩ ∈ chainRegion g q x η ε p) :
    ∃ m : ℤ, ((chainShift g q ^ m) p).1 = t ∧
      y ∈ centralPrism x η ε t (faceKind q ((chainShift g q ^ m) p))
        ((chainShift g q ^ m) p).2 := by
  obtain ⟨m, y₀, hy₀, he⟩ := h
  have hzero : ∀ a b, (y₀ : Fin 4 → ℝ) a = 0 → (y₀ : Fin 4 → ℝ) b = 0 → a = b := by
    intro a b ha hb
    rcases prism_zero_coord H.margin hy₀ ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases prism_zero_coord H.margin hy₀ hb with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    exacts [rfl, (h hb).elim, (h hb).elim, rfl]
  rcases (mk_eq_mk_iff_of_face hzero).1 he with e | ⟨b, hb, e⟩
  · obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 e
    exact ⟨m, rfl, (eq_of_heq hh) ▸ hy₀⟩
  obtain ⟨ht, hval⟩ := Sigma.mk.inj_iff.1 e
  replace hb : (y₀ : Fin 4 → ℝ) b = 0 := hb
  set F := (chainShift g q ^ m) p with hF
  set b' := (g.partner (F.1, b)).2
  have htb : (t, b') = g.partner (F.1, b) := Prod.ext ht rfl
  have hy0 : (y : Fin 4 → ℝ) b' = 0 := by
    rw [eq_of_heq hval]
    show (y₀ : Fin 4 → ℝ) ((g.vertexMap (F.1, b))⁻¹ b') = 0
    rw [show b' = g.vertexMap (F.1, b) b from (g.vertexMap_self _).symm, Perm.inv_def,
      symm_apply_apply, hb]
  -- the neighbour of the face is the next or the one before
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (t, b') = (chainShift g q ^ l) p ∨
      (t, b') = chainTurn q ((chainShift g q ^ l) p) := by
    rcases prism_zero_coord H.margin hy₀ hb with ⟨e', -⟩ | ⟨e', -⟩
    · refine ⟨m - 1, .inr ?_⟩
      rw [htb, show (F.1, b) = F from Prod.ext rfl e', hF]
      conv_lhs => rw [show m = 1 + (m - 1) by ring, zpow_add, zpow_one, Perm.mul_apply,
        chainShift_apply, chainStep, g.partner_partner]
    · refine ⟨1 + m, .inl ?_⟩
      rw [htb, zpow_add, zpow_one, Perm.mul_apply, chainShift_apply, chainStep, ← hF,
        chainTurn_eq (hp m), e']
  have ht' : ((chainShift g q ^ l) p).1 = t := by
    rcases hl with e' | e'
    exacts [(congrArg Prod.fst e').symm, (congrArg Prod.fst e').symm]
  refine ⟨l, ht', ?_⟩
  have hl' : q ((chainShift g q ^ l) p).1 ≠ none := hp l
  have hk : q t = some (faceKind q ((chainShift g q ^ l) p)) := ht' ▸ faceKind_spec hl'
  simp only [centralCells, hk, Option.elim, mem_iUnion] at hy
  obtain ⟨c, hc⟩ := hy
  set k := faceKind q ((chainShift g q ^ l) p)
  set c' := ((chainShift g q ^ l) p).2
  have hb' : b' = c' ∨ b' = squareMate k c' := by
    rcases hl with e' | e'
    · have e'' := congrArg Prod.snd e'
      exact .inl e''
    · rw [chainTurn_eq hl'] at e'
      exact .inr (congrArg Prod.snd e')
  have hc' : c = c' ∨ c = squareMate k c' := by
    rcases prism_zero_coord H.margin hc hy0 with ⟨e', -⟩ | ⟨e', -⟩ <;> rcases hb' with e'' | e''
    · exact .inl (e'.symm.trans e'')
    · exact .inr (e'.symm.trans e'')
    · exact .inr (by rw [← e'', e', squareMate_squareMate])
    · exact .inl ((squareMate k).injective (e'.symm.trans e''))
  rcases hc' with rfl | rfl
  exacts [hc, centralPrism_mate (η := η) (ε := ε) k c' ▸ hc]

/-- A spot of the prism over a step comes from the triangle times the interval of the step. -/
theorem exists_chainMap_eq (hp : IsClosedChain g q p) (m : ℤ) {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ centralPrism x η ε ((chainShift g q ^ m) p).1
      (faceKind q ((chainShift g q ^ m) p)) ((chainShift g q ^ m) p).2) :
    ∃ h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4}, ∃ u ∈ Icc (0 : ℝ) 1,
      H.chainMap p (h, (m + u) / chainPeriod g q p) =
          Quot.mk g.Glued ⟨((chainShift g q ^ m) p).1, y⟩ ∧
        ∀ i, prismForm x η ε ((chainShift g q ^ m) p).1 (faceKind q ((chainShift g q ^ m) p))
            ((chainShift g q ^ m) p).2 i (y : Fin 4 → ℝ) = 0 ↔
          productForm ((chainShift g q ^ m) p).2 i
            (hexCoord p.2 (chainWalk g q p m).2 h u) = 0 := by
  obtain ⟨w, hw, rfl⟩ := H.exists_prismSpot (hp m) hy
  obtain ⟨h, hh, u, hu, rfl⟩ := exists_hexCoord (chainWalk_apply p m) hw
  refine ⟨h, hh, u, hu, ?_, (H.prismSpot_spec (hp m) hw).2⟩
  have hn : (chainPeriod g q p : ℝ) ≠ 0 := by exact_mod_cast (chainPeriod_pos p).ne'
  have hu' : (chainPeriod g q p : ℝ) * ((m + u) / chainPeriod g q p) = m + u :=
    mul_div_cancel₀ _ hn
  rw [H.chainMap_eq_piece hp (m := m) (z := (h, _)) hh (by
    rw [hu']; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)]
  simp only [chainPiece, hu', add_sub_cancel_left]

/-- **The image is the region of the chain.** -/
theorem image_chainMap (hp : IsClosedChain g q p) :
    H.chainMap p '' ({w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4} ×ˢ univ) =
      chainRegion g q x η ε p := by
  ext z
  constructor
  · rintro ⟨⟨h, s⟩, ⟨hh, -⟩, rfl⟩
    exact ⟨_, _, (H.prismSpot_spec (hp _) (piece_mem _ (z := (h, s)) hh
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩)).1, rfl⟩
  · rintro ⟨m, y, hy, rfl⟩
    obtain ⟨h, hh, u, -, he, -⟩ := H.exists_chainMap_eq hp m hy
    exact ⟨_, ⟨hh, mem_univ _⟩, he⟩

/-- Before the end of its step a spot lies on no face but the entry. -/
theorem eq_of_prismSpot_eq_zero (hp : IsClosedChain g q p) (m : ℤ) (h : Fin 3 → ℝ) (u : ℝ)
    (hu : u < 1) (hw : hexCoord p.2 (chainWalk g q p m).2 h u ∈
      {y | y ∈ productPlane ((chainShift g q ^ m) p).2 ∧
        ∀ i, 0 ≤ productForm ((chainShift g q ^ m) p).2 i y}) (a : Fin 4)
    (ha : (H.prismSpot ((chainShift g q ^ m) p) (hexCoord p.2 (chainWalk g q p m).2 h u) :
      Fin 4 → ℝ) a = 0) : a = ((chainShift g q ^ m) p).2 := by
  rcases prism_zero_coord H.margin (H.prismSpot_spec (hp m) hw).1 ha with ⟨e, -⟩ | ⟨e, -⟩
  · exact e
  · exfalso
    have h0 := ((H.prismSpot_spec (hp m) hw).2 (.inl true)).1 (by
      subst e; simpa [prismForm] using ha)
    simp only [productForm, if_true, sub_eq_zero] at h0
    rw [← chainWalk_apply p m, hexCoord_self] at h0
    linarith

/-- **Two points have one image exactly when they differ by turns.** -/
theorem chainMap_eq_iff (hp : IsClosedChain g q p) {π : Perm (Fin 3)}
    (hπ : ∀ (k : ℤ) (a : Fin 3), (iterMap g q (chainPeriod g q p) p ^ k) (p.2.succAbove a) =
      p.2.succAbove ((π ^ k) a))
    {h h' : Fin 3 → ℝ} (hh : h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4})
    (hh' : h' ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4}) (s s' : ℝ) :
    H.chainMap p (h, s) = H.chainMap p (h', s') ↔
      ∃ k : ℤ, s' = s + k ∧ ∀ a, h' ((π⁻¹ ^ k) a) = h a := by
  set n := chainPeriod g q p with hn
  have hfix : ∀ k : ℤ, (iterMap g q n p ^ k) p.2 = p.2 := fun k => by
    refine Perm.zpow_apply_eq_self_of_apply_eq_self ?_ k
    rw [iterMap_self]
    exact congrArg Prod.snd (Function.iterate_minimalPeriod (f := chainStep g q) (x := p))
  -- coordinates after whole turns
  have hcoord : ∀ (ρ : Perm (Fin 4)) (k : ℤ) (h h' : Fin 3 → ℝ) (u : ℝ),
      (∀ a, h' a = h ((π ^ k) a)) →
        hexCoord p.2 (ρ * iterMap g q n p ^ k) h' u = hexCoord p.2 ρ h u := by
    intro ρ k h h' u hk
    funext b
    obtain ⟨i, rfl⟩ := (ρ * iterMap g q n p ^ k).surjective b
    rcases Fin.eq_self_or_eq_succAbove p.2 i with rfl | ⟨a, rfl⟩
    · rw [hexCoord_self, Perm.mul_apply, hfix, hexCoord_self]
    · rw [hexCoord_succAbove, Perm.mul_apply, hπ, hexCoord_succAbove, hk]
  have hinv : ∀ (k : ℤ), (∀ a, h' ((π⁻¹ ^ k) a) = h a) ↔ ∀ a, h' a = h ((π ^ k) a) := fun k => by
    constructor <;> intro hk a
    · rw [← hk ((π ^ k) a)]
      simp
    · rw [hk]
      simp
  constructor
  · intro he
    set m := ⌊(n : ℝ) * s⌋ with hm
    set m' := ⌊(n : ℝ) * s'⌋ with hm'
    set F := (chainShift g q ^ m) p with hF
    set F' := (chainShift g q ^ m') p with hF'
    have hu : (n : ℝ) * s - m < 1 := by linarith [Int.lt_floor_add_one ((n : ℝ) * s)]
    have hu' : (n : ℝ) * s' - m' < 1 := by linarith [Int.lt_floor_add_one ((n : ℝ) * s')]
    have hw := piece_mem m (z := (h, s)) hh
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    have hw' := piece_mem m' (z := (h', s')) hh'
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    set y := H.prismSpot F (hexCoord p.2 (chainWalk g q p m).2 h ((n : ℝ) * s - m))
    set y' := H.prismSpot F' (hexCoord p.2 (chainWalk g q p m').2 h' ((n : ℝ) * s' - m'))
    have he' : Quot.mk g.Glued ⟨F.1, y⟩ = Quot.mk g.Glued ⟨F'.1, y'⟩ := he
    have hy := H.eq_of_prismSpot_eq_zero hp m h _ hu hw
    have hy' := H.eq_of_prismSpot_eq_zero hp m' h' _ hu' hw'
    rcases (mk_eq_mk_iff_of_face fun a b ha hb => (hy a ha).trans (hy b hb).symm).1 he' with
      e | ⟨b, hb, e⟩
    · obtain ⟨ht, hval⟩ := Sigma.mk.inj_iff.1 e
      have hyy : y' = y := eq_of_heq hval
      have hFF : F = F' := by
        have hk : faceKind q F' = faceKind q F := by simp [faceKind, ht]
        have h1 := (H.prismSpot_spec (hp m) hw).1
        have h2 := (H.prismSpot_spec (hp m') hw').1
        change y ∈ centralPrism x η ε F.1 (faceKind q F) F.2 at h1
        change y' ∈ centralPrism x η ε F'.1 (faceKind q F') F'.2 at h2
        rw [ht, hk, hyy] at h2
        by_cases hc : F'.2 = F.2
        · exact Prod.ext ht.symm hc.symm
        by_cases hc' : F'.2 = squareMate (faceKind q F) F.2
        · exact absurd (show (chainShift g q ^ m') p = chainTurn q ((chainShift g q ^ m) p) by
            rw [← hF', ← hF, chainTurn_eq (hp m)]; exact Prod.ext ht hc')
            (hp.shift_ne_turn m' m)
        · exact (prism_pair_disjoint H.margin (H.squares_ne_zero (faceKind_spec (hp m))) hc hc'
            y.2.2 h1 h2).elim
      obtain ⟨k, hk⟩ := (chainShift_zpow_eq_iff p).1 hFF
      have hmk : m' = m + k * n := by linear_combination hk
      have hww := H.prismSpot_injOn (hp m) (x₁ := hexCoord p.2 (chainWalk g q p m).2 h _)
        (x₂ := hexCoord p.2 (chainWalk g q p m').2 h' _) hw (by rw [← hF, hFF, hF']; exact hw')
        (show y = H.prismSpot F _ by rw [hFF]; exact hyy.symm)
      rw [hmk, chainWalk_add_mul] at hww
      refine ⟨k, ?_, (hinv k).2 fun a => ?_⟩
      · have h0 := congrFun hww ((chainWalk g q p m).2 p.2)
        rw [hexCoord_self, show (chainWalk g q p m).2 p.2 =
          ((chainWalk g q p m).2 * iterMap g q n p ^ k) p.2 by rw [Perm.mul_apply, hfix],
          hexCoord_self] at h0
        push_cast at h0
        have hn0 : (0 : ℝ) < n := by exact_mod_cast chainPeriod_pos p
        have : (n : ℝ) * (s' - (s + k)) = 0 := by linarith
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hn0.ne')
      · have h0 := congrFun hww
          (((chainWalk g q p m).2 * iterMap g q n p ^ k) (p.2.succAbove a))
        rw [hexCoord_succAbove, Perm.mul_apply, hπ, hexCoord_succAbove] at h0
        exact h0.symm
    · exfalso
      obtain rfl : b = F.2 := hy b hb
      have hb' : (y' : Fin 4 → ℝ) (g.partner F).2 = 0 := by
        rw [eq_of_heq (Sigma.mk.inj_iff.1 e).2]
        show (y : Fin 4 → ℝ) ((g.vertexMap F)⁻¹ (g.partner F).2) = 0
        rw [← g.vertexMap_self F, Perm.inv_def, symm_apply_apply]
        exact hb
      have hpart : F' = g.partner F :=
        Prod.ext (Sigma.mk.inj_iff.1 e).1 (hy' _ hb').symm
      refine hp.shift_ne_turn m' (m - 1) ?_
      rw [← hF', hpart, hF]
      conv_lhs => rw [show m = 1 + (m - 1) by ring, zpow_add, zpow_one, Perm.mul_apply,
        chainShift_apply, chainStep, g.partner_partner]
  · rintro ⟨k, rfl, hk⟩
    have hfloor : ⌊(n : ℝ) * (s + k)⌋ = ⌊(n : ℝ) * s⌋ + k * n := by
      rw [mul_add, show (n : ℝ) * k = ((k * n : ℤ) : ℝ) by push_cast; ring,
        Int.floor_add_intCast]
    simp only [chainMap, chainPiece, ← hn, hfloor]
    rw [chainWalk_add_mul, (chainShift_zpow_eq_iff p (m := ⌊(n : ℝ) * s⌋ + k * n)
      (m' := ⌊(n : ℝ) * s⌋)).2 ⟨-k, by ring⟩, hcoord _ k h h' _ ((hinv k).1 hk)]
    congr 4
    push_cast
    ring

/-- **The horizontal part and the strips of a chain.** -/
theorem image_chainMap_sides (hp : IsClosedChain g q p) :
    H.chainMap p '' ({h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4} | ∃ a, h a = 3 / 4} ×ˢ
        univ) = chainRegion g q x η ε p ∩ cornerSides g q x η ε ∧
      H.chainMap p '' ({h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4} | ∃ a, h a = 0} ×ˢ
        univ) = chainRegion g q x η ε p ∩ stripSides g q x η ε := by
  -- one reading for both kinds
  have main : ∀ (P : PrismSide → Prop) (C : CoreSide → Prop) (r : ℝ) (side : Fin 4 → PrismSide),
      (∀ c m i, P (swapSide c m i) ↔ P i) → (∀ i, P i ↔ ∃ b, side b = i) →
      (∀ c b (w : Fin 4 → ℝ), productForm c (side b) w = 0 ↔ b ≠ c ∧ w b = r) →
      H.chainMap p '' ({h ∈ {w ∈ stdSimplex ℝ (Fin 3) | ∀ a, w a ≤ 3 / 4} | ∃ a, h a = r} ×ˢ
          univ) = chainRegion g q x η ε p ∩ {z | ∃ t, ∃ y ∈ centralCells x η ε t q,
            IsOnSide x η ε t q C P y ∧ Quot.mk g.Glued ⟨t, y⟩ = z} := by
    intro P C r side hswap hside hform
    ext z
    constructor
    · rintro ⟨⟨h, s⟩, ⟨⟨hh, a, ha⟩, -⟩, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, ⌊(chainPeriod g q p : ℝ) * s⌋ = m := ⟨_, rfl⟩
      have hF := hp m
      have hw := piece_mem m (z := (h, s)) hh
        ((Int.floor_eq_iff.1 hm).imp_right le_of_lt)
      obtain ⟨hmem, hzero⟩ := H.prismSpot_spec hF hw
      refine ⟨(H.image_chainMap hp).subset (mem_image_of_mem _ ⟨hh, mem_univ _⟩),
        ((chainShift g q ^ m) p).1, H.prismSpot ((chainShift g q ^ m) p)
          (hexCoord p.2 (chainWalk g q p m).2 h (chainPeriod g q p * s - m)), ?_, ?_,
        by rw [chainMap, hm]; rfl⟩
      · simp only [centralCells, faceKind_spec hF, Option.elim, mem_iUnion]
        exact ⟨_, hmem⟩
      · simp only [IsOnSide, faceKind_spec hF, Option.elim]
        refine ⟨_, hmem, side ((chainWalk g q p m).2 (p.2.succAbove a)), (hside _).2 ⟨_, rfl⟩,
          (hzero _).2 ((hform _ _ _).2 ⟨?_, ?_⟩)⟩
        · rw [← chainWalk_apply p m]
          exact (chainWalk g q p m).2.injective.ne (Fin.succAbove_ne _ _)
        · rw [hexCoord_succAbove, ha]
    · rintro ⟨hz, t, y, hy, hon, rfl⟩
      obtain ⟨m, rfl, hm⟩ := H.exists_chain_reading hp hy hz
      obtain ⟨h, hh, u, -, he, hzero⟩ := H.exists_chainMap_eq hp m hm
      simp only [IsOnSide, faceKind_spec (hp m), Option.elim] at hon
      obtain ⟨c, hc, i, hi, h0⟩ := hon
      set c₀ := ((chainShift g q ^ m) p).2
      set k := faceKind q ((chainShift g q ^ m) p)
      obtain ⟨i', hi', h0'⟩ : ∃ i', P i' ∧
          prismForm x η ε ((chainShift g q ^ m) p).1 k c₀ i' (y : Fin 4 → ℝ) = 0 := by
        by_cases hcc : c = c₀
        · exact ⟨i, hi, hcc ▸ h0⟩
        by_cases hcm : c = squareMate k c₀
        · refine ⟨swapSide c₀ (squareMate k c₀) i, (hswap _ _ _).2 hi, ?_⟩
          rw [← prismForm_mate k c₀, swapSide_swapSide, ← hcm]
          exact h0
        · exact (prism_pair_disjoint H.margin (H.squares_ne_zero (faceKind_spec (hp m))) hcc hcm
            y.2.2 hm hc).elim
      obtain ⟨b, rfl⟩ := (hside i').1 hi'
      obtain ⟨hbc, hb⟩ := (hform _ _ _).1 ((hzero (side b)).1 h0')
      obtain ⟨i₀, rfl⟩ := (chainWalk g q p m).2.surjective b
      rcases Fin.eq_self_or_eq_succAbove p.2 i₀ with rfl | ⟨a, rfl⟩
      · exact absurd (chainWalk_apply p m) hbc
      · rw [hexCoord_succAbove] at hb
        exact ⟨_, ⟨⟨hh, a, hb⟩, mem_univ _⟩, he⟩
  constructor
  · refine main IsCornerSide IsCornerSide (3 / 4) (fun b => .inr (.inl b)) (fun c m i => ?_)
      (fun i => ?_) fun c b w => ?_
    · rcases i with i | i | i <;> simp [IsCornerSide, swapSide]
    · rcases i with i | i | i <;> simp [IsCornerSide]
    · rcases eq_or_ne b c with rfl | hbc
      · simp [productForm]
      · simp [productForm, hbc, sub_eq_zero]
        exact eq_comm
  · refine main IsEdgeSide IsEdgeSide 0 (fun b => .inr (.inr b)) (fun c m i => ?_)
      (fun i => ?_) fun c b w => ?_
    · rcases i with i | i | i <;> simp [IsEdgeSide, swapSide]
    · rcases i with i | i | i <;> simp [IsEdgeSide]
    · rcases eq_or_ne b c with rfl | hbc
      · simp [productForm]
      · simp [productForm, hbc]

end IsCentralData

end NormalSurfaces
