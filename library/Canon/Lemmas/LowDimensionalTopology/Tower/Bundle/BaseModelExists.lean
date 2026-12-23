/-
Small models of the bases of product parts exist.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseChart
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseCoherence
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseCounts
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BasePatch
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseSpots

/-!
# Small models exist

The surface of the flags is cut along two forests into two trees of fans for each component, and
these are carried onto discs with corners at the cut edges and special cells and next to them.
The special cells are on the boundary, so the discs make a model with few triangles.

## Main results

* `LowDimensionalTopology.Tower.Bundle.exists_baseModel`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

open LowDimensionalTopology.Tower.Bundle.FlagSurface

/-- The triangles of the patched complex have three vertices. -/
theorem IsGluedLists.card_patchTriangle {W G N : Type*} [Fintype N] [DecidableEq W]
    [DecidableEq G] [DecidableEq N] {π : W → G} {l : N → List W} {P : Set G}
    (h : IsGluedLists π l P) {μ : Finset ((N × Option W) ⊕ G)}
    (hμ : μ ∈ patchTriangles π l P) : μ.card = 3 := by
  obtain ⟨t, -, hμ⟩ := Finset.mem_biUnion.1 hμ
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hμ
  rw [Finset.card_image_of_injOn
    (injOn_ringEmb (fun e he => h.corners_ne ⟨e, he, rfl⟩) t hρ)]
  exact card_ringTriangle (IsGluedLists.nodup_corners h.nodup t) (h.three_le_corners t) hρ

/-- Special cells at a flag lie on one boundary flag. -/
theorem exists_boundary_of_special {Φ : Type} {B : FlagSurface Φ} [DecidableEq B.CellPoint]
    {n : ℕ} {L : ProductLabels B n} {Ml : List (List ℕ)} (hL : L.IsPartOf Ml)
    (hspecial : ∀ φ k, L.IsSpecial Ml k φ → ∃ ψ, B.cellOf k ψ = B.cellOf k φ ∧ B.sf ψ = ψ)
    {φ : Φ} {σ : Finset B.CellPoint} (hσ : σ ⊆ B.flagCells φ)
    (hsp : ∀ p ∈ σ, L.IsSpecialCell Ml p) (hne : σ.Nonempty) :
    ∃ ψ, B.sf ψ = ψ ∧ σ ⊆ {B.cellPoint ψ 0, B.cellPoint ψ 1} := by
  have hcell : ∀ p ∈ σ, (p = B.cellPoint φ 0 ∧ L.IsSpecial Ml 0 φ) ∨
      (p = B.cellPoint φ 1 ∧ L.IsSpecial Ml 1 φ) := fun p hp => by
    obtain ⟨k, rfl⟩ := B.mem_flagCells.1 (hσ hp)
    have hk := ProductLabels.isSpecialCell_cellPoint.1 (hsp _ hp)
    have := hL.special_ne φ k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    exacts [.inl ⟨rfl, hk⟩, .inr ⟨rfl, hk⟩]
  by_cases h1 : L.IsSpecial Ml 1 φ
  · obtain ⟨ψ, hψ, hψb⟩ := hspecial φ 1 h1
    refine ⟨φ, sf_eq_self_of_edge hψb hψ, fun p hp => ?_⟩
    rcases hcell p hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨-, h0⟩ := (hcell p hp).resolve_right fun h => h1 h.2
    obtain ⟨ψ, hψ, hψb⟩ := hspecial φ 0 h0
    refine ⟨ψ, hψb, fun q hq => Finset.mem_insert.2 (.inl ?_)⟩
    rw [((hcell q hq).resolve_right fun h => h1 h.2).1, B.cellPoint_eq_iff]
    exact ⟨rfl, hψ.symm⟩

/-- **A small model of the base of a product part.** -/
theorem exists_baseModel {Φ : Type} [Fintype Φ] {B : FlagSurface Φ} [Fintype B.CellPoint]
    [DecidableEq B.CellPoint] {n : ℕ} {L : ProductLabels B n} {Ml : List (List ℕ)}
    (hL : L.IsSeparatedPart Ml)
    (hspecial : ∀ φ k, L.IsSpecial Ml k φ →
      ∃ ψ, B.cellOf k ψ = B.cellOf k φ ∧ B.sf ψ = ψ) :
    ∃ (s K : ℕ) (M : BaseModel L (L.IsSpecialCell Ml) s K),
      s ≤ 10000 * ({φ | ∃ k, L.IsSpecial Ml k φ}.ncard + B.eulerDefect.toNat +
        Nat.card B.Component + 1) ∧
      K ≤ (Fintype.card Φ + 2) ^ 60 ∧ M.HasLoneVertices ∧
      ∀ C : Set B.CellPoint,
        (∀ p ∈ C, ∃ φ, B.sf φ = φ ∧ (B.cellPoint φ 0 = p ∨ B.cellPoint φ 1 = p)) →
        (∀ φ, B.sf φ = φ → ¬ L.IsSpecial Ml 0 φ → ¬ L.IsSpecial Ml 1 φ →
          (B.cellPoint φ 0 ∈ C ↔ B.cellPoint φ 1 ∈ C)) →
        ∃ G : Finset (Finset M.Vertex), M.map '' B.markedPoints C = trianglesSpace ↑G := by
  classical
  let _ := Classical.decEq B.Point
  let _ := Classical.decEq B.Spot
  let _ := Classical.decEq (Bool × B.Component)
  let _ := Fintype.ofFinite B.Point
  let _ := Fintype.ofFinite B.Spot
  let _ := Fintype.ofFinite (Bool × B.Component)
  have hc := hL.corners
  obtain ⟨S, hS⟩ := B.exists_splitForests
  set P₀ := S.cutSpots ∪ cellSpot '' {p | L.IsSpecialCell Ml p} with hP₀
  obtain ⟨l, hpw, hside, hvertex, hforest⟩ :=
    S.exists_basePatchwork hc P₀ subset_union_left
  set P := P₀ ∪ SplitForests.heads l
  have hg := hpw.glued
  obtain ⟨pos, place, f, m, mi, Lt, K, hp, hLt, hK, hbij, hinv, hmc, hmic, hmp, hmip, hf, hfc,
    hfb, hm, hmside⟩ := S.exists_baseChart hpw
  obtain ⟨hcard, hpoly⟩ := S.card_patch_le (L := L) (Ml := Ml) hS hpw fun g hg => by
    rcases hg with (hg | ⟨p, hp, rfl⟩) | hg
    exacts [.inl hg, .inr (.inr ⟨p, hp, spotCells_cellSpot p⟩), .inr (.inl hg)]
  obtain ⟨o, β, hbit⟩ := S.exists_liftBits L hc
  have hP : ∀ {φ k}, L.IsSpecial Ml k φ → cellSpot (B.cellPoint φ k) ∈ P := fun h =>
    .inl (.inr ⟨_, ProductLabels.isSpecialCell_cellPoint.2 h, rfl⟩)
  have hP' : ∀ {φ}, L.IsSpecial Ml 0 φ → (B.vertexPoint φ).1 ∈ P := fun h => hP h
  have hne : ∀ t, ∀ e ∈ sidesFrom (corners Prod.fst l P t ++ (corners Prod.fst l P t).take 1),
      e.1.1 ≠ e.2.1 := fun t e he => hg.corners_ne ⟨e, he, rfl⟩
  -- the vertices in use
  set T₀ := patchTriangles Prod.fst l P
  obtain ⟨U, hUdef⟩ : ∃ U : Finset (((Bool × B.Component) × Option B.Point) ⊕ B.Spot),
      U = insert (.inr (none, none, none)) (T₀.biUnion id) := ⟨_, rfl⟩
  have hsubU : ∀ μ ∈ T₀, μ ⊆ U := fun μ hμ => hUdef ▸
    (Finset.subset_biUnion_of_mem id hμ).trans (Finset.subset_insert _ _)
  obtain ⟨tri, htri⟩ : ∃ tri, tri = T₀.image fun μ => μ.subtype (· ∈ U) := ⟨_, rfl⟩
  obtain ⟨hRbij, hRinv⟩ :
      BijOn (restrictWeights U) (trianglesSpace ↑T₀) (trianglesSpace ↑tri) ∧
        InvOn (pushWeights Subtype.val) (restrictWeights U) (trianglesSpace ↑T₀)
          (trianglesSpace ↑tri) := by
    rw [htri]
    convert bijOn_restrictWeights hsubU
  have hmem₀ : ∀ {μ}, μ ∈ T₀ → ∃ t, ∃ ρ ∈ ringTriangles (corners Prod.fst l P t),
      μ = ρ.image (ringEmb Prod.fst t) := fun {μ} hμ => by
    obtain ⟨t, -, hμ⟩ := Finset.mem_biUnion.1 hμ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hμ
    exact ⟨t, ρ, hρ, rfl⟩
  have hrep : ∀ μ ∈ tri, ∃ t, ∃ ρ ∈ ringTriangles (corners Prod.fst l P t),
      μ.image Subtype.val = ρ.image (ringEmb Prod.fst t) := fun μ hμ => by
    obtain ⟨μ₀, hμ₀, rfl⟩ := Finset.mem_image.1 (htri ▸ hμ)
    obtain ⟨t, ρ, hρ, rfl⟩ := hmem₀ hμ₀
    refine ⟨t, ρ, hρ, ?_⟩
    ext x
    simpa using fun hx => hsubU _ hμ₀ hx
  choose T ρ hρ hμρ using hrep
  have hcard₃ : ∀ μ ∈ tri, μ.card = 3 := fun μ hμ => by
    obtain ⟨μ₀, hμ₀, rfl⟩ := Finset.mem_image.1 (htri ▸ hμ)
    rw [← hg.card_patchTriangle hμ₀, ← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    simpa using fun hx => hsubU _ hμ₀ hx
  let vtx : B.Spot → U := fun g =>
    if h : .inr g ∈ U then ⟨.inr g, h⟩
      else ⟨.inr (none, none, none), hUdef ▸ Finset.mem_insert_self _ _⟩
  have hvtx : ∀ {g : B.Spot}, Sum.inr g ∈ U → (vtx g).1 = Sum.inr g := fun h => by
    simp [vtx, dif_pos h]
  have hused : ∀ {φ k}, L.IsSpecial Ml k φ →
      (vtx (cellSpot (B.cellPoint φ k))).1 = Sum.inr (cellSpot (B.cellPoint φ k)) := by
    intro φ k hφ
    obtain ⟨ψ, hψ, hψb⟩ := hspecial φ k hφ
    have hk := hL.special_ne φ k hφ
    obtain ⟨μ, hμ, hmem⟩ := exists_patchTriangle_of_geoSide (π := Prod.fst) (P := P)
      (hside ψ hψb) (g := cellSpot (B.cellPoint φ k)) (by
        rw [← B.cellPoint_eq_iff.2 ⟨rfl, hψ⟩]
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp [cellSpot_cellPoint]) (hP hφ)
    exact hvtx (hsubU μ hμ hmem)
  -- the parts of the flags over the triangles
  let side : Φ → Finset U → Bool := fun φ μ =>
    if h : μ ∈ tri then o (T μ h).1 φ else false
  let endBit : Finset U → U → Bool := fun μ w =>
    if h : μ ∈ tri then
      cornerBit Prod.fst (β (T μ h)) (ρ μ h) w.1
    else false
  let reg : Φ → Finset U → Set (B.CellPoint → ℝ) := fun φ μ =>
    {x | ∃ h : μ ∈ tri, B.componentOf φ = (T μ h).2 ∧ ∃ σ ∈ S.kindTriangles (T μ h).1 φ,
      x ∈ (fun u => B.spotMap (pushWeights Prod.fst u)) ''
        (weightsOn σ ∩ f (T μ h) ⁻¹' weightsOn (ρ μ h))}
  have hKσ : ∀ {t φ σ}, B.componentOf φ = t.2 → σ ∈ S.kindTriangles t.1 φ →
      weightsOn σ ⊆ trianglesSpace (S.treeTriangles t) := fun hφ hσ u hu =>
    mem_biUnion (S.mem_treeTriangles.2 ⟨_, hφ, hσ⟩) hu
  have hflag : ∀ {b φ σ u}, σ ∈ S.kindTriangles b φ → u ∈ weightsOn σ →
      B.spotMap (pushWeights Prod.fst u) ∈ weightsOn (B.flagCells φ) := fun hσ hu =>
    spotMap_mem_weightsOn (S.kindTriangles_subset _ _ hσ) (pushWeights_mem _ hu)
  have hsurj : ∀ μ ∈ tri, ∀ y ∈ weightsOn μ, ∃ φ, mi (pushWeights Subtype.val y) ∈ reg φ μ := by
    intro μ hμ y hy
    set z := pushWeights Subtype.val y
    have hz : z ∈ weightsOn ((ρ μ hμ).image (ringEmb Prod.fst (T μ hμ))) :=
      hμρ μ hμ ▸ pushWeights_mem _ hy
    have hinj := injOn_ringEmb (hne (T μ hμ)) (T μ hμ) (hρ μ hμ)
    have hv := liftWeights_mem hinj hz
    obtain ⟨u, hu, huv⟩ := (hf (T μ hμ)).surjOn (mem_biUnion (hρ μ hμ) hv)
    obtain ⟨σ, hσ, huσ⟩ := mem_iUnion₂.1 hu
    obtain ⟨φ, hφ, hσ⟩ := S.mem_treeTriangles.1 hσ
    refine ⟨φ, hμ, hφ, σ, hσ, u, ⟨huσ, show f _ u ∈ _ from huv ▸ hv⟩, ?_⟩
    have h1 := hinv.1 (BaseModel.mem_space_of_flag (hflag hσ huσ))
    rw [hm _ u hu, huv, push_liftWeights hinj hz.2.2] at h1
    exact h1.symm
  have hmarked : ∀ C : Set B.CellPoint,
      (∀ p ∈ C, ∃ φ, B.sf φ = φ ∧ (B.cellPoint φ 0 = p ∨ B.cellPoint φ 1 = p)) →
      (∀ φ, B.sf φ = φ → ¬ L.IsSpecial Ml 0 φ → ¬ L.IsSpecial Ml 1 φ →
        (B.cellPoint φ 0 ∈ C ↔ B.cellPoint φ 1 ∈ C)) →
      ∃ G : Finset (Finset U),
        (fun x => restrictWeights U (m x)) '' B.markedPoints C = trianglesSpace ↑G := by
    intro C hsub hiff
    obtain ⟨G, -, himg⟩ := exists_markedFaces hg hp hside hvertex hforest
      (fun φ h => S.sf_ne φ h) (fun φ hT hF => .inl (.inl ⟨rfl, _, rfl, hT, hF⟩))
      hsubU (fun g => hvtx) hmside hsub
      (fun φ hφ h0 h1 => hiff φ hφ (fun h => h0 (hP h)) fun h => h1 (hP h))
    exact ⟨G, himg⟩
  -- special vertices at or next to a spot
  have hnext : ∀ {μ : Finset U} (h : μ ∈ tri) {φ : Φ}, L.IsSpecial Ml 0 φ →
      vtx (B.vertexPoint φ).1 ∈ μ → ∃ a, a.1 = (B.vertexPoint φ).1 ∧ Sum.inr a ∈ ρ μ h := by
    intro μ h φ hφ hv
    have := Finset.mem_image_of_mem Subtype.val hv
    rw [hμρ μ h, show (vtx (B.vertexPoint φ).1).1 = Sum.inr (B.vertexPoint φ).1 from hused hφ]
      at this
    obtain ⟨v, hv, he⟩ := Finset.mem_image.1 this
    rcases v with v | a <;> simp [ringEmb] at he
    exact ⟨a, he, hv⟩
  have hstep : ∀ {t φ a b}, a.1 = (B.vertexPoint φ).1 →
      (a = b ∨ s(a, b) ∈ cyclicSides (corners Prod.fst l P t)) → IsNextSpot P l φ b.1 := by
    rintro t φ a b ha (rfl | hab)
    exacts [.inl ha, .inr ⟨t, a, b, hab, ha, rfl⟩]
  let M : BaseModel L (L.IsSpecialCell Ml) (3 * T₀.card + 1) K :=
    { Vertex := U
      tri := tri
      card_tri := (htri ▸ Finset.card_image_le : tri.card ≤ T₀.card).trans (by omega)
      card_mem := hcard₃
      map := fun x => restrictWeights U (m x)
      inv := fun y => mi (pushWeights Subtype.val y)
      bijOn := hRbij.comp hbij
      invOn := ⟨fun x hx => (congrArg mi (hRinv.1 (hbij.mapsTo hx))).trans (hinv.1 hx),
        fun y hy => by
          have := hinv.2 ((hRbij.symm hRinv.symm).mapsTo hy)
          simp only at this ⊢
          rw [this, hRinv.2 hy]⟩
      continuousOn_map :=
        (restrictWeights U).continuous_of_finiteDimensional.comp_continuousOn hmc
      continuousOn_inv := hmic.comp
        (LinearMap.continuous_of_finiteDimensional _).continuousOn (hRbij.symm hRinv.symm).mapsTo
      pieces_map := ((hasPiecesOn_affine (restrictWeights U).toAffineMap univ).comp hmp
        (mapsTo_univ _ _)).mono (one_mul K).le
      pieces_inv := by
        have h := hmip.comp (hasPiecesOn_affine
          (pushWeights (Subtype.val : U → _)).toAffineMap (trianglesSpace ↑tri))
          (hRbij.symm hRinv.symm).mapsTo
        exact (mul_one K) ▸ h
      place := fun p => vtx (cellSpot p)
      map_special := ?_
      place_injOn := ?_
      eq_of_lab := ?_
      side := side
      endBit := endBit
      reg := reg
      isClosed_reg := ?_
      reg_subset := ?_
      exists_reg := ?_
      exists_reg_inv := hsurj
      coherent := ?_ }
  · refine ⟨3 * T₀.card + 1, K, M, hcard, ?_, ?_, fun C hsub hiff => ?_⟩
    · refine hK.trans ((Nat.mul_le_mul_left _ (hpoly Lt hLt)).trans ?_)
      calc (3 * Fintype.card Φ + 1) * (Fintype.card Φ + 2) ^ 40
          ≤ (Fintype.card Φ + 2) ^ 2 * (Fintype.card Φ + 2) ^ 40 := by gcongr; nlinarith
        _ = (Fintype.card Φ + 2) ^ 42 := by rw [← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
    · intro μ hμ φ ψ hφ hψ hv hv'
      obtain ⟨a, ha, haρ⟩ := hnext hμ hφ hv
      obtain ⟨b, hb, hbρ⟩ := hnext hμ hψ hv'
      have hb' := hstep ha (eq_or_side_of_inr (hρ μ hμ) haρ hbρ)
      rcases hb'.eq_or_exists hg hvertex (hP' hφ) with e | ⟨χ, -, e⟩
      · rw [hb] at e
        exact (by simpa [vertexPoint] using e : B.cellOf 0 ψ = B.cellOf 0 φ).symm
      · rw [hb] at e
        simp [vertexPoint, edgePoint] at e
    · exact hmarked C hsub hiff
  · -- linear on the special cells
    rintro σ ⟨φ, hσ, hsp⟩ x hx
    obtain ⟨ψ, hψ, hsub⟩ := exists_boundary_of_special hL.toIsPartOf hspecial hσ hsp (by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simpa [Finset.sum_eq_zero fun p _ => hx.2.2 p (Finset.notMem_empty p)] using hx.2.1)
    set z := pushWeights cellSpot x
    have hz : z ∈ weightsOn {(B.vertexPoint ψ).1, (B.edgePoint none ψ).1} := by
      rw [← image_cellSpot]
      exact pushWeights_mem _ ⟨hx.1, hx.2.1, fun p hp => hx.2.2 p fun h => hp (hsub h)⟩
    have hzP : ∀ g, z g ≠ 0 → g ∈ P ∧ (vtx g).1 = Sum.inr g := fun g hg' => by
      obtain ⟨p, rfl, hxp⟩ := exists_of_pushWeights_ne_zero _ hg'
      have hpσ : p ∈ σ := by_contra fun h => hxp (hx.2.2 p h)
      obtain ⟨k, rfl⟩ := B.mem_flagCells.1 (hσ hpσ)
      have hk := ProductLabels.isSpecialCell_cellPoint.1 (hsp _ hpσ)
      exact ⟨hP hk, hused hk⟩
    have hmz := congrArg (restrictWeights U) (hmside _ (hside ψ hψ) z hz)
    rw [spotMap_cellSpot, hp.linearCombination_pos_of_near fun g h => .inl (hzP g h).1,
      restrictWeights_elim fun g h => (hzP g h).2] at hmz
    funext w
    rw [hmz]
    simp only [z, pushWeights_apply cellSpot, map_sum, pushWeights_single, Finset.sum_apply,
      Pi.single_apply]
    rw [← Finset.sum_subset (Finset.subset_univ σ) fun p _ hp => by simp [hx.2.2 p hp]]
    exact Finset.sum_congr rfl fun p _ => if_congr eq_comm rfl rfl
  · -- places of special cells
    intro p hp q hq he
    obtain ⟨φ, hφ, hsp⟩ := hp
    obtain ⟨ψ, hψ, hsq⟩ := hq
    obtain ⟨k, c⟩ := p
    obtain ⟨j, d⟩ := q
    obtain rfl : B.cellOf k φ = c := hφ
    obtain rfl : B.cellOf j ψ = d := hψ
    have := congrArg Subtype.val he
    rw [show (⟨k, B.cellOf k φ⟩ : B.CellPoint) = B.cellPoint φ k from rfl,
      show (⟨j, B.cellOf j ψ⟩ : B.CellPoint) = B.cellPoint ψ j from rfl, hused hsp,
      hused hsq] at this
    exact cellSpot_injective (Sum.inr_injective this)
  · -- labels know their vertices
    intro μ hμ μ' hμ' φ ψ i i' hlab hsφ hsψ hv hv' ⟨w, hw⟩
    replace hsφ : L.IsSpecial Ml 0 φ := ProductLabels.isSpecialCell_cellPoint.1 hsφ
    replace hsψ : L.IsSpecial Ml 0 ψ := ProductLabels.isSpecialCell_cellPoint.1 hsψ
    obtain ⟨hwμ, hwμ'⟩ := Finset.mem_inter.1 hw
    obtain ⟨a, ha, haρ⟩ := hnext hμ hsφ hv
    obtain ⟨a', ha', haρ'⟩ := hnext hμ' hsψ hv'
    have hw₁ := Finset.mem_image_of_mem Subtype.val hwμ
    have hw₂ := Finset.mem_image_of_mem Subtype.val hwμ'
    rw [hμρ μ hμ] at hw₁
    rw [hμρ μ' hμ'] at hw₂
    obtain ⟨v, hv₁, e₁⟩ := Finset.mem_image.1 hw₁
    obtain ⟨v', hv₂, e₂⟩ := Finset.mem_image.1 hw₂
    obtain ⟨c, c', hcc, h₁, h₂⟩ := exists_common_corners (hρ μ hμ) (hρ μ' hμ') hv₁ hv₂
      (e₁.trans e₂.symm) haρ haρ'
    refine eq_of_isNextSpot hg hvertex (fun χ χ' h h' he => ?_) (hP' hsφ) (hP' hsψ)
      (hstep ha h₁) (hcc ▸ hstep ha' h₂)
    rw [← h, ← h']
    refine hL.vertex_eq χ χ' 1 (flipLevel (L.shift φ χ) i) (flipLevel (L.shift ψ χ') i')
      (by decide) ?_ he
    rw [ProductLabels.lab_shift hc h.symm i, ProductLabels.lab_shift hc h'.symm i']
    exact hlab
  · -- closed parts
    intro φ μ
    by_cases h : μ ∈ tri ∧ ∀ h : μ ∈ tri, B.componentOf φ = (T μ h).2
    · obtain ⟨hμ, hφ⟩ := h
      have heq : reg φ μ = ⋃ σ ∈ S.kindTriangles (T μ hμ).1 φ,
          (fun u => B.spotMap (pushWeights Prod.fst u)) ''
            (weightsOn σ ∩ f (T μ hμ) ⁻¹' weightsOn (ρ μ hμ)) := by
        ext x
        simp only [reg, mem_ofPred_eq, mem_iUnion₂]
        exact ⟨fun ⟨_, _, σ, hσ, hx⟩ => ⟨σ, hσ, hx⟩, fun ⟨σ, hσ, hx⟩ => ⟨hμ, hφ hμ, σ, hσ, hx⟩⟩
      rw [heq]
      exact S.isClosed_sidePart (hφ hμ) (hfc (T μ hμ)) _
    · convert isClosed_empty
      exact eq_empty_of_forall_notMem fun x ⟨hμ, hφ, _⟩ => h ⟨hμ, fun _ => hφ⟩
  · -- the parts lie over flag and triangle
    rintro φ μ x ⟨hμ, hφ, σ, hσ, u, ⟨hu, hfu⟩, rfl⟩
    refine ⟨hflag hσ hu, ?_⟩
    simp only
    rw [hm _ u (hKσ hφ hσ hu)]
    have hz := pushWeights_mem (ringEmb Prod.fst (T μ hμ)) (mem_preimage.1 hfu)
    rw [← hμρ μ hμ] at hz
    have hsub : μ.image Subtype.val ⊆ U := fun v hv => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hv
      exact w.2
    convert (restrictWeights_spec hsub hz).1
    ext w
    simp
  · -- they cover
    intro x hx
    obtain ⟨μ, hμ, hxμ⟩ := mem_iUnion₂.1 ((hRbij.comp hbij).mapsTo hx)
    obtain ⟨φ, hφ⟩ := hsurj μ hμ _ hxμ
    refine ⟨φ, μ, hμ, ?_⟩
    rw [comp_apply, hRinv.1 (hbij.mapsTo hx), hinv.1 hx] at hφ
    exact hφ
  · -- the sides agree
    intro φ φ' μ hμ μ' hμ' x hxr hxr' k hk w hw b
    obtain ⟨hμ, hφ, σ, hσ, u, ⟨hu, hfu⟩, hux⟩ := hxr
    obtain ⟨hμ', hφ', σ', hσ', u', ⟨hu', hfu'⟩, hux'⟩ := hxr'
    simp only at hux hux'
    have hcell : B.cellOf k φ = B.cellOf k φ' := by
      obtain ⟨j, hj⟩ := BaseModel.exists_of_ne_zero
        (hux' ▸ hflag hσ' hu') (p := B.cellPoint φ k) hk
      obtain ⟨rfl, hj'⟩ := B.cellPoint_eq_iff.1 hj
      exact hj'.symm
    have hspace : ∀ {t : Bool × B.Component} {φ σ u}, B.componentOf φ = t.2 →
        σ ∈ S.kindTriangles t.1 φ → u ∈ weightsOn σ →
          pushWeights Prod.fst u ∈ trianglesSpace (B.refinedFaces S.T S.F) :=
      fun hφ hσ hu => by
        rw [← S.patchFaces_treeTriangles]
        exact mem_biUnion ⟨_, _, S.mem_treeTriangles.2 ⟨_, hφ, hσ⟩, rfl⟩ (pushWeights_mem _ hu)
    have huu : pushWeights Prod.fst u = pushWeights Prod.fst u' :=
      (bijOn_spotMap B S.T S.F).injOn (hspace hφ hσ hu) (hspace hφ' hσ' hu') (hux.trans hux'.symm)
    have e₁ := hm _ u (hKσ hφ hσ hu)
    have e₂ := hm _ u' (hKσ hφ' hσ' hu')
    rw [hux] at e₁
    rw [hux'] at e₂
    have hv : pushWeights (ringEmb Prod.fst (T μ hμ)) (f (T μ hμ) u) w.1 ≠ 0 := by
      rw [← e₁]; exact hw
    have hs := S.xor_cornerBits_eq_shift hpw hp hf hfb hbit hφ hσ hφ' hσ' hu hu' (hρ μ hμ)
      (hρ μ' hμ') hfu hfu' huu (e₁.symm.trans e₂) hv
    simp only [side, endBit, dif_pos hμ, dif_pos hμ']
    rw [hs]
    exact ProductLabels.lab_shift hc hcell (some b)

end LowDimensionalTopology.Tower.Bundle
