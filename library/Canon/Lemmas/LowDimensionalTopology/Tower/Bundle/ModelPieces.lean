/-
The pieces of the map onto the complex over a model.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ModelMap
import Canon.Lemmas.LowDimensionalTopology.Tower.Glue

/-!
# The map onto the complex over a model is piecewise affine

On the points over a region of a flag the weights and level are read back linearly, mapped and
set on the staircase; on the points with fixed labels the map is linear.  These closed sets are
boundedly many, so the map and its inverse are continuous with boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.Bundle.BaseModel.pieces_modelMap`.
-/

open Set Function Manifold3
open NormalSurfaces.Haken (memberFace)

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

section

variable {N N' V W : Type*} [Fintype N] [Fintype N'] [Fintype V] [Fintype W] [DecidableEq N]
  [DecidableEq N'] [DecidableEq V]

/-- Weights on vertices and the level read from a labelled point. -/
def readWeights (lam : Fin 3 × Level → N) (c : Fin 3 → V) : (N → ℝ) →ₗ[ℝ] (V → ℝ) × ℝ :=
  ((pushWeights c).prodMap LinearMap.id).comp (readStair lam)

omit [Fintype N] in
theorem readWeights_stairPoint {lam : Fin 3 × Level → N} {c : Fin 3 → V} (hlam : Injective lam)
    (hc : Injective c) {σ : Finset V} (hσ : ↑σ ⊆ range c) {u : V → ℝ} (hu : u ∈ weightsOn σ)
    {z : ℝ} (hz : |z| ≤ 1) : readWeights lam c (stairPoint lam (u ∘ c) z) = (u, z) := by
  rw [readWeights, LinearMap.comp_apply,
    readStair_stairPoint hlam (Y := u ∘ c) (fun k => hu.1 _) ((sum_comp hu hc hσ).symm ▸ hz),
    LinearMap.prodMap_apply, LinearMap.id_apply,
    pushWeights_comp_self hc fun v hv => hσ (by_contra fun h => hv (hu.2.2 v h))]

omit [DecidableEq N] [DecidableEq V] in
/-- Mapped weights and a turned level, read linearly and set on a staircase. -/
theorem stairMap_pieces {K : ℕ} {f : (V → ℝ) → W → ℝ} {X : Set (V → ℝ)}
    (R : (N → ℝ) →ₗ[ℝ] (V → ℝ) × ℝ) {S : Set (N → ℝ)} (hS : MapsTo (fun x => (R x).1) S X)
    (hf : ContinuousOn f X) (hK : HasPiecesOn K f X) (lam : Fin 3 × Level → N') (c : Fin 3 → W)
    (b : Bool) :
    ContinuousOn (fun x => stairPoint lam (f (R x).1 ∘ c) (sideSign b (R x).2)) S ∧
      HasPiecesOn (729 * K) (fun x => stairPoint lam (f (R x).1 ∘ c) (sideSign b (R x).2)) S := by
  let G : (N → ℝ) → (Fin 3 → ℝ) × ℝ := fun x => (f (R x).1 ∘ c, sideSign b (R x).2)
  have hR : Continuous R := R.continuous_of_finiteDimensional
  let sgn : ℝ →ₗ[ℝ] ℝ := (if b then (1 : ℝ) else -1) • LinearMap.id
  have hsgn : ∀ t, sgn t = sideSign b t := fun t => by cases b <;> simp [sgn, sideSign]
  have hG : ContinuousOn G S := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact (Pi.continuous_precomp c).comp_continuousOn (hf.comp hR.fst.continuousOn hS)
    · exact ((sgn.continuous_of_finiteDimensional.comp hR.snd).congr fun x => hsgn _).continuousOn
  have hGK : HasPiecesOn K G S := by
    obtain ⟨A, hA⟩ := hK
    refine ⟨fun i => ((LinearMap.funLeft ℝ ℝ c).toAffineMap.comp
      ((A i).comp ((LinearMap.fst ℝ _ _).comp R).toAffineMap)).prod
        (sgn.comp ((LinearMap.snd ℝ _ _).comp R)).toAffineMap, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := hA _ (hS hx)
    refine ⟨i, ?_⟩
    simp only [AffineMap.prod_apply, AffineMap.coe_comp, LinearMap.coe_toAffineMap,
      LinearMap.coe_comp, LinearMap.coe_fst, LinearMap.coe_snd, comp_apply, hsgn, ← hi, G]
    rfl
  refine ⟨?_, ?_⟩
  · show ContinuousOn ((fun p : (Fin 3 → ℝ) × ℝ => stairPoint lam p.1 p.2) ∘ G) S
    exact continuous_stairPoint.comp_continuousOn hG
  · show HasPiecesOn (729 * K) ((fun p : (Fin 3 → ℝ) × ℝ => stairPoint lam p.1 p.2) ∘ G) S
    exact HasPiecesOn.comp (hasPiecesOn_stairPoint (lam := lam)) hGK (mapsTo_univ _ _)

omit [Fintype N] [DecidableEq N] [DecidableEq N'] in
/-- A map equal on finitely many closed sets to maps with pieces. -/
theorem pieces_of_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    [Fintype ι] {K : ℕ} {S : ι → Set E} {h : E → N' → ℝ} (F : ι → E → N' → ℝ)
    (hS : ∀ i, IsClosed (S i)) (he : ∀ i, EqOn h (F i) (S i))
    (hc : ∀ i, ContinuousOn (F i) (S i)) (hK : ∀ i, HasPiecesOn K (F i) (S i)) :
    ContinuousOn h (⋃ i, S i) ∧ HasPiecesOn (Fintype.card ι * K) h (⋃ i, S i) := by
  refine ⟨(locallyFinite_of_finite S).continuousOn_iUnion hS fun i => (hc i).congr (he i), ?_⟩
  rw [← (Fintype.equivFin ι).symm.surjective.iUnion_comp S]
  exact HasPiecesOn.iUnion fun i => (hK _).congr (he _).symm

end

namespace BaseModel

variable {Φ : Type} [Fintype Φ] {B : FlagSurface Φ} [Fintype B.CellPoint]
  [DecidableEq B.CellPoint] {d : ℕ × List (List ℕ)} {L : ProductLabels B (d.1 + 1)} {s K : ℕ}
  {M : BaseModel L (L.IsSpecialCell d.2) s K}

/-- **The map and its inverse have boundedly many pieces.** -/
theorem pieces_modelMap (hL : L.IsSeparatedPart d.2) (hM : M.HasLoneVertices) :
    ContinuousOn M.modelMap (tetrahedraSpace d) ∧
      HasPiecesOn ((Fintype.card Φ * s + 1) * (729 * K + 1)) M.modelMap (tetrahedraSpace d) ∧
      ∃ g, InvOn g M.modelMap (tetrahedraSpace d) (trianglesSpace ↑M.modelSimplices) ∧
        ContinuousOn g (trianglesSpace ↑M.modelSimplices) ∧
        HasPiecesOn ((Fintype.card Φ * s + 1) * (729 * K + 1)) g
          (trianglesSpace ↑M.modelSimplices) := by
  classical
  have hbij := bijOn_modelMap (M := M) hL hM
  let S : Option (Φ × M.tri) → Set (Fin (d.1 + 1) → ℝ) := fun o => o.elim
    (tetrahedraSpace d ∩ {x | ∀ i, ¬ L.IsFixed d.2 i → x i = 0})
    fun x => (fun p => L.flagPoint x.1 p.1 p.2) '' (M.reg x.1 x.2.1 ×ˢ Icc (-1) 1)
  have hcomp : IsCompact (tetrahedraSpace d) := by
    rw [show tetrahedraSpace d = ⋃ m ∈ d.2.toFinset, weightsOn (memberFace d m) by
      ext x; simp [mem_tetrahedraSpace_iff]]
    exact d.2.toFinset.finite_toSet.isCompact_biUnion fun m _ => isCompact_weightsOn _
  have hS : ∀ o, IsCompact (S o) := by
    rintro (_ | ⟨φ, μ⟩)
    · refine hcomp.inter_right ?_
      simp only [ofPred_forall]
      exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
    · refine (((isCompact_weightsOn (B.flagCells φ)).of_isClosed_subset (M.isClosed_reg φ μ.1)
        fun y hy => (M.reg_subset φ μ.1 y hy).1).prod isCompact_Icc).image ?_
      exact continuous_stairPoint.comp (((Pi.continuous_precomp (B.cellPoint φ)).comp
        continuous_fst).prodMk continuous_snd)
  have hcover : tetrahedraSpace d = ⋃ o, S o := by
    refine subset_antisymm (fun x hx => mem_iUnion.2 ?_) (iUnion_subset ?_)
    · by_cases hI : L.IsInside x
      · obtain ⟨φ, μ, y, z, hy, hz, rfl, -⟩ := isImage_modelMap (M := M) hL hx hI
        exact ⟨some (φ, μ), (y, z), ⟨hy, abs_le.1 hz⟩, rfl⟩
      · obtain ⟨m, hm, hxm⟩ := ProductLabels.exists_outside hx hI
        exact ⟨none, hx, fun i hi => by_contra fun g => hi (ProductLabels.isFixed_of_mem_outside hm
          (mem_memberFace.1 (by_contra fun h => g (hxm.2.2 i h))))⟩
    · rintro (_ | ⟨φ, μ⟩) x hx
      · exact hx.1
      · obtain ⟨⟨y, z⟩, ⟨hy, -⟩, rfl⟩ := hx
        exact (ProductLabels.flagPoint_mem hL.toIsPartOf (M.reg_subset φ μ.1 y hy).1 z).1
  let Rs := fun φ => readWeights (L.flagLabel φ) (B.cellPoint φ)
  let Rt := fun μ => readWeights (M.triLabel μ) (M.corner μ)
  let F : Option (Φ × M.tri) → (Fin (d.1 + 1) → ℝ) → _ := fun o => o.elim
    (pushWeights (Sum.inl : Fin (d.1 + 1) → Fin (d.1 + 1) ⊕ M.Vertex × Level))
    fun x a => stairPoint (M.triLabel x.2) (M.map (Rs x.1 a).1 ∘ M.corner x.2)
      (sideSign (!M.side x.1 x.2.1) (Rs x.1 a).2)
  let G : Option (Φ × M.tri) → (Fin (d.1 + 1) ⊕ M.Vertex × Level → ℝ) → _ := fun o => o.elim
    (LinearMap.funLeft ℝ ℝ (Sum.inl : Fin (d.1 + 1) → Fin (d.1 + 1) ⊕ M.Vertex × Level))
    fun x a => stairPoint (L.flagLabel x.1) (M.inv (Rt x.2 a).1 ∘ B.cellPoint x.1)
      (sideSign (!M.side x.1 x.2.1) (Rt x.2 a).2)
  have hval : ∀ o, ∀ x ∈ S o, M.modelMap x = F o x ∧ G o (M.modelMap x) = x := by
    rintro (_ | ⟨φ, μ⟩) x hx
    · have e := modelMap_eq_push (M := M) hL hx.1 fun i hi => by_contra fun g => hi (hx.2 i g)
      refine ⟨e, funext fun i => ?_⟩
      show M.modelMap x (Sum.inl i) = x i
      rw [e, pushWeights_apply_of_injective Sum.inl_injective]
    · obtain ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩ := hx
      obtain ⟨hyf, hym⟩ := M.reg_subset φ μ.1 y hy
      have e := modelMap_eq hL ⟨φ, μ, y, z, hy, abs_le.2 hz, rfl, rfl⟩
      simp only [F, G, Option.elim_some, Rs, Rt]
      rw [e, ProductLabels.flagPoint, triPoint,
        readWeights_stairPoint (L.flagLabel_injective φ) (B.cellPoint_injective φ)
          (ProductLabels.flagCells_subset_range φ) hyf (abs_le.2 hz),
        readWeights_stairPoint (M.triLabel_injective hL hM μ) (M.corner_injective μ)
          (M.range_corner μ).ge hym ((abs_sideSign _ _).trans_le (abs_le.2 hz))]
      refine ⟨rfl, ?_⟩
      simp only [M.invOn.1 (mem_space_of_flag hyf), sideSign_sideSign, Bool.xor_self]
      rfl
  have hcard : Fintype.card (Option (Φ × M.tri)) * (729 * K + 1) ≤
      (Fintype.card Φ * s + 1) * (729 * K + 1) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe]
    gcongr
    exact M.card_tri
  have hF : ∀ o, ContinuousOn (F o) (S o) ∧ HasPiecesOn (729 * K + 1) (F o) (S o) := by
    rintro (_ | ⟨φ, μ⟩)
    · exact ⟨(LinearMap.continuous_of_finiteDimensional _).continuousOn,
        (hasPiecesOn_affine (pushWeights
          (Sum.inl : Fin (d.1 + 1) → Fin (d.1 + 1) ⊕ M.Vertex × Level)).toAffineMap
          (S none)).mono (by omega)⟩
    · refine (stairMap_pieces (Rs φ) ?_ M.continuousOn_map M.pieces_map _ _ _).imp id
        fun h => h.mono (by omega)
      rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      obtain ⟨hyf, -⟩ := M.reg_subset φ μ.1 y hy
      simp only [Rs, ProductLabels.flagPoint]
      rw [readWeights_stairPoint (L.flagLabel_injective φ) (B.cellPoint_injective φ)
          (ProductLabels.flagCells_subset_range φ) hyf (abs_le.2 hz)]
      exact mem_space_of_flag hyf
  obtain ⟨hcont, hpieces⟩ := pieces_of_cover F (fun o => (hS o).isClosed)
    (fun o x hx => (hval o x hx).1) (fun o => (hF o).1) (fun o => (hF o).2)
  rw [← hcover] at hcont hpieces
  refine ⟨hcont, hpieces.mono hcard, invFunOn M.modelMap (tetrahedraSpace d), hbij.invOn_invFunOn,
    ?_⟩
  have hSd : ∀ o, S o ⊆ tetrahedraSpace d := fun o => hcover ▸ subset_iUnion S o
  have hG : ∀ o, ContinuousOn (G o) (M.modelMap '' S o) ∧
      HasPiecesOn (729 * K + 1) (G o) (M.modelMap '' S o) := by
    rintro (_ | ⟨φ, μ⟩)
    · exact ⟨(LinearMap.continuous_of_finiteDimensional _).continuousOn,
        (hasPiecesOn_affine (LinearMap.funLeft ℝ ℝ Sum.inl).toAffineMap
          (M.modelMap '' S none)).mono (by omega)⟩
    · refine (stairMap_pieces (Rt μ) ?_ M.continuousOn_inv M.pieces_inv _ _ _).imp id
        fun h => h.mono (by omega)
      rintro _ ⟨_, ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩, rfl⟩
      obtain ⟨-, hym⟩ := M.reg_subset φ μ.1 y hy
      simp only [Rt]
      rw [modelMap_eq hL ⟨φ, μ, y, z, hy, abs_le.2 hz, rfl, rfl⟩, triPoint,
        readWeights_stairPoint (M.triLabel_injective hL hM μ) (M.corner_injective μ)
          (M.range_corner μ).ge hym ((abs_sideSign _ _).trans_le (abs_le.2 hz))]
      exact mem_biUnion μ.2 hym
  have himg : trianglesSpace (↑M.modelSimplices : Set (Finset _)) = ⋃ o, M.modelMap '' S o := by
    rw [← hbij.image_eq, hcover, image_iUnion]
  rw [himg]
  refine (pieces_of_cover G (fun o => ((hS o).image_of_continuousOn (hcont.mono (hSd o))).isClosed)
    (fun o a ha => ?_) (fun o => (hG o).1) (fun o => (hG o).2)).imp id fun h => h.mono hcard
  obtain ⟨x, hx, rfl⟩ := ha
  rw [(hval o x hx).2]
  exact hbij.invOn_invFunOn.1 (hSd o hx)

end BaseModel

end LowDimensionalTopology.Tower.Bundle
