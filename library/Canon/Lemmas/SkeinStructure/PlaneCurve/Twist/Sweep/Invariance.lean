/-
The Euler characteristic of the good chains does not change at a jump.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.BinaryPairs
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Constructible
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.GoodFrame
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Graded
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.RationalMaps
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.RefineFlag

/-!
# The sweep across one jump

The coarse chains at `J` fall into finitely many constructible pieces with rational frames of one
pair each.  Above a piece the good chains at `J - σ` are its product with the level flags of the
pair, by piecewise rational maps both ways, and these flags have Euler characteristic one when the
piece consists of good chains at `J`, and zero otherwise.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_goodChains_sweep`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D J J1 l : ℕ} {σ : ℤ}

/-- A level flag is read off its refined chain when each of its homogeneous vectors is. -/
theorem unrefineFlag_eq_of_component {b : μ.cells → ChainWindow f l → ℂ}
    {a : End ℂ (μ.cells → ℂ)} {η : Dual ℂ (μ.cells → ℂ)}
    {P : Submodule ℂ (μ.cells × μ.cells → ℂ)}
    (hP : P ∈ levelFlags μ σ
      (fun c => gradePiece (frameDegree μ D J) (-(c : ZMod D) * J)) a η)
    (h : ∀ p q : μ.cells, ∀ ξ ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p),
      ξ ∈ P.map (LinearMap.funLeft ℂ ℂ (Prod.mk q)) ↔
        mulX (chainBound f.natDegree l) f.natDegree (Fintype.linearCombination ℂ b ξ) ∈
          periodic (chainBound f.natDegree l) f.natDegree D
            (fun u => (refineFlag f μ D J l σ b P).map (LinearMap.funLeft ℂ ℂ (Prod.mk u)))
            ((D : ℤ) + cellResidue D J p.1 + σ * content q.1).toNat) :
    unrefineFlag f μ D J l σ b (refineFlag f μ D J l σ b P) = P := by
  obtain ⟨B, hB, -, -, hPB⟩ := hP
  have hcomp : ∀ q : μ.cells, P.map (LinearMap.funLeft ℂ ℂ (Prod.mk q)) =
      levelSpan μ σ B (σ * content q.1) := fun q => by rw [hPB, map_funLeft_tupleSubspace]
  conv_rhs => rw [hPB]
  refine congrArg tupleSubspace (funext fun q => le_antisymm (iSup_le fun p ξ hξ => ?_) ?_)
  · rw [← hcomp]
    exact (h p q ξ hξ.1).2 hξ.2
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    refine Submodule.mem_iSup_of_mem p ⟨hB p, (h p q (B p) (hB p)).1 ?_⟩
    rw [hcomp]
    exact mem_levelSpan_self B hp

/-- **A family that is a product over a piece.** If over the points of `R` the subspaces of `S`
with that image under `C` are parametrised by `L`, by piecewise rational maps both ways, those
over `R` have the Euler characteristic of `R` times that of `L`. -/
theorem chi_preimage_eq_mul {ι κ ω : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ω] [DecidableEq ω] {S : Set (Submodule ℂ (ι → ℂ))}
    {L : Set (Submodule ℂ (κ → ℂ))} {C : Submodule ℂ (ι → ℂ) → Submodule ℂ (ω → ℂ)}
    {F : (ω × ω × Bool → ℝ) → Submodule ℂ (κ → ℂ) → Submodule ℂ (ι → ℂ)}
    {G : (ω × ω × Bool → ℝ) → Submodule ℂ (ι → ℂ) → Submodule ℂ (κ → ℂ)}
    {R : Set (ω × ω × Bool → ℝ)} (hR : IsConstructible R)
    (hS : IsConstructible (subspaceCoord '' S)) (hL : IsConstructible (subspaceCoord '' L))
    (hC : IsRationalFamily (fun y => C (LinearMap.range (toMatrix y).toLin'))
      (subspaceCoord '' S))
    (hF : IsRationalFamily (fun z => F (z ∘ Sum.inl)
      (LinearMap.range (toMatrix (z ∘ Sum.inr)).toLin')) (coordProd R (subspaceCoord '' L)))
    (hG : IsRationalFamily (fun y => G (subspaceCoord (C (LinearMap.range (toMatrix y).toLin')))
        (LinearMap.range (toMatrix y).toLin'))
      (subspaceCoord '' S ∩
        (fun y => subspaceCoord (C (LinearMap.range (toMatrix y).toLin'))) ⁻¹' R))
    (hbij : ∀ x ∈ R, BijOn (F x) L {P ∈ S | subspaceCoord (C P) = x})
    (hleft : ∀ x ∈ R, ∀ Q ∈ L, G x (F x Q) = Q) :
    chi (subspaceCoord '' S ∩
      (fun y => subspaceCoord (C (LinearMap.range (toMatrix y).toLin'))) ⁻¹' R) =
        chi R * subspaceChi L := by
  set φ := fun y : ι × ι × Bool → ℝ =>
    subspaceCoord (C (LinearMap.range (toMatrix y).toLin'))
  have hφ : ∀ P, φ (subspaceCoord P) = subspaceCoord (C P) := fun P => by
    simp only [φ, range_toMatrix_subspaceCoord]
  rw [subspaceChi, ← chi_coordProd hR hL]
  refine chi_eq_of_piecewiseRational_invOn
    (isConstructible_preimage_of_piecewiseRational hS (hC.coord_apply ·) hR) (hR.coordProd hL)
    (f := fun y => Sum.elim (φ y) (subspaceCoord (G (φ y) (LinearMap.range (toMatrix y).toLin'))))
    (g := fun z => subspaceCoord (F (z ∘ Sum.inl)
      (LinearMap.range (toMatrix (z ∘ Sum.inr)).toLin'))) ?_ (hF.coord_apply ·) ?_ ?_ ⟨?_, ?_⟩
  · rintro (s | s)
    · exact (hC.coord_apply s).mono inter_subset_left
    · exact hG.coord_apply s
  · rintro _ ⟨⟨P, hP, rfl⟩, hy⟩
    obtain ⟨Q, hQ, hQP⟩ := (hbij _ hy).surjOn ⟨hP, (hφ P).symm⟩
    have hU := hleft _ hy Q hQ
    rw [hQP] at hU
    refine ⟨by simpa only [Sum.elim_comp_inl, mem_preimage] using hy, Q, hQ, ?_⟩
    rw [Sum.elim_comp_inr, range_toMatrix_subspaceCoord, hU]
  · rintro z ⟨hz₁, Q, hQ, hz₂⟩
    obtain ⟨hP, hco⟩ := (hbij _ hz₁).mapsTo hQ
    refine ⟨⟨_, hP, by simp only [← hz₂, range_toMatrix_subspaceCoord]⟩, ?_⟩
    show φ _ ∈ R
    simp only [← hz₂, range_toMatrix_subspaceCoord, hφ, hco]
    exact hz₁
  · rintro _ ⟨⟨P, hP, rfl⟩, hy⟩
    obtain ⟨Q, hQ, hQP⟩ := (hbij _ hy).surjOn ⟨hP, (hφ P).symm⟩
    have hU := hleft _ hy Q hQ
    rw [hQP] at hU
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, range_toMatrix_subspaceCoord]
    rw [hU, hQP]
  · rintro z ⟨hz₁, Q, hQ, hz₂⟩
    obtain ⟨-, hco⟩ := (hbij _ hz₁).mapsTo hQ
    simp only [← hz₂, range_toMatrix_subspaceCoord, hφ]
    rw [hco, hleft _ hz₁ Q hQ, hz₂]
    funext s
    rcases s with s | s <;> rfl

/-- The coordinates of the chains of tuples. -/
abbrev ChainCoord (f : Polynomial (PowerSeries ℂ)) (D l : ℕ) : Type :=
  (Fin D × ChainWindow f l) × (Fin D × ChainWindow f l) × Bool → ℝ

/-- **One piece.** Over coarse chains with piecewise rational frames of one pair, the good chains
at the next index are the product with the level flags of the pair. -/
theorem chi_goodChains_piece (hD : 0 < D) (hμ : μ.cells.card = f.natDegree)
    (hσ : σ = 1 ∨ σ = -1) {a : End ℂ (μ.cells → ℂ)} {η : Dual ℂ (μ.cells → ℂ)}
    {R : Set (ChainCoord f D l)} (hR : IsConstructible R)
    {c : ChainCoord f D l → μ.cells → ChainWindow f l → ℂ}
    (hc : ∀ p i, IsPiecewiseRationalOn (fun x => c x p i) R)
    (hchain : ∀ x ∈ R, x = subspaceCoord (frameChain f μ D J l (c x)))
    (hbij : ∀ x ∈ R, BijOn (refineFlag f μ D J l σ (c x))
      (levelFlags μ σ (fun k => gradePiece (frameDegree μ D J) (-(k : ZMod D) * J)) a η)
      {P ∈ goodChains f μ D J1 l | coarsen f μ D J l σ P = frameChain f μ D J l (c x)})
    (hleft : ∀ x ∈ R, ∀ P ∈ levelFlags μ σ
        (fun k => gradePiece (frameDegree μ D J) (-(k : ZMod D) * J)) a η,
      unrefineFlag f μ D J l σ (c x) (refineFlag f μ D J l σ (c x) P) = P) :
    chi (subspaceCoord '' goodChains f μ D J1 l ∩ (fun y : ChainCoord f D l =>
        subspaceCoord (coarsen f μ D J l σ (LinearMap.range (toMatrix y).toLin'))) ⁻¹' R) =
      chi R * subspaceChi
        (levelFlags μ σ (fun k => gradePiece (frameDegree μ D J) (-(k : ZMod D) * J)) a η) := by
  have hL : IsConstructible (subspaceCoord '' levelFlags μ σ
      (fun k => gradePiece (frameDegree μ D J) (-(k : ZMod D) * J)) a η) :=
    isConstructible_levelFlags _ (fun k : ℤ => -(k : ZMod D) * (J : ZMod D)) a η
  have hY := isConstructible_goodChains f μ D J1 l
  have hS : IsRationalFamily (fun y => LinearMap.range (toMatrix y).toLin')
      (subspaceCoord '' goodChains f μ D J1 l) :=
    IsRationalFamily.of_coord_eq fun x hx => by
      obtain ⟨W, -, rfl⟩ := hx
      rw [range_toMatrix_subspaceCoord]
  have hC := hS.coarsen (J := J) hD hμ hσ hY
  have hE := isConstructible_preimage_of_piecewiseRational hY (hC.coord_apply ·) hR
  refine chi_preimage_eq_mul (F := fun x => refineFlag f μ D J l σ (c x))
    (G := fun x => unrefineFlag f μ D J l σ (c x)) hR hY hL hC ?_ ?_ (fun x hx => ?_) hleft
  · refine IsRationalFamily.refineFlag ?_ (fun p i =>
      ((hc p i).comp_coordMap Sum.inl).mono fun z hz => hz.1) (hR.coordProd hL)
    refine ((IsRationalFamily.of_coord_eq (Φ := fun y => LinearMap.range (toMatrix y).toLin')
      (X := subspaceCoord '' levelFlags μ σ
        (fun k => gradePiece (frameDegree μ D J) (-(k : ZMod D) * J)) a η)
      fun x hx => ?_).comp_coordMap Sum.inr).mono fun z hz => hz.2
    obtain ⟨W, -, rfl⟩ := hx
    rw [range_toMatrix_subspaceCoord]
  · exact (hS.mono inter_subset_left).unrefineFlag
      (fun p i => (hC.mono inter_subset_left).comp hE (hc p i) fun y hy => hy.2) hE
  · have hset : {P ∈ goodChains f μ D J1 l | subspaceCoord (coarsen f μ D J l σ P) = x} =
        {P ∈ goodChains f μ D J1 l | coarsen f μ D J l σ P = frameChain f μ D J l (c x)} := by
      ext P
      refine and_congr_right fun _ => ?_
      conv_lhs => rw [hchain x hx]
      exact subspaceCoord_injective.eq_iff
    rw [hset]
    exact hbij x hx

open scoped Classical in
/-- **The sweep.** Passing a jump keeps the Euler characteristic of the good chains. -/
theorem subspaceChi_goodChains_sweep (hf : f.Monic) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree) (hσ : σ = 1 ∨ σ = -1) (hJ : J < D)
    (hord : KeepsOrder f.natDegree D J σ) (hJ₁ : J1 ≤ D) (hJJ : (J1 : ℤ) = J - σ)
    (hnD : f.natDegree ≤ D) :
    subspaceChi (goodChains f μ D J1 l) = subspaceChi (goodChains f μ D J l) := by
  classical
  have hD : 0 < D := by omega
  have : Nonempty μ.cells := by
    rw [← hμ] at hn
    exact (Finset.card_pos.1 hn).to_subtype
  set G : ℤ → Submodule ℂ (μ.cells → ℂ) :=
    fun c => gradePiece (frameDegree μ D J) (-(c : ZMod D) * J)
  obtain ⟨T, hT⟩ := exists_finite_graded_pairs (frameDegree μ D J) (J : ZMod D)
  choose K S b hS hSd hSU hSb hSspec using fun t : T =>
    exists_rational_frame_pieces f μ D J l t.1.1 t.1.2 hμ hD hJ.le
  let e := (Fintype.equivFin (Σ t : T, Fin (K t))).symm
  let R := fun m => S (e m).1 (e m).2 \
    ⋃ m' ∈ Finset.univ.filter (· < m), S (e m').1 (e m').2
  have hR : ∀ m, IsConstructible (R m) := fun m =>
    (hS _ _).diff (IsConstructible.iUnion_finset _ fun m' _ => hS _ _)
  have hRd : Pairwise fun m m' => Disjoint (R m) (R m') := fun m m' hne => by
    refine disjoint_left.2 fun x hx hx' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact hx'.2 (mem_iUnion₂.2 ⟨m, by simpa using h, hx.1⟩)
    · exact hx.2 (mem_iUnion₂.2 ⟨m', by simpa using h, hx'.1⟩)
  -- every coarse chain lies in a piece
  have hcover : ∀ P ∈ coarseChains f μ D J l, ∃ m, subspaceCoord P ∈ R m := by
    rintro _ ⟨b₀, hb₀, rfl⟩
    obtain ⟨a, η, hp⟩ := hb₀.exists_isFramePair hD hn
    obtain ⟨g, hg, t, ht, ha, hη⟩ := hT a η (hp.isNilpotent hb₀ hf hD hJ hn hμ)
      hp.map_gradePiece fun r hr => hp.gradePiece_le_ker hD hn hr
    have hB : ∀ p, (Pi.basisFun ℂ μ.cells).map g p ∈
        gradePiece (frameDegree μ D J) (frameDegree μ D J p) := fun p =>
      (hg _).le ⟨_, mem_gradePiece_iff.2 fun i hi => by
        simp [show i ≠ p from fun h => hi (h ▸ rfl)], rfl⟩
    have hb' := hb₀.change (B := (Pi.basisFun ℂ μ.cells).map g) hf hD hB
    have hp' := hp.change (B := (Pi.basisFun ℂ μ.cells).map g) hD hn hB
    have hchain := frameChain_change (f := f) (l := l) (b := b₀) hD hB
    have he : ((Pi.basisFun ℂ μ.cells).map g).equivFun = g.symm := LinearEquiv.ext fun v =>
      funext fun i => by simp
    rw [he, LinearEquiv.symm_symm] at hp'
    have ht1 : g.symm.toLinearMap ∘ₗ a ∘ₗ g.toLinearMap = t.1 :=
      LinearMap.ext fun v => by simp [ha]
    have ht2 : η ∘ₗ g.toLinearMap = t.2 := LinearMap.ext fun v => by simp [hη]
    rw [ht1, ht2] at hp'
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((hSU ⟨t, ht⟩).subset ⟨_, ⟨_, hb', hp', rfl⟩, rfl⟩)
    rw [hchain] at hk
    obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun m => subspaceCoord (frameChain f μ D J l b₀) ∈ S (e m).1 (e m).2) id
      ⟨e.symm ⟨⟨t, ht⟩, k⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [e.apply_symm_apply]
        exact hk⟩
    refine ⟨m₀, (Finset.mem_filter.1 hm₀).2, fun h => ?_⟩
    obtain ⟨m', hm', hx⟩ := mem_iUnion₂.1 h
    exact absurd (hmin m' (by simpa using hx)) (not_le.2 (Finset.mem_filter.1 hm').2)
  let sub : ChainCoord f D l → Submodule ℂ (Fin D × ChainWindow f l → ℂ) :=
    fun x => LinearMap.range (toMatrix x).toLin'
  have hsub : ∀ W, sub (subspaceCoord W) = W := range_toMatrix_subspaceCoord
  set Y₁ := subspaceCoord '' goodChains f μ D J1 l with hY₁def
  have hY₁ : IsConstructible Y₁ := isConstructible_goodChains f μ D J1 l
  have hY₀ : IsConstructible (subspaceCoord '' goodChains f μ D J l) :=
    isConstructible_goodChains f μ D J l
  have hsubF : IsRationalFamily sub Y₁ := IsRationalFamily.of_coord_eq (by
    rintro _ ⟨W, -, rfl⟩
    rw [hsub])
  set φ := fun y => subspaceCoord (coarsen f μ D J l σ (sub y))
  have hφ : ∀ t, IsPiecewiseRationalOn (fun y => (φ y t : ℂ)) Y₁ :=
    ((hsubF.coarsen hD hμ hσ hY₁).coord_apply ·)
  set E := fun m => Y₁ ∩ φ ⁻¹' R m
  have hE : ∀ m, IsConstructible (E m) := fun m =>
    isConstructible_preimage_of_piecewiseRational hY₁ hφ (hR m)
  have hsum₁ : subspaceChi (goodChains f μ D J1 l) = ∑ m, chi (E m) := by
    rw [subspaceChi, ← hY₁def, ← chi_iUnion_finset Finset.univ (fun m _ => hE m)
      fun m _ m' _ hne => ((hRd hne).preimage φ).mono inter_subset_right inter_subset_right]
    refine congrArg chi (subset_antisymm ?_ (iUnion₂_subset fun m _ => inter_subset_left))
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨m, hm⟩ := hcover _ (mapsTo_coarsen hf hord hD hJ.le hJ₁ hJJ hn hμ hP)
    refine mem_iUnion₂.2 ⟨m, Finset.mem_univ m, mem_image_of_mem _ hP, ?_⟩
    simpa [φ, hsub] using hm
  have hsum₀ : subspaceChi (goodChains f μ D J l) =
      ∑ m, chi (subspaceCoord '' goodChains f μ D J l ∩ R m) := by
    rw [subspaceChi, ← chi_iUnion_finset Finset.univ (fun m _ => hY₀.inter (hR m))
      fun m _ m' _ hne => (hRd hne).mono inter_subset_right inter_subset_right]
    refine congrArg chi (subset_antisymm ?_ (iUnion₂_subset fun m _ => inter_subset_left))
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨m, hm⟩ := hcover P (goodChains_subset_coarseChains hD hP)
    exact mem_iUnion₂.2 ⟨m, Finset.mem_univ m, mem_image_of_mem _ hP, hm⟩
  rw [hsum₁, hsum₀]
  refine Finset.sum_congr rfl fun m _ => ?_
  -- one piece
  set t := (e m).1
  set c := b t (e m).2
  have hc : ∀ x ∈ R m, IsFrame f μ D J l (c x) ∧ IsFramePair f μ D J l (c x) t.1.1 t.1.2 ∧
      x = subspaceCoord (frameChain f μ D J l (c x)) := fun x hx => hSspec t (e m).2 x hx.1
  rcases (R m).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · simp [E, hempty]
  obtain ⟨hb₀, hp₀, -⟩ := hc x₀ hx₀
  rw [show E m = _ from rfl, chi_goodChains_piece (J1 := J1) hD hμ hσ (hR m)
    (fun p i => ((hSb t (e m).2 p i).mono sdiff_subset).isPiecewiseRationalOn)
    (fun x hx => (hc x hx).2.2) (fun x hx =>
      bijOn_refineFlag (hc x hx).1 (hc x hx).2.1 hf hord hσ hD hnD hJ.le hJ₁ hJJ hn hμ)
    (fun x hx P hP => unrefineFlag_eq_of_component hP fun p q ξ hξ =>
      mem_component_iff (hc x hx).1 hf hord hσ hD hnD hJ.le hn hμ hP p q hξ),
    subspaceChi_levelFlags_graded μ σ hσ _ (J : ZMod D) _ _
      (hp₀.isNilpotent hb₀ hf hD hJ hn hμ) hp₀.map_gradePiece
      fun r hr => hp₀.gradePiece_le_ker hD hn hr]
  split_ifs with hgood
  · rw [mul_one, inter_eq_right.2 fun x hx => ?_]
    obtain ⟨hb, hp, hx'⟩ := hc x hx
    exact hx' ▸ mem_image_of_mem _ ((frameChain_mem_goodChains_iff hb hp hf hD hJ.le hn hμ).2 hgood)
  · rw [mul_zero, eq_comm]
    refine (congrArg chi (eq_empty_of_forall_notMem fun x hx => hgood ?_)).trans chi_empty
    obtain ⟨⟨P, hP, rfl⟩, hxR⟩ := hx
    obtain ⟨hb, hp, hx'⟩ := hc _ hxR
    exact (frameChain_mem_goodChains_iff hb hp hf hD hJ.le hn hμ).1
      (subspaceCoord_injective hx' ▸ hP)

end SkeinStructure.PlaneCurve

end
