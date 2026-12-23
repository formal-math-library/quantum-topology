import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.BandInsert
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.BentKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CarriedSurgery
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.GrownLeaf
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.GrowSurgery
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LiftBand
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteBand
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteOfBend
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteSlam

/-!
# Growing a tree that realises a motion

A tree that realises a motion in two layers grows at its upright leaf into a tree upright at a
leaf far out, beyond the old one. Surgery on the grown tree puts into lines at the other leaves,
at one new leaf and at the far leaf, up to isotopy near the slab, the first layer followed by the
second, carried along loops:
the bundle at the far leaf goes round through the old column, and after it the line of the new
leaf comes down across the old axis.

## Main definitions

* `Canon.Clasper.IsCarryLoop`: the loops along which the second layer is carried.

## Main results

* `Canon.Clasper.Realises.exists_grown`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (shadow point MeetsInLines IsTracks concat carried toSlab ofSlab slabConj SameType
  chartArcs)
open RouteData (leafPoint)
open ClaspModel (clamp)

namespace IsCoordChange

variable {H g : Fin 3 → ℝ → ℝ} (hd : IsCoordChange H g)
include hd

/-- Tracks given in the coordinates, seen in the plane. -/
theorem isTracks_planMap {C S : Set ℂ} {γ : ℂ → ℝ → ℂ} (h : IsTracks C S γ) :
    IsTracks (planMap H '' C) (planMap H '' S)
      fun q z => planMap H (γ (planMap g q) z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro _ ⟨q, hq, rfl⟩ <;> simp only [hd.planMap_inv_apply]
  · exact hd.contDiff_planMap.comp (h.contDiff q hq)
  · exact fun z hz => congrArg _ (h.ends q hq z hz)
  · exact fun z => mem_image_of_mem _ (h.mem q hq z)
  · rintro _ ⟨q', hq', rfl⟩ z he
    simp only [hd.planMap_inv_apply] at he
    exact congrArg _ (h.injective q hq q' hq' z (hd.plane.injective he))

/-- Tracks of the plane, seen in the coordinates. -/
theorem isTracks_planMap_inv {C S : Set ℂ} {γ : ℂ → ℝ → ℂ} (h : IsTracks C S γ) :
    IsTracks (planMap g '' C) (planMap g '' S)
      fun q z => planMap g (γ (planMap H q) z) :=
  IsCoordChange.isTracks_planMap
    ⟨hd.contDiff_inv, hd.contDiff, hd.strictMono_inv, hd.right_inv, hd.left_inv⟩ h

/-- The first tracks followed by the second carried along loops, seen in the plane. -/
theorem concat_carried_planMap {C S : Set ℂ} {σ γ δ : ℂ → ℝ → ℂ} (hγ : IsTracks C S γ)
    (hσ : IsTracks C S σ)
    (hwait : ∀ q ∈ S, ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), σ q z = σ q (1 / 2))
    (hδ : IsTracks C ((fun q => σ q (1 / 2)) '' S) δ) {q : ℂ} (hq : q ∈ S) (z : ℝ) :
    concat (1 / 4) (fun q z => planMap H (γ (planMap g q) z))
        (carried (fun q z => planMap H (σ (planMap g q) z))
          fun q z => planMap H (δ (planMap g q) z)) (planMap H q) z =
      planMap H (concat (1 / 4) γ (carried σ δ) q z) := by
  have hc : ∀ u, carried (fun q z => planMap H (σ (planMap g q) z))
      (fun q z => planMap H (δ (planMap g q) z)) (planMap H q) u =
        planMap H (carried σ δ q u) := fun u => by
    simp only [carried, hd.planMap_inv_apply]
    by_cases hu : 3 * u - 1 ∈ Ioo (0 : ℝ) 1
    · rw [hwait q hq u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      simp
    · rw [hδ.ends _ (mem_image_of_mem _ hq) _ hu]
      simp
  have ha : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  rcases le_total z (1 / 4) with hz | hz
  · rw [(hσ.carried hwait hδ).concat_of_le ha hq hz, concat, hc, hd.planMap_inv_apply,
      (hσ.carried hwait hδ).ends q hq _ fun h => absurd h.1 (not_lt.2
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)))]
    simp
  · rw [hγ.concat_of_ge ha hq hz, concat, hc, hd.planMap_inv_apply,
      hγ.ends q hq _ fun h => absurd h.2 (not_lt.2 ((one_le_div ha.1).2 hz))]
    simp

end IsCoordChange

/-- A map that moves only points of a set keeps every set containing it. -/
theorem mem_of_fixed_outside {X : Type*} {e : X → X} (he : Injective e) {A B : Set X}
    (hAB : A ⊆ B) (hfix : ∀ p ∉ A, e p = p) {p : X} (hp : p ∈ B) : e p ∈ B := by
  by_cases h : e p ∈ A
  · exact hAB h
  · exact (he (hfix _ h)).symm ▸ hp

variable {T : GraphClasper (standardOrientation 3)} {v : Fin T.numConstituents}
  {f : Fin 3 → ℝ → ℝ} {C S : Set ℂ} {F : PlaneMotion}

/-- The loops along which the second layer is carried, at the upright leaf `f` of the old tree and
the far leaf `f₂` of the grown one: the points of `S` and `Q` stay; the bundle `R` moves as one,
keeping its order, rises to the old axis and only then runs along it, past the middle; only after
that the point `p` comes down across the axis; all wait in the middle third of the time. -/
structure IsCarryLoop (f f₂ : Fin 3 → ℝ → ℝ) (S : Set ℂ) (p : ℂ) (R Q : Set ℂ)
    (σ : ℂ → ℝ → ℂ) (η ρ : ℝ → ℝ) (ξ : ℂ → ℝ → ℝ) : Prop where
  rest : ∀ q ∈ S ∪ Q, ∀ z, σ q z = q
  wait : ∀ q ∈ insert p S ∪ R ∪ Q, ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), σ q z = σ q (1 / 2)
  leaf_eq : ∀ z, σ p z = ⟨f 0 0, η z⟩
  leaf_mem : ∀ z, η z ∈ Icc (f 1 (-11 / 4)) p.im
  leaf_half : η (1 / 2) = f 1 (-11 / 4)
  bundle_eq : ∀ q ∈ R, ∀ z, σ q z = ⟨ξ q z, ρ z⟩
  row_mem : ∀ z, ρ z ∈ Icc (f₂ 1 0) (f 1 0)
  row_half : ρ (1 / 2) = f 1 0
  abscissa_mem : ∀ q ∈ R, ∀ z, ξ q z ∈ Icc (f 0 (-9 / 2)) (f 0 (29 / 10))
  abscissa_lt : ∀ q ∈ R, ∀ q' ∈ R, q.re < q'.re → ∀ z, ξ q z < ξ q' z
  row_of_ne : ∀ q ∈ R, ∀ z, ξ q z ≠ q.re → ρ z = f 1 0
  arrived : ∀ q ∈ R, ∀ z, η z ≤ f 1 0 → ρ z = f 1 0 ∧ f 0 0 < ξ q z

/-- A tree that realises a motion in two layers grows to a tree, upright at a leaf below all of
its plan, whose surgery on lines at the old other leaves, at `p` and at the far leaf gives, up to
isotopy near the slab, the first layer followed by the second carried along loops: the bundle
rises to the old axis and runs along it, then the line at `p` comes down across the axis. -/
theorem Realises.exists_grown (h : Realises T v f C S F) (hin : S ∪ freeColumn f ⊆ interior C)
    (hsouth : ∀ w ∈ S, w.re ∈ Icc (f 0 (-5)) (f 0 3) → f 1 3 < w.im)
    {K₀ : Knot} (hK₀ : MeetsInLines K₀ C S)
    (hc : ∀ z, F.toFun z ⟨f 0 0, f 1 (-11 / 4)⟩ = ⟨f 0 0, f 1 (-11 / 4)⟩)
    {g₁ g₂ : ℂ → ℝ → ℂ} (hg₁ : IsTracks C S g₁) (hg₂ : IsTracks C S g₂)
    (hrest₁ : ∀ q ∉ S, ∀ z, g₁ q z = q) (hrest₂ : ∀ q ∉ S, ∀ z, g₂ q z = q)
    (hsplit : ∀ q ∈ S, ∀ z, F.tracks q z = concat (1 / 2) g₁ g₂ q z)
    (havoid₁ : ∀ q ∈ S, ∀ z, g₁ q z ∉
      {w : ℂ | w.re ∈ Icc (f 0 (-1 / 2)) (f 0 2) ∧ w.im = f 1 0 ∨
        w.re = f 0 0 ∧ w.im ∈ Icc (f 1 (-11 / 4)) (f 1 3)})
    (havoid₂ : ∀ q ∈ S, ∀ z, g₂ q z ∉
      {w : ℂ | w.re ∈ Icc (f 0 (-9 / 2)) (f 0 (29 / 10)) ∧ w.im = f 1 0 ∨
        w.re ∈ Icc (f 0 (-9 / 2)) (f 0 (-33 / 10)) ∧ w.im ≤ f 1 0}) :
    ∃ (T₂ : GraphClasper (standardOrientation 3)) (v₂ : Fin T₂.numConstituents)
      (f₂ : Fin 3 → ℝ → ℝ) (C₂ : Set ℂ) (p : ℂ),
      T₂.IsTree ∧ T₂.IsStrict ∧ T₂.treeDegree = T.treeDegree + 1 ∧ IsUpright T₂ v₂ f₂ C₂ ∧
      C ⊆ C₂ ∧ p.re = f 0 0 ∧ p.im ∈ Ioo (f 1 2) (f 1 3) ∧ p ∈ interior C₂ ∧
      (∀ w ∈ planRect f₂ (-5) 7 (-4) 4, w ∈ interior C₂ ∧
        w.re ∈ Icc (f 0 (-9 / 2)) (f 0 (-33 / 10)) ∧ ∀ u ∈ C, w.im < u.im) ∧
      (∀ R ⊆ leafAxis f₂, ∀ Q ⊆ leafSide f₂, ∀ K : Knot,
        MeetsInLines K C₂ (insert p S ∪ R ∪ Q) → T₂.IsFor (range K.curve) ∧
          ∀ w ≠ v₂, T₂.kind w = .diskLeaf →
            ∃ P, T₂.DiskLeafMeets (range K.curve) w P ∧ P.card = 1) ∧
      (∀ u ∈ insert p S, ∃ w ≠ v₂, T₂.kind w = .diskLeaf ∧
        ∃ x ∈ slab, shadow (T₂.constituentChart w x) = u) ∧
      ∃ ψ, T₂.IsTamingMap ψ ∧ ∀ R ⊆ leafAxis f₂, ∀ Q ⊆ leafSide f₂, ∀ (K : Knot)
        (hK : MeetsInLines K C₂ (insert p S ∪ R ∪ Q)),
        ∃ (σ : ℂ → ℝ → ℂ) (η ρ : ℝ → ℝ) (ξ : ℂ → ℝ → ℝ),
          IsTracks C₂ (insert p S ∪ R ∪ Q) σ ∧
          IsCarryLoop f f₂ S p R Q σ η ρ ξ ∧
          ∃ (hτ : IsTracks C₂ (insert p S ∪ R ∪ Q) (concat (1 / 4) g₁ (carried σ g₂)))
            (K' : Knot), K'.curve = ψ ∘ K.curve ∧
              K'.IsotopicNear (PlaneMotion.slab C₂) (hK.insert hτ) := by
  classical
  obtain ⟨H, g, hHf, δ₀, hδ₀, hex⟩ := h.exists_leafModel hin hsouth hK₀
  obtain ⟨M, -, hM⟩ := hex (δ₀ / 2) ⟨by linarith, by linarith⟩
  have hd := hM.coord
  have hδ := M.delta_mem
  have hH0 : ∀ {x : ℝ}, x ∈ Icc (-49 / 10 : ℝ) (69 / 10) → H 0 x = f 0 x := fun hx =>
    hHf 0 (by norm_num [workBoxBound]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hH1 : ∀ {x : ℝ}, |x| ≤ 39 / 10 → H 1 x = f 1 x := fun {x} hx =>
    hHf 1 (by norm_num [workBoxBound]; exact abs_le.1 hx)
  have hgr : T.GrowRoom v M.δ := h.upright.growRoom ⟨hδ.1, by linarith [hδ.2]⟩
  obtain ⟨b⟩ := M.nonempty_bend
  obtain ⟨Sh, hSh, ⟨CS, -, hCS, hSfix⟩, hShear⟩ := b.exists_verticalShear
  obtain ⟨CW, -, hCW, hWfix⟩ := b.exists_support
  set D₀ : RouteData M := LeafModel.routeData b finite_empty (empty_subset _) finite_empty
    (empty_subset _) with hD₀
  set C' := D₀.C'
  have hLH := D₀.Lo_lt_Hi
  have hfar := M.farRow_lt
  have hcl18 := M.squeeze_mem (show (2 : ℝ) < 18 by norm_num)
  -- the isotopy in the coordinates, and what it keeps
  set E := b.isotopy.trans Sh with hEdef
  set Bx : Set V := {p | shadow p ∈ interior C' ∧ p 2 ∈ Ioo D₀.Lo D₀.Hi}
  have hboxBx : M.leafFrame.box ⊆ Bx :=
    LeafModel.bendBox_subset b finite_empty (empty_subset _) finite_empty (empty_subset _)
  have hE : ∀ q ∈ Bx, E.toFun 1 q ∈ Bx := fun q hq =>
    mem_of_fixed_outside (LeftInverse.injective (Sh.left_inv 1)) (hCS.trans hboxBx)
      (fun p hp => (hSfix p hp 1).1) (mem_of_fixed_outside
        (LeftInverse.injective (b.isotopy.left_inv 1)) (hCW.trans hboxBx)
        (fun p hp => (hWfix p hp 1).1) hq)
  have hrect : ∀ {w : ℂ}, w.re ∈ Icc (-5 : ℝ) 7 → w.im ∈ Icc (M.farRow - 4) 4 →
      w ∈ interior C' := fun h0 h1 => D₀.rect_subset ⟨h0, h1⟩
  have hbox : ∀ q ∈ M.region ∪ boxSqueeze M.δ '' growPieces, q ∈ Bx := fun q hq => by
    have htop : M.hi + 2 < D₀.Hi := by
      show _ < 2 * M.hi + 31 + 1
      linarith [M.lt_hi, hδ.1]
    rcases hq with hq | ⟨p, -, rfl⟩
    · obtain ⟨h1, h2⟩ := M.region_subset q hq
      exact ⟨LeafModel.C_subset_interior_plan b finite_empty (empty_subset _) finite_empty
        (empty_subset _) h1, by linarith [h2.1, D₀.Lo_lt], by linarith [h2.2]⟩
    · obtain ⟨⟨a, a'⟩, ⟨c, c'⟩, e, e'⟩ := ((boxSqueeze_props hδ.1).2.1 p).2
      exact ⟨hrect ⟨by simp [shadow]; linarith [hδ.2], by simp [shadow]; linarith [hδ.2]⟩
        ⟨by simp [shadow]; linarith [hδ.2], by simp [shadow]; linarith [hδ.2]⟩,
        by linarith [D₀.Lo_lt, M.lo_lt], by linarith [M.lt_hi]⟩
  obtain ⟨W₀, hW₀, hslab, heq⟩ := b.exists_eqOn_leafMap (δ := M.δ)
    (by simp [LeafModel.leafFrame]) (by simp [LeafModel.leafFrame])
    (M.strictMono_squeeze.monotone (by norm_num)) hδ.1 (by norm_num [LeafModel.leafFrame])
    (by simpa [LeafModel.leafFrame] using (M.squeeze_mem (show (2 : ℝ) < 5 by norm_num)).1)
    (M.strictMono_squeeze.monotone (by norm_num)) hShear
  obtain ⟨ψ, hψ, φ, hv, hφ, hfix, f₂, hup, hwork, haxis, hside, hf₂⟩ :=
    hM.exists_upright hgr hLH
      (LeafModel.isCompact_plan b finite_empty (empty_subset _) finite_empty (empty_subset _))
      E (b.contDiff_leafMap M.δ) (b.deriv_leafMap_pos hδ.1) hW₀ hslab heq
      (fun q hq => hE q (hbox q hq)) (fun q hq hs => by
        refine b.mem_newLeaf_of_shadow_mem (a := -3) (c := -2) (d := 2)
          (by simp [LeafModel.leafFrame]) (by simp [LeafModel.leafFrame])
          (M.strictMono_squeeze.monotone (by norm_num)) M rfl le_rfl
          (by simp [LeafModel.leafFrame]) (by simp [LeafModel.leafFrame])
          (by norm_num [LeafModel.leafFrame]) (by norm_num [LeafModel.leafFrame]) ?_
          (fun w hw => M.notMem_C_of_im_le (by
            change w.im ≤ M.farRow + 3 at hw
            linarith)) hq (M.strictMono_squeeze.monotone (by norm_num)) (fun s hs' => ?_) ?_
        · show min (sInf (Complex.im '' M.C)) 0 - 5 ≤ -5
          linarith [min_le_right (sInf (Complex.im '' M.C)) 0]
        · rw [(M.squeeze_props s).1 (abs_le.2 hs')]
          show s ∈ Icc (-3 : ℝ) (clamp 2 (2 + M.δ) 5)
          exact ⟨by linarith [hs'.1],
            by linarith [hs'.2, (M.squeeze_mem (show (2 : ℝ) < 5 by norm_num)).1]⟩
        · exact hSh 1 (b.isotopy.toFun 1 q) ▸ hs)
  set G := (GraphClasper.grow hgr).transport ψ.isOpenPush_end (subset_univ _) with hG
  set T₂ := G.rechart hv hφ hfix with hT₂
  set p : ℂ := planMap H (leafPoint (M := M)) with hp
  have hpre : p.re = f 0 0 := hH0 (x := 0) ⟨by norm_num, by norm_num⟩
  have hpim : p.im = f 1 (clamp 2 (2 + M.δ) 18) :=
    hH1 (x := clamp 2 (2 + M.δ) 18)
      (abs_le.2 ⟨by linarith [hcl18.1], by linarith [hcl18.2, hδ.2]⟩)
  have hinC : ∀ {w : ℂ}, w ∈ interior C' → planMap H w ∈ interior (planMap H '' C') :=
    fun hw => by
      have e : planMap H '' interior C' = interior (planMap H '' C') := hd.plane.image_interior C'
      exact e ▸ mem_image_of_mem _ hw
  have hCC : C ⊆ planMap H '' C' := fun w hw =>
    ⟨planMap g w, D₀.C_subset (hM.C_eq ▸ mem_image_of_mem _ hw), hd.planMap_apply_inv w⟩
  have hinjP : Injective (productMap H) := LeftInverse.injective hd.productMap_inv_apply
  -- the knot that witnesses the old tree
  have hγ₀ : ∀ q ∈ M.region, productMap H q ∈ range K₀.curve ↔ shadow q ∈ M.S := fun q hq => by
    rw [hM.region_eq, mem_preimage] at hq
    have hs := interior_subset (h.upright.region_subset hq)
    rw [hM.S_eq, hd.mem_image_inv, ← shadow_productMap]
    exact ⟨fun hm => (hK₀.inter_slab.subset ⟨hm, hs⟩).1,
      fun hm => (hK₀.inter_slab.symm.subset ⟨hm, hs.2⟩).1⟩
  obtain ⟨hfor₀, hone₀⟩ := h.isFor ∅ (empty_subset _) ∅ (empty_subset _) K₀ (by simpa using hK₀)
  obtain ⟨φT, hφT, hcarried⟩ : ∃ φT, G.IsTamingMap φT ∧ ∀ (K K₁ : Knot) (χ : V → V),
      (GraphClasper.grow hgr).IsTamingMap χ →
      (GraphClasper.grow hgr).IsFor (ψ.endDiffeomorph.symm '' range K.curve) →
      range K₁.curve = ψ.endDiffeomorph.symm '' range K.curve →
      ∀ s t, K₁.curve s = ψ.endDiffeomorph.symm (K.curve t) →
        SameRay ℝ (deriv K₁.curve s) (deriv (ψ.endDiffeomorph.symm ∘ K.curve) t) →
        G.IsFor (range K.curve) ∧
          ∃ L L₁ : Knot, L.curve = φT ∘ K.curve ∧ L₁.curve = χ ∘ K₁.curve ∧
            ∀ A, (GraphClasper.grow hgr).region ⊆ A →
              L.IsotopicNear (ψ.toFun 1 '' A) (L₁.move ψ) := by
    obtain ⟨τ, σ, χ, B, Δ, y, hgl, hB, hBi, hB2, hBd, hfix', hτ, -⟩ := D₀.exists_slam
    exact (hM.isTamingMap hgr hgl hB hBi hB2 hBd hfix' hτ).exists_carried ψ
  -- the end of the isotopy backwards
  have hback : ∀ x, ψ.endDiffeomorph.symm x = productMap H
      (E.invFun 1 (toSlab D₀.Lo D₀.Hi !₂[g 0 (x 0), g 1 (x 1), x 2])) := fun x => by
    apply ψ.endDiffeomorph.injective
    refine (ψ.endDiffeomorph.apply_symm_apply x).trans ?_
    show x = ψ.toFun 1 _
    rw [hψ, hd.productMap_inv_apply, E.right_inv]
    ext i
    fin_cases i <;> simp [productMap, toSlab, hd.right_inv, (sub_pos.2 hLH).ne']
  have key : ∀ R ⊆ leafAxis f₂, ∀ Q ⊆ leafSide f₂, ∀ (K : Knot)
      (hK : MeetsInLines K (planMap H '' C') (insert p S ∪ R ∪ Q)),
      G.IsFor (range K.curve) ∧
      (∀ w ≠ Fin.natAdd T.numConstituents (1 : Fin 2), G.kind w = .diskLeaf →
        ∃ P, G.DiskLeafMeets (range K.curve) w P ∧ P.card = 1) ∧
      ∃ (σ : ℂ → ℝ → ℂ) (η ρ : ℝ → ℝ) (ξ : ℂ → ℝ → ℝ),
          IsTracks (planMap H '' C') (insert p S ∪ R ∪ Q) σ ∧
          IsCarryLoop f f₂ S p R Q σ η ρ ξ ∧
          ∃ (hτ : IsTracks (planMap H '' C') (insert p S ∪ R ∪ Q)
              (concat (1 / 4) g₁ (carried σ g₂)))
            (K' : Knot), K'.curve = φT ∘ K.curve ∧
              K'.IsotopicNear (PlaneMotion.slab (planMap H '' C')) (hK.insert hτ) := by
    intro R hR Q hQ K hK
    -- the parameters of the bundle and of the lines beside it
    set A : Set ℝ := {a ∈ Ioo (-1 / 2 : ℝ) 4 |
      planMap H ⟨b.leafMap M.δ 0 a, b.leafMap M.δ 1 0⟩ ∈ R} with hAdef
    set B : Set ℝ := {c ∈ Ioo (-3 : ℝ) (-2) |
      planMap H ⟨b.leafMap M.δ 0 0, b.leafMap M.δ 1 c⟩ ∈ Q} with hBdef
    have hAf : A.Finite := Finite.of_finite_image
      ((hK.finite.subset (subset_union_of_subset_left subset_union_right _)).subset
        (image_subset_iff.2 fun a ha => ha.2))
      fun a _ a' _ e => (LeafModel.strictMono_leafMap b 0).injective
        (Complex.ext_iff.1 (hd.plane.injective e)).1
    have hBf : B.Finite := Finite.of_finite_image
      ((hK.finite.subset subset_union_right).subset (image_subset_iff.2 fun c hc => hc.2))
      fun c _ c' _ e => (LeafModel.strictMono_leafMap b 1).injective
        (Complex.ext_iff.1 (hd.plane.injective e)).2
    have hA' : A ⊆ Ioo (-1 / 2 : ℝ) 4 := fun a ha => ha.1
    have hB' : B ⊆ Ioo (-3 : ℝ) (-2) := fun c hc => hc.1
    set D : RouteData M := LeafModel.routeData b hAf hA' hBf hB' with hDdef
    have hbundle : D.bundle = planMap g '' R := by
      rw [hDdef, LeafModel.bundle_eq]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        exact hd.mem_image_inv.2 ha.2
      · rintro _ ⟨r, hr, rfl⟩
        obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := haxis.subset (hR hr)
        rw [hd.planMap_inv_apply]
        exact ⟨a, ⟨ha, hr⟩, rfl⟩
    have hsides : (fun c => (⟨D.side, D.route.L + c⟩ : ℂ)) '' D.offsets = planMap g '' Q := by
      rw [show D.route.L = M.farRow from rfl, hDdef, LeafModel.sidePoints_eq]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨c, hc, rfl⟩
        exact hd.mem_image_inv.2 hc.2
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hside (hQ hq)
        rw [hd.planMap_inv_apply]
        exact ⟨c, ⟨hc, hq⟩, rfl⟩
    have hpts : planMap g '' (insert p S ∪ R ∪ Q) = D.points := by
      rw [RouteData.points, hbundle, hsides, hM.S_eq, image_union, image_union, image_insert_eq,
        hp, hd.planMap_inv_apply, union_singleton]
    have hptsH : planMap H '' D.points = insert p S ∪ R ∪ Q := by
      rw [← hpts, image_image]
      simp only [hd.planMap_apply_inv, image_id']
    have hCH : planMap g '' (planMap H '' C') = D.C' := by
      rw [image_image]
      simp only [hd.planMap_inv_apply, image_id']
      rfl
    -- the knot in the coordinates, and with bent lines
    obtain ⟨K', hK', hcur, -, hins⟩ := hK.exists_productConjugate (hd.contDiff_inv 0)
      (hd.contDiff_inv 1) (hd.contDiff 0) (hd.contDiff 1) (hd.right_inv 0) (hd.right_inv 1)
      (hd.left_inv 0) (hd.left_inv 1)
      (fun x => (IsCoordChange.deriv_pos
        ⟨hd.contDiff_inv, hd.contDiff, hd.strictMono_inv, hd.right_inv, hd.left_inv⟩ 0 x))
      (fun x => (IsCoordChange.deriv_pos
        ⟨hd.contDiff_inv, hd.contDiff, hd.strictMono_inv, hd.right_inv, hd.left_inv⟩ 1 x))
    change MeetsInLines K' (planMap g '' (planMap H '' C')) (planMap g '' _) at hK'
    have hK'' : MeetsInLines K' D.C' D.points := by rwa [hCH, hpts] at hK'
    obtain ⟨τ₀, σ₀, χ, Bs, Δ, y, hgl, hB, hBi, hB2, hBd, hfix', hτ₀, hΔ, horder, hΔ',
      ⟨hy, hyout, hy0, hyb⟩, hslam⟩ := D.exists_slam
    obtain ⟨Bd⟩ := BandShape.nonempty D
    have hSfin : M.S.Finite := hM.S_eq ▸ hK₀.finite.image _
    have hcM : ∀ z, M.F.toFun z ⟨0, -11 / 4⟩ = ⟨0, -11 / 4⟩ := fun z => by
      have e : planMap H ⟨0, -11 / 4⟩ = ⟨f 0 0, f 1 (-11 / 4)⟩ :=
        Complex.ext (hH0 ⟨by norm_num, by norm_num⟩) (hH1 (by norm_num [abs_of_neg]))
      rw [hM.motion_eq, e, hc, ← e, hd.planMap_inv_apply]
    set G₁ : ℂ → ℝ → ℂ := fun q z => planMap g (g₁ (planMap H q) z) with hG₁
    set G₂ : ℂ → ℝ → ℂ := fun q z => planMap g (g₂ (planMap H q) z) with hG₂
    have hS' : ∀ {q : ℂ}, q ∈ M.S ↔ planMap H q ∈ S := fun {q} => by
      rw [hM.S_eq, hd.mem_image_inv]
    obtain ⟨σl, hσl, hwait, hg₁', hg₂', hloop, hband⟩ := Bd.sameType_band
      (g₁ := G₁) (g₂ := G₂) hSfin ⟨hcM, hM.C_eq ▸ hM.S_eq ▸ hd.isTracks_planMap_inv hg₁,
      hM.C_eq ▸ hM.S_eq ▸ hd.isTracks_planMap_inv hg₂,
      fun q hq z => by
        have hq' := hS'.1 hq
        simp only [PlaneMotion.tracks, hM.motion_eq]
        rw [show F.toFun z (planMap H q) = _ from hsplit _ hq' z]
        rcases le_total z (1 / 2) with hz | hz
        · rw [hg₂.concat_of_le (by norm_num) hq' hz,
            (hd.isTracks_planMap_inv hg₂).concat_of_le (by norm_num) (hM.S_eq ▸ hq) hz]
        · rw [hg₁.concat_of_ge (by norm_num) hq' hz,
            (hd.isTracks_planMap_inv hg₁).concat_of_ge (by norm_num) (hM.S_eq ▸ hq) hz],
      fun q hq z => by
        show planMap g (g₁ (planMap H q) z) = q
        rw [hrest₁ _ (fun h' => hq.2 (hS'.2 h')), hd.planMap_inv_apply],
      fun q hq z => by
        show planMap g (g₂ (planMap H _) z) = _
        rw [hrest₂ _ (fun h' => RouteData.carryEnd_notMem _ hq (hS'.2 h')), hd.planMap_inv_apply],
      fun q hq z hm => by
        refine havoid₁ _ (hS'.1 hq) z ?_
        rw [← hd.planMap_apply_inv (g₁ (planMap H q) z)]
        rcases hm with ⟨h1, h0, h0'⟩ | ⟨h0, h1, h1'⟩
        · refine .inl ⟨⟨?_, ?_⟩, ?_⟩
          · rw [← hH0 ⟨by norm_num, by norm_num⟩]; exact (hd.strictMono 0).monotone h0
          · rw [← hH0 (x := 2) ⟨by norm_num, by norm_num⟩]; exact (hd.strictMono 0).monotone h0'
          · rw [← hH1 (x := 0) (by norm_num)]; exact congrArg (H 1) h1
        · refine .inr ⟨?_, ?_, ?_⟩
          · rw [← hH0 (x := 0) ⟨by norm_num, by norm_num⟩]; exact congrArg (H 0) h0
          · rw [← hH1 (by norm_num [abs_of_neg])]; exact (hd.strictMono 1).monotone h1
          · rw [← hH1 (x := 3) (by norm_num)]; exact (hd.strictMono 1).monotone h1',
      fun q hq z hm => by
        refine havoid₂ _ (hS'.1 hq) z ?_
        rw [← hd.planMap_apply_inv (g₂ (planMap H q) z)]
        rcases hm with ⟨h0, h1⟩ | ⟨h1, h0, h0'⟩
        · obtain ⟨ha', ha''⟩ := D.abscissa_mem _ (mem_insert_of_mem _ h0)
          refine .inr ⟨⟨?_, ?_⟩, ?_⟩
          · rw [← hH0 ⟨by norm_num, by norm_num⟩]
            exact (hd.strictMono 0).monotone ha'
          · rw [← hH0 (x := -33 / 10) ⟨by norm_num, by norm_num⟩]
            exact (hd.strictMono 0).monotone ha''
          · rw [← hH1 (x := 0) (by norm_num)]; exact (hd.strictMono 1).monotone h1.2
        · refine .inl ⟨⟨?_, ?_⟩, ?_⟩
          · rw [← hH0 ⟨by norm_num, by norm_num⟩]; exact (hd.strictMono 0).monotone h0
          · rw [← hH0 (x := 29 / 10) ⟨by norm_num, by norm_num⟩]
            exact (hd.strictMono 0).monotone h0'
          · rw [← hH1 (x := 0) (by norm_num)]; exact congrArg (H 1) h1⟩
    obtain ⟨hfixl, hend, -, -, ηl, ρl, ξl, hσp, hσR, hηρ, hρhalf⟩ := hloop
    have hst := ((hslam.trans (Bd.sameType_lift hΔ horder hΔ' hy hyout hy0 hyb)).trans
      (Bd.sameType_insert hSfin hcM)).trans hband
    have hτl : IsTracks D.C' D.points (concat (1 / 4) G₁ (carried σl G₂)) :=
      hg₁'.concat (hσl.carried hwait hg₂') (by norm_num)
    obtain ⟨hrange, t, ht, htd⟩ := D.exists_bent_parameter hK'' hst.left
      (β := b.isotopy.invFun 1) (σ := Sh.invFun 1)
      ⟨LeftInverse.injective (Sh.right_inv 1), fun q => ⟨Sh.toFun 1 q, Sh.left_inv 1 q⟩⟩
      (fun q => by conv_rhs => rw [← Sh.right_inv 1 q, hSh])
      (fun q hq => by
        have hout : q ∉ M.leafFrame.box := fun hm => by
          obtain ⟨h1, h2⟩ := LeafModel.bendBox_subset b hAf hA' hBf hB' hm
          exact hq.elim (fun h' => h' (interior_subset h1)) fun h' => h' (Ioo_subset_Icc_self h2)
        exact ⟨(hWfix q (fun hm => hout (hCW hm)) 1).2, (hSfix q (fun hm => hout (hCS hm)) 1).2⟩)
      (fun q hq u _ => LeafModel.invFun_bend_point b hAf hA' hBf hB' hq u)
    obtain ⟨Φ, hΦ⟩ := hd.exists_isotopy hLH
    obtain ⟨K₁, L₁, hK₁, ⟨hfor₁, hone₁⟩, hL₁, hL₁near⟩ := D.exists_grown_surgery hgr
      hM.growChart_eq hinjP
      (fun x hx => ⟨productMap g x,
        (by rw [hM.region_eq, mem_preimage, hd.productMap_apply_inv]; exact hx),
        hd.productMap_apply_inv x⟩)
      (Θ := Φ) hΦ
      hγ₀ hfor₀ hone₀
      (φ := productMap H ∘ M.grownMap χ ∘ productMap g) (χ := χ)
      (fun q => by simp [hd.productMap_inv_apply]) hτl hst hK''
    have hcomp : ∀ s, ψ.endDiffeomorph.symm (K.curve s) = productMap H (toSlab D.Lo D.Hi
        (slabConj D.Lo D.Hi (b.isotopy.invFun 1 ∘ Sh.invFun 1) (K'.curve s))) := fun s => by
      rw [hback, hcur]
      simp only [slabConj, comp_apply, PlaneMotion.toSlab_ofSlab D.Lo_lt_Hi]
      rfl
    have hr₁ : range K₁.curve = ψ.endDiffeomorph.symm '' range K.curve := by
      rw [hK₁, range_comp (productMap H), range_comp (toSlab D.Lo D.Hi), hrange, ← range_comp,
        ← range_comp, ← range_comp, ← range_comp]
      exact congrArg range (funext fun s => (hcomp s).symm)
    have hd₁ : deriv K₁.curve t = deriv (ψ.endDiffeomorph.symm ∘ K.curve) t := by
      rw [hK₁, show ψ.endDiffeomorph.symm ∘ K.curve = (productMap H ∘ toSlab D.Lo D.Hi) ∘
        (slabConj D.Lo D.Hi (b.isotopy.invFun 1 ∘ Sh.invFun 1) ∘ K'.curve) from funext hcomp,
        ← comp_assoc]
      have hdiff : Differentiable ℝ (productMap H ∘ toSlab D.Lo D.Hi) :=
        ((contDiff_productMap hd.contDiff).comp PlaneMotion.contDiff_toSlab).differentiable
          (by simp)
      have hK'd : DifferentiableAt ℝ
          (slabConj D.Lo D.Hi (b.isotopy.invFun 1 ∘ Sh.invFun 1) ∘ K'.curve) t :=
        (((PlaneMotion.contDiff_ofSlab.comp (((b.isotopy.smooth_inv_at 1).comp
          (Sh.smooth_inv_at 1)).comp PlaneMotion.contDiff_toSlab)).comp
            K'.contDiff_curve).differentiable (by simp)) t
      rw [fderiv_comp_deriv t (hdiff _)
          (((hK''.replace hst.left).contDiff_curve.differentiable (by simp)) t),
        fderiv_comp_deriv t (hdiff _) hK'd, ← htd]
      congr 2
    have hat : K₁.curve t = ψ.endDiffeomorph.symm (K.curve t) := by
      rw [hK₁, hcomp]
      simp only [comp_apply]
      rw [ht]
    obtain ⟨hforG, L, L₁', hL, hL₁', hLt⟩ := hcarried K K₁ _
      (hM.isTamingMap hgr hgl hB hBi hB2 hBd hfix' hτ₀) (hr₁ ▸ hfor₁) hr₁ t t hat
      (hd₁ ▸ SameRay.refl _)
    have himg : ψ.endDiffeomorph '' range K₁.curve = range K.curve := by
      rw [hr₁, image_image]
      simp
    have hparam : ∀ q ∈ R, ∃ a ∈ D.route.I,
        (⟨a, D.route.L⟩ : ℂ) = planMap g q ∧ g 0 q.re = a := fun q hq => by
      obtain ⟨a, ha, e⟩ : planMap g q ∈ D.bundle := hbundle.symm ▸ mem_image_of_mem _ hq
      exact ⟨a, ha, e, (congrArg Complex.re e).symm⟩
    refine ⟨hforG, fun w hw hk => ?_, fun q z => planMap H (σl (planMap g q) z),
      fun z => H 1 (ηl z), fun z => H 1 (ρl z), fun q z => H 0 (ξl (g 0 q.re) z),
      hptsH ▸ hd.isTracks_planMap hσl, ⟨fun q hq z => ?_, fun q hq z hz => ?_, fun z => ?_,
        fun z => ?_, ?_, fun q hq z => ?_, fun z => ?_, ?_, fun q hq z => ?_,
        fun q hq q' hq' hlt z => ?_, fun q hq z hne => ?_, fun q hq z hle => ?_⟩, ?_⟩
    · obtain ⟨P, hP, hcard⟩ := hone₁ w hw hk
      exact ⟨P, himg ▸ (GraphClasper.grow hgr).diskLeafMeets_transport _ _ (subset_univ _) hk hP,
        hcard⟩
    · show planMap H (σl (planMap g q) z) = q
      obtain ⟨hq', hqb, hqp⟩ : planMap g q ∈ D.points ∧ planMap g q ∉ D.bundle ∧
          planMap g q ≠ leafPoint (M := M) := by
        rcases hq with hq | hq
        · have hm : planMap g q ∈ M.S := hM.S_eq ▸ mem_image_of_mem _ hq
          exact ⟨.inl (.inl (.inl hm)), BandShape.notMem_of_mem_S hm⟩
        obtain ⟨c, hc', e⟩ : planMap g q ∈ (fun c => (⟨D.side, D.route.L + c⟩ : ℂ)) '' D.offsets :=
          hsides.symm ▸ mem_image_of_mem _ hq
        have hc'' : c ∈ Ioo (-3 : ℝ) (-2) := D.offsets_subset hc'
        refine ⟨.inr ⟨c, hc', e⟩, fun ⟨a, _, e'⟩ => ?_, fun e' => ?_⟩
        · have := congrArg Complex.im (e.trans e'.symm)
          dsimp at this
          linarith [hc''.2]
        · have := congrArg Complex.im (e.trans e')
          dsimp [leafPoint] at this
          linarith [hc''.2, D.L_lt, hcl18.1]
      rw [hfixl _ hq' hqb hqp, hd.planMap_apply_inv]
    · exact congrArg _ (hwait _ (hpts ▸ mem_image_of_mem _ hq) z hz)
    · simp only [hp, hd.planMap_inv_apply, (hσp z).1]
      exact Complex.ext (hH0 ⟨by norm_num, by norm_num⟩) rfl
    · refine ⟨?_, (hd.strictMono 1).monotone (hσp z).2.1.2⟩
      rw [← hH1 (by norm_num [abs_of_neg])]
      exact (hd.strictMono 1).monotone (hσp z).2.1.1
    · have := hend (leafPoint (M := M)) (.inl (.inl (.inr rfl)))
      rw [(hσp _).1, RouteData.carryEnd_leafPoint, Complex.ext_iff] at this
      exact (congrArg (H 1) this.2).trans (hH1 (by norm_num [abs_of_neg]))
    · obtain ⟨a, ha, e, e0⟩ := hparam q hq
      simp only [← e, (hσR a ha z).1, e0]
      rfl
    · rw [hf₂, ← hH1 (x := 0) (by norm_num)]
      refine ⟨(hd.strictMono 1).monotone ?_, (hd.strictMono 1).monotone (hσp z).2.2.2⟩
      have e : b.leafMap M.δ 1 0 = M.farRow := by
        simp [LeafFrame.Bend.leafMap, (M.squeeze_props 0).1, LeafModel.leafFrame]
      exact e ▸ (hσp z).2.2.1
    · exact (congrArg (H 1) hρhalf).trans (hH1 (by norm_num))
    · obtain ⟨a, ha, -, e0⟩ := hparam q hq
      simp only [e0]
      refine ⟨?_, ?_⟩
      · rw [← hH0 ⟨by norm_num, by norm_num⟩]
        exact (hd.strictMono 0).monotone (hσR a ha z).2.1.1
      · rw [← hH0 (x := 29 / 10) ⟨by norm_num, by norm_num⟩]
        exact (hd.strictMono 0).monotone (hσR a ha z).2.1.2
    · obtain ⟨a, ha, -, e0⟩ := hparam q hq
      obtain ⟨a', ha', -, e0'⟩ := hparam q' hq'
      simp only [e0, e0']
      exact hd.strictMono 0 ((hσR a ha z).2.2.2.2 a' ha' (e0 ▸ e0' ▸ hd.strictMono_inv 0 hlt))
    · obtain ⟨a, ha, -, e0⟩ := hparam q hq
      simp only [e0] at hne
      show H 1 (ρl z) = _
      rw [(hσR a ha z).2.2.1 fun e' => hne (by rw [e', ← e0, hd.right_inv]), hH1 (by norm_num)]
    · obtain ⟨a, ha, -, e0⟩ := hparam q hq
      simp only [← hH1 (x := 0) (by norm_num), (hd.strictMono 1).le_iff_le] at hle
      have h1 := hηρ z hle
      have h2 := (hσR a ha z).2.2.2.1 hle
      simp only [e0]
      rw [h1, hH1 (by norm_num), ← hH0 (x := 0) ⟨by norm_num, by norm_num⟩]
      exact ⟨rfl, hd.strictMono 0 h2⟩
    · set σW : ℂ → ℝ → ℂ := fun q z => planMap H (σl (planMap g q) z)
      have e₁ : (fun q z => planMap H (G₁ (planMap g q) z)) = g₁ := by
        funext q z
        simp [G₁, hd.planMap_apply_inv]
      have e₂ : (fun q z => planMap H (G₂ (planMap g q) z)) = g₂ := by
        funext q z
        simp [G₂, hd.planMap_apply_inv]
      have hcc : ∀ q ∈ D.points, ∀ z, concat (1 / 4) g₁ (carried σW g₂) (planMap H q) z =
          planMap H (concat (1 / 4) G₁ (carried σl G₂) q z) := fun q hq z => by
        have := hd.concat_carried_planMap hg₁' hσl hwait hg₂' hq z
        rwa [e₁, e₂] at this
      have hτW : IsTracks (planMap H '' C') (insert p S ∪ R ∪ Q)
          (concat (1 / 4) g₁ (carried σW g₂)) := by
        rw [← hptsH]
        refine (hd.isTracks_planMap hτl).congr ?_
        rintro _ ⟨q, hq, rfl⟩
        funext z
        rw [hcc q hq z, hd.planMap_inv_apply]
      obtain ⟨hγ', -, ht'⟩ := hins _ hτW
      refine ⟨hτW, L, hL, ?_⟩
      set A : Set V := Φ.toFun 1 '' PlaneMotion.slab D.C'
      have hregA : (GraphClasper.grow hgr).region ⊆ A := fun x hx => by
        obtain ⟨q, hq, rfl⟩ : ∃ q ∈ M.region ∪ boxSqueeze M.δ '' growPieces,
            productMap H q = x := by
          rcases GraphClasper.region_grow_subset_growPieces hgr hx with hx | ⟨p, hp, rfl⟩
          · exact ⟨_, .inl (hM.region_eq.symm ▸ show productMap H (productMap g x) ∈ T.region by
              rwa [hd.productMap_apply_inv]), hd.productMap_apply_inv x⟩
          · exact ⟨_, .inr ⟨p, hp, rfl⟩, (congrFun hM.growChart_eq p).symm⟩
        obtain ⟨h1, h2⟩ := hbox q hq
        refine ⟨ofSlab D₀.Lo D₀.Hi q,
          (?_ : ofSlab D₀.Lo D₀.Hi q ∈ PlaneMotion.slab C'),
          by rw [hΦ, PlaneMotion.toSlab_ofSlab hLH]⟩
        refine ⟨by simpa using interior_subset h1, ?_⟩
        rw [PlaneMotion.ofSlab_apply_two, mem_Icc, le_div_iff₀ (sub_pos.2 hLH),
          div_le_iff₀ (sub_pos.2 hLH)]
        constructor <;> linarith [h2.1, h2.2]
      -- the isotopy keeps the slab and is the identity off it
      set B : Set V := {p | shadow p ∈ C' ∧ p 2 ∈ Icc D₀.Lo D₀.Hi}
      have hEout : ∀ p ∉ B, E.toFun 1 p = p := fun p hp => by
        have hm : p ∉ M.leafFrame.box := fun hm =>
          hp ⟨interior_subset (hboxBx hm).1, Ioo_subset_Icc_self (hboxBx hm).2⟩
        show Sh.toFun 1 (b.isotopy.toFun 1 p) = p
        rw [(hWfix p (fun h' => hm (hCW h')) 1).1, (hSfix p (fun h' => hm (hCS h')) 1).1]
      have hslabB : ∀ y, toSlab D₀.Lo D₀.Hi y ∈ B ↔ y ∈ PlaneMotion.slab C' := fun y => by
        simp only [B, PlaneMotion.slab, mem_ofPred_eq, PlaneMotion.shadow_toSlab,
          PlaneMotion.toSlab_apply_two, mem_Icc]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;>
          exact ⟨h1, by nlinarith [sub_pos.2 hLH], by nlinarith [sub_pos.2 hLH]⟩
      have hψΦ : ∀ y, ψ.toFun 1 (Φ.toFun 1 y) =
          productMap ![H 0, H 1, fun z => (z - D₀.Lo) / (D₀.Hi - D₀.Lo)]
            (E.toFun 1 (toSlab D₀.Lo D₀.Hi y)) := fun y => by
        rw [hψ, hΦ, hd.productMap_inv_apply]
      have himgA : ψ.toFun 1 '' A ⊆ PlaneMotion.slab (planMap H '' C') := by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨h1, h2⟩ := mem_of_fixed_outside (LeftInverse.injective (E.left_inv 1)) subset_rfl
          hEout ((hslabB y).2 hy)
        rw [hψΦ]
        refine ⟨⟨_, h1, by rw [shadow_productMap]; rfl⟩, ?_⟩
        simp only [productMap_apply, mem_Icc]
        simp only [mem_Icc] at h2
        exact ⟨div_nonneg (by linarith [h2.1]) (sub_pos.2 hLH).le,
          (div_le_one (sub_pos.2 hLH)).2 (by linarith [h2.2])⟩
      -- back from the coordinates
      obtain ⟨P, hP⟩ := PlaneMotion.exists_productIsotopy (g := ![g 0, g 1, id])
        (k := ![H 0, H 1, id])
        (Fin.forall_fin_succ.2 ⟨hd.contDiff_inv 0,
          Fin.forall_fin_two.2 ⟨hd.contDiff_inv 1, contDiff_id⟩⟩)
        (Fin.forall_fin_succ.2 ⟨hd.contDiff 0,
          Fin.forall_fin_two.2 ⟨hd.contDiff 1, contDiff_id⟩⟩)
        (Fin.forall_fin_succ.2 ⟨hd.right_inv 0,
          Fin.forall_fin_two.2 ⟨hd.right_inv 1, fun _ => rfl⟩⟩)
        (Fin.forall_fin_succ.2 ⟨hd.left_inv 0,
          Fin.forall_fin_two.2 ⟨hd.left_inv 1, fun _ => rfl⟩⟩)
        (Fin.forall_fin_succ.2 ⟨IsCoordChange.deriv_pos
            ⟨hd.contDiff_inv, hd.contDiff, hd.strictMono_inv, hd.right_inv, hd.left_inv⟩ 0,
          Fin.forall_fin_two.2 ⟨IsCoordChange.deriv_pos
            ⟨hd.contDiff_inv, hd.contDiff, hd.strictMono_inv, hd.right_inv, hd.left_inv⟩ 1,
            fun x => by simp⟩⟩)
      have hfixP : ∀ x ∉ PlaneMotion.slab (planMap H '' C'),
          ((P.trans Φ).trans ψ).toFun 1 x = x := fun x hx => by
        show ψ.toFun 1 (Φ.toFun 1 (P.toFun 1 x)) = x
        have hy : P.toFun 1 x ∉ PlaneMotion.slab C' := fun hm => hx <| by
          rw [hP] at hm
          refine ⟨⟨_, hm.1, ?_⟩, by simpa using hm.2⟩
          apply Complex.ext <;> simp [planMap, shadow, hd.right_inv]
        rw [hψΦ, hEout _ fun hm => hy ((hslabB _).1 hm), hP]
        ext i
        fin_cases i <;>
          simp [productMap, toSlab, hd.right_inv, (sub_pos.2 hLH).ne']
      have hnear := ((hLt A hregA).trans
        (((Knot.IsotopicNear.of_curve_eq (hL₁'.trans hL₁.symm)).trans hL₁near).move ψ
          (L' := ((hK''.insert hτl).move Φ).move ψ) (fun _ => rfl) (fun _ => rfl)
          subset_rfl)).mono himgA
      refine (hnear.trans (.of_curve_eq (funext fun s => ?_))).trans
        (Knot.IsotopicNear.move_self _ hfixP).symm
      show ψ.toFun 1 (Φ.toFun 1 ((hK''.insert hτl).curve s)) =
        ψ.toFun 1 (Φ.toFun 1 (P.toFun 1 ((hK.insert hτW).curve s)))
      refine congrArg _ (congrArg _ ?_)
      refine Eq.trans ?_ ((congrFun ht' s).trans (hP _).symm)
      have hR' : ∀ q ∈ D.points, ∀ z, planMap g
          (concat (1 / 4) g₁ (carried σW g₂) (planMap H q) z) =
            concat (1 / 4) G₁ (carried σl G₂) q z := fun q hq z => by
        rw [hcc q hq z, hd.planMap_inv_apply]
      show PlaneMotion.insertCurve D.C' (concat (1 / 4) G₁ (carried σl G₂)) K'.curve s =
        PlaneMotion.insertCurve (planMap g '' (planMap H '' C'))
          (fun q z => planMap g (concat (1 / 4) g₁ (carried σW g₂) (planMap H q) z)) K'.curve s
      rw [hCH]
      by_cases hs : K'.curve s ∈ PlaneMotion.slab D.C'
      · rw [PlaneMotion.insertCurve_of_mem hs, PlaneMotion.insertCurve_of_mem hs,
          ← hR' _ (hK''.inter_slab.subset ⟨mem_range_self s, hs⟩).1]
      · rw [PlaneMotion.insertCurve_of_notMem hs, PlaneMotion.insertCurve_of_notMem hs]
  refine ⟨T₂, Fin.natAdd T.numConstituents (1 : Fin 2), f₂, planMap H '' C', p,
    G.isTree_rechart hv hφ hfix (GraphClasper.isTree_transport_end ψ (h.isTree.grow hgr)),
    G.isStrict_rechart hv hφ hfix
      (GraphClasper.isStrict_transport_end ψ (h.isStrict.grow h.isTree hgr)),
    GraphClasper.treeDegree_grow h.isTree hgr, hup, hCC, hpre,
    ⟨hpim ▸ h.upright.strictMono 1 hcl18.1,
      hpim ▸ h.upright.strictMono 1 (by linarith [hcl18.2, hδ.2])⟩,
    hinC (hrect ⟨by norm_num [leafPoint], by norm_num [leafPoint]⟩
      ⟨by simp only [leafPoint]; linarith [hcl18.1], by simp only [leafPoint]; linarith [hcl18.2, hδ.2]⟩),
    fun w hw => ?_, fun R hR Q hQ K hK => ?_, ?_, φT,
    (G.isTamingMap_rechart_iff hv hφ hfix).2 hφT, fun R hR Q hQ K hK => (key R hR Q hQ K hK).2.2⟩
  · obtain ⟨w, hw', rfl⟩ := hwork hw
    obtain ⟨hre, him⟩ := b.planRect_leafMap_subset (δ := M.δ) (a := -4) (b := 7) hδ.1
      (M.strictMono_squeeze.monotone (by norm_num)) (M.strictMono_squeeze.monotone (by norm_num))
      hw'
    obtain ⟨h0, h0'⟩ := b.Icc_subset (Ioo_subset_Icc_self hre)
    obtain ⟨h1, h1'⟩ := abs_lt.1 him
    simp only [LeafModel.leafFrame] at h0 h0' h1 h1'
    refine ⟨hinC (hrect ⟨by linarith, by linarith⟩ ⟨by linarith [hδ.2], by linarith [hδ.2]⟩),
      ⟨?_, ?_⟩, fun u hu => ?_⟩
    · rw [← hH0 ⟨by norm_num, by norm_num⟩]
      exact (hd.strictMono 0).monotone h0.le
    · rw [← hH0 (x := -33 / 10) ⟨by norm_num, by norm_num⟩]
      exact (hd.strictMono 0).monotone h0'.le
    · rw [← hd.planMap_apply_inv u]
      refine hd.strictMono 1 (lt_of_not_ge fun hle => ?_)
      exact M.notMem_C_of_im_le (show (planMap g u).im ≤ M.farRow + 4 by linarith [hδ.2])
        (hM.C_eq ▸ mem_image_of_mem _ hu)
  · obtain ⟨hfor, hone, -⟩ := key R hR Q hQ K hK
    refine ⟨(G.isFor_rechart_iff hv hφ hfix).2 hfor, fun w hw hk => ?_⟩
    obtain ⟨P, hP, hcard⟩ := hone w hw hk
    exact ⟨P, (G.diskLeafMeets_rechart_iff hv hφ hfix hk).2 hP, hcard⟩
  · -- the old lines and the new one stay where they are
    have hline : ∀ q ∈ M.S ∪ {leafPoint (M := M)}, ∀ z,
        b.isotopy.toFun 1 (point q z) = point q z := fun q hq z => by
      have hqp : q ∈ D₀.points := .inl (.inl hq)
      have e := LeafModel.invFun_bend_point b finite_empty (empty_subset _) finite_empty
        (empty_subset _) hqp z
      rw [← hD₀, RouteData.bentArcs, if_neg fun hm => ?_] at e
      · conv_lhs => rw [← e]
        exact b.isotopy.right_inv 1 _
      have hle : q.im ≤ M.farRow := hm.2
      rcases hq with hq | rfl
      · obtain ⟨u, hu, rfl⟩ := hM.S_eq.subset hq
        exact M.notMem_C_of_im_le (show (planMap g u).im ≤ M.farRow + 4 by linarith)
          (hM.C_eq ▸ mem_image_of_mem _ (interior_subset (hK₀.subset hu)))
      · simp only [leafPoint] at hle
        linarith [hcl18.1]
    have hshadow : ∀ (y : V) (q : ℂ), q ∈ M.S ∪ {leafPoint (M := M)} →
        shadow (productMap g y) = q → shadow (ψ.toFun 1 y) = planMap H q := fun y q hq e => by
      rw [hψ, show productMap g y = point q (productMap g y 2) by
        rw [← e, PlaneMotion.point_shadow]]
      have := hSh 1 (b.isotopy.toFun 1 (point q (productMap g y 2)))
      rw [hline q hq] at this
      show shadow (productMap _ (Sh.toFun 1 (b.isotopy.toFun 1 _))) = _
      rw [hline q hq]
      rw [PlaneMotion.shadow_point] at this
      rw [shadow_productMap, this]
      rfl
    have hne : ∀ w, w ≠ Fin.natAdd T.numConstituents (1 : Fin 2) → ∀ x,
        T₂.constituentChart w x = ψ.toFun 1 (T.growConstituentChart v M.δ w x) := fun w hw x => by
      refine (congrFun (G.rechart_constituentChart_of_ne hv hφ hfix hw) x).trans ?_
      exact congrFun ((GraphClasper.grow hgr).pushedConstituent_of_eq_univ
        ψ.isOpenPush_end (subset_univ _) rfl w) x
    rintro u (rfl | hu)
    · refine ⟨Fin.natAdd T.numConstituents (0 : Fin 2), fun e => absurd
        ((Fin.natAdd_inj _).1 e) (by decide), T.growKind_natAdd (v := v) 0, !₂[2, 0, 0],
        by simp [slab]; norm_num, ?_⟩
      rw [hne _ (fun e => absurd ((Fin.natAdd_inj _).1 e) (by decide))]
      refine hshadow _ _ (.inr rfl) ?_
      rw [GraphClasper.growConstituentChart, Fin.addCases_right, comp_apply,
        congrFun hM.growChart_eq, comp_apply, hd.productMap_inv_apply,
        show (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = (1 : Fin 3).succ from rfl,
        ClasperModels.starChart_succ, ClasperModels.nodeTurn_one]
      apply Complex.ext
      · simp [shadow, boxSqueeze, leafPoint]
        rw [(ClaspModel.clamp_props (show (0 : ℝ) ≤ 9 / 2 by norm_num)
          (show (9 / 2 : ℝ) < 9 / 2 + M.δ by linarith [hδ.1]) (-(3 / 2))).1 (by norm_num)]
        ring
      · simp [shadow, boxSqueeze, leafPoint]
        norm_num
    · obtain ⟨w, hw, hk, x, hx, hxu⟩ := h.others_cover u hu
      have hw' : Fin.castAdd 2 w ≠ Fin.natAdd T.numConstituents (1 : Fin 2) := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      refine ⟨Fin.castAdd 2 w, hw', (T.growKind_castAdd (v := v) w).trans
        ((if_neg hw).trans hk), x, hx, ?_⟩
      rw [hne _ hw', GraphClasper.growConstituentChart, Fin.addCases_left, if_neg hw]
      refine (hshadow _ _ (.inl (hM.S_eq ▸ mem_image_of_mem _ hu)) ?_).trans
        (hd.planMap_apply_inv u)
      rw [shadow_productMap, hxu]

end Canon.Clasper
