import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfNaturalClasses
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Closed
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Fit
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.LensModel
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.RimMap
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TopologicalRigidity
import Canon.Other.Proofs.Lemmas.Topology.NaturalClasses
import Canon.Other.Proofs.Lemmas.Topology.RimmedClasses

/-!
# A region between crossing parts is a pinched product

A region bounded by a part of each of two crossing sets, in which both parts are π₁-injective and
each class of paths of the second between rim points is one of the first, is filled by the pinched
product of the first part. The parts are homeomorphic along the rims, the first carries the group of
the region, so the closed lens over the first part and the region have the same classes of paths
between boundary points, and peripheral rigidity carries the one onto the other.

## Main results

* `Canon.Crossing.PieceRegion.exists_isFilling`
-/

noncomputable section

open Set Function Metric Topology Filter
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Classes of paths inject when the fundamental group does. -/
private theorem injective_quotient_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace A] {f : C(A, B)} {a : A} (hf : Injective (FundamentalGroup.map f a))
    (x y : A) : Injective fun γ : Quotient x y => γ.map f := fun γ δ h => by
  let σ : Quotient a x := .mk (PathConnectedSpace.somePath a x)
  let τ : Quotient y a := .mk (PathConnectedSpace.somePath y a)
  have hl : σ.trans (γ.trans τ) = σ.trans (δ.trans τ) := hf (by
    show Path.Homotopic.Quotient.map (σ.trans (γ.trans τ)) f =
      Path.Homotopic.Quotient.map (σ.trans (δ.trans τ)) f
    simp only [quotient_map_trans]
    rw [show γ.map f = δ.map f from h])
  have := congrArg (fun r => σ.symm.trans (Quotient.trans r τ.symm)) hl
  simpa [trans_assoc, ← trans_assoc σ.symm] using this

/-- Natural classes stay natural under equal names of their ends. -/
private theorem trans_cast_eq_cast_trans {B : Type*} [TopologicalSpace B] {a c a₁ c₁ b d : B}
    {γ : Quotient a c} {δ : Quotient a₁ c₁} {μ : Quotient a a₁} {ν : Quotient c c₁}
    (h : γ.trans ν = μ.trans δ) (eb : b = a₁) (ed : d = c₁) :
    γ.trans (ν.cast rfl ed) = (μ.cast rfl eb).trans (δ.cast eb ed) := by
  subst eb ed
  simpa using h

/-- Natural classes along two paths are natural along their composite. -/
private theorem trans_natural {B : Type*} [TopologicalSpace B] {a a' c d d' f : B}
    {γ : Quotient a a'} {γ' : Quotient a' c} {δ : Quotient d d'} {δ' : Quotient d' f}
    {κa : Quotient a d} {κb : Quotient a' d'} {κc : Quotient c f} (h : γ.trans κb = κa.trans δ)
    (h' : γ'.trans κc = κb.trans δ') : (γ.trans γ').trans κc = κa.trans (δ.trans δ') := by
  rw [trans_assoc, h', ← trans_assoc, h, trans_assoc]

namespace Crossing.PieceRegion

variable {X ι : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E3 X] [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] {S T O : Set X}
  {C : Crossing S T O} (R : C.PieceRegion)

omit [T2Space X] [SecondCountableTopology X] [ChartedSpace E3 X] in
/-- The squeeze of the line takes every height in the width. -/
private theorem exists_squash_eq {b : Ioo (-1 : ℝ) 1} (hb : |(b : ℝ)| < R.width) :
    ∃ t, R.squash t = b := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hb
  have hw := R.width_pos
  refine ⟨(orderIsoIooNegOneOne ℝ).symm ⟨(b : ℝ) / R.width,
    by rw [lt_div_iff₀ hw]; linarith, by rw [div_lt_iff₀ hw]; linarith⟩, Subtype.ext ?_⟩
  rw [squash, OrderIso.apply_symm_apply, coe_shrinkIoo]
  exact mul_div_cancel₀ _ hw.ne'

omit [SecondCountableTopology X] [ChartedSpace E3 X] in
/-- The two rims are the same points of the region. -/
private theorem rightIncl_rimIncl (p : R.rim) :
    R.rightIncl (R.rimCollar_right.rimIncl p) = R.leftIncl (R.rimCollar_left.rimIncl p) :=
  Subtype.ext (by
    show C.tube (p.1, R.squash 0, ⟨0, by simp⟩) = C.tube (p.1, ⟨0, by simp⟩, R.squash 0)
    rw [R.squash_zero])

/-- A region between parts of two crossing sets with the same classes between rim points is filled
by the pinched product of the first part. -/
theorem exists_isFilling (hX : IsOrientableManifold 3 X) (hS : HasPlaneCharts (S ∩ O : Set X))
    (hT : HasPlaneCharts (T ∩ O : Set X)) (e : ι × Circle ≃ₜ R.rim) {V : Set X} (hV : IsOpen V)
    (hirr : IsIrreducible V) (hUV : R.inner ⊆ V)
    (hball : ∀ f : closedBall (0 : E3) 1 → X, IsEmbedding f → range f ⊆ V →
      ¬ Subtype.val '' R.leftPart ⊆ range f)
    (hQ : ∀ y, Injective (FundamentalGroup.map R.leftIncl y))
    (hP : ∀ y, Injective (FundamentalGroup.map R.rightIncl y))
    (hclass : ∀ z z' : R.rightPart, (z : X) ∈ Subtype.val '' R.rim →
      (z' : X) ∈ Subtype.val '' R.rim → ∀ θ : Path z z', ∃ (w w' : R.leftPart) (η : Path w w')
        (hw : R.leftIncl w = R.rightIncl z) (hw' : R.leftIncl w' = R.rightIncl z'),
        ((η.map R.leftIncl.continuous).cast hw.symm hw'.symm).Homotopic
          (θ.map R.rightIncl.continuous)) :
    ∃ (P : C.Pinch) (h : (S ∩ O : Set X) × ℝ → X), P.IsFilling h ∧ P.part = R.leftPart ∧
      P.rim = R.rim ∧ h '' P.region = closure R.inner := by
  classical
  obtain ⟨p₁, hp₁⟩ := R.rim_nonempty
  have : Nonempty R.rim := ⟨⟨p₁, hp₁⟩⟩
  have : Nonempty (S ∩ O : Set X) := ⟨C.crossLeft (p₁, ⟨0, by simp⟩)⟩
  have : Nonempty (T ∩ O : Set X) := ⟨C.crossRight (p₁, ⟨0, by simp⟩)⟩
  have hκ := R.rimCollar_left
  have hκ' := R.rimCollar_right
  have hSo := C.isOrientableManifold_inter hX hS
  have hTo := C.swap.isOrientableManifold_inter hX hT
  obtain ⟨_, _⟩ := hκ.pathConnectedSpace hS hSo e R.isCompact_leftPart R.isConnected_leftPart
  obtain ⟨_, _⟩ := hκ'.pathConnectedSpace hT hTo e R.isCompact_rightPart R.isConnected_rightPart
  obtain ⟨_, _, hWi⟩ := R.isIrreducible_closure hS hT hV hirr hUV hball
  have hbij := R.bijective_map_leftIncl hX hS hT e hWi hQ hclass
  let f₁ : C(R.leftPart, closure R.inner) := R.leftIncl
  have hf₁ : Injective R.leftIncl := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (Subtype.val (p := (· ∈ closure R.inner))) h))
  -- the map of the parts
  have hrim : ∀ p : R.rim, ((hκ'.rimIncl p : (T ∩ O : Set X)) : X) ∈ Subtype.val '' R.rim :=
    fun p => ⟨p.1, p.2, (C.tube_zero p.1).symm.trans (by
      show _ = C.tube (p.1, R.squash 0, ⟨0, by simp⟩)
      rw [R.squash_zero])⟩
  obtain ⟨g, hg, hgc, hgΘ⟩ := hκ.exists_homeomorph_of_injective_classes hκ' hS hT hSo hTo e
    R.isCompact_leftPart R.isCompact_rightPart R.isConnected_leftPart R.isConnected_rightPart
    (jQ := R.leftIncl) (jP := R.rightIncl) R.rightIncl_rimIncl
    (fun p q => injective_quotient_map (hQ (hκ.rimIncl p)) _ _)
    (fun p q => injective_quotient_map (hP (hκ'.rimIncl p)) _ _)
    (fun p q γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk θ => ?_
      obtain ⟨w, w', η, hw, hw', hη⟩ := hclass _ _ (hrim p) (hrim q) θ
      obtain rfl : w = hκ.rimIncl p := hf₁ (hw.trans (R.rightIncl_rimIncl p))
      obtain rfl : w' = hκ.rimIncl q := hf₁ (hw'.trans (R.rightIncl_rimIncl q))
      refine ⟨.mk η, ?_⟩
      have h2 := congrArg (fun r => Quotient.cast r hw hw') (Path.Homotopic.Quotient.eq.2 hη)
      simpa [Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_map] using h2)
  -- the pinch
  have hsq : StrictMono fun t => ((R.squash t : Ioo (-1 : ℝ) 1) : ℝ) := fun a b hab => by
    simp only [squash, coe_shrinkIoo]
    exact mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono hab) R.width_pos
  have hsq1 : 0 < (R.squash 1 : ℝ) := by
    have h : ((R.squash 0 : Ioo (-1 : ℝ) 1) : ℝ) < R.squash 1 := hsq zero_lt_one
    rwa [R.squash_zero] at h
  obtain ⟨P, hPrim, hPpart, hpair, hmaps, hPl, hPr⟩ := R.exists_pinch g hsq1 fun p hp b hb hbδ => by
    have hbw : |(b : ℝ)| < R.width :=
      hbδ.trans_le ((le_abs_self _).trans (R.abs_squash_lt 1).le)
    have hb0 := (R.crossLeft_mem_iff p hp b hbw).1 hb
    obtain ⟨t, rfl⟩ := R.exists_squash_eq hbw
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(R.squash_nonneg_iff t).1 hb0, hsq.le_iff_le.1 ((le_abs_self _).trans hbδ.le)⟩
    exact hgc ⟨p, hp⟩ t ht
  have hPc : IsConnected P.part := by rw [hPpart]; exact R.isConnected_leftPart
  have hdep : ∀ y : P.part, 0 ≤ P.depth y.1 := fun y => (P.depth_nonneg_iff _).2 y.2
  -- the lens
  have hL := P.isFlatSide_lens hS
  have hLW : P.lens ⊆ R.inner := by
    rw [← (R.isFlatSide_inner hS hT).interior_closure]
    refine interior_maximal ?_ hL.1
    rintro _ ⟨q, hq, rfl⟩
    exact hmaps ⟨hq.1.le, hq.2.le⟩
  have hLcl : closure P.lens = C.leftLine '' P.region := P.closure_lens
  have hlow : ∀ y ∈ P.part, (y, (0 : ℝ)) ∈ P.region := fun y hy => ⟨le_rfl, hdep ⟨y, hy⟩⟩
  have hupp : ∀ y ∈ P.part, (y, P.depth y) ∈ P.region := fun y hy => ⟨hdep ⟨y, hy⟩, le_rfl⟩
  have hline : ∀ y, C.leftLine (y, 0) = y := fun y => by
    show C.left (y, halfClamp 0) = y
    rw [halfClamp_zero, C.left_zero]
  have hLfr := P.frontier_lens
  have hLne : P.lens.Nonempty := (P.isConnected_lens hPc).nonempty
  have : CompactSpace (closure P.lens) := isCompact_iff_compactSpace.1 (hLcl ▸
    P.isCompact_region.image C.continuous_leftLine)
  have : ConnectedSpace (closure P.lens) :=
    isConnected_iff_connectedSpace.1 (P.isConnected_lens hPc).closure
  have hzero : ∀ y ∈ P.part, P.depth y = 0 → ∃ p : R.rim, y = hκ.rimIncl p := fun y _ hd => by
    obtain ⟨p, hp, rfl⟩ := P.eq_of_depth_eq_zero hd
    refine ⟨⟨p, hPrim.subset hp⟩, ?_⟩
    show C.crossLeft (p, _) = C.crossLeft (p, R.squash 0)
    rw [R.squash_zero]
  have hd0 : max (-(P.width / 2)) (min (P.width / 2) (0 : ℝ)) = 0 := by
    have := P.width_pos
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hdrim : ∀ p : R.rim, P.depth (hκ.rimIncl p : (S ∩ O : Set X)) = 0 := fun p => by
    show P.depth (C.crossLeft (p.1, R.squash 0)) = 0
    rw [R.squash_zero, P.depth_crossLeft (hPrim.superset p.2) (by simp [P.width_pos])]
    exact hd0
  have hLi : IsIrreducible (closure P.lens) := by
    refine hL.isIrreducible hV hirr (hLW.trans hUV) fun y hy f hf hfV hsub => ?_
    have hc : IsPreconnected (frontier P.lens) := by
      rw [hLfr, show {q ∈ P.region | q.2 = 0 ∨ q.2 = P.depth q.1} =
          (fun y => (y, (0 : ℝ))) '' P.part ∪ (fun y => (y, P.depth y)) '' P.part by
        ext ⟨y, z⟩
        refine ⟨fun ⟨hq, h⟩ => h.imp (fun h => ⟨y, P.mem_part_of_mem_region hq, Prod.ext rfl h.symm⟩)
          (fun h => ⟨y, P.mem_part_of_mem_region hq, Prod.ext rfl h.symm⟩), ?_⟩
        rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩) <;> rw [← h]
        exacts [⟨hlow y hy, .inl rfl⟩, ⟨hupp y hy, .inr rfl⟩]]
      refine (IsPreconnected.union (s := (fun y => (y, (0 : ℝ))) '' P.part)
        (t := (fun y => (y, P.depth y)) '' P.part) (↑(hκ.rimIncl ⟨p₁, hp₁⟩), 0)
        ⟨_, hPpart.superset (hκ.rimIncl ⟨p₁, hp₁⟩).2, rfl⟩
        ⟨_, hPpart.superset (hκ.rimIncl ⟨p₁, hp₁⟩).2, Prod.ext rfl (hdrim _)⟩ ?_ ?_).image _
          C.continuous_leftLine.continuousOn
      · exact hPc.2.image _ (continuous_id.prodMk continuous_const).continuousOn
      · exact hPc.2.image _ (continuous_id.prodMk P.continuous_depth).continuousOn
    refine hball f hf hfV ?_
    rw [hc.connectedComponentIn hy] at hsub
    refine Subset.trans ?_ hsub
    rintro _ ⟨z, hz, rfl⟩
    rw [hLfr]
    exact ⟨(z, 0), ⟨hlow z (hPpart.superset hz), .inl rfl⟩, hline z⟩
  -- the retraction of the lens
  obtain ⟨r₀, hr₀, hr₀b⟩ := P.exists_lens_retraction
  let cP : P.part ≃ₜ R.leftPart := Homeomorph.setCongr hPpart
  let r : C(closure P.lens, R.leftPart) := (cP : C(P.part, R.leftPart)).comp r₀
  have hr : ∀ x y, Bijective fun γ : Quotient x y => γ.map r := fun x y => by
    have hc : Bijective fun γ : Quotient (r₀ x) (r₀ y) => γ.map (cP : C(P.part, R.leftPart)) := by
      rw [show (fun γ : Quotient (r₀ x) (r₀ y) => γ.map (cP : C(P.part, R.leftPart))) =
        quotientHomeomorphEquiv cP rfl rfl from
          funext fun γ => (Path.Homotopic.Quotient.cast_rfl_rfl _).symm]
      exact Equiv.bijective _
    rw [show (fun γ : Quotient x y => γ.map r) = (fun γ : Quotient (r₀ x) (r₀ y) =>
      γ.map (cP : C(P.part, R.leftPart))) ∘ fun γ => γ.map r₀ from
        funext fun γ => Path.Homotopic.Quotient.map_comp]
    exact hc.comp (hr₀b x y)
  have hrline : ∀ (x : closure P.lens) y t, (x : X) = C.leftLine (y, t) → (y, t) ∈ P.region →
      (r x : (S ∩ O : Set X)) = y := hr₀
  -- the natural classes
  let f₂ : C(R.leftPart, closure R.inner) := R.rightIncl.comp (g : C(_, _))
  have hagree : ∀ p : R.rim, f₁ (hκ.rimIncl p) = f₂ (hκ.rimIncl p) := fun p => by
    show _ = R.rightIncl (g _)
    rw [hg, R.rightIncl_rimIncl]
  have hΘ : ∀ p q (γ : Quotient (hκ.rimIncl p) (hκ.rimIncl q)),
      (γ.map f₂).cast (hagree p) (hagree q) = γ.map f₁ := fun p q γ => by
    induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
    exact Eq.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)) (hgΘ p q (.mk a))
  obtain ⟨κ, hnat, htriv⟩ := exists_natural_classes (hagree ⟨p₁, hp₁⟩) (hΘ _ _)
  have hκrim : ∀ p, κ (hκ.rimIncl p) = (Quotient.refl _).cast rfl (hagree p).symm := fun p =>
    htriv _ (hagree p) (.mk (PathConnectedSpace.somePath _ _)) (hΘ _ _ _)
  -- the boundary of the lens
  let A : Set (closure P.lens) := Subtype.val ⁻¹' frontier P.lens
  let A' : Set (closure R.inner) := Subtype.val ⁻¹' frontier R.inner
  have hA : ∀ x : A, ∃ y ∈ P.part, (r x.1 : (S ∩ O : Set X)) = y ∧
      (((x.1 : closure P.lens) : X) = y ∨ (x.1 : X) = C.leftLine (y, P.depth y)) := fun x => by
    obtain ⟨⟨y, t⟩, ⟨hq, ht⟩, hx⟩ := hLfr.subset x.2
    refine ⟨y, P.mem_part_of_mem_region hq, hrline _ y t hx.symm hq, ?_⟩
    rcases ht with ht | ht <;> simp only at ht <;> subst ht
    · exact .inl (hx.symm.trans (hline y))
    · exact .inr hx.symm
  let Low : A → Prop := fun x => (x.1 : X) = ((r x.1 : (S ∩ O : Set X)) : X)
  let F : A → closure R.inner := fun x => if Low x then f₁ (r x.1) else f₂ (r x.1)
  let Upp : A → Prop := fun x =>
    (x.1 : X) = C.leftLine ((r x.1 : (S ∩ O : Set X)), P.depth (r x.1 : (S ∩ O : Set X)))
  have hor : ∀ x, Low x ∨ Upp x := fun x => by
    obtain ⟨y, -, hy, h⟩ := hA x
    show (x.1 : X) = _ ∨ (x.1 : X) = C.leftLine (_, P.depth _)
    rwa [hy]
  have hmem : ∀ y : R.leftPart, (y : (S ∩ O : Set X)) ∈ P.part := fun y => hPpart.superset y.2
  have hboth : ∀ x, Low x → Upp x → ∃ p, r x.1 = hκ.rimIncl p := fun x h1 h2 => by
    have hd := congrArg Prod.snd (P.injOn_leftLine (hlow _ (hmem _)) (hupp _ (hmem _))
      ((hline _).trans (h1.symm.trans h2)))
    obtain ⟨p, hp⟩ := hzero _ (hmem _) hd.symm
    exact ⟨p, Subtype.ext hp⟩
  have hFlow : ∀ x, Low x → F x = f₁ (r x.1) := fun x h => if_pos h
  have hFupp : ∀ x, Upp x → F x = f₂ (r x.1) := fun x h => by
    by_cases h1 : Low x
    · obtain ⟨p, hp⟩ := hboth x h1 h
      rw [hFlow x h1, hp, hagree]
    · exact if_neg h1
  let κA : ∀ x, Quotient (f₁ (r x.1)) (F x) := fun x =>
    if h : Low x then (Quotient.refl _).cast rfl (hFlow x h)
    else (κ (r x.1)).cast rfl (hFupp x ((hor x).resolve_left h))
  have hκlow : ∀ x (h : Low x), κA x = (Quotient.refl _).cast rfl (hFlow x h) :=
    fun x h => dif_pos h
  have hκupp : ∀ x (h : Upp x), κA x = (κ (r x.1)).cast rfl (hFupp x h) := fun x h => by
    by_cases h1 : Low x
    · obtain ⟨p, hp⟩ := hboth x h1 h
      rw [hκlow x h1]
      have : ∀ (y : R.leftPart), y = hκ.rimIncl p → ∀ hy : f₁ y = f₂ y,
          κ y = (Quotient.refl _).cast rfl hy.symm := by
        rintro _ rfl hy
        exact hκrim p
      rw [this _ hp (by rw [hp, hagree]), Path.Homotopic.Quotient.cast_cast]
    · exact dif_neg h1
  have hrc : Continuous fun x : A => (r x.1 : (S ∩ O : Set X)) :=
    continuous_subtype_val.comp (r.continuous.comp continuous_subtype_val)
  have hclLow : IsClosed {x | Low x} := isClosed_eq
    (continuous_subtype_val.comp continuous_subtype_val) (continuous_subtype_val.comp hrc)
  have hclUpp : IsClosed {x | Upp x} := isClosed_eq
    (continuous_subtype_val.comp continuous_subtype_val)
    (C.continuous_leftLine.comp (hrc.prodMk (P.continuous_depth.comp hrc)))
  have hcov : {x | Low x} ∪ {x | Upp x} = univ := eq_univ_of_forall hor
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← hcov]
    exact (((f₁.continuous.comp (r.continuous.comp continuous_subtype_val)).continuousOn).congr
      fun x hx => hFlow x hx).union_of_isClosed
      (((f₂.continuous.comp (r.continuous.comp continuous_subtype_val)).continuousOn).congr
        fun x hx => hFupp x hx) hclLow hclUpp
  have hfr₁ : ∀ y, f₁ y ∈ A' := fun y =>
    R.frontier_inner.superset (.inl (mem_image_of_mem _ y.2))
  have hfr₂ : ∀ y, f₂ y ∈ A' := fun y =>
    R.frontier_inner.superset (.inr (mem_image_of_mem _ (g y).2))
  have hFA : ∀ x, F x ∈ A' := fun x => by
    rcases hor x with h | h
    · exact hFlow x h ▸ hfr₁ _
    · exact hFupp x h ▸ hfr₂ _
  have h12 : ∀ y y', f₁ y = f₂ y' → y = y' ∧ ∃ p, y = hκ.rimIncl p := fun y y' hyy => by
    have hX' : ((y : (S ∩ O : Set X)) : X) = ((g y' : (T ∩ O : Set X)) : X) :=
      congrArg Subtype.val hyy
    obtain ⟨p, hp, hpy⟩ := R.inter_parts.subset
      ⟨mem_image_of_mem _ y.2, hX' ▸ mem_image_of_mem _ (g y').2⟩
    have hy : y = hκ.rimIncl ⟨p, hp⟩ := Subtype.ext (Subtype.ext (hpy.symm.trans (by
      show _ = C.tube (p, ⟨0, by simp⟩, R.squash 0)
      rw [R.squash_zero, C.tube_zero])))
    refine ⟨?_, _, hy⟩
    rw [hy]
    refine (g.injective ?_).symm
    rw [hg]
    refine Subtype.ext (Subtype.ext (hX'.symm.trans (hpy.symm.trans ?_)))
    show _ = C.tube (p, R.squash 0, ⟨0, by simp⟩)
    rw [R.squash_zero, C.tube_zero]
  have hext : ∀ x x', Low x → Low x' ∨ r x.1 = r x'.1 ∧ (∃ p, r x.1 = hκ.rimIncl p) ∧ Upp x' →
      r x.1 = r x'.1 → x = x' := fun x x' h h' he => by
    refine Subtype.ext (Subtype.ext (h.trans ?_))
    rcases h' with h' | ⟨-, ⟨p, hp⟩, h'⟩
    · rw [he]
      exact h'.symm
    · rw [h', ← he, hp, hdrim, hline]
  have hFi : Injective F := fun x x' hxx => by
    rcases hor x with h | h <;> rcases hor x' with h' | h'
    · exact hext x x' h (.inl h') (hf₁ ((hFlow x h).symm.trans (hxx.trans (hFlow x' h'))))
    · obtain ⟨he, hp⟩ := h12 _ _ ((hFlow x h).symm.trans (hxx.trans (hFupp x' h')))
      exact hext x x' h (.inr ⟨he, hp, h'⟩) he
    · obtain ⟨he, hp⟩ := h12 _ _ ((hFlow x' h').symm.trans (hxx.symm.trans (hFupp x h)))
      exact (hext x' x h' (.inr ⟨he, hp, h⟩) he).symm
    · have he : r x.1 = r x'.1 := g.injective (Subtype.ext (Subtype.ext (congrArg
        (Subtype.val (p := (· ∈ closure R.inner)))
        ((hFupp x h).symm.trans (hxx.trans (hFupp x' h'))))))
      exact Subtype.ext (Subtype.ext (h.trans (by rw [he]; exact h'.symm)))
  have hpt : ∀ q ∈ P.region, q.2 = 0 ∨ q.2 = P.depth q.1 →
      ∃ x : A, (x.1 : X) = C.leftLine q ∧ (r x.1 : (S ∩ O : Set X)) = q.1 := fun q hq hs => by
    let x : closure P.lens := ⟨C.leftLine q, hLcl.superset (mem_image_of_mem _ hq)⟩
    exact ⟨⟨x, hLfr.superset ⟨q, ⟨hq, hs⟩, rfl⟩⟩, rfl, hrline x q.1 q.2 rfl hq⟩
  have hFs : ∀ w ∈ A', ∃ x, F x = w := fun w hw => by
    rcases R.frontier_inner.subset hw with ⟨y, hy, hyw⟩ | ⟨z, hz, hzw⟩
    · obtain ⟨x, hx, hxr⟩ := hpt (y, 0) (hlow y (hPpart.superset hy)) (.inl rfl)
      refine ⟨x, (hFlow x (hx.trans ((hline y).trans (by rw [hxr])))).trans (Subtype.ext ?_)⟩
      show (((r x.1 : R.leftPart) : (S ∩ O : Set X)) : X) = w
      rw [hxr, hyw]
    · set y := g.symm ⟨z, hz⟩
      obtain ⟨x, hx, hxr⟩ := hpt (y.1, P.depth y.1) (hupp _ (hmem y)) (.inr rfl)
      refine ⟨x, (hFupp x (hx.trans (by rw [hxr]))).trans (Subtype.ext ?_)⟩
      show (((g (r x.1) : R.rightPart) : (T ∩ O : Set X)) : X) = w
      rw [show r x.1 = y from Subtype.ext hxr, g.apply_symm_apply, hzw]
  have : CompactSpace A := isCompact_iff_compactSpace.1
    ((isClosed_frontier.preimage continuous_subtype_val).isCompact)
  let b : A ≃ₜ A' := (hFc.subtype_mk hFA).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => (⟨F x, hFA x⟩ : A'))
      ⟨fun x x' h => hFi (congrArg Subtype.val h), fun w =>
        (hFs w w.2).imp fun x hx => Subtype.ext hx⟩)
  -- naturality along the boundary
  obtain ⟨ε, c, -, hc, hc0, hcq⟩ := P.exists_lens_collar
  have hc₁ : ∀ p t, 0 ≤ t → Low (c (p, t)) := fun p t ht => by
    obtain ⟨bb, -, hreg, hv⟩ := hcq p t
    rw [if_pos ht] at hreg hv
    show ((c (p, t)).1 : X) = _
    rw [hrline _ _ _ hv hreg, hv, hline]
  have hc₂ : ∀ p t, t ≤ 0 → Upp (c (p, t)) := fun p t ht => by
    obtain ⟨bb, hbb, hreg, hv⟩ := hcq p t
    show ((c (p, t)).1 : X) = C.leftLine (_, P.depth _)
    rw [hrline _ _ _ hv hreg]
    obtain ⟨⟨y, s⟩, ⟨hys, hs⟩, he⟩ := hLfr.subset (c (p, t)).2
    obtain ⟨he1, he2⟩ := Prod.ext_iff.1 (P.injOn_leftLine hys hreg (he.trans hv))
    simp only at he1 he2 hs
    subst he1 he2
    rcases ht.lt_or_eq with ht | rfl
    · rw [if_neg (not_le.2 ht)] at hs hv
      rcases hs with hs | hs
      · rw [hv, show bb = ⟨0, by simp⟩ from Subtype.ext hs,
          P.depth_crossLeft p.2 (by simp [P.width_pos])]
        exact congrArg (fun s => C.leftLine (_, s)) hd0.symm
      · rw [hv, ← hs]
    · rw [if_pos le_rfl] at hv
      rw [hline, hc0] at hv
      have hb0 : bb = ⟨0, by simp⟩ := by
        have := C.injective_crossLeft (a₁ := (p.1, bb)) (a₂ := (p.1, ⟨0, by simp⟩))
          (Subtype.ext (hv.symm.trans (C.crossLeft_zero p.1).symm))
        exact (Prod.ext_iff.1 this).2
      rw [hb0, P.depth_crossLeft p.2 (by simp [P.width_pos]), hc0]
      rw [hd0, hline, C.crossLeft_zero]
  have hmeet : {x | Low x} ∩ {x | Upp x} ⊆ range c := fun x hx => by
    obtain ⟨p, hp⟩ := hboth x hx.1 hx.2
    refine ⟨(⟨p.1, hPrim.superset p.2⟩, 0), Subtype.ext (Subtype.ext ?_)⟩
    rw [hc0, show (x.1 : X) = ((r x.1 : (S ∩ O : Set X)) : X) from hx.1, hp]
    show _ = C.tube (p.1, ⟨0, by simp⟩, R.squash 0)
    rw [R.squash_zero, C.tube_zero]
  let iA : C(A, closure P.lens) := ⟨Subtype.val, continuous_subtype_val⟩
  let iA' : C(A', closure R.inner) := ⟨Subtype.val, continuous_subtype_val⟩
  have hnatA : ∀ {x y : A} (α : Quotient x y),
      (((α.map iA).map r).map f₁).trans (κA y) =
        (κA x).trans ((α.map (b : C(A, A'))).map iA') := fun {x y} α => by
    refine pathClass_induction_of_rim hclLow hclUpp hcov hc (fun q => hc₁ q.1 q.2)
      (fun q => hc₂ q.1 q.2) hmeet
      (P := fun {u v} β => (((β.map iA).map r).map f₁).trans (κA v) =
        (κA u).trans ((β.map (b : C(A, A'))).map iA'))
      (fun {u v w} β β' h h' => ?_) (fun {u v} a ha => ?_) (fun {u v} a ha => ?_) α
    · simp only [quotient_map_trans]
      exact trans_natural h h'
    · rw [hκlow u (ha a.source_mem_range), hκlow v (ha a.target_mem_range)]
      refine Eq.trans (trans_cast_eq_cast_trans
        ((trans_refl (((Path.Homotopic.Quotient.mk a).map iA).map r |>.map f₁)).trans
          (refl_trans _).symm)
        (hFlow u (ha a.source_mem_range)) (hFlow v (ha a.target_mem_range))) ?_
      refine congrArg (Quotient.trans _) (congrArg Path.Homotopic.Quotient.mk ?_)
      exact Path.ext (funext fun t => (hFlow (a t) (ha (mem_range_self t))).symm)
    · rw [hκupp u (ha a.source_mem_range), hκupp v (ha a.target_mem_range)]
      refine Eq.trans (trans_cast_eq_cast_trans (hnat _ _ _)
        (hFupp u (ha a.source_mem_range)) (hFupp v (ha a.target_mem_range))) ?_
      refine congrArg (Quotient.trans _) (congrArg Path.Homotopic.Quotient.mk ?_)
      exact Path.ext (funext fun t => (hFupp (a t) (ha (mem_range_self t))).symm)
  obtain ⟨Θ⟩ := exists_boundaryPathIso_of_natural (i := iA) (i' := iA') (b := (b : C(A, A')))
    (r := r) (j := f₁) (fun x y => hr _ _) (fun x y => hbij _ _) κA fun x y => hnatA
  -- the homeomorphism
  have : Nonempty A := ⟨c (⟨p₁, hPrim.superset hp₁⟩, 0)⟩
  have hWfl := R.isFlatSide_inner hS hT
  obtain ⟨H, hH, -⟩ := hLi.exists_homeomorph_of_boundaryPathIso hWi
    (hL.isOrientableManifold hLne hX) (hWfl.isOrientableManifold R.isConnected_inner.nonempty hX)
    (i := iA) (i' := iA') IsEmbedding.subtypeVal
    (show range Subtype.val = _ by rw [hL.manifoldBoundary_eq, Subtype.range_coe_subtype]; rfl)
    IsEmbedding.subtypeVal
    (show range Subtype.val = _ by rw [hWfl.manifoldBoundary_eq, Subtype.range_coe_subtype]; rfl) Θ
  let h : (S ∩ O : Set X) × ℝ → X := fun q =>
    if hq : C.leftLine q ∈ closure P.lens then ((H ⟨_, hq⟩ : closure R.inner) : X)
    else C.leftLine q
  have hin : ∀ q ∈ P.region, C.leftLine q ∈ closure P.lens := fun q hq =>
    hLcl.superset (mem_image_of_mem _ hq)
  have hval : ∀ q (hq : q ∈ P.region), h q = H ⟨_, hin q hq⟩ := fun q hq => dif_pos (hin q hq)
  have himage : h '' P.region = closure R.inner := by
    ext w
    refine ⟨fun ⟨q, hq, hqw⟩ => hqw ▸ hval q hq ▸ (H _).2, fun hw => ?_⟩
    obtain ⟨q, hq, hqx⟩ := hLcl.subset (H.symm ⟨w, hw⟩).2
    refine ⟨q, hq, ?_⟩
    rw [hval q hq, show (⟨_, hin q hq⟩ : closure P.lens) = H.symm ⟨w, hw⟩ from Subtype.ext hqx,
      H.apply_symm_apply]
  refine ⟨P, h, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hPpart, hPrim, himage⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (H.continuous.comp (Continuous.subtype_mk
      (C.continuous_leftLine.comp continuous_subtype_val) fun q => hin _ q.2))).congr
        fun q => (hval q.1 q.2).symm
  · intro a ha a' ha' haa
    rw [hval a ha, hval a' ha'] at haa
    exact P.injOn_leftLine ha ha' (congrArg Subtype.val (H.injective (Subtype.ext haa)))
  · exact fun q hq => R.closure_subset (himage.subset (mem_image_of_mem h hq))
  · intro y hy
    obtain ⟨x, hx, hxr⟩ := hpt (y, 0) (hlow y hy) (.inl rfl)
    rw [hval _ (hlow y hy), show (⟨_, hin _ (hlow y hy)⟩ : closure P.lens) = iA x from
      Subtype.ext hx.symm, hH x]
    show (F x : X) = y
    rw [hFlow x (hx.trans ((hline y).trans (by rw [hxr])))]
    exact congrArg Subtype.val hxr
  · intro y hy
    obtain ⟨x, hx, hxr⟩ := hpt (y, P.depth y) (hupp y hy) (.inr rfl)
    rw [hval _ (hupp y hy), show (⟨_, hin _ (hupp y hy)⟩ : closure P.lens) = iA x from
      Subtype.ext hx.symm, hH x]
    show (F x : X) = P.pair y
    rw [hFupp x (hx.trans (by rw [hxr])), show y = (r x.1 : (S ∩ O : Set X)) from hxr.symm, hpair]
    rfl
  · exact himage.symm ▸ hPl
  · exact himage.symm ▸ hPr

end Crossing.PieceRegion

end Canon

end
