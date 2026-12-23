import Canon.Other.Proofs.Knot.BoundarySlope
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Essential
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Components
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Strip
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Manifold.ThreeManifold.BoundaryPi1Injective

/-!
# An injective surface with boundary slope is essential

A connected properly embedded surface in a knot exterior that is π₁-injective, boundary
π₁-injective and meets the boundary torus in curves of one slope is essential. It is not parallel
to the boundary: it would have one boundary circle, and the product region would map a copy of it
onto the whole torus, the circle included.

## Main results

* `Canon.HasBoundarySlope.of_isPi1Injective`
-/

noncomputable section

open Set Function Metric Topology
open scoped unitInterval

namespace Canon

/-- The complement of a curve with a slope in the torus is connected. -/
theorem Slope.IsRepresentedBy.isPreconnected_compl {r : OnePoint ℚ} {C : Set Torus}
    (h : (Slope.ofRat r).IsRepresentedBy C) : IsPreconnected Cᶜ := by
  have key : ∀ {p q : ℤ}, IsCoprime p q → 0 < q → IsPreconnected (range (torusCurve p q))ᶜ := by
    intro p q hpq hq
    rw [show (range (torusCurve p q))ᶜ = torusStripMap p q '' (univ ×ˢ Ioo (0 : ℝ) 1) from ?_]
    · exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
        continuous_torusStripMap.continuousOn
    refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨⟨u, s⟩, hs, rfl⟩ := exists_torusStripMap_eq hpq hq y
      refine ⟨(u, s), ⟨trivial, hs.1.lt_of_ne fun e => hy ?_, hs.2⟩, rfl⟩
      exact ⟨u, by rw [← torusStripMap_zero, show (0 : ℝ) = s from e]⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact torusStripMap_notMem_range_torusCurve hpq hq hx.2
  obtain ⟨hN, hC⟩ := h
  induction r using OnePoint.rec with
  | infty =>
    obtain ⟨ψ, -, hψ⟩ : AreAmbientIsotopic C (range (torusCurve 1 0)) := Quotient.exact hC
    have h01 := key (isCoprime_one_right : IsCoprime (0 : ℤ) 1) one_pos
    let sw : Torus ≃ₜ Torus := Homeomorph.prodComm Circle Circle
    have hsw : sw '' range (torusCurve 0 1) = range (torusCurve 1 0) := by
      rw [← range_comp]
      exact congrArg range (funext fun z => by simp [sw, torusCurve])
    have h10 : IsPreconnected (range (torusCurve 1 0))ᶜ := by
      rw [← hsw, ← image_compl_eq sw.bijective]
      exact h01.image _ sw.continuous.continuousOn
    rw [← hψ, ← image_compl_eq ψ.bijective] at h10
    exact ψ.isInducing.isPreconnected_image.1 h10
  | coe r =>
    obtain ⟨ψ, -, hψ⟩ : AreAmbientIsotopic C (range (torusCurve r.num r.den)) := Quotient.exact hC
    have hr := key (Rat.isCoprime_num_den r) (by exact_mod_cast r.pos)
    rw [← hψ, ← image_compl_eq ψ.bijective] at hr
    exact ψ.isInducing.isPreconnected_image.1 hr

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A connected boundary parallel surface that is boundary π₁-injective has connected
boundary. -/
theorem IsBoundaryParallel.isPreconnected_manifoldBoundary (hp : IsBoundaryParallel S)
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hc : IsConnected S)
    (hb : IsBoundaryPi1Injective S) : IsPreconnected (manifoldBoundary 2 S) := by
  obtain ⟨h, hh, h0, h1, hside⟩ := hp
  have := hS.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.1 hc
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  refine isPreconnected_of_forall_pair fun a ha b hb' => ?_
  let α : Path a b := PathConnectedSpace.somePath a b
  let idI : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  let P : Path (a, (0 : I)) (b, 0) :=
    (((Path.refl a).prod idI).trans (α.prod (Path.refl 1))).trans ((Path.refl b).prod idI.symm)
  let β : Path (a : M) b := (P.map hh.continuous).cast (h0 a).symm (h0 b).symm
  have hβ : ∀ t, β t ∈ manifoldBoundary 3 M := fun t => by
    show h (P t) ∈ _
    simp only [P, Path.trans_apply]
    split_ifs
    exacts [hside _ ha _, h1 _, hside _ hb' _]
  have hαβ : (α.map continuous_subtype_val).Homotopic β := by
    have e : (α.prod (Path.refl (0 : I))).Homotopic P := by
      rw [show P = (((Path.refl a).trans α).trans (Path.refl b)).prod
        ((idI.trans (Path.refl 1)).trans idI.symm) by
          simp only [P, Path.trans_prod_eq_prod_trans]]
      refine Nonempty.map2 Path.Homotopic.prodHomotopy ?_ (SimplyConnectedSpace.paths_homotopic _ _)
      exact ⟨((Path.Homotopy.transRefl _).trans (Path.Homotopy.reflTrans α)).symm⟩
    obtain ⟨F⟩ := e.map (⟨h, hh.continuous⟩ : C(S × I, M))
    exact ⟨(F.pathCast (h0 a).symm (h0 b).symm).cast (Path.ext (funext fun t => h0 (α t)))
      (Path.ext rfl)⟩
  obtain ⟨γ, hγ, -⟩ := hb a b ha hb' α ⟨β, hβ, hαβ⟩
  exact ⟨range γ, range_subset_iff.2 hγ, ⟨0, γ.source⟩, ⟨1, γ.target⟩,
    isPreconnected_range γ.continuous⟩

/-- A surface is not boundary parallel if it meets a torus boundary in a non-empty set with
connected complement there: the product region would cover the torus, and the edge of a surface
would be a point inside it. -/
theorem IsProperlyEmbeddedSurface.not_isBoundaryParallel_of_isPreconnected_compl
    (hS : IsProperlyEmbeddedSurface S) {T : Torus → M} (hT : IsEmbedding T)
    (hTr : range T = manifoldBoundary 3 M) (hne : (T ⁻¹' S).Nonempty)
    (hC : IsPreconnected (T ⁻¹' S)ᶜ) : ¬ IsBoundaryParallel S := by
  rintro ⟨h, hh, h0, h1, hside⟩
  have hbd : ∀ x : S, x ∈ manifoldBoundary 2 S ↔ (x : M) ∈ range T := fun x => by
    rw [hTr, hS.isLocallyBicollared.mem_manifoldBoundary_iff hS.isSurface x]
  set D : Set (S × I) := {p | p.1 ∈ manifoldBoundary 2 S ∨ p.2 = 1}
  have hD : IsClosed D := (isClosed_manifoldBoundary.preimage continuous_fst).union
    (isClosed_eq continuous_snd continuous_const)
  have hDT : ∀ p ∈ D, h p ∈ range T := by
    rintro ⟨x, t⟩ (hx | rfl : x ∈ manifoldBoundary 2 S ∨ t = 1) <;> rw [hTr]
    exacts [hside x hx t, h1 x]
  have hzero : ∀ p, h p ∈ S → p.2 = 0 := fun p hp =>
    congrArg Prod.snd (hh.injective (a₂ := (⟨_, hp⟩, 0)) (h0 ⟨_, hp⟩).symm)
  have hinv : ∀ p ∈ D, T (invFun T (h p)) = h p := fun p hp => invFun_eq (hDT p hp)
  set A : Set Torus := T ⁻¹' (h '' D)
  have hA : IsClosed A := (hh.isClosedMap _ hD).preimage hT.continuous
  have hopen : IsOpen (A \ T ⁻¹' S) := isOpen_iff_mem_nhds.2 fun y ⟨⟨⟨x, t⟩, hp, hy⟩, hyS⟩ => by
    have ht : t ≠ 0 := fun e => hyS (show T y ∈ S by rw [← hy, e, h0]; exact x.2)
    obtain ⟨e, he⟩ := hS.isSurface.exists_chart x
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2 := fun v =>
      ⟨!₂[max (v 0) 0, v 1], by simp⟩
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {v | -1 < v 0} ∩ P ⁻¹' e.target
    have hP : Continuous P := by fun_prop
    have hU : IsOpen U :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter (e.open_target.preimage hP)
    let q : EuclideanSpace ℝ (Fin 2) → S × I := fun v =>
      (e.symm (P v), projIcc 0 1 zero_le_one (1 + v 0))
    have hq : ContinuousOn q U :=
      (e.continuousOn_symm.comp hP.continuousOn fun v hv => hv.2).prodMk (by fun_prop)
    have hqD : ∀ v ∈ U, q v ∈ D := fun v hv => by
      rcases le_total 0 (v 0) with h' | h'
      · exact Or.inr (projIcc_of_right_le zero_le_one (by linarith))
      · refine Or.inl ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e
          (e.map_target hv.2)).2 (mem_manifoldBoundary_halfSpace_iff.2 ?_))
        rw [e.right_inv hv.2]
        simp [P, h']
    let F : EuclideanSpace ℝ (Fin 2) → Torus := fun v => invFun T (h (q v))
    have hF : ContinuousOn F U := hT.isInducing.continuousOn_iff.2
      ((hh.continuous.comp_continuousOn hq).congr fun v hv => hinv _ (hqD v hv))
    have hFi : InjOn F U := fun v hv w hw hvw => by
      have hvw' : q v = q w := hh.injective
        (by rw [← hinv _ (hqD v hv), ← hinv _ (hqD w hw)]; exact congrArg T hvw)
      simp only [q, Prod.mk.injEq] at hvw'
      obtain ⟨e1, e2⟩ := hvw'
      have e1' := congrArg (fun z : EuclideanHalfSpace 2 => WithLp.ofLp z.1)
        (e.symm.injOn hv.2 hw.2 e1)
      have h10 : max (v 0) 0 = max (w 0) 0 := congrFun e1' 0
      have h11 : v 1 = w 1 := congrFun e1' 1
      have e2' := congrArg Subtype.val e2
      simp only [coe_projIcc] at e2'
      have h00 : v 0 = w 0 := by
        have := hv.1
        have := hw.1
        simp only [mem_ofPred_eq, max_def, min_def] at *
        split_ifs at * <;> linarith
      exact PiLp.ext fun i => by fin_cases i <;> assumption
    have hW := (isOpen_image_and_subset_manifoldInterior isTopologicalManifoldWithBoundary_torus
      hU hF hFi).1
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(e x).1 0 + (t : ℝ) - 1, (e x).1 1]
    have hpos : 0 < (e x).1 0 + (t : ℝ) :=
      add_pos_of_nonneg_of_pos (e x).2 (t.2.1.lt_of_ne fun e' => ht (Subtype.ext e'.symm))
    have hz : t ≠ 1 → (e x).1 0 = 0 := fun ht1 => mem_manifoldBoundary_halfSpace_iff.1
      ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e he).1 (hp.resolve_right ht1))
    have hPv : P v₀ = e x := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · show max ((e x).1 0 + (t : ℝ) - 1) 0 = (e x).1 0
        rcases eq_or_ne t 1 with rfl | ht1
        · simpa using (e x).2
        · rw [hz ht1]
          simpa using t.2.2
      · rfl
    have hv₀ : v₀ ∈ U := ⟨by simpa [v₀] using hpos,
      show P v₀ ∈ e.target from hPv ▸ e.map_source he⟩
    have hqv : q v₀ = (x, t) := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · show e.symm (P v₀) = x
        rw [hPv, e.left_inv he]
      · show (projIcc (0 : ℝ) 1 zero_le_one (1 + ((e x).1 0 + (t : ℝ) - 1)) : ℝ) = t
        rcases eq_or_ne t 1 with rfl | ht1
        · rw [projIcc_of_right_le zero_le_one (by simpa using (e x).2)]
          rfl
        · rw [hz ht1, show 1 + (0 + (t : ℝ) - 1) = t by ring, projIcc_val]
    refine Filter.mem_of_superset (hW.mem_nhds ⟨v₀, hv₀, hT.injective ?_⟩) ?_
    · rw [hinv _ (hqD _ hv₀), hqv, hy]
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨⟨q v, hqD v hv, (hinv _ (hqD v hv)).symm⟩, fun hvS => ?_⟩
      have h2 : projIcc (0 : ℝ) 1 zero_le_one (1 + v 0) = 0 :=
        hzero (q v) (hinv _ (hqD v hv) ▸ hvS)
      have h3 := congrArg Subtype.val h2
      simp only [coe_projIcc, Set.Icc.coe_zero] at h3
      have := hv.1
      simp only [mem_ofPred_eq, max_def, min_def] at *
      split_ifs at * <;> linarith
  obtain ⟨y₀, hy₀⟩ := hne
  have hsub : (T ⁻¹' S)ᶜ ⊆ A \ T ⁻¹' S := by
    refine hC.subset_of_closure_inter_subset hopen ?_ fun y ⟨hy, hyS⟩ =>
      ⟨closure_minimal sdiff_subset hA hy, hyS⟩
    have hd : ((⟨_, hy₀⟩ : S), (1 : I)) ∈ D := Or.inr rfl
    have hS1 : invFun T (h (⟨_, hy₀⟩, 1)) ∉ T ⁻¹' S := fun hm =>
      one_ne_zero (hzero (⟨_, hy₀⟩, 1) (by rw [← hinv _ hd]; exact hm))
    exact ⟨_, hS1, ⟨⟨_, hd, (hinv _ hd).symm⟩, hS1⟩⟩
  have hall : ∀ y, ∃ p ∈ D, h p = T y := fun y => by
    by_cases hy : T y ∈ S
    · exact ⟨(⟨_, hy⟩, 0), Or.inl ((hbd _).2 (mem_range_self y)), h0 _⟩
    · exact (hsub hy).1
  choose g hgD hg using hall
  have hgc : Continuous g := hh.isEmbedding.continuous_iff.2 (funext hg ▸ hT.continuous :)
  set x₀ : S := ⟨T y₀, hy₀⟩
  have hg₀ : g y₀ = (x₀, 0) := hh.injective ((hg y₀).trans (h0 x₀).symm)
  obtain ⟨e, he⟩ := hS.isSurface.exists_chart x₀
  obtain ⟨e', he'⟩ : y₀ ∈ manifoldInterior 2 Torus := manifoldInterior_torus ▸ mem_univ _
  let W : Set Torus := g ⁻¹' (e.source ×ˢ {t : I | (t : ℝ) < 1})
  have hW : IsOpen W :=
    (e.open_source.prod (isOpen_lt continuous_subtype_val continuous_const)).preimage hgc
  let U := e'.target ∩ e'.symm ⁻¹' W
  let G : EuclideanSpace ℝ (Fin 2) → S × I := fun v => g (e'.symm v)
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    !₂[((G v).2 : ℝ), (e (G v).1).1 1]
  have hG : ContinuousOn G U :=
    hgc.comp_continuousOn (e'.continuousOn_symm.mono inter_subset_left)
  have hφ : ContinuousOn φ U := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact (continuous_subtype_val.comp continuous_snd).comp_continuousOn hG
    · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).comp_continuousOn
        (e.continuousOn.comp (continuous_fst.comp_continuousOn hG) fun v hv => hv.2.1)
  have hedge : ∀ v ∈ U, (e (G v).1).1 0 = 0 := fun v hv => mem_manifoldBoundary_halfSpace_iff.1
    ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e hv.2.1).1
      ((hgD _).resolve_right fun e1 => (show ((G v).2 : ℝ) < 1 from hv.2.2).ne
        (congrArg Subtype.val e1)))
  have hφi : InjOn φ U := fun v hv w hw hvw => by
    have h20 : ((G v).2 : ℝ) = (G w).2 := congrArg (fun z => z 0) hvw
    have h21 : (e (G v).1).1 1 = (e (G w).1).1 1 := congrArg (fun z => z 1) hvw
    have hG' : G v = G w := Prod.ext (e.injOn hv.2.1 hw.2.1 (Subtype.ext (PiLp.ext fun i => by
      fin_cases i
      · exact (hedge v hv).trans (hedge w hw).symm
      · exact h21))) (Subtype.ext h20)
    exact e'.symm.injOn hv.1 hw.1 (hT.injective (by rw [← hg, ← hg]; exact congrArg h hG'))
  have hUo : IsOpen U := e'.isOpen_inter_preimage_symm hW
  have hv₀ : e' y₀ ∈ U := ⟨e'.map_source he', show e'.symm (e' y₀) ∈ W by
    rw [e'.left_inv he']
    simp only [W, mem_preimage, hg₀]
    exact ⟨he, show ((0 : I) : ℝ) < 1 by simp⟩⟩
  have hint : φ (e' y₀) ∈ interior {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} :=
    interior_maximal (by rintro _ ⟨v, -, rfl⟩; exact (G v).2.2.1)
      (isOpen_image_of_continuousOn_injOn hUo hφ hφi) (mem_image_of_mem φ hv₀)
  rw [interior_halfSpace] at hint
  have : ((G (e' y₀)).2 : ℝ) = 0 := by simp [G, e'.left_inv he', hg₀]
  have h' : 0 < ((G (e' y₀)).2 : ℝ) := hint
  exact h'.ne' this

/-- A connected, π₁-injective and boundary π₁-injective surface that is locally flat and meets
the boundary torus in curves of slope `r` has boundary slope `r`. -/
theorem HasBoundarySlope.of_isPi1Injective {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    {S : Set (knotExterior τ)} {r : OnePoint ℚ} (hP : IsProperlyEmbeddedSurface S)
    (hc : IsConnected S) (h1 : IsPi1Injective S) (hb : IsBoundaryPi1Injective S)
    (meets_torus : (hτ.isTubeFamily.boundaryTorus () ⁻¹' S).Nonempty)
    (isRepresentedBy : ∀ x ∈ hτ.isTubeFamily.boundaryTorus () ⁻¹' S,
      (Slope.ofRat r).IsRepresentedBy
        (connectedComponentIn (hτ.isTubeFamily.boundaryTorus () ⁻¹' S) x))
    (isLocallyFlat : ∀ p ∈ S, ∃ e : OpenPartialHomeomorph (knotExterior τ) (EuclideanHalfSpace 3),
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).1 2 = 0) :
    HasBoundarySlope hτ S (Slope.ofRat r) := by
  set T := hτ.isTubeFamily.boundaryTorus ()
  have hTe : IsEmbedding T := StateSurface.isEmbedding_boundaryTorus hτ
  have hM : manifoldBoundary 3 (knotExterior τ) = range T :=
    hτ.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨y₀, hy₀⟩ := meets_torus
  have hC : T '' (T ⁻¹' S) = Subtype.val '' manifoldBoundary 2 S := by
    rw [hP.boundary_eq, hM, image_preimage_eq_inter_range]
  have hne : (manifoldBoundary 2 S).Nonempty :=
    (hC ▸ (nonempty_of_mem hy₀).image T : (Subtype.val '' manifoldBoundary 2 S).Nonempty).of_image
  have hclosed : ∀ {Y : Type} [TopologicalSpace Y], IsClosedTopologicalManifold 2 Y →
      IsEmpty (S ≃ₜ Y) := fun {Y} _ hY => ⟨fun f => by
    have h := hne.image f
    rw [image_manifoldBoundary, manifoldBoundary_eq_empty_iff.2 hY.interior_eq_univ] at h
    exact not_nonempty_empty h⟩
  have hwhole : ∀ x ∈ S, connectedComponentIn S x = S := fun x hx =>
    hc.isPreconnected.connectedComponentIn hx
  refine ⟨⟨hP, ⟨_, hy₀⟩, h1, hb.isBoundaryIncompressible hP, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx _ _ => ?_⟩, ⟨y₀, hy₀⟩, isRepresentedBy, isLocallyFlat⟩
  · rw [hwhole x hx]
    exact hclosed RealProjectivePlane.isClosedTopologicalManifold
  · rw [hwhole x hx]
    exact fun ⟨f⟩ => ((hclosed (isClosedTopologicalManifold_sphere (n := 2))).false f).elim
  · -- a disc in the torus with this rim would contract a boundary curve
    rw [hwhole x hx]
    rintro - g hg hgb hrim -
    obtain ⟨⟨c, -, hcr, hcn⟩, -⟩ := isRepresentedBy y₀ hy₀
    have hcS : ∀ z, T (c z) ∈ S := fun z =>
      connectedComponentIn_subset (T ⁻¹' S) y₀ (hcr.subset (mem_range_self z))
    have hgT : ∀ d, g d ∈ range T := fun d => hM ▸ hgb (mem_range_self d)
    choose k hk using hgT
    have hkc : Continuous k := hTe.continuous_iff.2 (funext hk ▸ hg.continuous :)
    have hki : Injective k := fun a b h => hg.injective (by rw [← hk, ← hk, h])
    have hon : ∀ z, ∃ d, k d = c z := fun z => by
      obtain ⟨d, -, hd⟩ := hrim.ge ⟨hcS z, hM ▸ mem_range_self (c z)⟩
      exact ⟨d, hTe.injective ((hk d).trans hd)⟩
    choose j hj using hon
    have hjc : Continuous j := (hkc.isClosedEmbedding hki).isInducing.continuous_iff.2
      (funext hj ▸ c.continuous :)
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    refine hcn ?_
    rw [show c = (⟨k, hkc⟩ : C(_, Torus)).comp ⟨j, hjc⟩ from ContinuousMap.ext fun z => (hj z).symm]
    exact ((id_nullhomotopic _).comp_left ⟨j, hjc⟩).comp_right ⟨k, hkc⟩
  · rw [hwhole x hx]
    intro hpar
    have hconn : IsPreconnected (T ⁻¹' S) := by
      refine hTe.isInducing.isPreconnected_image.1 ?_
      rw [hC]
      exact (hpar.isPreconnected_manifoldBoundary hP.isSurface hc hb).image _
        continuous_subtype_val.continuousOn
    have hrep := isRepresentedBy y₀ hy₀
    rw [hconn.connectedComponentIn hy₀] at hrep
    exact hP.not_isBoundaryParallel_of_isPreconnected_compl hTe hM.symm ⟨y₀, hy₀⟩
      hrep.isPreconnected_compl hpar

end Canon
