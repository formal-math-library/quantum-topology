import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Double
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BallProduct
import Canon.Other.Proofs.Lemmas.Topology.SquareChain

/-!
# The sides of the band are annuli

The upright strips of the slabs and the squares of the balls cover the sides of the band and meet
only along upright sides, in pairs. So a piece of a side is a chain of squares, hence an annulus
with upright fibres: the twisted strip would reverse the orientation of the manifold across the
band.

## Main results

* `Canon.Carving.Frame.exists_side_annulus`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped unitInterval

namespace Canon.Carving

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The height in a slab of a parameter in the unit interval. -/
private def slabLevel (x : I) : Icc (-1 : ℝ) 1 :=
  ⟨2 * (x : ℝ) - 1, by linarith [x.2.1], by linarith [x.2.2]⟩

private theorem slabLevel_cond (x : Bool) : slabLevel (cond x 1 0) = faceLevel x := by
  cases x <;> refine Subtype.ext ?_ <;> norm_num [slabLevel, faceLevel]

private theorem slabLevel_injective : Injective slabLevel := fun x y h => Subtype.ext (by
  linarith [show 2 * (x : ℝ) - 1 = 2 * (y : ℝ) - 1 from congrArg Subtype.val h])

private theorem cond_injective {c c' : Bool} (h : (cond c 1 0 : I) = cond c' 1 0) : c = c' := by
  cases c <;> cases c' <;> simp_all

private theorem cond_symm_cond (d : Bool) (s : I) :
    cond d (σ (cond d (σ s) s)) (cond d (σ s) s) = s := by
  cases d <;> simp

variable {W : Type} [TopologicalSpace W] {K : Carving W}

/-- A map of a strip into a side of the band that is injective near each point and takes the
same values after a period with the interval reversed rules orientability out. -/
private theorem not_isOrientable_of_twisted [T2Space W]
    (hW : IsTopologicalManifoldWithBoundary 3 W) (b : C(ℝ × I, K.surface))
    (hloc : ∀ x, ∃ N ∈ 𝓝 x, InjOn b N) (htw : ∀ x s, b (x + 1, σ s) = b (x, s)) :
    ¬ IsOrientableManifold 3 W := by
  let φ : E3 → W := fun v =>
    K.band (b (v 1, projIcc 0 1 zero_le_one (v 0)), projIcc (-1) 1 (by norm_num) (v 2))
  let U : Set E3 := {v | v 0 ∈ Ioo (0 : ℝ) 1 ∧ v 2 ∈ Ioo (-1 : ℝ) 1}
  have hc : ∀ i : Fin 3, Continuous fun v : E3 => v i := fun i => PiLp.continuous_apply 2 _ i
  have hφc : Continuous φ := K.isEmbedding_band.continuous.comp
    ((b.continuous.comp ((hc 1).prodMk (continuous_projIcc.comp (hc 0)))).prodMk
      (continuous_projIcc.comp (hc 2)))
  have hU : IsOpen U := (isOpen_Ioo.preimage (hc 0)).inter (isOpen_Ioo.preimage (hc 2))
  have hU' : IsPreconnected U := by
    refine Convex.isPreconnected fun v hv w hw a a' ha ha' h => ⟨?_, ?_⟩
    · simpa using (convex_Ioo (0 : ℝ) 1) hv.1 hw.1 ha ha' h
    · simpa using (convex_Ioo (-1 : ℝ) 1) hv.2 hw.2 ha ha' h
  have hinj : ∀ v ∈ U, ∃ V, IsOpen V ∧ v ∈ V ∧ V ⊆ U ∧ InjOn φ V := by
    intro v hv
    let q : E3 → ℝ × I := fun w => (w 1, projIcc 0 1 zero_le_one (w 0))
    obtain ⟨N, hN, hNi⟩ := hloc (q v)
    obtain ⟨O, hON, hO, hvO⟩ := _root_.mem_nhds_iff.1 hN
    refine ⟨U ∩ q ⁻¹' O, hU.inter (hO.preimage ((hc 1).prodMk (continuous_projIcc.comp (hc 0)))),
      ⟨hv, hvO⟩, inter_subset_left, fun u hu w hw h => ?_⟩
    obtain ⟨hb, ht⟩ := Prod.mk.inj (K.isEmbedding_band.injective h)
    obtain ⟨h1, h0⟩ := Prod.mk.inj (hNi (hON hu.2) (hON hw.2) hb)
    ext i
    fin_cases i
    · simpa [projIcc_of_mem _ (Ioo_subset_Icc_self hu.1.1),
        projIcc_of_mem _ (Ioo_subset_Icc_self hw.1.1)] using congrArg Subtype.val h0
    · exact h1
    · simpa [projIcc_of_mem _ (Ioo_subset_Icc_self hu.1.2),
        projIcc_of_mem _ (Ioo_subset_Icc_self hw.1.2)] using congrArg Subtype.val ht
  have hlh : IsLocalHomeomorphOn φ U := fun v hv => by
    obtain ⟨V, hV, hvV, -, hVi⟩ := hinj v hv
    refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hVi.toPartialEquiv φ V)
      hφc.continuousOn ?_ hV, hvV, rfl⟩
    intro s hs
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hs
    show IsOpen (φ ∘ Subtype.val '' (Subtype.val ⁻¹' O : Set V))
    rw [image_comp, Subtype.image_preimage_val]
    exact (hW.isOpen_image (hV.inter hO) hφc.continuousOn (hVi.mono inter_subset_left)).1
  have hint : ∀ v ∈ U, φ v ∈ manifoldInterior 3 W := fun v hv => by
    obtain ⟨V, hV, hvV, -, hVi⟩ := hinj v hv
    exact (hW.isOpen_image hV hφc.continuousOn hVi).2 (mem_image_of_mem φ hvV)
  let a : E3 := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let p : E3 := EuclideanSpace.single 0 (1 / 2)
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hp : p ∈ U := ⟨by norm_num [p], by norm_num [p, h20]⟩
  have hR0 : ∀ v : E3, (coordReflection 3 v + a) 0 = 1 - v 0 := fun v => by
    simp [coordReflection_apply, a]; ring
  have hR1 : ∀ v : E3, (coordReflection 3 v + a) 1 = v 1 + 1 := fun v => by
    simp [coordReflection_apply, a]
  have hR2 : ∀ v : E3, (coordReflection 3 v + a) 2 = v 2 := fun v => by
    simp [coordReflection_apply, a]
  refine not_isOrientableManifold_of_reversing_map hU hU' hlh hint hp
    (T := fun v => coordReflection 3 v + a) ?_
    ((coordReflection 3).continuous.add continuous_const).continuousAt (coordReflection 3)
    det_coordReflection
    (hasLocalClass_of_hasFDerivAt ((coordReflection 3).hasFDerivAt.add_const a)
      (Eventually.of_forall fun v =>
        ((coordReflection 3).continuous.add continuous_const).continuousAt)) ?_
  · exact ⟨by rw [hR0]; norm_num [p], by rw [hR2]; norm_num [p, h20]⟩
  · filter_upwards [hU.mem_nhds hp] with v hv
    show K.band (_, _) = K.band (_, _)
    rw [hR0, hR1, hR2, projIcc_of_mem _ (Ioo_subset_Icc_self hv.1),
      projIcc_of_mem _ (show 1 - v 0 ∈ Icc (0 : ℝ) 1 by constructor <;> linarith [hv.1.1, hv.1.2])]
    exact congrArg (fun y => K.band (y, _)) (htw (v 1) ⟨v 0, Ioo_subset_Icc_self hv.1⟩)

variable [T2Space W]

/-- A piece of a side of the band of a tight carving is an annulus, whose fibres are upright
segments of the squares of the balls and of the strips of the slabs. -/
theorem Frame.exists_side_annulus (F : K.Frame) (hW : IsTopologicalManifoldWithBoundary 3 W)
    (hor : IsOrientableManifold 3 W) (prod : ∀ C, C ∈ K.ballComponents → BallProduct F C)
    (g : K.surface) (b : Bool) :
    ∃ Φ : Circle × I ≃ₜ connectedComponent g,
      (∀ q, (Φ q : K.surface) ∈ manifoldBoundary 2 K.surface ↔ q.2 = 0 ∨ q.2 = 1) ∧
      ∀ θ,
        (∃ (C : Set W) (hC : C ∈ K.ballComponents) (j : (prod C hC).Square) (a : I) (d : Bool),
          ∀ s, K.band (Φ (θ, s), faceLevel b) = (prod C hC).square j (a, cond d (σ s) s)) ∨
        ∃ (i : Fin K.numSlabs) (c d : Bool) (t : Icc (-1 : ℝ) 1), ∀ s,
          K.band (Φ (θ, s), faceLevel b) =
            K.slab i (F.chart i (cond c 1 0, cond d (σ s) s), t) := by
  classical
  -- all squares
  let BC := ↥K.ballComponents
  let P : (C : BC) → BallProduct F C.1 := fun C => prod C.1 C.2
  have : Finite BC := K.finite_ballComponents.to_subtype
  have : ∀ C : BC, Finite (P C).Square := fun C => (P C).finite_square
  let B := Σ C : BC, (P C).Square
  let A := Fin K.numSlabs × Bool
  let sq : A ⊕ B → C(I × I, W) := Sum.elim
    (fun a => ⟨fun z => K.slab a.1 (F.chart a.1 (cond a.2 1 0, z.2), slabLevel z.1),
      (K.slabsInBody.isEmbedding a.1).continuous.comp
        (((F.chart a.1).continuous.comp (continuous_const.prodMk continuous_snd)).prodMk
          (Continuous.subtype_mk (by fun_prop) _))⟩)
    (fun u => (P u.1).square u.2)
  have hB : ∀ (u : B) z, (P u.1).square u.2 z ∈ u.1.1 := fun u z => by
    obtain ⟨x, d, h⟩ := (P u.1).square_upright u.2 z.1
    exact (P u.1).range_product.le ⟨_, (h z.2).symm⟩
  have hdark : ∀ k z, sq k z ∈ K.bandSides := by
    rintro (a | u) z
    exacts [(F.mem_bandSides_iff a.1 _ _).2 (by cases a.2 <;> simp),
      (P u.1).square_mem_bandSides u.2 z]
  have hlight : ∀ k z, sq k z ∈ K.outer ↔ z.2 = 0 ∨ z.2 = 1 := by
    rintro (a | u) z
    exacts [F.mem_outer_iff a.1 _ _, (P u.1).square_mem_outer_iff u.2 z]
  -- the pairing of their sides
  let faces : (Σ C : BC, {p // range (slabFace K.slab p) ⊆ C.1}) ≃ Fin K.numSlabs × Bool :=
    Equiv.ofBijective (fun q => q.2.1) ⟨by
      rintro ⟨C, p, hp⟩ ⟨C', p', hp'⟩ (rfl : p = p')
      obtain rfl : C = C' := Subtype.ext (ballComponent_unique C.2 C'.2
        (hp (mem_range_self ⟨0, by simp⟩)) (hp' (mem_range_self _)))
      rfl, fun p => ⟨⟨⟨_, _, slabFace_mem_balls p ⟨0, by simp⟩, rfl⟩, p,
        range_slabFace_subset ⟨_, slabFace_mem_balls p ⟨0, by simp⟩, rfl⟩
          (mem_connectedComponentIn (slabFace_mem_balls p ⟨0, by simp⟩))⟩, rfl⟩⟩
  let E : A × Bool ≃ B × Bool :=
    (⟨fun q => ((q.1.1, q.2), q.1.2), fun q => ((q.1.1, q.2), q.1.2), fun _ => rfl,
      fun _ => rfl⟩ : A × Bool ≃ (Fin K.numSlabs × Bool) × Bool).trans <|
    (faces.symm.prodCongr (Equiv.refl Bool)).trans <|
    (Equiv.sigmaProdDistrib _ _).trans <|
    (Equiv.sigmaCongrRight fun C : BC => (P C).glue).trans (Equiv.sigmaProdDistrib _ _).symm
  let π₀ : Equiv.Perm ((A ⊕ B) × Bool) :=
    (Equiv.sumProdDistrib A B Bool).trans
      (((E.sumCongr E.symm).trans (Equiv.sumComm _ _)).trans (Equiv.sumProdDistrib A B Bool).symm)
  have hA : ∀ a x, π₀ (.inl a, x) = (.inr (E (a, x)).1, (E (a, x)).2) := fun a x => rfl
  have hπ₀ : ∀ q, π₀ (π₀ q) = q := by
    rintro ⟨a | u, x⟩
    · simp [π₀]
    · simp [π₀]
  have hne : ∀ q, π₀ q ≠ q := by
    rintro ⟨a | u, x⟩ <;> simp [π₀]
  have hglueA : ∀ a x, ∃ d : Bool, ∀ s, sq (.inl a) (cond x 1 0, s) =
      sq (.inr (E (a, x)).1) (cond (E (a, x)).2 1 0, cond d (σ s) s) := by
    intro a x
    obtain ⟨ε, hε⟩ := (P (faces.symm (a.1, x)).1).square_glue (faces.symm (a.1, x)).2 a.2
    refine ⟨ε, fun s => Eq.trans ?_ (hε (cond ε (σ s) s)).symm⟩
    rw [cond_symm_cond]
    have hface : ∀ p : Fin K.numSlabs × Bool, p = (a.1, x) → sq (.inl a) (cond x 1 0, s) =
        slabFace K.slab p (F.chart p.1 (cond a.2 1 0, s)) := by
      rintro _ rfl
      show K.slab a.1 (_, slabLevel (cond x 1 0)) = _
      rw [slabLevel_cond]
      rfl
    exact hface _ (faces.apply_symm_apply (a.1, x))
  have hglue : ∀ q : (A ⊕ B) × Bool, ∃ d : Bool, ∀ s, sq q.1 (cond q.2 1 0, s) =
      sq (π₀ q).1 (cond (π₀ q).2 1 0, cond d (σ s) s) := by
    rintro ⟨a | u, x⟩
    · exact hglueA a x
    · obtain ⟨⟨a, y⟩, hay⟩ := E.surjective (u, x)
      obtain ⟨d, hd⟩ := hglueA a y
      have hq : π₀ (.inr u, x) = (.inl a, y) := by
        rw [← hπ₀ (.inl a, y), hA, hay]
      refine ⟨d, fun s => ?_⟩
      rw [hq, hd, hay, cond_symm_cond]
  have hBB : ∀ u u' w w', sq (.inr u) w = sq (.inr u') w' → u = u' ∧ w = w' := by
    rintro ⟨C, j⟩ ⟨C', j'⟩ w w' h
    obtain rfl : C = C' := Subtype.ext
      (ballComponent_unique C.2 C'.2 (hB ⟨C, j⟩ w) (h.symm ▸ hB ⟨C', j'⟩ w'))
    obtain rfl : j = j' := by_contra fun hjj =>
      disjoint_left.1 ((P C).disjoint_square hjj) (mem_range_self w) ⟨w', h.symm⟩
    exact ⟨rfl, (P C).injective_square j h⟩
  have hAB : ∀ a u z w, sq (.inl a) z = sq (.inr u) w → ∃ x x' : Bool, z.1 = cond x 1 0 ∧
      π₀ (.inl a, x) = (.inr u, x') ∧ w.1 = cond x' 1 0 := by
    intro a u z w h
    obtain ⟨x, hx⟩ := slab_mem_balls_iff.1
      (show K.slab a.1 _ ∈ K.balls from h.symm ▸ ballComponent_subset u.1.2 (hB u w))
    have hz : z.1 = cond x 1 0 := slabLevel_injective (hx.trans (slabLevel_cond x).symm)
    obtain ⟨d, hd⟩ := hglueA a x
    obtain ⟨hu, hw⟩ := hBB _ _ _ _ (h.symm.trans ((congrArg (sq (.inl a))
      (Prod.ext hz rfl : z = (cond x 1 0, z.2))).trans (hd z.2)))
    exact ⟨x, (E (a, x)).2, hz, by rw [hA, hu], congrArg Prod.fst hw⟩
  have hmeet : ∀ k l z w, sq k z = sq l w → (k = l ∧ z = w) ∨ ∃ x x' : Bool,
      z.1 = cond x 1 0 ∧ π₀ (k, x) = (l, x') ∧ w.1 = cond x' 1 0 := by
    rintro (a | u) (a' | u') z w h
    · obtain ⟨hi, hw⟩ := slab_apply_eq K.slabsInBody.isEmbedding K.slabsInBody.disjoint h
      obtain ⟨i, c⟩ := a
      obtain ⟨i', c'⟩ := a'
      obtain rfl : i = i' := hi
      obtain ⟨hz, ht⟩ := Prod.mk.inj hw
      obtain ⟨hc, hs⟩ := Prod.mk.inj ((F.chart i).injective hz)
      obtain rfl : c = c' := cond_injective hc
      exact .inl ⟨rfl, Prod.ext (slabLevel_injective ht) hs⟩
    · exact .inr (hAB a u' z w h)
    · obtain ⟨x, x', h1, h2, h3⟩ := hAB a' u w z h.symm
      exact .inr ⟨x', x, h3, by rw [← h2, hπ₀], h1⟩
    · obtain ⟨rfl, rfl⟩ := hBB u u' z w h
      exact .inl ⟨rfl, rfl⟩
  -- those in the piece
  have : T2Space K.surface :=
    (K.isEmbedding_band.comp (isEmbedding_prodMkLeft (faceLevel b))).t2Space
  have : LocallyPathConnectedSpace K.surface := K.isSurface.locallyPathConnectedSpace
  let side : K.surface → W := fun y => K.band (y, faceLevel b)
  have hside : IsEmbedding side := K.isEmbedding_band.comp (isEmbedding_prodMkLeft _)
  let Γ : Set W := side '' connectedComponent g
  have hclop : ∀ y ∈ K.bandSides,
      y ∈ Γ ∨
        y ∈ side '' (connectedComponent g)ᶜ ∪ (fun y => K.band (y, faceLevel !b)) '' univ := by
    rintro _ ⟨⟨y, t⟩, ht, rfl⟩
    obtain ⟨c, rfl⟩ := exists_eq_faceLevel ht
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    · rcases em (y ∈ connectedComponent g) with hy | hy
      exacts [.inl ⟨y, hy, rfl⟩, .inr (.inl ⟨y, hy, rfl⟩)]
    · exact .inr (.inr ⟨y, mem_univ _, rfl⟩)
  have hdisj : Disjoint Γ
      (side '' (connectedComponent g)ᶜ ∪ (fun y => K.band (y, faceLevel !b)) '' univ) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ (⟨y', hy', h⟩ | ⟨y', -, h⟩)
    · exact hy' (hside.injective h ▸ hy)
    · have := faceLevel_injective (congrArg Prod.snd (K.isEmbedding_band.injective h))
      simp at this
  have hsub : ∀ k z, sq k z ∈ Γ → range (sq k) ⊆ Γ := fun k z hz => by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_range (sq k).continuous) Γ
      (side '' (connectedComponent g)ᶜ ∪ (fun y => K.band (y, faceLevel !b)) '' univ)
      (isClosed_connectedComponent.isCompact.image hside.continuous).isClosed
      ((isOpen_connectedComponent.isClosed_compl.isCompact.image hside.continuous).union
        (isCompact_univ.image (K.isEmbedding_band.continuous.comp
          (continuous_id.prodMk continuous_const)))).isClosed
      (range_subset_iff.2 fun z => hclop _ (hdark k z))
      (by rw [disjoint_iff_inter_eq_empty.1 hdisj, inter_empty])).resolve_right fun h => ?_
    exact disjoint_left.1 hdisj hz (h (mem_range_self z))
  have hpres : ∀ q : (A ⊕ B) × Bool, range (sq q.1) ⊆ Γ → range (sq (π₀ q).1) ⊆ Γ := fun q hq => by
    obtain ⟨d, hd⟩ := hglue q
    exact hsub _ _ (hd 0 ▸ hq (mem_range_self _))
  let ι := {k : A ⊕ B // range (sq k) ⊆ Γ}
  let π : Equiv.Perm (ι × Bool) :=
    { toFun := fun q => (⟨_, hpres (q.1.1, q.2) q.1.2⟩, (π₀ (q.1.1, q.2)).2)
      invFun := fun q => (⟨_, hpres (q.1.1, q.2) q.1.2⟩, (π₀ (q.1.1, q.2)).2)
      left_inv := fun q => Prod.ext (Subtype.ext (Prod.ext_iff.1 (hπ₀ (q.1.1, q.2))).1)
        (Prod.ext_iff.1 (hπ₀ (q.1.1, q.2))).2
      right_inv := fun q => Prod.ext (Subtype.ext (Prod.ext_iff.1 (hπ₀ (q.1.1, q.2))).1)
        (Prod.ext_iff.1 (hπ₀ (q.1.1, q.2))).2 }
  let X := ↥(connectedComponent g)
  have : ConnectedSpace X := Subtype.connectedSpace isConnected_connectedComponent
  let η : X → W := fun y => side y
  have hη : IsEmbedding η := hside.comp IsEmbedding.subtypeVal
  have hlift : ∀ (k : ι) z, ∃ y : X, η y = sq k.1 z := fun k z => by
    obtain ⟨y, hy, he⟩ := k.2 (mem_range_self z)
    exact ⟨⟨y, hy⟩, he⟩
  choose ψ hψ using hlift
  let ψC : ι → C(I × I, X) := fun k => ⟨ψ k, hη.isInducing.continuous_iff.2
    ((sq k.1).continuous.congr fun z => (hψ k z).symm)⟩
  have hsqinj : ∀ k, Injective (sq k) := by
    rintro (a | u) z w h
    · obtain ⟨-, hw⟩ := slab_apply_eq K.slabsInBody.isEmbedding K.slabsInBody.disjoint h
      obtain ⟨hz, ht⟩ := Prod.mk.inj hw
      exact Prod.ext (slabLevel_injective ht)
        (Prod.ext_iff.1 ((F.chart a.1).injective hz)).2
    · exact (P u.1).injective_square u.2 h
  have hcover : ∀ y : X, ∃ (k : ι) (z : I × I), ψC k z = y := by
    intro y
    have hy : η y ∈ K.bandSides := ⟨(_, faceLevel b), abs_faceLevel b, rfl⟩
    obtain ⟨k, z, hz⟩ : ∃ k z, sq k z = η y := by
      by_cases hs : ∃ i, η y ∈ range (K.slab i)
      · obtain ⟨i, ⟨w, t⟩, hw⟩ := hs
        have hd := (F.mem_bandSides_iff i ((F.chart i).symm w) t).1
          (by rw [Homeomorph.apply_symm_apply, hw]; exact hy)
        let x : I := ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
        have hx : slabLevel x = t := Subtype.ext (show 2 * (((t : ℝ) + 1) / 2) - 1 = t by ring)
        obtain ⟨c, hc⟩ : ∃ c : Bool, ((F.chart i).symm w).1 = cond c 1 0 := by
          rcases hd with h | h
          exacts [⟨false, h⟩, ⟨true, h⟩]
        refine ⟨.inl (i, c), (x, ((F.chart i).symm w).2), ?_⟩
        show K.slab i (F.chart i (cond c 1 0, _), slabLevel x) = _
        rw [hx, ← hc, Prod.mk.eta, Homeomorph.apply_symm_apply, hw]
      · push Not at hs
        have hball : η y ∈ K.balls := ⟨bandSides_subset_body hy, fun h => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact hs i (image_subset_range _ _ hi)⟩
        obtain ⟨j, z, hz⟩ := (prod _ ⟨_, hball, rfl⟩).exists_square _
          (mem_connectedComponentIn hball) hy hs
        exact ⟨.inr ⟨⟨_, _, hball, rfl⟩, j⟩, z, hz⟩
    refine ⟨⟨k, hsub k z (hz ▸ ⟨y, y.2, rfl⟩)⟩, z, hη.injective ?_⟩
    exact (hψ _ z).trans hz
  have hglue' : ∀ q : ι × Bool, ∃ d : Bool, ∀ s, ψC q.1 (cond q.2 1 0, s) =
      ψC (π q).1 (cond (π q).2 1 0, cond d (σ s) s) := fun q => by
    obtain ⟨d, hd⟩ := hglue (q.1.1, q.2)
    exact ⟨d, fun s => hη.injective (((hψ q.1 (cond q.2 1 0, s)).trans (hd s)).trans
      (hψ (π q).1 (cond (π q).2 1 0, cond d (σ s) s)).symm)⟩
  have hmeet' : ∀ k l z w, ψC k z = ψC l w → (k = l ∧ z = w) ∨ ∃ x x' : Bool,
      z.1 = cond x 1 0 ∧ π (k, x) = (l, x') ∧ w.1 = cond x' 1 0 := fun k l z w h => by
    rcases hmeet k.1 l.1 z w ((hψ k z).symm.trans ((congrArg η h).trans (hψ l w))) with
      ⟨h1, h2⟩ | ⟨x, x', h1, h2, h3⟩
    · exact .inl ⟨Subtype.ext h1, h2⟩
    · exact .inr ⟨x, x', h1, Prod.ext (Subtype.ext (Prod.ext_iff.1 h2).1)
        (Prod.ext_iff.1 h2).2, h3⟩
  rcases exists_cylinder_or_twistedStrip ψC
      (fun k z w h => hsqinj k.1 ((hψ k z).symm.trans ((congrArg η h).trans (hψ k w)))) hcover π
      (fun q => π.left_inv q) (fun q h => hne (q.1.1, q.2)
        (Prod.ext (congrArg Subtype.val (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2))
      hglue' hmeet' with ⟨Φ, hΦ⟩ | ⟨T, -, hT, hTiff, -⟩
  · have hfib : ∀ θ, ∃ (k : ι) (x : I) (d : Bool), ∀ s,
        side (Φ (θ, s)) = sq k.1 (x, cond d (σ s) s) := by
      intro θ
      obtain ⟨k, ⟨x, s₀⟩, hk⟩ := hcover (Φ (θ, 0))
      obtain ⟨θ', d, hd⟩ := hΦ k x
      obtain rfl : θ' = θ := congrArg Prod.fst (Φ.injective ((hd s₀).symm.trans hk))
      refine ⟨k, x, d, fun s => ?_⟩
      rw [← hψ k]
      refine congrArg η ?_
      show _ = ψC k _
      rw [hd]
      rw [cond_symm_cond]
    refine ⟨Φ, fun q => ?_, fun θ => ?_⟩
    · obtain ⟨k, x, d, hk⟩ := hfib q.1
      have hmem : side (Φ q) ∈ K.outer ↔ (Φ q : K.surface) ∈ manifoldBoundary 2 K.surface := by
        rw [← K.band_mem_boundary_iff (_, faceLevel b)]
        exact and_iff_left (bandSides_subset_body ⟨_, abs_faceLevel b, rfl⟩)
      rw [← hmem, hk q.2, hlight]
      cases d <;> simp [or_comm]
    · obtain ⟨⟨k, hkΓ⟩, x, d, hk⟩ := hfib θ
      rcases k with ⟨i, c⟩ | ⟨⟨C, hC⟩, j⟩
      · exact .inr ⟨i, c, d, slabLevel x, hk⟩
      · exact .inl ⟨C, hC, j, x, d, hk⟩
  · refine absurd hor (not_isOrientable_of_twisted hW
      ⟨fun q => (T q : K.surface), continuous_subtype_val.comp T.continuous⟩ (fun x => ?_)
      fun x s => congrArg Subtype.val ((hTiff _ _).2 ⟨-1, by simp, ?_⟩))
    · obtain ⟨U, hU, hUe⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hT x
      exact ⟨U, hU, fun u hu v hv h => congrArg Subtype.val
        (hUe.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) (Subtype.ext h))⟩
    · simp

end Canon.Carving
