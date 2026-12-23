/-
Chains of steps off a tube between the sides of turned two-handle triples.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.AnchorOrbit
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Composites
import Canon.Lemmas.FurtherTheory.FloerNaturality.Turning.PointSide
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.OrbitCores
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeFunction
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TubeStep

/-!
# Chains of steps off a tube

The surfaces of two turned two-handle triples over one tube are joined by bends and isotopies off
the tube. First the germs at the basepoint are made equal. Then two births make the orbit of the
basepoint lead from a minimum to a maximum near it. Thin cores along this orbit and the tube form a
frame with both surfaces in it.

## Main results

* `RefinedNotions.eqvGen_isTubeStep`: the chain.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open Canon HandleCalculus HeegaardFloer FloerAnalysis GaugeAnalysis.KnotExterior
  FurtherTheory.FloerNaturality FurtherProofs.ContactClass FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {f f' g e : X.carrier → ℝ} {Y Y' Z : X.carrier → E3} {S A B : Set X.carrier}

/-- An ordered function that vanishes in the basepoint has a side. -/
theorem exists_basedSide_of_isOrdered (hf : IsOrdered f Y) (hw : f X.basepoint = 0) :
    ∃ U : BasedSide X, U.carrier = {x | f x < 0} := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hf.splitting.pseudoGradient.contMDiff_field
  exact ⟨⟨{x | f x < 0}, ⟨f, hf.morse, Y, f, hf.splitting, rfl⟩,
    mem_closure_of_cut hf.splitting.cut hφ hw.le, fun h => (interior_subset h).ne hw⟩, rfl⟩

/-- An ordered function that vanishes in the basepoint is not critical there. -/
theorem not_isCriticalPoint_of_isOrdered {w : X.carrier} (hf : IsOrdered f Y) (hw : f w = 0) :
    ¬IsCriticalPoint (𝓡 3) f w := fun hc =>
  hf.splitting.cut.ne_zero_of_field_eq_zero (hf.splitting.pseudoGradient.eq_zero w hc) hw

/-- A side of an ordered function that is positive on a set is below it. -/
theorem isBelow_of_isOrdered (hf : IsOrdered f Y) {U : BasedSide X} (hU : U.carrier = {x | f x < 0})
    (hfB : ∀ x ∈ B, f =ᶠ[𝓝 x] e) (he : ∀ x ∈ B, 0 < e x) : U.IsBelow e B :=
  ⟨f, hf.morse, hfB, ⟨Y, f, hf.splitting, hU.symm⟩, fun x hx _ hc => by
    rw [hU] at hc
    have h1 : f x ≤ 0 := closure_lt_subset_le hf.morse.1.continuous continuous_const hc
    rw [(hfB x hx).eq_of_nhds] at h1
    exact (he x hx).not_ge h1⟩

/-! ### Steps in a frame -/

/-- The sides in a frame whose upper half contains the tube are joined by steps off the tube. -/
theorem eqvGen_isTubeStep_of_isFrame (h : IsFrame g Z S A B X.basepoint) (hT : T.closedTube ⊆ B)
    (hg : ∀ x ∈ T.closedTube, g =ᶠ[𝓝 x] e) {U V : BasedSide X}
    (hU : IsSideOfGerm g A B X.basepoint U.carrier)
    (hV : IsSideOfGerm g A B X.basepoint V.carrier) : Relation.EqvGen (IsTubeStep e T) U V := by
  have hw : X.basepoint ∈ A ∪ B := .inl h.mem_low.1
  let F : Set X.carrier → BasedSide X := extend BasedSide.carrier id fun _ => U
  have hF : ∀ W : BasedSide X, F W.carrier = W := fun W =>
    Injective.extend_apply (fun _ _ h => BasedSide.ext h) _ _ W
  have hbel : ∀ W : BasedSide X, IsSideOfGerm g A B X.basepoint W.carrier →
      W.IsBelow e T.closedTube := fun W hW => hW.isBelow hT hg
  have hmove : ∀ {P Q}, IsSideOfGerm g A B X.basepoint P → IsFlowMovableOff 3 (A ∪ B) P Q →
      IsSideOfGerm g A B X.basepoint Q ∧ Relation.EqvGen (IsTubeStep e T) (F P) (F Q) :=
      fun {P Q} hP hPQ => by
    induction hPQ with
    | refl => exact ⟨hP, .refl _⟩
    | @tail Q R _ hQR ih =>
      obtain ⟨hQ, h1⟩ := ih
      obtain ⟨ψ, Y, hY, hψ, hYK, rfl⟩ := hQR
      have hfix : ∀ t, ∀ x, Y x = 0 → ψ t x = x := fun t x hx =>
        hψ.eq_self_of_field_eq_zero hY hx t
      have hR := hQ.image hw (hψ.timeDiffeo 1) fun x hx => (hYK x hx).mono fun y hy => hfix 1 y hy
      obtain ⟨V₁, rfl⟩ := hQ.exists_basedSide h
      obtain ⟨V₂, hV₂⟩ := hR.exists_basedSide h
      refine ⟨hR, h1.trans _ _ _ (.rel _ _ ?_)⟩
      rw [hF, show ψ 1 '' V₁.carrier = V₂.carrier from hV₂.symm, hF]
      refine ⟨hbel _ hQ, hbel _ (hV₂ ▸ hR), .inr ⟨closure {x | Y x ≠ 0}, hψ.timeDiffeo,
        isClosed_closure, disjoint_right.2 fun x hx hc => ?_, ⟨hψ.contMDiff, hψ.map_zero,
          fun t x hx => hfix t x (by_contra fun h0 => hx (subset_closure h0)), fun t x hx => ?_⟩,
        hV₂.symm⟩⟩
      · exact mem_closure_iff_frequently.1 hc ((hYK x (.inr (hT hx))).mono fun y hy h0 => h0 hy)
      · obtain rfl : x = X.basepoint := hx
        exact hfix t _ (hYK _ hw).self_of_nhds
  let N : Canon.ClosedOrientedManifold 3 :=
    { carrier := X.carrier, orientation := X.orientation.toOther }
  have hE : Relation.EqvGen (IsFrameStep g A B X.basepoint) U.carrier V.carrier :=
    IsFrame.eqvGen_isFrameStep (M := N) h hU hV
  have key : ∀ {P Q}, Relation.EqvGen (IsFrameStep g A B X.basepoint) P Q →
      Relation.EqvGen (IsTubeStep e T) (F P) (F Q) := fun {P Q} hPQ => by
    induction hPQ with
    | rel P Q hPQ =>
      obtain ⟨hP, hQ, hPQ⟩ := hPQ
      refine hPQ.elim (fun hPQ => (hmove hP hPQ).2) fun hPQ => .rel _ _ ?_
      obtain ⟨V₁, rfl⟩ := hP.exists_basedSide h
      obtain ⟨V₂, rfl⟩ := hQ.exists_basedSide h
      obtain ⟨ψ, hψ, hd⟩ := isBendOff_iff.1 hPQ
      rw [hF, hF]
      exact ⟨hbel _ hP, hbel _ hQ, .inl ⟨ψ, hψ, hd.mono_right (insert_subset hw fun x hx =>
        .inr (hT hx))⟩⟩
    | refl P => exact .refl _
    | symm P Q _ ih => exact ih.symm
    | trans P Q R _ _ ih ih' => exact ih.trans _ _ _ ih'
  simpa only [hF] using key hE

/-! ### A frame with the tube -/

/-- A high core and the closed tube, whose edge the function crosses as the level function does, are
together a high core. -/
theorem isHighCore_union_closedTube (hB : IsHighCore g Y S B X.basepoint) (hg : IsOrdered g Y)
    (hgw : g X.basepoint = 0) (hgT : ∀ x ∈ T.closedTube, 0 < g x)
    (hge : ∀ x, levelFn T x = 0 → g =ᶠ[𝓝 x] fun y => 1 - levelFn T y) :
    IsHighCore g Y (S ∪ {x | levelFn T x = 0}) (B ∪ T.closedTube) X.basepoint := by
  have hk := contMDiff_levelFn T
  have hT : T.closedTube = {x | levelFn T x ≤ 0} := ext fun x => mem_closedTube_iff_levelFn x
  have hd : ∀ x, levelFn T x = 0 → differential (𝓡 3) 𝓘(ℝ, ℝ) g x =
      differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -levelFn T y) x ∧ (IsCriticalPoint (𝓡 3) g x ↔ _) ∧ _ :=
    fun x hx => isCritical_congr_const_add (c := 1) hk.neg
      ((hge x hx).mono fun y hy => hy.trans (sub_eq_add_neg _ _))
  have hpos : ∀ x, levelFn T x = 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x (Y x) := fun x hx =>
    hg.splitting.pseudoGradient.pos x fun hc => by
      obtain ⟨v, hv⟩ := surjective_mfderiv_levelFn T hx (1 : ℝ)
      have h1 := (isCriticalPoint_neg_iff.1 ((hd x hx).2.1.1 hc)).2
      rw [h1] at hv
      exact zero_ne_one (α := ℝ) hv
  exact
  { isClosed_seam := hB.isClosed_seam.union (isClosed_eq hk.continuous continuous_const)
    isClosed := hT ▸ hB.isClosed.union (isClosed_le hk.continuous continuous_const)
    seam_subset := union_subset_union hB.seam_subset fun x hx =>
      (mem_closedTube_iff_levelFn x).2 (show levelFn T x = 0 from hx).le
    mem_seam := .inl hB.mem_seam
    pos := fun x hx => hx.elim (hB.pos x) (hpos x)
    lt := fun x hx hxw => hx.elim (fun hx => hB.lt x hx hxw) fun hx => hgw ▸ hgT x hx
    flow_mem := fun {Z φ} hφ hZ hZY x hx t ht => hx.imp
      (fun hx => hB.flow_mem hφ hZ (fun x hx => hZY x (.inl hx)) x hx t ht) fun hx => by
        have hcut : IsFlowCut Z fun y => -levelFn T y := ⟨hk.neg, fun x hx => by
          have hx0 : levelFn T x = 0 := neg_eq_zero.1 hx
          rw [(hZY x (.inr hx0)).eq_of_nhds, ← (hd x hx0).1]
          exact hpos x hx0⟩
        rw [hT] at hx ⊢
        rcases ht.eq_or_lt with rfl | hlt
        · rwa [hφ.map_zero]
        · exact (neg_pos.1 (hcut.pos_of_lt hφ (by rw [hφ.map_zero]; exact neg_nonneg.2 hx) hlt)).le
    nondegenerate := fun p _ => hg.morse.2 p
    high := fun p hp hc => hp.elim (fun hp => hB.high p hp hc) fun hp hl =>
      ((hg.splitting.neg_iff p hc).2 hl).asymm (hgT p hp) }

/-- An ordered function with the germ of a low and a high core has its side between them. -/
theorem isSideOfGerm_of_isOrdered {S' : Set X.carrier} (hf : IsOrdered f Y)
    (hfg : ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) (hA : IsLowCore g Z S A X.basepoint)
    (hB : IsHighCore g Z S' B X.basepoint) (hgw : g X.basepoint = 0) :
    IsSideOfGerm g A B X.basepoint {x | f x < 0} := by
  have hfw : f X.basepoint = 0 := (hfg _ (.inl hA.mem)).eq_of_nhds.trans hgw
  refine ⟨f, hf.morse, hfg, ⟨Y, f, hf.splitting, rfl⟩, fun x hx hxw => ?_, fun x hx hxw hc => ?_,
    .of_forall fun x => by rw [hfw]; rfl⟩
  · have h1 := hA.lt x hx hxw
    rwa [hgw, ← (hfg x (.inl hx)).eq_of_nhds] at h1
  · have h1 := hB.lt x hx hxw
    rw [hgw, ← (hfg x (.inr hx)).eq_of_nhds] at h1
    exact h1.not_ge (closure_lt_subset_le hf.morse.1.continuous continuous_const hc)

/-! ### The chain -/

/-- The sides of two ordered functions with one germ about the tube that agree near the basepoint
are joined by steps off the tube. -/
theorem eqvGen_isTubeStep_of_isOrdered (hf : IsOrdered f Y) (hf' : IsOrdered f' Y')
    (hw : f X.basepoint = 0) (hff' : f' =ᶠ[𝓝 X.basepoint] f) (hwT : X.basepoint ∉ T.closedTube)
    (hfT : ∀ x ∈ T.closedTube, f =ᶠ[𝓝 x] e) (hfT' : ∀ x ∈ T.closedTube, f' =ᶠ[𝓝 x] e)
    (he : ∀ x ∈ T.closedTube, 0 < e x)
    (hee : ∀ x, levelFn T x = 0 → e =ᶠ[𝓝 x] fun y => 1 - levelFn T y) {U V : BasedSide X}
    (hU : U.carrier = {x | f x < 0}) (hV : V.carrier = {x | f' x < 0}) :
    Relation.EqvGen (IsTubeStep e T) U V := by
  obtain ⟨χ₀, hχ₀, hwχ₀, hχw, hχf⟩ := exists_centred_chart hf.morse.1 fun h =>
    not_isCriticalPoint_of_isOrdered hf hw ⟨hf.morse.1.mdifferentiableAt (by simp), h⟩
  obtain ⟨N, hN, hNo, hwN⟩ := eventually_nhds_iff.1 hff'
  have hO : IsOpen (N ∩ T.closedTubeᶜ) := hNo.inter T.isClosed_closedTube.isOpen_compl
  set χ := χ₀.restr (N ∩ T.closedTubeᶜ)
  have hs : χ.source = χ₀.source ∩ (N ∩ T.closedTubeᶜ) := χ₀.restr_source' _ hO
  obtain ⟨g, Z, φ, m, m', C, hg, -, hφ, hgf, hC, hCχ, hgC, hgw, hm, hm', hbot, htop, hmχ, hmχ',
    horb⟩ := hf.exists_orbit (restr_mem_maximalAtlas _ hχ₀ hO) (hs ▸ ⟨hwχ₀, hwN, hwT⟩) hχw
      fun x hx => by
        rw [hs] at hx
        exact ((hχf x hx.1).trans (by rw [hw, sub_zero])).symm
  have hp := hg.splitting.pseudoGradient
  have hgwc := not_isCriticalPoint_of_isOrdered hg hgw
  -- the second function with the same change
  set g' : X.carrier → ℝ := fun x => f' x + (g x - f x)
  have hin : ∀ x ∈ χ.source, g' =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [χ.open_source.mem_nhds hx] with y hy
    rw [hs] at hy
    simp [g', hN y hy.2.1]
  have hout : ∀ x ∉ C, g' =ᶠ[𝓝 x] f' ∧ g =ᶠ[𝓝 x] f := fun x hx => by
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ C := hC.isOpen_compl.mem_nhds hx
    exact ⟨h1.mono fun y hy => by simp [g', hgC y hy], h1.mono fun y hy => hgC y hy⟩
  have hcrit : ∀ p, IsCriticalPoint (𝓡 3) g' p → IsNondegenerateCriticalPoint (𝓡 3) g' p ∧
      g' p ≠ 0 ∧ (g' p < 0 ↔ IsLowCritical g' p) := fun p hp => by
    obtain ⟨u, V, hu, h⟩ : ∃ u V, IsOrdered u V ∧ g' =ᶠ[𝓝 p] u := by
      by_cases hpC : p ∈ C
      · exact ⟨g, Z, hg, hin p (hCχ hpC)⟩
      · exact ⟨f', Y', hf', (hout p hpC).1⟩
    have h1 := (isCriticalPoint_iff_of_eventuallyEq h).1 hp
    rw [h.eq_of_nhds, isLowCritical_iff_of_eventuallyEq h]
    exact ⟨(hu.morse.2 p h1).congr_of_eventuallyEq h,
      fun h0 => not_isCriticalPoint_of_isOrdered hu h0 h1, hu.splitting.neg_iff p h1⟩
  have hg' : IsMorseFunction (𝓡 3) g' :=
    ⟨hf'.morse.1.add (hg.morse.1.sub hf.morse.1), fun p hp => (hcrit p hp).1⟩
  obtain ⟨Z', hZ'⟩ := hg'.exists_isPseudoGradient
  have hlev : {x | g' x < 0} = V.carrier := by
    rw [hV]
    ext x
    by_cases hx : x ∈ C
    · have h1 := hCχ hx
      rw [hs] at h1
      rw [mem_ofPred_eq, (hin x (hCχ hx)).eq_of_nhds, hgf, mem_ofPred_eq, hN x h1.2.1]
    · rw [mem_ofPred_eq, (hout x hx).1.eq_of_nhds]
      rfl
  -- the frame
  obtain ⟨S, A, hA, hAχ⟩ := exists_isLowCore hg.morse hp hφ hm hgwc hbot χ.open_source hmχ
    fun t _ => horb t
  obtain ⟨S', B, hB, hBχ⟩ := exists_isHighCore hg.morse hp hφ hm' hgwc htop χ.open_source hmχ'
    fun t _ => horb t
  have hTC : ∀ x ∈ T.closedTube, x ∉ C := fun x hx hxC => by
    have h1 := hCχ hxC
    rw [hs] at h1
    exact h1.2.2 hx
  have hgT : ∀ x ∈ T.closedTube, g =ᶠ[𝓝 x] e := fun x hx =>
    (hout x (hTC x hx)).2.trans (hfT x hx)
  have hB' := isHighCore_union_closedTube hB hg hgw (fun x hx => (hgT x hx).eq_of_nhds ▸ he x hx)
    fun x hx => (hgT x ((mem_closedTube_iff_levelFn x).2 hx.le)).trans (hee x hx)
  refine eqvGen_isTubeStep_of_isFrame (hA.isFrame hB' hp.contMDiff_field) subset_union_right hgT
    ?_ ?_
  · rw [hU, ← show {x | g x < 0} = {x | f x < 0} from ext hgf]
    exact isSideOfGerm_of_isOrdered hg (fun _ _ => .rfl) hA hB' hgw
  · rw [← hlev]
    refine isSideOfGerm_of_isOrdered (isOrdered_of_forall hg' hZ' fun p hp => (hcrit p hp).2).1
      (fun x hx => ?_) hA hB' hgw
    rcases hx with hx | hx | hx
    · exact hin x (hAχ hx)
    · exact hin x (hBχ hx)
    · exact ((hout x (hTC x hx)).1.trans (hfT' x hx)).trans (hgT x hx).symm

/-- An isotopy near the basepoint gives the function of a side the germ of another one there. -/
theorem exists_isTubeStep_of_isOrdered (hf : IsOrdered f Y) (hf' : IsOrdered f' Y')
    (hw : f X.basepoint = 0) (hw' : f' X.basepoint = 0) (hwT : X.basepoint ∉ T.closedTube)
    (hfT' : ∀ x ∈ T.closedTube, f' =ᶠ[𝓝 x] e) (he : ∀ x ∈ T.closedTube, 0 < e x) {V : BasedSide X}
    (hV : V.carrier = {x | f' x < 0}) :
    ∃ (f₁ : X.carrier → ℝ) (Y₁ : X.carrier → E3) (V₁ : BasedSide X), IsOrdered f₁ Y₁ ∧
      f₁ =ᶠ[𝓝 X.basepoint] f ∧ (∀ x ∈ T.closedTube, f₁ =ᶠ[𝓝 x] e) ∧ V₁.carrier = {x | f₁ x < 0} ∧
      IsTubeStep e T V₁ V := by
  obtain ⟨B, L, hLT, hL, hB, hBf⟩ := exists_isIsotopyOn_turning (P := ∅) hf'.morse.1
    (fun h => not_isCriticalPoint_of_isOrdered hf' hw' ⟨hf'.morse.1.mdifferentiableAt (by simp), h⟩)
    hf.morse.1
    (fun h => not_isCriticalPoint_of_isOrdered hf hw ⟨hf.morse.1.mdifferentiableAt (by simp), h⟩)
    (by simp) (T.isClosed_closedTube.isOpen_compl.mem_nhds hwT)
  rw [insert_empty_eq] at hB
  have h₁ : IsOrdered (f' ∘ B 1) _ := hf'.pushField (B 1).symm
  have hT : ∀ x ∈ T.closedTube, f' ∘ B 1 =ᶠ[𝓝 x] e := fun x hx => by
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hLT h hx, hfT' x hx] with y h1 h2
    rw [comp_apply, hB.eq_of_notMem 1 y h1, h2]
  obtain ⟨V₁, hV₁⟩ := exists_basedSide_of_isOrdered h₁ (by
    rw [comp_apply, hB.eq_of_mem 1 _ rfl, hw'])
  refine ⟨_, _, V₁, h₁, ?_, hT, hV₁, isBelow_of_isOrdered h₁ hV₁ hT he,
    isBelow_of_isOrdered hf' hV hfT' he, .inr ⟨L, B, hL.isClosed,
      disjoint_left.2 fun x hx => hLT hx, hB, ?_⟩⟩
  · filter_upwards [hBf] with x hx
    rwa [hw, hw', sub_zero, sub_zero] at hx
  · rw [hV₁, hV]
    exact image_preimage_eq {x | f' x < 0} (B 1).surjective

variable {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath} {X₁ : BasedThreeManifold}
  {W' : BasedCobordism X X₁} {c' : X.carrier × unitInterval → W'.bordism.carrier}
  {h' : W'.IsTwoHandle T c'} {D₁ : AnalyticDiagram (-X₁.orientation)} {J₁ : D₁.StructurePath}
  {D' : AnalyticDiagram (-X.orientation)} {J' : D'.StructurePath}

/-- **The chain of steps.** The surfaces of two turned two-handle triples over one tube are joined
by steps off the tube, for every function that rises to its edge as the level function does and is
negative in it with low critical points. -/
theorem eqvGen_isTubeStep (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (σ' : TurnedTwoHandleTriple h' D₁ J₁ D' J') {q : X.carrier → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hq0 : ∀ x, levelFn T x = 0 → q =ᶠ[𝓝 x] fun y => levelFn T y - 1)
    (hqT : ∀ x, levelFn T x ≤ 0 → q x < 0 ∧ (IsCriticalPoint (𝓡 3) q x →
      IsNondegenerateCriticalPoint (𝓡 3) q x ∧ IsLowCritical q x)) {U V : BasedSide X}
    (hU : U.carrier = D.upperBodyᶜ) (hV : V.carrier = D'.upperBodyᶜ) :
    Relation.EqvGen (IsTubeStep (fun x => -q x) T) U V := by
  obtain ⟨f, Y, hf, hfU, hfT⟩ := exists_isOrdered_of_turnedTwoHandleTriple σ hq hq0 hqT
  obtain ⟨f', Y', hf', hfV, hfT'⟩ := exists_isOrdered_of_turnedTwoHandleTriple σ' hq hq0 hqT
  have he : ∀ x ∈ T.closedTube, 0 < -q x := fun x hx =>
    neg_pos.2 (hqT x ((mem_closedTube_iff_levelFn x).1 hx)).1
  have hzero : ∀ {f : X.carrier → ℝ} {Y : X.carrier → E3} {W : BasedSide X}, IsOrdered f Y →
      W.carrier = {x | f x < 0} → f X.basepoint = 0 := fun {f Y W} hf hW =>
    frontier_lt_subset_eq hf.morse.1.continuous continuous_const (hW ▸ W.mem_frontier)
  have hw := hzero hf (hU.trans hfU.symm)
  have hwT : X.basepoint ∉ T.closedTube := fun h =>
    (he _ h).ne' ((hfT _ h).eq_of_nhds.symm.trans hw)
  obtain ⟨f₁, Y₁, V₁, hf₁, hff₁, hfT₁, hV₁, hstep⟩ := exists_isTubeStep_of_isOrdered hf hf' hw
    (hzero hf' (hV.trans hfV.symm)) hwT hfT' he (hV.trans hfV.symm)
  exact (eqvGen_isTubeStep_of_isOrdered hf hf₁ hw hff₁ hwT hfT hfT₁ he
    (fun x hx => (hq0 x hx).mono fun y hy => (congrArg (-·) hy).trans (neg_sub _ _))
    (hU.trans hfU.symm) hV₁).trans _ _ _ (.rel _ _ hstep)

end RefinedNotions

end
