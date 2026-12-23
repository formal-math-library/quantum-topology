/-
The tips of the tree of a Seifert piece belong to its exceptional fibres.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.SeifertStar
import Canon.Lemmas.Links3.Proofs.Seifert.OrbitClass
import Canon.Lemmas.Links3.Seifert.RegularPoints

/-!
# The tips of the tree of a Seifert piece

The tree of the vertical annuli of a Seifert piece has a star as quotient.  Its tips belong to the
exceptional fibres, and what fixes a tip are the powers of the exceptional fibre.

## Main definition

* `Published3.Links.SeifertStar.tube`: the fibred solid torus of a disc chart.

## Main results

* `Published3.Links.SeifertStar.exists_freeProduct_of_tips`
* `Published3.Links.SeifertStar.exists_core_generator`
* `Published3.Links.SeifertStar.mem_exceptional_iff`
-/

noncomputable section

namespace Published3.Links.SeifertStar

open Set Topology FundamentalGroup NormalSurfaces NormalSurfaces.SeifertBase MulAction Manifold3
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece)

section Tube

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- The solid torus of a disc chart is a fibred solid torus round the fibre over the centre. -/
def tube (D : DiscChart S) (hD : D.disc ⟨0, by simp⟩ ∈ interior (range D.disc)) :
    S.FibredTube where
  toFun := D.torus
  p := D.p
  α := D.q
  isClosedEmbedding := D.isClosedEmbedding_torus
  isCoprime := D.isCoprime
  α_pos := Nat.pos_of_ne_zero D.q_ne_zero
  comap_fibres := by
    ext a b
    rw [fibredSolidTorus_rel_iff]
    show S.fibres (D.torus a) (D.torus b) ↔ _
    rw [← S.fibreMk_eq_iff, D.fibreMk_torus, D.fibreMk_torus,
      D.isClosedEmbedding_disc.injective.eq_iff, Subtype.ext_iff]
    simp only [toDisc]
    rw [tubeProj_eq_iff D.isCoprime D.q_ne_zero]
    simp only [tubeAct, Prod.ext_iff, Subtype.ext_iff, solidTorusAct_fst, solidTorusAct_snd,
      zpow_natCast]
  mem_range_of_rel x y h hx := by
    rw [← D.preimage_range, mem_preimage] at hx ⊢
    rwa [← S.fibreMk_eq_iff.2 h]
  range_mem_nhdsSet := by
    rw [← D.preimage_range, mem_nhdsSet_iff_forall]
    rintro _ ⟨a, ha, rfl⟩
    refine S.continuous_fibreMk.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 ?_)
    rw [D.fibreMk_torus]
    convert hD
    exact (tubeProj_eq_zero_iff D.q_ne_zero).2 ha

/-- The core of the solid torus of a disc chart, inside the solid torus. -/
def innerCore (D : DiscChart S) : C(Circle, range D.torus) where
  toFun θ := ⟨D.torus (⟨0, by simp⟩, θ), mem_range_self _⟩
  continuous_toFun := (D.isClosedEmbedding_torus.continuous.comp (by fun_prop)).subtype_mk _

/-- The core lies over the centre. -/
theorem fibreMk_innerCore (D : DiscChart S) (θ : Circle) :
    S.fibreMk (innerCore D θ : M) = D.disc ⟨0, by simp⟩ :=
  (D.fibreMk_torus _).trans
    (congrArg D.disc (Subtype.ext ((tubeProj_eq_zero_iff D.q_ne_zero).2 rfl)))

/-- The core generates the group of the solid torus of a disc chart. -/
theorem zpowers_innerCore (D : DiscChart S) :
    Subgroup.zpowers (circleClass (innerCore D)) = ⊤ := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let f := D.isClosedEmbedding_torus.isEmbedding.toHomeomorph
  let e := f.symm.trans (Homeomorph.prodComm _ _)
  let T := homeoCircleProdEquiv e (innerCore D 1)
  have hT : T (circleClass (innerCore D)) = .ofAdd 1 := by
    refine ((representsLoop_circleClass _).homeoCircleProdEquiv_eq e).trans ?_
    refine (congrArg (fun c => Multiplicative.ofAdd (Circle.degree c)) ?_).trans
      (congrArg Multiplicative.ofAdd Circle.degree_id)
    ext θ
    show ((f.symm (f (⟨0, by simp⟩, θ))).2 : ℂ) = θ
    rw [f.symm_apply_apply]
  refine eq_top_iff.2 fun g _ => Subgroup.mem_zpowers_iff.2 ⟨(T g).toAdd, T.injective ?_⟩
  rw [map_zpow, hT, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- The loops over a half disc at a point of the core of a disc chart at its centre are powers of
the core. -/
theorem pi1Image_inner_le {r : ℕ} {j : HalfPlane → Quotient S.fibres} (hj : IsOpenEmbedding j)
    (hE : exceptional S = range (j ∘ cone (r := r))) {k : Fin r} (D : DiscChart S)
    (hD : j (cone k) ∈ interior (range D.disc))
    (hy : S.fibreMk (innerCore D 1 : M) = j (cone k))
    (hmem : S.fibreMk (innerCore D 1 : M) ∈ j '' inner k) :
    Canon.CharacterVariety.pi1Image (S.fibreMk ⁻¹' (j '' inner k)) ⟨innerCore D 1, hmem⟩
      (Path.refl _) ≤ Subgroup.zpowers (FundamentalGroup.map
        ⟨Subtype.val, continuous_subtype_val⟩ _ (circleClass (innerCore D))) := by
  rintro _ ⟨g, rfl⟩
  induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨l', hl'⟩ := exists_homotopic_loop_discChart hj hE hy D hD (innerCore D 1).2
    (l.map continuous_subtype_val) fun t => (l t).2
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
    (zpowers_innerCore D ▸ Subgroup.mem_top (fromPath (qmk l')))
  refine Subgroup.mem_zpowers_iff.2 ⟨n, ((map_zpow _ _ _).symm.trans (congrArg _ hn)).trans ?_⟩
  show _ = (fundamentalGroupMulEquivOfPath (Path.refl _)).symm _
  rw [MulEquiv.eq_symm_apply, fundamentalGroupMulEquivOfPath_refl]
  exact Quotient.sound hl'.symm

end Tube

variable {X : Type} [TopologicalSpace X] {S : SeifertFibration X}

section Star

variable {r : ℕ} {j : HalfPlane → Quotient S.fibres} (hj : IsOpenEmbedding j)
  {C : Canon.TwoSidedCut X}
  (hX : TorusUniqueness.IsToralPiece X)
  (hC : C.surface = S.fibreMk ⁻¹' range (fun a => j (bands r (a, 0))))
  {x : X} (hx : S.fibreMk x ∈ sheet j (none : Option (Fin r)))

/-- What fixes the middle of the star are the loops over the outer region. -/
theorem stabilizer_middle : stabilizer (FundamentalGroup X x)
      (Piece.of (W := C.surfaceᶜ) (notMem_surface_of_mem_sheet hj hC hx) (qmk (Path.refl x))) =
    Canon.CharacterVariety.pi1Image (S.fibreMk ⁻¹' sheet j (none : Option (Fin r))) ⟨x, hx⟩
      (Path.refl x) := by
  ext g
  rw [← pi1Image_compl_surface hj hC (Path.refl x) hx]
  exact Piece.smul_mk_eq_iff g _ _

include hX

/-- **The group of the piece modulo the fibre** is the free product of the free group over the outer
region and the cyclic groups of the tips of the star. -/
theorem exists_freeProduct_of_tips (hE : exceptional S = range (j ∘ cone (r := r)))
    (hcol : ∀ (s : C.surface) (t : ℝ), ∃ a, S.fibreMk (s : X) = j (bands r (a, 0)) ∧
      S.fibreMk (C.collar (s, t)) = j (bands r (a, t)))
    {h : FundamentalGroup X x} (hh : TorusFamily.IsOrbitClass S h)
    [(Subgroup.zpowers h).Normal] :
    ∃ u : Fin r → Piece x C.surfaceᶜ,
      (∀ k, ∃ (y : X) (hy : S.fibreMk y ∈ sheet j (some k)) (p : Path x y),
        u k = Piece.of (notMem_surface_of_mem_sheet hj hC hy) (qmk p)) ∧
      ∀ (z : Fin r → FundamentalGroup X x) (α : Fin r → ℕ), (∀ k, z k • u k = u k) →
        (∀ k (g : FundamentalGroup X x), g • u k = u k → g ∈ Subgroup.zpowers (z k)) →
        (∀ k (m : ℤ), z k ^ m ∈ Subgroup.zpowers h ↔ (α k : ℤ) ∣ m) →
        ∃ (n : ℕ) (free : FreeGroup (Fin n) →* FundamentalGroup X x ⧸ Subgroup.zpowers h),
          free.range = (Canon.CharacterVariety.pi1Image
            (S.fibreMk ⁻¹' sheet j (none : Option (Fin r))) ⟨x, hx⟩ (Path.refl x)).map
              (QuotientGroup.mk' (Subgroup.zpowers h)) ∧
          Subgroup.closure (range free ∪
            range fun k => QuotientGroup.mk' (Subgroup.zpowers h) (z k)) = ⊤ ∧
          ∀ (G : Type) [Group G] (f : FreeGroup (Fin n) →* G) (c : Fin r → G),
            (∀ k, c k ^ α k = 1) →
              ∃ φ : FundamentalGroup X x ⧸ Subgroup.zpowers h →* G, φ.comp free = f ∧
                ∀ k, φ (QuotientGroup.mk' (Subgroup.zpowers h) (z k)) = c k := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_nullhomotopic_of_isToralPiece hX
  let o : Piece x C.surfaceᶜ :=
    Piece.of (notMem_surface_of_mem_sheet hj hC hx) (qmk (Path.refl x))
  obtain ⟨e₀, hplus, hminus, htrans⟩ := exists_star hj hcol hX hC hx hE
  let u : Fin r → Piece x C.surfaceᶜ := fun k => C.minus (e₀ k)
  choose yu hu_sheet pu hu_of using id hminus
  have ho : ∀ (g : FundamentalGroup X x) k, g • u k ≠ o := fun g k hg => by
    simp only [u, hu_of, Piece.smul_of] at hg
    exact Option.some_ne_none k (eq_sheet_of_piece_eq hj hC hg (hu_sheet k) hx)
  have hu : ∀ (g : FundamentalGroup X x) k k', g • u k = u k' → k = k' := fun g k k' hg => by
    simp only [u, hu_of, Piece.smul_of] at hg
    exact Option.some_inj.1 (eq_sheet_of_piece_eq hj hC hg (hu_sheet k) (hu_sheet k'))
  have hedge : ∀ ⦃v w⦄, (C.graph x).Adj v w → ∃ (g : FundamentalGroup X x) (k : Fin r),
      g • o = v ∧ g • u k = w ∨ g • o = w ∧ g • u k = v := fun v w hvw => by
    rcases (C.graph_adj_iff hloc).1 hvw with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ <;>
      obtain ⟨g, k, rfl⟩ := htrans e <;>
      rw [C.minus_smul] at h1 <;> rw [C.plus_smul, hplus] at h2
    exacts [⟨g, k, .inr ⟨h2, h1⟩⟩, ⟨g, k, .inl ⟨h2, h1⟩⟩]
  have hstar : ∀ k, (C.graph x).Adj o (u k) := fun k => by
    have := (C.adj_ends hloc (e₀ k)).symm
    rwa [hplus] at this
  -- the fibre fixes the tree and is all that fixes an edge
  have hfix : ∀ v : Piece x C.surfaceᶜ, h • v = v := fun v =>
    smul_piece_eq_of_isOrbitClass (fun y z hyz hy hz => (hy : y ∉ C.surface) (by
      rw [hC, mem_preimage] at hz ⊢
      rwa [S.fibreMk_eq_iff.2 hyz])) hh v
  have hedgeN : ∀ k (g : FundamentalGroup X x), g • o = o → g • u k = u k →
      g ∈ Subgroup.zpowers h := fun k g hgo hgu => by
    have he : g • e₀ k = e₀ k := C.ends_injective hloc (by rw [C.minus_smul]; exact hgu)
      (by rw [C.plus_smul, hplus]; exact hgo)
    obtain ⟨s, hs, q, hq⟩ := (e₀ k).exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    rw [← hq] at he
    obtain ⟨c, hc⟩ := TorusUniqueness.exists_representsLoop_of_mem_pi1Image
      ((Piece.smul_mk_eq_iff g hs γ).1 he)
    obtain ⟨H, h0, hH, _, h1⟩ := exists_homotopy_const_of_mem_middle hj hE
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, X)).comp c)
      fun t => hC.subset (c t).2
    exact exists_mem_zpowers_of_null _ H h0 hH h1 hc hh
  -- over the outer region
  obtain ⟨_, ρ, hρker, hρorb⟩ := TorusUniqueness.exists_freeQuotient hX S x
  have hρ : ∀ g : FundamentalGroup X x, g • o = o → ρ g = 1 → g ∈ Subgroup.zpowers h :=
    fun g hgo hg => by
    obtain ⟨c, hc⟩ := TorusUniqueness.exists_representsLoop_of_mem_pi1Image
      ((stabilizer_middle hj hC hx).le hgo)
    obtain ⟨H, h0, hH, _, h1⟩ := exists_homotopy_const_of_mem_outer hj hE
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, X)).comp c) (fun t => (c t).2)
      ((hc.map (⟨S.fibreMk, S.continuous_fibreMk⟩ :
        C(X, Quotient S.fibres))).eq_one_iff_nullhomotopic.1 (hρker g hg))
    exact exists_mem_zpowers_of_null _ H h0 hH h1 hc hh
  refine ⟨u, hminus, fun z α hzu hzgen hα => ?_⟩
  obtain ⟨n, free, -, hfree, h1, h2⟩ := TreeAction.exists_freeProduct_of_star
    (C.isTree_graph (x₀ := x) hloc) (fun g _ _ hvw => C.preservesAdj g hvw) hedge hstar ho hu
    (fun g hg => (Subgroup.zpowers_le.2 (show h ∈ stabilizer _ o from hfix o)) hg) hedgeN z
    hzu hzgen α hα ρ (fun g hg => by
      obtain ⟨m, rfl⟩ := hg
      show ρ (h ^ m) = 1
      rw [map_zpow, hρorb h hh, one_zpow]) hρ (fg_fundamentalGroup_of_isToralPiece hX x)
  exact ⟨n, free, hfree.trans (by rw [stabilizer_middle hj hC hx]), h1, h2⟩

include hC

/-- The group of a tip of the star is generated by the exceptional fibre. -/
theorem exists_core_generator (hE : exceptional S = range (j ∘ cone (r := r))) {k : Fin r}
    {h : FundamentalGroup X x} (hh : TorusFamily.IsOrbitClass S h) {D : DiscChart S}
    (hD : D.disc ⟨0, by simp⟩ ∈ interior (range D.disc)) (hk : D.disc ⟨0, by simp⟩ = j (cone k))
    {y₀ : X} (hy₀ : S.fibreMk y₀ ∈ sheet j (some k)) (p : Path x y₀) {v : Piece x C.surfaceᶜ}
    (hv : v = Piece.of (notMem_surface_of_mem_sheet hj hC hy₀) (qmk p)) :
    ∃ z : FundamentalGroup X x, RepresentsLoop z (Seifert.coreLoop (tube D hD)) ∧ z • v = v ∧
      (∀ g : FundamentalGroup X x, g • v = v → g ∈ Subgroup.zpowers z) ∧
      ∀ m : ℤ, z ^ m ∈ Subgroup.zpowers h ↔ (D.q : ℤ) ∣ m := by
  have := hX.connectedSpace
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have hy : ∀ θ, S.fibreMk (innerCore D θ : X) = j (cone k) := fun θ =>
    (fibreMk_innerCore D θ).trans hk
  have hyk : ∀ θ, S.fibreMk (innerCore D θ : X) ∈ sheet j (some k) := fun θ =>
    ⟨cone k, show radius k (cone k) < 3 / 8 by rw [radius_cone]; norm_num, (hy θ).symm⟩
  obtain ⟨ν, hν⟩ := (isPathConnected_preimage_sheet hj hX _ hy₀).joinedIn y₀ hy₀ _ (hyk 1)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective ((qmk p).trans (qmk ν))
  have hue : v = Piece.of (notMem_surface_of_mem_sheet hj hC (hyk 1)) (qmk γ) := by
    rw [hv, hγ]
    exact (Piece.of_trans _ _ _ ν fun t => notMem_surface_of_mem_sheet hj hC (k := some k)
      (hν t : S.fibreMk (ν t) ∈ sheet j (some k))).symm
  set c := Seifert.coreLoop (tube D hD)
  set z := (fundamentalGroupMulEquivOfPath γ).symm (circleClass c)
  have hz : RepresentsLoop z c := ⟨γ, MulEquiv.apply_symm_apply _ _⟩
  refine ⟨z, hz, ?_, fun g hg => ?_, fun m => ?_⟩
  · rw [hue, Piece.smul_mk_eq_iff]
    let c' : C(Circle, ↥C.surfaceᶜ) := ⟨fun θ => ⟨c θ, notMem_surface_of_mem_sheet hj hC (hyk θ)⟩,
      c.continuous.subtype_mk _⟩
    exact ⟨circleClass c', rfl⟩
  · rw [hue, Piece.smul_mk_eq_iff, pi1Image_compl_surface hj hC γ (hyk 1)] at hg
    obtain ⟨a, rfl⟩ := hg
    obtain ⟨m, hm⟩ := pi1Image_inner_le hj hE D (hk ▸ hD) (hy 1) (hyk 1) ⟨a, rfl⟩
    exact ⟨m, (map_zpow (fundamentalGroupMulEquivOfPath γ).symm _ m).symm.trans (congrArg _
      (hm.trans ((MulEquiv.symm_apply_eq _).2 (fundamentalGroupMulEquivOfPath_refl _).symm)))⟩
  · have hα := OrbitClass.isOrbitClass_pow hz
    have hinf := TorusUniqueness.not_isOfFinOrder_of_isOrbitClass hX hα
    have hpow : Subgroup.zpowers h = Subgroup.zpowers (z ^ D.q) := by
      rcases TorusUniqueness.eq_or_inv_of_isOrbitClass hh hα with e | e
      · exact congrArg _ e.symm
      · exact (Subgroup.zpowers_inv).symm.trans (congrArg _ e.symm)
    rw [hpow]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, injective_zpow_iff_not_isOfFinOrder.2 (fun hf => hinf hf.pow) ?_⟩
      show z ^ m = z ^ ((D.q : ℤ) * i)
      rw [zpow_mul, zpow_natCast]
      exact hi.symm
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [zpow_mul, zpow_natCast]⟩

end Star

/-- The fibres of the product fibration of the solid torus are the circles over the points of the
disc. -/
private theorem fibredSolidTorus_zero_one_iff (a c : Metric.closedBall (0 : ℂ) 1 × Circle) :
    fibredSolidTorus 0 1 a c ↔ a.1 = c.1 := by
  rw [fibredSolidTorus_rel_iff]
  simp only [Prod.ext_iff, Subtype.ext_iff, solidTorusAct_fst, solidTorusAct_snd, zpow_zero,
    zpow_one, Circle.coe_one, one_mul]
  constructor
  · rintro ⟨θ, h, -⟩
    first
      | exact h
      | exact h.symm
  · intro h
    first
      | exact ⟨c.2 * a.2⁻¹, h, by simp⟩
      | exact ⟨c.2 * a.2⁻¹, h.symm, by simp⟩
      | exact ⟨a.2 * c.2⁻¹, h, by simp⟩
      | exact ⟨a.2 * c.2⁻¹, h.symm, by simp⟩

/-- Round a regular point the fibration is a trivial circle bundle. -/
private theorem notMem_exceptional_of_mem_regularPoints {b : Quotient S.fibres}
    (hb : b ∈ Seifert.regularPoints S) : b ∉ exceptional S := by
  obtain ⟨N, e, hN, hsat, hrel⟩ := hb
  let g : Metric.closedBall (0 : ℂ) 1 × Circle → X := fun a => (e.symm a : X)
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hgN : ∀ a, g a ∈ N := fun a => (e.symm a).2
  have hsurj : ∀ x ∈ N, ∃ a, g a = x := fun x hx =>
    ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩
  have hfib : ∀ a c : Metric.closedBall (0 : ℂ) 1 × Circle,
      S.fibreMk (g a) = S.fibreMk (g c) ↔ a.1 = c.1 := fun a c => by
    have h := Setoid.ext_iff.1 hrel (e.symm a) (e.symm c)
    change S.fibres (g a) (g c) ↔ fibredSolidTorus 0 1 (e (e.symm a)) (e (e.symm c)) at h
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    exact S.fibreMk_eq_iff.trans (h.trans (fibredSolidTorus_zero_one_iff a c))
  let q : Metric.closedBall (0 : ℂ) 1 → Quotient S.fibres := fun z => S.fibreMk (g (z, 1))
  have hq : ∀ a, S.fibreMk (g a) = q a.1 := fun a => (hfib a (a.1, 1)).2 rfl
  have hqinj : Function.Injective q := fun z z' h => (hfib (z, 1) (z', 1)).1 h
  -- the discs whose circles lie in the interior
  let D : Set (Metric.closedBall (0 : ℂ) 1) := {z | ∀ w : Circle, g (z, w) ∈ interior N}
  have hD : IsOpen D := by
    have hc : IsClosed ((fun c : Circle × Metric.closedBall (0 : ℂ) 1 => g (c.2, c.1)) ⁻¹'
        (interior N)ᶜ) :=
      isOpen_interior.isClosed_compl.preimage (hg.continuous.comp continuous_swap)
    have hDe : D = (Prod.snd '' ((fun c : Circle × Metric.closedBall (0 : ℂ) 1 =>
        g (c.2, c.1)) ⁻¹' (interior N)ᶜ))ᶜ := by
      ext z
      constructor
      · rintro hz ⟨c, hc, rfl⟩
        exact hc (hz c.1)
      · intro hz w
        by_contra hw
        exact hz ⟨(w, z), hw, rfl⟩
    rw [hDe]
    exact (isClosedMap_snd_of_compactSpace _ hc).isOpen_compl
  have hpre : ∀ (O : Set (Metric.closedBall (0 : ℂ) 1)) (x : X), S.fibreMk x ∈ q '' O →
      ∃ a : Metric.closedBall (0 : ℂ) 1 × Circle, a.1 ∈ O ∧ g a = x := by
    rintro O x ⟨z, hz, h⟩
    obtain ⟨a, rfl⟩ := hsurj x (hsat _ _ (S.fibreMk_eq_iff.1 h) (hgN _))
    have hza : z = a.1 := hqinj (h.trans (hq a))
    exact ⟨a, hza ▸ hz, rfl⟩
  have hopen : ∀ O : Set (Metric.closedBall (0 : ℂ) 1), O ⊆ D → IsOpen O →
      IsOpen (q '' O) := by
    intro O hOD hO
    obtain ⟨t, ht, hto⟩ := hg.isInducing.isOpen_iff.1 (hO.preimage continuous_fst)
    have heq : S.fibreMk ⁻¹' (q '' O) = t ∩ interior N := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := hpre O x hx
        exact ⟨(Set.ext_iff.1 hto a).2 ha, hOD ha a.2⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨a, rfl⟩ := hsurj x (interior_subset h2)
        exact ⟨a.1, (Set.ext_iff.1 hto a).1 h1, (hq a).symm⟩
    have h : IsOpen (S.fibreMk ⁻¹' (q '' O)) := heq ▸ ht.inter isOpen_interior
    first
      | exact isOpen_coinduced.2 h
      | exact isQuotientMap_quot_mk.isOpen_preimage.1 h
  have hU : IsOpen (q '' D) := hopen D subset_rfl hD
  have hbU : b ∈ q '' D := by
    obtain ⟨y, rfl⟩ : ∃ y, S.fibreMk y = b := Quotient.exists_rep b
    have hint : ∀ x, S.fibreMk x = S.fibreMk y → x ∈ interior N := fun x hx =>
      mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hN x hx)
    obtain ⟨a, rfl⟩ := hsurj y (interior_subset (hint y rfl))
    exact ⟨a.1, fun w => hint _ ((hfib (a.1, w) a).2 rfl), (hq a).symm⟩
  -- the inverse maps
  have : Nonempty (Metric.closedBall (0 : ℂ) 1) := ⟨⟨0, by simp⟩⟩
  let gi : X → Metric.closedBall (0 : ℂ) 1 × Circle := Function.invFun g
  have hgi : ∀ a, gi (g a) = a := Function.leftInverse_invFun hg.injective
  have hgi2 : ∀ a, (gi (g a)).2 = a.2 := fun a => by rw [hgi a]
  let qi : Quotient S.fibres → Metric.closedBall (0 : ℂ) 1 := Function.invFun q
  have hqi : ∀ z, qi (q z) = z := Function.leftInverse_invFun hqinj
  have hgic : ContinuousOn gi N :=
    continuousOn_iff_continuous_restrict.2 (e.continuous.congr fun x => by
      obtain ⟨a, rfl⟩ := e.symm.surjective x
      exact (e.apply_symm_apply a).trans (hgi a).symm)
  have hqic : ContinuousOn qi (q '' D) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    intro O hO
    rw [hqi] at hO
    obtain ⟨O', hO', hopen', hzO'⟩ := mem_nhds_iff.1 hO
    refine Filter.mem_map.2 (Filter.mem_of_superset
      ((hopen (O' ∩ D) inter_subset_right (hopen'.inter hD)).mem_nhds ⟨z, ⟨hzO', hz⟩, rfl⟩) ?_)
    rintro _ ⟨z', hz', rfl⟩
    show qi (q z') ∈ O
    rw [hqi]
    exact hO' hz'.1
  have hsub : S.fibreMk ⁻¹' (q '' D) ⊆ N := fun x hx => by
    obtain ⟨a, -, rfl⟩ := hpre D x hx
    exact hgN a
  have hp : ∀ c ∈ q '' D, ∀ w : Circle, S.fibreMk (g (qi c, w)) = c := by
    rintro _ ⟨z, -, rfl⟩ w
    exact (hq _).trans (congrArg q (hqi z))
  have hl : ∀ x, S.fibreMk x ∈ q '' D → g (qi (S.fibreMk x), (gi x).2) = x := fun x hx => by
    obtain ⟨a, -, rfl⟩ := hpre D x hx
    exact congrArg g (Prod.ext ((congrArg qi (hq a)).trans (hqi a.1)) (hgi2 a))
  have hto : ContinuousOn (fun x => (S.fibreMk x, (gi x).2)) (S.fibreMk ⁻¹' (q '' D)) :=
    S.continuous_fibreMk.continuousOn.prodMk
      (continuous_snd.comp_continuousOn (hgic.mono hsub))
  have hinv : ContinuousOn (fun y : Quotient S.fibres × Circle => g (qi y.1, y.2))
      ((q '' D) ×ˢ univ) :=
    hg.continuous.comp_continuousOn
      ((hqic.comp continuous_fst.continuousOn fun y hy => hy.1).prodMk
        continuous_snd.continuousOn)
  intro h
  exact h
    { toFun := fun x => (S.fibreMk x, (gi x).2)
      invFun := fun y => g (qi y.1, y.2)
      source := S.fibreMk ⁻¹' (q '' D)
      target := (q '' D) ×ˢ univ
      map_source' := fun x hx => ⟨hx, trivial⟩
      map_target' := fun y hy => by
        show S.fibreMk (g (qi y.1, y.2)) ∈ q '' D
        rw [hp y.1 hy.1 y.2]
        exact hy.1
      left_inv' := fun x hx => hl x hx
      right_inv' := fun y hy => Prod.ext (hp y.1 hy.1 y.2) (hgi2 (qi y.1, y.2))
      open_source := hU.preimage S.continuous_fibreMk
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := hto
      continuousOn_invFun := hinv
      baseSet := q '' D
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl } hbU

/-- **The exceptional fibres** of a piece are the cores of the fibred solid tori of higher
multiplicity. -/
theorem mem_exceptional_iff (hX : TorusUniqueness.IsToralPiece X) (V : S.FibredTube) :
    S.fibreMk V.centre ∈ exceptional S ↔ 2 ≤ V.α := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have hpos := V.α_pos
  constructor
  · intro h
    by_contra hV
    have hV : V.α = 1 := by omega
    -- a solid torus of multiplicity one is a product
    have hreg : S.fibreMk V.centre ∈ Seifert.regularPoints S := by
      have hcore : S.fibreMk ⁻¹' {S.fibreMk V.centre} ⊆ V.core := fun y hy => by
        rw [V.core_eq_fibre_centre]
        exact S.fibres.symm (S.fibreMk_eq_iff.1 hy)
      let e := V.isClosedEmbedding.isEmbedding.toHomeomorph
      refine ⟨range V.toFun, e.symm.trans (solidTorusTwist (-V.p)),
        nhdsSet_mono hcore V.range_mem_nhdsSet, V.mem_range_of_rel, Setoid.ext fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      have h := comap_solidTorusTwist V.p 1 (-V.p)
      rw [mul_one, add_neg_cancel] at h
      have h1 := V.comap_fibres
      rw [hV, Nat.cast_one, ← h] at h1
      change S.fibres (V.toFun a) (V.toFun b) ↔ fibredSolidTorus 0 1
        (solidTorusTwist (-V.p) (e.symm (e a))) (solidTorusTwist (-V.p) (e.symm (e b)))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact Setoid.ext_iff.1 h1 a b
    exact notMem_exceptional_of_mem_regularPoints hreg h
  · intro hV
    by_contra he
    -- otherwise the core would be an orbit class, and so is its power with exponent `α`
    let c := Seifert.coreLoop V
    let z := mapOfEq c rfl (Circle.positiveGenerator 1)
    have h1 : TorusFamily.IsOrbitClass S z := isOrbitClass_of_notMem_exceptional (g := c)
      (fun θ η h => congrArg (·.2) (V.isClosedEmbedding.injective h)) rfl (by
        rintro _ ⟨θ, rfl⟩
        exact V.core_eq_fibre_centre.subset ⟨_, rfl, rfl⟩) he
    have hc : RepresentsLoop (Circle.positiveGenerator 1) (ContinuousMap.id Circle) :=
      (Circle.representsLoop_iff _ _).2 (by
        rw [Circle.fundamentalGroupEquiv_positiveGenerator, Circle.degree_id])
    have h2 : TorusFamily.IsOrbitClass S (z ^ V.α) :=
      OrbitClass.isOrbitClass_pow (hc.map_of_eq c rfl)
    have hinj := injective_zpow_iff_not_isOfFinOrder.2
      (TorusUniqueness.not_isOfFinOrder_of_isOrbitClass hX h1)
    rcases TorusUniqueness.eq_or_inv_of_isOrbitClass h1 h2 with e | e
    · have : (V.α : ℤ) = 1 := hinj (by simpa using e)
      omega
    · have : (V.α : ℤ) = -1 := hinj (by simpa using e)
      omega

end Published3.Links.SeifertStar

end
