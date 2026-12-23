import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapConnected
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapSeparating
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.CircleFundamentalGroup
import Canon.Other.Proofs.Lemmas.Topology.CircleParity
import Canon.Other.Proofs.Lemmas.Topology.Plane.PhasePair

/-!
# Cutting a closed surface along a circle that does not separate

Cutting a closed connected surface along a circle that leaves it connected divides the number of
homomorphisms to `ℤ/2` by at least four: one factor two is the value on a loop that crosses the
circle, the other the parity of the winding around the two new points of the capped surface.
-/

noncomputable section

open Set Function Topology Filter
open scoped unitInterval Real

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : C(Circle × ℝ, X)}
  {he : IsOpenEmbedding e} {j : C(Collar.rest e, Y)} {p q : Y}

/-- A sign as an element of `ℤ/2`. -/
private def signBit : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by decide

/-- Two nontrivial homomorphisms from the fundamental group of the circle to `ℤ/2` agree. -/
private theorem eq_of_circle_hom {y₀ : Circle}
    {θ θ' : FundamentalGroup Circle y₀ →* Multiplicative (ZMod 2)} (hθ : θ ≠ 1) (hθ' : θ' ≠ 1) :
    θ = θ' := by
  have := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int.map
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y₀ 1)).trans
  have hext : ∀ φ φ' : FundamentalGroup Circle y₀ →* Multiplicative (ZMod 2),
      φ (e.symm (Multiplicative.ofAdd 1)) = φ' (e.symm (Multiplicative.ofAdd 1)) → φ = φ' :=
    fun φ φ' h => (MonoidHom.cancel_right e.symm.surjective).1
      (show φ.comp e.symm.toMonoidHom = φ'.comp e.symm.toMonoidHom from MonoidHom.ext_mint h)
  have key : ∀ φ : FundamentalGroup Circle y₀ →* Multiplicative (ZMod 2), φ ≠ 1 →
      φ (e.symm (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1 := fun φ hφ =>
    ((by decide : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1)
      (φ (e.symm (Multiplicative.ofAdd 1)))).resolve_left fun h => hφ (hext φ 1 h)
  exact hext _ _ ((key θ hθ).trans (key θ' hθ').symm)

/-- Conjugating twice is conjugating by the composed path. -/
private theorem mk_conj {Z : Type*} [TopologicalSpace Z] {a b c : Z} (W : Path a b) (A : Path b c)
    (L : Path c c) :
    (Path.Homotopic.Quotient.mk W).trans
        ((Path.Homotopic.Quotient.mk ((A.trans L).trans A.symm)).trans
          (Path.Homotopic.Quotient.mk W.symm)) =
      Path.Homotopic.Quotient.mk (((W.trans A).trans L).trans (W.trans A).symm) := by
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

namespace IsCutAndCap

variable (h : IsCutAndCap he j p q)
include h

/-- Near a new point only the points of one side are reached, if the other side runs into the
other new point. -/
theorem exists_nhds_side [CompactSpace X] [T2Space X] [T2Space Y] {a b : Y} (hab : a ≠ b)
    (ha : a ∈ ({p, q} : Set Y)) {A B : Set ℝ} (hAB : ∀ s : ℝ, s ≠ 0 → s ∈ A ∨ s ∈ B)
    (hB : ∀ V ∈ 𝓝 b, ∃ ε > (0 : ℝ), ∀ (u : Circle) (s : ℝ) (hs : s ≠ 0), s ∈ B → |s| < ε →
      j ⟨e (u, s), Collar.apply_mem_rest he u hs⟩ ∈ V) :
    ∃ U ∈ 𝓝 a, ∀ x : Collar.rest e, j x ∈ U → (x : X) ∈ e '' (univ ×ˢ A) := by
  obtain ⟨Va, Vb, hVa, hVb, haV, hbV, hd⟩ := t2_separation hab
  obtain ⟨ε, hε, hεb⟩ := hB Vb (hVb.mem_nhds hbV)
  set O : Set X := e '' (univ ×ˢ Ioo (-ε) ε)
  have hO : IsOpen O := he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  set C : Set (Collar.rest e) := Subtype.val ⁻¹' Oᶜ
  have hC : IsCompact C := by
    refine (IsEmbedding.subtypeVal.isCompact_iff).2 ?_
    have hsub : Oᶜ ⊆ Collar.rest e := by
      rintro _ hx ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩
      obtain rfl : s = 0 := hs
      exact hx ⟨(z, 0), ⟨mem_univ _, neg_lt_zero.2 hε, hε⟩, rfl⟩
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    exact hO.isClosed_compl.isCompact
  have haC : a ∉ j '' C := fun ⟨x, _, hx⟩ => by
    have := mem_range_self (f := j) x
    rw [h.range_eq, hx] at this
    exact this ha
  refine ⟨Va ∩ (j '' C)ᶜ, inter_mem (hVa.mem_nhds haV)
    ((hC.image j.continuous).isClosed.isOpen_compl.mem_nhds haC), fun x hx => ?_⟩
  by_contra hside
  by_cases hxC : x ∈ C
  · exact hx.2 ⟨x, hxC, rfl⟩
  obtain ⟨⟨u, s⟩, ⟨-, hs⟩, hus⟩ := not_not.1 hxC
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact x.2 (hus ▸ ⟨(u, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
  rcases hAB s hs0 with hsA | hsB
  · exact hside ⟨(u, s), ⟨mem_univ _, hsA⟩, hus⟩
  · refine disjoint_left.1 hd hx.1 ?_
    have := hεb u s hs0 hsB (abs_lt.2 hs)
    rwa [show (⟨e (u, s), Collar.apply_mem_rest he u hs0⟩ : Collar.rest e) = x from
      Subtype.ext hus] at this

/-- Near the first new point only the points of the positive side are reached. -/
theorem exists_nhds_side_left [CompactSpace X] [T2Space X] [T2Space Y] :
    ∃ U ∈ 𝓝 p, ∀ x : Collar.rest e, j x ∈ U → (x : X) ∈ e '' (univ ×ˢ Ioi (0 : ℝ)) :=
  h.exists_nhds_side h.ne (by simp) (fun _ hs => (lt_or_gt_of_ne hs).symm) fun V hV => by
    obtain ⟨ε, hε, hεV⟩ := h.exists_eps_right hV
    exact ⟨ε, hε, fun u s _ hs hsε => hεV u s hs (neg_lt.2 ((neg_le_abs s).trans_lt hsε))⟩

/-- Near the second new point only the points of the negative side are reached. -/
theorem exists_nhds_side_right [CompactSpace X] [T2Space X] [T2Space Y] :
    ∃ U ∈ 𝓝 q, ∀ x : Collar.rest e, j x ∈ U → (x : X) ∈ e '' (univ ×ˢ Iio (0 : ℝ)) :=
  h.exists_nhds_side h.ne.symm (by simp) (fun _ hs => lt_or_gt_of_ne hs) fun V hV => by
    obtain ⟨ε, hε, hεV⟩ := h.exists_eps_left hV
    exact ⟨ε, hε, fun u s _ hs hsε => hεV u s hs ((le_abs_self s).trans_lt hsε)⟩

omit h in
/-- A map to the circle that has odd parity on a loop in a side of the collar has odd parity on a
level of that side, seen from any point by any path. -/
theorem exists_level_parity {J : Set ℝ} (hJ : (0 : ℝ) ∉ J) (hJc : Convex ℝ J)
    (g : C(Collar.rest e, Circle)) {s₀ : ℝ} (hs₀ : s₀ ∈ J) (y₀ : Circle) {z : Collar.rest e}
    (w : Path z (Collar.level he (s := s₀) (fun h => hJ (h ▸ hs₀)) y₀)) {x : Collar.rest e}
    (l : Path x x) (hl : ∀ t, (l t : X) ∈ e '' (univ ×ˢ J))
    (hodd : ∀ t : I, g (l t) = Circle.exp (2 * π * t)) :
    ∃ c : Path y₀ y₀, Circle.parity (g z) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((w.trans ((c.map (Collar.level he (s := s₀) fun h => hJ (h ▸ hs₀)).continuous).trans
        w.symm)).map g.continuous))) = -1 := by
  have := hJc.contractibleSpace ⟨s₀, hs₀⟩
  let side : C(Circle × J, Collar.rest e) := Collar.side he hJ
  have hside : IsEmbedding side :=
    IsEmbedding.of_comp side.continuous continuous_subtype_val
      (he.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
  have hmem : ∀ t, l t ∈ range side := fun t => by
    obtain ⟨⟨u, s⟩, ⟨-, hs⟩, hus⟩ := hl t
    exact ⟨(u, ⟨s, hs⟩), Subtype.ext hus⟩
  choose lift hlift using hmem
  have hsrc : lift 1 = lift 0 := hside.injective (by rw [hlift, hlift, l.source, l.target])
  let l' : Path (lift 0) (lift 0) :=
    { toFun := lift
      continuous_toFun := hside.continuous_iff.2 (by
        simpa only [comp_def, hlift] using l.continuous)
      source' := rfl
      target' := hsrc }
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let π' : Path (y₀, (⟨s₀, hs₀⟩ : J)) (lift 0) := PathConnectedSpace.somePath _ _
  let L := (π'.trans l').trans π'.symm
  let v : Path (g z) (g (side (lift 0))) :=
    (w.map g.continuous).trans (π'.map (g.comp side).continuous)
  have hL : Circle.parity _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((v.trans (l'.map (g.comp side).continuous)).trans v.symm))) = -1 := by
    refine Circle.parity_conj_of_antipodal _ _ fun s t hst => ?_
    show g (side (lift t)) = -g (side (lift s))
    rw [hlift, hlift, hodd, hodd, hst, show 2 * π * ((s : ℝ) + 1 / 2) = 2 * π * s + π by ring,
      Circle.exp_add]
    exact Circle.ext (by simp)
  refine ⟨L.map continuous_fst, ?_⟩
  have hproj : Path.Homotopic.Quotient.mk L = Path.Homotopic.Quotient.mk
      ((L.map continuous_fst).prod (Path.refl (⟨s₀, hs₀⟩ : J))) := by
    refine Collar.prodClass_ext ?_
    rw [← Path.Homotopic.prod_lift, Path.Homotopic.projLeft_prod]
    rfl
  have hc : Path.Homotopic.Quotient.mk (((L.map continuous_fst).map
      (Collar.level he (s := s₀) fun h => hJ (h ▸ hs₀)).continuous).map g.continuous) =
      Path.Homotopic.Quotient.mk (L.map (g.comp side).continuous) :=
    Eq.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))
      (congrArg (fun γ => γ.map (g.comp side)) hproj.symm)
  rw [← hL]
  refine congrArg (fun γ => Circle.parity _ (FundamentalGroup.fromPath γ)) ?_
  simp only [Path.map_trans]
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hc,
    show L.map (g.comp side).continuous = ((π'.map (g.comp side).continuous).trans
      (l'.map (g.comp side).continuous)).trans (π'.map (g.comp side).continuous).symm by
      simp only [L, Path.map_trans, Path.map_symm],
    Path.map_symm]
  exact mk_conj (w.map g.continuous) (π'.map (g.comp side).continuous)
    (l'.map (g.comp side).continuous)

/-- On a closed surface cut without separating it some homomorphism from the group of the rest to
`ℤ/2` agrees on the two sides of the wall and does not kill them. -/
theorem exists_hom_odd [CompactSpace X] [PathConnectedSpace Y]
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hb : manifoldBoundary 2 Y = ∅) (y₀ : Circle)
    (β : Path (Collar.level he (neg_ne_zero.2 one_ne_zero) y₀ : Collar.rest e)
      (Collar.level he one_ne_zero y₀)) :
    ∃ ψ : FundamentalGroup (Collar.rest e) (Collar.level he one_ne_zero y₀) →*
        Multiplicative (ZMod 2),
      (∀ c, ψ (Collar.pushPlus he y₀ c) = ψ (Collar.pushMinus he y₀ β c)) ∧
        ∃ c, ψ (Collar.pushPlus he y₀ c) ≠ 1 := by
  have := hX.t2Space
  have := hY.t2Space
  have hp := (isPathConnected_compl_finite_and_surjective hY (P := {p}) (toFinite _)
    (by rintro _ rfl; exact h.mem_interior_left)).1.isConnected.isPreconnected
  choose ch hch using (fun y => (manifoldBoundary_eq_empty_iff.1 hb).symm ▸ mem_univ y :
    ∀ y : Y, y ∈ manifoldInterior 2 Y)
  let toℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph
  let : ChartedSpace ℂ Y :=
    { atlas := range fun y => (ch y).trans toℂ
      chartAt := fun y => (ch y).trans toℂ
      mem_chart_source := fun y => ⟨hch y, by simp [toℂ]⟩
      chart_mem_atlas := fun y => mem_range_self y }
  obtain ⟨g₀, hg₀⟩ := exists_circleMap_winding_pair h.ne hp
  let jR : Collar.rest e ≃ₜ ({p, q}ᶜ : Set Y) :=
    h.isOpenEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.range_eq)
  let g : C(Collar.rest e, Circle) := g₀.comp (jR : C(_, _))
  let P := Collar.level he one_ne_zero y₀
  let ψ : FundamentalGroup (Collar.rest e) P →* Multiplicative (ZMod 2) :=
    signBit.comp ((Circle.parity (g P)).comp (FundamentalGroup.map g P))
  have hloop : ∀ (a : Y), a ∈ ({p, q} : Set Y) → ∀ J : Set ℝ,
      (∃ U ∈ 𝓝 a, ∀ x : Collar.rest e, j x ∈ U → (x : X) ∈ e '' (univ ×ˢ J)) →
      ∃ (x : Collar.rest e) (l : Path x x), (∀ t, (l t : X) ∈ e '' (univ ×ˢ J)) ∧
        ∀ t : I, g (l t) = Circle.exp (2 * π * t) := by
    rintro a ha J ⟨U, hU, hUJ⟩
    obtain ⟨y, l, hlU, hl⟩ := hg₀ a ha U hU
    refine ⟨jR.symm y, l.map jR.symm.continuous, fun t => hUJ _ ?_, fun t => ?_⟩
    · show (jR (jR.symm (l t)) : Y) ∈ U
      rw [jR.apply_symm_apply]
      exact hlU t
    · show g₀ (jR (jR.symm (l t))) = _
      rw [jR.apply_symm_apply, hl]
  have hbit : signBit (-1) ≠ 1 := by decide
  let θp : FundamentalGroup Circle y₀ →* Multiplicative (ZMod 2) :=
    ψ.comp (FundamentalGroup.map (Collar.level he one_ne_zero) y₀)
  let θm : FundamentalGroup Circle y₀ →* Multiplicative (ZMod 2) :=
    ψ.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath β).toMonoidHom.comp
      (FundamentalGroup.map (Collar.level he (neg_ne_zero.2 one_ne_zero)) y₀))
  obtain ⟨x, l, hlJ, hl⟩ := hloop p (by simp) (Ioi 0) h.exists_nhds_side_left
  obtain ⟨c, hc⟩ := exists_level_parity (he := he) (J := Ioi (0 : ℝ)) (by simp) (convex_Ioi 0)
    g (mem_Ioi.2 one_pos) y₀ (Path.refl P) l hlJ hl
  have hψc : ψ (Collar.pushPlus he y₀ c) ≠ 1 := by
    refine fun h1 => hbit (Eq.trans ?_ h1)
    rw [← hc]
    refine congrArg (fun γ => signBit (Circle.parity _ (FundamentalGroup.fromPath γ))) ?_
    rw [Path.map_trans, Path.map_trans,
      show (Path.refl P).symm.map g.continuous = Path.refl (g P) from Path.ext rfl,
      show (Path.refl P).map g.continuous = Path.refl (g P) from Path.ext rfl,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl]
    rfl
  have hθp : θp ≠ 1 := fun h1 =>
    hψc (DFunLike.congr_fun h1 (FundamentalGroup.fromPath (.mk c)))
  have hθm : θm ≠ 1 := fun h1 => by
    obtain ⟨x, l, hlJ, hl⟩ := hloop q (by simp) (Iio 0) h.exists_nhds_side_right
    obtain ⟨c, hc⟩ := exists_level_parity (he := he) (J := Iio (0 : ℝ)) (by simp) (convex_Iio 0)
      g (mem_Iio.2 neg_one_lt_zero) y₀ β.symm l hlJ hl
    refine hbit (Eq.trans ?_ (DFunLike.congr_fun h1 (FundamentalGroup.fromPath (.mk c))))
    rw [← hc]
    simp only [Path.symm_symm]
    rfl
  exact ⟨ψ, fun c => DFunLike.congr_fun (eq_of_circle_hom hθp hθm)
    (FundamentalGroup.fromPath (.mk c)), c, hψc⟩

/-- If cutting a closed surface leaves it connected, four times as many homomorphisms to `ℤ/2`
live on the old surface. -/
theorem four_mul_homTwoCard_le [CompactSpace X] [PathConnectedSpace X] [PathConnectedSpace Y]
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hb : manifoldBoundary 2 Y = ∅) : 4 * homTwoCard Y ≤ homTwoCard X := by
  have := hX.t2Space
  have := hX.locallyPathConnectedSpace
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have := hY.t2Space
  obtain ⟨hpc, hsurj⟩ := isPathConnected_compl_finite_and_surjective hY
    (P := {p, q}) (toFinite _)
    (by rintro _ (rfl | rfl); exacts [h.mem_interior_left, h.mem_interior_right])
  let jR : Collar.rest e ≃ₜ ({p, q}ᶜ : Set Y) :=
    h.isOpenEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.range_eq)
  have hR : IsPathConnected (Collar.rest e) := by
    rw [isPathConnected_iff_pathConnectedSpace] at hpc ⊢
    exact jR.symm.surjective.pathConnectedSpace jR.symm.continuous
  have := isPathConnected_iff_pathConnectedSpace.1 hR
  obtain ⟨y₀⟩ : Nonempty Circle := ⟨1⟩
  let P := Collar.level he one_ne_zero y₀
  let β : Path (Collar.level he (neg_ne_zero.2 one_ne_zero) y₀ : Collar.rest e) P :=
    PathConnectedSpace.somePath _ _
  have hjsurj : Surjective (FundamentalGroup.map j P) := by
    intro γ
    obtain ⟨δ, hδ⟩ := hsurj (jR P) γ
    obtain ⟨ε, hε⟩ := (bijective_fundamentalGroup_map_homeomorph jR P).2 δ
    refine ⟨ε, ?_⟩
    rw [← hδ, ← hε]
    exact fundamentalGroup_map_comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(({p, q}ᶜ : Set Y), Y)) (jR : C(_, _)) ε
  obtain ⟨ψ, hψ, c, hc⟩ := h.exists_hom_odd hX hY hb y₀ β
  have hex : ∀ φt : ((FundamentalGroup Y (j P) →* Multiplicative (ZMod 2)) ×
      Multiplicative (ZMod 2)) × Bool, ∃ ρ : FundamentalGroup X (e (y₀, 1)) →*
        Multiplicative (ZMod 2),
      (∀ a, ρ (Collar.inclHom he y₀ a) =
          (φt.1.1.comp (FundamentalGroup.map j P) * bif φt.2 then ψ else 1) a) ∧
        ρ (Collar.crossing he y₀ β) = φt.1.2 := fun φt =>
    Collar.exists_hom he y₀ β (isClosed_wall e) hR hX.exists_nhds_loops_null
      (φt.1.1.comp (FundamentalGroup.map j P) * bif φt.2 then ψ else 1) φt.1.2 fun d => by
        simp only [MonoidHom.mul_apply, MonoidHom.comp_apply]
        rw [h.map_pushPlus, h.map_pushMinus, map_one, one_mul, one_mul, mul_comm]
        cases φt.2
        · rfl
        · exact congrArg (· * φt.1.2) (hψ d)
  choose ρ hρ hρt using hex
  have hinj : Injective ρ := by
    intro a b hab
    have heq : ∀ γ, a.1.1 (FundamentalGroup.map j P γ) * (bif a.2 then ψ else 1) γ =
        b.1.1 (FundamentalGroup.map j P γ) * (bif b.2 then ψ else 1) γ := fun γ => by
      rw [← MonoidHom.comp_apply a.1.1, ← MonoidHom.comp_apply b.1.1, ← MonoidHom.mul_apply,
        ← MonoidHom.mul_apply, ← hρ a γ, hab, hρ b γ]
    have hε : a.2 = b.2 := by
      have := heq (Collar.pushPlus he y₀ c)
      rw [h.map_pushPlus, map_one, map_one, one_mul, one_mul] at this
      cases ha : a.2 <;> cases hb' : b.2 <;> rw [ha, hb'] at this <;>
        first | rfl | exact absurd this hc | exact absurd this.symm hc
    refine Prod.ext (Prod.ext ((MonoidHom.cancel_right hjsurj).1
      (MonoidHom.ext fun γ => ?_)) ?_) hε
    · have := heq γ
      rw [hε] at this
      exact mul_right_cancel this
    · rw [← hρt a, hab, hρt b]
  have := hX.finite_hom (e (y₀, 1))
  have hle := Nat.card_le_card_of_injective ρ hinj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 2)),
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_multiplicative, ZMod.card,
    Fintype.card_bool] at hle
  rw [homTwoCard_eq (j P), homTwoCard_eq (e (y₀, 1))]
  linarith

end IsCutAndCap

end Canon
