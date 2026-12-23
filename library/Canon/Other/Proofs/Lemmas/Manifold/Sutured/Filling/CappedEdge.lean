import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Bands

/-!
# The edge of a filling as the capped edge of the piece

The edge of a filling without the centres of the caps is the edge of the piece without the filled
sutures: outside the bands the diffeomorphism, and each half of a band goes radially onto the cap
on its side. Towards the centre of a cap converge exactly the points that converge to its filled
suture on its side, so two fillings of pieces on one edge compare.

## Main definitions

* `Canon.Sutured.IsCappedEdge`

## Main results

* `Canon.Sutured.IsFilling.exists_isCappedEdge`
* `Canon.Sutured.IsCappedEdge.exists_nhds_centre`, `Canon.Sutured.IsCappedEdge.exists_nhds_point`
* `Canon.Sutured.IsCappedEdge.exists_homeomorph_compl_finite`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- `ψ` carries the edge of `P` off the filled sutures onto the edge of `Q` without the centres
`p`, keeping signs and equal to `ι` on the sutures; near a centre come the points near its filled
suture on its side. -/
structure IsCappedEdge (ι : N → M) (P : Piece N) (Q : Piece M) (ψ : N → M)
    (p : P.filledCircles × Bool → M) : Prop where
  continuousOn : ContinuousOn ψ (P.edge \ P.filled)
  injOn : InjOn ψ (P.edge \ P.filled)
  eq_of_suture : ∀ y ∈ P.sutures \ P.filled, ψ y = ι y
  sign : ∀ y ∈ P.edge \ P.filled,
    (0 < P.sign y ↔ 0 < Q.sign (ψ y)) ∧ (P.sign y = 0 ↔ Q.sign (ψ y) = 0)
  injective : Injective p
  centre_mem : ∀ q, p q ∈ Q.edge
  sign_centre : ∀ q, (0 < Q.sign (p q) ↔ q.2 = true) ∧ Q.sign (p q) ≠ 0
  image_eq : ψ '' (P.edge \ P.filled) = Q.edge \ range p
  tendsto : ∀ q U, IsOpen U → p q ∈ U → ∃ W, IsOpen W ∧ (q.1 : Set N) ⊆ W ∧
    ∀ y ∈ W ∩ (P.edge \ P.filled), (0 < P.sign y ↔ q.2 = true) → ψ y ∈ U

namespace IsCappedEdge

variable [T2Space M] {ι : N → M} {P : Piece N} {Q : Piece M} {ψ : N → M}
  {p : P.filledCircles × Bool → M} (h : IsCappedEdge ι P Q ψ p)
include h

omit [T2Space M] in
/-- A point off the filled sutures goes to no centre. -/
theorem apply_ne {y : N} (hy : y ∈ P.edge \ P.filled) (q) : ψ y ≠ p q := fun he =>
  (h.image_eq.le (mem_image_of_mem ψ hy)).2 ⟨q, he.symm⟩

/-- A set of points of the edge off the filled sutures stays away from a point that is neither the
image of a point of its closure nor a centre on a side from which it accumulates. -/
theorem exists_nhds_forall_notMem {m : M} {S : Set N} (hS : S ⊆ P.edge \ P.filled)
    (h₁ : ∀ y ∈ P.edge \ P.filled, ψ y = m → ∀ᶠ w in 𝓝 y, w ∉ S)
    (h₂ : ∀ q, p q = m → ∀ z ∈ (q.1 : Set N),
      ∀ᶠ w in 𝓝 z, (0 < P.sign w ↔ q.2 = true) → w ∉ S) :
    ∃ U, IsOpen U ∧ m ∈ U ∧ ∀ y ∈ S, ψ y ∉ U := by
  suffices H : ∃ U, (IsOpen U ∧ m ∈ U) ∧ ∀ y ∈ P.edge, y ∈ S → ψ y ∉ U by
    obtain ⟨U, ⟨hU, hm⟩, hUS⟩ := H
    exact ⟨U, hU, hm, fun y hy => hUS y (hS hy).1 hy⟩
  refine P.isCompact_edge.induction_on
    (p := fun A => ∃ U, (IsOpen U ∧ m ∈ U) ∧ ∀ y ∈ A, y ∈ S → ψ y ∉ U)
    ⟨univ, ⟨isOpen_univ, trivial⟩, fun y hy => absurd hy (notMem_empty y)⟩
    (fun A B hAB ⟨U, hU, hUS⟩ => ⟨U, hU, fun y hy => hUS y (hAB hy)⟩)
    (fun A B ⟨U, hU, hUA⟩ ⟨V, hV, hVB⟩ => ⟨U ∩ V, ⟨hU.1.inter hV.1, hU.2, hV.2⟩,
      fun y hy hyS hyUV => hy.elim (fun hy => hUA y hy hyS hyUV.1)
        fun hy => hVB y hy hyS hyUV.2⟩)
    fun y hy => ?_
  by_cases hyF : y ∈ P.filled
  · obtain ⟨D, hD⟩ := Piece.exists_mem_filledCircle hyF
    have key : ∀ σ : Bool, ∃ W ∈ 𝓝 y, ∃ U, (IsOpen U ∧ m ∈ U) ∧
        ∀ w ∈ W, (0 < P.sign w ↔ σ = true) → w ∈ S → ψ w ∉ U := fun σ => by
      by_cases hq : p (D, σ) = m
      · exact ⟨_, h₂ _ hq y hD, univ, ⟨isOpen_univ, trivial⟩,
          fun w hw hs hwS => absurd hwS (hw hs)⟩
      · obtain ⟨V, U, hV, hU, hpV, hmU, hd⟩ := t2_separation hq
        obtain ⟨W, hW, hDW, hWV⟩ := h.tendsto (D, σ) V hV hpV
        exact ⟨W, hW.mem_nhds (hDW hD), U, ⟨hU, hmU⟩, fun w hw hs hwS hwU =>
          disjoint_left.1 hd (hWV w ⟨hw, hS hwS⟩ hs) hwU⟩
    obtain ⟨W, hW, U, hU, hWU⟩ := key true
    obtain ⟨W', hW', U', hU', hWU'⟩ := key false
    refine ⟨W ∩ W', mem_nhdsWithin_of_mem_nhds (inter_mem hW hW'), U ∩ U',
      ⟨hU.1.inter hU'.1, hU.2, hU'.2⟩, fun w hw hwS hwU => ?_⟩
    by_cases hs : 0 < P.sign w
    · exact hWU w hw.1 (iff_of_true hs rfl) hwS hwU.1
    · exact hWU' w hw.2 (iff_of_false hs Bool.false_ne_true) hwS hwU.2
  · by_cases hm : ψ y = m
    · exact ⟨_, mem_nhdsWithin_of_mem_nhds (h₁ y ⟨hy, hyF⟩ hm), univ, ⟨isOpen_univ, trivial⟩,
        fun w hw hwS => absurd hwS hw⟩
    · obtain ⟨V, U, hV, hU, hpV, hmU, hd⟩ := t2_separation hm
      obtain ⟨W, hW, hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        ((h.continuousOn y ⟨hy, hyF⟩) (hV.mem_nhds hpV))
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, U, ⟨hU, hmU⟩, fun w hw hwS hwU =>
        disjoint_left.1 hd (hWV ⟨hw, hS hwS⟩) hwU⟩

/-- What goes near a centre is near its filled suture, on its side. -/
theorem exists_nhds_centre (q) {W : Set N} (hW : IsOpen W) (hqW : (q.1 : Set N) ⊆ W) :
    ∃ U, IsOpen U ∧ p q ∈ U ∧
      ∀ y ∈ P.edge \ P.filled, ψ y ∈ U → y ∈ W ∧ (0 < P.sign y ↔ q.2 = true) := by
  obtain ⟨U, hU, hpU, hUS⟩ := h.exists_nhds_forall_notMem (m := p q)
    (S := {y ∈ P.edge \ P.filled | ¬(y ∈ W ∧ (0 < P.sign y ↔ q.2 = true))}) (fun y hy => hy.1)
    (fun y hy he => absurd he (h.apply_ne hy q))
    (fun q' hq' z hz => by
      obtain rfl := h.injective hq'
      filter_upwards [hW.mem_nhds (hqW hz)] with w hw hs hwS
      exact hwS.2 ⟨hw, hs⟩)
  exact ⟨U, hU, hpU, fun y hy hyU => by_contra fun hn => hUS y ⟨hy, hn⟩ hyU⟩

/-- What goes near the image of a point is near the point. -/
theorem exists_nhds_point {y : N} (hy : y ∈ P.edge \ P.filled) {W : Set N} (hW : IsOpen W)
    (hyW : y ∈ W) : ∃ U, IsOpen U ∧ ψ y ∈ U ∧ ∀ w ∈ P.edge \ P.filled, ψ w ∈ U → w ∈ W := by
  obtain ⟨U, hU, hpU, hUS⟩ := h.exists_nhds_forall_notMem (m := ψ y)
    (S := (P.edge \ P.filled) \ W) sdiff_subset
    (fun z hz he => by
      obtain rfl := h.injOn hz hy he
      filter_upwards [hW.mem_nhds hyW] with w hw hwS using hwS.2 hw)
    (fun q hq => absurd hq.symm (h.apply_ne hy q))
  exact ⟨U, hU, hpU, fun w hw hwU => by_contra fun hn => hUS w ⟨hw, hn⟩ hwU⟩

omit [T2Space M] in
/-- The sutures of the filling come from the sutures that are not filled. -/
theorem image_sutures : ψ '' (P.sutures \ P.filled) = Q.sutures := by
  refine Subset.antisymm ?_ fun m hm => ?_
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ P.edge \ P.filled := ⟨hy.1.1, hy.2⟩
    exact ⟨(h.image_eq.le (mem_image_of_mem ψ hy')).1, (h.sign y hy').2.1 hy.1.2⟩
  · obtain ⟨y, hy, rfl⟩ := h.image_eq.ge
      ⟨hm.1, by rintro ⟨q, rfl⟩; exact (h.sign_centre q).2 hm.2⟩
    exact ⟨y, ⟨⟨hy.1, (h.sign y hy).2.2 hm.2⟩, hy.2⟩, rfl⟩

/-- Off the centres the capped edge goes back continuously. -/
theorem continuousOn_invFunOn [Nonempty N] :
    ContinuousOn (invFunOn ψ (P.edge \ P.filled)) (Q.edge \ range p) := by
  intro m hm
  obtain ⟨y, hy, rfl⟩ := h.image_eq.ge hm
  rw [ContinuousWithinAt, h.injOn.leftInvOn_invFunOn hy]
  refine (nhds_basis_opens y).tendsto_right_iff.2 fun W ⟨hyW, hW⟩ => ?_
  obtain ⟨U, hU, hmU, hUW⟩ := h.exists_nhds_point hy hW hyW
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hmU), self_mem_nhdsWithin] with w hw hw'
  obtain ⟨z, hz, rfl⟩ := h.image_eq.ge hw'
  rw [h.injOn.leftInvOn_invFunOn hz]
  exact hUW z hz hw

/-- On a spherical filling the edge off the filled sutures is the sphere without finitely many
points. -/
theorem exists_homeomorph_compl_finite [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (e : Q.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nonempty (↥(P.edge \ P.filled) ≃ₜ
        ↥((F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ)) := by
  have := P.finite_filledCircles.to_subtype
  have : Nonempty N := ⟨P.isConnected.nonempty.some⟩
  let F := range fun q => e ⟨p q, h.centre_mem q⟩
  have hfin : F.Finite := finite_range _
  have hF : ∀ m : Q.edge, e m ∈ F ↔ (m : M) ∈ range p := fun m =>
    ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val (e.injective hq)⟩,
      fun ⟨q, hq⟩ => ⟨q, congrArg e (Subtype.ext hq)⟩⟩
  have hmem : ∀ y : ↥(P.edge \ P.filled), ψ y ∈ Q.edge \ range p := fun y =>
    h.image_eq.le (mem_image_of_mem ψ y.2)
  have hinv : ∀ x : ↥Fᶜ, (e.symm x : M) ∈ Q.edge \ range p := fun x =>
    ⟨(e.symm x).2, fun hx => x.2 (e.apply_symm_apply (x : _) ▸ (hF _).2 hx)⟩
  refine ⟨hfin.toFinset, ⟨(Homeomorph.trans ?_
    (Homeomorph.setCongr (congrArg compl hfin.coe_toFinset.symm)))⟩⟩
  exact
    { toFun := fun y => ⟨e ⟨ψ y, (hmem y).1⟩, fun hy => (hmem y).2 ((hF _).1 hy)⟩
      invFun := fun x => ⟨invFunOn ψ (P.edge \ P.filled) (e.symm x),
        invFunOn_mem (h.image_eq.ge (hinv x))⟩
      left_inv := fun y => Subtype.ext <| by
        simp only [Homeomorph.symm_apply_apply]
        exact h.injOn.leftInvOn_invFunOn y.2
      right_inv := fun x => Subtype.ext <| by
        simp only [invFunOn_eq (h.image_eq.ge (hinv x)), Subtype.coe_eta, e.apply_symm_apply]
      continuous_toFun := (e.continuous.comp ((h.continuousOn.comp_continuous
        continuous_subtype_val Subtype.coe_prop).subtype_mk _)).subtype_mk _
      continuous_invFun := (h.continuousOn_invFunOn.comp_continuous
        (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val))
        hinv).subtype_mk _ }

end IsCappedEdge

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [T2Space M] {ι : N → M} {γ : ℝ → M} {P : Piece N}
  {Q : Piece M}

/-- The edge of a filling is the capped edge of the piece. -/
theorem IsFilling.exists_isCappedEdge (hQ : IsFilling ι γ P Q) :
    ∃ ψ p, IsCappedEdge ι P Q ψ p := by
  classical
  obtain ⟨e, η, c, fp, fm, k, hloc, hconst, hdisj, -, hkeep, hQe, -⟩ := hQ.exists_handles
  obtain ⟨U, -, hPU, hιe, -, -⟩ := hQ.exists_nhds
  have hιc : ContinuousOn ι P.side :=
    (continuousOn_iff_continuous_domRestrict.2 hιe.continuous).mono hPU
  have hιi : InjOn ι P.side := fun a ha b hb hab =>
    congrArg Subtype.val (hιe.injective (a₁ := ⟨a, hPU ha⟩) (a₂ := ⟨b, hPU hb⟩) hab)
  have hes : P.edge ⊆ P.side := fun z (hz : P.height z = 0) => hz.ge
  choose r hr hrC using fun C : P.filledCircles => C.2
  have hrep : ∀ {x} (hx : x ∈ P.filled), c x = c (r ⟨_, mem_image_of_mem _ hx⟩) ∧
      fp x = fp (r ⟨_, mem_image_of_mem _ hx⟩) ∧ fm x = fm (r ⟨_, mem_image_of_mem _ hx⟩) :=
    fun {x} hx => by
      have h := hconst _ (hr ⟨_, mem_image_of_mem _ hx⟩) x
        (by rw [hrC]; exact mem_connectedComponentIn hx)
      exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hne : ∀ {C D}, C ≠ D → r D ∉ connectedComponentIn P.filled (r C) := fun {C D} hCD hm =>
    hCD (Subtype.ext (by rw [← hrC C, ← hrC D]; exact connectedComponentIn_eq hm))
  have hcaps := fun C => (hloc _ (hr C)).2.1
  -- the halves of the bands
  let hb : P.filledCircles × Bool → Circle × ℝ → N := fun q w =>
    c (r q.1) (w.1, Piece.sideSign q.2 * w.2)
  have hmem : ∀ (σ : Bool) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → Piece.sideSign σ * t ∈ Icc (-2 : ℝ) 2 :=
    fun σ t ht => Icc_subset_Icc (by norm_num) one_le_two (Piece.side_mem ht)
  have hbc : ∀ q, ContinuousOn (hb q) (univ ×ˢ Icc 0 1) := fun q =>
    (hcaps q.1).continuousOn.comp (by fun_prop) fun w hw => ⟨trivial, hmem q.2 hw.2⟩
  have hbi : ∀ q, InjOn (hb q) (univ ×ˢ Icc 0 1) := fun q w hw v hv he => by
    have := Prod.ext_iff.1 ((hcaps q.1).injOn ⟨trivial, hmem q.2 hw.2⟩ ⟨trivial, hmem q.2 hv.2⟩ he)
    refine Prod.ext this.1 (mul_left_cancel₀ ?_ this.2)
    cases q.2 <;> simp [Piece.sideSign]
  have hbE : ∀ q, MapsTo (hb q) (univ ×ˢ Icc 0 1) P.edge := fun q w hw =>
    (hcaps q.1).mapsTo ⟨trivial, hmem q.2 hw.2⟩
  have hbs : ∀ q w, w ∈ univ ×ˢ Icc (0 : ℝ) 1 →
      (0 < P.sign (hb q w) ↔ q.2 = true ∧ 0 < w.2) ∧ (P.sign (hb q w) = 0 ↔ w.2 = 0) := by
    rintro ⟨C, σ⟩ ⟨z, t⟩ hw
    obtain ⟨h1, h2⟩ := (hcaps C).sign z _ (hmem σ hw.2)
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> cases σ <;> simp [Piece.sideSign]
    exact hw.2.1
  have hbF : ∀ q w, w ∈ univ ×ˢ Icc (0 : ℝ) 1 → (hb q w ∈ P.filled ↔ w.2 = 0) := by
    intro q w hw
    refine ⟨fun hF => (hbs q w hw).2.1 (P.filled_subset hF).2, fun h0 => ?_⟩
    refine connectedComponentIn_subset _ _ ((hcaps q.1).zero.le ⟨(w.1, 0), ⟨trivial, rfl⟩, ?_⟩)
    simp [hb, h0]
  -- two halves meet only in the filled sutures
  have hbd : ∀ q q' w w', w ∈ univ ×ˢ Ioc (0 : ℝ) 1 → w' ∈ univ ×ˢ Icc (0 : ℝ) 1 →
      hb q w = hb q' w' → q = q' ∧ w = w' := by
    rintro ⟨C, σ⟩ ⟨D, τ⟩ w w' hw hw' he
    have hw0 : w ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨trivial, Ioc_subset_Icc_self hw.2⟩
    obtain rfl : C = D := by_contra fun hCD => disjoint_left.1
      (hdisj _ (hr C) _ (hr D) (hne hCD)).2.1
      ⟨_, ⟨trivial, hmem σ hw0.2⟩, rfl⟩ ⟨_, ⟨trivial, hmem τ hw'.2⟩, he.symm⟩
    obtain rfl : σ = τ := by
      by_contra hστ
      have h1 := (hbs (C, σ) w hw0).1
      have h2 := (hbs (C, τ) w' hw').1
      rw [he] at h1
      have h0 : w'.2 = 0 → False := fun h0 => by
        have h3 := ((hbs (C, τ) w' hw').2).2 h0
        rw [← he] at h3
        exact hw.2.1.ne' ((hbs (C, σ) w hw0).2.1 h3)
      have hw'pos : 0 < w'.2 := lt_of_le_of_ne hw'.2.1 fun h => h0 h.symm
      cases σ <;> cases τ
      exacts [hστ rfl, Bool.false_ne_true (h1.1 (h2.2 ⟨rfl, hw'pos⟩)).1,
        Bool.false_ne_true (h2.1 (h1.2 ⟨rfl, hw.2.1⟩)).1, hστ rfl]
    exact ⟨rfl, hbi _ hw0 hw' he⟩
  -- the caps and their rims
  let cap : P.filledCircles × Bool → ℂ → M := fun q => cond q.2 (fp (r q.1)) (fm (r q.1))
  have hcap : ∀ q, ContinuousOn (cap q) (closedBall 0 1) ∧ InjOn (cap q) (closedBall 0 1) ∧
      MapsTo (cap q) (ball 0 1) {y | y ∈ Q.edge ∧ (0 < Q.sign y ↔ q.2 = true) ∧ Q.sign y ≠ 0} ∧
      cap q '' sphere 0 1 = ι '' (c (r q.1) '' (univ ×ˢ {Piece.sideSign q.2})) := by
    rintro ⟨C, σ⟩
    cases σ
    · have h := (hcaps C).cap_neg
      exact ⟨h.1, h.2.1, fun w hw => ⟨(h.2.2.1 hw).1,
        iff_of_false (h.2.2.1 hw).2.not_gt Bool.false_ne_true, (h.2.2.1 hw).2.ne⟩, h.2.2.2⟩
    · have h := (hcaps C).cap_pos
      exact ⟨h.1, h.2.1, fun w hw => ⟨(h.2.2.1 hw).1, iff_of_true (h.2.2.1 hw).2 rfl,
        (h.2.2.1 hw).2.ne'⟩, h.2.2.2⟩
  have hcapd : ∀ q q' u u', u ∈ ball (0 : ℂ) 1 → u' ∈ ball (0 : ℂ) 1 →
      cap q u = cap q' u' → q = q' := by
    rintro ⟨C, σ⟩ ⟨D, τ⟩ u u' hu hu' he
    have hσ : ∀ (C : P.filledCircles) (σ : Bool) u, u ∈ ball (0 : ℂ) 1 →
        cap (C, σ) u ∈ fp (r C) '' ball 0 1 ∪ fm (r C) '' ball 0 1 := fun C σ u hu => by
      cases σ
      exacts [Or.inr ⟨u, hu, rfl⟩, Or.inl ⟨u, hu, rfl⟩]
    obtain rfl : C = D := by_contra fun hCD => disjoint_left.1
      (hdisj _ (hr C) _ (hr D) (hne hCD)).2.2.1 (hσ C σ u hu) (he ▸ hσ D τ u' hu')
    have h1 := ((hcap (C, σ)).2.2.1 hu).2.1
    rw [he] at h1
    exact Prod.ext rfl (Bool.eq_iff_iff.2 (h1.symm.trans ((hcap (C, τ)).2.2.1 hu').2.1))
  let τ : P.filledCircles × Bool → Circle → ℂ := fun q z =>
    invFunOn (cap q) (sphere 0 1) (ι (hb q (z, 1)))
  have hτ : ∀ q z, τ q z ∈ sphere (0 : ℂ) 1 ∧ cap q (τ q z) = ι (hb q (z, 1)) := fun q z =>
    have hex : ι (hb q (z, 1)) ∈ cap q '' sphere 0 1 :=
      (hcap q).2.2.2.ge ⟨_, ⟨_, ⟨trivial, by simp⟩, rfl⟩, rfl⟩
    ⟨invFunOn_mem hex, invFunOn_eq hex⟩
  have hτc : ∀ q, Continuous (τ q) := fun q => by
    have : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    let f : sphere (0 : ℂ) 1 → M := fun u => cap q u
    have hf : IsClosedEmbedding f := ((hcap q).1.comp_continuous continuous_subtype_val
      fun u => sphere_subset_closedBall u.2).isClosedEmbedding fun a b hab =>
        Subtype.ext ((hcap q).2.1 (sphere_subset_closedBall a.2) (sphere_subset_closedBall b.2) hab)
    have hc' : Continuous fun z => (⟨τ q z, (hτ q z).1⟩ : sphere (0 : ℂ) 1) := by
      rw [hf.isEmbedding.continuous_iff]
      exact ((hιc.comp (hbc q) fun w hw => hes (hbE q hw)).comp_continuous (by fun_prop)
        fun z => ⟨trivial, right_mem_Icc.2 zero_le_one⟩).congr fun z => (hτ q z).2.symm
    exact continuous_subtype_val.comp hc'
  let rad : P.filledCircles × Bool → Circle × ℝ → ℂ := fun q w => (w.2 : ℂ) * τ q w.1
  have hrad : ∀ q w, w ∈ univ ×ˢ Icc (0 : ℝ) 1 → ‖rad q w‖ = w.2 := fun q w hw => by
    simp [rad, mem_sphere_zero_iff_norm.1 (hτ q w.1).1, abs_of_nonneg hw.2.1]
  -- the map
  let core : Set N := {y ∈ P.edge | ∀ q, ∀ w ∈ univ ×ˢ Ioo (0 : ℝ) 1, hb q w ≠ y}
  let ψ : N → M := fun y => if h : ∃ v : (P.filledCircles × Bool) × Circle × ℝ,
    v.2 ∈ univ ×ˢ Ioo (0 : ℝ) 1 ∧ hb v.1 v.2 = y then cap h.choose.1 (rad h.choose.1 h.choose.2)
    else ι y
  have hψcore : ∀ y ∈ core, ψ y = ι y := fun y hy =>
    dif_neg fun ⟨v, hv, he⟩ => hy.2 v.1 v.2 hv he
  have hψhalf : ∀ q w, w ∈ univ ×ˢ Ioc (0 : ℝ) 1 → ψ (hb q w) = cap q (rad q w) := by
    intro q w hw
    rcases hw.2.2.lt_or_eq with h1 | h1
    · have h : ∃ v : (P.filledCircles × Bool) × Circle × ℝ,
          v.2 ∈ univ ×ˢ Ioo (0 : ℝ) 1 ∧ hb v.1 v.2 = hb q w :=
        ⟨(q, w), ⟨trivial, hw.2.1, h1⟩, rfl⟩
      obtain ⟨hv, he⟩ := h.choose_spec
      obtain ⟨hq, hw'⟩ := hbd _ _ _ _ ⟨trivial, Ioo_subset_Ioc_self hv.2⟩
        ⟨trivial, Ioc_subset_Icc_self hw.2⟩ he
      simp only [ψ, dif_pos h, hq, hw']
    · have hc : hb q w ∈ core := ⟨hbE q ⟨trivial, Ioc_subset_Icc_self hw.2⟩, fun q' v hv he => by
        obtain ⟨-, rfl⟩ := hbd _ _ _ _ ⟨trivial, Ioo_subset_Ioc_self hv.2⟩
          ⟨trivial, Ioc_subset_Icc_self hw.2⟩ he
        exact hv.2.2.ne h1⟩
      rw [hψcore _ hc]
      obtain ⟨z, t⟩ := w
      obtain rfl : t = 1 := h1
      simp [rad, (hτ q z).2]
  -- a point off the filled sutures is in the core or inside a half
  have hcover : ∀ y ∈ P.edge, y ∈ core ∨ ∃ q, ∃ w ∈ univ ×ˢ Ioo (0 : ℝ) 1, hb q w = y := by
    intro y hy
    by_cases h : ∃ q, ∃ w ∈ univ ×ˢ Ioo (0 : ℝ) 1, hb q w = y
    · exact Or.inr h
    · exact Or.inl ⟨hy, fun q w hw he => h ⟨q, w, hw, he⟩⟩
  have hcoreι : ∀ y ∈ core, y ∉ P.filled →
      ι y ∈ Q.edge ∧ ∀ q, ∀ u ∈ ball (0 : ℂ) 1, cap q u ≠ ι y := by
    intro y hy hyF
    obtain ⟨h1, h2⟩ := hkeep y hy.1 fun x hx hyx => by
      rw [(hrep hx).1] at hyx
      obtain ⟨⟨z, t⟩, ⟨-, ht⟩, hzt⟩ := hyx
      rcases lt_trichotomy t 0 with h | h | h
      · exact hy.2 (⟨_, mem_image_of_mem _ hx⟩, false) (z, -t)
          ⟨trivial, neg_pos.2 h, by linarith [ht.1]⟩ (by simpa [hb, Piece.sideSign] using hzt)
      · subst h
        exact hyF (connectedComponentIn_subset _ _
          ((hcaps _).zero.le ⟨(z, 0), ⟨trivial, rfl⟩, hzt⟩))
      · exact hy.2 (⟨_, mem_image_of_mem _ hx⟩, true) (z, t) ⟨trivial, h, ht.2⟩
          (by simpa [hb, Piece.sideSign] using hzt)
    refine ⟨h1, fun q u hu he => h2 _ (hr q.1) ?_⟩
    obtain ⟨C, σ⟩ := q
    cases σ
    exacts [Or.inr ⟨u, hu, he⟩, Or.inl ⟨u, hu, he⟩]
  have hradball : ∀ q w, w ∈ univ ×ˢ Ioo (0 : ℝ) 1 → rad q w ∈ ball (0 : ℂ) 1 ∧ rad q w ≠ 0 :=
    fun q w hw => by
      have h := hrad q w ⟨trivial, Ioo_subset_Icc_self hw.2⟩
      exact ⟨mem_ball_zero_iff.2 (h ▸ hw.2.2),
        fun h0 => hw.2.1.ne' (by rw [← h, h0, norm_zero])⟩
  let p : P.filledCircles × Bool → M := fun q => cap q 0
  refine ⟨ψ, p, ?_, ?_, fun y hy => ?_, fun y hy => ?_, fun q q' he => ?_, fun q => ?_, fun q => ?_,
    ?_, fun q V hV hqV => ?_⟩
  · -- continuity on the closed parts
    have := P.finite_filledCircles.to_subtype
    let A : Option (P.filledCircles × Bool) → Set N := fun o =>
      o.elim core fun q => hb q '' (univ ×ˢ Icc (0 : ℝ) 1)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (locallyFinite_of_finite fun o => (Subtype.val ⁻¹' A o : Set ↥(P.edge \ P.filled))
      ).continuous ?_ (fun o => ?_) fun o => ?_
    · refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
      rcases hcover y y.2.1 with h | ⟨q, w, hw, he⟩
      exacts [⟨none, h⟩, ⟨some q, w, ⟨trivial, Ioo_subset_Icc_self hw.2⟩, he⟩]
    · refine IsClosed.preimage continuous_subtype_val ?_
      rcases o with _ | q
      · -- the union of the open halves with the filled sutures is open in the edge
        have hopen : ∀ C : P.filledCircles,
            IsOpen ((↑) ⁻¹' (c (r C) '' (univ ×ˢ Ioo (-1 : ℝ) 1)) : Set P.edge) := fun C => by
          have hT : IsCompact (c (r C) '' ((univ ×ˢ Icc (-2 : ℝ) 2) \ univ ×ˢ Ioo (-1) 1)) :=
            ((isCompact_univ.prod isCompact_Icc).diff (isOpen_univ.prod isOpen_Ioo)
              ).image_of_continuousOn ((hcaps C).continuousOn.mono sdiff_subset)
          convert (hcaps C).isOpen.sdiff (hT.isClosed.preimage continuous_subtype_val) using 1
          ext ⟨y, hy⟩
          constructor
          · rintro ⟨v, hv, hvy⟩
            have hv2 : v ∈ univ ×ˢ Ioo (-2 : ℝ) 2 :=
              ⟨trivial, Ioo_subset_Ioo (by norm_num) one_le_two hv.2⟩
            refine ⟨⟨v, hv2, hvy⟩, fun ⟨v', hv', hvy'⟩ => hv'.2 ?_⟩
            rwa [(hcaps C).injOn hv'.1 ⟨trivial, Ioo_subset_Icc_self hv2.2⟩
              (hvy'.trans hvy.symm)]
          · rintro ⟨⟨v, hv, hvy⟩, hn⟩
            exact ⟨v, by_contra fun h => hn ⟨v, ⟨⟨trivial, Ioo_subset_Icc_self hv.2⟩, h⟩, hvy⟩,
              hvy⟩
        have hcore : core = (P.edge \ ⋃ C, c (r C) '' (univ ×ˢ Ioo (-1 : ℝ) 1)) ∪
            ⋃ C : P.filledCircles, c (r C) '' (univ ×ˢ {0}) := by
          ext y
          constructor
          · intro hy
            by_cases hU : ∃ C, y ∈ c (r C) '' (univ ×ˢ Ioo (-1 : ℝ) 1)
            · obtain ⟨C, ⟨z, t⟩, ⟨-, ht⟩, hzt⟩ := hU
              refine Or.inr (mem_iUnion.2 ⟨C, (z, t), ⟨trivial, ?_⟩, hzt⟩)
              rcases lt_trichotomy t 0 with h | h | h
              · exact absurd (by simpa [hb, Piece.sideSign] using hzt) (hy.2 (C, false) (z, -t)
                  ⟨trivial, neg_pos.2 h, by linarith [ht.1]⟩)
              · exact h
              · exact absurd (by simpa [hb, Piece.sideSign] using hzt)
                  (hy.2 (C, true) (z, t) ⟨trivial, h, ht.2⟩)
            · exact Or.inl ⟨hy.1, fun h => hU (mem_iUnion.1 h)⟩
          · rintro (⟨hy, hn⟩ | hy)
            · refine ⟨hy, fun q w hw he => hn (mem_iUnion.2 ⟨q.1, _, ⟨trivial, ?_⟩, he⟩)⟩
              obtain ⟨C, σ⟩ := q
              cases σ <;> simp [Piece.sideSign] <;> constructor <;> linarith [hw.2.1, hw.2.2]
            · obtain ⟨C, hC⟩ := mem_iUnion.1 hy
              have hF : y ∈ P.filled := connectedComponentIn_subset _ _ ((hcaps C).zero.le hC)
              refine ⟨(P.filled_subset hF).1, fun q w hw he => ?_⟩
              exact hw.2.1.ne' ((hbF q w ⟨trivial, Ioo_subset_Icc_self hw.2⟩).1 (he ▸ hF))
        change IsClosed core
        rw [hcore]
        refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun C =>
          ((isCompact_univ.prod isCompact_singleton).image_of_continuousOn
            ((hcaps C).continuousOn.mono (prod_mono_right (by simp)))).isClosed)
        have := isCompact_iff_compactSpace.1 P.isCompact_edge
        rw [show P.edge \ ⋃ C, c (r C) '' (univ ×ˢ Ioo (-1 : ℝ) 1) = Subtype.val ''
            ((⋃ C, (↑) ⁻¹' (c (r C) '' (univ ×ˢ Ioo (-1) 1)))ᶜ : Set P.edge) by
          rw [← preimage_iUnion, ← preimage_compl, Subtype.image_preimage_coe, sdiff_eq]]
        exact (((isOpen_iUnion hopen).isClosed_compl.isCompact).image
          continuous_subtype_val).isClosed
      · exact ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hbc q)).isClosed
    · rcases o with _ | q
      · exact ((hιc.comp continuous_subtype_val.continuousOn fun y _ => hes y.2.1).mono
          subset_rfl).congr fun y hy => hψcore y.1 hy
      · let g : ↥((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) → N := fun w => hb q w.1
        have : CompactSpace ↥((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) :=
          isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
        have hg : IsClosedEmbedding g := ((hbc q).comp_continuous continuous_subtype_val
          Subtype.coe_prop).isClosedEmbedding fun a b hab => Subtype.ext (hbi q a.2 b.2 hab)
        let inv := hg.isEmbedding.toHomeomorph.symm
        rw [continuousOn_iff_continuous_domRestrict]
        have hcw : Continuous fun w : ↥((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) =>
            cap q (rad q w.1) :=
          (hcap q).1.comp_continuous ((Complex.continuous_ofReal.comp
            (continuous_snd.comp continuous_subtype_val)).mul
              ((hτc q).comp (continuous_fst.comp continuous_subtype_val)))
            fun w => mem_closedBall_zero_iff.2 ((hrad q w w.2).trans_le w.2.2.2)
        have hm : ∀ y : ↥(Subtype.val ⁻¹' A (some q) : Set ↥(P.edge \ P.filled)),
            y.1.1 ∈ range g := fun y => by
          obtain ⟨w, hw, he⟩ := y.2
          exact ⟨⟨w, hw⟩, he⟩
        refine (hcw.comp (inv.continuous.comp ((continuous_subtype_val.comp
          continuous_subtype_val).subtype_mk hm))).congr fun y => ?_
        simp only [comp_apply, domRestrict_apply]
        generalize hv : inv ⟨y.1.1, hm y⟩ = v
        have hgv : g v = y.1.1 := by
          have := congrArg Subtype.val (inv.symm_apply_apply ⟨y.1.1, hm y⟩)
          rw [hv] at this
          exact this
        rw [← hgv]
        refine (hψhalf q v ⟨trivial, ?_, v.2.2.2⟩).symm
        exact lt_of_le_of_ne v.2.2.1 fun h0 => y.1.2.2 (hgv ▸ (hbF q v v.2).2 h0.symm)
  · -- injectivity
    intro y hy y' hy' he
    rcases hcover y hy.1 with h | ⟨q, w, hw, rfl⟩ <;>
      rcases hcover y' hy'.1 with h' | ⟨q', w', hw', rfl⟩
    · rw [hψcore y h, hψcore y' h'] at he
      exact hιi (hes hy.1) (hes hy'.1) he
    · rw [hψcore y h, hψhalf q' w' ⟨trivial, Ioo_subset_Ioc_self hw'.2⟩] at he
      exact absurd he.symm ((hcoreι y h hy.2).2 q' _ (hradball q' w' hw').1)
    · rw [hψcore y' h', hψhalf q w ⟨trivial, Ioo_subset_Ioc_self hw.2⟩] at he
      exact absurd he ((hcoreι y' h' hy'.2).2 q _ (hradball q w hw).1)
    · rw [hψhalf q w ⟨trivial, Ioo_subset_Ioc_self hw.2⟩,
        hψhalf q' w' ⟨trivial, Ioo_subset_Ioc_self hw'.2⟩] at he
      obtain rfl := hcapd q q' _ _ (hradball q w hw).1 (hradball q' w' hw').1 he
      have he' := (hcap q).2.1 (ball_subset_closedBall (hradball q w hw).1)
        (ball_subset_closedBall (hradball q w' hw').1) he
      have ht : w.2 = w'.2 := by
        rw [← hrad q w ⟨trivial, Ioo_subset_Icc_self hw.2⟩,
          ← hrad q w' ⟨trivial, Ioo_subset_Icc_self hw'.2⟩, he']
      simp only [rad, ht] at he'
      have hz : τ q w.1 = τ q w'.1 :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hw'.2.1.ne') he'
      have h1 : ι (hb q (w.1, 1)) = ι (hb q (w'.1, 1)) := by
        rw [← (hτ q w.1).2, ← (hτ q w'.1).2, hz]
      have hm1 : ∀ z : Circle, (z, (1 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
        fun z => ⟨trivial, right_mem_Icc.2 zero_le_one⟩
      have h2 := congrArg Prod.fst (hbi q (hm1 _) (hm1 _)
        (hιi (hes (hbE q (hm1 _))) (hes (hbE q (hm1 _))) h1))
      exact congrArg (hb q) (Prod.ext h2 ht)
  · rcases hcover y hy.1.1 with h | ⟨q, w, hw, rfl⟩
    · exact hψcore y h
    · exact absurd ((hbs q w ⟨trivial, Ioo_subset_Icc_self hw.2⟩).2.1 hy.1.2) hw.2.1.ne'
  · rcases hcover y hy.1 with h | ⟨q, w, hw, rfl⟩
    · rw [hψcore y h]
      exact hQ.sign y hy.1 (hcoreι y h hy.2).1
    · rw [hψhalf q w ⟨trivial, Ioo_subset_Ioc_self hw.2⟩]
      have h1 := (hcap q).2.2.1 (hradball q w hw).1
      have h2 := hbs q w ⟨trivial, Ioo_subset_Icc_self hw.2⟩
      exact ⟨by rw [h2.1, h1.2.1]; simp [hw.2.1], iff_of_false
        (fun h0 => hw.2.1.ne' (h2.2.1 h0)) h1.2.2⟩
  · exact hcapd q q' 0 0 (mem_ball_self one_pos) (mem_ball_self one_pos) he
  · exact ((hcap q).2.2.1 (mem_ball_self one_pos)).1
  · exact ((hcap q).2.2.1 (mem_ball_self one_pos)).2
  · -- the image
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      rcases hcover y hy.1 with h | ⟨q, w, hw, rfl⟩
      · rw [hψcore y h]
        refine ⟨(hcoreι y h hy.2).1, ?_⟩
        rintro ⟨q, hq⟩
        exact (hcoreι y h hy.2).2 q 0 (mem_ball_self one_pos) hq
      · rw [hψhalf q w ⟨trivial, Ioo_subset_Ioc_self hw.2⟩]
        refine ⟨((hcap q).2.2.1 (hradball q w hw).1).1, ?_⟩
        rintro ⟨q', hq'⟩
        obtain rfl := hcapd q' q 0 _ (mem_ball_self one_pos) (hradball q w hw).1 hq'
        exact (hradball q' w hw).2 ((hcap q').2.1 (mem_closedBall_self zero_le_one)
          (ball_subset_closedBall (hradball q' w hw).1) hq').symm
    · rintro m ⟨hm, hmp⟩
      rcases hQe m hm with ⟨z, hz, rfl, hzc⟩ | ⟨x, hx, hxm⟩
      · have hzcore : z ∈ core := ⟨hz, fun q w hw he => hzc _ (hr q.1) ⟨_, ⟨trivial, ?_⟩, he⟩⟩
        · refine ⟨z, ⟨hz, fun hzF => hzc z hzF ?_⟩, hψcore z hzcore⟩
          obtain ⟨⟨w, t⟩, ⟨-, rfl : t = 0⟩, hwt⟩ :=
            (hloc z hzF).2.1.zero.ge (mem_connectedComponentIn hzF)
          exact ⟨(w, 0), ⟨trivial, by norm_num⟩, hwt⟩
        · obtain ⟨C, σ⟩ := q
          cases σ <;> simp [Piece.sideSign] <;> constructor <;> linarith [hw.2.1, hw.2.2]
      · rw [(hrep hx).2.1, (hrep hx).2.2] at hxm
        obtain ⟨q, u, hu, rfl⟩ : ∃ q, ∃ u ∈ ball (0 : ℂ) 1, cap q u = m := by
          rcases hxm with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
          exacts [⟨(_, true), u, hu, he⟩, ⟨(_, false), u, hu, he⟩]
        have hu0 : u ≠ 0 := fun h0 => hmp ⟨q, by rw [h0]⟩
        have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
        have hv : u / (‖u‖ : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (by simp [hu0])
        obtain ⟨_, ⟨⟨z, t⟩, ⟨-, rfl : t = _⟩, rfl⟩, hzv⟩ :=
          (hcap q).2.2.2.le (mem_image_of_mem (cap q) hv)
        have hτz : τ q z = u / (‖u‖ : ℂ) := (hcap q).2.1 (sphere_subset_closedBall (hτ q z).1)
          (sphere_subset_closedBall hv) (by rw [(hτ q z).2, ← hzv]; simp [hb])
        have hw : (z, ‖u‖) ∈ univ ×ˢ Ioo (0 : ℝ) 1 := ⟨trivial, hun, mem_ball_zero_iff.1 hu⟩
        refine ⟨hb q (z, ‖u‖), ⟨hbE q ⟨trivial, Ioo_subset_Icc_self hw.2⟩, fun hF =>
          hun.ne' ((hbF q _ ⟨trivial, Ioo_subset_Icc_self hw.2⟩).1 hF)⟩, ?_⟩
        rw [hψhalf q _ ⟨trivial, Ioo_subset_Ioc_self hw.2⟩]
        congr 1
        simp only [rad, hτz]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hun.ne')]
  · -- the centres
    obtain ⟨δ, hδ, hδV⟩ : ∃ δ > (0 : ℝ), ∀ u : ℂ, ‖u‖ < δ → ‖u‖ ≤ 1 → cap q u ∈ V := by
      obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1
        ((hcap q).1 0 (mem_closedBall_self zero_le_one) (hV.mem_nhds hqV))
      exact ⟨δ, hδ, fun u hu hu1 => h ⟨mem_ball_zero_iff.2 hu, mem_closedBall_zero_iff.2 hu1⟩⟩
    obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 (hcaps q.1).isOpen
    set d := min δ 1
    have hd : 0 < d := lt_min hδ one_pos
    have hK : IsClosed (c (r q.1) '' ((univ ×ˢ Icc (-2 : ℝ) 2) \ univ ×ˢ Ioo (-d) d)) :=
      (((isCompact_univ.prod isCompact_Icc).diff (isOpen_univ.prod isOpen_Ioo)
        ).image_of_continuousOn ((hcaps q.1).continuousOn.mono sdiff_subset)).isClosed
    refine ⟨O \ _, hO.sdiff hK, fun y hy => ?_, fun y hy hys => ?_⟩
    · rw [← hrC q.1, ← (hcaps q.1).zero] at hy
      obtain ⟨⟨z, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := hy
      have hm : (z, (0 : ℝ)) ∈ univ ×ˢ Icc (-2 : ℝ) 2 := ⟨trivial, by norm_num⟩
      refine ⟨(Set.ext_iff.1 hOc ⟨_, (hcaps q.1).mapsTo hm⟩).2 ⟨(z, 0), ⟨trivial, by norm_num⟩,
        rfl⟩, fun ⟨v, hv, hvz⟩ => hv.2 ?_⟩
      rw [(hcaps q.1).injOn hv.1 hm hvz]
      exact ⟨trivial, neg_neg_of_pos hd, hd⟩
    · obtain ⟨⟨hyO, hyK⟩, hyE, hyF⟩ := hy
      obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := (Set.ext_iff.1 hOc ⟨y, hyE⟩).1 hyO
      have ht' : t ∈ Ioo (-d) d := by_contra fun h =>
        hyK ⟨(z, t), ⟨⟨trivial, Ioo_subset_Icc_self ht⟩, fun h' => h h'.2⟩, rfl⟩
      have hs := (hcaps q.1).sign z t (Ioo_subset_Icc_self ht)
      have ht0 : t ≠ 0 := fun h0 => hyF (connectedComponentIn_subset _ _
        ((hcaps q.1).zero.le ⟨(z, t), ⟨trivial, h0⟩, rfl⟩))
      obtain ⟨C, σ⟩ := q
      rw [hs.1] at hys
      obtain ⟨s, hs0, hsd, rfl⟩ : ∃ s, 0 < s ∧ s < d ∧ t = Piece.sideSign σ * s := by
        cases σ
        · exact ⟨-t,
            neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun h => Bool.false_ne_true (hys.1 h)) ht0),
            by linarith [ht'.1], by simp [Piece.sideSign]⟩
        · exact ⟨t, hys.2 rfl, ht'.2, by simp [Piece.sideSign]⟩
      have hw : (z, s) ∈ univ ×ˢ Ioc (0 : ℝ) 1 :=
        ⟨trivial, hs0, (hsd.trans_le (min_le_right _ _)).le⟩
      rw [show c (r C) (z, Piece.sideSign σ * s) = hb (C, σ) (z, s) from rfl, hψhalf _ _ hw]
      have hn := hrad (C, σ) (z, s) ⟨trivial, Ioc_subset_Icc_self hw.2⟩
      exact hδV _ (hn.trans_lt (hsd.trans_le (min_le_left _ _))) (hn.trans_le hw.2.2)

end Canon.Sutured

end
