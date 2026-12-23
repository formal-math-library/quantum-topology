/-
The Alexander polynomial of a classical long w-knot is that of the knot.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Bridge.Proofs.Knot.Menasco.LinkMeridians
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Knot.SphereComplementGroup
import Canon.Lemmas.Links2.MeridianExponents
import Canon.Lemmas.Links3.Proofs.Knot.WirtingerGroup
import Canon.Lemmas.WKnot.AlexanderSymmetry
import Canon.Lemmas.WKnot.CodePlacing
import Canon.Published3.GaussDiagram.SignedGaussCode

/-!
# The Alexander polynomial of a classical long knot

A diagram of a knot, cut open at a base point, is the diagram of a long w-knot. The group of this
long diagram is the group of the knot: the labels of the first and of the last piece agree because
the diagram is planar. So the determinant `WKnot.LongGaussDiagram.alexander` is the normalised
Alexander polynomial of the knot, which is a theorem of Lee.

## Main results

* `BasedGaussDiagram.IsPlacing.nonempty_mulEquiv`: the group of a classical long diagram.
* `Published3.IsSignedGaussCode.isNormalizedAlexanderPolynomial_alexander`: Lee's theorem.
* `Published3.IsSignedGaussCode.exists_expansion_sub_eq_arrow_mul_iff`: for classical knots, the
  expansion modulo the arrow is equivalent to the Alexander polynomial.
-/

open Diagram ComplementaryLemmas.GaussWord
open scoped Manifold

namespace BasedGaussDiagram

open Published3.Wirtinger Published3.Links.Wirtinger

variable {P : PD} {o : P.Orientation} {w : BasedGaussDiagram}
  {θ : P.Dart ≃ Fin (2 * w.arrows) × Bool}

theorem pieceOf_le (θ : P.Dart ≃ Fin (2 * w.arrows) × Bool) (d : P.Dart) :
    pieceOf θ d ≤ 2 * w.arrows := by
  have := (θ d).1.2
  unfold pieceOf
  split_ifs <;> omega

theorem exists_pieceOf_eq (θ : P.Dart ≃ Fin (2 * w.arrows) × Bool) (h0 : 0 < w.arrows) {p : ℕ}
    (hp : p ≤ 2 * w.arrows) : ∃ d, pieceOf θ d = p := by
  obtain h | rfl := Nat.lt_or_eq_of_le hp
  · exact ⟨θ.symm (⟨p, h⟩, false), by simp [pieceOf]⟩
  · exact ⟨θ.symm (⟨2 * w.arrows - 1, by omega⟩, true), by simp [pieceOf]; omega⟩

/-- If the first and the last piece have the same value, then so have the ends of each edge. -/
theorem IsPlacing.apply_pieceOf_edge {G : Type*} {x : ℕ → G} (hθ : w.IsPlacing o θ)
    (hx : x (2 * w.arrows) = x 0) (d : P.Dart) :
    x (pieceOf θ (P.edge d)) = x (pieceOf θ d) := by
  have h (e : P.Dart) (he : o.out e = true) : x (pieceOf θ (P.edge e)) = x (pieceOf θ e) := by
    simp only [pieceOf, hθ.snd_eq, o.out_edge, he, hθ.edge e he]
    obtain h1 | h1 := Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (θ e).1.2)
    · exact congrArg x (Nat.mod_eq_of_lt h1)
    · simp [← Nat.succ_eq_add_one, h1, hx]
  cases hd : o.out d
  · have h1 := h (P.edge d) (by rw [o.out_edge, hd]; rfl)
    rw [P.edge_edge] at h1
    exact h1.symm
  · exact h d hd

variable {G : Type*} [Group G]

/-- A labelling of the long diagram gives a labelling of the arcs of the diagram. -/
theorem IsPlacing.exists_isLabelling_arcs {x : ℕ → G} (hθ : w.IsPlacing o θ)
    (hx : (cutOpen w).IsLabelling x) :
    ∃ X : Arc P → G, IsLabelling o X ∧ (∀ d, X (arcOf d) = x (pieceOf θ d)) ∧
      ∀ k, X (loopArc k) = x 0 := by
  have h1 (d : P.Dart) (hd : w.isHead (θ d).1 = false) : x (pieceOf θ d) = x (θ d).1 := by
    unfold pieceOf
    split_ifs
    exacts [(isLabelling_cutOpen_iff.1 hx _ hd).1, rfl]
  have h2 (d e : P.Dart) (h : Relation.EqvGen (fun d e => e = P.edge d ∨ P.isOver d = true ∧
      e = P.opp d) d e) : x (pieceOf θ d) = x (pieceOf θ e) := by
    induction h with
    | rel d e h =>
      obtain rfl | ⟨h, rfl⟩ := h
      · exact (hθ.apply_pieceOf_edge (hθ.apply_two_mul_arrows hx) d).symm
      · have h3 : w.isHead (θ d).1 = false := by rw [hθ.isHead, h]; rfl
        rw [h1 d h3, h1 _ (by rwa [hθ.opp]), hθ.opp]
    | refl d => rfl
    | symm d e _ ih => exact ih.symm
    | trans d e f _ _ ih ih' => exact ih.trans ih'
  refine ⟨Sum.elim (Quotient.lift (fun d => x (pieceOf θ d)) h2) fun _ => x 0, fun d hd ho => ?_,
    fun d => rfl, fun k => rfl⟩
  change x (pieceOf θ d) * x (pieceOf θ (P.rot d)) ^ P.sign o d.1 =
    x (pieceOf θ (P.rot d)) ^ P.sign o d.1 * x (pieceOf θ (P.opp d))
  have h3 : w.isHead (w.partner (θ d).1) = false := by rw [w.isHead_partner, hθ.isHead, hd]; rfl
  have h4 := (isLabelling_cutOpen_iff.1 hx _ h3).2
  rw [w.partner_partner, w.sign_partner, ← hθ.sign] at h4
  rw [h1 (P.rot d) (by rwa [hθ.rot]), hθ.rot]
  simp only [pieceOf, hθ.snd_eq, hθ.opp, o.out_opp, ho, Bool.not_false, if_true, h4, zpow_neg,
    mul_assoc, mul_inv_cancel_left]
  rfl

/-- A labelling of the arcs of the diagram gives a labelling of the long diagram. -/
theorem IsPlacing.exists_isLabelling_cutOpen (hθ : w.IsPlacing o θ)
    (hl : P.loops = if w.arrows = 0 then 1 else 0) {X : Arc P → G} (hX : IsLabelling o X) :
    ∃ x, (cutOpen w).IsLabelling x ∧ (∀ d, x (pieceOf θ d) = X (arcOf d)) ∧
      ∀ k, x 0 = X (loopArc k) := by
  obtain h0 | h0 := Nat.eq_zero_or_pos w.arrows
  · rw [if_pos h0] at hl
    refine ⟨fun _ => X (loopArc ⟨0, by omega⟩), isLabelling_cutOpen_iff.2 fun i => ?_, fun d => ?_,
      fun k => congrArg (fun k => X (loopArc k)) (Fin.ext (by omega))⟩
    · exact absurd i.2 (by omega)
    · exact absurd (θ d).1.2 (by omega)
  rw [if_neg h0.ne'] at hl
  let e (p : ℕ) : P.Dart := θ.symm (⟨p % (2 * w.arrows), Nat.mod_lt _ (by omega)⟩, false)
  have h1 (d : P.Dart) : X (arcOf (e (pieceOf θ d))) = X (arcOf d) := by
    cases hd : o.out d
    · refine congrArg (fun d => X (arcOf d)) (θ.symm_apply_eq.2 (Prod.ext (Fin.ext ?_) ?_))
      · simp [pieceOf, hθ.snd_eq, hd, Nat.mod_eq_of_lt]
      · exact (hθ.snd_eq d |>.trans hd).symm
    · rw [← arcOf_edge d]
      refine congrArg (fun d => X (arcOf d)) (θ.symm_apply_eq.2 (Prod.ext (Fin.ext ?_) ?_))
      · simp [pieceOf, hθ.snd_eq, hd, hθ.edge d hd]
      · rw [hθ.snd_eq, o.out_edge, hd]
        rfl
  have h2 (i : Fin (2 * w.arrows)) : X (arcOf (e i)) = X (arcOf (θ.symm (i, false))) ∧
      X (arcOf (e (i + 1))) = X (arcOf (P.opp (θ.symm (i, false)))) := by
    have h3 := h1 (θ.symm (i, false))
    have h4 := h1 (P.opp (θ.symm (i, false)))
    have h5 : o.out (θ.symm (i, false)) = false := by rw [← hθ.snd_eq, θ.apply_symm_apply]
    simp only [pieceOf, hθ.snd_eq, hθ.opp, o.out_opp, h5, θ.apply_symm_apply] at h3 h4
    exact ⟨h3, h4⟩
  refine ⟨fun p => X (arcOf (e p)), isLabelling_cutOpen_iff.2 fun i hi => ?_, h1,
    fun k => absurd k.2 (by omega)⟩
  have h3 : X (arcOf (e (i + 1))) = X (arcOf (e i)) := by
    rw [(h2 i).1, (h2 i).2, arcOf_opp]
    simpa [θ.apply_symm_apply, hi] using hθ.isHead (θ.symm (i, false))
  refine ⟨h3, ?_⟩
  have hd := θ.apply_symm_apply (w.partner i, false)
  rw [(h2 (w.partner i)).1, (h2 (w.partner i)).2]
  generalize θ.symm (w.partner i, false) = d at hd
  have h4 := hX d (by simpa [hd, w.isHead_partner, hi] using (hθ.isHead d).symm)
    (by rw [← hθ.snd_eq, hd])
  have h5 : X (arcOf (P.rot d)) = X (arcOf (e i)) := by
    rw [← h1, pieceOf, hθ.rot, hd, w.partner_partner]
    split_ifs
    exacts [h3, rfl]
  rw [hθ.sign, hd, w.sign_partner, h5] at h4
  rw [mul_assoc, h4, zpow_neg, inv_mul_cancel_left]

/-- **The group of a classical long diagram** is the group of the diagram from which it is cut. -/
theorem IsPlacing.nonempty_mulEquiv (hθ : w.IsPlacing o θ)
    (hl : P.loops = if w.arrows = 0 then 1 else 0) :
    Nonempty (PresentedGroup (Set.range (cutOpen w).wirtingerRelator) ≃* LinkGroup P o) := by
  obtain ⟨X, hX, hX1, hX0⟩ := hθ.exists_isLabelling_arcs (cutOpen w).isLabelling_arcAt
  obtain ⟨y, hy, hy1, hy0⟩ := hθ.exists_isLabelling_cutOpen hl
    (homEquiv (LinkGroup P o) o (MonoidHom.id _)).2
  obtain ⟨φ, hφ⟩ := hy.exists_hom
  rw [length_word_cutOpen] at hφ
  let ψ := (homEquiv _ o).symm ⟨X, hX⟩
  have hψ (a : Arc P) : ψ (meridian o a) = X a :=
    congrFun (congrArg Subtype.val ((homEquiv _ o).apply_symm_apply ⟨X, hX⟩)) a
  refine ⟨φ.toMulEquiv ψ (PresentedGroup.ext fun a => ?_) (PresentedGroup.ext fun a => ?_)⟩
  · obtain ⟨p, hp, rfl⟩ : ∃ p ≤ 2 * w.arrows, (cutOpen w).arcAt p = a := by
      rcases a with _ | i
      · exact ⟨0, Nat.zero_le _, (cutOpen w).arcAt_zero⟩
      · refine ⟨_, ?_, (cutOpen w).arcAt_position_inr i⟩
        obtain ⟨k, -, -, hk, -⟩ := exists_tail i.2
        rw [hk]
        exact (w.partner k).2
    change ψ (φ _) = _
    rw [hφ p hp]
    obtain h0 | h0 := Nat.eq_zero_or_pos w.arrows
    · obtain rfl : p = 0 := by omega
      rw [hy0 ⟨0, by rw [hl, if_pos h0]; exact one_pos⟩]
      exact (hψ _).trans (hX0 _)
    · obtain ⟨d, rfl⟩ := exists_pieceOf_eq θ h0 hp
      rw [hy1]
      exact (hψ _).trans (hX1 _)
  · change φ (ψ (meridian o a)) = meridian o a
    rw [hψ]
    rcases a with q | k
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact ((congrArg φ (hX1 d)).trans (hφ _ (pieceOf_le θ d))).trans (hy1 d)
    · exact ((congrArg φ (hX0 k)).trans (hφ _ (Nat.zero_le _))).trans (hy0 k)

/-- The determinant of the long diagram of a knot of `ℝ³` is an Alexander polynomial of the knot. -/
theorem IsCutOf.isAlexanderPolynomial_alexander {G : GaussDiagramB 1} (hw : w.IsCutOf G)
    {D : PlaneDiagram 1} (hG : D.HasGaussDiagram G)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hD : D.IsDiagramOf K) :
    Alexander.IsAlexanderPolynomial K.complement (cutOpen w).alexander := by
  obtain ⟨P, o, hP⟩ := PD.exists_presents D
  obtain ⟨u, E, -⟩ := PD.IsDiagramOf.exists_meridianClasses (o := o) ⟨D, hP, hD⟩
  obtain ⟨L, -, hL⟩ := hD
  obtain ⟨comp, par, hm⟩ := hP
  obtain ⟨pt, h⟩ := GaussDiagramB.exists_gaussReadOff hG hL
  obtain ⟨e, -, hsgn, hnxt, hl⟩ :=
    (Reidemeister.gaussReadOff_of_isMarking hm hL).exists_equiv (fun i => L.periodic i) h
  obtain ⟨θ, hθ⟩ := hw.exists_isPlacing e (fun c => by rw [← hsgn c, decide_eq_true_iff]) fun q =>
    (Prod.ext_iff.1 (hnxt q)).elim fun h1 h2 => Prod.ext h1 (Bool.not_eq_eq_eq_not.1 h2)
  obtain ⟨f, hf, -⟩ := hw
  have h0 (i : Fin 1) : (G.circle i).length = 0 ↔ w.arrows = 0 := by
    rw [Subsingleton.elim i 0, hf, Cycle.length_coe, List.length_ofFn]
    omega
  obtain ⟨ε⟩ := hθ.nonempty_mulEquiv <| hl.symm.trans <| by
    simp only [h0]
    split_ifs with h1 <;> simp [h1]
  exact ⟨K.pathConnectedSpace_complement_euclidean, u,
    (cutOpen w).isAlexanderPolynomialOfGroup_alexander.congr
      (ε.trans ((groupEquiv o).symm.trans E.symm))⟩

end BasedGaussDiagram

/-- The Alexander polynomials of a knot of `ℝ³` are Alexander polynomials of its image in the
3-sphere. -/
theorem Alexander.IsAlexanderPolynomial.toSphere
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {Δ : LaurentPolynomial ℤ}
    (h : IsAlexanderPolynomial K.complement Δ) : IsAlexanderPolynomial K.toSphere.complement Δ := by
  obtain ⟨hK, x, hx⟩ := h
  have hc : (K.toSphere.complement : Set _) = (Knot.stereoInv '' K.carrier)ᶜ :=
    congrArg compl K.carrier_toSphere
  obtain ⟨hS, hiso⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_compl_stereoInv K.isCompact_carrier
    (isPathConnected_iff_pathConnectedSpace.2 hK)
  have hS' : PathConnectedSpace K.toSphere.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (hc ▸ hS)
  obtain ⟨y⟩ := hS'.nonempty
  obtain ⟨f⟩ := hiso x (Homeomorph.setCongr hc y)
  exact ⟨hS', y, IsAlexanderPolynomialOfGroup.congr ((MulEquiv.ofBijective
    (FundamentalGroup.map (Homeomorph.setCongr hc) y)
    (FundamentalGroup.map_homeomorph_bijective _ y)).trans f).symm hx⟩

namespace Published3.IsSignedGaussCode

variable {w w' : BasedGaussDiagram}
  {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Lee's theorem**: the determinant of the long w-knot diagram that is cut from a diagram of a
knot is the normalised Alexander polynomial of the knot. -/
theorem isNormalizedAlexanderPolynomial_alexander (h : IsSignedGaussCode w K) :
    Alexander.IsNormalizedAlexanderPolynomial K.complement (cutOpen w).alexander := by
  obtain ⟨D, G, ⟨L, hD, hK⟩, hG, hw⟩ := h
  obtain ⟨f, -, -, hf⟩ := hK.ambientIsotopic_carrier
  let e : L.toSphere.complement ≃ₜ K.complement := (f 1).subtype fun x => not_congr <| by
    rw [← hf]
    exact (f 1).injective.mem_set_image.symm
  have hA := (Alexander.isAlexanderPolynomial_iff_of_homeomorph e _).1
    (hw.isAlexanderPolynomial_alexander hG hD).toSphere
  obtain ⟨j, hj⟩ := hA.exists_invert_eq_of_knot
  exact ⟨hA, (cutOpen w).invert_alexander_eq hj, (cutOpen w).eval₂_one_alexander⟩

/-- **The expansion of classical knots.** The expansions of two classical long knots agree modulo
the arrow exactly if the knots have the same normalised Alexander polynomial. -/
theorem exists_expansion_sub_eq_arrow_mul_iff (h : IsSignedGaussCode w K)
    (h' : IsSignedGaussCode w' K') :
    (∃ u, (cutOpen w).expansion - (cutOpen w').expansion =
        WKnot.ArrowSpace.Completion.arrow * u) ↔
      ∃ Δ, Alexander.IsNormalizedAlexanderPolynomial K.complement Δ ∧
        Alexander.IsNormalizedAlexanderPolynomial K'.complement Δ := by
  have h1 := h.isNormalizedAlexanderPolynomial_alexander
  have h2 := h'.isNormalizedAlexanderPolynomial_alexander
  rw [WKnot.LongGaussDiagram.exists_expansion_sub_eq_arrow_mul_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, ⟨h1.1.of_associated ⟨(LaurentPolynomial.isUnit_T n).unit, by
      rw [hn, mul_comm, IsUnit.unit_spec]⟩, h2.2⟩, h2⟩
  · rintro ⟨Δ, h3, h4⟩
    refine ⟨0, ?_⟩
    rw [LaurentPolynomial.T_zero, one_mul,
      (Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized K).unique h1 h3]
    exact (Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized K').unique h2 h4

end Published3.IsSignedGaussCode
