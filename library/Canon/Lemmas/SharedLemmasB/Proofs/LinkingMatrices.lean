/-
The linking matrix of a framed link in space and the linking matrix of a link with framings.
-/
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Lemmas.SharedLemmasB.LinkPatternClasses
import Canon.Lemmas.SharedLemmasB.Proofs.DiskLinking
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.MilnorSublink
import Canon.Lemmas.Topology.AnnulusEdges
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

/-!
# Linking matrices

The library has the linking matrix twice.  `Knot.Link.linkingMatrix L f` belongs to a smooth link
in the sphere with integers as framings; off the diagonal it has the linking numbers by the
integral of Gauss.  `FramedLink.IsLinkingMatrix F Λ` belongs to a framed link given by closed tubes
in `ℝ × ℝ × ℝ`; its entries count passages through immersed discs.  A tubular neighbourhood of a
smooth link cuts out a framed link, and a linking matrix of the framed link is the linking matrix of
the link with the framings of the tube.

* `SharedLemmasB.curveLinkingNumber_eq_of_homotopies`: closed curves that move in disjoint sets keep
  their linking number.
* `SharedLemmasB.tubeFramedLink`: the framed link of a tubular neighbourhood.
* `SharedLemmasB.eq_linkingNumber_of_isFramingNumber`: its framing numbers are the linking numbers of
  the components with their parallels.
* `SharedLemmasB.eq_linkingMatrix_of_isLinkingMatrix`: the two matrices agree.
-/

open Set unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

/-- Closed curves that move in two disjoint sets keep their linking number: the curve `α` moves in
`U` to `α'` and the curve `β` in `V` to `β'`, both continuously, and `U` does not meet `V`. -/
theorem curveLinkingNumber_eq_of_homotopies {α α' β β' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hα : ContDiff ℝ 1 α) (hα' : ContDiff ℝ 1 α') (hβ : ContDiff ℝ 1 β) (hβ' : ContDiff ℝ 1 β')
    (hpα : Function.Periodic α (2 * Real.pi)) (hpβ' : Function.Periodic β' (2 * Real.pi))
    {U V : Set (EuclideanSpace ℝ (Fin 3))} (hUV : Disjoint U V)
    (F G : C(I × Circle, EuclideanSpace ℝ (Fin 3))) (hF : ∀ p, F p ∈ U) (hG : ∀ p, G p ∈ V)
    (hF0 : ∀ t, F (0, Circle.exp t) = α t) (hF1 : ∀ t, F (1, Circle.exp t) = α' t)
    (hG0 : ∀ t, G (0, Circle.exp t) = β t) (hG1 : ∀ t, G (1, Circle.exp t) = β' t) :
    Knot.curveLinkingNumber α β = Knot.curveLinkingNumber α' β' := by
  have hFG : ∀ p q, F p ≠ G q := fun p q h => disjoint_left.1 hUV (hF p) (h ▸ hG q)
  have hαG : ∀ q, G q ∉ range α := fun q ⟨t, ht⟩ => hFG (0, Circle.exp t) q ((hF0 t).trans ht)
  have hβF : ∀ q, F q ∉ range β' := fun q ⟨t, ht⟩ =>
    hFG q (1, Circle.exp t) ((hG1 t).trans ht).symm
  let ends (K : C(I × Circle, EuclideanSpace ℝ (Fin 3))) (i : I) :
      C(Circle, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => K (i, z), by fun_prop⟩
  have e1 : Knot.curveLinkingNumber α β = Knot.curveLinkingNumber α β' :=
    (Knot.curveLinkingNumber_eq_linkingWith hα hpα hβ (ends G 0) (fun _ => hαG _) hG0).trans
      ((Knot.linkingWith_eq_of_homotopy hα hpα (fun _ => hαG _) (fun _ => hαG _) G hαG
        (fun _ => rfl) fun _ => rfl).trans
        (Knot.curveLinkingNumber_eq_linkingWith hα hpα hβ' (ends G 1) (fun _ => hαG _) hG1).symm)
  have e2 : Knot.curveLinkingNumber β' α = Knot.curveLinkingNumber β' α' :=
    (Knot.curveLinkingNumber_eq_linkingWith hβ' hpβ' hα (ends F 0) (fun _ => hβF _) hF0).trans
      ((Knot.linkingWith_eq_of_homotopy hβ' hpβ' (fun _ => hβF _) (fun _ => hβF _) F hβF
        (fun _ => rfl) fun _ => rfl).trans
        (Knot.curveLinkingNumber_eq_linkingWith hβ' hpβ' hα' (ends F 1) (fun _ => hβF _) hF1).symm)
  have e3 : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 γ → (∀ t, ∃ p, F p = γ t) →
      Knot.curveLinkingNumber γ β' = Knot.curveLinkingNumber β' γ := fun {γ} hγ h => by
    rw [Knot.curveLinkingNumber, Knot.linkingIntegral_symm hγ hβ' fun s t h' => ?_]
    · rfl
    · obtain ⟨p, hp⟩ := h s
      exact hβF p ⟨t, (hp.trans h').symm⟩
  rw [e1, e3 hα fun t => ⟨_, hF0 t⟩, e2, e3 hα' fun t => ⟨_, hF1 t⟩]

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The point of `ℝ³` with given coordinates. -/
def ofCoords : C(ℝ × ℝ × ℝ, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun p => !₂[p.1, p.2.1, p.2.2], by fun_prop⟩

/-- The coordinates of the point with given coordinates. -/
theorem coords3_ofCoords (p : ℝ × ℝ × ℝ) : Knot.coords3 (ofCoords p) = p := rfl

/-- The point with the coordinates of a point. -/
theorem ofCoords_coords3 (x : EuclideanSpace ℝ (Fin 3)) : ofCoords (Knot.coords3 x) = x :=
  Knot.coords3_injective rfl

/-- The framed link that a tubular neighbourhood of a smooth link in space cuts out: the tubes are
those of the neighbourhood, over a square in the complex plane around zero. -/
def tubeFramedLink (T : Knot.Tube L) : _root_.FramedLink (ℝ × ℝ × ℝ) where
  ι := Fin n
  toFun k := ⟨fun x => Knot.coords3 (tubeMap T (k, x.1,
      Complex.equivRealProdCLM.symm ((x.2.1 : ℝ) - 1 / 2, (x.2.2 : ℝ) - 1 / 2))), by fun_prop⟩
  injective := by
    rintro ⟨k, z, s, u⟩ ⟨k', z', s', u'⟩ h
    have h1 := tubeMap_injective T (Knot.coords3_injective h)
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h1
    obtain ⟨hk, hz, hs, hu⟩ := h1
    rw [hk, hz, Subtype.ext (by linarith : (s : ℝ) = s'), Subtype.ext (by linarith : (u : ℝ) = u')]

/-- The band of the framed link of a tube lies over the segment from `-1/4` to `1/4`. -/
theorem ribbonMap_tubeFramedLink (T : Knot.Tube L) (k : Fin n) (z : Circle) (s : I) :
    (tubeFramedLink T).ribbonMap (k, z, s) =
      Knot.coords3 (tubeMap T (k, z, (((2 * (s : ℝ) - 1) / 4 : ℝ) : ℂ))) := by
  show Knot.coords3 (tubeMap T (k, z, _)) = _
  congr 4
  refine Complex.ext ?_ ?_
  · show (1 + 2 * (s : ℝ)) / 4 - 1 / 2 = _
    rw [Complex.ofReal_re]
    ring
  · show (1 / 2 : ℝ) - 1 / 2 = _
    rw [Complex.ofReal_im]
    ring

/-- The map of a tube at a point of the circle. -/
theorem tubeMap_exp (T : Knot.Tube L) (k : Fin n) (t : ℝ) (w : ℂ) :
    tubeMap T (k, Circle.exp t, w) = T k (t, w) := T.apply_arg_exp k t w

/-- Off the diagonal, a linking matrix of the framed link of a tube has the linking numbers of the
components. -/
theorem eq_curveLinkingNumber_of_isLinkingMatrix (T : Knot.Tube L) {Λ : Matrix (Fin n) (Fin n) ℤ}
    (h : (tubeFramedLink T).IsLinkingMatrix Λ) {j k : Fin n} (hjk : j ≠ k) :
    Λ j k = Knot.curveLinkingNumber (L j) (L k) := by
  obtain ⟨K, K', hlk, -, ⟨H, H0, H1, Hr⟩, -, H', H0', H1', Hr'⟩ := h.2 j k hjk
  rw [← curveLinkingNumber_eq_of_isLinkingNumber hlk]
  have hU : Disjoint {x | Knot.coords3 x ∈ range fun p : Circle × I =>
      (tubeFramedLink T).ribbonMap (j, p)} {x | Knot.coords3 x ∈ range fun p : Circle × I =>
      (tubeFramedLink T).ribbonMap (k, p)} := by
    rw [disjoint_left]
    rintro x ⟨⟨z, s⟩, hp⟩ ⟨⟨z', s'⟩, hq⟩
    have h1 := hp.trans hq.symm
    simp only [ribbonMap_tubeFramedLink] at h1
    exact hjk (congrArg Prod.fst (tubeMap_injective T (Knot.coords3_injective h1)))
  have hcore : ∀ (i : Fin n) (t : ℝ), ofCoords ((tubeFramedLink T).toFun i (Circle.exp t,
      ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)) = L i t :=
      fun i t => by
    show ofCoords (Knot.coords3 (tubeMap T (i, Circle.exp t, _))) = _
    rw [ofCoords_coords3, tubeMap_exp, ← T.core i t]
    congr 2
    exact Complex.ext (sub_self _) (sub_self _)
  exact curveLinkingNumber_eq_of_homotopies (K.contDiff'.of_le ENat.LEInfty.out)
    ((L.contDiff j).of_le ENat.LEInfty.out) (K'.contDiff'.of_le ENat.LEInfty.out)
    ((L.contDiff k).of_le ENat.LEInfty.out) (fun t => by rw [Circle.periodic_exp]) (L.periodic k)
    hU (ofCoords.comp H) (ofCoords.comp H') (fun p => Hr (mem_range_self p))
    (fun p => Hr' (mem_range_self p)) (fun t => (congrArg ofCoords (H0 _)).trans
      (ofCoords_coords3 _)) (fun t => (congrArg ofCoords (H1 _)).trans (hcore j t))
    (fun t => (congrArg ofCoords (H0' _)).trans (ofCoords_coords3 _))
    fun t => (congrArg ofCoords (H1' _)).trans (hcore k t)

/-- The curve that runs along a tube at the place `w` of the disc. -/
def tubeCurve (T : Knot.Tube L) (k : Fin n) (w : ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := T k (t, w)

/-- The curves along a tube are smooth. -/
theorem contDiff_tubeCurve (T : Knot.Tube L) (k : Fin n) (w : ℂ) : ContDiff ℝ ∞ (tubeCurve T k w) :=
  (T.contDiff_apply k).comp (contDiff_id.prodMk contDiff_const)

/-- The linking number of two curves along a tube, over the real axis of the disc, does not depend
on their places as long as the first lies to the left. -/
theorem linkingIntegral_tubeCurve (T : Knot.Tube L) (k : Fin n) {w w' v v' : ℝ} (h : w < w')
    (h' : v < v') : Knot.linkingIntegral (tubeCurve T k w) (tubeCurve T k w') =
      Knot.linkingIntegral (tubeCurve T k v) (tubeCurve T k v') := by
  have hs : ∀ a b : ℝ, ContDiff ℝ 2 fun p : ℝ × ℝ =>
      tubeCurve T k (((1 - p.1) * a + p.1 * b : ℝ) : ℂ) p.2 := fun a b => by
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => (1 - p.1) * a + p.1 * b := by fun_prop
    exact ((T.contDiff_apply k).of_le ENat.LEInfty.out).comp (contDiff_snd.prodMk
      (Complex.ofRealCLM.contDiff.comp h1))
  have key := Knot.linkingIntegral_eq_of_disjoint_on_uIcc
    (g₁ := fun u => tubeCurve T k (((1 - u) * w + u * v : ℝ) : ℂ))
    (g₂ := fun u => tubeCurve T k (((1 - u) * w' + u * v' : ℝ) : ℂ)) (u := 0) (u' := 1) (hs w v)
    (hs w' v') (fun _ s => T.periodic k s _) (fun _ s => T.periodic k s _) fun u hu s t e => by
      rw [uIcc_of_le zero_le_one] at hu
      have h1 : (1 - u) * w + u * v = (1 - u) * w' + u * v' := by exact_mod_cast (T.injective e).2.1
      rcases hu.1.eq_or_lt with rfl | h0
      · linarith
      · nlinarith [mul_lt_mul_of_pos_left h' h0, mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hu.2)]
  simpa using key

/-- A closed curve that winds `d` times along a tube at the place `w` of the disc, with angle `θ`,
can be moved there to the curve that does so at constant speed. -/
theorem exists_homotopy_tubeCurve (T : Knot.Tube L) (k : Fin n) (w : ℂ) {θ : ℝ → ℝ}
    (hθ : Continuous θ) {d : ℤ} (hd : ∀ s, θ (s + 1) = θ s + d) :
    ∃ F : C(I × Circle, EuclideanSpace ℝ (Fin 3)), (∀ p, F p ∈ range (tubeCurve T k w)) ∧
      (∀ t, F (0, Circle.exp t) = tubeCurve T k w (2 * Real.pi * θ (t / (2 * Real.pi)))) ∧
      ∀ t, F (1, Circle.exp t) = tubeCurve T k w (d * t) := by
  have hπ := Real.two_pi_pos.ne'
  set G : I × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => tubeCurve T k w
    ((1 - q.1) * (2 * Real.pi * θ (q.2 / (2 * Real.pi))) + q.1 * (d * q.2)) with hG
  have hGc : Continuous G := (contDiff_tubeCurve T k w).continuous.comp (by fun_prop)
  have hp : ∀ s, Function.Periodic (fun t => G (s, t)) (2 * Real.pi) := fun s t => by
    have h1 : θ ((t + 2 * Real.pi) / (2 * Real.pi)) = θ (t / (2 * Real.pi)) + d := by
      rw [← hd, add_div, div_self hπ]
    simp only [hG, h1]
    refine Eq.trans (congrArg (tubeCurve T k w) ?_) (T.apply_add_int_mul k _ d w)
    ring
  refine ⟨⟨fun q => G (q.1, Complex.arg q.2), Knot.continuous_apply_arg hGc hp⟩,
    fun p => mem_range_self _, fun t => ?_, fun t => ?_⟩
  · refine (Knot.apply_arg_exp_eq (hp 0) t).trans ?_
    simp [hG]
  · refine (Knot.apply_arg_exp_eq (hp 1) t).trans ?_
    simp [hG]

/-- The map of a knotted band is continuous. -/
theorem continuous_knottedBand (b : KnottedBand) : Continuous b.toFun := by
  have h1 := Knot.continuous_apply_arg (S := ℝ) (G := fun q => b.toFun (Circle.exp q.2, q.1))
    (b.contDiff'.continuous.comp continuous_swap) fun s t => by
      show b.toFun (Circle.exp (t + 2 * Real.pi), s) = _
      rw [Circle.periodic_exp]
  simp only [Circle.exp_arg] at h1
  exact h1.comp continuous_swap

/-- The levels of a knotted band are smooth curves. -/
theorem contDiff_level (b : KnottedBand) (u : ℝ) :
    ContDiff ℝ 1 fun t => b.toFun (Circle.exp t, u) :=
  (b.contDiff'.comp (contDiff_id.prodMk contDiff_const)).of_le ENat.LEInfty.out

/-- The levels of a knotted band are closed curves. -/
theorem periodic_level (b : KnottedBand) (u : ℝ) :
    Function.Periodic (fun t => b.toFun (Circle.exp t, u)) (2 * Real.pi) :=
  fun t => by simp only [Circle.periodic_exp t]

/-- The self-linking number of a knotted band is the linking number of its two edges. -/
theorem curveLinkingNumber_edges {b : KnottedBand} {m : ℤ} (hb : b.IsSelfLinkingNumber m) :
    Knot.curveLinkingNumber (fun t => b.toFun (Circle.exp t, 0))
      (fun t => b.toFun (Circle.exp t, 1)) = m := by
  have hbc := continuous_knottedBand b
  have h1 := curveLinkingNumber_eq_of_isLinkingNumber (A := b.core) (B := b.pushoff) hb
  have e1 : (fun t => b.core (Circle.exp t)) = fun t => b.toFun (Circle.exp t, 1 / 2) := rfl
  have e2 : (fun t => b.pushoff (Circle.exp t)) = fun t => b.toFun (Circle.exp t, 1) := rfl
  rw [← h1, e1, e2]
  refine curveLinkingNumber_eq_of_homotopies (contDiff_level b _) (contDiff_level b _)
    (contDiff_level b _) (contDiff_level b _) (periodic_level b _) (periodic_level b _)
    (U := b.toFun '' (univ ×ˢ Icc 0 (1 / 2))) (V := b.toFun '' (univ ×ˢ {1})) ?_
    ⟨fun q => b.toFun (q.2, q.1 / 2), by fun_prop⟩ ⟨fun q => b.toFun (q.2, 1), by fun_prop⟩
    (fun q => mem_image_of_mem _ ⟨mem_univ _, ?_⟩) (fun q => mem_image_of_mem _ ⟨mem_univ _, rfl⟩)
    (fun t => by simp) (fun t => by simp) (fun t => rfl) fun t => rfl
  · rw [disjoint_left]
    rintro _ ⟨⟨z, u⟩, ⟨-, hu⟩, rfl⟩ ⟨⟨z', u'⟩, ⟨-, hu'⟩, h⟩
    have h3 : u ≤ 1 / 2 := hu.2
    have h4 : u' = 1 := hu'
    have h2 : u' = u := congrArg Prod.snd (b.injOn' ⟨mem_univ _, by constructor <;> linarith⟩
      ⟨mem_univ _, hu.1, by linarith⟩ h)
    linarith
  · exact ⟨div_nonneg q.1.2.1 zero_le_two, div_le_div_of_nonneg_right q.1.2.2 zero_le_two⟩

/-- The edges of a knotted band that covers the band of a tube run along the tube: once, in one
direction, at the two ends of the segment over which the band of the tube lies. -/
theorem exists_edge_angles (T : Knot.Tube L) {k : Fin n} {b : KnottedBand}
    (hr : (fun p : Circle × ℝ => (b.toFun p 0, b.toFun p 1, b.toFun p 2)) '' (univ ×ˢ Icc 0 1) =
      range fun p : Circle × I => (tubeFramedLink T).ribbonMap (k, p)) :
    ∃ (τ : ℝ) (d : ℤ) (θ θ' : ℝ → ℝ), (τ = 1 ∨ τ = -1) ∧ (d = 1 ∨ d = -1) ∧ Continuous θ ∧
      Continuous θ' ∧ (∀ s, θ (s + 1) = θ s + d) ∧ (∀ s, θ' (s + 1) = θ' s + d) ∧
      (∀ t, b.toFun (Circle.exp t, 1) =
        tubeCurve T k ((τ / 4 : ℝ) : ℂ) (2 * Real.pi * θ (t / (2 * Real.pi)))) ∧
      ∀ t, b.toFun (Circle.exp t, 0) =
        tubeCurve T k ((-τ / 4 : ℝ) : ℂ) (2 * Real.pi * θ' (t / (2 * Real.pi))) := by
  have hπ := Real.two_pi_pos.ne'
  have hbc := continuous_knottedBand b
  let β : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x => b.toFun (x.1, ((x.2 : ℝ) + 1) / 2), by fun_prop⟩
  let R : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x => tubeMap T (k, x.1, (((x.2 : ℝ) / 4 : ℝ) : ℂ)), by fun_prop⟩
  have hβ : Function.Injective β := by
    rintro ⟨z, s⟩ ⟨z', s'⟩ h
    have h1 := b.injOn' ⟨mem_univ _, by constructor <;> linarith [s.2.1, s.2.2]⟩
      ⟨mem_univ _, by constructor <;> linarith [s'.2.1, s'.2.2]⟩ h
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (Subtype.ext (by linarith [h1.2]))
  have hR : Function.Injective R := by
    rintro ⟨z, s⟩ ⟨z', s'⟩ h
    have h1 := tubeMap_injective T h
    simp only [Prod.mk.injEq, Complex.ofReal_inj, true_and] at h1
    exact Prod.ext h1.1 (Subtype.ext (by linarith [h1.2]))
  have hsub : range β ⊆ range R := by
    rintro _ ⟨⟨z, s⟩, rfl⟩
    obtain ⟨⟨z', u⟩, hu⟩ := hr.subset ⟨(z, ((s : ℝ) + 1) / 2), ⟨mem_univ _, by
      constructor <;> linarith [s.2.1, s.2.2]⟩, rfl⟩
    simp only [ribbonMap_tubeFramedLink] at hu
    exact ⟨(z', ⟨2 * u - 1, by constructor <;> linarith [u.2.1, u.2.2]⟩),
      Knot.coords3_injective hu⟩
  have hsup : range R ⊆ range β := by
    rintro _ ⟨⟨z, s⟩, rfl⟩
    obtain ⟨⟨z', u⟩, ⟨-, hu⟩, hu'⟩ := hr.superset ⟨(z, ⟨((s : ℝ) + 1) / 2, by
      constructor <;> linarith [s.2.1, s.2.2]⟩), rfl⟩
    simp only [ribbonMap_tubeFramedLink] at hu'
    refine ⟨(z', ⟨2 * u - 1, by constructor <;> linarith [hu.1, hu.2]⟩),
      Knot.coords3_injective (Eq.trans ?_ (hu'.trans ?_))⟩
    · show Knot.coords3 (b.toFun (z', (2 * u - 1 + 1) / 2)) = Knot.coords3 (b.toFun (z', u))
      congr 3
      ring
    · show Knot.coords3 (tubeMap T _) = Knot.coords3 (tubeMap T _)
      congr 5
      ring
  obtain ⟨f, hf⟩ := AnnulusCore.exists_transition β R hR hsub
  obtain ⟨g, hg⟩ := AnnulusCore.exists_transition R β hβ hsup
  obtain ⟨τ, d, θp, θm, hτ, hd, hcp, hcm, hdp, hdm, hp, hm⟩ :=
    AnnulusCore.exists_boundary_lifts (h := f) (h' := g) (fun a => hβ (by rw [hg, hf]))
      fun a => hR (by rw [hf, hg])
  -- the edges of the band run along the tube
  have hpt : ∀ t x : ℝ, AnnulusCore.point (t / (2 * Real.pi), x) =
      (Circle.exp t, AnnulusCore.clamp x) := fun t x => by
    rw [AnnulusCore.point, mul_div_cancel₀ _ hπ]
  have hcl : ∀ x : ℝ, x = 1 ∨ x = -1 → (AnnulusCore.clamp x : ℝ) = x := fun x hx => by
    rw [AnnulusCore.clamp_of_mem (by rcases hx with rfl | rfl <;> constructor <;> norm_num)]
  have hedge : ∀ (x y : ℝ) (θ : ℝ → ℝ), (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
      (∀ s, f (AnnulusCore.point (s, x)) = AnnulusCore.point (θ s, y)) → ∀ t,
      b.toFun (Circle.exp t, (x + 1) / 2) =
        tubeCurve T k ((y / 4 : ℝ) : ℂ) (2 * Real.pi * θ (t / (2 * Real.pi))) := by
    intro x y θ hx hy h t
    have h1 := hf (AnnulusCore.point (t / (2 * Real.pi), x))
    rw [h, hpt] at h1
    have h2 : tubeMap T (k, Circle.exp (2 * Real.pi * θ (t / (2 * Real.pi))),
        (((AnnulusCore.clamp y : ℝ) / 4 : ℝ) : ℂ)) =
        b.toFun (Circle.exp t, ((AnnulusCore.clamp x : ℝ) + 1) / 2) := h1
    rw [hcl x hx, hcl y hy, tubeMap_exp] at h2
    exact h2.symm
  have hτ' : -τ = 1 ∨ -τ = -1 := by rcases hτ with rfl | rfl <;> norm_num
  refine ⟨τ, d, θp, θm, hτ, hd, hcp, hcm, hdp, hdm, fun t => ?_, fun t => ?_⟩
  · simpa using hedge 1 τ θp (Or.inl rfl) hτ hp t
  · simpa using hedge (-1) (-τ) θm (Or.inr rfl) hτ' hm t

/-- A framing number of a component of the framed link of a tube is the linking number of the
component with its parallel. -/
theorem eq_linkingNumber_of_isFramingNumber (T : Knot.Tube L) {k : Fin n} {m : ℤ}
    (h : (tubeFramedLink T).IsFramingNumber k m) : m = (T.corePair k).linkingNumber 0 1 := by
  obtain ⟨b, hb, hr⟩ := h
  obtain ⟨τ, d, θ, θ', hτ, hd, hc, hc', hθ, hθ', e1, e0⟩ := exists_edge_angles T hr
  obtain ⟨F, hF, hF0, hF1⟩ := exists_homotopy_tubeCurve T k ((-τ / 4 : ℝ) : ℂ) hc' hθ'
  obtain ⟨G, hG, hG0, hG1⟩ := exists_homotopy_tubeCurve T k ((τ / 4 : ℝ) : ℂ) hc hθ
  have hs : ∀ w, ContDiff ℝ 1 fun t => tubeCurve T k w (d * t) := fun w =>
    ((contDiff_tubeCurve T k w).of_le ENat.LEInfty.out).comp (by fun_prop)
  have key := curveLinkingNumber_eq_of_homotopies (contDiff_level b 0) (hs ((-τ / 4 : ℝ) : ℂ))
    (contDiff_level b 1) (hs ((τ / 4 : ℝ) : ℂ)) (periodic_level b 0) (fun t => by
      rw [mul_add]
      exact T.apply_add_int_mul k _ d _) (by
      rw [disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨t', h⟩
      have h1 : τ / 4 = -τ / 4 := by exact_mod_cast (T.injective h).2.1
      rcases hτ with rfl | rfl <;> norm_num at h1) F G hF hG
    (fun t => (hF0 t).trans (e0 t).symm) hF1 (fun t => (hG0 t).trans (e1 t).symm) hG1
  rw [← curveLinkingNumber_edges hb, key]
  -- both curves may be run through in the direction of the tube
  have h1 : ∀ w w' : ℂ, Knot.linkingIntegral (fun t => tubeCurve T k w (d * t))
      (fun t => tubeCurve T k w' (d * t)) = Knot.linkingIntegral (tubeCurve T k w)
        (tubeCurve T k w') := fun w w' => by
    rcases hd with rfl | rfl
    · simp
    · simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [Knot.linkingIntegral_comp_neg_left _ fun t => T.periodic k t w,
        Knot.linkingIntegral_comp_neg_right _ fun t => T.periodic k t w', neg_neg]
  have h2 : Knot.linkingIntegral (tubeCurve T k ((-τ / 4 : ℝ) : ℂ))
      (tubeCurve T k ((τ / 4 : ℝ) : ℂ)) = Knot.linkingIntegral (tubeCurve T k ((0 : ℝ) : ℂ))
        (tubeCurve T k ((1 : ℝ) : ℂ)) := by
    rcases hτ with rfl | rfl
    · exact linkingIntegral_tubeCurve T k (by norm_num) one_pos
    · rw [Knot.linkingIntegral_symm ((contDiff_tubeCurve T k _).of_le ENat.LEInfty.out)
        ((contDiff_tubeCurve T k _).of_le ENat.LEInfty.out) fun s t h => ?_]
      · exact linkingIntegral_tubeCurve T k (by norm_num) one_pos
      · have h3 : (- -1 / 4 : ℝ) = -1 / 4 := by exact_mod_cast (T.injective h).2.1
        norm_num at h3
  have h3 : T.corePair k 0 = tubeCurve T k ((0 : ℝ) : ℂ) := funext fun t => by
    simp [Knot.Tube.corePair, tubeCurve]
  have h4 : T.corePair k 1 = tubeCurve T k ((1 : ℝ) : ℂ) := funext fun t => by
    simp [Knot.Tube.corePair, tubeCurve]
  rw [Knot.Link.linkingNumber, if_neg (by decide), h3, h4, Knot.curveLinkingNumber,
    Knot.curveLinkingNumber, h1, h2]

/-- **The two linking matrices agree.**  Let `T` be a tubular neighbourhood of a smooth link `L` in
space.  A linking matrix of the framed link that `T` cuts out is the linking matrix of `L`, seen in
the sphere, whose framings are the linking numbers of the components with their parallels. -/
theorem eq_linkingMatrix_of_isLinkingMatrix (T : Knot.Tube L) {Λ : Matrix (Fin n) (Fin n) ℤ}
    (h : (tubeFramedLink T).IsLinkingMatrix Λ) :
    Λ = L.toSphere.linkingMatrix fun i => (T.corePair i).linkingNumber 0 1 := by
  ext j k
  rw [Knot.Link.linkingMatrix, Matrix.of_apply]
  split_ifs with hjk
  · subst hjk
    exact eq_linkingNumber_of_isFramingNumber T (h.1 j)
  · rw [eq_curveLinkingNumber_of_isLinkingMatrix T h hjk, Knot.Link.sphereLinkingNumber_toSphere,
      Knot.Link.linkingNumber, if_neg hjk]

end SharedLemmasB
