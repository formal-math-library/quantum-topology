/-
The framings of the results of the surgeries along subfamilies of Y-graphs.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.MemberTurn
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.MeridianLoop
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.Bracket

/-!
# The framings of an alternating sum

A framing of the manifold gives framings of all results of surgeries along subfamilies of the
Y-graphs: near each surgered member it is turned by the map of that member, and over each new
solid torus it is extended by one field, the same for every subfamily.  So the framings of two
subfamilies agree on the pieces where these have the same members.

## Main definitions and results

* `Manifold3.KKT.MemberTurns`: the maps and the fields.
* `Manifold3.KKT.exists_memberTurns`: they exist.
* `Manifold3.KKT.MemberTurns.framing`: the framing of a subfamily.
* `Manifold3.KKT.MemberTurns.isStandardAtInfinity_framing`: it is standard at infinity.
* `Manifold3.KKT.MemberTurns.framing_map`, `Manifold3.KKT.MemberTurns.framing_transfer`: it is
  local.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Function Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold3.KKT

open Manifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}

/-- For each member a compact support and a map to the circle which is one outside it, and for
each component a field by which the framing turned by that map extends over the new solid
torus. -/
structure MemberTurns (κ : ∀ i, Fin (S i).numEdges × Bool → V₃ → M.carrier)
    (U : Fin d → Set M.carrier) (τ : (p : M.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) where
  /-- The support of a member. -/
  support : Fin d → Set M.carrier
  /-- The map of a member. -/
  turn : Fin d → M.carrier → ℂ
  /-- The field of a component. -/
  field : memberCores S → V₃ → V₃ →L[ℝ] V₃
  /-- The supports are compact. -/
  isCompact_support : ∀ i, IsCompact (support i)
  /-- The supports lie in the neighbourhoods. -/
  support_subset : ∀ i, support i ⊆ U i
  /-- The closed solid tori lie in the supports. -/
  tube_mem : ∀ (p : memberCores S) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → memberTubes κ p (t, w) ∈ support p.1
  /-- The maps have modulus one. -/
  norm_turn : ∀ i x, ‖turn i x‖ = 1
  /-- The maps are one outside the supports. -/
  turn_eq_one : ∀ i, ∀ x ∉ support i, turn i x = 1
  /-- The maps are smooth off the cores of the member. -/
  contMDiffAt_turn : ∀ i x, (∀ c t, κ i c (t, 0) ≠ x) →
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (turn i) x
  /-- The fields extend the turned framing. -/
  isTubeExtension : ∀ p : memberCores S,
    IsTubeExtension (memberTubes κ p) (turnFraming τ (turn p.1)) (1 / 2) (field p)

variable {κ : ∀ i, Fin (S i).numEdges × Bool → V₃ → M.carrier} {U : Fin d → Set M.carrier}
  {τ : (p : M.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **Maps and fields exist** on the supports of the members for every positive framing of the
neighbourhoods; the result of the surgery along each member alone is given. -/
theorem exists_memberTurns (hY : ∀ i, (S i).IsYGraph) {K : Fin d → Set M.carrier}
    (hK : ∀ i, IsMemberSupport (S i) (U i) (κ i) (K i))
    (hG : ∀ i, ∃ N : BordismB.ClosedOrientedManifold 3, Nonempty (ParallelGluing M.orientation
      (memberTubes κ) (memberSet S {i}) N.orientation))
    {V : Set M.carrier} (hV : IsOpen V) (hUV : ∀ i, U i ⊆ V)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) V)
    (hpos : ∀ x ∈ V, _root_.Orientation.map (Fin (finrank ℝ E₃)) (τ x)
      ((Orientation.euclidean 3).toFun 0) = M.orientation.toFun x) :
    ∃ D : MemberTurns κ U τ, D.support = K := by
  choose hUo hKc hKU htube using fun i => (hK i).spec
  choose Φ hnorm hone hsmooth hpar using fun i =>
    exists_memberTurn (hY i) (hK i) hV (hUV i) hτ hpos (r := 1 / 4) (by norm_num) (by norm_num)
  have hF : ∀ p : memberCores S, ∃ F,
      IsTubeExtension (memberTubes κ p) (turnFraming τ (Φ p.1)) (1 / 2) F := fun p => by
    obtain ⟨N, ⟨G⟩⟩ := hG p.1
    have hc : p ∈ memberSet S {p.1} := mem_memberSet.2 (Finset.mem_singleton_self _)
    have hV' : IsOpen (V \ coresOn (memberTubes κ) (memberSet S {p.1})) :=
      hV.sdiff G.isClosed_cores
    have hτ' := hτ.mono (sdiff_subset (t := coresOn (memberTubes κ) (memberSet S {p.1})))
    have hpos' : ∀ x ∈ V \ coresOn (memberTubes κ) (memberSet S {p.1}),
        _root_.Orientation.map (Fin (finrank ℝ E₃)) (τ x) ((Orientation.euclidean 3).toFun 0) =
          M.orientation.toFun x := fun x hx => hpos x hx.1
    have hmem : ∀ θ : ℝ, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
        memberTubes κ p (θ, z) ∈ V \ coresOn (memberTubes κ) (memberSet S {p.1}) :=
      fun θ z hz hz1 => ⟨hUV _ (hKU _ (htube p.1 p.2 θ z hz1.le)), G.old_notMem p hc θ z hz⟩
    have hΦ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (Φ p.1)
        (V \ coresOn (memberTubes κ) (memberSet S {p.1})) := fun x hx =>
      (hsmooth p.1 x fun c t e => hx.2 (mem_coresOn.2
        ⟨⟨p.1, c⟩, mem_memberSet.2 (Finset.mem_singleton_self _), t, e⟩)).contMDiffWithinAt
    obtain ⟨A, hA⟩ := G.exists_coefficientLoop hV' hτ' hpos' hc (r := 1 / 4) (by norm_num)
      fun θ => hmem θ _ (by norm_num) (by rw [Complex.norm_real]; norm_num)
    obtain ⟨v, hv, hvA⟩ := hpar p.1 p.2 A hA
    refine G.exists_isTubeExtension_of_parity hV' hτ' hpos' hΦ
      (fun x _ e => by simpa [e] using hnorm p.1 x) hc hmem (by norm_num) (by norm_num) A
      (fun z => ?_) v (fun z => ?_) hvA
    · rw [hA z]; norm_num
    · rw [hv z]; norm_num [memberTubes]
  choose F hF using hF
  exact ⟨⟨K, Φ, F, hKc, hKU, fun p t w hw => htube p.1 p.2 t w hw, hnorm, hone, hsmooth, hF⟩, rfl⟩

namespace MemberTurns

variable (D : MemberTurns κ U τ)

/-- The product of the maps of the members in `s`. -/
def product (s : Finset (Fin d)) (x : M.carrier) : ℂ :=
  ∏ i ∈ s, D.turn i x

/-- Outside the supports of the members in `s` the product is one. -/
theorem product_eq_one {s : Finset (Fin d)} {x : M.carrier} (hx : ∀ i ∈ s, x ∉ D.support i) :
    D.product s x = 1 :=
  Finset.prod_eq_one fun i hi => D.turn_eq_one i x (hx i hi)

/-- The product has modulus one. -/
theorem norm_product (s : Finset (Fin d)) (x : M.carrier) : ‖D.product s x‖ = 1 := by
  rw [product, norm_prod]
  exact Finset.prod_eq_one fun i _ => D.norm_turn i x

/-- The products of two subfamilies agree where these have the same members. -/
theorem product_eq_product {s s' : Finset (Fin d)} {x : M.carrier}
    (h : ∀ i, (i ∈ s ↔ i ∈ s') ∨ x ∉ D.support i) : D.product s x = D.product s' x := by
  classical
  have key : ∀ u : Finset (Fin d), D.product u x =
      ∏ i : Fin d, if i ∈ u then D.turn i x else 1 := fun u => by
    simp [product, Finset.prod_ite_mem]
  rw [key, key]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h i with hi | hi
  · simp [hi]
  · simp [D.turn_eq_one i x hi]

/-- On the neighbourhood of a member of `s` the product is the map of that member. -/
theorem product_eq_turn (hU : Pairwise fun i j => Disjoint (U i) (U j)) {s : Finset (Fin d)}
    {i : Fin d} (hi : i ∈ s) {x : M.carrier} (hx : x ∈ U i) : D.product s x = D.turn i x :=
  Finset.prod_eq_single i (fun j _ hj => D.turn_eq_one j x fun h =>
    Set.disjoint_left.1 (hU hj) (D.support_subset j h) hx) fun h => absurd hi h

/-- The product is smooth off the cores of the members in `s`. -/
theorem contMDiffAt_product {s : Finset (Fin d)} {x : M.carrier}
    (hx : x ∉ coresOn (memberTubes κ) (memberSet S s)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (D.product s) x := by
  classical
  have hone : ∀ i ∈ s, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (D.turn i) x := fun i hi =>
    D.contMDiffAt_turn i x fun c t e => hx (mem_coresOn.2 ⟨⟨i, c⟩, hi, t, e⟩)
  clear hx
  unfold product
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffAt_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact contDiff_mul.contMDiff.contMDiffAt.comp x ((hone i (Finset.mem_insert_self _ _)).prodMk_space
      (ih fun j hj => hone j (Finset.mem_insert_of_mem hj)))

/-- The fields extend the framing turned by the product. -/
theorem isTubeExtension_product (hU : Pairwise fun i j => Disjoint (U i) (U j))
    {s : Finset (Fin d)} {p : memberCores S} (hp : p ∈ memberSet S s) :
    IsTubeExtension (memberTubes κ p) (turnFraming τ (D.product s)) (1 / 2) (D.field p) := by
  obtain ⟨h1, h2, h3, h4⟩ := D.isTubeExtension p
  refine ⟨h1, h2, h3, fun x hx hx1 => (h4 x hx hx1).trans ?_⟩
  unfold gluedCoefficient frameCoefficient
  set y : V₃ := (x.2.arg, Complex.exp ((Real.log ‖x.2‖ : ℝ) - (x.1 : ℝ) * Complex.I))
  have hy : ‖y.2‖ ≤ 1 := by
    have hx0 : (0 : ℝ) < ‖x.2‖ := lt_of_lt_of_le (by norm_num) hx
    simp [y, Complex.norm_exp, Real.exp_log hx0, hx1.le]
  have e : turnFraming τ (D.turn p.1) (memberTubes κ p y) =
      turnFraming τ (D.product s) (memberTubes κ p y) := by
    simp only [turnFraming,
      D.product_eq_turn hU hp (D.support_subset _ (D.tube_mem p y.1 y.2 hy))]
  rw [e]

variable {s s' : Finset (Fin d)} {N N' : BordismB.ClosedOrientedManifold 3}

/-- The framing of the result of the surgery along the members in `s`. -/
def framing (G : ParallelGluing M.orientation (memberTubes κ) (memberSet S s) N.orientation) :
    (y : N.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) y :=
  G.extendFraming (turnFraming τ (D.product s)) D.field

variable (G : ParallelGluing M.orientation (memberTubes κ) (memberSet S s) N.orientation)
  (hU : Pairwise fun i j => Disjoint (U i) (U j))
include hU

/-- **Outside the small solid tori the framing is the carried turned framing.** -/
theorem framing_map_turned {x : M.carrier} (hxc : x ∉ coresOn (memberTubes κ) (memberSet S s))
    (hfar : ∀ p ∈ memberSet S s, ∀ θ : ℝ, ∀ z : ℂ, ‖z‖ < 1 / 2 → memberTubes κ p (θ, z) ≠ x)
    (v : E₃) :
    (D.framing G (G.map x) v : E₃) =
      mfderiv (𝓡 3) (𝓡 3) G.map x (turnFraming τ (D.product s) x v) :=
  (congrArg (fun L : E₃ ≃ₗ[ℝ] E₃ => (L v : E₃))
    (G.extendFraming_map (fun _ hp => D.isTubeExtension_product hU hp) hxc hfar)).trans
      (G.pushFraming_map _ hxc v)

/-- **Off the supports of the surgered members the framing is the carried one.** -/
theorem framing_map {x : M.carrier} (hx : ∀ i ∈ s, x ∉ D.support i) (v : E₃) :
    (D.framing G (G.map x) v : E₃) = mfderiv (𝓡 3) (𝓡 3) G.map x (τ x v) := by
  have hxc : x ∉ coresOn (memberTubes κ) (memberSet S s) := fun h => by
    obtain ⟨p, hp, t, rfl⟩ := mem_coresOn.1 h
    exact hx p.1 hp (D.tube_mem p t 0 (by simp))
  refine (D.framing_map_turned G hU hxc (fun p hp θ z hz e =>
    hx p.1 hp (e ▸ D.tube_mem p θ z (hz.le.trans (by norm_num)))) v).trans ?_
  rw [turnFraming_of_eq_one (D.product_eq_one hx)]

/-- **The framing is standard at infinity**, for a parametrisation whose ball misses the
supports. -/
theorem isStandardAtInfinity_framing {e : E₃ → M.carrier} {r : ℝ}
    (hτ : IsStandardAtInfinity M.orientation e r τ)
    (he : ∀ i ∈ s, ∀ w ∈ Metric.ball (0 : E₃) 1, e w ∉ D.support i) :
    IsStandardAtInfinity N.orientation (G.map ∘ e) r (D.framing G) := by
  obtain ⟨hend, hr, hr1, hfr, hpos, hstd⟩ := hτ
  have h0 : ∀ x, D.product s x ≠ 0 := fun x e => by simpa [e] using D.norm_product s x
  refine G.isStandardAtInfinity_extendFraming hend hr hr1 (isLocalFrameOn_turnFraming
    (hfr.mono sdiff_subset) (fun x hx => (D.contMDiffAt_product hx.2).contMDiffWithinAt)
    fun x _ => h0 x) (fun x hx _ => orientation_turnFraming (h0 x) (hpos x hx))
    (fun w hw hwr v => ?_) (by norm_num) (by norm_num)
    (fun p hp => D.isTubeExtension_product hU hp)
    fun p hp θ z hz w hw e' => he p.1 hp w hw (e' ▸ D.tube_mem p θ z hz)
  have hwb : w ∈ Metric.ball (0 : E₃) 1 := by simpa using hwr.trans_le hr1
  rw [turnFraming_of_eq_one (D.product_eq_one fun i hi => he i hi w hwb)]
  exact hstd w hw hwr v

variable (G' : ParallelGluing M.orientation (memberTubes κ) (memberSet S s') N'.orientation)

omit hU in
/-- Two subfamilies with the same members at the supports meeting `O` differ in no core in `O`. -/
theorem disjoint_coresOn {O : Set M.carrier}
    (hsep : ∀ i, (i ∈ s ↔ i ∈ s') ∨ Disjoint O (D.support i)) :
    Disjoint O (coresOn (memberTubes κ)
      (memberSet S s \ memberSet S s' ∪ memberSet S s' \ memberSet S s)) := by
  rw [Set.disjoint_right]
  intro x hx hxO
  obtain ⟨p, hp, t, rfl⟩ := mem_coresOn.1 hx
  simp only [mem_union, Set.mem_sdiff, mem_memberSet] at hp
  rcases hsep p.1 with h | h
  · tauto
  · exact Set.disjoint_left.1 h hxO (D.tube_mem p t 0 (by simp))

/-- **The framings of two subfamilies agree on a piece** where these have the same members. -/
theorem framing_transfer {O : Set M.carrier} (hO : IsOpen O)
    (hsep : ∀ i, (i ∈ s ↔ i ∈ s') ∨ Disjoint O (D.support i)) {y : N.carrier}
    (hy : y ∈ G.piece O) (v : E₃) :
    (mfderiv (𝓡 3) (𝓡 3) (G.transfer G') y (D.framing G y v) : E₃) =
      D.framing G' (G.transfer G' y) v := by
  have hIJ := D.disjoint_coresOn hsep
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (G.transfer G') y :=
    (((G.contMDiffOn_transfer G' hIJ hO) y hy).contMDiffAt
      ((G.isOpen_piece hO).mem_nhds hy)).mdifferentiableAt (by simp)
  have hF := fun p hp => D.isTubeExtension_product hU (s := s) (p := p) hp
  have hF' := fun p hp => D.isTubeExtension_product hU (s := s') (p := p) hp
  have hsame : ∀ p : memberCores S, ∀ t : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 → memberTubes κ p (t, w) ∈ O →
      (p ∈ memberSet S s ↔ p ∈ memberSet S s') := fun p t w hw hO =>
    (hsep p.1).resolve_right fun h => Set.disjoint_left.1 h hO (D.tube_mem p t w hw)
  by_cases h : ∃ q : memberCores S × V₃,
      q.1 ∈ memberSet S s ∧ ‖q.2.2‖ < 1 ∧ G.tube q.1 q.2 = y
  · obtain ⟨⟨p, t, w⟩, hp, hw, rfl⟩ := h
    have hp' : p ∈ memberSet S s' := by
      rcases hy with ⟨x, ⟨hxO, hxc⟩, e⟩ | ⟨p₀, hp₀, hcore, t₀, e⟩
      · have hw0 : w ≠ 0 := fun e0 => G.tube_notMem p hp t (by rw [← e0]; exact ⟨x, hxc, e⟩)
        obtain ⟨u, θ, -, -, hu, hnm, he⟩ := G.exists_old_eq hp t hw0
        have := G.injOn_map hxc hnm (e.trans he)
        refine (hsame p θ _ ?_ (this ▸ hxO)).1 hp
        rw [Complex.norm_exp]
        simpa [hu, Real.exp_log (norm_pos_iff.2 hw0)] using hw.le
      · obtain ⟨rfl, -⟩ := G.tube_injective p₀ hp₀ p hp _ _ _ _ e
        exact (hsame p₀ 0 0 (by simp) (hcore ⟨0, rfl⟩)).1 hp
    have hchain : mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G'.tube p) (t, w) =
        (mfderiv (𝓡 3) (𝓡 3) (G.transfer G') (G.tube p (t, w))).comp
          (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube p) (t, w)) := by
      rw [← mfderiv_comp (t, w) hd ((G.contMDiff_tube p hp).mdifferentiableAt (by simp))]
      exact Filter.EventuallyEq.mfderiv_eq (Filter.Eventually.of_forall fun q : V₃ =>
        (G.transfer_tube G' hp hp' q.1 q.2).symm)
    rw [G.transfer_tube G' hp hp' t w]
    refine Eq.trans ?_ (G'.extendFraming_tube hF' hp' (x := (t, w)) hw v).symm
    rw [hchain]
    exact congrArg (fun u : E₃ => (mfderiv (𝓡 3) (𝓡 3) (G.transfer G') (G.tube p (t, w)) u : E₃))
      (G.extendFraming_tube hF hp (x := (t, w)) hw v)
  rcases hy with ⟨x, ⟨hxO, hxc⟩, rfl⟩ | ⟨p, hp, -, t, rfl⟩
  swap
  · exact absurd ⟨(p, (t, 0)), hp, by simp, rfl⟩ h
  have hxc' := ParallelGluing.notMem_coresOn_of_disjoint hIJ hxO hxc
  have hfar : ∀ p ∈ memberSet S s, ∀ θ : ℝ, ∀ z : ℂ, ‖z‖ < 1 / 2 →
      memberTubes κ p (θ, z) ≠ x := fun p hp θ z hz e => by
    have hz0 : z ≠ 0 := fun e0 => hxc (mem_coresOn.2 ⟨p, hp, θ, by rw [← e, e0]⟩)
    have hze : Complex.exp ((Real.log ‖z‖ : ℝ) - (-z.arg : ℝ) * Complex.I) = z := by
      conv_rhs => rw [← Complex.exp_log hz0]
      congr 1
      rw [Complex.log]
      push_cast
      ring
    refine h ⟨(p, (-z.arg, Complex.exp ((Real.log ‖z‖ : ℝ) + θ * Complex.I))), hp, ?_, ?_⟩
    · rw [Complex.norm_exp]
      simpa [Real.exp_log (norm_pos_iff.2 hz0)] using hz.trans (by norm_num)
    · rw [← G.map_old p hp, hze, e]
  have hfar' : ∀ p ∈ memberSet S s', ∀ θ : ℝ, ∀ z : ℂ, ‖z‖ < 1 / 2 →
      memberTubes κ p (θ, z) ≠ x := fun p hp θ z hz e =>
    hfar p ((hsame p θ z (hz.le.trans (by norm_num)) (e ▸ hxO)).2 hp) θ z hz e
  rw [G.transfer_map G' hxc]
  have hσ : turnFraming τ (D.product s) x = turnFraming τ (D.product s') x := by
    simp only [turnFraming, D.product_eq_product fun i => (hsep i).imp_right fun h =>
      Set.disjoint_left.1 h hxO]
  have hchain : mfderiv (𝓡 3) (𝓡 3) G'.map x =
      (mfderiv (𝓡 3) (𝓡 3) (G.transfer G') (G.map x)).comp (mfderiv (𝓡 3) (𝓡 3) G.map x) := by
    rw [← mfderiv_comp x hd ((G.contMDiffAt_map hxc).mdifferentiableAt (by simp))]
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [G.isClosed_cores.isOpen_compl.mem_nhds hxc] with z hz using
      (G.transfer_map G' hz).symm
  refine (congrArg (fun L : E₃ ≃ₗ[ℝ] E₃ =>
    (mfderiv (𝓡 3) (𝓡 3) (G.transfer G') (G.map x) (L v) : E₃))
      (G.extendFraming_map hF hxc hfar)).trans ?_
  refine Eq.trans ?_ (congrArg (fun L : E₃ ≃ₗ[ℝ] E₃ => (L v : E₃))
    (G'.extendFraming_map hF' hxc' hfar')).symm
  refine (congrArg (fun u : E₃ => (mfderiv (𝓡 3) (𝓡 3) (G.transfer G') (G.map x) u : E₃))
    (G.pushFraming_map _ hxc v)).trans ?_
  refine Eq.trans ?_ (G'.pushFraming_map _ hxc' v).symm
  rw [hchain, hσ]
  rfl

end MemberTurns

end Manifold3.KKT

end
