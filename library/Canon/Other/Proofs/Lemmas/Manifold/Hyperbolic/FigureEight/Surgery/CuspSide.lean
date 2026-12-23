import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Raise
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.CuspFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingTopology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingTube
import Canon.Other.Proofs.Lemmas.Manifold.Slope

/-!
# The cusp side of a surgery on the figure-eight knot

A surgery along a Seifert-framed tube about the knot contains the truncated core of the
figure-eight orbit space, pushed up the cusp; the rest is a compact side of a bicollared torus
inside an open solid torus, in which the curve of the coefficient is null-homotopic.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Surgery.exists_cuspSide`
-/

noncomputable section

open Set Topology Real
open scoped MatrixGroups unitInterval

namespace Canon.UpperHalfSpace3.FigureEight.Surgery

open EisensteinInt
open scoped QuadraticAlgebra

/-- Above some height every point of the orbit space is a shallow point of the collar. -/
private theorem exists_collar_height {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    {c : C(Torus × Ici (0 : ℝ), knotExterior τ)} (hc : IsOpenEmbedding c)
    (hc0 : ∀ z, c (z, ⟨0, self_mem_Ici⟩) = hτ.exteriorTorusMap z)
    (φ : manifoldInterior 3 ↥(knotExterior τ) ≃ₜ OrbitSpace) :
    ∃ R, 2 ≤ R ∧ ∀ p : UpperHalfSpace3, R ≤ p.height →
      (φ.symm (orbit p)).1 ∈ c '' {x | (x.2 : ℝ) < 1} := by
  have := isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  set Z : Set ↥(knotExterior τ) := (c '' {x | (x.2 : ℝ) < 1})ᶜ
  have hZ : IsCompact Z :=
    (hc.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl.isCompact
  have hZU : Z ⊆ manifoldInterior 3 ↥(knotExterior τ) := fun x hx => by
    rw [hτ.manifoldInterior_knotExterior]
    rintro ⟨z, rfl⟩
    exact hx ⟨(z, ⟨0, self_mem_Ici⟩), show (0 : ℝ) < 1 from one_pos, hc0 z⟩
  set A := φ '' (Subtype.val ⁻¹' Z)
  have hA : IsCompact A := ((IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff
    (by rwa [Subtype.range_coe])).2 hZ).image φ.continuous
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun x => orbit '' Metric.ball x 1)
    (fun x => isOpenMap_quotient_mk'_mul _ Metric.isOpen_ball) fun y _ => by
      obtain ⟨x, rfl⟩ := Quotient.mk''_surjective y
      exact mem_iUnion.2 ⟨x, x, Metric.mem_ball_self one_pos, rfl⟩
  obtain ⟨B, hB⟩ := (t.isCompact_biUnion fun x _ => isCompact_closedBall x 1).image
    (f := fun q : UpperHalfSpace3 => max q.height q.height⁻¹)
    (continuous_height.max (continuous_height.inv₀ fun q => q.height_pos.ne')) |>.bddAbove
  refine ⟨max B 1 + 1, by linarith [le_max_right B 1], fun p hp => by_contra fun hn => ?_⟩
  obtain ⟨x, hxt, q, hq, hqp⟩ := mem_iUnion₂.1
    (ht (⟨φ.symm (orbit p), hn, φ.apply_symm_apply _⟩ : orbit p ∈ A))
  obtain ⟨γ, rfl⟩ := orbit_eq_orbit.1 hqp.symm
  have h1 := height_smul_le γ q
  have h2 : max q.height q.height⁻¹ ≤ B :=
    hB ⟨q, mem_iUnion₂.2 ⟨x, hxt, Metric.ball_subset_closedBall hq⟩, rfl⟩
  linarith [le_max_left B 1]

/-- A torus lifted above height `R`, with periods along the meridian and the longitude, moves
linearly above that height to the horosphere of height `R`. -/
private theorem exists_horosphereHomotopy {R : ℝ} (hR : 0 < R) {ε j : ℤ}
    (w : C(ℝ × ℝ, UpperHalfSpace3)) (hwR : ∀ v, R < (w v).height)
    (hw : ∀ s t, w (s + 1, t) = toGroup (cuspShift 0 j) • w (s, t) ∧
      w (s, t + 1) = toGroup (cuspShift ε 0) • w (s, t)) :
    ∃ F : C(I × Torus, OrbitSpace), (∀ v, F (0, Gaussian.torusExp v) = orbit (w v)) ∧
      (∀ v : ℝ × ℝ, F (1, Gaussian.torusExp v) =
        orbit ⟨v.1 * (j * toComplex longitude) + v.2 * (ε : ℂ), R, hR⟩) ∧
      ∀ x, ∃ p : UpperHalfSpace3, R ≤ p.height ∧ F x = orbit p := by
  have hpos : ∀ (s : I) (v : ℝ × ℝ), R ≤ (1 - (s : ℝ)) * (w v).height + s * R := fun s v => by
    nlinarith [s.2.1, s.2.2, hwR v]
  let L : C(I × (ℝ × ℝ), UpperHalfSpace3) :=
    ⟨fun x => ⟨((1 - (x.1 : ℝ)) : ℂ) * (w x.2).base +
        ((x.1 : ℝ) : ℂ) * (x.2.1 * (j * toComplex longitude) + x.2.2 * (ε : ℂ)),
      (1 - (x.1 : ℝ)) * (w x.2).height + x.1 * R, hR.trans_le (hpos x.1 x.2)⟩,
      UpperHalfSpace3.continuous_mk
        (by have := UpperHalfSpace3.continuous_base.comp (w.continuous.comp
              (continuous_snd (X := I) (Y := ℝ × ℝ)))
            exact ((by fun_prop : Continuous fun x : I × (ℝ × ℝ) => ((1 - (x.1 : ℝ)) : ℂ)).mul
              this).add (by fun_prop))
        (by have := continuous_height.comp (w.continuous.comp
              (continuous_snd (X := I) (Y := ℝ × ℝ)))
            exact ((by fun_prop : Continuous fun x : I × (ℝ × ℝ) => 1 - (x.1 : ℝ)).mul
              this).add (by fun_prop)) _⟩
  have hper1 : ∀ s, Function.Periodic (fun v => orbit (L (s, v))) ((1 : ℝ), (0 : ℝ)) :=
    fun s v => by
    refine orbit_eq_orbit.2 ⟨toGroup (cuspShift 0 j), UpperHalfSpace3.ext ?_ ?_⟩
    · rw [toGroup_cuspShift_smul, translationMatrix_smul_base]
      simp only [L, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add]
      rw [show v + ((1 : ℝ), (0 : ℝ)) = (v.1 + 1, v.2) from Prod.ext rfl (add_zero _), (hw _ _).1,
        toGroup_cuspShift_smul, translationMatrix_smul_base]
      push_cast
      ring
    · rw [toGroup_cuspShift_smul, translationMatrix_smul_height]
      simp only [L, ContinuousMap.coe_mk]
      rw [show v + ((1 : ℝ), (0 : ℝ)) = (v.1 + 1, v.2) from Prod.ext rfl (add_zero _), (hw _ _).1,
        toGroup_cuspShift_smul, translationMatrix_smul_height]
  have hper2 : ∀ s, Function.Periodic (fun v => orbit (L (s, v))) ((0 : ℝ), (1 : ℝ)) :=
    fun s v => by
    refine orbit_eq_orbit.2 ⟨toGroup (cuspShift ε 0), UpperHalfSpace3.ext ?_ ?_⟩
    · rw [toGroup_cuspShift_smul, translationMatrix_smul_base]
      simp only [L, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add]
      rw [show v + ((0 : ℝ), (1 : ℝ)) = (v.1, v.2 + 1) from Prod.ext (add_zero _) rfl, (hw _ _).2,
        toGroup_cuspShift_smul, translationMatrix_smul_base]
      push_cast
      ring
    · rw [toGroup_cuspShift_smul, translationMatrix_smul_height]
      simp only [L, ContinuousMap.coe_mk]
      rw [show v + ((0 : ℝ), (1 : ℝ)) = (v.1, v.2 + 1) from Prod.ext (add_zero _) rfl, (hw _ _).2,
        toGroup_cuspShift_smul, translationMatrix_smul_height]
  have hper : ∀ s u v, Gaussian.torusExp u = Gaussian.torusExp v →
      orbit (L (s, u)) = orbit (L (s, v)) := fun s u v huv => by
    obtain ⟨m, n, rfl⟩ := Gaussian.exists_eq_add_of_torusExp_eq huv
    have h := ((hper1 s).zsmul m).add_period ((hper2 s).zsmul n) v
    simpa using h
  let rep : Torus → ℝ × ℝ := fun z => (Complex.arg z.1 / (2 * π), Complex.arg z.2 / (2 * π))
  have hrep : ∀ z, Gaussian.torusExp (rep z) = z := fun z => by
    refine Prod.ext ?_ ?_ <;>
      simp only [rep, Gaussian.torusExp, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0),
        Circle.exp_arg]
  let F₀ : I × Torus → OrbitSpace := fun x => orbit (L (x.1, rep x.2))
  have hF₀ : F₀ ∘ Prod.map id Gaussian.torusExp = orbit ∘ L :=
    funext fun x => hper _ _ _ (hrep _)
  have hF₀c : Continuous F₀ := by
    rw [← (IsOpenQuotientMap.id.prodMap Gaussian.isOpenQuotientMap_torusExp).continuous_comp_iff,
      hF₀]
    exact continuous_orbit.comp L.continuous
  refine ⟨⟨F₀, hF₀c⟩, fun v => ?_, fun v => ?_, fun x => ⟨_, hpos x.1 (rep x.2), rfl⟩⟩
  · refine (hper 0 _ v (hrep _)).trans (congrArg orbit (UpperHalfSpace3.ext ?_ ?_)) <;> simp [L]
  · refine (hper 1 _ v (hrep _)).trans (congrArg orbit (UpperHalfSpace3.ext ?_ ?_)) <;> simp [L]

/-- A surgery along a Seifert-framed tube, whose exterior the figure-eight group uniformizes, is
the truncated core and a side of a bicollared torus in an open solid torus, in which a curve of
the coefficient or of its mirror is null-homotopic. -/
theorem exists_cuspSide {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hS : IsSeifertFramed τ)
    (φ : manifoldInterior 3 ↥(knotExterior τ) ≃ₜ OrbitSpace) {p q : ℤ} (hpq : IsCoprime p q)
    {N : Type*} [TopologicalSpace N]
    (hN : IsDehnFilling (fun _ : Unit => ⇑hτ.exteriorTorusMap)
      (fun _ => Slope.ofCoprime p q hpq) N) :
    T2Space N ∧ CompactSpace N ∧ ∃ p' q' : ℤ, IsCoprime p' q' ∧
      (p' = p ∨ p' = -p) ∧ (q' = q ∨ q' = -q) ∧
      ∃ (k : truncatedCore → N) (ρ : Circle × ℂ → N) (θ : Torus × ℝ → N) (V : Set N),
        IsClosedEmbedding k ∧ IsOpenEmbedding ρ ∧ IsOpenEmbedding θ ∧ IsCompact V ∧
        IsConnected V ∧ V ⊆ range ρ ∧ (∀ x, θ x ∈ V ↔ 0 ≤ x.2) ∧
        frontier V = range (fun z => θ (z, 0)) ∧ range k ∪ V = univ ∧
        range k ∩ V = range (fun z => θ (z, 0)) ∧ (∀ z, k (cuspTorus z) = θ (z, 0)) ∧
        ∃ G : C(I × Circle, N), (∀ z, G (0, z) = θ (torusCurve p' q' z, 0)) ∧
          (∀ x, G x ∈ V) ∧ ∃ y, ∀ z, G (1, z) = y := by
  obtain ⟨jN, hfam, hf₀⟩ := hN
  have hclosedE := hτ.isClosed_knotExterior
  have := isCompact_iff_compactSpace.1 hclosedE.isCompact
  have hT2 : T2Space N := hf₀.t2Space_of_t2Space
  have hcpt : CompactSpace N := hf₀.compactSpace_of_compactSpace
  -- the solid torus, glued linearly
  obtain ⟨α, β, hαβ⟩ := id hpq
  obtain ⟨hs, hf, hglue⟩ := hf₀.exists_gluing (fun _ => linearGluing p q α β hαβ)
    (fun _ => isRepresentedBy_linearGluing hαβ hpq)
  set h : SolidTorus → N := hs ()
  have hfh : IsDehnFillingBy (fun _ : Unit => ⇑hτ.exteriorTorusMap)
      (fun _ => Slope.ofCoprime p q hpq) jN fun _ => h := hf
  have hj := hf.isClosedEmbedding
  have hh : IsClosedEmbedding h := hf.isClosedEmbedding_solidTorus ()
  have hinter : range jN ∩ range h = h '' SolidTorus.boundary := hf.inter_eq ()
  have hunion : range jN ∪ range h = univ := (iUnion_const (ι := Unit) (range h)) ▸ hf.union_eq_univ
  have hU := hτ.manifoldInterior_knotExterior
  set U := manifoldInterior 3 ↥(knotExterior τ)
  have htor : ∀ x : ↥(knotExterior τ), x ∉ U → ∃ z, hτ.exteriorTorusMap z = x := fun x hx =>
    not_not.1 fun hn => hx (hU ▸ hn)
  have hjU : ∀ x : ↥(knotExterior τ), jN x ∈ range h ↔ x ∉ U := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨_, ⟨t, rfl⟩, ht⟩ : jN x ∈ h '' SolidTorus.boundary := hinter ▸ ⟨mem_range_self x, hx⟩
      change hs () _ = _ at ht
      rw [← hglue () t] at ht
      rw [hU, notMem_compl_iff]
      exact ⟨_, hj.injective ht⟩
    · obtain ⟨z, rfl⟩ := htor x hx
      obtain ⟨t, rfl⟩ := (linearGluing p q α β hαβ).surjective z
      exact ⟨_, (hglue () t).symm⟩
  let ι : U → N := fun x => jN x.1
  have hιrange : range ι = (range h)ᶜ := by
    refine Subset.antisymm (range_subset_iff.2 fun x hx => (hjU x).1 hx x.2) fun y hy => ?_
    rcases (hunion ▸ mem_univ y : y ∈ range jN ∪ range h) with ⟨x, rfl⟩ | h'
    · exact ⟨⟨x, not_not.1 fun hx => hy ((hjU x).2 hx)⟩, rfl⟩
    · exact absurd h' hy
  have hι : IsOpenEmbedding ι :=
    ⟨hj.isEmbedding.comp IsEmbedding.subtypeVal, hιrange ▸ hh.isClosed_range.isOpen_compl⟩
  let f : OrbitSpace → N := fun y => ι (φ.symm y)
  have hfo : IsOpenEmbedding f := hι.comp φ.symm.isOpenEmbedding
  have hfh' : ∀ y, f y ∉ range h := fun y hy => (hjU _).1 hy (φ.symm y).2
  -- the collar, the height and the lifted torus
  obtain ⟨c, -, hc, hc0, -⟩ := hτ.exists_collar
  obtain ⟨ρ, hρ, hρrange⟩ := hfh.exists_openTube (e := ⇑hτ.exteriorTorusMap) hc hc0
  obtain ⟨R, hR2, hRc⟩ := exists_collar_height hτ hc hc0 φ
  have hR0 : (0 : ℝ) < R := by linarith
  obtain ⟨η, hη, ε, j, w, hε, hj1, hwR, hwper, hwφ, hdeep⟩ :=
    exists_cuspFrame hτ hS hc hc0 φ (R := R) (by linarith)
  -- the truncation pushed up to height `R`
  obtain ⟨j', H', -⟩ := isHoroballTruncationBy_truncatedCore.exists_raise (h' := fun _ => R)
    fun _ => hR2
  obtain ⟨lo, E, hE⟩ := H'.exists_cuspEnds
  have hEe : IsOpenEmbedding fun x : {x : Torus × ℝ // lo () < x.2} => E () x.1 :=
    hE.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk (i := ()))
  have hlo : lo () < R := hE.eta_lt ()
  have hEapply : ∀ (a b t : ℝ) (ht : lo () < t), E () (Gaussian.torusExp (a, b), t) =
      orbit ⟨a * toComplex longitude + b * 1, t, (hE.eta_pos ()).trans ht⟩ := fun a b t ht => by
    have := hE.apply_eq () a b ⟨a * toComplex longitude + b * 1, t, (hE.eta_pos ()).trans ht⟩ ht rfl
    rw [one_smul] at this
    exact this
  have hEimage : ∀ y, (∃ p : UpperHalfSpace3, R ≤ p.height ∧ y = orbit p) ↔
      y ∈ E () '' {x | R ≤ x.2} := fun y => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      set B := basisOfLinearIndependentOfCardEqFinrank linearIndependent_longitude_meridian
        (by simp [Complex.finrank_real_complex])
      refine ⟨(Gaussian.torusExp (B.repr p.base 0, B.repr p.base 1), p.height), hp,
        (hEapply _ _ _ (hlo.trans_le hp)).trans (congrArg orbit (UpperHalfSpace3.ext ?_ rfl))⟩
      conv_rhs => rw [← B.sum_repr p.base]
      simp [B, Fin.sum_univ_two, Complex.real_smul]
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
      change R ≤ t at ht
      exact ⟨⟨a * toComplex longitude + b * 1, t, hR0.trans_le ht⟩, ht,
        hEapply a b t (hlo.trans_le ht)⟩
  -- the side of the torus
  set P : Set N := f '' (E () '' {x | R ≤ x.2})
  set S : Set ↥(knotExterior τ) :=
    {x | ∀ hx : x ∈ U, φ ⟨x, hx⟩ ∈ E () '' {x | R ≤ x.2}}
  have hSclosed : IsClosed S := by
    have : S = (Subtype.val '' (φ ⁻¹' (E () '' {x | R ≤ x.2})ᶜ))ᶜ := by
      ext x
      exact ⟨fun hx ⟨⟨y, hy⟩, hyE, hyx⟩ => hyE (by subst hyx; exact hx hy),
        fun hx hxU => not_not.1 fun hn => hx ⟨⟨x, hxU⟩, hn, rfl⟩⟩
    rw [this]
    refine ((IsOpen.isOpenMap_subtype_val ?_) _ ((hE.isClosed_image () R hlo).isOpen_compl.preimage
      φ.continuous)).isClosed_compl
    rw [hU]
    exact (isCompact_range hτ.exteriorTorusMap.continuous).isClosed.isOpen_compl
  set V : Set N := range h ∪ P
  have hVS : V = range h ∪ jN '' S := by
    refine Subset.antisymm (union_subset subset_union_left ?_) (union_subset subset_union_left ?_)
    · rintro _ ⟨y, hy, rfl⟩
      refine Or.inr ⟨(φ.symm y).1, fun hx => ?_, rfl⟩
      show φ ⟨(φ.symm y).1, hx⟩ ∈ _
      rwa [Subtype.coe_eta, φ.apply_symm_apply]
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxU : x ∈ U
      · exact Or.inr ⟨_, hx hxU, by simp [f, ι]⟩
      · exact Or.inl ((hjU x).2 hxU)
  have hVclosed : IsClosed V := hVS ▸ hh.isClosed_range.union (hj.isClosedMap _ hSclosed)
  have hVmem : ∀ y, f y ∈ V ↔ y ∈ E () '' {x | R ≤ x.2} := fun y =>
    ⟨fun h' => h'.elim (fun h'' => absurd h'' (hfh' y))
      fun ⟨y', hy', e⟩ => hfo.injective e ▸ hy', fun h' => Or.inr ⟨y, h', rfl⟩⟩
  -- the bicollar
  let ht : ℝ → ℝ := fun t => lo () + (R - lo ()) * exp t
  have hht : ∀ t, lo () < ht t := fun t => by
    have : 0 < (R - lo ()) * exp t := mul_pos (by linarith) (exp_pos t)
    simp only [ht]; linarith
  have hht0 : ht 0 = R := by simp [ht]
  let Ψ : Torus × ℝ ≃ₜ {x : Torus × ℝ // lo () < x.2} :=
    { toFun := fun x => ⟨(x.1, ht x.2), hht _⟩
      invFun := fun x => (x.1.1, Real.log ((x.1.2 - lo ()) / (R - lo ())))
      left_inv := fun x => Prod.ext rfl (by
        simp only [ht, add_sub_cancel_left]
        rw [mul_div_cancel_left₀ _ (sub_ne_zero.2 hlo.ne'), Real.log_exp])
      right_inv := fun x => Subtype.ext (Prod.ext rfl (by
        simp only [ht]
        rw [Real.exp_log (div_pos (sub_pos.2 x.2) (sub_pos.2 hlo)),
          mul_div_cancel₀ _ (sub_ne_zero.2 hlo.ne'), add_sub_cancel]))
      continuous_toFun := Continuous.subtype_mk (by simp only [ht]; fun_prop) _
      continuous_invFun := Continuous.prodMk (by fun_prop) (Continuous.log (by fun_prop)
        fun x => (div_pos (sub_pos.2 x.2) (sub_pos.2 hlo)).ne') }
  let θ : Torus × ℝ → N := fun x => f (E () (x.1, ht x.2))
  have hθ : IsOpenEmbedding θ := (hfo.comp hEe).comp Ψ.isOpenEmbedding
  have hEinj : ∀ x y : Torus × ℝ, lo () < x.2 → lo () < y.2 → E () x = E () y → x = y :=
    fun x y hx hy e => congrArg Subtype.val (hEe.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) e)
  have hthmono : ∀ t, R ≤ ht t ↔ 0 ≤ t := fun t => by
    rw [← one_le_exp_iff (x := t), ← mul_le_mul_iff_of_pos_left (sub_pos.2 hlo) (b := 1)]
    simp only [ht, mul_one]
    constructor <;> intro h' <;> linarith
  have hθV : ∀ x, θ x ∈ V ↔ 0 ≤ x.2 := fun x => by
    rw [hVmem, ← hthmono]
    refine ⟨?_, fun h' => ⟨(x.1, ht x.2), h', rfl⟩⟩
    rintro ⟨y, hy, e⟩
    rw [hEinj _ _ (hlo.trans_le hy) (hht _) e] at hy
    exact hy
  -- the core
  let k : truncatedCore → N := fun x => f (j' x)
  have := H'.compactSpace
  have hk : IsClosedEmbedding k :=
    (hfo.continuous.comp H'.isEmbedding.continuous).isClosedEmbedding
      (hfo.injective.comp H'.isEmbedding.injective)
  have hj'range : range j' = (E () '' {x | R < x.2})ᶜ := by
    rw [hE.range_eq]
    exact congrArg compl (iUnion_const (ι := Unit) (E () '' {x | R < x.2}))
  have hktorus : ∀ z, k (cuspTorus z) = θ (z, 0) := fun z => by
    show f (j' (cuspTorus z)) = f (E () (z, ht 0))
    rw [hht0, hE.apply_torus ()]
  have hkV : range k ∩ V = range fun z => θ (z, 0) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      obtain ⟨y, hy, hyx⟩ := (hVmem _).1 hx
      have hle : y.2 ≤ R := not_lt.1 fun hlt =>
        (hj'range ▸ mem_range_self x : j' x ∈ (E () '' {x | R < x.2})ᶜ) ⟨y, hlt, hyx⟩
      refine ⟨y.1, ?_⟩
      show f (E () (y.1, ht 0)) = f (j' x)
      rw [hht0, ← le_antisymm hle hy, hyx]
    · rintro _ ⟨z, rfl⟩
      exact ⟨⟨_, hktorus z⟩, (hθV _).2 le_rfl⟩
  have hkunion : range k ∪ V = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ range h
    · exact Or.inr (Or.inl hy)
    · obtain ⟨x, rfl⟩ : y ∈ range ι := hιrange ▸ hy
      by_cases hx : φ x ∈ E () '' {x | R < x.2}
      · obtain ⟨u, hu, hux⟩ := hx
        exact Or.inr (Or.inr ⟨φ x,
          ⟨u, show R ≤ u.2 from le_of_lt (show R < u.2 from hu), hux⟩, by simp [f]⟩)
      · obtain ⟨z, hz⟩ : φ x ∈ range j' := hj'range ▸ hx
        exact Or.inl ⟨z, by simp [k, f, hz]⟩
  have hfront : frontier V = range fun z => θ (z, 0) := by
    refine Subset.antisymm ?_ ?_
    · rw [frontier_eq_closure_inter_closure, hVclosed.closure_eq]
      rintro y ⟨hyV, hyc⟩
      have : closure Vᶜ ⊆ range k := closure_minimal
        (fun z hz => (hkunion.ge (mem_univ z)).resolve_right hz) hk.isClosed_range
      exact hkV ▸ ⟨this hyc, hyV⟩
    · rintro _ ⟨z, rfl⟩
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure ((hθV _).2 le_rfl), ?_⟩
      refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ))
        (((hθ.continuous.comp (Continuous.prodMk continuous_const continuous_id)).tendsto 0
          ).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht' hV'
      exact not_le.2 (show t < 0 from ht') ((hθV (z, t)).1 hV')
  have hVρ : V ⊆ range ρ := by
    rw [hρrange]
    refine union_subset_union_right _ ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (hEimage y).2 hy
    obtain ⟨x, -, hx⟩ := hRc p hp
    exact ⟨_, mem_range_self x, congrArg jN hx⟩
  -- the collar down to depth `η` lies in the side
  have hcV : ∀ z (t : Ici (0 : ℝ)), (t : ℝ) ≤ η → jN (c (z, t)) ∈ V := fun z t htη => by
    rcases t.2.out.eq_or_lt with h0 | h0
    · refine Or.inl ((hjU _).2 fun hx => ?_)
      rw [hU] at hx
      exact hx ⟨z, by rw [← hc0]; exact congrArg c (Prod.ext rfl (Subtype.ext h0))⟩
    · obtain ⟨p, hp, hpc⟩ := hdeep z t h0 htη
      refine Or.inr ⟨_, (hEimage _).1 ⟨p, hp.le, rfl⟩, ?_⟩
      simp [f, ι, hpc]
  have hVconn : IsConnected V := by
    have hP : IsConnected P := by
      refine ((?_ : IsConnected {x : Torus × ℝ | R ≤ x.2}).image _ ?_).image _ hfo.continuous.continuousOn
      · rw [show {x : Torus × ℝ | R ≤ x.2} = univ ×ˢ Ici R by ext; simp]
        exact isConnected_univ.prod isConnected_Ici
      · refine ContinuousOn.mono ?_ (fun x hx => hlo.trans_le hx : {x : Torus × ℝ | R ≤ x.2} ⊆
          {x | lo () < x.2})
        exact continuousOn_iff_continuous_domRestrict.2 hEe.continuous
    let seg : Set N := (fun t : ℝ => jN (c ((1, 1), ⟨max t 0, le_max_right t 0⟩))) '' Icc 0 η
    have hseg : IsConnected seg := (isConnected_Icc hη.le).image _
      (hj.continuous.comp (c.continuous.comp (by fun_prop))).continuousOn
    have hsegV : seg ⊆ V := by
      rintro _ ⟨t, ht', rfl⟩
      exact hcV _ _ (by simp [max_eq_left ht'.1, ht'.2])
    have h0seg : jN (c ((1, 1), ⟨0, self_mem_Ici⟩)) ∈ range h ∩ seg :=
      ⟨(hjU _).2 fun hx => (hU ▸ hx : _ ∈ (range hτ.exteriorTorusMap)ᶜ) ⟨_, (hc0 _).symm⟩,
        0, left_mem_Icc.2 hη.le, by simp⟩
    have hηseg : jN (c ((1, 1), ⟨η, mem_Ici.2 hη.le⟩)) ∈ (range h ∪ seg) ∩ P := by
      refine ⟨Or.inr ⟨η, right_mem_Icc.2 hη.le, by simp [max_eq_left hη.le]⟩, ?_⟩
      obtain ⟨p, hp, hpc⟩ := hdeep (1, 1) ⟨η, mem_Ici.2 hη.le⟩ hη le_rfl
      exact ⟨_, (hEimage _).1 ⟨p, hp.le, rfl⟩, by simp [f, ι, hpc]⟩
    have := ((isConnected_range hh.continuous).union ⟨_, h0seg⟩ hseg).union ⟨_, hηseg⟩ hP
    rwa [show range h ∪ seg ∪ P = V by
      rw [union_right_comm]; exact union_eq_left.2 hsegV] at this
  -- the loop of the coefficient
  have hεj : IsCoprime (ε * p) (j * q) :=
    (isCoprime_mul_units_left hε hj1 p q).2 hpq
  refine ⟨hT2, hcpt, ε * p, j * q, hεj, ?_, ?_, k, ρ, θ, V, hk, hρ, hθ, hVclosed.isCompact, hVconn,
    hVρ, hθV, hfront, hkunion, hkV, hktorus, ?_⟩
  · rcases Int.isUnit_iff.1 hε with rfl | rfl <;> simp
  · rcases Int.isUnit_iff.1 hj1 with rfl | rfl <;> simp
  obtain ⟨F, hF0, hF1, hFmem⟩ := exists_horosphereHomotopy hR0 w hwR hwper
  have hFV : ∀ x, f (F x) ∈ V := fun x => (hVmem _).2 ((hEimage _).1 (hFmem x))
  let loop : C(Circle, Torus) := torusCurve p q
  have hlA : ∀ z, linearGluing p q α β hαβ (1, z) = loop z := fun z => by
    simp [linearGluing, loop, torusCurve]
  -- down the horoball, up the collar, across the meridian disc
  let A₀ : C(Circle, V) := ⟨fun z => ⟨θ (torusCurve (ε * p) (j * q) z, 0), (hθV _).2 le_rfl⟩,
    (hθ.continuous.comp (by fun_prop)).subtype_mk _⟩
  let A₁ : C(Circle, V) := ⟨fun z => ⟨f (F (0, loop z)), hFV _⟩,
    (hfo.continuous.comp (F.continuous.comp (by fun_prop))).subtype_mk _⟩
  let A₂ : C(Circle, V) := ⟨fun z => ⟨jN (c (loop z, ⟨0, self_mem_Ici⟩)), hcV _ _ hη.le⟩,
    (hj.continuous.comp (c.continuous.comp (by fun_prop))).subtype_mk _⟩
  let A₃ : C(Circle, V) := .const _ ⟨h (1, ⟨0, by simp⟩), Or.inl (mem_range_self _)⟩
  have hA1θ : ∀ z, f (F (1, loop z)) = θ (torusCurve (ε * p) (j * q) z, 0) := fun z => by
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    have h1 : loop (Circle.exp u) = Gaussian.torusExp (q * (u / (2 * π)), p * (u / (2 * π))) := by
      refine Prod.ext ?_ ?_ <;>
      · simp only [loop, torusCurve, ContinuousMap.coe_mk, Gaussian.torusExp, ← Circle.exp_zsmul,
          zsmul_eq_mul]
        congr 1
        field_simp
    have h2 : torusCurve (ε * p) (j * q) (Circle.exp u) =
        Gaussian.torusExp ((j * q) * (u / (2 * π)), (ε * p) * (u / (2 * π))) := by
      refine Prod.ext ?_ ?_ <;>
      · simp only [torusCurve, ContinuousMap.coe_mk, Gaussian.torusExp, ← Circle.exp_zsmul,
          zsmul_eq_mul]
        congr 1
        push_cast
        field_simp
    show f _ = f (E () (_, ht 0))
    rw [h1, hF1, hht0, h2, hEapply _ _ _ hlo]
    refine congrArg f (congrArg orbit (UpperHalfSpace3.ext ?_ rfl))
    push_cast
    ring
  have H1 : A₀.Homotopic A₁ := ContinuousMap.Homotopic.symm (⟨{
    toFun := fun x => ⟨f (F (x.1, loop x.2)), hFV _⟩
    continuous_toFun := (hfo.continuous.comp (F.continuous.comp (by fun_prop))).subtype_mk _
    map_zero_left := fun z => rfl
    map_one_left := fun z => Subtype.ext (hA1θ z) }⟩ : A₁.Homotopic A₀)
  have H2 : A₂.Homotopic A₁ := ⟨{
    toFun := fun x => ⟨jN (c (loop x.2, ⟨x.1 * η, mem_Ici.2 (mul_nonneg x.1.2.1 hη.le)⟩)),
      hcV _ _ (mul_le_of_le_one_left hη.le x.1.2.2)⟩
    continuous_toFun := (hj.continuous.comp (c.continuous.comp (by fun_prop))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (congrArg jN (congrArg c
      (Prod.ext rfl (Subtype.ext (by simp)))))
    map_one_left := fun z => Subtype.ext (by
      obtain ⟨v, hv⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective (loop z)
      show jN (c (loop z, _)) = f (F (0, loop z))
      rw [← hv, hF0, hwφ]
      simp [f, ι]) }⟩
  have hD : ∀ x : I × Circle,
      ((1 - (x.1 : ℝ) : ℝ) : ℂ) * x.2 ∈ Metric.closedBall (0 : ℂ) 1 := fun x => by
    rw [mem_closedBall_zero_iff, _root_.norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 x.1.2.2)]
    linarith [x.1.2.1]
  let D : C(I × Circle, SolidTorus) := ⟨fun x => (1, ⟨_, hD x⟩),
    continuous_const.prodMk ((by fun_prop :
      Continuous fun x : I × Circle => ((1 - (x.1 : ℝ) : ℝ) : ℂ) * x.2).subtype_mk hD)⟩
  have H3 : A₂.Homotopic A₃ := ⟨{
    toFun := fun x => ⟨h (D x), Or.inl (mem_range_self _)⟩
    continuous_toFun := (hh.continuous.comp D.continuous).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by
      show h _ = jN (c (loop z, _))
      rw [hc0, ← hlA, hglue () (1, z)]
      exact congrArg h (Prod.ext rfl (Subtype.ext (by simp [D, SolidTorus.boundaryMap]))))
    map_one_left := fun z => Subtype.ext (congrArg h (Prod.ext rfl (Subtype.ext (by simp [D])))) }⟩
  obtain ⟨G⟩ := (H1.trans H2.symm).trans H3
  exact ⟨⟨fun x => (G x).1, continuous_subtype_val.comp G.continuous⟩,
    fun z => congrArg Subtype.val (G.apply_zero z), fun x => (G x).2,
    _, fun z => congrArg Subtype.val (G.apply_one z)⟩

end Canon.UpperHalfSpace3.FigureEight.Surgery

end
