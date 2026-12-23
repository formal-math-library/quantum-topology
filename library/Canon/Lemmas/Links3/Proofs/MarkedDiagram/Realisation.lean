import Canon.Lemmas.Diagram.MarkedRealization.Exists
import Canon.Lemmas.Diagram.MarkedShadow.Realization
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.FieldsAlongCurves
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.MarkedShadow
import Canon.Lemmas.Links3.Proofs.Skein.TwistedBands

/-!
# The framed links of a marked diagram

A marked diagram on a surface stands for framed links in an oriented interval bundle over it. They
are given by bands whose projection to the surface is immersed
(`Diagram.MarkedDiagram.IsRealization`), or by their cores with vertical vectors across the framing
(`Canon.MarkedDiagram.IsRealisation`). Turning the vectors by a quarter around the cores shows that
both descriptions give the same links up to isotopy.

## Main result

* `Published3.Links.MarkedDiagram.isRealization_isRealisation`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] [IsManifold J ∞ F] [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
  {sec : F → M} {n : ℕ}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [IsManifold J ∞ F] [T2Space F] in
/-- The shadows of the velocity and of the width of a band with immersed projection are
independent. -/
lemma linearIndependent_shadow {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hp : ContMDiff I J ∞ p) {t : ℝ}
    (h : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b x)) (2 * Real.pi * t, 0))) :
    LinearIndependent ℝ ![Canon.differential I J p (b (2 * Real.pi * t, 0))
        (Canon.curveVelocity I (fun u => b (2 * Real.pi * u, 0)) t : E),
      Canon.differential I J p (b (2 * Real.pi * t, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (2 * Real.pi * t, 0) ((0 : ℝ), (1 : ℝ)) : E)] := by
  let A : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I b (2 * Real.pi * t, 0)
  let P : E →L[ℝ] E' := Canon.differential I J p (b (2 * Real.pi * t, 0))
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b x)) (2 * Real.pi * t, 0) = P.comp A :=
    mfderiv_comp (2 * Real.pi * t, (0 : ℝ)) (hp.mdifferentiableAt (by simp))
      (hb.mdifferentiableAt (by simp))
  have h2 : Injective (P.comp A) := h1 ▸ h
  have h3 : (Canon.curveVelocity I (fun u => b (2 * Real.pi * u, 0)) t : E) =
      A (2 * Real.pi, 0) := by
    refine (TwistedBands.curveVelocity_core hb t).trans ((map_smul A _ _).symm.trans ?_)
    simp
  rw [h3]
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h4 : P.comp A (x * (2 * Real.pi), y) = 0 := by
    refine Eq.trans ?_ (show x • P.comp A (2 * Real.pi, 0) + y • P.comp A (0, 1) = 0 from hxy)
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h5 := h2 (h4.trans (map_zero _).symm)
  exact ⟨(mul_eq_zero.1 (congrArg Prod.fst h5)).resolve_right (by positivity), congrArg Prod.snd h5⟩

/-- Two vectors with independent shadows and a nonzero vertical vector are independent. -/
lemma eq_zero_of_shadow {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (P : V →ₗ[ℝ] W) {v w q : V} (h : LinearIndependent ℝ ![P v, P w]) (hq : P q = 0) (hq0 : q ≠ 0)
    {x y z : ℝ} (h0 : x • v + y • w + z • q = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 := congrArg P h0
  rw [map_add, map_add, map_smul, map_smul, map_smul, hq, smul_zero, add_zero, map_zero] at h1
  obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.1 h x y h1
  rw [zero_smul, zero_smul, zero_add, zero_add] at h0
  exact ⟨rfl, rfl, (smul_eq_zero.1 h0).resolve_right hq0⟩

omit [FiniteDimensional ℝ E] [IsManifold J ∞ F] in
/-- **A quarter turn.**  Over the curves of a marked diagram, a link of bands with vertical vectors
is isotopic to the bands with immersed projection that have the same cores. -/
theorem isIsotopic_of_vertical (hE : finrank ℝ E = 3) (hfib : Skein.Fibred.IsFibred o p)
    (hp : ContMDiff I J ∞ p) {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsTwistedBandFamily I b)
    (himm : ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b i x)) (s, 0)))
    {L : Canon.BandLink I M} (ε : Fin n ≃ Fin L.numComponents)
    (hcore : ∀ i t, L.curve (ε i) t = b i (angle t, 0))
    (hvert : ∀ i t, Canon.differential I J p (L.curve i t) (L.band i t).2 = 0) :
    (TwistedBands.bandLink hb).IsIsotopic L := by
  have hB := (TwistedBands.bandLink hb).isBandFamily
  let c : Fin n → ℝ → M := fun i t => b i (2 * Real.pi * t, 0)
  let w : Fin n → ℝ → E := fun i t => (TwistedBands.widthVector I b i t).2
  let q : Fin n → ℝ → E := fun i t => (L.band (ε i) t).2
  have hLq : ∀ i t, L.band (ε i) t = (⟨c i t, q i t⟩ : TangentBundle I M) := fun i t =>
    Bundle.TotalSpace.ext (hcore i t) HEq.rfl
  have hc : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (c i) := fun i =>
    (hb.1 i).comp (f := fun t : ℝ => ((2 * Real.pi * t, 0) : ℝ × ℝ))
      (ContDiff.contMDiff (by fun_prop))
  have hw : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => (⟨c i t, w i t⟩ : TangentBundle I M) :=
    hB.smooth
  have hq : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => (⟨c i t, q i t⟩ : TangentBundle I M) :=
    fun i => (L.isBandFamily.smooth (ε i)).congr fun t => (hLq i t).symm
  let P : Fin n → ℝ → E →L[ℝ] E' := fun i t => Canon.differential I J p (c i t)
  have hPq : ∀ i t, P i t (q i t) = 0 := fun i t => by
    have := hvert (ε i) t
    rwa [hcore i t] at this
  have hPw : ∀ i t,
      LinearIndependent ℝ ![P i t (Canon.curveVelocity I (c i) t : E), P i t (w i t)] :=
    fun i t => linearIndependent_shadow (hb.1 i) hp (himm i _)
  have hq0 : ∀ i t, q i t ≠ 0 := fun i t => (L.isBandFamily.independent (ε i) t).ne_zero 1
  have hcper : ∀ i t, c i (t + 1) = c i t := fun i t => by
    obtain ⟨e, -, h⟩ := TwistedBands.exists_sign hB i
    exact congrArg (fun z : TangentBundle I M => z.proj) (h t)
  -- both vectors return to themselves with the same sign
  have hsign : ∀ i, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (∀ t, w i (t + 1) = e • w i t) ∧
      ∀ t, q i (t + 1) = e • q i t := by
    intro i
    obtain ⟨e, he, h1⟩ := TwistedBands.exists_sign hB i
    obtain ⟨e', he', h2⟩ := TwistedBands.exists_sign L.isBandFamily (ε i)
    have h3 : ∀ t, w i (t + 1) = e • w i t := fun t =>
      congrArg (fun z : TangentBundle I M => (z.2 : E)) (h1 t)
    have h4 : ∀ t, q i (t + 1) = e' • q i t := fun t =>
      congrArg (fun z : TangentBundle I M => (z.2 : E)) (h2 t)
    have h5 := AlongCurve.sign_eq hE hfib (hc i) (hcper i)
      (fun t => hb.2.2.2.2 i _ 0 (by norm_num)) (hw i) (hq i) h3 h4 fun t => by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_three] at hg
        have h6 := eq_zero_of_shadow (P i t).toLinearMap (hPw i t) (hPq i t) (hq0 i t) hg
        intro k
        fin_cases k
        exacts [h6.1, h6.2.1, h6.2.2]
    refine ⟨e, he, h3, ?_⟩
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | exact h4 | norm_num at h5
  -- the family that turns the widths into the vertical vectors
  let T : ℝ → ℝ := Real.smoothTransition
  let f : Fin n → Fin 2 → ℝ × ℝ → E := fun i => ![fun x => w i x.2, fun x => q i x.2]
  let a : ℝ × ℝ → Fin 2 → ℝ := fun x => ![1 - T x.1, T x.1]
  have hT : ContDiff ℝ ∞ fun x : ℝ × ℝ => T x.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  have ha : ContDiff ℝ ∞ a := contDiff_pi.2 fun k => by
    fin_cases k
    exacts [contDiff_const.sub hT, hT]
  let Φ : Fin n → ℝ × ℝ → TangentBundle I M := fun i x => ⟨c i x.2, ∑ k, a x k • f i k x⟩
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i) := fun i => by
    have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd.contMDiff
    refine AlongCurve.contMDiff_combination ((hc i).comp hsnd) (fun k => ?_) ha
    fin_cases k
    exacts [(hw i).comp hsnd, (hq i).comp hsnd]
  have hval : ∀ i u t, Φ i (u, t) =
      (⟨c i t, (1 - T u) • w i t + T u • q i t⟩ : TangentBundle I M) := fun i u t =>
    congrArg (fun z : E => (⟨c i t, z⟩ : TangentBundle I M)) (Fin.sum_univ_two _)
  have hfam : ∀ u, Canon.IsBandFamily fun i t => Φ i (u, t) := by
    intro u
    refine ⟨fun i => (hΦ i).comp (f := fun t : ℝ => (u, t)) (ContDiff.contMDiff (by fun_prop)),
      fun i => ?_, hB.injective, fun i t => ?_⟩
    · obtain ⟨e, he, h3, h4⟩ := hsign i
      have h5 : ∀ t, Φ i (u, t + 1) =
          (⟨c i t, e • ((1 - T u) • w i t + T u • q i t)⟩ : TangentBundle I M) := fun t => by
        rw [hval, h3, h4, smul_comm, smul_comm (T u), ← smul_add]
        exact Bundle.TotalSpace.ext (hcper i t) HEq.rfl
      refine he.imp (fun h t => ?_) fun h t => ?_
      · rw [h5, hval, h, one_smul]
      · rw [h5, hval, h, neg_one_smul]
        rfl
    · refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      have h3 := congrArg (fun z : TangentBundle I M => (z.2 : E)) (hval i u t)
      let v : E := Canon.curveVelocity I (c i) t
      have h4 : x • v + (y * (1 - T u)) • w i t + (y * T u) • q i t = 0 := by
        refine Eq.trans ?_ ((congrArg (fun z : E => x • v + y • z) h3).symm.trans hxy)
        module
      have h5 := eq_zero_of_shadow (P i t).toLinearMap (hPw i t) (hPq i t) (hq0 i t) h4
      exact ⟨h5.1, by linarith [h5.2.1, h5.2.2]⟩
  have h0 : ∀ i t, Φ i (0, t) = TwistedBands.widthVector I b i t := fun i t => by
    rw [hval, show T 0 = 0 from Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
    rfl
  have h1 : ∀ i t, Φ i (1, t) = L.band (ε i) t := fun i t => by
    rw [hval, show T 1 = 1 from Real.smoothTransition.one, sub_self, one_smul, zero_smul, zero_add]
    exact (hLq i t).symm
  exact Relation.EqvGen.rel _ _ ⟨ε, fun _ => false, fun _ => false, Φ, hΦ, hfam, h0, h1⟩

omit [FiniteDimensional ℝ E] in
/-- **Vertical vectors.**  Bands with immersed projection have cores that carry a link of bands with
vertical vectors. -/
theorem exists_vertical_bandLink (hE : finrank ℝ E = 3) (hE' : finrank ℝ E' = 2)
    (hfib : Skein.Fibred.IsFibred o p) (hp : ContMDiff I J ∞ p) {b : Fin n → ℝ × ℝ → M}
    (hb : Skein.IsTwistedBandFamily I b)
    (himm : ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b i x)) (s, 0))) :
    ∃ (L : Canon.BandLink I M) (ε : Fin n ≃ Fin L.numComponents),
      (∀ i t, L.curve (ε i) t = b i (angle t, 0)) ∧
      ∀ i t, Canon.differential I J p (L.curve i t) (L.band i t).2 = 0 := by
  have hB := (TwistedBands.bandLink hb).isBandFamily
  have key : ∀ i : Fin n, ∃ q : ℝ → E,
      ContMDiff 𝓘(ℝ) I.tangent ∞ (fun t => (⟨b i (angle t, 0), q t⟩ : TangentBundle I M)) ∧
      (∀ t, Canon.differential I J p (b i (angle t, 0)) (q t) = 0) ∧ (∀ t, q t ≠ 0) ∧
      ((∀ t, q (t + 1) = q t) ∨ ∀ t, q (t + 1) = -q t) := by
    intro i
    obtain ⟨e, he, h1⟩ := TwistedBands.exists_sign hB i
    obtain ⟨q, h2, h3, h4, h5⟩ := AlongCurve.exists_vertical hE hE' hfib hp
      ((hb.1 i).comp (f := fun t : ℝ => ((angle t, 0) : ℝ × ℝ)) (ContDiff.contMDiff (by
        unfold angle
        fun_prop)))
      (fun t => congrArg (fun z : TangentBundle I M => z.proj) (h1 t))
      (fun t => hb.2.2.2.2 i _ 0 (by norm_num)) (hB.smooth i)
      (by rcases he with rfl | rfl <;> norm_num)
      (fun t => congrArg (fun z : TangentBundle I M => (z.2 : E)) (h1 t))
      (fun t => linearIndependent_shadow (hb.1 i) hp (himm i _))
    refine ⟨q, h2, h3, h4, he.imp (fun h t => ?_) fun h t => ?_⟩
    · rw [h5, h, one_smul]
    · rw [h5, h, neg_one_smul]
  choose q hq hv hq0 hper using key
  refine ⟨⟨n, fun i t => ⟨b i (angle t, 0), q i t⟩, hq, fun i => ?_, hB.injective, fun i t => ?_⟩,
    Equiv.refl _, fun _ _ => rfl, hv⟩
  · obtain ⟨e, -, h1⟩ := TwistedBands.exists_sign hB i
    have h2 : ∀ t, b i (angle (t + 1), 0) = b i (angle t, 0) := fun t =>
      congrArg (fun z : TangentBundle I M => z.proj) (h1 t)
    exact (hper i).imp (fun h t => Bundle.TotalSpace.ext (h2 t) (heq_of_eq (h t)))
      fun h t => Bundle.TotalSpace.ext (h2 t) (heq_of_eq (h t))
  · refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h0 : ∀ v w : E, x • v + (0 : ℝ) • w + y • q i t = x • v + y • q i t := fun v w => by
      rw [zero_smul, add_zero]
    have h1 := eq_zero_of_shadow (Canon.differential I J p (b i (angle t, 0))).toLinearMap
      (linearIndependent_shadow (hb.1 i) hp (himm i _)) (hv i t) (hq0 i t) ((h0 _ _).trans hxy)
    exact ⟨h1.1, h1.2.2⟩

/-- **The two descriptions of the framed links of a marked diagram.**  Let `M` be an oriented
three-manifold that is an interval bundle over a surface, and `D` a marked diagram on the surface.
Every framed link of `D` consists of bands that are isotopic to a link drawn by `D` with vertical
vectors, and every link in the interior of `M` drawn by `D` with vertical vectors is isotopic to the
bands of a framed link of `D`. -/
theorem isRealization_isRealisation (hE : finrank ℝ E = 3) (hE' : finrank ℝ E' = 2)
    (o : Manifold.Orientation I M) (hps : Manifold.IsIBundleWithZeroSection I J p sec)
    (D : Diagram.MarkedDiagram J F n) :
    (∀ S, D.IsRealization o p S → ∃ (b : Fin n → ℝ × ℝ → M) (hb : Skein.IsTwistedBandFamily I b),
      S = Skein.bandSet b ∧ ∃ L ε, (toPair D).IsRealisation hE o.toOther p L ε ∧
        (TwistedBands.bandLink hb).IsIsotopic L) ∧
    ∀ L ε, (∀ i t, I.IsInteriorPoint (L.curve i t)) → (toPair D).IsRealisation hE o.toOther p L ε →
      ∃ (b : Fin n → ℝ × ℝ → M) (hb : Skein.IsTwistedBandFamily I b),
        D.IsRealization o p (Skein.bandSet b) ∧ (TwistedBands.bandLink hb).IsIsotopic L := by
  have hfib := Skein.Fibred.isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hp : ContMDiff I J ∞ p := hps.contMDiff_proj
  constructor
  · intro S hS
    obtain ⟨-, b, hb, rfl⟩ := Diagram.MarkedDiagram.isRealization_iff.1 hS
    have himm : ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b i x)) (s, 0)) := fun i s =>
      hb.2.2.1 i s 0 (by norm_num)
    obtain ⟨L, ε, hcore, hvert⟩ := exists_vertical_bandLink hE hE' hfib hp hb.1 himm
    have hint : ∀ i t, I.IsInteriorPoint (L.curve i t) := fun i t => by
      obtain ⟨i, rfl⟩ := ε.surjective i
      rw [hcore]
      exact hb.1.2.2.2.2 i _ 0 (by norm_num)
    refine ⟨b, hb.1, rfl, L, ε, ?_, isIsotopic_of_vertical hE hfib hp hb.1 himm ε hcore hvert⟩
    rw [isRealisation_iff_isMarkedShadow hE hE' hps D L hint hvert ε]
    simp only [hcore, angle_turn]
    exact hb.isMarkedShadow
  · intro L ε hint hL
    have hvert := hL.2.1
    have hsh := (isRealisation_iff_isMarkedShadow hE hE' hps D L hint hvert ε).1 hL
    obtain ⟨b, hb, hcore⟩ := hsh.exists_isRealizationBand hE hE' hps
      (fun i => (contMDiff_curve L _).comp contMDiff_turn) (fun i u => by
        obtain ⟨e, -, h1⟩ := TwistedBands.exists_sign L.isBandFamily (ε i)
        show L.curve (ε i) (turn (u + 2 * Real.pi)) = L.curve (ε i) (turn u)
        rw [turn_add]
        exact (congrArg (fun z : TangentBundle I M => z.proj) (h1 (turn u))).trans rfl)
      (fun i u => hint _ _) fun _ _ _ _ => sameParam_of_curve_eq L ε
    refine ⟨b, hb.1, Diagram.MarkedDiagram.isRealization_iff.2 ⟨⟨_, hps⟩, b, hb, rfl⟩, ?_⟩
    refine isIsotopic_of_vertical hE hfib hp hb.1 (fun i s => hb.2.2.1 i s 0 (by norm_num)) ε
      (fun i t => ?_) hvert
    rw [hcore, turn_angle]

end Published3.Links.MarkedDiagram
