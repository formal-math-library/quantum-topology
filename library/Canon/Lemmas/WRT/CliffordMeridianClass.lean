/-
The systems of meridians of the splitting along the Clifford torus have the class of the meridian.
-/
import Canon.WRT.SkeinHermitianForm
import Canon.Lemmas.Skein.MirrorConj
import Canon.Lemmas.Skein.SimpleSkein
import Canon.Lemmas.Skein.TorusCurveSpan
import Canon.Lemmas.Skein.TorusGenerators
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Lemmas.WRT.SkeinHermitianFormLaws

/-!
# The meridians of the Clifford torus

A loop of the Clifford torus with connected complement is not null-homotopic.  If it bounds a
singular disc in the closed first solid torus, its degree along the first coordinate is zero, so
it is joined to the curve of slope `(0, 1)` by families of cores, and its class in the skein
algebra is a power of `-A³` times the class of that curve.  Both classes are fixed by the mirror
image with conjugated coefficients, so at a primitive tenth root of unity, where `-A³` has odd
order, the power is `1`.

It contains lemmas, over the helper `WRT.Clifford.firstAngle`, the direction of the first
coordinate.

## Main results

* `Skein.exists_zpow_smul_curveClass_eq`: a loop of degrees `(0, ±1)` has, up to a power of
  `-A³`, the class of the meridian.
* `WRT.Clifford.curveClass_eq_of_isMeridianSystem`: every system of meridians of the splitting
  along the Clifford torus has the class of the meridian.
-/

open scoped Manifold ContDiff
open Set Metric Skein QuantumRep

noncomputable section

namespace Skein

/-- **A loop isotopic to the meridian, up to the framing.**  A smooth closed curve of the torus
which lifts to a curve of the plane advancing by `(0, q)`, `q = ±1`, has as its class a power of
`-A³` times the class of the curve of slope `(0, 1)`. -/
theorem exists_zpow_smul_curveClass_eq (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n) (i : Fin n) {c : ℝ → ℝ × ℝ} {q : ℤ}
    (hc : ContDiff ℝ ∞ c)
    (hK : ∀ s, (Circle.exp (2 * Real.pi * (c s).1), Circle.exp (2 * Real.pi * (c s).2)) =
      K i (2 * Real.pi * s))
    (hper : ∀ s, c (s + 1) = c s + (((0 : ℤ) : ℝ), (q : ℝ))) (hder : ∀ s, deriv c s ≠ 0)
    (hinj : ∀ s s' (a b : ℤ), c s' = c s + ((a : ℝ), (b : ℝ)) → ∃ k : ℤ, s' = s + k)
    (hq : q = 1 ∨ q = -1) :
    ∃ k : ℤ, curveClass Surface.torusOrientation R A (range (K i)) =
      (((-(A ^ 3)) ^ k : Rˣ) : R) •
        curveClass Surface.torusOrientation R A (torusCurve 0 1) := by
  have hdet : (0 : ℤ) * 0 - q * -q = 1 := by rcases hq with rfl | rfl <;> norm_num
  have hπ := isLatticeCover_frameCover_int hdet
  have ho : (Manifold.Orientation.euclidean 3).Preserves
      (thickenedOrientation Surface.torusOrientation)
      (frameCover (((0 : ℤ) : ℝ), (q : ℝ)) (((-q : ℤ) : ℝ), ((0 : ℤ) : ℝ))) :=
    preserves_frameCover_int hdet
  have hlift := isPlanarLift_frame hc hper hder hinj (R := -q) (S := 0) (d := 1) hdet
    (one_mul 0).symm (one_mul q).symm
  have hci : (K.component i).carrier = range (K i) := by
    ext z
    simp only [Knot.Link.carrier, mem_iUnion]
    exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨0, hz⟩⟩
  obtain ⟨L, hL⟩ : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) = range (K i) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [← hci]
    exact exists_framedLink_carrier_prod_Icc (K.component i)
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num)
  have himg := frameCover_image_bandSet_liftBand K i hK hdet
  have hb := hlift.isBandFamilyMod_liftBand
  have hLim := hL.trans himg.symm
  rw [liftBand_eq_bandMap] at hb hLim
  have hmem : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L ∈
      coreKnotClasses hπ (thickenedOrientation Surface.torusOrientation) R A
        (fun s => !₂[s, 0, 0]) := by
    rw [← hlift.eq_axis_of_forall_isCoreFamily
      fun _ h => coreKnotClasses_eq_of_isCoreFamily hπ _ R A h]
    exact ⟨_, L, contDiff_const, fun _ => rfl, hb, hLim, rfl⟩
  obtain ⟨w, L', -, -, hbw, hL', hx⟩ := hmem
  obtain ⟨k, hk⟩ := hπ.exists_zpow_smul_mk_eq_of_core_eq ho R A isBandFamilyMod_axis_upright hbw
    (fun i s => by fin_cases i; simp [NormalBand.bandMap])
  have hcurve : torusCurve 0 q = torusCurve 0 1 := by
    rcases hq with rfl | rfl
    · rfl
    · simpa using torusCurve_neg_neg 0 1
  have hcop : IsCoprime (0 : ℤ) q :=
    isCoprime_zero_left.2 (by rcases hq with rfl | rfl <;> norm_num)
  refine ⟨k, ?_⟩
  rw [curveClass_eq_mk_of_coe_eq _ R A hL, hx, FramedLink.ext (L' := hπ.link hbw) hL', hk,
    ← hcurve, curveClass_of_boundaryless]
  refine congrArg (_ • ·) (congrArg _ (FramedLink.ext ?_))
  rw [hπ.coe_link, bandSet_axis_upright, frameCover_image_fst_axis,
    coe_ofSet_torusCurve_prod_Icc hcop (by norm_num)]

end Skein

namespace WRT.Clifford

/-- The direction of the first complex coordinate of a point of the sphere. -/
def firstAngle (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Circle :=
  Circle.exp (Complex.arg (coord₁ (x : EuclideanSpace ℝ (Fin 4))))

/-- The direction of the first coordinate is continuous outside the second solid torus. -/
theorem continuousOn_firstAngle : ContinuousOn firstAngle (upper : Set _)ᶜ := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  have hc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      coord₁ (x : EuclideanSpace ℝ (Fin 4)) :=
    contDiff_coord₁.continuous.comp continuous_subtype_val
  have hne : ∀ x ∈ (upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ,
      coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun x hx => by
    refine (normSq₁_pos_iff _).1 ?_
    rw [mem_compl_iff, SetLike.mem_coe, mem_upper_iff, not_lt] at hx
    linarith [normSq_add x]
  refine (hc.continuousOn.div (Complex.continuous_ofReal.comp hc.norm).continuousOn
    fun x hx => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne x hx))).congr fun x hx => ?_
  show (firstAngle x : ℂ) = coord₁ (x : EuclideanSpace ℝ (Fin 4)) /
    (‖coord₁ (x : EuclideanSpace ℝ (Fin 4))‖ : ℂ)
  rw [firstAngle, Circle.coe_exp,
    eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne x hx))), mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

/-- On the torus the direction of the first coordinate is the first coordinate. -/
theorem firstAngle_bicollar (p : Circle × Circle) : firstAngle (bicollar (p, 0)) = p.1 := by
  have hw : (0 : ℝ) < √(1 - weight 0) := Real.sqrt_pos.2 (sub_pos.2 (weight_lt_one 0))
  rw [firstAngle, coord₁_bicollar, Complex.arg_real_mul _ hw, Circle.exp_arg]

/-- A loop which bounds a singular disc in the closed first solid torus has degree zero along
the first coordinate. -/
theorem degree_fst_eq_zero {f : C(Circle, Circle × Circle)}
    {D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hD : ContinuousOn D (closedBall 0 1))
    (hDu : ∀ w ∈ closedBall (0 : ℂ) 1, D w ∉ upper) (hDi : InjOn D (sphere 0 1))
    (hDr : D '' sphere 0 1 = range fun z => bicollar (f z, 0)) :
    Circle.degree (ContinuousMap.fst.comp f) = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let G : C(closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun w => firstAngle (D w), continuousOn_firstAngle.comp_continuous hD.domRestrict
      fun w => hDu w w.2⟩
  choose r hr hr' using fun z : Circle =>
    hDr.superset (mem_range_self z : bicollar (f z, 0) ∈ range fun z => bicollar (f z, 0))
  have hrc : Continuous fun z => (⟨r z, hr z⟩ : sphere (0 : ℂ) 1) := by
    have he : Topology.IsEmbedding fun w : sphere (0 : ℂ) 1 => D w :=
      ((hD.mono sphere_subset_closedBall).domRestrict.isClosedEmbedding
        fun a b e => Subtype.ext (hDi a.2 b.2 e)).isEmbedding
    exact he.continuous_iff.2 (((contMDiff_bicollar.continuous).comp
      (f.continuous.prodMk continuous_const)).congr fun z => (hr' z).symm)
  let r' : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨r z, sphere_subset_closedBall (hr z)⟩,
      (continuous_subtype_val.comp hrc).subtype_mk _⟩
  have hG : ContinuousMap.fst.comp f = G.comp r' := by
    ext1 z
    show (f z).1 = firstAngle (D (r z))
    rw [hr' z, firstAngle_bicollar]
  obtain ⟨w, hw⟩ := id_nullhomotopic (closedBall (0 : ℂ) 1)
  rw [hG, Circle.degree_eq_zero_iff_nullhomotopic]
  simpa using (ContinuousMap.Nullhomotopic.comp_right ⟨w, hw⟩ G).comp_left r'

/-- **The meridians of the Clifford torus.**  At a primitive tenth root of unity every system of
meridians of a splitting along the Clifford torus has the class of the curve of slope `(0, 1)`. -/
theorem curveClass_eq_of_isMeridianSystem
    {s : HeegaardSplitting Surface.torusOrientation 1} (hu : s.upper = upper)
    (hb : s.bicollar = bicollar) {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * 5))
    {γ : Fin 1 → Set (Circle × Circle)} (hγ : s.IsMeridianSystem γ) (i : Fin 1) :
    curveClass Surface.torusOrientation ℂ A (γ i) =
      curveClass Surface.torusOrientation ℂ A (torusCurve 0 1) := by
  obtain ⟨hloop, -, hconn, hdisc⟩ := hγ
  obtain ⟨D, hD, hDu, hDi, hDr⟩ := hdisc i
  obtain ⟨e, hsm, hper, hd, hinj, hr⟩ := (hloop i).exists_periodic
  let K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 :=
    ⟨fun _ => e, fun _ => hsm, fun _ => hper, fun _ => hd,
      fun j j' a b hab => ⟨Subsingleton.elim j j', hinj a b hab⟩⟩
  obtain ⟨c, p, q, hc, hK, hcper, hcder, hcinj, hpq⟩ := K.exists_torus_lift 0
  let f : C(Circle, Circle × Circle) :=
    ⟨Manifold.circleDescent e, (Manifold.contMDiff_circleDescent hsm hper).continuous⟩
  have hfe : ∀ t, f (Circle.exp t) = e t := Manifold.circleDescent_exp hper
  have hfr : range f = γ i := by
    rw [← hr, ← funext hfe, range_comp' f Circle.exp, Circle.exp_surjective.range_eq, image_univ]
  have hfemb : Topology.IsEmbedding f :=
    (f.continuous.isClosedEmbedding
      (Manifold.injective_circleDescent fun a b h => hinj a b h)).isEmbedding
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hcx : ∀ t, c (t / (2 * Real.pi) + 1) = c (t / (2 * Real.pi)) + ((p : ℝ), (q : ℝ)) :=
    fun t => hcper _
  have hexp : ∀ t, (Circle.exp (2 * Real.pi * (c (t / (2 * Real.pi))).1),
      Circle.exp (2 * Real.pi * (c (t / (2 * Real.pi))).2)) = f (Circle.exp t) := fun t => by
    rw [hK, hfe, mul_div_cancel₀ _ hpi]
  have hdeg1 : Circle.degree (ContinuousMap.fst.comp f) = p :=
    Circle.degree_eq_of_lift (F := fun t => 2 * Real.pi * (c (t / (2 * Real.pi))).1)
      (by have := hc.continuous; fun_prop) (fun t => congrArg Prod.fst (hexp t)) (t := 0)
      (by rw [add_div, div_self hpi, hcx, Prod.fst_add]; ring)
  have hdeg2 : Circle.degree (ContinuousMap.snd.comp f) = q :=
    Circle.degree_eq_of_lift (F := fun t => 2 * Real.pi * (c (t / (2 * Real.pi))).2)
      (by have := hc.continuous; fun_prop) (fun t => congrArg Prod.snd (hexp t)) (t := 0)
      (by rw [add_div, div_self hpi, hcx, Prod.snd_add]; ring)
  -- the loop has degrees `(0, ±1)`
  have hne : ¬ (p = 0 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩
    have h0 : Torus.loopClass f = 0 := by
      ext j
      fin_cases j
      · exact hdeg1
      · exact hdeg2
    have hU : (⋃ j, γ j) = γ i := subset_antisymm
      (iUnion_subset fun j => by rw [Subsingleton.elim j i]) (subset_iUnion γ i)
    rw [hU, ← hfr] at hconn
    exact (Surface.IsSimpleClosedCurve.isContractibleCurve_torus_iff_not_isConnected_compl
      ⟨f, hfemb, rfl⟩).1
        ((Surface.isContractibleCurve_range_torus_iff_loopClass_eq_zero hfemb).2 h0) hconn
  have hp : p = 0 := by
    rw [← hdeg1]
    refine degree_fst_eq_zero hD (fun w hw => hu ▸ hDu w hw) hDi ?_
    rw [hDr, ← hfr, ← range_comp, hb]
    rfl
  subst hp
  have hq : q = 1 ∨ q = -1 :=
    Int.isUnit_iff.1 (isCoprime_zero_left.1 (hpq.resolve_left fun h => hne h))
  obtain ⟨k, hk⟩ := exists_zpow_smul_curveClass_eq ℂ A K 0 hc hK hcper hcder hcinj hq
  rw [show range (K 0) = γ i from hr] at hk
  -- the power of `-A³` is real
  set u : ℂˣ := (-(A ^ 3)) ^ k
  set m := curveClass Surface.torusOrientation ℂ A (torusCurve 0 1)
  have hc' := conj_eq_inv_of_isPrimitiveRoot hA (by norm_num)
  have hm0 : m ≠ 0 := by
    have h := (linearIndependent_repFamily_torusThreaded ℂ A).ne_zero
      (some ⟨(0, 1), Or.inr ⟨rfl, one_pos⟩⟩)
    simpa [TorusProductToSum.repFamily,
      torusThreaded_of_isCoprime ℂ A (isCoprime_zero_left.2 isUnit_one)] using h
  have hreal : starRingEnd ℂ (u : ℂ) = (u : ℂ) := by
    have h := congrArg (mirrorConj Surface.torusOrientation hc') hk
    rw [map_smulₛₗ, mirrorConj_curveClass hc', mirrorConj_curveClass hc', hk] at h
    exact (smul_left_injective ℂ hm0 h).symm
  have h5 : A ^ 5 = -1 := Units.ext <| by
    push_cast
    exact ((IsPrimitiveRoot.coe_units_iff.2 hA).pow (by norm_num)
      (show 2 * 5 = 5 * 2 by norm_num)).eq_neg_one_of_two_right
  have hu5 : (u : ℂ) ^ 5 = 1 := by
    have h1 : (-(A ^ 3)) ^ (5 : ℤ) = 1 := by
      rw [show ((5 : ℤ)) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast, neg_pow, ← pow_mul,
        show 3 * 5 = 5 * 3 from rfl, pow_mul A 5 3, h5]
      norm_num
    have h2 : u ^ (5 : ℤ) = 1 := by rw [← zpow_mul, mul_comm, zpow_mul, h1, one_zpow]
    rw [show ((5 : ℤ)) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast] at h2
    simpa using congrArg (Units.val) h2
  obtain ⟨r, hr'⟩ := Complex.conj_eq_iff_real.1 hreal
  rw [hr', ← Complex.ofReal_pow, Complex.ofReal_eq_one] at hu5
  have hodd : Odd 5 := by decide
  rw [hk, hr', (hodd.strictMono_pow).injective (hu5.trans (one_pow 5).symm), Complex.ofReal_one,
    one_smul]

end WRT.Clifford

end
