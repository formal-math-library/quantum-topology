import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.SolidTorusMotion
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Knot.Tube.Narrowed
import Canon.Other.Proofs.Lemmas.Manifold.FillingTransfer
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.SmoothKnot
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.HomologySphere
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# Surgery on a tube as surgery on a smooth Seifert-framed tube

A motion carries a tube in the three-sphere to a smooth one about a knot of space, a reversal and
a twist of its disc factor make that Seifert framed, and surgery along a slope other than the
meridian goes over to surgery along such a slope.

## Main results

* `Canon.exists_diffeomorph_apply_eq_sphereThree`
* `Canon.Slope.exists_eq_ofRat`
* `Canon.IsTube.exists_knot_isDehnSurgery`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open SolidTorus

/-- An orientation-preserving diffeomorphism of the sphere isotopic to the identity takes any point
to any other. -/
theorem exists_diffeomorph_apply_eq_sphereThree (x y : SphereThree) :
    ∃ D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D ∧
      AreIsotopic (Homeomorph.refl SphereThree) D.toHomeomorph ∧ D x = y := by
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨g, hg, hgx⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) (F := SphereThree) isOpen_univ
    isPreconnected_univ (mem_univ x) (mem_univ y)
  obtain ⟨D, rfl⟩ := hg.exists_diffeomorph
  refine ⟨D, hg.isCompactlyIsotopicToId.isOrientationPreserving, ?_, hgx⟩
  obtain ⟨Φ, hΦ, -, h0, h1, -⟩ := hg
  obtain ⟨h, hh, hhG⟩ := exists_areIsotopic_of_bijective
    (G := fun p : unitInterval × SphereThree => Φ p.1 p.2)
    (hΦ.continuous.comp (f := fun p : unitInterval × SphereThree => ((p.1 : ℝ), p.2))
      (by fun_prop))
    (fun t => (Φ t).bijective) h0
  rwa [show D.toHomeomorph = h from Homeomorph.ext fun p =>
    ((congrFun h1 p).symm.trans (hhG p).symm : D p = h p)]

/-- Every slope has a rational coefficient or is the meridian. -/
theorem Slope.exists_eq_ofRat (s : Slope) : ∃ r, s = Slope.ofRat r := by
  obtain ⟨⟨C, hC⟩, rfl⟩ := Quotient.exists_rep s
  obtain ⟨r, h, e⟩ := exists_ofRat_isRepresentedBy hC
  exact ⟨r, e⟩

/-- A change of coordinates of the torus which keeps the longitudinal one turns the coefficient
`p / q` into one with the same denominator. -/
private theorem exists_torusHomeomorph (k : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ g : Torus ≃ₜ Torus, (∀ t : Torus, g t = (t.1, t.1 ^ (-k) * t.2 ^ ε)) ∧
      (∀ t : Torus, g.symm t = (t.1, (t.1 ^ k * t.2) ^ ε)) ∧ ∀ p q : ℤ,
        g '' range (torusCurve p q) = range (torusCurve (ε * p - k * q) q) := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let g : Torus ≃ₜ Torus :=
    { toFun := fun t => (t.1, t.1 ^ (-k) * t.2 ^ ε)
      invFun := fun t => (t.1, (t.1 ^ k * t.2) ^ ε)
      left_inv := fun t => Prod.ext rfl (by
        show (t.1 ^ k * (t.1 ^ (-k) * t.2 ^ ε)) ^ ε = t.2
        rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul, ← zpow_mul, hεε,
          zpow_one])
      right_inv := fun t => Prod.ext rfl (by
        show t.1 ^ (-k) * ((t.1 ^ k * t.2) ^ ε) ^ ε = t.2
        rw [← zpow_mul, hεε, zpow_one, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero,
          one_mul])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨g, fun t => rfl, fun t => rfl, fun p q => ?_⟩
  rw [← range_comp]
  refine congrArg range (funext fun z => Prod.ext rfl ?_)
  show (z ^ q) ^ (-k) * (z ^ p) ^ ε = z ^ (ε * p - k * q)
  rw [← zpow_mul, ← zpow_mul, ← zpow_add]
  ring_nf

/-- Changes of the parameters that keep the radius keep the closed tube. -/
private theorem knotExterior_comp {g : Circle × ℂ → SphereThree} (R : Circle × ℂ → Circle × ℂ)
    (hR : Surjective R) (hn : ∀ p, ‖(R p).2‖ = ‖p.2‖) :
    knotExterior (closedUnitTube (g ∘ R)) = knotExterior (closedUnitTube g) := by
  simp only [tubeExterior, iUnion_const]
  refine congrArg compl (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨((R (p.1, p.2)).1, ⟨(R (p.1, p.2)).2, mem_closedBall_zero_iff.2
      ((hn _).trans_le (mem_closedBall_zero_iff.1 p.2.2))⟩), (hn _).trans_lt hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := hR (p.1, (p.2 : ℂ))
    have hq' : ‖q.2‖ = ‖(p.2 : ℂ)‖ := by rw [← hn q, hq]
    exact ⟨(q.1, ⟨q.2, mem_closedBall_zero_iff.2
      (hq'.trans_le (mem_closedBall_zero_iff.1 p.2.2))⟩), hq'.trans_lt hp, congrArg g hq⟩

/-- Every tube in the sphere is carried by a homeomorphism of the exteriors which keeps the
parameters of the tori to a smooth one whose core is a knot of space ambient isotopic to its
core. -/
theorem IsTube.exists_knot_openTube {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    ∃ (L : Knot) (g : Circle × ℂ → SphereThree) (hg : IsTube (closedUnitTube g)),
      IsOpenEmbedding g ∧ IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ g ∧
      (range fun z : Circle => g (z, 0)) = L.1.sphereImage ∧
      AreAmbientIsotopic (tubeCore τ) L.1.sphereImage ∧
      ∃ e : knotExterior τ ≃ₜ knotExterior (closedUnitTube g),
        ∀ t, e (hτ.isTubeFamily.boundaryTorus () t) = hg.isTubeFamily.boundaryTorus () t := by
  obtain ⟨f, hf, hfτ⟩ := id hτ
  obtain ⟨Φ, hΦi, r, ⟨hr0, hr1⟩, hsm⟩ :=
    IsTube.exists_isSmoothTube Smoothing.handleStraightens hf
  obtain ⟨x, hx⟩ := hsm.isSmoothKnot_tubeCore.exists_notMem
  obtain ⟨D, -, hDi, hDx⟩ := exists_diffeomorph_apply_eq_sphereThree x SphereThree.northPole
  obtain ⟨g₀, hg₀, hs, hd, hgρ⟩ := id hsm
  have hl₀ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ g₀ := fun p => by
    refine isLocalDiffeomorphAt_of_injOn isOpen_univ hs.contMDiffOn hg₀.injective.injOn
      (fun y _ => ⟨hd y, ?_⟩) (mem_univ p)
    let B : (EuclideanSpace ℝ (Fin 1) × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) g₀ y
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.toLinearMap) (by simp [Complex.finrank_real_complex])).1 (hd y)
  set g := D ∘ g₀ with hg
  have hgo : IsOpenEmbedding g := D.toHomeomorph.isOpenEmbedding.comp hg₀
  have hgl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ g := fun p =>
    (hl₀ p).comp (K := 𝓡 3) (P := SphereThree) (D.isLocalDiffeomorph _)
  have hgT : IsTube (closedUnitTube g) := ⟨g, hgo, fun _ => rfl⟩
  have hgs : IsSmoothTube (closedUnitTube g) := ⟨g, hgo, hgl.contMDiff,
    fun p => ((hgl p).mfderivToContinuousLinearEquiv (by simp)).injective, fun _ => rfl⟩
  let M : SphereThree ≃ₜ SphereThree := Φ.trans D.toHomeomorph
  have hMρ : ∀ p : SolidTorus,
      closedUnitTube g p = M (f (squeezeTube r (squeezeTube 1 (p.1, p.2)))) := fun p =>
    congrArg D (hgρ p).symm
  have himage : tubeCore (closedUnitTube g) = M '' tubeCore τ := by
    rw [tubeCore, tubeCore, ← range_comp]
    exact congrArg range (funext fun z => by simp [hMρ, hfτ, core])
  obtain ⟨L, hL, hLK⟩ := hgs.isSmoothKnot_tubeCore.exists_link_sphereImage_eq fun hN => by
    obtain ⟨z, hz⟩ := hN
    exact hx ⟨z, (hgρ _).trans (D.injective (hz.trans hDx.symm))⟩
  obtain ⟨H, hHo, hHb⟩ := exists_homeomorph_narrow hf hr0 hr1.le
  refine ⟨⟨L, hL⟩, g, hgT, hgo, hgl, hLK.symm, ⟨M, ?_, himage.trans rfl ▸ hLK.symm⟩,
    (H.trans M).subtype fun y => ?_, fun t => Subtype.ext ?_⟩
  · exact AreIsotopic.trans_congr hΦi hDi
  · simp only [tubeExterior, iUnion_const, mem_compl_iff]
    refine not_congr ?_
    rw [show closedUnitTube g = M ∘ fun p : SolidTorus =>
        f (squeezeTube r (squeezeTube 1 (p.1, p.2))) from funext hMρ, image_comp, ← hHo,
      show τ = fun p : SolidTorus => f (p.1, p.2) from funext hfτ,
      show (H.trans M) y = M (H y) from rfl, M.injective.mem_set_image,
      H.injective.mem_set_image]
  · show M (H (τ (boundaryMap t))) = closedUnitTube g (boundaryMap t)
    rw [hMρ, hfτ, hHb]

/-- Surgery on a tube in the sphere along a slope other than the meridian is surgery with a finite
coefficient on a Seifert-framed smooth tube of a knot of space ambient isotopic to the core. -/
theorem IsTube.exists_knot_isDehnSurgery {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    {s : Slope} (hs : s ≠ Slope.meridian) {N : Type*} [TopologicalSpace N]
    (hN : IsDehnSurgery τ s N) :
    ∃ (L : Knot) (T : Circle × ℂ → SphereThree) (p q : ℤ) (hpq : IsCoprime p q), q ≠ 0 ∧
      AreAmbientIsotopic (tubeCore τ) L.1.sphereImage ∧
      IsSeifertFramedTube (ManifoldOrientation.sphere 3) L.1.sphereImage T ∧
      IsDehnSurgery (closedUnitTube T) (Slope.ofCoprime p q hpq) N := by
  obtain ⟨L, g, hg, hgo, hgl, hgL, hKL, e, he⟩ := hτ.exists_knot_openTube
  have hNg : IsDehnSurgery (closedUnitTube g) s N := by
    obtain ⟨_, hN⟩ := hN
    exact ⟨hg.isTubeFamily, hN.transfer e (fun _ => .refl _) (fun _ t => he t)
      fun _ C hC => by
        rwa [show (⇑(Homeomorph.refl Torus)) = id from rfl, image_id]⟩
  obtain ⟨C, ε, hε, hC, hCn, hCs, hCT⟩ : ∃ (C : Circle × ℂ → Circle × ℂ) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧ IsOrientedTube (ManifoldOrientation.sphere 3) L.1.sphereImage (g ∘ C) ∧
      (∀ p, ‖(C p).2‖ = ‖p.2‖) ∧ Surjective C ∧
      ∀ z w : Circle, C (z, w) = (z, ((w ^ ε : Circle) : ℂ)) := by
    rcases isOrientedTube_or_discConj (o := ManifoldOrientation.sphere 3) hgo hgl hgL with h | h
    · exact ⟨id, 1, .inl rfl, h, fun _ => rfl, surjective_id, fun z w => by simp⟩
    · exact ⟨discConj, -1, .inr rfl, h, fun p => Complex.norm_conj _, discConj.surjective,
        fun z w => Prod.ext rfl (by
          show (starRingEnd ℂ) (w : ℂ) = ((w ^ (-1 : ℤ) : Circle) : ℂ)
          rw [zpow_neg_one, Circle.coe_inv_eq_conj])⟩
  obtain ⟨k, hT⟩ := hC.exists_isSeifertFramedTube_comp_discTwist isIntegralHomologySphere_sphereThree
  set T := (g ∘ C) ∘ discTwist k
  have hTt : IsTube (closedUnitTube T) := ⟨T, hT.elim fun h _ => h.isOpenEmbedding, fun _ => rfl⟩
  obtain ⟨G, -, hG, hGc⟩ := exists_torusHomeomorph k hε
  have hext : knotExterior (closedUnitTube T) = knotExterior (closedUnitTube g) :=
    knotExterior_comp (g := g) (C ∘ discTwist k) (hCs.comp (discTwist k).surjective) fun p => by
      simp [discTwist_apply, hCn, Circle.norm_coe]
  obtain ⟨r, rfl⟩ := s.exists_eq_ofRat
  cases r using OnePoint.rec with
  | infty => exact absurd rfl hs
  | coe r =>
    have hgen : IsCoprime (ε * r.num - k * r.den) (r.den : ℤ) := by
      have h : IsCoprime (ε * r.num) (r.den : ℤ) :=
        IsCoprime.mul_left (by
          rcases hε with rfl | rfl
          exacts [isCoprime_one_left, isCoprime_one_left.neg_left]) (Rat.isCoprime_num_den r)
      simpa [sub_eq_add_neg] using h.add_mul_right_left (-k)
    refine ⟨L, T, _, r.den, hgen, by exact_mod_cast r.den_nz, hKL, hT, ?_⟩
    obtain ⟨_, hN⟩ := hNg
    refine ⟨hTt.isTubeFamily, hN.transfer (Homeomorph.setCongr hext.symm) (fun _ => G)
      (fun _ t => Subtype.ext ?_) fun _ D hD =>
        Slope.IsRepresentedBy.map_ofCoprime (h := Rat.isCoprime_num_den r) G (hGc _ _) hD⟩
    show g (t.1, (t.2 : ℂ)) = T ((G t).1, ((G t).2 : ℂ))
    obtain ⟨u, rfl⟩ := G.symm.surjective t
    rw [G.apply_symm_apply, hG]
    show g (u.1, _) = g (C (discTwist k (u.1, (u.2 : ℂ))))
    rw [discTwist_apply, ← Circle.coe_mul, hCT]

end Canon

end
