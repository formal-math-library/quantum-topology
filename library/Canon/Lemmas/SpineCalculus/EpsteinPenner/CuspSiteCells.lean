/-
The canonical cells as vertices of the system of horoball vectors.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.Facets
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.HoroballLightCone

/-!
# The canonical cells and the null sites of the cusps

The vectors of the translates of the horoballs of a system of equal volume are the null sites of
a cusped structure. The cells of the Epstein–Penner decomposition are the sets of ideal points of
the sites in contact with a vertex vector, and their convex hulls in the Klein model correspond to
the cones over these sites.

## Main definitions

* `SpineCalculus.EpsteinPenner.cellPoints`: the ideal points of the sites in contact.

## Main results

* `SpineCalculus.EpsteinPenner.isCanonicalCell_iff_exists_isVertex`: the dictionary.
* `SpineCalculus.EpsteinPenner.one_le_polar_cuspSite`: different sites pair to at least one.
* `SpineCalculus.EpsteinPenner.klein_combination_mem_convexHull`,
  `SpineCalculus.EpsteinPenner.exists_combination_of_mem_convexHull`: cones and convex hulls.
-/

noncomputable section

open Set Matrix Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure
open scoped MatrixGroups Pointwise OnePoint

namespace SpineCalculus.EpsteinPenner

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)}

/-- A system of equal volume gives coordinates of the cusps. -/
theorem exists_isCuspCoordinates (hg : S.IsEqualVolumeSystem g) :
    ∃ (m l : Fin k → S.Γ) (a b : Fin k → ℂ), S.IsCuspCoordinates m l g a b := by
  obtain ⟨⟨B, h1, h2, h3⟩, -⟩ := hg
  choose a b hab ha hb using h1
  have hsub : ∀ i, horoball (g i) ⊆ closedHoroball (g i) := fun i =>
    image_mono fun p (hp : 1 < p.t) => hp.le
  exact ⟨B.meridian, B.longitude, a, b, hab, ha, hb, fun i j γ hγ hne =>
    h2 i j γ hγ (hne.mono (inter_subset_inter (image_mono (hsub i)) (hsub j))), h3⟩

variable {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}

/-- The action of an element on vectors is the congruence by either of its matrices. -/
theorem linearAction_eq_congruence {γ : S.Γ} {A : SL(2, ℂ)} (hA : moebius A = γ.1) :
    S.linearAction hΓ γ = congruence A :=
  congruence_eq_of_moebius_eq ((MonoidHom.mem_range.1 (hΓ γ.2)).choose_spec.trans hA.symm)

/-- Each site is the vector of a translate of one of the horoballs. -/
theorem exists_eq_horoballVector (v : CuspSite hΓ g) :
    ∃ i A, moebius A ∈ S.Γ ∧ v.vec = horoballVector (A * g i) := by
  obtain ⟨γ, i, rfl⟩ := v.exists_of_eq
  obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ γ.2)
  refine ⟨i, A, hA.symm ▸ γ.2, ?_⟩
  show S.linearAction hΓ γ (horoballVector (g i)) = _
  rw [linearAction_eq_congruence hA, horoballVector, horoballVector, map_mul,
    Module.End.mul_apply]

/-- The vector of each translate of one of the horoballs is a site. -/
theorem exists_vec_eq (i : Fin k) {A : SL(2, ℂ)} (hA : moebius A ∈ S.Γ) :
    ∃ v : CuspSite hΓ g, v.vec = horoballVector (A * g i) := by
  refine ⟨Orbit.of (⟨moebius A, hA⟩ : S.Γ) i, ?_⟩
  show S.linearAction hΓ _ (horoballVector (g i)) = _
  rw [linearAction_eq_congruence (γ := ⟨moebius A, hA⟩) rfl, horoballVector, horoballVector,
    map_mul, Module.End.mul_apply]

/-- The point at infinity of a site given as a horoball vector. -/
theorem cuspPoint_eq {v : CuspSite hΓ g} {G : SL(2, ℂ)} (h : v.vec = horoballVector G) :
    cuspPoint hΓ g v = moebiusAtInfinity G ∞ := by
  rw [cuspPoint, h, nullPoint_horoballVector]

/-- The group moves the points at infinity of the sites by its Möbius transformations. -/
theorem cuspPoint_smul {γ : S.Γ} {A : SL(2, ℂ)} (hA : moebius A = γ.1) (v : CuspSite hΓ g) :
    cuspPoint hΓ g (γ • v) = moebiusAtInfinity A (cuspPoint hΓ g v) := by
  obtain ⟨i, B, -, hv⟩ := exists_eq_horoballVector v
  have e : (γ • v).vec = horoballVector (A * (B * g i)) := by
    rw [Orbit.vec_smul, linearAction_eq_congruence hA, hv, horoballVector, horoballVector,
      map_mul congruence A, Module.End.mul_apply]
  rw [cuspPoint_eq e, cuspPoint_eq hv, moebiusAtInfinity_mul]

/-- The Hermitian matrix of the vector of a horoball is its point of the light cone. -/
theorem toMatrix_horoballVector (G : SL(2, ℂ)) :
    toMatrix (horoballVector G) = lightConePoint G := by
  have e : toMatrix ((1, 0, 0) : Space) = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix]
  rw [horoballVector, toMatrix_congruence, e]
  rfl

variable (h : S.IsCuspCoordinates m l g a b)

include h in
/-- The points at infinity of different sites differ. -/
theorem cuspPoint_injective : Function.Injective (cuspPoint hΓ g) := fun v v' he => by
  by_contra hne
  have := (cuspSites (hΓ := hΓ) (Fin.pos v.exists_of_eq.choose_spec.choose) h).polar_lt hne
  rw [site_cuspSites, site_cuspSites, polar_self, (vec_cuspSite_mem v).2.2, mul_zero,
    polar_eq_zero_of_nullPoint_eq (vec_cuspSite_mem v).2.2 (vec_cuspSite_mem v').2.2 he] at this
  exact lt_irrefl _ this

include h in
/-- Different sites pair to at least one: their horoballs are disjoint. -/
theorem one_le_polar_cuspSite {v v' : CuspSite hΓ g} (hne : v ≠ v') :
    1 ≤ polar v.vec v'.vec := by
  by_contra! hlt
  set P := polar v.vec v'.vec
  obtain ⟨hv, hv0, hq⟩ := vec_cuspSite_mem v
  obtain ⟨hv', -, hq'⟩ := vec_cuspSite_mem v'
  have hpos : 0 < P := by
    have := (cuspSites (hΓ := hΓ) (Fin.pos v.exists_of_eq.choose_spec.choose) h).polar_lt hne
    rwa [site_cuspSites, site_cuspSites, polar_self, hq, mul_zero] at this
  have hy : v.vec + v'.vec ∈ future := mem_future_of_quad_pos (add_mem_causal hv hv')
    (by rw [quad_add, hq, hq']; linarith)
  have hs : √(quad (v.vec + v'.vec)) = √P := by rw [quad_add, hq, hq', zero_add, zero_add]
  have hmul := smul_ofPoint_rayPoint hy
  rw [hs] at hmul
  have hsqrt : 0 < √P := Real.sqrt_pos.2 hpos
  have key : ∀ u : CuspSite hΓ g, polar u.vec (v.vec + v'.vec) = P →
      polar u.vec (ofPoint (rayPoint _ hy)) < 1 := fun u hu => by
    rw [← hmul, map_smul, smul_eq_mul, mul_comm] at hu
    rw [← mul_lt_mul_iff_left₀ hsqrt, hu, one_mul]
    calc P = √P * √P := (Real.mul_self_sqrt hpos.le).symm
      _ < 1 * √P := mul_lt_mul_of_pos_right (by
          rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
          exact Real.sqrt_lt_sqrt hpos.le hlt) hsqrt
      _ = √P := one_mul _
  refine hne (eq_of_polar_lt_one h (key v ?_) (key v' ?_))
  · rw [map_add, polar_self, hq, mul_zero, zero_add]
  · rw [map_add, polar_self, hq', mul_zero, add_zero, polar_comm]

variable (hk : 0 < k)

/-- The ideal points of the sites in contact with a vector. -/
def cellPoints (x : Space) : Set (OnePoint ℂ) :=
  cuspPoint hΓ g '' contact (cuspSites (hΓ := hΓ) hk h) x

/-- The point of the Klein model of a site is that of its point at infinity. -/
theorem klein_vec (v : CuspSite hΓ g) : klein v.vec = kleinPoint (cuspPoint hΓ g v) :=
  klein_eq_kleinPoint (vec_cuspSite_mem v).1 (vec_cuspSite_mem v).2.1 (vec_cuspSite_mem v).2.2

/-- A site is its height times the vector over its point of the Klein model. -/
theorem height_smul_ofKlein_kleinPoint (v : CuspSite hΓ g) :
    0 < height v.vec ∧ height v.vec • ofKlein (kleinPoint (cuspPoint hΓ g v)) = v.vec := by
  have := height_pos (vec_cuspSite_mem v).1 (vec_cuspSite_mem v).2.1
  exact ⟨this, by rw [← klein_vec, height_smul_ofKlein_klein this.ne']⟩

omit h in
/-- The sites of a set span if and only if their points span the Klein model affinely. -/
theorem affineSpan_eq_top_iff (A : Set (CuspSite hΓ g)) :
    affineSpan ℝ (kleinPoint '' (cuspPoint hΓ g '' A)) = ⊤ ↔
      Submodule.span ℝ (Orbit.vec '' A) = ⊤ := by
  constructor
  · intro htop
    by_contra hne
    obtain ⟨φ, hφ, hφA⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (R := ℝ) (M := Space)
      (Ne.lt_top hne) inferInstance
    obtain ⟨d, rfl⟩ := exists_polar_eq φ
    have hzero : ∀ u ∈ kleinPoint '' (cuspPoint hΓ g '' A), polarAffine d u = 0 := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨hpos, -⟩ := height_smul_ofKlein_kleinPoint v
      rw [← klein_vec]
      refine (mul_eq_zero.1 ?_).resolve_left hpos.ne'
      rw [height_mul_polarAffine_klein d hpos.ne']
      exact (Submodule.mem_bot ℝ).1
        (hφA.le (Submodule.mem_map_of_mem (Submodule.subset_span ⟨v, hv, rfl⟩)))
    refine hφ (LinearMap.ext fun x => ?_)
    have hall : ∀ u, polarAffine d u = 0 := fun u =>
      congrArg (fun F : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ => F u)
        (AffineMap.ext_on (g := AffineMap.const ℝ (Fin 3 → ℝ) (0 : ℝ)) htop fun u hu => hzero u hu)
    have hd : d = 0 := by
      refine eq_zero_of_forall_polar_eq_zero fun y => ?_
      have e : y = height y • ofKlein 0 + (y - height y • ofKlein 0) := by abel
      obtain ⟨u, hu⟩ : ∃ u, y - height y • ofKlein 0 = ofKlein u - ofKlein 0 := by
        refine ⟨kleinMap y, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;>
          simp [ofKlein, height, kleinMap] <;> ring
      rw [e, hu, map_add, map_smul, map_sub, ← polarAffine_apply, ← polarAffine_apply, hall, hall]
      simp
    simp [hd]
  · intro htop
    obtain ⟨v₀, hv₀⟩ : A.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      rw [image_empty, Submodule.span_empty] at htop
      exact (bot_ne_top (α := Submodule ℝ Space)) htop
    set T := kleinPoint '' (cuspPoint hΓ g '' A)
    have hu₀ : kleinPoint (cuspPoint hΓ g v₀) ∈ T := mem_image_of_mem _ (mem_image_of_mem _ hv₀)
    refine (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin 3 → ℝ)
      (Fin 3 → ℝ) ⟨_, hu₀⟩).2
      (Submodule.eq_top_iff'.2 fun w => ?_)
    -- the linear map sending a site to a multiple of a difference of points
    let ψ : Space →ₗ[ℝ] (Fin 3 → ℝ) :=
      kleinMap - height.smulRight (kleinPoint (cuspPoint hΓ g v₀))
    have hψ : ∀ z ∈ Submodule.span ℝ (Orbit.vec '' A), ψ z ∈ vectorSpan ℝ T := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨v, hv, rfl⟩ := hz
        obtain ⟨hpos, -⟩ := height_smul_ofKlein_kleinPoint v
        have e : ψ v.vec =
            height v.vec • (kleinPoint (cuspPoint hΓ g v) -ᵥ kleinPoint (cuspPoint hΓ g v₀)) := by
          rw [← klein_vec v, vsub_eq_sub, smul_sub, klein, smul_smul, mul_inv_cancel₀ hpos.ne',
            one_smul]
          rfl
        rw [e]
        exact Submodule.smul_mem _ _
          (vsub_mem_vectorSpan ℝ (mem_image_of_mem _ (mem_image_of_mem _ hv)) hu₀)
      | zero => rw [map_zero]; exact zero_mem _
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
      | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu
    have := hψ (ofKlein w - ofKlein 0) (htop ▸ Submodule.mem_top)
    have e : ψ (ofKlein w - ofKlein 0) = w := by
      have hm : ∀ u, kleinMap (ofKlein u) = u := fun u => by
        have := klein_ofKlein u
        rwa [klein, height_ofKlein, inv_one, one_smul] at this
      simp [ψ, height_ofKlein, hm]
    rwa [e] at this

omit h in
/-- For an oriented structure the cells are given by the products of the matrices over the group
with the coordinates of the horoballs. -/
theorem isCanonicalCell_iff_products (hΓ : S.Γ ≤ orientationPreserving) (g : Fin k → SL(2, ℂ))
    (P : Set (OnePoint ℂ)) :
    S.IsCanonicalCell g P ↔ S.IsEqualVolumeSystem g ∧ ∃ L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ,
      (∀ i A, moebius A ∈ S.Γ → 1 ≤ L (lightConePoint (A * g i))) ∧
        P = {p | ∃ i A, moebius A ∈ S.Γ ∧ moebiusAtInfinity (A * g i) ∞ = p ∧
          L (lightConePoint (A * g i)) = 1} ∧
        affineSpan ℝ (kleinPoint '' P) = ⊤ :=
  and_congr_right fun _ => exists_congr fun L => by
    rw [forall_horoballOrbit_iff hΓ g fun N => 1 ≤ L N,
      setOf_horoballOrbit_eq hΓ g fun N => L N = 1]

/-- **The cells of the decomposition are the contact sets of the vertex vectors.** -/
theorem isCanonicalCell_iff_exists_isVertex (hg : S.IsEqualVolumeSystem g)
    (P : Set (OnePoint ℂ)) :
    S.IsCanonicalCell g P ↔
      ∃ x, IsVertex (cuspSites (hΓ := hΓ) hk h) x ∧ P = cellPoints (hΓ := hΓ) h hk x := by
  rw [isCanonicalCell_iff_products hΓ]
  constructor
  · rintro ⟨-, L, hL, hP, hspan⟩
    obtain ⟨x, hx⟩ := exists_polar_eq (L ∘ₗ toMatrix)
    have hval : ∀ v : CuspSite hΓ g, ∀ i A, v.vec = horoballVector (A * g i) →
        (cuspSites (hΓ := hΓ) hk h).value v x = L (lightConePoint (A * g i)) := fun v i A e => by
      show polar v.vec x = _
      rw [polar_comm, hx, LinearMap.comp_apply, e, toMatrix_horoballVector]
    have hP' : P = cellPoints (hΓ := hΓ) h hk x := by
      rw [hP]
      ext p
      constructor
      · rintro ⟨i, A, hA, rfl, h1⟩
        obtain ⟨v, hv⟩ := exists_vec_eq (hΓ := hΓ) i hA
        exact ⟨v, (hval v i A hv).trans h1, cuspPoint_eq hv⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨i, A, hA, e⟩ := exists_eq_horoballVector v
        exact ⟨i, A, hA, (cuspPoint_eq e).symm, (hval v i A e).symm.trans hv⟩
    refine ⟨x, ⟨fun v => ?_, ?_⟩, hP'⟩
    · obtain ⟨i, A, hA, e⟩ := exists_eq_horoballVector v
      rw [hval v i A e]
      exact hL i A hA
    · have := (affineSpan_eq_top_iff (contact (cuspSites (hΓ := hΓ) hk h) x)).1
        (by rw [hP'] at hspan; exact hspan)
      exact this
  · rintro ⟨x, hx, hPx⟩
    rw [hPx]
    refine ⟨hg, polar x ∘ₗ ofMatrix, fun i A hA => ?_, Set.ext fun p => ⟨?_, ?_⟩,
      (affineSpan_eq_top_iff _).2 hx.2⟩
    · obtain ⟨v, hv⟩ := exists_vec_eq (hΓ := hΓ) i hA
      rw [LinearMap.comp_apply, ← toMatrix_horoballVector, ofMatrix_toMatrix, ← hv, polar_comm]
      exact hx.1 v
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, A, hA, e⟩ := exists_eq_horoballVector v
      refine ⟨i, A, hA, (cuspPoint_eq e).symm, ?_⟩
      rw [LinearMap.comp_apply, ← toMatrix_horoballVector, ofMatrix_toMatrix, ← e, polar_comm]
      exact hv
    · rintro ⟨i, A, hA, rfl, h1⟩
      obtain ⟨v, hv⟩ := exists_vec_eq (hΓ := hΓ) i hA
      refine ⟨v, ?_, cuspPoint_eq hv⟩
      rw [LinearMap.comp_apply, ← toMatrix_horoballVector, ofMatrix_toMatrix, ← hv,
        polar_comm] at h1
      exact h1

omit h in
/-- The point of a combination of sites lies in the convex hull of their points. -/
theorem klein_combination_mem_convexHull (s : Finset (CuspSite hΓ g))
    (c : CuspSite hΓ g → ℝ) (hc : ∀ v ∈ s, 0 ≤ c v) (h0 : ∑ v ∈ s, c v • v.vec ≠ 0) :
    klein (∑ v ∈ s, c v • v.vec) ∈
      convexHull ℝ (kleinPoint '' (cuspPoint hΓ g '' (s : Set (CuspSite hΓ g)))) := by
  have hH : height (∑ v ∈ s, c v • v.vec) = ∑ v ∈ s, c v * height v.vec := by simp
  have hnn : ∀ v ∈ s, 0 ≤ c v * height v.vec := fun v hv =>
    mul_nonneg (hc v hv) (height_smul_ofKlein_kleinPoint v).1.le
  have hpos : 0 < ∑ v ∈ s, c v * height v.vec := by
    obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    exact Finset.sum_pos' hnn ⟨v, hv, mul_pos ((hc v hv).lt_of_ne fun e => hne (by simp [← e]))
      (height_smul_ofKlein_kleinPoint v).1⟩
  have e : klein (∑ v ∈ s, c v • v.vec) =
      s.centerMass (fun v => c v * height v.vec) fun v => kleinPoint (cuspPoint hΓ g v) := by
    rw [klein, Finset.centerMass, hH]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← klein_vec, klein, smul_smul, mul_assoc,
      mul_inv_cancel₀ (height_smul_ofKlein_kleinPoint v).1.ne', mul_one, map_smul]
  rw [e]
  exact Finset.centerMass_mem_convexHull _ hnn hpos
    fun v hv => mem_image_of_mem _ (mem_image_of_mem _ hv)

/-- A point of the convex hull of the points of finitely many sites is under a combination of
them. -/
theorem exists_combination_of_mem_convexHull (s : Finset (CuspSite hΓ g)) {u : Fin 3 → ℝ}
    (hu : u ∈ convexHull ℝ (kleinPoint '' (cuspPoint hΓ g '' (s : Set (CuspSite hΓ g))))) :
    ∃ c : CuspSite hΓ g → ℝ, (∀ v ∈ s, 0 ≤ c v) ∧ ∑ v ∈ s, c v • v.vec = ofKlein u := by
  classical
  rw [image_image, ← Finset.coe_image, Finset.convexHull_eq] at hu
  obtain ⟨w, hw0, hw1, hwu⟩ := hu
  have e : ofKlein u = ∑ y ∈ s.image (fun v => kleinPoint (cuspPoint hΓ g v)), w y • ofKlein y := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hwu
    have hlin : ∀ y, ofKlein y = ofKlein 0 + (ofKlein y - ofKlein 0) := fun y => by abel
    let Λ : (Fin 3 → ℝ) →ₗ[ℝ] Space :=
      { toFun := fun y => ofKlein y - ofKlein 0
        map_add' := fun y z => by
          refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [ofKlein] <;> ring
        map_smul' := fun c y => by
          refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [ofKlein] <;> ring }
    calc ofKlein u = ofKlein 0 + Λ u := hlin u
      _ = ∑ y ∈ s.image (fun v => kleinPoint (cuspPoint hΓ g v)), w y • (ofKlein 0 + Λ y) := by
          simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw1, one_smul,
            ← map_smul, ← map_sum]
          rw [show ∑ y ∈ s.image (fun v => kleinPoint (cuspPoint hΓ g v)), w y • y = u from hwu]
      _ = _ := Finset.sum_congr rfl fun y _ => congrArg (w y • ·) (hlin y).symm
  choose f hf hfk using fun y (hy : y ∈ s.image fun v => kleinPoint (cuspPoint hΓ g v)) =>
    Finset.mem_image.1 hy
  refine ⟨fun v => ∑ y ∈ (s.image fun v => kleinPoint (cuspPoint hΓ g v)).attach,
    if f y.1 y.2 = v then w y.1 / height v.vec else 0, fun v _ => Finset.sum_nonneg fun y _ => ?_,
    ?_⟩
  · split_ifs
    exacts [div_nonneg (hw0 _ y.2) (height_smul_ofKlein_kleinPoint v).1.le, le_rfl]
  · simp only [Finset.sum_smul]
    rw [Finset.sum_comm, e, ← Finset.sum_attach (s.image _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (f y.1 y.2) (fun v _ hv => by rw [if_neg hv.symm, zero_smul])
      fun hn => absurd (hf y.1 y.2) hn, if_pos rfl]
    obtain ⟨hp, he⟩ := height_smul_ofKlein_kleinPoint (f y.1 y.2)
    rw [hfk y.1 y.2] at he
    conv_lhs => arg 2; rw [← he]
    rw [smul_smul, div_mul_cancel₀ _ hp.ne']

end SpineCalculus.EpsteinPenner
