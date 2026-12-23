import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatEmbedding
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.TunnelPush
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# The exterior of a plat is carried by its upper handlebody

A framed link in the complement of a plat is moved off the tunnel and the point at infinity by
general position and then pushed above the plane. So every link is isotopic to the image of a
link in the thickened twice-punctured disc.

## Main results

* `Canon.PlatModel.exists_isIsotopic_map_platEmbedding`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Module
open Canon.Skein (twicePuncturedDisc)
open Canon.Skein.TwicePuncturedDisc (discModel)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {K : Knot}

lemma isClosed_platSet (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) : IsClosed (platSet f) :=
  (straighten.toHomeomorph.isClosed_image.2 (isClosed_cups.inter
      (isClosed_le continuous_const (continuous_coord 2)))).union
    ((lowerMap f).toHomeomorph.isClosed_image.2 (isClosed_cups.inter
      (isClosed_le (continuous_coord 2) continuous_const)))

/-- The finite part of the complement of a plat. -/
def finiteComplement (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) : TopologicalSpace.Opens E :=
  ⟨(platSet f)ᶜ, (isClosed_platSet f).isOpen_compl⟩

/-- A map of space that carries an open set off the plat, as a map of that set into the complement
of the plat in the sphere. -/
def complementMap (hK : K.1.image = platSet f) (h : E → E) {U : TopologicalSpace.Opens E}
    (hh : MapsTo h U (platSet f)ᶜ) (x : U) : K.sphereComplement :=
  ⟨toSphereThree (h x), fun ⟨_, hp, he⟩ => hh x.2 (toSphereThree_injective he ▸ hK ▸ hp)⟩

section

variable (hK : K.1.image = platSet f) {h g : E → E} {U : TopologicalSpace.Opens E}
  (hh : MapsTo h U (platSet f)ᶜ)
  (hhs : ContDiff ℝ ∞ h) (hgs : ContDiff ℝ ∞ g) (hgh : LeftInverse g h)

include hhs in
lemma contMDiff_complementMap : ContMDiff (𝓡 3) (𝓡 3) ∞ (complementMap hK h hh) :=
  fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
    ((contMDiff_toSphereThree.comp (hhs.contMDiff.comp contMDiff_subtype_val)) x)

include hgh in
lemma injective_complementMap : Injective (complementMap hK h hh) := fun _ _ e =>
  Subtype.ext (hgh.injective (toSphereThree_injective (congrArg Subtype.val e)))

include hhs hgs hgh in
lemma bijective_mfderiv_complementMap (x : U) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) (complementMap hK h hh) x) := by
  have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) (complementMap hK h hh) x) := by
    intro v w e
    have hc := contMDiff_complementMap hK hh hhs
    have e1 := mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp) (x := x))
      (g := (Subtype.val : K.sphereComplement → SphereThree))
    have e2 : mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ complementMap hK h hh) x =
        (mfderiv (𝓡 3) (𝓡 3) toSphereThree (h x)).comp
          ((fderiv ℝ h x).comp (ContinuousLinearMap.id ℝ E)) := by
      refine (mfderiv_comp x (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        ((hhs.contMDiff.comp contMDiff_subtype_val).mdifferentiableAt (by simp))).trans ?_
      congr 1
      refine (mfderiv_comp x (hhs.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))).trans ?_
      rw [mfderiv_eq_fderiv, mfderiv_opens_val]
      rfl
    have hd : Injective (fderiv ℝ h x) := by
      refine Injective.of_comp (f := fderiv ℝ g (h x)) ?_
      rw [← ContinuousLinearMap.coe_comp, ← fderiv_comp (x : E) (hgs.differentiable (by simp) _)
        (hhs.differentiable (by simp) _), show g ∘ h = id from funext hgh, fderiv_id]
      exact injective_id
    have key : mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ complementMap hK h hh) x v =
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ complementMap hK h hh) x w :=
      (DFunLike.congr_fun e1 v).trans ((congrArg _ e).trans (DFunLike.congr_fun e1 w).symm)
    rw [e2] at key
    exact hd (mfderiv_toSphereThree_injective _ key)
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (differential (𝓡 3) (𝓡 3) (complementMap hK h hh) x).toLinearMap)).1 hinj⟩

end

/-- A framed link in the complement of a plat is isotopic to one that misses infinity. -/
lemma exists_isIsotopic_notMem_pole (L : FramedLink (𝓡 3) K.sphereComplement) :
    ∃ L' : FramedLink (𝓡 3) K.sphereComplement, L.IsIsotopic L' ∧
      ∀ p ∈ L'.image, p.1 ≠ SphereThree.northPole := by
  obtain ⟨L', hiso, -, hd⟩ := Skein.exists_isotopic_disjoint (ι := Unit) finrank_euclideanSpace_fin L
    (k := fun _ _ => (⟨SphereThree.northPole, K.1.northPole_notMem_sphereImage⟩ : K.sphereComplement))
    (fun _ => contMDiff_const) (fun _ _ => rfl) isOpen_univ (subset_univ _)
  exact ⟨L', hiso, fun p hp e => disjoint_left.1 (hd ()) hp ⟨0, Subtype.ext e.symm⟩⟩

variable (hf : f '' endPoints = endPoints) (hK : K.1.image = platSet f)
include hf hK

/-- A framed link in the complement of a plat is isotopic to one that misses infinity and the
tunnel. -/
lemma exists_isIsotopic_disjoint_tunnel (L : FramedLink (𝓡 3) K.sphereComplement) :
    ∃ L' : FramedLink (𝓡 3) K.sphereComplement, L.IsIsotopic L' ∧
      ∀ p ∈ L'.image, ∃ q : E, toSphereThree q = p.1 ∧ q ∉ lowerMap f '' tunnel := by
  obtain ⟨L₁, hiso₁, hpole⟩ := exists_isIsotopic_notMem_pole L
  set Θ := (lowerMap f).toHomeomorph
  set C : Set E := Θ.symm '' (ofSphereThree '' (Subtype.val '' L₁.image)) with hC
  have hcompact : IsCompact C := by
    refine ((IsCompact.image_of_continuousOn ?_ (continuousOn_ofSphereThree.mono ?_))).image
      Θ.symm.continuous
    · exact (FramedLink.isCompact_image L₁).image continuous_subtype_val
    · rintro _ ⟨p, hp, rfl⟩; exact hpole p hp
  have hend : ∀ y : ℝ, y ^ 2 = 1 → (!₂[0, y, -1] : E) ∉ C := by
    rintro y hy ⟨q, ⟨x, ⟨p, hp, rfl⟩, rfl⟩, he⟩
    refine p.2 ⟨ofSphereThree p.1, ?_, toSphereThree_ofSphereThree (hpole p hp)⟩
    rw [hK, ← Θ.apply_symm_apply (ofSphereThree p.1), he]
    refine (mem_platSet_iff_of_le hf ?_).2 ⟨_, ?_, rfl⟩
    · show ((!₂[0, y, -1] : E) 2) ≤ 1 / 4
      simp
      norm_num
    · constructor <;> simp [hy]
  obtain ⟨η, hη, hη'⟩ : ∃ η, 0 < η ∧ η < 1 ∧ ∀ y : ℝ,
      1 - η ≤ |y| → |y| ≤ 1 → (!₂[0, y, -1] : E) ∉ C := by
    have hc : Continuous fun y : ℝ => (!₂[0, y, -1] : E) :=
      (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop :
        ContDiff ℝ (⊤ : ℕ∞) fun y : ℝ => (!₂[0, y, -1] : E)).continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((hcompact.isClosed.isOpen_compl).preimage hc)
      1 (hend 1 (by norm_num))
    obtain ⟨ε', hε', hball'⟩ := Metric.isOpen_iff.1 ((hcompact.isClosed.isOpen_compl).preimage hc)
      (-1) (hend (-1) (by norm_num))
    refine ⟨min (min ε ε') 1 / 2, by positivity, by linarith [min_le_right (min ε ε') 1],
      fun y h1 h2 => ?_⟩
    have hlt : min (min ε ε') 1 / 2 < ε ∧ min (min ε ε') 1 / 2 < ε' :=
      ⟨by linarith [min_le_left (min ε ε') 1, min_le_left ε ε', lt_min hε hε'],
        by linarith [min_le_left (min ε ε') 1, min_le_right ε ε', lt_min hε hε']⟩
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at h1 h2
      exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hlt.1])
    · rw [abs_of_nonpos h0] at h1 h2
      exact hball' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hlt.2])
  obtain ⟨R, hR, hRC⟩ : ∃ R, 2 ≤ R ∧ ∀ q ∈ C, -R < q 2 := by
    obtain ⟨R, hR⟩ := hcompact.bddBelow_image (f := fun q : E => q 2) (continuous_coord 2).continuousOn
    exact ⟨max 2 (-R + 1), le_max_left _ _, fun q hq => by
      linarith [hR (mem_image_of_mem _ hq), le_max_right 2 (-R + 1)]⟩
  set W : Set E :=
    {q | -R < q 2} ∩ {q | q 0 = 0 ∧ q 2 = -1 ∧ 1 - η ≤ |q 1| ∧ |q 1| ≤ 1}ᶜ with hWdef
  have hW : IsOpen W := (isOpen_lt continuous_const (continuous_coord 2)).inter
    (IsClosed.isOpen_compl (self := (isClosed_eq (continuous_coord 0) continuous_const).inter
      ((isClosed_eq (continuous_coord 2) continuous_const).inter
        ((isClosed_le continuous_const (continuous_coord 1).abs).inter
          (isClosed_le (continuous_coord 1).abs continuous_const)))))
  have hCW : C ⊆ W := fun q hq => ⟨hRC q hq, fun ⟨h0, h2, h1, h1'⟩ => by
    refine hη'.2 (q 1) h1 h1' ?_
    rwa [show (!₂[0, q 1, -1] : E) = q by ext i; fin_cases i <;> simp [h0, h2]]⟩
  have hΘ : ∀ q : E, Θ q = lowerMap f q := fun _ => rfl
  set V : Set K.sphereComplement := Subtype.val ⁻¹' (toSphereThree '' (Θ '' W))
  have hV : IsOpen V := (isOpenEmbedding_toSphereThree.isOpenMap _
    (Θ.isOpenMap _ hW)).preimage continuous_subtype_val
  have hL₁V : L₁.image ⊆ V := fun p hp => ⟨ofSphereThree p.1,
    ⟨_, hCW ⟨_, ⟨_, mem_image_of_mem _ hp, rfl⟩, rfl⟩, Θ.apply_symm_apply _⟩,
    toSphereThree_ofSphereThree (hpole p hp)⟩
  set c : Bool → ℝ → E := fun b t =>
    if b then !₂[0, (1 - η) * cos (2 * π * t), -1] else !₂[0, 0, -1 - R * (1 - cos (2 * π * t)) / 2]
  have hc : ∀ b t, lowerMap f (c b t) ∉ platSet f := by
    intro b t hmem
    have hz : c b t 2 ≤ -1 := by
      cases b <;> simp [c]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith [cos_le_one (2 * π * t)])) zero_le_two
    obtain ⟨a, ha, he⟩ := (mem_platSet_iff_of_le hf
      (show lowerMap f (c b t) 2 ≤ 1 / 4 by rw [lowerMap_apply_two]; linarith)).1 hmem
    obtain rfl := (lowerMap f).injective he
    have h1 : (c b t 1) ^ 2 < 1 := by
      cases b <;> simp [c]
      rw [abs_of_pos (by linarith [hη'.1] : 0 < 1 - η)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith [hη'.1]) (abs_cos_le_one _))
        (by linarith)
    linarith [ha.2]
  set k : Bool → ℝ → K.sphereComplement := fun b t => ⟨toSphereThree (lowerMap f (c b t)),
    fun ⟨_, hp, he⟩ => hc b t (toSphereThree_injective he ▸ hK ▸ hp)⟩ with hkdef
  have hk : ∀ b, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k b) := fun b t => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ t).1 ?_
    refine (contMDiff_toSphereThree.comp (((lowerMap f).contDiff.comp ?_).contMDiff)) t
    cases b <;> simp only [c, Bool.false_eq_true, if_true, if_false] <;>
    · refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
  have hper : ∀ b, Periodic (k b) 1 := fun b t => Subtype.ext (by
    simp only [hkdef, c, mul_add, mul_one, cos_add_two_pi])
  obtain ⟨L₂, hiso₂, hL₂V, hd⟩ :=
    Skein.exists_isotopic_disjoint finrank_euclideanSpace_fin L₁ hk hper hV hL₁V
  refine ⟨L₂, .trans _ _ _ hiso₁ hiso₂, fun p hp => ?_⟩
  obtain ⟨q, ⟨w, hw, rfl⟩, hq⟩ := hL₂V hp
  refine ⟨Θ w, hq, ?_⟩
  rintro ⟨u, hu, he⟩
  obtain rfl := (lowerMap f).injective he
  obtain ⟨h0, hu⟩ := hu
  have hmiss : ∀ b t, c b t ≠ u := fun b t e =>
    disjoint_left.1 (hd b) hp ⟨t, Subtype.ext (by rw [← hq, hΘ, ← e])⟩
  rcases hu with ⟨h2, h1⟩ | ⟨h1, h2⟩
  · have hy : |u 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 h1
    have hlt : |u 1| < 1 - η := not_le.1 fun hle => hw.2 ⟨h0, h2, hle, hy⟩
    have hpos : 0 < 1 - η := (abs_nonneg _).trans_lt hlt
    obtain ⟨hl, hu⟩ := abs_lt.1 hlt
    refine hmiss true (arccos (u 1 / (1 - η)) / (2 * π)) ?_
    ext i
    fin_cases i <;> simp [c, h0, h2]
    rw [mul_div_cancel₀ _ (by positivity), cos_arccos
      (by rw [le_div_iff₀ hpos]; linarith) (by rw [div_le_one hpos]; linarith)]
    field_simp
  · have hlow : -R < u 2 := hw.1
    refine hmiss false (arccos (1 - 2 * (-1 - u 2) / R) / (2 * π)) ?_
    have hR0 : (0 : ℝ) < R := by linarith
    have hb : 2 * (-1 - u 2) / R ∈ Icc (0 : ℝ) 2 :=
      ⟨div_nonneg (by linarith) hR0.le, (div_le_iff₀ hR0).2 (by linarith)⟩
    ext i
    fin_cases i <;> simp [c, h0, h1]
    rw [mul_div_cancel₀ _ (by positivity), cos_arccos (by linarith [hb.2]) (by linarith [hb.1])]
    field_simp
    ring

/-- Every framed link in the complement of a plat is isotopic to the image of a link in the upper
handlebody. -/
theorem exists_isIsotopic_map_platEmbedding (L : FramedLink (𝓡 3) K.sphereComplement) :
    ∃ L' : FramedLink discModel (twicePuncturedDisc × openUnitInterval),
      L.IsIsotopic (L'.map (contMDiff_platEmbedding hf hK) (injective_platEmbedding hf hK)
        (isOrientationPreserving_platEmbedding hf hK).injective_mfderiv) := by
  obtain ⟨L₁, hiso₁, hL₁⟩ := exists_isIsotopic_disjoint_tunnel hf hK L
  set Θ := lowerMap f
  have hid : MapsTo id (finiteComplement f : Set E) (platSet f)ᶜ := mapsTo_id _
  have hj := contMDiff_complementMap hK hid contDiff_id
  have hjb := bijective_mfderiv_complementMap hK hid contDiff_id contDiff_id (g := id) fun _ => rfl
  have hji := injective_complementMap hK hid (g := id) fun _ => rfl
  obtain ⟨L₀, hL₀⟩ := FramedLink.exists_map_eq hj hji hjb L₁ fun p hp => by
    obtain ⟨q, hq, -⟩ := hL₁ p hp
    exact ⟨⟨q, fun h => p.2 ⟨q, hK ▸ h, hq⟩⟩, Subtype.ext hq⟩
  have hL₀t : ∀ x ∈ L₀.image, (x : E) ∉ Θ '' tunnel := fun x hx => by
    obtain ⟨q, hq, hqt⟩ := hL₁ (complementMap hK id hid x)
      (by rw [← hL₀, FramedLink.image_map]; exact mem_image_of_mem _ hx)
    rwa [toSphereThree_injective hq] at hqt
  obtain ⟨φ, hφ, hup⟩ := exists_tunnelPush
    (C := Θ.symm '' (Subtype.val '' L₀.image))
    (((FramedLink.isCompact_image L₀).image continuous_subtype_val).image
      Θ.symm.contDiff.continuous) (by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hz
    refine ⟨fun hc => x.2 ((mem_platSet_iff_of_le hf ?_).2 ⟨_, hc, Θ.apply_symm_apply _⟩),
      fun ht => hL₀t x hx ⟨_, ht, Θ.apply_symm_apply _⟩⟩
    rw [← Θ.apply_symm_apply (x : E), lowerMap_apply_two]
    linarith)
  have hfix : ∀ (t : ℝ) q, q ∈ platSet f → Θ (φ.toFun t (Θ.symm q)) = q := fun t q hq => by
    rw [hφ t _ ?_, Θ.apply_symm_apply]
    by_cases h : 1 / 8 ≤ q 2
    · right; rwa [← lowerMap_apply_two f, Θ.apply_symm_apply]
    · obtain ⟨a, ha, rfl⟩ := (mem_platSet_iff_of_le hf (by linarith [not_le.1 h])).1 hq
      left; rwa [Θ.symm_apply_apply]
  set h : ℝ → E → E := fun t x => Θ (φ.toFun t (Θ.symm x)) with hdef
  set g : ℝ → E → E := fun t x => Θ (φ.invFun t (Θ.symm x)) with gdef
  have hgh : ∀ t, LeftInverse (g t) (h t) := fun t x => by
    simp [gdef, hdef, φ.left_inv]
  have hmaps : ∀ t, MapsTo (h t) (finiteComplement f : Set E) (platSet f)ᶜ := fun t x hx hmem =>
    hx ((hgh t).injective (hfix t _ hmem) ▸ hmem)
  have hsm : ∀ t, ContDiff ℝ ∞ (h t) := fun t =>
    Θ.contDiff.comp ((φ.smooth_at t).comp Θ.symm.contDiff)
  have hsg : ∀ t, ContDiff ℝ ∞ (g t) := fun t =>
    Θ.contDiff.comp ((φ.smooth_inv_at t).comp Θ.symm.contDiff)
  have h0 : ∀ x, h 0 x = x := fun x => by simp [hdef, φ.map_zero]
  have hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × finiteComplement f => complementMap hK (h p.1) (hmaps p.1) p.2 := fun p => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ p).1 ?_
    refine (contMDiff_toSphereThree.comp (Θ.contDiff.contMDiff.comp ?_)) p
    exact (φ.smooth.comp (contDiff_fst.prodMk (Θ.symm.contDiff.comp contDiff_snd))).contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))
  have hstep := L₀.isotopyStep_map_family hG (fun t => injective_complementMap hK _ (hgh t))
    (fun t x => (bijective_mfderiv_complementMap hK _ (hsm t) (hsg t) (hgh t) x).1)
    (f₀ := complementMap hK id hid) (f₁ := complementMap hK (h 1) (hmaps 1))
    (funext fun x => Subtype.ext (congrArg toSphereThree (h0 x))) rfl hj
    (contMDiff_complementMap hK _ (hsm 1)) hji (injective_complementMap hK _ (hgh 1))
    (fun x => (hjb x).1)
    (fun x => (bijective_mfderiv_complementMap hK _ (hsm 1) (hsg 1) (hgh 1) x).1)
  rw [hL₀] at hstep
  obtain ⟨L', hL'⟩ := FramedLink.exists_map_eq (contMDiff_platEmbedding hf hK)
    (injective_platEmbedding hf hK)
    (fun x => (isOrientationPreserving_platEmbedding hf hK x).bijective)
    (L₀.map (contMDiff_complementMap hK _ (hsm 1)) (injective_complementMap hK _ (hgh 1))
      fun x => (bijective_mfderiv_complementMap hK _ (hsm 1) (hsg 1) (hgh 1) x).1) (by
      rw [FramedLink.image_map, range_platEmbedding]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨h 1 x, rfl, ?_⟩
      simpa [hdef, Θ] using hup (mem_image_of_mem _ (mem_image_of_mem _ hx)))
  exact ⟨L', .trans _ _ _ hiso₁ (.rel _ _ (hL' ▸ hstep))⟩

end Canon.PlatModel

end
