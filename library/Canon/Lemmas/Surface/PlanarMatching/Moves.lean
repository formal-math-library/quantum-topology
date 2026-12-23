/-
Moves of the plane realising automorphisms of its group.
-/
import Canon.Lemmas.Surface.PlanarMatching.HalfTurns
import Canon.Lemmas.Surface.PlanarMatching.ArtinAction
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Moves of the plane realising automorphisms of its group
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace PlanarMatching.AxisPunctures

variable {n : ℕ}

/-- A diffeomorphism of the plane with compact support which fixes the base point, permutes the
punctures and is a translation or a point reflection near each of them. -/
structure PlaneMove (n : ℕ) where
  /-- The diffeomorphism. -/
  toDiffeo : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ
  /-- The permutation of the punctures. -/
  perm : Equiv.Perm (Fin n)
  /-- The signs of the differentials at the punctures. -/
  sign : Fin n → ℤˣ
  eventually_eq_self : ∀ᶠ z in cocompact ℂ, toDiffeo z = z
  map_base : toDiffeo (-Complex.I) = -Complex.I
  eventually_eq : ∀ k : Fin n, ∀ᶠ z in 𝓝 ((k : ℕ) : ℂ),
    toDiffeo z = ((perm k : ℕ) : ℂ) + ((sign k : ℤ) : ℂ) * (z - ((k : ℕ) : ℂ))

namespace PlaneMove

variable (h h' : PlaneMove n)

/-- A move sends punctures to punctures. -/
theorem map_natCast (k : Fin n) : h.toDiffeo ((k : ℕ) : ℂ) = ((h.perm k : ℕ) : ℂ) := by
  simpa using (h.eventually_eq k).self_of_nhds

/-- A move keeps the complement of the punctures. -/
theorem map_mem {z : ℂ} (hz : z ∈ complement n) : h.toDiffeo z ∈ complement n := fun k hk =>
  hz (h.perm.symm k) (h.toDiffeo.injective (hk.trans ((h.map_natCast (h.perm.symm k)).trans
    (by rw [Equiv.apply_symm_apply])).symm))

/-- The map of the punctured plane. -/
def map : C(complement n, complement n) :=
  ⟨fun z => ⟨h.toDiffeo z.1, h.map_mem z.2⟩,
    (h.toDiffeo.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A move fixes the base point of the complement. -/
theorem map_apply_base : h.map (base n) = base n := Subtype.ext h.map_base

/-- The action on the fundamental group. -/
def hom : FundamentalGroup (complement n) (base n) →* FundamentalGroup (complement n) (base n) :=
  pushHom h.map h.map_apply_base

/-- First `h`, then `h'`. -/
def trans : PlaneMove n where
  toDiffeo := h.toDiffeo.trans h'.toDiffeo
  perm := h.perm.trans h'.perm
  sign k := h'.sign (h.perm k) * h.sign k
  eventually_eq_self := by
    filter_upwards [h.eventually_eq_self, h'.eventually_eq_self] with z h₁ h₂
    show h'.toDiffeo (h.toDiffeo z) = z
    rw [h₁, h₂]
  map_base := by
    show h'.toDiffeo (h.toDiffeo (-Complex.I)) = _
    rw [h.map_base, h'.map_base]
  eventually_eq k := by
    have ht : Tendsto h.toDiffeo (𝓝 ((k : ℕ) : ℂ)) (𝓝 ((h.perm k : ℕ) : ℂ)) :=
      h.map_natCast k ▸ h.toDiffeo.continuous.tendsto _
    filter_upwards [h.eventually_eq k, ht.eventually (h'.eventually_eq (h.perm k))] with z h₁ h₂
    show h'.toDiffeo (h.toDiffeo z) = _
    rw [h₂, h₁, Equiv.trans_apply]
    push_cast
    ring

/-- The inverse. -/
def symm : PlaneMove n where
  toDiffeo := h.toDiffeo.symm
  perm := h.perm.symm
  sign k := h.sign (h.perm.symm k)
  eventually_eq_self := by
    filter_upwards [h.eventually_eq_self] with z hz
    conv_lhs => rw [← hz]
    exact h.toDiffeo.symm_apply_apply z
  map_base := by
    conv_lhs => rw [← h.map_base]
    exact h.toDiffeo.symm_apply_apply _
  eventually_eq k := by
    set j := h.perm.symm k
    set s : ℂ := ((h.sign j : ℤ) : ℂ)
    have hj : h.perm j = k := h.perm.apply_symm_apply k
    have ht : Tendsto (fun z => ((j : ℕ) : ℂ) + s * (z - ((k : ℕ) : ℂ))) (𝓝 ((k : ℕ) : ℂ))
        (𝓝 ((j : ℕ) : ℂ)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [ht.eventually (h.eventually_eq j)] with z hz
    rw [hj] at hz
    have hs : s * s = 1 := by
      show ((h.sign j : ℤ) : ℂ) * ((h.sign j : ℤ) : ℂ) = 1
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    have he : h.toDiffeo (((j : ℕ) : ℂ) + s * (z - ((k : ℕ) : ℂ))) = z := by
      rw [hz]
      show ((k : ℕ) : ℂ) + s * _ = z
      linear_combination (z - ((k : ℕ) : ℂ)) * hs
    conv_lhs => rw [← he]
    exact h.toDiffeo.symm_apply_apply _

/-- The action of a composite move is the composite action. -/
theorem hom_trans : (h.trans h').hom = h'.hom.comp h.hom := by
  refine MonoidHom.ext fun γ => ?_
  rw [MonoidHom.comp_apply]
  simp only [hom, pushHom, FundamentalGroup.mapOfEq_apply]
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- A move fixing every point of the complement acts trivially. -/
theorem hom_eq_id (hh : ∀ z : complement n, h.toDiffeo z.1 = z.1) :
    h.hom = MonoidHom.id _ := by
  refine pushHom_of_fixed _ (fun z _ => Subtype.ext (hh z)) _

/-- The inverse move acts by the inverse. -/
theorem hom_symm_comp : h.symm.hom.comp h.hom = MonoidHom.id _ := by
  rw [← hom_trans]
  exact hom_eq_id _ fun z => h.toDiffeo.symm_apply_apply z.1

/-- The trivial move. -/
def refl : PlaneMove n where
  toDiffeo := Diffeomorph.refl _ _ _
  perm := Equiv.refl _
  sign _ := 1
  eventually_eq_self := .of_forall fun _ => rfl
  map_base := rfl
  eventually_eq k := .of_forall fun z => by simp

end PlaneMove

/-- A rotation with compactly supported profile as a diffeomorphism. -/
def rotationDiffeo (c : ℂ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (t : ℝ) :
    ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toEquiv := (Rotation.rotation c β hβ t).toEquiv
  contMDiff_toFun := by
    show ContMDiff _ _ _ fun z => Rotation.rotation c β hβ t z
    exact contMDiff_iff_contDiff.2 ((Rotation.contDiff_rotation (c := c) hβ).comp
      (f := fun z : ℂ => (t, z)) (contDiff_const.prodMk contDiff_id))
  contMDiff_invFun := by
    show ContMDiff _ _ _ fun z => (Rotation.rotation c β hβ t).symm z
    exact contMDiff_iff_contDiff.2 ((Rotation.contDiff_rotation_symm (c := c) hβ).comp
      (f := fun z : ℂ => (t, z)) (contDiff_const.prodMk contDiff_id))

/-- Near infinity the distance from a point is large. -/
theorem eventually_cocompact_of_far {c : ℂ} {r : ℝ} :
    ∀ᶠ z in cocompact ℂ, r ≤ Complex.normSq (z - c) := by
  filter_upwards [(isCompact_closedBall c (|r| + 1)).compl_mem_cocompact] with z hz
  rw [mem_compl_iff, mem_closedBall_iff_norm, not_le] at hz
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [le_abs_self r, abs_nonneg r]

/-- The half turn of two neighbouring punctures as a move. -/
def halfMove (i : Fin (n - 1)) : PlaneMove n where
  toDiffeo := rotationDiffeo (centre i) contDiff_halfProfile (1 / 2)
  perm := Equiv.swap (Artin.left i) (Artin.right i)
  sign k := if (k : ℕ) = i ∨ (k : ℕ) = i + 1 then -1 else 1
  eventually_eq_self := eventually_cocompact_of_far.mono fun _ hz => halfTurn_apply_of_far hz
  map_base := halfTurn_apply_of_far (far_of_im_or_re (.inr (.inl (by simp))))
  eventually_eq k := by
    have hl : (Artin.left i : ℕ) = i := rfl
    have hr : (Artin.right i : ℕ) = i + 1 := rfl
    have hcont : Continuous fun z : ℂ => Complex.normSq (z - centre i) :=
      Complex.continuous_normSq.comp (continuous_id.sub continuous_const)
    have hswap : ((Equiv.swap (Artin.left i) (Artin.right i) k : Fin n) : ℕ) =
        Equiv.swap (i : ℕ) (i + 1) k := by
      simp only [Equiv.swap_apply_def, Fin.ext_iff, hl, hr]
      split_ifs <;> simp [hl, hr]
    have hk := halfTurn_natCast i k
    rw [← hswap] at hk
    by_cases h : (k : ℕ) = i ∨ (k : ℕ) = i + 1
    · have h0 : Complex.normSq (((k : ℕ) : ℂ) - centre i) < 2 / 5 := by
        rw [natCast_near h]; norm_num
      filter_upwards [(hcont.tendsto _).eventually (gt_mem_nhds h0)] with z hz
      show halfTurn i z = _
      rw [halfTurn_apply_of_near hz.le, ← hk, halfTurn_apply_of_near h0.le, if_pos h]
      push_cast
      ring
    · rw [not_or] at h
      have h0 : 4 / 5 < Complex.normSq (((k : ℕ) : ℂ) - centre i) := by
        rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, centre_re, centre_im,
          Complex.natCast_re, Complex.natCast_im]
        rcases lt_or_gt_of_ne h.1 with hlt | hlt
        · have : ((k : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
          nlinarith
        · have : ((i : ℕ) : ℝ) + 2 ≤ (k : ℕ) := by
            exact_mod_cast (show (i : ℕ) + 2 ≤ k by omega)
          nlinarith
      filter_upwards [(hcont.tendsto _).eventually (lt_mem_nhds h0)] with z hz
      show halfTurn i z = _
      rw [halfTurn_apply_of_far hz.le, if_neg (not_or.2 h),
        Equiv.swap_apply_of_ne_of_ne (fun e => h.1 (congrArg Fin.val e))
          (fun e => h.2 (congrArg Fin.val e))]
      simp

/-- A half turn acts by the inverse of the automorphism of its generator. -/
theorem hom_halfMove (i : Fin (n - 1)) (a : FreeGroup (Fin n)) :
    (halfMove i).hom (FreeGroup.lift (lasso n) a) =
      FreeGroup.lift (lasso n) ((Artin.artinAut i)⁻¹ a) :=
  pushHom_halfTurn i (by omega) a

/-- Every braid is realised by a move, which permutes the punctures as Artin's action permutes
the conjugacy classes of the letters. -/
theorem exists_planeMove_artinAction (b : Braid.BraidGroup n) :
    ∃ h : PlaneMove n, (∀ a, h.hom (FreeGroup.lift (lasso n) a) =
        FreeGroup.lift (lasso n) (Artin.artinAction b a)) ∧
      ∀ k, ∃ g, Artin.artinAction b (FreeGroup.of k) =
        g * FreeGroup.of (h.perm k) * g⁻¹ := by
  have letter : ∀ (i : Fin (n - 1)) (k : Fin n),
      (∃ g, Artin.artinAut i (FreeGroup.of k) =
        g * FreeGroup.of (Equiv.swap (Artin.left i) (Artin.right i) k) * g⁻¹) ∧
      ∃ g, (Artin.artinAut i)⁻¹ (FreeGroup.of k) =
        g * FreeGroup.of (Equiv.swap (Artin.left i) (Artin.right i) k) * g⁻¹ := by
    intro i k
    have hi : (Artin.artinAut i)⁻¹ (FreeGroup.of k) = Artin.artinImageInv i k :=
      FreeGroup.lift_apply_of
    rw [hi, Artin.artinAut_of, Artin.artinImage, Artin.artinImageInv,
      Equiv.swap_apply_def]
    split_ifs
    · exact ⟨⟨FreeGroup.of (Artin.left i), rfl⟩, 1, by simp⟩
    · exact ⟨⟨1, by simp⟩, (FreeGroup.of (Artin.right i))⁻¹, by simp⟩
    · exact ⟨⟨1, by simp⟩, 1, by simp⟩
  induction b using Artin.induction_on_letters with
  | one => exact ⟨.refl, fun a => by rw [PlaneMove.hom_eq_id _ fun _ => rfl]; simp,
      fun k => ⟨1, by simp [PlaneMove.refl]⟩⟩
  | σ_mul i b ih =>
    obtain ⟨h, ha, hp⟩ := ih
    refine ⟨h.trans (halfMove i).symm, fun a => ?_, fun k => ?_⟩
    · rw [PlaneMove.hom_trans, MonoidHom.comp_apply, ha, map_mul, MulAut.mul_apply,
        Artin.artinAction_σ]
      have e := hom_halfMove i (Artin.artinAut i (Artin.artinAction b a))
      rw [MulAut.inv_apply_self] at e
      rw [← e, ← MonoidHom.comp_apply, PlaneMove.hom_symm_comp]
      rfl
    · obtain ⟨g, hg⟩ := hp k
      obtain ⟨g', hg'⟩ := (letter i (h.perm k)).1
      refine ⟨Artin.artinAut i g * g', ?_⟩
      rw [map_mul, MulAut.mul_apply, Artin.artinAction_σ, hg, map_mul, map_mul, map_inv, hg']
      simp [PlaneMove.trans, PlaneMove.symm, halfMove, mul_assoc]
  | inv_σ_mul i b ih =>
    obtain ⟨h, ha, hp⟩ := ih
    refine ⟨h.trans (halfMove i), fun a => ?_, fun k => ?_⟩
    · rw [PlaneMove.hom_trans, MonoidHom.comp_apply, ha, hom_halfMove, map_mul, map_inv,
        MulAut.mul_apply, Artin.artinAction_σ]
    · obtain ⟨g, hg⟩ := hp k
      obtain ⟨g', hg'⟩ := (letter i (h.perm k)).2
      refine ⟨(Artin.artinAut i)⁻¹ g * g', ?_⟩
      rw [map_mul, MulAut.mul_apply, map_inv, Artin.artinAction_σ, hg, map_mul, map_mul,
        map_inv, hg']
      simp [PlaneMove.trans, halfMove, mul_assoc]

/-- The profile of the small turns: one up to squared radius `1 / 32`, zero from `1 / 16` on. -/
def smallProfile (u : ℝ) : ℝ := Real.smoothTransition ((1 / 16 - u) * 32)

/-- The profile of the small turns is smooth. -/
theorem contDiff_smallProfile : ContDiff ℝ ∞ smallProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

/-- The profile of the small turns vanishes from squared radius `1/16` on. -/
theorem smallProfile_of_ge {u : ℝ} (h : 1 / 16 ≤ u) : smallProfile u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Half a turn in a small disc round the puncture `k`. -/
def smallTurn (k : Fin n) : PlaneMove n where
  toDiffeo := rotationDiffeo ((k : ℕ) : ℂ) contDiff_smallProfile (1 / 2)
  perm := Equiv.refl _
  sign j := if j = k then -1 else 1
  eventually_eq_self :=
    (eventually_cocompact_of_far (c := ((k : ℕ) : ℂ)) (r := 1 / 16)).mono fun _ hz =>
    Rotation.rotation_apply_eq_self contDiff_smallProfile
      (.inr (smallProfile_of_ge hz))
  map_base := Rotation.rotation_apply_eq_self contDiff_smallProfile
    (.inr (smallProfile_of_ge (by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp only [Complex.neg_im, Complex.I_im, Complex.natCast_im]
      nlinarith [mul_self_nonneg ((-Complex.I).re - (((k : ℕ) : ℂ)).re)])))
  eventually_eq j := by
    have hcont : Continuous fun z : ℂ => Complex.normSq (z - ((k : ℕ) : ℂ)) :=
      Complex.continuous_normSq.comp (continuous_id.sub continuous_const)
    by_cases h : j = k
    · subst h
      have h0 : Complex.normSq (((j : ℕ) : ℂ) - ((j : ℕ) : ℂ)) < 1 / 32 := by simp
      filter_upwards [(hcont.tendsto _).eventually (gt_mem_nhds h0)] with z hz
      show ((j : ℕ) : ℂ) + (z - ((j : ℕ) : ℂ)) * _ = _
      rw [Rotation.phase, smallProfile, Real.smoothTransition.one_of_one_le
        (by linarith), show 2 * Real.pi * (1 / 2) * 1 = Real.pi by ring, Complex.exp_pi_mul_I,
        if_pos rfl]
      simp
    · have hne : (j : ℕ) ≠ k := fun e => h (Fin.ext e)
      have h0 : 1 / 16 < Complex.normSq (((j : ℕ) : ℂ) - ((k : ℕ) : ℂ)) := by
        rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
          Complex.natCast_re, Complex.natCast_im, Complex.natCast_im]
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hlt
          nlinarith
        · have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
          nlinarith
      filter_upwards [(hcont.tendsto _).eventually (lt_mem_nhds h0)] with z hz
      show Rotation.rotation ((k : ℕ) : ℂ) smallProfile contDiff_smallProfile
        (1 / 2) z = _
      rw [Rotation.rotation_apply_eq_self _
        (.inr (smallProfile_of_ge hz.le)), if_neg h]
      simp

/-- A small turn acts trivially. -/
theorem hom_smallTurn (k : Fin n) : (smallTurn k).hom = MonoidHom.id _ := by
  refine pushHom_of_fixed _ (fun z hz => Subtype.ext ?_) _
  show Rotation.rotation ((k : ℕ) : ℂ) smallProfile contDiff_smallProfile (1 / 2) z.1 =
    z.1
  refine Rotation.rotation_apply_eq_self _
    (.inr (smallProfile_of_ge ?_))
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [hz k, norm_nonneg (z.1 - ((k : ℕ) : ℂ))]

/-- An endomorphism that keeps the class of each lasso and of their product is, up to an inner
automorphism, the action of a move which is the identity near the punctures. -/
theorem exists_planeMove
    (Φ : FundamentalGroup (complement n) (base n) →* FundamentalGroup (complement n) (base n))
    (hΦ : ∀ k, ∃ g, Φ (lasso n k) = g * lasso n k * g⁻¹) {g₀ : FundamentalGroup _ (base n)}
    (hprod : Φ (List.ofFn fun k => lasso n k).prod =
      g₀ * (List.ofFn fun k => lasso n k).prod * g₀⁻¹) :
    ∃ (h : PlaneMove n) (g : FundamentalGroup (complement n) (base n)),
      (∀ k, h.perm k = k ∧ h.sign k = 1) ∧ ∀ a, Φ a = g * h.hom a * g⁻¹ := by
  let L : FreeGroup (Fin n) ≃* FundamentalGroup (complement n) (base n) :=
    MulEquiv.ofBijective _ (bijective_lift_lasso n)
  have hL : ∀ c, L (FreeGroup.of c) = lasso n c := fun c => by simp [L]
  have hLp : L (List.ofFn fun c : Fin n => FreeGroup.of c).prod =
      (List.ofFn fun k => lasso n k).prod := by
    rw [map_list_prod, List.map_ofFn]
    exact congrArg (fun f : Fin n → _ => (List.ofFn f).prod) (funext hL)
  let φ : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    L.symm.toMonoidHom.comp (Φ.comp L.toMonoidHom)
  have hφL : ∀ a, L (φ a) = Φ (L a) := fun a => L.apply_symm_apply _
  obtain ⟨b, hb⟩ := Artin.exists_artinAction_eq_conj φ (fun c => by
      obtain ⟨g, hg⟩ := hΦ c
      exact ⟨c, L.symm g, L.injective (by
        rw [hφL, map_mul, map_mul, map_inv, L.apply_symm_apply, hL, hg])⟩)
    (g := L.symm g₀) (L.injective (by
      rw [hφL, map_mul, map_mul, map_inv, L.apply_symm_apply, hLp, hprod]))
  obtain ⟨h, ha, hp⟩ := exists_planeMove_artinAction b
  -- the punctures are not permuted
  have hperm : ∀ k, h.perm k = k := fun k => by
    by_contra hne
    obtain ⟨g, hg⟩ := hΦ k
    obtain ⟨g', hg'⟩ := hp k
    let χ : FreeGroup (Fin n) →* Multiplicative ℤ :=
      FreeGroup.lift fun j => if j = k then Multiplicative.ofAdd 1 else 1
    have h2 := congrArg χ (hb (FreeGroup.of k))
    rw [hg', show φ (FreeGroup.of k) = L.symm g * FreeGroup.of k * (L.symm g)⁻¹ from
      L.injective (by rw [hφL, map_mul, map_mul, map_inv, L.apply_symm_apply, hL, hg])] at h2
    simp [χ, hne, mul_comm] at h2
  -- the signs are corrected by small turns
  have hfix : ∀ s : Finset (Fin n), ∃ h' : PlaneMove n, h'.hom = h.hom ∧
      (∀ k, h'.perm k = k) ∧ ∀ k, h'.sign k = if k ∈ s then 1 else h.sign k := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨h, rfl, hperm, fun k => by simp⟩
    | @insert j s hj ih =>
      obtain ⟨h', hh, hp', hs⟩ := ih
      rcases Int.units_eq_one_or (h.sign j) with h1 | h1
      · refine ⟨h', hh, hp', fun k => ?_⟩
        rw [hs]
        by_cases hk : k = j
        · subst hk; simp [hj, h1]
        · simp [hk]
      · refine ⟨h'.trans (smallTurn j), by rw [PlaneMove.hom_trans, hom_smallTurn, hh]; rfl,
          fun k => hp' k, fun k => ?_⟩
        show (smallTurn j).sign (h'.perm k) * h'.sign k = _
        rw [hp', hs]
        by_cases hk : k = j
        · subst hk; simp [smallTurn, hj, h1]
        · simp [smallTurn, hk]
  obtain ⟨h', hh, hp', hs⟩ := hfix Finset.univ
  refine ⟨h', L (L.symm g₀), fun k => ⟨hp' k, by simp [hs]⟩, fun a => ?_⟩
  obtain ⟨w, rfl⟩ := L.surjective a
  rw [hh, ← hφL, hb, map_mul, map_mul, map_inv]
  congr 2
  exact (ha w).symm

end PlanarMatching.AxisPunctures

end
