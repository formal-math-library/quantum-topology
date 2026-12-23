import Canon.Lemmas.Supplements.PrequantumIntegrality.OneForm
import Canon.Lemmas.Supplements.PrequantumIntegrality.RootOrbits
import Canon.Lemmas.Manifold.QuotientManifold

/-!
# Powers of a line bundle over the moduli space

A Hermitian line bundle over the moduli space of flat connections has a `k`-th power for every
integer `k` other than `0`: its circle bundle is the space of orbits of the `k`-th roots of unity in
the circle bundle of the line bundle.  The Chern form of the power is `k` times that of the bundle.

## Main definitions

* `Supplements.ModuliLineBundle.power`: the power.

## Main results

* `Supplements.ModuliLineBundle.exists_power`: there is a line bundle with `k` times the Chern
  form of a given one.
-/

open QuantumRep.SUn FlatConnection Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Supplements.ModuliLineBundle

variable {g n : ℕ} {d : ZMod n} (L : ModuliLineBundle g n d) (k : ℤ)

/-- The projection of the orbits to the moduli space. -/
def powerProj : RootOrbits k L.Total → SpecialUnitaryModuli g n d :=
  Quotient.lift L.proj fun _ _ ⟨c, h⟩ => ((L.proj_eq_iff _ _).2 ⟨c.1, h⟩).symm

theorem isQuotientMap_powerProj : IsQuotientMap (L.powerProj k) :=
  .of_comp (RootOrbits.continuous_mk k) (L.isQuotientMap_proj.continuous.quotient_lift _)
    L.isQuotientMap_proj

/-- The part of the circle bundle over the irreducible locus. -/
abbrev Smooth : Type :=
  {p : L.Total // L.proj p ∈ irreducibleModuli g n d}

/-- The orbits over the irreducible locus. -/
abbrev PowerSmooth : Type :=
  {p : RootOrbits k L.Total // L.powerProj k p ∈ irreducibleModuli g n d}

/-- The map to the orbits over the irreducible locus. -/
def toPower (p : L.Smooth) : L.PowerSmooth k :=
  ⟨.mk k p.1, p.2⟩

theorem toPower_surjective : Surjective (L.toPower k) := by
  rintro ⟨q, hq⟩
  obtain ⟨p, rfl⟩ := RootOrbits.mk_surjective k q
  exact ⟨⟨p, hq⟩, rfl⟩

/-- The rotation of the circle bundle by a number. -/
def rotate (t : ℝ) (p : L.Smooth) : L.Smooth :=
  ⟨Circle.exp t • p.1, ((L.proj_eq_iff _ _).2 ⟨_, rfl⟩) ▸ p.2⟩

theorem contMDiff_rotate (t : ℝ) :
    ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ (L.rotate t) :=
  L.contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id)

/-- A rotation that respects the orbits takes a point to a given one of its orbit. -/
theorem exists_rotate_eq {p q : L.Smooth} (h : L.toPower k p = L.toPower k q) :
    ∃ t : ℝ, L.rotate t p = q ∧ L.toPower k ∘ L.rotate t = L.toPower k := by
  obtain ⟨c, hc, hcq⟩ := (RootOrbits.mk_eq_iff k).1 (congrArg Subtype.val h).symm
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  exact ⟨t, Subtype.ext hcq, funext fun x => Subtype.ext ((RootOrbits.mk_eq_iff k).2 ⟨_, hc, rfl⟩)⟩

theorem exists_deck (p q : L.Smooth) (h : L.toPower k p = L.toPower k q) :
    ∃ φ : L.Smooth → L.Smooth,
      ContMDiffAt (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ φ p ∧ φ p = q ∧
        ∀ᶠ x in 𝓝 p, L.toPower k (φ x) = L.toPower k x := by
  obtain ⟨t, h1, h2⟩ := L.exists_rotate_eq k h
  exact ⟨L.rotate t, L.contMDiff_rotate t p, h1, .of_forall (congrFun h2)⟩

variable [NeZero k]

theorem isLocalHomeomorph_toPower : IsLocalHomeomorph (L.toPower k) :=
  ((RootOrbits.isCoveringMap_mk k L.free).restrictPreimage
    {q | L.powerProj k q ∈ irreducibleModuli g n d}).isLocalHomeomorph

instance : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) (L.PowerSmooth k) :=
  (L.isLocalHomeomorph_toPower k).chartedSpaceOfRightInverse
    (rightInverse_surjInv (L.toPower_surjective k))

instance : IsManifold (𝓡 (moduliDim g n + 1)) ∞ (L.PowerSmooth k) :=
  (L.isLocalHomeomorph_toPower k).isManifold_of_chartedSpaceOfRightInverse _ rfl (L.exists_deck k)

theorem isLocalDiffeomorph_toPower :
    IsLocalDiffeomorph (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ (L.toPower k) :=
  (L.isLocalHomeomorph_toPower k).isLocalDiffeomorph_of_chartedSpaceOfRightInverse _ rfl
    (L.exists_deck k)

theorem powerProj_eq_iff (p q : RootOrbits k L.Total) :
    L.powerProj k p = L.powerProj k q ↔ ∃ c : Circle, c • p = q := by
  obtain ⟨p, rfl⟩ := RootOrbits.mk_surjective k p
  obtain ⟨q, rfl⟩ := RootOrbits.mk_surjective k q
  refine (L.proj_eq_iff p q).trans ⟨fun ⟨c, h⟩ => ⟨c ^ k, ?_⟩, fun ⟨c, h⟩ => ?_⟩
  · rw [RootOrbits.zpow_smul_mk, h]
  · rw [← RootOrbits.root_zpow k c, RootOrbits.zpow_smul_mk] at h
    obtain ⟨a, -, ha⟩ := (RootOrbits.mk_eq_iff k).1 h.symm
    exact ⟨a * RootOrbits.root k c, by rw [mul_smul, ha]⟩

/-- The rotation of the orbits by a number. -/
def powerRotate (t : ℝ) (q : L.PowerSmooth k) : L.PowerSmooth k :=
  ⟨Circle.exp t • q.1, ((L.powerProj_eq_iff k _ _).2 ⟨_, rfl⟩) ▸ q.2⟩

theorem powerRotate_toPower (t : ℝ) (p : L.Smooth) :
    L.powerRotate k t (L.toPower k p) = L.toPower k (L.rotate (t / k) p) :=
  Subtype.ext <| (congrArg (· • RootOrbits.mk k p.1) (RootOrbits.exp_div_zpow k t)).symm.trans
    (RootOrbits.zpow_smul_mk k _ _)

theorem contMDiff_powerRotate :
    ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) (𝓡 (moduliDim g n + 1)) ∞
      fun q : ℝ × L.PowerSmooth k => L.powerRotate k q.1 q.2 := by
  rintro ⟨t, q⟩
  obtain ⟨p, rfl⟩ := L.toPower_surjective k q
  have hf := L.isLocalDiffeomorph_toPower k p
  have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ) ∞
      (fun q : ℝ × L.PowerSmooth k => q.1 / k) (t, L.toPower k p) :=
    (contDiff_id.div_const (k : ℝ)).contMDiff.contMDiffAt.comp _ contMDiffAt_fst
  have h2 := (L.isLocalDiffeomorph_toPower k).contMDiff.contMDiffAt.comp _
    (L.contMDiff_rotation.contMDiffAt.comp (t, L.toPower k p)
      (h1.prodMk (ContMDiffAt.comp (f := Prod.snd) (t, L.toPower k p) hf.localInverse_contMDiffAt
        contMDiffAt_snd)))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually hf.localInverse_eventuallyEq_right] with q hq
  exact (congrArg (L.powerRotate k q.1) hq.symm).trans (L.powerRotate_toPower k _ _)

/-- The projection of the circle bundle to the irreducible locus. -/
def projSmooth (p : L.Smooth) : irreducibleModuli g n d :=
  ⟨L.proj p.1, p.2⟩

/-- The projection of the orbits to the irreducible locus. -/
def powerProjSmooth (p : L.PowerSmooth k) : irreducibleModuli g n d :=
  ⟨L.powerProj k p.1, p.2⟩

theorem contMDiff_powerProj :
    letI := (moduliAtlas L.two_le_genus n d).1
    ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ (L.powerProjSmooth k) :=
  letI := (moduliAtlas L.two_le_genus n d).1
  (L.isLocalDiffeomorph_toPower k).contMDiff_of_comp (L.toPower_surjective k) L.contMDiff_proj

theorem mfderiv_powerProj (p : L.Smooth) (v : TangentSpace (𝓡 (moduliDim g n + 1)) p) :
    letI := (moduliAtlas L.two_le_genus n d).1
    mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) (L.powerProjSmooth k) (L.toPower k p)
        (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) (L.toPower k) p v) =
      mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) L.projSmooth p v :=
  letI := (moduliAtlas L.two_le_genus n d).1
  (mfderiv_comp_apply p ((L.contMDiff_powerProj k).mdifferentiableAt (by simp))
    ((L.isLocalDiffeomorph_toPower k p).mdifferentiableAt (by simp)) v).symm

theorem exists_powerForm :
    ∃ θ' : Π q : L.PowerSmooth k, TangentSpace (𝓡 (moduliDim g n + 1)) q →L[ℝ] ℝ,
      ∀ p v, θ' (L.toPower k p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1))
        (L.toPower k) p v) = k * L.θ p v := by
  refine exists_descended (L.isLocalDiffeomorph_toPower k) (L.toPower_surjective k) ?_ k
  intro p q h v w hvw
  obtain ⟨t, rfl, h2⟩ := L.exists_rotate_eq k h
  have h3 := mfderiv_comp_apply (I := 𝓡 (moduliDim g n + 1)) (I' := 𝓡 (moduliDim g n + 1))
    (I'' := 𝓡 (moduliDim g n + 1)) p
    ((L.isLocalDiffeomorph_toPower k (L.rotate t p)).mdifferentiableAt (by simp))
    ((L.contMDiff_rotate t p).mdifferentiableAt (by simp)) v
  rw [h2] at h3
  have h4 := ((L.isLocalDiffeomorph_toPower k (L.rotate t p)).mfderivToContinuousLinearEquiv
    (by simp)).injective (h3.symm.trans hvw)
  rw [← h4]
  exact (L.θ_invariant t p v).symm

/-- The connection form of the orbits. -/
def powerForm : Π q : L.PowerSmooth k, TangentSpace (𝓡 (moduliDim g n + 1)) q →L[ℝ] ℝ :=
  (L.exists_powerForm k).choose

theorem powerForm_apply (p : L.Smooth) (v : TangentSpace (𝓡 (moduliDim g n + 1)) p) :
    L.powerForm k (L.toPower k p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1))
      (L.toPower k) p v) = k * L.θ p v :=
  (L.exists_powerForm k).choose_spec p v

theorem powerForm_vertical (q : L.PowerSmooth k) :
    L.powerForm k q (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun t : ℝ => L.powerRotate k t q) 0
      (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) = 1 := by
  obtain ⟨p, rfl⟩ := L.toPower_surjective k q
  refine (descended_velocity (L.isLocalDiffeomorph_toPower k) (L.powerForm_apply k)
    (Int.cast_ne_zero.2 (NeZero.ne k)) ?_ (L.powerRotate_toPower k · p) ?_).trans (L.θ_vertical p)
  · exact (L.contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
      (by simp)
  · exact Subtype.ext (by simp)

theorem powerForm_invariant (t : ℝ) (q : L.PowerSmooth k)
    (v : TangentSpace (𝓡 (moduliDim g n + 1)) q) :
    L.powerForm k _ (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1))
      (L.powerRotate k t) q v) = L.powerForm k q v := by
  obtain ⟨p, rfl⟩ := L.toPower_surjective k q
  obtain ⟨v, rfl⟩ := ((L.isLocalDiffeomorph_toPower k p).mfderivToContinuousLinearEquiv
    (by simp)).surjective v
  have h1 := mfderiv_comp_apply (I := 𝓡 (moduliDim g n + 1)) (I' := 𝓡 (moduliDim g n + 1))
    (I'' := 𝓡 (moduliDim g n + 1)) p
    (((L.contMDiff_powerRotate k).comp (contMDiff_const.prodMk contMDiff_id) :
      ContMDiff _ _ _ (L.powerRotate k t)).mdifferentiableAt (by simp))
    ((L.isLocalDiffeomorph_toPower k p).mdifferentiableAt (by simp)) v
  have h2 := mfderiv_comp_apply (I := 𝓡 (moduliDim g n + 1)) (I' := 𝓡 (moduliDim g n + 1))
    (I'' := 𝓡 (moduliDim g n + 1)) p
    ((L.isLocalDiffeomorph_toPower k (L.rotate (t / k) p)).mdifferentiableAt (by simp))
    ((L.contMDiff_rotate (t / k) p).mdifferentiableAt (by simp)) v
  have h3 : ∀ F : L.Smooth → L.PowerSmooth k, F = L.toPower k ∘ L.rotate (t / k) →
      L.powerForm k (F p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) F p v) =
        k * L.θ p v := by
    rintro _ rfl
    rw [h2]
    exact (L.powerForm_apply k _ _).trans (congrArg _ (L.θ_invariant _ p v))
  refine (congrArg (L.powerForm k _) h1.symm).trans ?_
  exact (h3 _ (funext (L.powerRotate_toPower k t))).trans (L.powerForm_apply k p v).symm

/-- A curve of orbits is horizontal if it is the image of a horizontal curve, wherever this lies
over the irreducible locus. -/
theorem isHorizontalAt_powerForm {c : ℝ → L.Total} {t : ℝ}
    (hc : ∀ q : ℝ → L.Smooth, (∀ᶠ s in 𝓝 t, (q s).1 = c s) →
      IsHorizontalAt (𝓡 (moduliDim g n + 1)) L.θ q t)
    (q : ℝ → L.PowerSmooth k) (hq : ∀ᶠ s in 𝓝 t, (q s).1 = RootOrbits.mk k (c s)) :
    IsHorizontalAt (𝓡 (moduliDim g n + 1)) (L.powerForm k) q t := by
  classical
  have h1 (s : ℝ) (hs : (q s).1 = RootOrbits.mk k (c s)) :
      L.proj (c s) ∈ irreducibleModuli g n d := by
    have := (q s).2
    rwa [hs] at this
  let q' (s : ℝ) : L.Smooth :=
    if h : L.proj (c s) ∈ irreducibleModuli g n d then ⟨c s, h⟩ else ⟨c t, h1 t hq.self_of_nhds⟩
  have h2 : ∀ᶠ s in 𝓝 t, (q' s).1 = c s := hq.mono fun s hs => by simp [q', h1 s hs]
  refine isHorizontalAt_congr (isHorizontalAt_descended (L.isLocalDiffeomorph_toPower k)
    (L.powerForm_apply k) (hc q' h2)) ?_
  filter_upwards [hq, h2] with s hs hs'
  exact Subtype.ext (hs.trans (congrArg (RootOrbits.mk k) hs'.symm))

/-- The `k`-th power of a line bundle. -/
def power : ModuliLineBundle g n d where
  toNeZero := L.toNeZero
  two_le_genus := L.two_le_genus
  Total := RootOrbits k L.Total
  topology := inferInstance
  t2 := inferInstance
  compact := inferInstance
  action := inferInstance
  continuousSMul := inferInstance
  proj := L.powerProj k
  isQuotientMap_proj := L.isQuotientMap_powerProj k
  proj_eq_iff := L.powerProj_eq_iff k
  free := RootOrbits.eq_one_of_smul_eq k L.free
  chartedBundle := inferInstance
  isManifoldBundle := inferInstance
  contMDiff_proj := L.contMDiff_powerProj k
  surjective_mfderiv_proj q v := by
    obtain ⟨p, rfl⟩ := L.toPower_surjective k q
    obtain ⟨w, hw⟩ := L.surjective_mfderiv_proj p v
    exact ⟨_, (L.mfderiv_powerProj k p w).trans hw⟩
  contMDiff_rotation := L.contMDiff_powerRotate k
  θ := L.powerForm k
  contMDiff_θ _ := contMDiff_descended (L.isLocalDiffeomorph_toPower k) (L.toPower_surjective k)
    (L.powerForm_apply k) L.contMDiff_θ
  θ_vertical := L.powerForm_vertical k
  θ_invariant := L.powerForm_invariant k
  exists_horizontal_lift γ hγ := by
    obtain ⟨c, hc, h1, h2⟩ := L.exists_horizontal_lift γ hγ
    exact ⟨RootOrbits.mk k ∘ c, (RootOrbits.continuous_mk k).comp hc, h1,
      fun t => L.isHorizontalAt_powerForm k (h2 t)⟩

theorem hasChernForm_power_iff (r : ℝ) : (L.power k).HasChernForm (k * r) ↔ L.HasChernForm r := by
  refine hasCurvatureForm_descended_iff (L.isLocalDiffeomorph_toPower k) (L.toPower_surjective k)
    (L.powerForm_apply k) (Int.cast_ne_zero.2 (NeZero.ne k)) (L.power k).contMDiff_θ L.contMDiff_θ
    fun p v w => ?_
  let := (moduliAtlas L.two_le_genus n d).1
  exact (congrArg₂ (fun v w => k * r * (moduliForm L.two_le_genus n d).1 (L.projSmooth p) v w)
    (L.mfderiv_powerProj k p v) (L.mfderiv_powerProj k p w)).trans (mul_assoc _ _ _)

/-- **The multiples of a Chern form**: for every `k ≠ 0` there is a line bundle with `k` times the
Chern form of a given one. -/
theorem exists_power {k : ℤ} (hk : k ≠ 0) :
    ∃ L' : ModuliLineBundle g n d, ∀ r : ℝ, L'.HasChernForm (k * r) ↔ L.HasChernForm r :=
  have : NeZero k := ⟨hk⟩
  ⟨L.power k, L.hasChernForm_power_iff k⟩

end Supplements.ModuliLineBundle
