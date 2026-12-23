import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.EndSheets
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.EquivariantEnd
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.CuspLink
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Deformed.Develop
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IsometryExt
import Canon.Other.Proofs.Manifold.Hyperbolic.DeformedVolume

/-!
# The end of a deformed structure on the figure-eight complement

The figure-eight group has one class of cusps. So a cusp or a surgery end of a structure with a
deformed holonomy holds, in one translate, a high horoball at `∞`; its axis or parabolic fixed
point ends at `∞`, and the points of the horoball have sheets with joins with `∞`.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.lt_height_cornerWord_smul`
* `Canon.UpperHalfSpace3.FigureEight.hasEndSheets_of_coneCoefficient`
-/

noncomputable section

open Set Matrix Topology Metric OnePoint
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt Deformed
open scoped QuadraticAlgebra

/-! ### The horoballs -/

/-- The elements of the group move a point to height at most its height or the inverse of it. -/
theorem height_smul_le (γ : figureEightGroup) (p : UpperHalfSpace3) :
    (γ • p).height ≤ max p.height p.height⁻¹ := by
  obtain ⟨g, rfl⟩ := toGroup_surjective γ
  rw [toGroup_smul]
  change p.height / p.heightFactor (toSL g.1) ≤ _
  have hp := p.height_pos
  by_cases hc : g.1 1 0 = 0
  · have hdet := g.1.det_coe
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have h1 : norm (g.1 1 1) = 1 := Int.eq_one_of_mul_eq_one_left (norm_nonneg _)
      (show norm (g.1 0 0) * norm (g.1 1 1) = 1 by rw [← norm_mul, hdet]; decide)
    simp [heightFactor, toSL_apply, hc, normSq_toComplex, h1]
  · have h1 : (1 : ℝ) ≤ norm (g.1 1 0) := by exact_mod_cast one_le_norm hc
    have hle : p.height ^ 2 ≤ p.heightFactor (toSL g.1) := by
      simp only [heightFactor, toSL_apply, normSq_toComplex]
      nlinarith [Complex.normSq_nonneg (toComplex (g.1 1 0) * p.base + toComplex (g.1 1 1)),
        sq_nonneg p.height]
    refine le_trans ?_ (le_max_right _ _)
    rw [div_le_iff₀ (p.heightFactor_pos _), ← div_eq_inv_mul, le_div_iff₀ hp]
    linarith

/-- A point of a corner with little weight elsewhere is carried high. -/
theorem lt_height_cornerWord_smul {M : ℝ} (hM : 0 ≤ M) (i : Fin 2) (a : Fin 4) {u : Fin 4 → ℝ}
    (hu : IsWeight u) (ha : 1 - 1 / (4 * (M ^ 2 + 1)) < u a) :
    M < (cornerWord groupPairing i a • develop i u).height := by
  obtain ⟨hmem, hbij, hzero, hperm⟩ := corner_spec.1 i a
  set σ := Equiv.ofBijective _ hbij
  have hv : IsWeight (u ∘ σ.symm) :=
    ⟨fun k => hu.nonneg _, (Equiv.sum_comp σ.symm u).trans hu.sum_eq_one, fun k => hu.ne_one _⟩
  obtain ⟨-, hgd⟩ := smul_develop_of_perm
    (g := translation (-cornerOrigin i a) * cornerWord pairingMatrix i a) (j := i) σ
    (fun c => by
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simpa [translation, σ] using hperm c) hv
  rw [show (u ∘ σ.symm) ∘ σ = u by ext; simp, map_mul, mul_smul] at hgd
  have hword : cornerWord groupPairing i a = toGroup ⟨_, hmem⟩ := by
    have hcoe : (cornerWord rileyPairing i a : riley).1 = cornerWord pairingMatrix i a :=
      map_cornerWord riley.subtype rileyPairing i a
    rw [show groupPairing = toGroup ∘ rileyPairing from rfl, ← map_cornerWord]
    exact congrArg toGroup (Subtype.ext hcoe)
  have hT : toSL (translation (-cornerOrigin i a)) =
      translationMatrix (toComplex (-cornerOrigin i a)) := by
    ext c d
    rw [toSL_apply]
    fin_cases c <;> fin_cases d <;> simp [translation, translationMatrix]
  rw [hT] at hgd
  rw [hword, toGroup_smul, ← translationMatrix_smul_height _ (toComplex (-cornerOrigin i a)),
    show translationMatrix (toComplex (-cornerOrigin i a)) •
      toSL (cornerWord pairingMatrix i a) • develop i u = develop i (u ∘ σ.symm) from hgd]
  set v := u ∘ σ.symm with hvdef
  have hv0 : v 0 = u a := by
    rw [hvdef, Function.comp_apply]
    exact congrArg u (σ.symm_apply_eq.2 hzero.symm)
  obtain ⟨hd, hc⟩ := hv.pos
  have hsum := hv.sum_eq_one
  simp [Fin.sum_univ_four] at hsum
  set t := v 1 + v 2 + v 3
  have ht : t * (4 * (M ^ 2 + 1)) < 1 := by
    rw [← lt_div_iff₀ (by positivity)]
    linarith
  have hps : t * (1 - t) ≤ pairSum v := by
    have h1 := hv.nonneg 1; have h2 := hv.nonneg 2; have h3 := hv.nonneg 3
    rw [show 1 - t = v 0 by simp only [t]; linarith]
    simp only [pairSum, t]
    nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3]
  rw [develop, dif_pos ⟨hd, hc⟩]
  show M < √(pairSum v) / t
  rw [lt_div_iff₀ hc, Real.lt_sqrt (mul_nonneg hM hc.le)]
  nlinarith [mul_pos hc hc, sq_nonneg M, mul_lt_mul_of_pos_left ht hc]

/-- Every orbit meets a compact set or reaches above a given height. -/
theorem exists_compact_core {M : ℝ} (hM : 0 ≤ M) : ∃ K : Set UpperHalfSpace3, IsCompact K ∧
    ∀ x, (∃ γ : figureEightGroup, γ • x ∈ K) ∨ ∃ γ : figureEightGroup, M < (γ • x).height := by
  set δ := 1 / (4 * (M ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  set S : Set (Fin 4 → ℝ) := stdSimplex ℝ (Fin 4) ∩ ⋂ a, {u | u a ≤ 1 - δ}
  have hS : IsCompact S := (isCompact_stdSimplex ℝ (Fin 4)).inter_right
    (isClosed_iInter fun a => isClosed_le (continuous_apply a) continuous_const)
  have hw : ∀ u ∈ S, IsWeight u := fun u hu => ⟨hu.1.1, hu.1.2, fun a h => by
    have := mem_iInter.1 hu.2 a
    simp only [mem_ofPred_eq, h] at this
    linarith⟩
  refine ⟨⋃ i, develop i '' S, isCompact_iUnion fun i =>
    hS.image_of_continuousOn ((continuousOn_develop i).mono hw), fun x => ?_⟩
  obtain ⟨⟨γ, i⟩, u, hu, rfl⟩ := exists_mem_tile x
  by_cases h : ∀ a, u a ≤ 1 - δ
  · exact Or.inl ⟨γ⁻¹, mem_iUnion.2 ⟨i, u, ⟨⟨hu.nonneg, hu.sum_eq_one⟩, mem_iInter.2 h⟩,
      (inv_smul_smul _ _).symm⟩⟩
  · push Not at h
    obtain ⟨a, ha⟩ := h
    refine Or.inr ⟨cornerWord groupPairing i a * γ⁻¹, ?_⟩
    rw [mul_smul, inv_smul_smul]
    exact lt_height_cornerWord_smul hM i a hu ha

/-- An open piece of an end with its translates, closed high up and escaping the compact sets,
holds a horoball at `∞` in one translate. -/
theorem exists_translate_high {T : Set UpperHalfSpace3} (hTo : IsOpen T)
    (hT : ∀ δ : figureEightGroup, ∀ x ∈ T, δ • x ∈ T → ∀ y ∈ T, δ • y ∈ T)
    (hcl : ∃ M, ∀ x : UpperHalfSpace3, M < x.height →
      x ∈ closure (⋃ γ : figureEightGroup, (γ • ·) '' T) → ∃ γ : figureEightGroup, γ • x ∈ T)
    (hesc : ∀ K, IsCompact K → ∃ x ∈ T, ∀ γ : figureEightGroup, γ • x ∉ K) :
    ∃ M, 0 < M ∧ ∃ γ₀ : figureEightGroup,
      ∀ p : UpperHalfSpace3, M < p.height → γ₀⁻¹ • p ∈ T := by
  obtain ⟨M₀, hM₀⟩ := hcl
  set M := max M₀ 1
  have hM : 0 < M := lt_max_of_lt_right one_pos
  obtain ⟨K, hK, hcore⟩ := exists_compact_core hM.le
  obtain ⟨x, hxT, hx⟩ := hesc K hK
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ : figureEightGroup, M < (γ • x).height :=
    (hcore x).resolve_left fun ⟨γ, hγ⟩ => hx γ hγ
  refine ⟨M, hM, γ₀, ?_⟩
  set H : Set UpperHalfSpace3 := {p | M < p.height}
  have hH : IsPreconnected H := by
    have e : H = (fun v : ℂ × ℝ =>
        (⟨v.1, max v.2 M, lt_max_of_lt_right hM⟩ : UpperHalfSpace3)) '' (univ ×ˢ Ioi M) := by
      ext p
      refine ⟨fun hp => ⟨(p.base, p.height), ⟨trivial, hp⟩, ?_⟩, ?_⟩
      · ext1 <;> simp [le_of_lt (show M < p.height from hp)]
      · rintro ⟨v, ⟨-, hv⟩, rfl⟩
        exact lt_max_of_lt_left (show M < v.2 from hv)
    rw [e]
    exact (isPreconnected_univ.prod isPreconnected_Ioi).image _
      (continuous_mk continuous_fst (continuous_snd.max continuous_const) _).continuousOn
  set piece : figureEightGroup → Set UpperHalfSpace3 := fun γ => (fun p => γ⁻¹ • p) ⁻¹' T
  have hpo : ∀ γ, IsOpen (piece γ) := fun γ => hTo.preimage (continuous_const_smul _)
  set V : Set UpperHalfSpace3 := ⋃ γ : {γ : figureEightGroup // ¬piece γ ⊆ piece γ₀}, piece γ.1
  have hsub : H ⊆ piece γ₀ ∪ V := by
    set W := ⋃ γ : figureEightGroup, (γ • ·) '' T
    have hWo : IsOpen W := isOpen_iUnion fun γ => γ.1.toHomeomorph.isOpenMap _ hTo
    -- the translates of the piece are closed in the horoball
    have hHW : H ⊆ W := hH.subset_of_closure_inter_subset hWo
      ⟨γ₀ • x, hγ₀, mem_iUnion.2 ⟨γ₀, x, hxT, rfl⟩⟩ fun q hq => by
        obtain ⟨γ, hγ⟩ := hM₀ q (lt_of_le_of_lt (le_max_left _ _) hq.2) hq.1
        exact mem_iUnion.2 ⟨γ⁻¹, γ • q, hγ, inv_smul_smul _ _⟩
    intro p hp
    obtain ⟨γ, y, hy, rfl⟩ := mem_iUnion.1 (hHW hp)
    have hpy : γ • y ∈ piece γ := by
      show γ⁻¹ • γ • y ∈ T
      rwa [inv_smul_smul]
    by_cases hs : piece γ ⊆ piece γ₀
    · exact Or.inl (hs hpy)
    · exact Or.inr (mem_iUnion.2 ⟨⟨γ, hs⟩, hpy⟩)
  have hdisj : Disjoint (piece γ₀) V := by
    refine Set.disjoint_left.2 fun p hp₀ hpV => ?_
    obtain ⟨⟨γ, hγ⟩, hp⟩ := mem_iUnion.1 hpV
    have hp₀' : γ₀⁻¹ • p ∈ T := hp₀
    have hp' : γ⁻¹ • p ∈ T := hp
    refine hγ fun y hy => ?_
    have hy' : γ⁻¹ • y ∈ T := hy
    have h := hT (γ₀⁻¹ * γ) (γ⁻¹ • p) hp' (by rw [mul_smul, smul_inv_smul]; exact hp₀')
      (γ⁻¹ • y) hy'
    show γ₀⁻¹ • y ∈ T
    rw [mul_smul, smul_inv_smul] at h
    exact h
  have hmem : γ₀ • x ∈ H ∩ piece γ₀ := by
    refine ⟨hγ₀, ?_⟩
    show γ₀⁻¹ • γ₀ • x ∈ T
    rw [inv_smul_smul]
    exact hxT
  have hVo : IsOpen V := isOpen_iUnion fun γ => hpo γ.1
  have hne : (H ∩ piece γ₀).Nonempty := ⟨γ₀ • x, hmem⟩
  have hHsub : H ⊆ piece γ₀ :=
    IsPreconnected.subset_left_of_subset_union (hpo γ₀) hVo hdisj hsub hne hH
  intro p hp
  have h : p ∈ piece γ₀ := hHsub hp
  simpa [piece] using h

/-- Equivariance for two translations gives it for the lattice they span. -/
theorem apply_add_lattice {G X : Type*} [Group G] [MulAction G X] {f : ℂ → X} {a b : ℂ} {m l : G}
    (ha : ∀ z, f (z + a) = m • f z) (hb : ∀ z, f (z + b) = l • f z) (j k : ℤ) (z : ℂ) :
    f (z + (j * a + k * b)) = (m ^ j * l ^ k) • f z := by
  have key : ∀ (c : ℂ) (g : G), (∀ z, f (z + c) = g • f z) → ∀ (n : ℤ) z,
      f (z + n * c) = g ^ n • f z := by
    intro c g hc n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro z
      rw [show z + ((n + 1 : ℤ) : ℂ) * c = z + ((n : ℤ) : ℂ) * c + c by push_cast; ring, hc, ih,
        ← mul_smul, _root_.zpow_add_one, ← (Commute.zpow_self g n).eq]
    | pred n ih =>
      intro z
      have h := hc (z + ((-n - 1 : ℤ) : ℂ) * c)
      rw [show z + ((-n - 1 : ℤ) : ℂ) * c + c = z + ((-n : ℤ) : ℂ) * c by push_cast; ring, ih,
        ← inv_smul_eq_iff] at h
      rw [← h, ← mul_smul, _root_.zpow_sub_one, ((Commute.refl g).inv_left.zpow_right _).eq]
  rw [add_comm (↑j * a), ← add_assoc, key a m ha j, key b l hb k, mul_smul]

/-- The first pairing moves horizontally. -/
theorem height_groupPairing_one_smul (p : UpperHalfSpace3) :
    (groupPairing 1 • p).height = p.height := by
  have e : toSL (pairingMatrix 1) = translationMatrix (-1) := by
    rw [show pairingMatrix 1 = translation (-1) by decide +kernel]
    ext c d
    rw [toSL_apply]
    fin_cases c <;> fin_cases d <;> simp [translation, translationMatrix]
  rw [groupPairing, toGroup_smul, show ((rileyPairing 1 : riley) : SL(2, EisensteinInt)) =
    pairingMatrix 1 from rfl, e, translationMatrix_smul_height]

/-! ### The two kinds of end -/

/-- A matrix fixing only `∞` conjugate by `G` to a dilation has `∞` at an end of the axis. -/
theorem eq_zero_or_eq_zero_of_conj {X G : SL(2, ℂ)} (h10 : X 1 0 = 0) (h01 : X 0 1 ≠ 0) {a : ℂˣ}
    (h : toIsometryEquiv (X * G) = toIsometryEquiv (G * dilationMatrix a)) :
    G 1 0 = 0 ∨ G 1 1 = 0 := by
  by_contra hG
  push Not at hG
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℂ, ε * ε = 1 ∧ ∀ i j, (X * G : SL(2, ℂ)) i j =
      ε * (G * dilationMatrix a : SL(2, ℂ)) i j := by
    rcases eq_or_eq_neg_of_toIsometryEquiv_eq h with e | e
    · exact ⟨1, one_mul 1, fun i j => by rw [e, one_mul]⟩
    · exact ⟨-1, by ring, fun i j => by rw [e]; simp⟩
  have e10 := he 1 0
  have e11 := he 1 1
  have e00 := he 0 0
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at e10 e11 e00
  simp [dilationMatrix, h10] at e10 e11 e00
  have h1 : X 1 1 = ε * (a : ℂ) := mul_right_cancel₀ hG.1 (by linear_combination e10)
  have h2 : X 1 1 = ε * (a : ℂ)⁻¹ := mul_right_cancel₀ hG.2 (by linear_combination e11)
  have hdX : X 0 0 * X 1 1 = 1 := by
    have := X.det_coe
    rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at this
  have hsq : X 1 1 * X 1 1 = 1 := by
    conv_lhs => arg 1; rw [h1]
    rw [h2, mul_mul_mul_comm, hε, mul_inv_cancel₀ a.ne_zero, one_mul]
  have h00 : X 0 0 = X 1 1 := by linear_combination X 1 1 * hdX - X 0 0 * hsq
  exact mul_ne_zero h01 hG.1 (by linear_combination e00 - G 0 0 * h00 - G 0 0 * h1)

/-- A matrix fixing only `∞` conjugate by `G` to a translation has `∞` at its fixed point. -/
theorem eq_zero_of_conj {X G : SL(2, ℂ)} (h10 : X 1 0 = 0) (h01 : X 0 1 ≠ 0) {s : ℂ}
    (h : toIsometryEquiv (X * G) = toIsometryEquiv (G * translationMatrix s)) : G 1 0 = 0 := by
  by_contra hG
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℂ, ε * ε = 1 ∧ ∀ i j, (X * G : SL(2, ℂ)) i j =
      ε * (G * translationMatrix s : SL(2, ℂ)) i j := by
    rcases eq_or_eq_neg_of_toIsometryEquiv_eq h with e | e
    · exact ⟨1, one_mul 1, fun i j => by rw [e, one_mul]⟩
    · exact ⟨-1, by ring, fun i j => by rw [e]; simp⟩
  have e10 := he 1 0
  have e00 := he 0 0
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at e10 e00
  simp [translationMatrix, h10] at e10 e00
  have h1 : X 1 1 = ε := e10.resolve_right hG
  have hdX : X 0 0 * X 1 1 = 1 := by
    have := X.det_coe
    rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at this
  rw [h1] at hdX
  have h00 : X 0 0 = ε := by linear_combination ε * hdX - X 0 0 * hε
  exact mul_ne_zero h01 hG (by linear_combination e00 - G 0 0 * h00)

/-- The deformed representation takes values in `SL(2, ℂ)`. -/
theorem exists_holonomy_eq {b : ℝ} (hb : modulus b ≤ 4) (γ : figureEightGroup) :
    ∃ g : SL(2, ℂ), (pair b).holonomy γ = toIsometryEquiv g := by
  have hγ : γ ∈ Subgroup.closure (Set.range groupPairing) :=
    closure_groupPairing ▸ Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    exact ⟨_, Parameters.holonomy_groupPairing (isRiley_pair hb) f⟩
  | one => exact ⟨1, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    exact ⟨a * c, by simp [ha, hc]⟩
  | inv x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨a⁻¹, by simp [ha]⟩

variable {ι M : Type*} [TopologicalSpace M] {U : Set M} {e : ι → Torus → M}
  {φ : U ≃ₜ MulAction.orbitRel.Quotient figureEightGroup UpperHalfSpace3}
  {D : HyperbolicDevelopingPair figureEightGroup} {i : ι} {m l : figureEightGroup} {b : ℝ}

/-- A surgery end whose meridian turns has sheets in a horoball at `∞`. -/
theorem hasEndSheets_of_surgeryEnd (hb : modulus b ≤ 4) (hhol : D.holonomy = (pair b).holonomy)
    {u v : ℂ} (hu : u.re = 0) (hu1 : Complex.exp u ≠ 1) (h : HasSurgeryEnd e φ D i m l u v) :
    HasEndSheets D := by
  obtain ⟨g, R, ψ, hR, huv, hψ, heq, horb, -⟩ := h
  have hfree := D.isUniformizingGroup.eq_one_of_smul_eq
  have := D.isUniformizingGroup.properlyDiscontinuous
  have hlat : ∀ r ∈ Ioo 0 R, ∀ (j k : ℤ) (w : ℂ),
      ψ (r, w + (j * u + k * v)) = (m ^ j * l ^ k) • ψ (r, w) := fun r hr =>
    apply_add_lattice (f := fun w => ψ (r, w)) (fun w => (heq r hr w).2.1) fun w => (heq r hr w).2.2
  have hD : ∀ r ∈ Ioo 0 R, ∀ w, D.developingMap (ψ (r, w)) = g • axisCoordinates r w :=
    fun r hr w => (heq r hr w).1
  have hm : m ≠ 1 := by
    rintro rfl
    have hr : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
    have h := congrArg D.developingMap (heq _ hr 0).2.1
    rw [one_smul, hD _ hr, hD _ hr] at h
    have h' := congrArg base (MulAction.injective g h)
    have ht : (Real.tanh (R / 2) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Real.tanh_eq_sinh_div_cosh]
      exact (div_pos (Real.sinh_pos_iff.2 hr.1) (Real.cosh_pos _)).ne'
    simp only [axisCoordinates, zero_add, Complex.exp_zero] at h'
    exact hu1 (mul_right_cancel₀ ht h')
  -- deep points of the end leave every compact set
  have hdeep : ∀ K, IsCompact K → ∃ ε > 0,
      ∀ r ∈ Ioo 0 ε, r < R → ∀ w, ∀ γ : figureEightGroup, γ • ψ (r, w) ∉ K := by
    intro K hK
    obtain ⟨δ, hδ, hloop⟩ := exists_dist_smul_notMem D hK
    have h0 : ∀ t : ℝ, axisCoordinates 0 ((t : ℂ) * u) = axisCoordinates 0 0 := fun t => by
      ext1 <;> simp [axisCoordinates, hu]
    have hc : Continuous fun x : ℝ × ℝ =>
        dist (axisCoordinates x.1 ((x.2 : ℂ) * u)) (axisCoordinates x.1 0) :=
      (continuous_axisCoordinates.comp (continuous_fst.prodMk (by fun_prop))).dist
        (continuous_axisCoordinates.comp (continuous_fst.prodMk continuous_const))
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        dist (axisCoordinates r ((t : ℂ) * u)) (axisCoordinates r 0) < δ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually fun t _ =>
        (hc.tendsto' (0, t) 0 (by simp [h0])).eventually (gt_mem_nhds hδ)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε, hε, fun r hr hrR w γ => ?_⟩
    have hr' : r ∈ Ioo 0 R := ⟨hr.1, hrR⟩
    have h1 := hloop (fun t => ψ (r, w + (t : ℂ) * u))
      (hψ.comp (by fun_prop) fun t _ => ⟨hr', trivial⟩) (fun t ht => by
        have e0 : axisCoordinates r w = dilationMatrix (Units.mk0 (Complex.exp (w / 2))
            (Complex.exp_ne_zero _)) • axisCoordinates r 0 := by
          rw [dilationMatrix_smul_axisCoordinates, zero_add]
        have e1 : axisCoordinates r (w + (t : ℂ) * u) = dilationMatrix (Units.mk0
            (Complex.exp (w / 2)) (Complex.exp_ne_zero _)) • axisCoordinates r ((t : ℂ) * u) := by
          rw [dilationMatrix_smul_axisCoordinates, add_comm]
        simp only [Complex.ofReal_zero, zero_mul, add_zero, hD r hr']
        rw [e0, e1]
        erw [(toIsometryEquiv g).isometry.dist_eq,
          (toIsometryEquiv (dilationMatrix _)).isometry.dist_eq]
        refine hball ?_ t ht
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
        exact hr.2) m hm (by simp [(heq r hr' w).2.1]) γ
    simpa using h1
  -- a parallelogram of periods
  obtain ⟨P, hP, hcov⟩ : ∃ P : Set ℂ, IsCompact P ∧
      ∀ w, ∃ z ∈ P, ∃ j k : ℤ, w = z + (j * u + k * v) := by
    obtain ⟨K, hK, -, hKcov⟩ := exists_compact_band huv (h₁ := 1) one_pos
    refine ⟨_, hK.image continuous_base, fun w => ?_⟩
    obtain ⟨q, hq, j, k, he⟩ := hKcov ⟨w, 1, one_pos⟩ ⟨le_rfl, le_rfl⟩
    exact ⟨q.base, ⟨q, hq, rfl⟩, j, k,
      (congrArg base he).trans (translationMatrix_smul_base q _)⟩
  intro K₀ hK₀
  obtain ⟨ε₀, hε₀, hdeep₀'⟩ := hdeep K₀ hK₀
  set R₂ := min (R / 2) ε₀ with hR₂def
  have hR₂0 : 0 < R₂ := lt_min (half_pos hR) hε₀
  have hR2 : R₂ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  set Y : Set (ℝ × ℂ) := Ioo 0 R₂ ×ˢ univ with hY
  have hYR : Y ⊆ Ioo 0 R ×ˢ univ := prod_mono (Ioo_subset_Ioo_right hR2.le) le_rfl
  set T := ψ '' Y with hTdef
  have hTo : IsOpen T := isOpen_image_of_comp D.isLocalHomeomorph (isOpen_Ioo.prod isOpen_univ)
    (hψ.mono hYR) fun V hV hVY => by
      rw [show D.developingMap ∘ ψ '' V = (g • ·) '' ((fun x => axisCoordinates x.1 x.2) '' V) by
        rw [image_image]; exact image_congr fun x hx => hD _ (hYR (hVY hx)).1 _]
      exact (toIsometryEquiv g).toHomeomorph.isOpenMap _
        (isOpen_image_axisCoordinates hV fun x hx => (hVY hx).1.1)
  have hlatt : ∀ (δ : figureEightGroup), ∀ x ∈ Y, ∀ y ∈ Y, δ • ψ x = ψ y →
      ∃ j k : ℤ, δ = m ^ j * l ^ k := by
    intro δ x hx y hy hxy
    obtain ⟨j, k, he⟩ := horb y (hYR hy) x (hYR hx) ⟨δ, hxy⟩
    refine ⟨j, k, ?_⟩
    rw [he, add_assoc, hlat x.1 (hYR hx).1 j k x.2, ← inv_smul_eq_iff, ← mul_smul] at hxy
    exact (inv_mul_eq_one.1 (hfree _ _ hxy)).symm
  obtain ⟨H, hH0, γ₀, hhigh⟩ := exists_translate_high hTo
    (fun δ x ⟨x', hx', hxe⟩ ⟨y', hy', hye⟩ z ⟨z', hz', hze⟩ => by
      subst hxe hze
      obtain ⟨j, k, rfl⟩ := hlatt δ x' hx' y' hy' hye.symm
      exact ⟨(z'.1, z'.2 + (j * u + k * v)), ⟨hz'.1, trivial⟩, hlat z'.1 (hYR hz').1 j k z'.2⟩)
    (by
      obtain ⟨B, hB⟩ : ∃ B, ∀ q ∈ ψ '' ({R₂} ×ˢ P), max q.height q.height⁻¹ ≤ B := by
        have hc : ContinuousOn ψ ({R₂} ×ˢ P) :=
          hψ.mono (prod_mono (singleton_subset_iff.2 ⟨hR₂0, hR2⟩) (subset_univ _))
        obtain ⟨B, hB⟩ := ((isCompact_singleton.prod hP).image_of_continuousOn hc).bddAbove_image
          (f := fun q : UpperHalfSpace3 => max q.height q.height⁻¹)
          (continuous_height.max (continuous_height.inv₀ fun q => q.height_pos.ne')).continuousOn
        exact ⟨B, fun q hq => hB ⟨q, hq, rfl⟩⟩
      refine ⟨B, fun x hxB hx => ?_⟩
      obtain ⟨ε, hε, hdeep⟩ := hdeep (closedBall x 1) (isCompact_closedBall _ _)
      set ε' := min ε (R₂ / 2)
      have hε' : 0 < ε' := lt_min hε (half_pos hR₂0)
      set C := ψ '' (Icc ε' R₂ ×ˢ P)
      have hC : IsCompact C := (isCompact_Icc.prod hP).image_of_continuousOn
        (hψ.mono (prod_mono (fun r hr => ⟨hε'.trans_le hr.1, hr.2.trans_lt hR2⟩) (subset_univ _)))
      set F := {γ : figureEightGroup | ((γ • ·) '' C ∩ closedBall x 1).Nonempty}
      have hF : F.Finite := by
        refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := figureEightGroup) hC
          (isCompact_closedBall x 1)).subset fun γ hγ => hγ
      have hclosed : IsClosed (⋃ γ ∈ F, (γ • ·) '' C) :=
        hF.isClosed_biUnion fun γ _ => (hC.image (continuous_const_smul γ)).isClosed
      have hxF : x ∈ ⋃ γ ∈ F, (γ • ·) '' C := by
        rw [← hclosed.closure_eq]
        refine closure_mono ?_ (isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hx⟩)
        rintro y ⟨hyb, hy⟩
        obtain ⟨γ, _, ⟨⟨r, w⟩, hrw, rfl⟩, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨z, hz, j, k, rfl⟩ := hcov w
        have hrR := (hYR hrw).1
        have hre : ε' ≤ r := not_lt.1 fun h' => hdeep r ⟨hrw.1.1, h'.trans_le (min_le_left _ _)⟩
          hrR.2 _ γ (ball_subset_closedBall hyb)
        have hy' : γ • ψ (r, z + (j * u + k * v)) =
            (γ * (m ^ j * l ^ k)) • ψ (r, z) := by rw [mul_smul, hlat r hrR]
        have hmem : (γ * (m ^ j * l ^ k)) • ψ (r, z) ∈ ((γ * (m ^ j * l ^ k)) • ·) '' C :=
          ⟨_, ⟨(r, z), ⟨⟨hre, hrw.1.2.le⟩, hz⟩, rfl⟩, rfl⟩
        simp only at hyb ⊢
        rw [hy'] at hyb ⊢
        exact mem_iUnion₂.2 ⟨_, ⟨_, hmem, ball_subset_closedBall hyb⟩, hmem⟩
      obtain ⟨γ, -, _, ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩, rfl⟩ := mem_iUnion₂.1 hxF
      refine ⟨γ⁻¹, (r, z), ⟨⟨hε'.trans_le hr.1, hr.2.lt_of_ne ?_⟩, trivial⟩,
        (inv_smul_smul _ _).symm⟩
      intro hreq
      simp only at hreq
      subst hreq
      exact absurd ((height_smul_le γ _).trans (hB _ ⟨(R₂, z), ⟨rfl, hz⟩, rfl⟩))
        (not_le.2 hxB))
    (fun K hK => by
      obtain ⟨ε, hε, hdeep⟩ := hdeep K hK
      set r := min ε R₂ / 2
      have h0 : 0 < min ε R₂ := lt_min hε hR₂0
      refine ⟨ψ (r, 0), ⟨(r, 0), ⟨⟨half_pos h0,
        (half_lt_self h0).trans_le (min_le_right _ _)⟩, trivial⟩, rfl⟩, hdeep r ⟨half_pos h0,
        (half_lt_self h0).trans_le (min_le_left _ _)⟩
          (((half_lt_self h0).trans_le (min_le_right _ _)).trans hR2) 0⟩)
  -- the axis ends at infinity
  obtain ⟨p₀, hp₀⟩ : ∃ p : UpperHalfSpace3, H < p.height :=
    ⟨⟨0, H + 1, by linarith⟩, show H < H + 1 by linarith⟩
  obtain ⟨x, hx, hxe⟩ := hhigh p₀ hp₀
  obtain ⟨y, hy, hye⟩ := hhigh (groupPairing 1 • p₀) (by rwa [height_groupPairing_one_smul])
  obtain ⟨j, k, hjk⟩ := hlatt (γ₀⁻¹ * groupPairing 1 * γ₀) x hx y hy (by
    rw [hxe, hye, mul_smul, mul_smul, smul_inv_smul])
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : SL(2, ℂ), D.holonomy γ₀ = toIsometryEquiv g₀ := by
    rw [hhol]
    exact exists_holonomy_eq hb γ₀
  set G := g₀ * g
  set s : ℂ := j * u + k * v
  have hX : toIsometryEquiv ((pair b).pairing 1 * G) = toIsometryEquiv
      (G * dilationMatrix (Units.mk0 (Complex.exp (s / 2)) (Complex.exp_ne_zero _))) := by
    have hV : IsOpen (Ioo 0 R ×ˢ (univ : Set ℂ)) := isOpen_Ioo.prod isOpen_univ
    refine isometry_eq_of_eqOn (isOpen_image_axisCoordinates hV fun x hx => hx.1.1)
      ⟨_, (R₂, 0), ⟨⟨hR₂0, hR2⟩, trivial⟩, rfl⟩ ?_
    rintro _ ⟨⟨r, w⟩, ⟨hr, -⟩, rfl⟩
    simp only [toIsometryEquiv_apply, mul_smul, G, dilationMatrix_smul_axisCoordinates]
    have h := congrArg D.developingMap (congrArg (· • ψ (r, w)) (congrArg (γ₀ * ·) hjk))
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul, mul_smul,
      ← hlat r hr j k w, D.map_smul, D.map_smul, D.map_smul, hD r hr, hD r hr, hhol,
      Parameters.holonomy_groupPairing (isRiley_pair hb), ← hhol, hg₀] at h
    exact h
  have hX10 : ((pair b).pairing 1) 1 0 = 0 := by
    simp [Parameters.pairing, Matrix.SpecialLinearGroup.coe_inv,
      (isRiley_pair hb).coe_meridianMatrix, Matrix.adjugate_fin_two]
  have hX01 : ((pair b).pairing 1) 0 1 ≠ 0 := by
    simp [Parameters.pairing, Matrix.SpecialLinearGroup.coe_inv,
      (isRiley_pair hb).coe_meridianMatrix, Matrix.adjugate_fin_two]
  have hdeep₀ : ∀ f : ℂ → ℂ, ∀ K, IsCompact K → ∃ ε > 0, ∀ r ∈ Ioo 0 ε, r < R₂ → ∀ w,
      ∀ γ : figureEightGroup, γ • γ₀ • ψ (r, f w) ∉ K := fun f K hK => by
    obtain ⟨ε, hε, hd⟩ := hdeep K hK
    exact ⟨ε, hε, fun r hr hrR w γ => by rw [← mul_smul]; exact hd r hr (hrR.trans hR2) _ _⟩
  have hD₀ : ∀ r ∈ Ioo 0 R₂, ∀ w, D.developingMap (γ₀ • ψ (r, w)) = G • axisCoordinates r w :=
    fun r hr w => by
      rw [D.map_smul, hD r ⟨hr.1, hr.2.trans hR2⟩, hg₀, toIsometryEquiv_apply, mul_smul]
  -- these sheets avoid the compact set
  have havoid : ∀ f : ℂ → ℂ, ∀ y ∈ (fun x : ℝ × ℂ => γ₀ • ψ (x.1, f x.2)) '' Y,
      ∀ γ : figureEightGroup, γ • y ∉ K₀ := by
    rintro f _ ⟨x, hx, rfl⟩ γ
    rw [← mul_smul]
    exact hdeep₀' x.1 ⟨hx.1.1, hx.1.2.trans_le (min_le_right _ _)⟩ (hx.1.2.trans hR2) _ _
  refine ⟨H, hH0, fun q hq => ?_⟩
  obtain ⟨⟨r, w⟩, hrw, hqe⟩ := hhigh q hq
  rcases eq_zero_or_eq_zero_of_conj hX10 hX01 hX with hG | hG
  · obtain ⟨W, hWo, hqW, hinj, hWY, hspec⟩ := exists_tubeSheet hG (ψ := fun x => γ₀ • ψ x)
      ((continuous_const_smul γ₀).comp_continuousOn (hψ.mono hYR)) hD₀ (hdeep₀ id) (q := q)
      ⟨(r, w), hrw, by simp only; rw [hqe, smul_inv_smul]⟩
    exact ⟨W, hWo, hqW, hinj, fun y hy => havoid id y (hWY hy), hspec⟩
  · have hG' : (G * inversionMatrix : SL(2, ℂ)) 1 0 = 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [inversionMatrix, hG]
    obtain ⟨W, hWo, hqW, hinj, hWY, hspec⟩ := exists_tubeSheet hG'
      (ψ := fun x => γ₀ • ψ (x.1, Real.pi * Complex.I - x.2))
      ((continuous_const_smul γ₀).comp_continuousOn
        ((hψ.mono hYR).comp (by fun_prop) fun x hx => ⟨hx.1, trivial⟩))
      (fun r hr w => by rw [mul_smul, inversionMatrix_smul_axisCoordinates]; exact hD₀ r hr _)
      (hdeep₀ _) (q := q) ⟨(r, Real.pi * Complex.I - w), ⟨hrw.1, trivial⟩, by
        simp only [sub_sub_cancel]; rw [hqe, smul_inv_smul]⟩
    exact ⟨W, hWo, hqW, hinj, fun y hy => havoid (fun z => Real.pi * Complex.I - z) y (hWY hy),
      hspec⟩

/-- A cusp has sheets in a horoball at `∞`. -/
theorem hasEndSheets_of_cuspEnd (hb : modulus b ≤ 4) (hhol : D.holonomy = (pair b).holonomy)
    (h : HasCuspEnd e φ D i m l) : HasEndSheets D := by
  obtain ⟨g, h₀, a, c, ψ, hh₀, hac, hψ, heq, horb, -⟩ := h
  have hfree := D.isUniformizingGroup.eq_one_of_smul_eq
  have := D.isUniformizingGroup.properlyDiscontinuous
  have hD : ∀ p, h₀ < p.height → D.developingMap (ψ p) = g • p := fun p hp => (heq p hp).1
  have hlat : ∀ (j k : ℤ) (p : UpperHalfSpace3), h₀ < p.height →
      ψ (translationMatrix (j * a + k * c) • p) = (m ^ j * l ^ k) • ψ p := by
    intro j k p hp
    have hsh : ∀ z d : ℂ, translationMatrix (z + d) • p =
        translationMatrix d • translationMatrix z • p := fun z d => by
      ext1
      · simp [translationMatrix_smul_base]; ring
      · simp [translationMatrix_smul_height]
    have h := apply_add_lattice (f := fun z : ℂ => ψ (translationMatrix z • p)) (a := a) (b := c)
      (fun z => by
        show ψ _ = _
        rw [hsh]; exact (heq _ (by rwa [translationMatrix_smul_height])).2.1)
      (fun z => by
        show ψ _ = _
        rw [hsh]; exact (heq _ (by rwa [translationMatrix_smul_height])).2.2) j k 0
    have h0 : translationMatrix 0 • p = p := by
      ext1 <;> simp [translationMatrix_smul_base, translationMatrix_smul_height]
    simpa [h0] using h
  have hm : m ≠ 1 := by
    rintro rfl
    have hp : h₀ < (⟨0, h₀ + 1, by linarith⟩ : UpperHalfSpace3).height :=
      show h₀ < h₀ + 1 by linarith
    have h := congrArg D.developingMap (heq _ hp).2.1
    rw [one_smul, hD _ hp, hD _ (by rw [translationMatrix_smul_height]; exact hp)] at h
    have h' := congrArg base (MulAction.injective g h)
    rw [translationMatrix_smul_base] at h'
    exact hac.ne_zero 0 (by simpa using h')
  -- high points of the end leave every compact set
  have hdeep : ∀ K, IsCompact K → ∃ T, ∀ p, h₀ < p.height → T < p.height →
      ∀ γ : figureEightGroup, γ • ψ p ∉ K := by
    intro K hK
    obtain ⟨δ, hδ, hloop⟩ := exists_dist_smul_notMem D hK
    have hc : Continuous fun z : ℂ =>
        dist (translationMatrix z • (default : UpperHalfSpace3)) default := by
      refine (Continuous.dist ?_ continuous_const)
      refine (continuous_mk (z := fun z : ℂ => (default : UpperHalfSpace3).base + z)
        (t := fun _ => (default : UpperHalfSpace3).height) (by fun_prop) continuous_const
        fun _ => (default : UpperHalfSpace3).height_pos).congr fun z => ?_
      ext1 <;> simp [translationMatrix_smul_base, translationMatrix_smul_height]
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto' 0 0 (by
        rw [show translationMatrix 0 • (default : UpperHalfSpace3) = default by
          ext1 <;> simp [translationMatrix_smul_base, translationMatrix_smul_height], dist_self]
        )).eventually (gt_mem_nhds hδ))
    refine ⟨(‖a‖ + 1) / ε, fun p hp hpT γ => ?_⟩
    have hp0 : translationMatrix 0 • p = p := by
      ext1 <;> simp [translationMatrix_smul_base, translationMatrix_smul_height]
    have h1 := hloop (fun t => ψ (translationMatrix ((t : ℂ) * a) • p))
      (hψ.comp (by
        refine ((continuous_mk (z := fun t : ℝ => p.base + (t : ℂ) * a) (t := fun _ => p.height)
          (by fun_prop) continuous_const fun _ => p.height_pos).congr fun t => ?_).continuousOn
        ext1 <;> simp [translationMatrix_smul_base, translationMatrix_smul_height])
        fun t _ => by simp [translationMatrix_smul_height, hp]) (fun t ht => by
        simp only [Complex.ofReal_zero, zero_mul]
        have h0 : translationMatrix 0 • p = p := by
          ext1 <;> simp [translationMatrix_smul_base, translationMatrix_smul_height]
        rw [h0, hD _ (by rwa [translationMatrix_smul_height]), hD p hp]
        erw [(toIsometryEquiv g).isometry.dist_eq]
        set r : ℂ := ((√p.height : ℝ) : ℂ)
        have hr : r ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 p.height_pos).ne'
        set k := translationMatrix p.base * dilationMatrix (Units.mk0 r hr)
        have hr2 : r ^ 2 = (p.height : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt p.height_pos.le]
        have hn : Complex.normSq r = p.height := by
          rw [Complex.normSq_ofReal, Real.mul_self_sqrt p.height_pos.le]
        have hk : p = k • (default : UpperHalfSpace3) := by
          ext1 <;> simp [k, mul_smul, translationMatrix_smul_base, translationMatrix_smul_height,
            dilationMatrix_smul_base, dilationMatrix_smul_height, default_eq, axisPoint, hn]
        have hk' : translationMatrix ((t : ℂ) * a) • p =
            k • translationMatrix ((t : ℂ) * a / p.height) • (default : UpperHalfSpace3) := by
          have : (p.height : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.height_pos.ne'
          ext1
          · simp [k, mul_smul, translationMatrix_smul_base, dilationMatrix_smul_base, default_eq,
              axisPoint, hr2]
            field_simp
            ring
          · simp [k, mul_smul, translationMatrix_smul_height, dilationMatrix_smul_height,
              default_eq, axisPoint, hn]
        rw [hk']
        conv_lhs => arg 2; rw [hk]
        erw [(toIsometryEquiv k).isometry.dist_eq]
        refine hball ?_
        rw [dist_zero_right, norm_div, _root_.norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos p.height_pos, abs_of_nonneg ht.1,
          div_lt_iff₀ p.height_pos]
        rw [div_lt_iff₀ hε] at hpT
        nlinarith [norm_nonneg a, ht.2]) m hm (by simpa [hp0] using (heq p hp).2.1) γ
    simpa [hp0] using h1
  intro K₀ hK₀
  obtain ⟨T₁, hT₁⟩ := hdeep K₀ hK₀
  set h₁ := max (h₀ + 1) T₁
  have hh₁ : h₀ + 1 ≤ h₁ := le_max_left _ _
  set Y : Set UpperHalfSpace3 := {p | h₁ < p.height}
  have hYh : ∀ p ∈ Y, h₀ < p.height := fun p hp =>
    ((lt_add_one h₀).trans_le hh₁).trans hp
  set T := ψ '' Y
  have hTo : IsOpen T := isOpen_image_of_comp D.isLocalHomeomorph
    (isOpen_lt continuous_const continuous_height) (hψ.mono hYh) fun V hV hVY => by
      rw [show D.developingMap ∘ ψ '' V = (g • ·) '' V from
        image_congr fun x hx => hD x (hYh x (hVY hx))]
      exact (toIsometryEquiv g).toHomeomorph.isOpenMap _ hV
  have hlatt : ∀ δ : figureEightGroup, ∀ x ∈ Y, ∀ y ∈ Y, δ • ψ x = ψ y →
      ∃ j k : ℤ, δ = m ^ j * l ^ k := by
    intro δ x hx y hy hxy
    obtain ⟨j, k, he⟩ := horb y x (hYh y hy) (hYh x hx) ⟨δ, hxy⟩
    refine ⟨j, k, ?_⟩
    rw [he, hlat j k x (hYh x hx), ← inv_smul_eq_iff, ← mul_smul] at hxy
    exact (inv_mul_eq_one.1 (hfree _ _ hxy)).symm
  obtain ⟨H, hH0, γ₀, hhigh⟩ := exists_translate_high hTo
    (fun δ x ⟨x', hx', hxe⟩ ⟨y', hy', hye⟩ z ⟨z', hz', hze⟩ => by
      subst hxe hze
      obtain ⟨j, k, rfl⟩ := hlatt δ x' hx' y' hy' hye.symm
      exact ⟨translationMatrix (j * a + k * c) • z',
        show h₁ < _ by rwa [translationMatrix_smul_height], hlat j k z' (hYh z' hz')⟩)
    (by
      obtain ⟨K₁, hK₁, hK₁h, hK₁cov⟩ := exists_compact_band hac (h₁ := h₁)
        (show 0 < h₁ by linarith)
      obtain ⟨B, hB⟩ := (hK₁.image_of_continuousOn
        (hψ.mono fun p hp => show h₀ < p.height by linarith [(hK₁h p hp).1])).bddAbove_image
        (f := fun q : UpperHalfSpace3 => max q.height q.height⁻¹)
        (continuous_height.max (continuous_height.inv₀ fun q => q.height_pos.ne')).continuousOn
      refine ⟨B, fun x hxB hx => ?_⟩
      obtain ⟨T₀, hdeep⟩ := hdeep (closedBall x 1) (isCompact_closedBall _ _)
      obtain ⟨K₂, hK₂, hK₂h, hK₂cov⟩ := exists_compact_band hac (h₁ := max T₀ h₁)
        (show 0 < h₁ by linarith)
      have hC : IsCompact (ψ '' K₂) := hK₂.image_of_continuousOn
        (hψ.mono fun p hp => show h₀ < p.height by linarith [(hK₂h p hp).1])
      set F := {γ : figureEightGroup | ((γ • ·) '' (ψ '' K₂) ∩ closedBall x 1).Nonempty}
      have hF : F.Finite := (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
        (Γ := figureEightGroup) hC (isCompact_closedBall x 1)).subset fun γ hγ => hγ
      have hclosed : IsClosed (⋃ γ ∈ F, (γ • ·) '' (ψ '' K₂)) :=
        hF.isClosed_biUnion fun γ _ => (hC.image (continuous_const_smul γ)).isClosed
      have hxF : x ∈ ⋃ γ ∈ F, (γ • ·) '' (ψ '' K₂) := by
        rw [← hclosed.closure_eq]
        refine closure_mono ?_ (isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hx⟩)
        rintro y ⟨hyb, hy⟩
        obtain ⟨γ, _, ⟨p, hp, rfl⟩, rfl⟩ := mem_iUnion.1 hy
        have hpT : p.height ≤ max T₀ h₁ := le_max_of_le_left (not_lt.1 fun h' =>
          hdeep p (hYh p hp) h' γ (ball_subset_closedBall hyb))
        obtain ⟨q, hq, j, k, rfl⟩ := hK₂cov p ⟨le_of_lt hp, hpT⟩
        have hy' : γ • ψ (translationMatrix (j * a + k * c) • q) =
            (γ * (m ^ j * l ^ k)) • ψ q := by
          rw [mul_smul, hlat j k q (by linarith [(hK₂h q hq).1])]
        have hmem : (γ * (m ^ j * l ^ k)) • ψ q ∈ ((γ * (m ^ j * l ^ k)) • ·) '' (ψ '' K₂) :=
          ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        simp only at hyb ⊢
        rw [hy'] at hyb ⊢
        exact mem_iUnion₂.2 ⟨_, ⟨_, hmem, ball_subset_closedBall hyb⟩, hmem⟩
      obtain ⟨γ, -, _, ⟨q, hq, rfl⟩, rfl⟩ := mem_iUnion₂.1 hxF
      refine ⟨γ⁻¹, q, (hK₂h q hq).1.lt_of_ne ?_, (inv_smul_smul _ _).symm⟩
      intro hqe
      obtain ⟨q₁, hq₁, j, k, rfl⟩ := hK₁cov q ⟨hqe.le, hqe.ge⟩
      simp only at hxB
      rw [hlat j k q₁ (by linarith [(hK₁h q₁ hq₁).1]), ← mul_smul] at hxB
      exact absurd ((height_smul_le _ _).trans (hB ⟨ψ q₁, ⟨q₁, hq₁, rfl⟩, rfl⟩)) (not_le.2 hxB))
    (fun K hK => by
      obtain ⟨T₀, hdeep⟩ := hdeep K hK
      set t := max T₀ h₁ + 1
      have ht : 0 < t := by linarith [le_max_right T₀ h₁, hh₁]
      exact ⟨ψ ⟨0, t, ht⟩, ⟨_, show h₁ < t by linarith [le_max_right T₀ h₁], rfl⟩,
        hdeep _ (show h₀ < t by linarith [le_max_right T₀ h₁, hh₁])
          (show T₀ < t by linarith [le_max_left T₀ h₁])⟩)
  -- the fixed point is infinity
  obtain ⟨p₀, hp₀⟩ : ∃ p : UpperHalfSpace3, H < p.height :=
    ⟨⟨0, H + 1, by linarith⟩, show H < H + 1 by linarith⟩
  obtain ⟨x, hx, hxe⟩ := hhigh p₀ hp₀
  obtain ⟨y, hy, hye⟩ := hhigh (groupPairing 1 • p₀) (by rwa [height_groupPairing_one_smul])
  obtain ⟨j, k, hjk⟩ := hlatt (γ₀⁻¹ * groupPairing 1 * γ₀) x hx y hy (by
    rw [hxe, hye, mul_smul, mul_smul, smul_inv_smul])
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : SL(2, ℂ), D.holonomy γ₀ = toIsometryEquiv g₀ := by
    rw [hhol]
    exact exists_holonomy_eq hb γ₀
  set G := g₀ * g
  set s : ℂ := j * a + k * c
  have hX : toIsometryEquiv ((pair b).pairing 1 * G) =
      toIsometryEquiv (G * translationMatrix s) := by
    refine isometry_eq_of_eqOn (isOpen_lt continuous_const continuous_height)
      ⟨⟨0, h₀ + 1, by linarith⟩, show h₀ < h₀ + 1 by linarith⟩ fun p (hp : h₀ < p.height) => ?_
    simp only [toIsometryEquiv_apply, mul_smul, G]
    have h := congrArg D.developingMap (congrArg (· • ψ p) (congrArg (γ₀ * ·) hjk))
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul, mul_smul,
      ← hlat j k p hp, D.map_smul, D.map_smul, D.map_smul, hD p hp,
      hD _ (by rwa [translationMatrix_smul_height]), hhol,
        Parameters.holonomy_groupPairing (isRiley_pair hb),
        ← hhol,
      hg₀] at h
    exact h
  have hG : G 1 0 = 0 := eq_zero_of_conj (X := (pair b).pairing 1)
    (by simp [Parameters.pairing, Matrix.SpecialLinearGroup.coe_inv,
      (isRiley_pair hb).coe_meridianMatrix,
      Matrix.adjugate_fin_two])
    (by simp [Parameters.pairing, Matrix.SpecialLinearGroup.coe_inv,
      (isRiley_pair hb).coe_meridianMatrix,
      Matrix.adjugate_fin_two]) hX
  refine ⟨H, hH0, fun q hq => ?_⟩
  obtain ⟨p, hp, hqe⟩ := hhigh q hq
  obtain ⟨W, hWo, hqW, hinj, hWY, hspec⟩ := exists_horoballSheet hG (ψ := fun p => γ₀ • ψ p)
    (h := h₁) ((continuous_const_smul γ₀).comp_continuousOn (hψ.mono hYh))
    (fun p hp => by rw [D.map_smul, hD p (hYh p hp), hg₀, toIsometryEquiv_apply, mul_smul])
    (fun K hK => by
      obtain ⟨T₀, hT₀⟩ := hdeep K hK
      exact ⟨T₀, fun p hp hpT γ => by rw [← mul_smul]; exact hT₀ p (hYh p hp) hpT _⟩)
    (by linarith) (q := q) ⟨p, hp, by simp only; rw [hqe, smul_inv_smul]⟩
  refine ⟨W, hWo, hqW, hinj, fun y hy γ => ?_, hspec⟩
  obtain ⟨p', hp', rfl⟩ := hWY hy
  rw [← mul_smul]
  exact hT₁ p' (hYh p' hp') ((le_max_right _ _).trans_lt hp') _

/-- The end of a structure in which the meridian turns by `2π b`, `b` small, or is parabolic, has
sheets in a horoball at `∞`. -/
theorem hasEndSheets_of_coneCoefficient (hb : |b| ≤ 1 / 20) (hhol : D.holonomy = (pair b).holonomy)
    {u v : ℂ}
    (h : HasSurgeryCoefficient e φ D i m l u v (coneCoefficient b)) :
    HasEndSheets D := by
  have hk : modulus b ≤ 4 := by linarith [modulus_le (le_trans hb (by norm_num) : |b| ≤ 1 / 6)]
  rcases eq_or_ne b 0 with hb0 | hb0
  · rw [coneCoefficient, if_pos hb0] at h
    exact hasEndSheets_of_cuspEnd hk hhol h.2.2
  · rw [coneCoefficient, if_neg hb0] at h
    obtain ⟨hend, heq⟩ := h
    have hu : u = ((2 * Real.pi * b : ℝ) : ℂ) * Complex.I := by
      have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0
      simp only [Complex.ofReal_inv, Complex.ofReal_zero, zero_mul, add_zero] at heq
      rw [inv_mul_eq_iff_eq_mul₀ hbc] at heq
      rw [heq]; push_cast; ring
    refine hasEndSheets_of_surgeryEnd hk hhol (by simp [hu]) ?_ hend
    rw [hu, Ne, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have h1 := congrArg Complex.im hn
    simp at h1
    have hn' : b = n := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
    have hlt : |(n : ℝ)| < 1 := by rw [← hn']; linarith
    have : |n| < 1 := by exact_mod_cast hlt
    exact hb0 (by rw [hn', Int.abs_lt_one_iff.1 this]; simp)

end Canon.UpperHalfSpace3.FigureEight

end
