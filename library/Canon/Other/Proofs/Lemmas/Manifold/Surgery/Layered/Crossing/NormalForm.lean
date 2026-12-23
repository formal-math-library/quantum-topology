import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.StraightBand
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Isotopy

/-!
# A band crossed along fibres

Of two letters of a word the second may be moved through bands until the core of the first runs
through it in finitely many whole fibres. The words before and after a slide of the first over the
second keep their classes.

## Main definitions

* `SignedBand.Crossings a b`: the fibres of `b` along which the core of `a` runs.

## Main results

* `LayerCollar.exists_crossings`: every pair of letters has a normal form.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

namespace SignedBand

/-- The core of `a` meets the band `b` in whole fibres, one for each crossing. -/
structure Crossings (a b : SignedBand F) where
  /-- The number of crossings. -/
  num : ℕ
  /-- The place of a crossing along `b`. -/
  place : Fin num → ℝ
  /-- The time at which the core of `a` is at a height of the fibre. -/
  time : Fin num → ℝ → ℝ
  contDiff_time : ∀ l, ContDiff ℝ ∞ (time l)
  deriv_time_ne_zero : ∀ l p, deriv (time l) p ≠ 0
  band_time : ∀ l p, a.band (time l p, 0) = b.band (place l, p)
  exists_time : ∀ t, a.band (t, 0) ∈ range b.band → ∃ l p, ∃ n : ℤ, t = time l p + n
  place_injective : ∀ l l' (m : ℤ), place l' = place l + m → l = l'

variable {a b : SignedBand F} (C : Crossings a b)

omit [IsManifold (𝓡 2) ∞ F] in
theorem Crossings.band_time_add (l : Fin C.num) (p : ℝ) (n : ℤ) :
    a.band (C.time l p + n, 0) = b.band (C.place l, p) := by
  rw [a.isAnnularBand.apply_add_int, C.band_time]

omit [IsManifold (𝓡 2) ∞ F] in
theorem Crossings.time_injective {l l' : Fin C.num} {p p' : ℝ} {n : ℤ}
    (h : C.time l' p' = C.time l p + n) : l = l' ∧ p = p' ∧ n = 0 := by
  have hb : b.band (C.place l, p) = b.band (C.place l', p') := by
    rw [← C.band_time_add l p n, ← h, C.band_time]
  obtain ⟨hp, m, hm⟩ := b.isAnnularBand.injective_mod _ _ hb
  obtain rfl := C.place_injective l l' m hm
  obtain rfl : p = p' := hp
  exact ⟨rfl, rfl, by simpa using h⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- A band is joined through bands to the one with the height changed by an increasing map. -/
theorem exists_heightFamily (b : SignedBand F) {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h)
    (hd : ∀ s, 0 < deriv h s) : ∃ B : ℝ → SignedBand F,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ (fun p : ℝ × (ℝ × ℝ) => (B p.1).band p.2) ∧
      (∀ r, (B r).sign = b.sign) ∧ B 0 = b ∧ ∀ q, (B 1).band q = b.band (q.1, h q.2) := by
  set φ := Real.smoothTransition with hφ
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + φ p.1 * (h p.2 - p.2) :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hs.comp contDiff_snd).sub contDiff_snd))
  have hHr : ∀ r, ContDiff ℝ ∞ fun s => s + φ r * (h s - s) := fun r =>
    contDiff_id.add (contDiff_const.mul (hs.sub contDiff_id))
  have hpos : ∀ r s, 0 < deriv (fun s => s + φ r * (h s - s)) s := fun r s => by
    have hq := (hasDerivAt_id' s).add
      ((((hs.differentiable (by simp) s).hasDerivAt).sub (hasDerivAt_id' s)).const_mul (φ r))
    rw [show deriv (fun s => s + φ r * (h s - s)) s = _ from hq.deriv]
    rcases (Real.smoothTransition.le_one r).lt_or_eq with h1 | h1
    · nlinarith [Real.smoothTransition.nonneg r, hd s]
    · rw [hφ, h1]; linarith [hd s]
  refine ⟨fun r => ⟨fun q => b.band (q.1, q.2 + φ r * (h q.2 - q.2)),
      b.isAnnularBand.comp_height (hHr r) (strictMono_of_deriv_pos (hpos r)).injective
        fun s => (hpos r s).ne', b.sign⟩,
    b.isAnnularBand.contMDiff.comp
      ((contDiff_fst.contMDiff.comp contMDiff_snd).prodMk_space
        (hH.contMDiff.comp
          (contMDiff_fst.prodMk_space (contDiff_snd.contMDiff.comp contMDiff_snd)))),
    fun _ => rfl, ?_, fun q => ?_⟩
  · cases b
    simp [hφ, Real.smoothTransition.zero]
  · simp [hφ, Real.smoothTransition.one]

end SignedBand

namespace LayerCollar

variable [T2Space F] (c : LayerCollar F)

omit [IsManifold (𝓡 2) ∞ F] in
/-- Moving the upper of two letters through bands changes neither of the words before and after a
slide of the lower over it. -/
theorem equivalent_slide_of_family (u v : List (SignedBand F)) (a : SignedBand F)
    {B : ℝ → SignedBand F}
    (hB : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ fun p : ℝ × (ℝ × ℝ) => (B p.1).band p.2)
    (hsign : ∀ r, (B r).sign = (B 0).sign) :
    c.Equivalent (u ++ a :: B 0 :: v) (u ++ a :: B 1 :: v) ∧
      c.Equivalent (u ++ B 0 :: a.map (B 0).twist :: v) (u ++ B 1 :: a.map (B 1).twist :: v) := by
  refine ⟨by simpa using c.equivalent_of_family (u ++ [a]) v hB hsign, ?_⟩
  have hc : ∀ b : SignedBand F,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ fun p : ℝ × (ℝ × ℝ) => b.band p.2 :=
    fun b => b.isAnnularBand.contMDiff.comp contMDiff_snd
  have ha : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞
      fun p : ℝ × (ℝ × ℝ) => (a.map (B p.1).twist).band p.2 :=
    ((Band.contMDiff_twist_family hB (fun r => (B r).isAnnularBand) ((B 0).sign : ℤ)).comp
      (contMDiff_fst.prodMk (hc a))).congr fun p => by
        simp [SignedBand.map, SignedBand.twist, bandTwist, hsign p.1]
        rfl
  have h := c.equivalent_of_families
    (u.map (fun b _ => b) ++ B :: (fun r => a.map (B r).twist) :: v.map (fun b _ => b))
    (fun A hA => ?_) (fun A hA => ?_)
  · simpa [List.map_map, Function.comp_def] using h
  all_goals
    simp only [List.mem_append, List.mem_map, List.mem_cons] at hA
    rcases hA with ⟨b, -, rfl⟩ | rfl | rfl | ⟨b, -, rfl⟩
  · exact hc b
  · exact hB
  · exact ha
  · exact hc b
  · exact fun _ => rfl
  · exact hsign
  · exact fun _ => rfl
  · exact fun _ => rfl

/-- The upper of two letters may be moved until the core of the lower crosses it along fibres,
the classes of the words before and after the slide being kept. -/
theorem exists_crossings (o : ManifoldOrientation (𝓡 2) F) (u v : List (SignedBand F))
    (a b : SignedBand F) : ∃ b' : SignedBand F, Nonempty (SignedBand.Crossings a b') ∧
      c.Equivalent (u ++ a :: b :: v) (u ++ a :: b' :: v) ∧
      c.Equivalent (u ++ b :: a.map b.twist :: v) (u ++ b' :: a.map b'.twist :: v) := by
  -- a parallel of the core crossed transversely
  obtain ⟨s₀, -, -, hs₀⟩ := b.isAnnularBand.exists_isTransverse_parallel
    (fun _ : Unit => a.core) zero_lt_one (S := ∅) finite_empty
  obtain ⟨B₁, hB₁, hB₁s, hB₁0, hB₁e⟩ := b.exists_heightFamily (h := fun s => s + s₀)
    (contDiff_id.add contDiff_const) fun s => by simp
  set b₁ := B₁ 1
  set α := b₁.core with hα
  have hαs : α.toFun = (b.isAnnularBand.parallel s₀).toFun := funext fun t => by
    show b₁.band (t, 0) = b.band (t, s₀)
    rw [hB₁e, zero_add]
  have ht : ∀ _ : Unit, α.IsTransverse a.core := fun _ => by
    intro x y hxy
    have h := hs₀ () x y (by rw [← hxy]; exact (congrFun hαs x).symm)
    unfold SimpleClosedCurve.velocity at h ⊢
    rwa [hαs]
  obtain ⟨e, w, he, hcore, -, hmem, hfib⟩ := exists_straightBand o (fun _ : Unit => a.core)
    isOpen_univ (subset_univ α.range) ht fun i j h => absurd (Subsingleton.elim i j) h
  obtain ⟨he', -⟩ := he.isBand_squeezeLine
  obtain ⟨σ, τ, hσ, hτ, g, hg, ε, hε, hlin⟩ :=
    b₁.isAnnularBand.exists_isIsotopicToIdIn_linear he' (V := univ)
      (congrArg range (funext fun t => by
        show b₁.band (t, 0) = e (t, squeezeLine w 0)
        rw [squeezeLine_zero, hcore]; rfl)) isOpen_univ fun _ => mem_univ _
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hg.isCompactlyIsotopicToId
  set B₂ : ℝ → SignedBand F := fun r => b₁.map (Φ r)
  have hq : ∀ s, HasDerivAt (squeezeLine ε) (ε * (2 / Real.pi) * (1 / (1 + s ^ 2))) s := fun s =>
    (Real.hasDerivAt_arctan s).const_mul _
  obtain ⟨B₃, hB₃, hB₃s, hB₃0, hB₃e⟩ := (B₂ 1).exists_heightFamily (h := squeezeLine ε)
    (contDiff_squeezeLine ε) fun s => by rw [(hq s).deriv]; positivity
  have e₁ := c.equivalent_slide_of_family u v a hB₁ fun r => by rw [hB₁s, hB₁s]
  have e₂ := c.equivalent_slide_of_family u v a (B := B₂)
    (hΦ.comp (contMDiff_fst.prodMk (b₁.isAnnularBand.contMDiff.comp contMDiff_snd))) fun _ => rfl
  have e₃ := c.equivalent_slide_of_family u v a hB₃ fun r => by rw [hB₃s, hB₃s]
  rw [hB₁0] at e₁
  rw [show B₂ 0 = b₁ from SignedBand.ext (funext fun q => hΦ0 _) rfl] at e₂
  rw [hB₃0] at e₃
  refine ⟨B₃ 1, ⟨?_⟩, e₁.1.trans _ _ _ (e₂.1.trans _ _ _ e₃.1),
    e₁.2.trans _ _ _ (e₂.2.trans _ _ _ e₃.2)⟩
  -- the fibres
  set η : ℝ → ℝ := fun p => squeezeLine w (τ * squeezeLine ε p) with hη
  have hb' : ∀ q, (B₃ 1).band q = e (σ * q.1, η q.2) := fun q => by
    rw [hB₃e]
    show Φ 1 (b₁.band (q.1, squeezeLine ε q.2)) = _
    rw [hΦ1, hlin _ (abs_squeezeLine_lt hε q.2)]
  have hηw : ∀ p, |η p| < w := fun p => abs_squeezeLine_lt he.pos _
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set Z : Set ℝ := Icc 0 1 ∩ α.toFun ⁻¹' a.core.range ∩ Ico 0 1
  have hZ : Z.Finite := (finite_crossings o (ht ()).symm 0 1).subset inter_subset_left
  have := hZ.fintype
  set ι : Fin (Fintype.card Z) → Z := ⇑(Fintype.equivFin Z).symm
  have hex : ∀ l, ∃ φ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
      ∀ x, |x| < w → a.core (φ + σ' * x) = e ((ι l : ℝ), x) := fun l => by
    obtain ⟨φ, hφ⟩ := (ι l).2.1.2
    obtain ⟨σ', hσ', h⟩ := hfib () _ φ hφ
    exact ⟨φ, σ', hσ', h⟩
  choose φ σ' hσ' hφ using hex
  refine
    { num := Fintype.card Z
      place := fun l => σ * ι l
      time := fun l p => φ l + σ' l * η p
      contDiff_time := fun l => contDiff_const.add (contDiff_const.mul
        ((contDiff_squeezeLine w).comp (contDiff_const.mul (contDiff_squeezeLine ε))))
      deriv_time_ne_zero := fun l p => ?_
      band_time := fun l p => ?_
      exists_time := fun t h => ?_
      place_injective := fun l l' m h => ?_ }
  · have hd := ((((Real.hasDerivAt_arctan (τ * squeezeLine ε p)).const_mul (w * (2 / Real.pi))).comp
      p ((hq p).const_mul τ)).const_mul (σ' l)).const_add (φ l)
    rw [show deriv (fun p => φ l + σ' l * η p) p = _ from hd.deriv]
    have hw := he.pos
    have hσ0 : σ' l ≠ 0 := by rcases hσ' l with h | h <;> simp [h]
    have hτ0 : τ ≠ 0 := by rcases hτ with h | h <;> simp [h]
    positivity
  · rw [hb', ← mul_assoc, hσ2, one_mul]
    exact hφ l _ (hηw p)
  · obtain ⟨q, hq'⟩ := h
    rw [hb'] at hq'
    obtain ⟨φ₀, hφ₀⟩ := (hmem () _ _ (hηw q.2)).1 ⟨t, hq'.symm⟩
    have hz : Int.fract (σ * q.1) ∈ Z := by
      refine ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, φ₀, hφ₀.trans ?_⟩,
        Int.fract_nonneg _, Int.fract_lt_one _⟩
      rw [Int.fract, ← mul_one (⌊σ * q.1⌋ : ℝ)]
      exact (α.periodic.sub_int_mul_eq _).symm
    obtain ⟨l, hl⟩ : ∃ l, ι l = ⟨_, hz⟩ := (Fintype.equivFin Z).symm.surjective _
    have h1 := hφ l _ (hηw q.2)
    rw [hl, show (Int.fract (σ * q.1), η q.2) = ((σ * q.1) + ((-⌊σ * q.1⌋ : ℤ) : ℝ), η q.2) by
      simp [Int.fract, sub_eq_add_neg], he.apply_add_int, hq'] at h1
    obtain ⟨n, hn⟩ := a.core.injective_mod _ _ h1
    exact ⟨l, q.2, n, hn⟩
  · have hk : (ι l' : ℝ) = ι l + σ * m := by
      have := congrArg (σ * ·) h
      simpa [mul_add, ← mul_assoc, hσ2] using this
    obtain ⟨k, hk'⟩ : ∃ k : ℤ, σ * (m : ℝ) = k := by
      rcases hσ with rfl | rfl
      · exact ⟨m, one_mul _⟩
      · exact ⟨-m, by push_cast; ring⟩
    rw [hk'] at hk
    have h0 := (ι l).2.2
    have h1 := (ι l').2.2
    have : k = 0 := by
      have c1 : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩
      have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast c1.1, by exact_mod_cast c1.2⟩
      omega
    rw [this, Int.cast_zero, add_zero] at hk
    exact (Fintype.equivFin Z).symm.injective (Subtype.ext hk.symm)

end LayerCollar

end Canon
