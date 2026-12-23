/-
Lifted circles and least lifting powers of simple elements.
-/
import Canon.Surface.SimpleLoopHomology
import Canon.Surface.SimpleElement
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Skein.LoopClass

/-!
# Simple loop homology and powers of simple elements

For a covering `p : E → S` with path-connected Hausdorff total space, the lifts of an essential
embedded circle correspond to the least powers `g ^ n` of the simple elements `g` which lift to
loops of `E`.  So the simple loop homology is the Hurewicz image of the subgroup that these
lifted powers generate.

## Main result

* `Surface.simpleLoopHomology_eq_closure_least_powers`
-/

open Topology FundamentalGroup

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] {E : Type} [TopologicalSpace E]

/-- The homology class of a closed curve is the Hurewicz image of its class. -/
theorem loopClass_eq_hurewicz (γ : C(Circle, E)) :
    loopClass ℤ γ = Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) (γ 1)
      (Additive.ofMul (circleClass γ)) := by
  have hsimp : loopSimplex γ = Hurewicz.pathSimplex (circleLoop γ) := by
    rw [Hurewicz.pathSimplex, Hurewicz.mapSimplex, loopSimplex]
    refine congrArg
      ((TopCat.of E).toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1))).symm ?_
    ext z
    simp [loopPath]
    rfl
  have hi : Function.Injective
      ((Hurewicz.chains E (ModuleCat.of ℤ ℤ)).homologyι 1).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have h2 := Hurewicz.homologyι_loopClass_mk (X := E) (A₀ := ModuleCat.of ℤ ℤ)
    (LinearEquiv.refl ℤ ℤ) (circleLoop γ)
  apply hi
  rw [homologyι_loopClass, hsimp]
  exact h2.symm

/-- The map induced with respect to the trivial identification of base points. -/
theorem mapOfEq_refl (p : C(E, S)) (a : E) :
    mapOfEq p (rfl : p a = p a) = FundamentalGroup.map p a := by
  ext z
  rw [mapOfEq_apply]
  induction z using Path.Homotopic.Quotient.ind with | mk α => rfl

/-- The loop of `k` turns of the circle. -/
def turns (k : ℕ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * (k * (t : ℝ)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    rw [Circle.exp_eq_one]
    exact ⟨k, by simp; ring⟩

/-- The loop of `k` turns is the `k`th power of a class of winding number one. -/
theorem fromPath_turns_eq_pow {u : FundamentalGroup Circle 1}
    (hu : Circle.fundamentalGroupEquiv 1 u = Multiplicative.ofAdd 1) (k : ℕ) :
    fromPath (Path.Homotopic.Quotient.mk (turns k)) = u ^ k := by
  refine (Circle.fundamentalGroupEquiv 1).injective ?_
  rw [map_pow, hu, ← ofAdd_nsmul]
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (turns k)
    ⟨fun t => 2 * Real.pi * (k * (t : ℝ)), by fun_prop⟩ (fun t => rfl) _).2 ?_
  simp
  ring

/-- The `k`th power of the class of a closed curve is the loop of `k` turns. -/
theorem circleClass_pow_eq (γ : C(Circle, S)) (w : Path (γ 1) (γ 1)) (k : ℕ)
    (hw : ∀ t, w t = γ (Circle.exp (2 * Real.pi * (k * (t : ℝ))))) :
    circleClass γ ^ k = fromPath (Path.Homotopic.Quotient.mk w) := by
  obtain ⟨u, hu, hu'⟩ : ∃ u : FundamentalGroup Circle 1,
      Circle.fundamentalGroupEquiv 1 u = Multiplicative.ofAdd 1 ∧
        FundamentalGroup.map γ 1 u = circleClass γ :=
    ⟨circleClass (ContinuousMap.id Circle), Circle.fundamentalGroupEquiv_circleClass_id, rfl⟩
  rw [← hu', ← map_pow, ← fromPath_turns_eq_pow hu]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hw t).symm))

/-- A loop of `E` over `k` turns of a closed curve has the `k`th power of its class as image. -/
theorem mapOfEq_fromPath_eq_pow {p : C(E, S)} {a : E} (γ : C(Circle, S)) (hy : p a = γ 1)
    (P : Path a a) (k : ℕ)
    (hP : ∀ t, p (P t) = γ (Circle.exp (2 * Real.pi * (k * (t : ℝ))))) :
    mapOfEq p hy (fromPath (Path.Homotopic.Quotient.mk P)) = circleClass γ ^ k := by
  rw [circleClass_pow_eq γ ((P.map p.continuous).cast hy.symm hy.symm) k hP, mapOfEq_apply]
  rfl

/-- Transporting along a path of `E` an element over a power gives one over a power of an element
representing the same free loops. -/
theorem exists_representsLoop_map_eq_pow {p : C(E, S)} {a e : E} (τ : Path e a) {y : S}
    (hy : p a = y) (w : FundamentalGroup S y) {z : FundamentalGroup E a} {m : ℕ}
    (h : mapOfEq p hy z = w ^ m) :
    ∃ g : FundamentalGroup S (p e), (∀ γ, RepresentsLoop w γ → RepresentsLoop g γ) ∧
      FundamentalGroup.map p e ((fundamentalGroupMulEquivOfPath τ).symm z) = g ^ m := by
  subst hy
  rw [mapOfEq_refl] at h
  refine ⟨(fundamentalGroupMulEquivOfPath (τ.map p.continuous)).symm w, fun γ hγ => ?_, ?_⟩
  · rwa [← representsLoop_mulEquivOfPath_iff (τ.map p.continuous), MulEquiv.apply_symm_apply]
  · refine (fundamentalGroupMulEquivOfPath (τ.map p.continuous)).injective ?_
    rw [← map_fundamentalGroupMulEquivOfPath, MulEquiv.apply_symm_apply, h, map_pow,
      MulEquiv.apply_symm_apply]

/-- Lifting a path gives a change of base point compatible with the covering. -/
theorem exists_lift_mulEquivOfPath {p : C(E, S)} (hp : IsCoveringMap p) {e : E} {y : S}
    (σ : Path (p e) y) :
    ∃ (e₁ : E) (hy : p e₁ = y) (τ : Path e e₁), ∀ h,
      mapOfEq p hy (fundamentalGroupMulEquivOfPath τ h) =
        fundamentalGroupMulEquivOfPath σ (FundamentalGroup.map p e h) := by
  obtain ⟨Γ, hΓ, hΓ0⟩ := hp.exists_path_lifts σ.toContinuousMap e σ.source
  have hy : p (Γ 1) = y := (congrFun hΓ 1).trans σ.target
  refine ⟨Γ 1, hy, ⟨Γ, hΓ0, rfl⟩, fun h => ?_⟩
  subst hy
  rw [mapOfEq_refl, map_fundamentalGroupMulEquivOfPath]
  congr 2
  exact Path.ext hΓ

/-- The map induced by a covering on loops at a point over `y` is injective. -/
theorem mapOfEq_injective {p : C(E, S)} (hp : IsCoveringMap p) {a : E} {y : S} (hy : p a = y) :
    Function.Injective (mapOfEq p hy) := by
  subst hy
  rw [mapOfEq_refl]
  exact hp.injective_path_homotopic_map a a

/-- A lift of the turns of an embedded circle that closes after `n` turns, and not earlier, is an
embedded circle winding `n` times around it. -/
theorem exists_isLiftedCircle_of_lift [T2Space E] {p : C(E, S)} (hp : IsCoveringMap p)
    {γ : C(Circle, S)} (hγ : IsEmbedding γ) {L : C(ℝ, E)}
    (hL : ∀ t, p (L t) = γ (Circle.exp (2 * Real.pi * t))) {n : ℕ} (hn : 0 < n)
    (hLn : L n = L 0) (hmin : ∀ k : ℕ, 0 < k → k < n → L k ≠ L 0) :
    ∃ ℓ : C(Circle, E), IsLiftedCircle p γ ℓ ∧
      ∀ θ, ℓ (Circle.exp θ) = L (θ * n / (2 * Real.pi)) := by
  have hshift : ∀ (k : ℤ) (s : ℝ), L (s + k) = L s → ∀ t, L (t + k) = L t := by
    intro k s hs t
    refine congrFun (hp.eq_of_comp_eq (g₁ := fun t => L (t + k)) (g₂ := L) (by fun_prop)
      L.continuous (funext fun s => ?_) s hs) t
    show p (L (s + k)) = p (L s)
    rw [hL, hL]
    refine congrArg γ (Circle.exp_eq_exp.2 ⟨k, by ring⟩)
  have hper : Function.Periodic L (n : ℝ) := by
    simpa [Function.Periodic] using hshift n 0 (by simpa using hLn)
  have hkey : ∀ k : ℤ, L k = L 0 → (n : ℤ) ∣ k := by
    intro k hk
    have hr := hper.int_mul (k / n) ((k % n : ℤ) : ℝ)
    have hk' : ((k % n : ℤ) : ℝ) + ((k / n : ℤ) : ℝ) * n = (k : ℝ) := by
      exact_mod_cast Int.emod_add_ediv_mul k n
    rw [hk', hk] at hr
    obtain ⟨r, hrk⟩ := Int.eq_ofNat_of_zero_le
      (Int.emod_nonneg k (Int.natCast_ne_zero.2 hn.ne'))
    have hrn : r < n := by
      have := Int.emod_lt_of_pos k (show (0 : ℤ) < n by omega)
      omega
    rw [hrk, Int.cast_natCast] at hr
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · exact Int.dvd_of_emod_eq_zero (by simpa using hrk)
    · exact absurd hr.symm (hmin r h0 hrn)
  have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isAddQuotientCoveringMap_exp.toIsQuotientMap
  let G : C(ℝ, E) := ⟨fun θ => L (θ * n / (2 * Real.pi)), by fun_prop⟩
  have hfac : Function.FactorsThrough G (⟨Circle.exp, by fun_prop⟩ : C(ℝ, Circle)) := by
    intro a b hab
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 hab
    show L (a * n / (2 * Real.pi)) = L (b * n / (2 * Real.pi))
    rw [show a * n / (2 * Real.pi) = b * n / (2 * Real.pi) + j * n by
      rw [hj]; field_simp]
    exact hper.int_mul j _
  let ℓ : C(Circle, E) := IsQuotientMap.lift (f := ⟨Circle.exp, by fun_prop⟩) hq G hfac
  have hℓ : ∀ θ, ℓ (Circle.exp θ) = L (θ * n / (2 * Real.pi)) := fun θ =>
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨Circle.exp, by fun_prop⟩) hq G hfac) θ
  refine ⟨ℓ, ⟨(ℓ.continuous.isClosedEmbedding ?_).isEmbedding, n, hn, fun z => ?_⟩, hℓ⟩
  · intro z z' h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    obtain ⟨b, rfl⟩ := Circle.exp_surjective z'
    rw [hℓ, hℓ] at h
    have hg := congrArg p h
    rw [hL, hL] at hg
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (hγ.injective hg)
    have hj' : a * n / (2 * Real.pi) = b * n / (2 * Real.pi) + j := by
      field_simp at hj ⊢
      linarith
    obtain ⟨i, rfl⟩ := hkey j (by
      simpa using hshift j (b * n / (2 * Real.pi)) (by rw [← hj']; exact h) 0)
    refine Circle.exp_eq_exp.2 ⟨i, ?_⟩
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    push_cast at hj'
    field_simp at hj'
    linarith
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [hℓ, hL, ← Circle.exp_natCast_mul]
    congr 2
    field_simp

/-- If the `n`th power of a closed curve is the least one whose lift at `e₁` closes, that lift
is an embedded circle winding `n` times around the curve. -/
theorem exists_isLiftedCircle_of_least_power [T2Space E] {p : C(E, S)} (hp : IsCoveringMap p)
    {γ : C(Circle, S)} (hγ : IsEmbedding γ) {e₁ : E} (hy : p e₁ = γ 1) {n : ℕ} (hn : 0 < n)
    (h' : FundamentalGroup E e₁) (hh' : mapOfEq p hy h' = circleClass γ ^ n)
    (hmin : ∀ k, 0 < k → k < n → circleClass γ ^ k ∉ Set.range (mapOfEq p hy)) :
    ∃ ℓ : C(Circle, E), IsLiftedCircle p γ ℓ ∧ loopClass ℤ ℓ =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) e₁
        (Additive.ofMul h') := by
  let f : C(ℝ, S) := ⟨fun t => γ (Circle.exp (2 * Real.pi * t)), by fun_prop⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts f 0 e₁ (by simpa [f] using hy)
  have hL' : ∀ t, p (L t) = γ (Circle.exp (2 * Real.pi * t)) := congrFun hL
  have hclose : ∀ k : ℕ, L k = e₁ ↔ circleClass γ ^ k ∈ Set.range (mapOfEq p hy) := by
    intro k
    constructor
    · intro hk
      exact ⟨_, mapOfEq_fromPath_eq_pow γ hy
        ⟨⟨fun t => L (k * (t : ℝ)), by fun_prop⟩, by simpa using hL0, by simpa using hk⟩ k
        fun t => hL' _⟩
    · rintro ⟨z, hz⟩
      obtain ⟨Z, rfl⟩ := Path.Homotopic.Quotient.mk_surjective z
      let P : Path e₁ (L k) :=
        ⟨⟨fun t => L (k * (t : ℝ)), by fun_prop⟩, by simpa using hL0, by simp⟩
      let w : Path (γ 1) (γ 1) :=
        { toFun := fun t => γ (Circle.exp (2 * Real.pi * (k * (t : ℝ))))
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by
            congr 1
            rw [Circle.exp_eq_one]
            exact ⟨k, by simp; ring⟩ }
      have hw : fromPath (Path.Homotopic.Quotient.mk w) = circleClass γ ^ k :=
        (circleClass_pow_eq γ w k fun t => rfl).symm
      have hhom : (Z.map p.continuous).cast hy.symm hy.symm |>.Homotopic w := by
        refine Quotient.exact (Eq.trans ?_ hw.symm)
        rw [← hz, mapOfEq_apply]
        rfl
      have h1 := hp.liftPath_apply_one_eq_of_homotopicRel hhom e₁ (by simp [hy]) (by simp [hy])
      rw [← (hp.eq_liftPath_iff' (Γ := Z.toContinuousMap) _).2 ⟨rfl, Z.source⟩,
        ← (hp.eq_liftPath_iff' (Γ := P.toContinuousMap) _).2
          ⟨funext fun t => hL' _, P.source⟩] at h1
      exact P.target.symm.trans (h1.symm.trans Z.target)
  obtain ⟨ℓ, hlift, hℓ⟩ := exists_isLiftedCircle_of_lift hp hγ hL' hn
    (((hclose n).2 ⟨h', hh'⟩).trans hL0.symm) fun k h0 hk e =>
      hmin k h0 hk ((hclose k).1 (e.trans hL0))
  refine ⟨ℓ, hlift, ?_⟩
  have h1 : ℓ 1 = e₁ := by
    rw [← Circle.exp_zero, hℓ]
    simpa using hL0
  subst h1
  rw [loopClass_eq_hurewicz]
  refine congrArg (fun u => Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
    (ℓ 1) (Additive.ofMul u)) (mapOfEq_injective hp hy (Eq.trans ?_ hh'.symm))
  refine mapOfEq_fromPath_eq_pow γ hy (circleLoop ℓ) n fun t => ?_
  show p (ℓ (Circle.exp (2 * Real.pi * t))) = _
  rw [hℓ, hL']
  congr 2
  field_simp

/-- The simple loop homology is the Hurewicz image of the subgroup generated by the least powers
of the simple elements that lift to loops. -/
theorem simpleLoopHomology_eq_closure_least_powers [T2Space E] [PathConnectedSpace E]
    {p : C(E, S)} (hp : IsCoveringMap p) (e : E) :
    simpleLoopHomology p = AddSubgroup.closure {x | ∃ (g : FundamentalGroup S (p e)) (n : ℕ)
      (h : FundamentalGroup E e), IsSimpleElement g ∧ 0 < n ∧ FundamentalGroup.map p e h = g ^ n ∧
        (∀ k, 0 < k → k < n → g ^ k ∉ Set.range (FundamentalGroup.map p e)) ∧
        x = Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) e
          (Additive.ofMul h)} := by
  classical
  rw [simpleLoopHomology]
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ((AddSubgroup.closure_le _).2 ?_)
  · rintro _ ⟨γ, ℓ, hγ, hnull, ⟨-, m, hm, hℓ⟩, rfl⟩
    have hy : p (ℓ 1) = γ 1 := by simpa using hℓ 1
    let τ : Path e (ℓ 1) := PathConnectedSpace.somePath e (ℓ 1)
    obtain ⟨g, hg, hgm⟩ := exists_representsLoop_map_eq_pow τ hy (circleClass γ)
      (mapOfEq_fromPath_eq_pow γ hy (circleLoop ℓ) m fun t => by
        show p (ℓ (Circle.exp _)) = _
        rw [hℓ, ← Circle.exp_natCast_mul]
        congr 2
        ring)
    have hrep := hg γ (representsLoop_circleClass γ)
    obtain ⟨l, l', h1, h2, h3⟩ := representsLoop_iff_exists_homotopic.1 hrep
    have hsimple : IsSimpleElement g :=
      ⟨fun h => hnull (hrep.eq_one_iff_nullhomotopic.1 h), l, l', γ, h1, h2, h3, hγ⟩
    have hex : ∃ k, 0 < k ∧ g ^ k ∈ Set.range (FundamentalGroup.map p e) :=
      ⟨m, hm, _, hgm⟩
    obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
    obtain ⟨hn0, h₁, hh₁⟩ := hn ▸ Nat.find_spec hex
    have hmin : ∀ k, 0 < k → k < n → g ^ k ∉ Set.range (FundamentalGroup.map p e) :=
      fun k h0 hk hmem => Nat.find_min hex (hn ▸ hk) ⟨h0, hmem⟩
    have hd : n ∣ m := by
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra h0
      refine hmin (m % n) (Nat.pos_of_ne_zero h0) (Nat.mod_lt _ hn0)
        ⟨((h₁ ^ (m / n))⁻¹) * (fundamentalGroupMulEquivOfPath τ).symm
          (fromPath (Path.Homotopic.Quotient.mk (circleLoop ℓ))), ?_⟩
      rw [map_mul, map_inv, map_pow, hh₁, hgm, ← pow_mul, inv_mul_eq_iff_eq_mul, ← pow_add]
      congr 1
      rw [mul_comm]
      exact (Nat.div_add_mod' m n).symm
    obtain ⟨d, rfl⟩ := hd
    have hpow : (fundamentalGroupMulEquivOfPath τ).symm
        (fromPath (Path.Homotopic.Quotient.mk (circleLoop ℓ))) = h₁ ^ d :=
      hp.injective_path_homotopic_map e e (hgm.trans
        (show FundamentalGroup.map p e (h₁ ^ d) = g ^ (n * d) by
          rw [map_pow, hh₁, pow_mul]).symm)
    rw [SetLike.mem_coe, loopClass_eq_hurewicz, show circleClass ℓ =
      fundamentalGroupMulEquivOfPath τ (h₁ ^ d) by rw [← hpow, MulEquiv.apply_symm_apply]; rfl]
    rw [show Additive.ofMul (fundamentalGroupMulEquivOfPath τ (h₁ ^ d)) =
      Additive.ofMul (fundamentalGroupMulEquivOfPath τ (Additive.ofMul (h₁ ^ d)).toMul) from rfl,
      Hurewicz.loopClass_fundamentalGroupMulEquivOfPath, ofMul_pow, map_nsmul]
    refine nsmul_mem ?_ d
    exact AddSubgroup.subset_closure ⟨g, n, h₁, hsimple, hn0, hh₁, hmin, rfl⟩
  · rintro _ ⟨g, n, h, hs, hn, hgn, hmin, rfl⟩
    obtain ⟨hg1, l, l', γ, hl, hl', hhom, hγ⟩ := hs
    have hrep : RepresentsLoop g γ :=
      representsLoop_iff_exists_homotopic.2 ⟨l, l', hl, hl', hhom⟩
    have hnull : ¬ γ.Nullhomotopic := fun h => hg1 (hrep.eq_one_iff_nullhomotopic.2 h)
    obtain ⟨σ, hσ⟩ := hrep
    obtain ⟨e₁, hy, τ, hτ⟩ := exists_lift_mulEquivOfPath hp σ
    obtain ⟨ℓ, hℓ, hcls⟩ := exists_isLiftedCircle_of_least_power hp hγ hy hn
      (fundamentalGroupMulEquivOfPath τ h)
      (by rw [hτ, hgn, map_pow, hσ]; rfl) fun k h0 hk ⟨z, hz⟩ => hmin k h0 hk
        ⟨(fundamentalGroupMulEquivOfPath τ).symm z,
          (fundamentalGroupMulEquivOfPath σ).injective <| by
          rw [← hτ, MulEquiv.apply_symm_apply, hz, map_pow, hσ]; rfl⟩
    refine AddSubgroup.subset_closure ⟨γ, ℓ, hγ, hnull, hℓ, ?_⟩
    rw [hcls]
    exact (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (A₀ := ModuleCat.of ℤ ℤ)
      (LinearEquiv.refl ℤ ℤ) τ (Additive.ofMul h)).symm

end Surface
