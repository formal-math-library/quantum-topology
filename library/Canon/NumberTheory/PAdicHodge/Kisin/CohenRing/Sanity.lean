import Canon.NumberTheory.PAdicHodge.Kisin.CohenRing

noncomputable section

open CategoryTheory

universe u

variable {p : ℕ}

namespace CompatiblePowRoots

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] {π : K}

/-- For `π = 0` every root `πₙ` is `0`. -/
theorem root_eq_zero [Fact p.Prime] (πs : CompatiblePowRoots p (0 : K) Kbar) (n : ℕ) :
    πs.root n = 0 := by
  induction n with
  | zero => rw [πs.root_zero, map_zero]
  | succ n ih =>
    exact (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).1 (by rw [πs.root_succ_pow, ih])

/-- Every root `πₙ` lies in `K_∞`.
Catalogue: nt-def-k-and-gk-attached-to-a-compatible-system-of-p-power-roots-of. -/
theorem root_mem_field (πs : CompatiblePowRoots p π Kbar) (n : ℕ) : πs.root n ∈ πs.field :=
  IntermediateField.subset_adjoin K _ ⟨n, rfl⟩

/-- `g ∈ G_{K_∞}` iff `g` fixes every `πₙ`.
Catalogue: nt-def-k-and-gk-attached-to-a-compatible-system-of-p-power-roots-of. -/
theorem mem_galoisGroup_iff (πs : CompatiblePowRoots p π Kbar) (g : Gal(Kbar/K)) :
    g ∈ πs.galoisGroup ↔ ∀ n, g (πs.root n) = πs.root n := by
  refine ⟨fun h n => h ⟨_, πs.root_mem_field n⟩, fun h => ?_⟩
  refine (IntermediateField.le_iff_le _ _).1 ?_ (Subgroup.mem_zpowers g)
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨n, rfl⟩
  exact (IntermediateField.mem_fixedField_iff _ _).2 fun f hf =>
    MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 (h n)) hf)

/-- For `π = 0`, `K_∞ = K` and `G_{K_∞} = G_K`.
Catalogue: nt-def-k-and-gk-attached-to-a-compatible-system-of-p-power-roots-of. -/
theorem field_eq_bot_of_zero [Fact p.Prime] (πs : CompatiblePowRoots p (0 : K) Kbar) :
    πs.field = ⊥ ∧ πs.galoisGroup = ⊤ := by
  refine ⟨eq_bot_iff.2 (IntermediateField.adjoin_le_iff.2 ?_), eq_top_iff.2 fun g _ =>
    (πs.mem_galoisGroup_iff g).2 fun n => by rw [πs.root_eq_zero n, map_zero]⟩
  rintro _ ⟨n, rfl⟩
  rw [πs.root_eq_zero n]
  exact zero_mem _

variable [Fact p.Prime] (O : Subring Kbar) [Fact (¬IsUnit (p : O))]

/-- The `n`-th coordinate of `π̃` is `πₙ mod p` (so `π̃₀ = π mod p`, no index shift).
Catalogue: nt-con-the-element-r-attached-to-the-chosen-uniformizer-tower. -/
theorem coeff_tilt (πs : CompatiblePowRoots p π Kbar) (hO : ∀ n, πs.root n ∈ O) (n : ℕ) :
    PreTilt.coeff n (πs.tilt O hO) = Ideal.Quotient.mk _ ⟨πs.root n, hO n⟩ := rfl

/-- For `π = 0`, `π̃ = 0` in `R`.
Catalogue: nt-con-the-element-r-attached-to-the-chosen-uniformizer-tower. -/
theorem tilt_eq_zero (πs : CompatiblePowRoots p (0 : K) Kbar) (hO : ∀ n, πs.root n ∈ O) :
    πs.tilt O hO = 0 := by
  refine Perfection.ext fun n => ?_
  change Ideal.Quotient.mk _ ⟨πs.root n, hO n⟩ = Perfection.coeff (ModP O p) p n 0
  rw [map_zero, show (⟨πs.root n, hO n⟩ : O) = 0 from Subtype.ext (πs.root_eq_zero n), map_zero]

/-- If `π ∉ pO` then `π̃ ≠ 0` in `R`.
Catalogue: nt-con-the-element-r-attached-to-the-chosen-uniformizer-tower. -/
theorem tilt_ne_zero (πs : CompatiblePowRoots p π Kbar) (hO : ∀ n, πs.root n ∈ O)
    (hπ : (⟨πs.root 0, hO 0⟩ : O) ∉ Ideal.span {(p : O)}) : πs.tilt O hO ≠ 0 := by
  intro h0
  refine hπ (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  have h1 := congrArg (PreTilt.coeff 0) h0
  rwa [map_zero] at h1

end CompatiblePowRoots

section Rep

variable (p) [Fact p.Prime] (Γ : Type*) [Group Γ] [TopologicalSpace Γ]

/-- The trivial representation of `Γ` on `ℤ_p`. -/
abbrev trivZp : FDRep ℤ_[p] Γ := FDRep.of (Representation.trivial ℤ_[p] Γ ℤ_[p])

/-- The trivial representation on `ℤ_p` is continuous. -/
theorem trivZp_isContinuousLinear : Representation.IsContinuousLinear (trivZp p Γ).ρ := by
  unfold Representation.IsContinuousLinear Representation.IsJointlyContinuous
  exact @continuous_snd Γ _ _ (moduleTopology ℤ_[p] _)

/-- The trivial representation `ℤ_p` (infinite, free) is an object of `Rep_{ℤ_p}(Γ)`.
Catalogue: nt-def-the-categories-rep-tor-rep-zp-and-rep-free-zp-for-a-profinit. -/
theorem exists_padicIntFGRep_trivZp : ∃ X : PadicIntFGRep p Γ, X.obj = trivZp p Γ :=
  ⟨⟨_, trivZp_isContinuousLinear p Γ⟩, rfl⟩

/-- The trivial representation `ℤ_p` is not an object of `Rep^tor(Γ)` (`ℤ_p` is infinite).
Catalogue: nt-def-the-categories-rep-tor-rep-zp-and-rep-free-zp-for-a-profinit. -/
theorem not_exists_padicIntTorsionRep_trivZp :
    ¬ ∃ X : PadicIntTorsionRep p Γ, X.obj = trivZp p Γ := by
  rintro ⟨X, hX⟩
  have h := X.property.1
  rw [hX] at h
  have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  exact (not_finite_iff_infinite.2 inferInstance : ¬ Finite ℤ_[p]) h

/-- The zero representation is an object of `Rep^tor(Γ)`.
Catalogue: nt-def-the-categories-rep-tor-rep-zp-and-rep-free-zp-for-a-profinit. -/
theorem exists_padicIntTorsionRep_zero :
    ∃ X : PadicIntTorsionRep p Γ, X.obj = FDRep.of (Representation.trivial ℤ_[p] Γ PUnit) := by
  refine ⟨⟨FDRep.of (Representation.trivial ℤ_[p] Γ PUnit), ?_, ?_⟩, rfl⟩
  · change Finite PUnit
    infer_instance
  · unfold Representation.IsContinuousLinear Representation.IsJointlyContinuous
    exact @continuous_of_const _ _ (_) (_) _ fun _ _ => Subsingleton.elim _ _

/-- `Rep^free_{ℤ_p}(Γ)` and `Rep^tor(Γ)` sit inside `Rep_{ℤ_p}(Γ)`.
Catalogue: nt-def-the-categories-rep-tor-rep-zp-and-rep-free-zp-for-a-profinit. -/
theorem free_and_torsion_le_padicIntFGRep :
    (∀ X : PadicIntRep p Γ, ∃ Y : PadicIntFGRep p Γ, Y.obj = X.obj) ∧
      ∀ X : PadicIntTorsionRep p Γ, ∃ Y : PadicIntFGRep p Γ, Y.obj = X.obj :=
  ⟨fun X => ⟨⟨X.obj, X.property.2⟩, rfl⟩, fun X => ⟨⟨X.obj, X.property.2⟩, rfl⟩⟩

end Rep

/-- The map of adic completions sends the image of `a` to the image of `f a`. -/
theorem AdicCompletion.mapRingHomOfLE_of {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A)
    (J : Ideal B) (f : A →+* B) (hf : I.map f ≤ J) (a : A) :
    AdicCompletion.mapRingHomOfLE I J f hf (AdicCompletion.of I A a) =
      AdicCompletion.of J B (f a) :=
  AdicCompletion.ext_evalₐ fun n => by
    have h (n : ℕ) : I ^ n ≤ (J ^ n).comap f :=
      Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n)
    refine (AdicCompletion.evalₐ_liftRingHom J
      (fun n => (Ideal.quotientMap (J ^ n) f (h n)).comp (AdicCompletion.evalₐ I n).toRingHom)
      (fun {m n} hmn => ?_) n (AdicCompletion.of I A a)).trans ?_
    · ext x
      obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective I A x
      have hy : y.1 n - y.1 m ∈ I ^ m := by simpa using SModEq.sub_mem.1 (y.2 hmn).symm
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
      exact Ideal.Quotient.eq.2 (by rw [← map_sub]; exact h m hy)
    · simp

namespace BreuilKisinRing

section ToWitt

variable [Fact p.Prime] (k : Type u) [CommRing k] {R : Type*} [CommRing R] (ι : k →+* R)

/-- For `x = 0` the map `𝔖 → W(R)` is `f ↦ W(ι)(f(0))`: the convergence law pins it.
Catalogue: nt-con-the-map-s-w-r-sending-u-to-and-its-extension-to-s-1-u. -/
theorem ToWittTilt.toRingHom_of_zero (j : ToWittTilt p k ι 0) (f : BreuilKisinRing p k) :
    j.toRingHom f = WittVector.map ι (PowerSeries.constantCoeff f) := by
  have h := j.sub_trunc_mem f 1
  rw [WittVector.teichmuller_zero, pow_one, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot,
    sub_eq_zero] at h
  have ht : ((PowerSeries.trunc 1 f : Polynomial (WittVector p k)) : BreuilKisinRing p k) =
      PowerSeries.C (PowerSeries.constantCoeff f) := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_C]
    rcases n with _ | n <;> simp
  rw [h, ht, j.map_C]

/-- For `x = 0` the laws are consistent: `f ↦ W(ι)(f(0))` is such a map.
Catalogue: nt-con-the-map-s-w-r-sending-u-to-and-its-extension-to-s-1-u. -/
theorem nonempty_toWittTilt_zero : Nonempty (ToWittTilt p k ι 0) :=
  ⟨{ toRingHom := (WittVector.map ι).comp PowerSeries.constantCoeff
     map_C := fun a => by simp
     map_X := by simp [WittVector.teichmuller_zero]
     sub_trunc_mem := fun f N => by
       rcases N with _ | N
       · simp
       · have : PowerSeries.constantCoeff (PowerSeries.trunc (N + 1) f : BreuilKisinRing p k) =
             PowerSeries.constantCoeff f := by
           rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
             ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
             PowerSeries.coeff_trunc, if_pos (Nat.succ_pos N)]
         simp [this] }⟩

variable {k ι} {F : Type*} [CommRing F] [Algebra R F] {x : R}

/-- The extension `𝔖[1/u] → W(F)` restricts on `𝔖` to `𝔖 → W(R) → W(F)`.
Catalogue: nt-con-the-map-s-w-r-sending-u-to-and-its-extension-to-s-1-u. -/
theorem ToWittTilt.away_algebraMap (j : ToWittTilt p k ι x) (hx : IsUnit (algebraMap R F x))
    (f : BreuilKisinRing p k) :
    j.away hx (algebraMap _ (Localization.Away (PowerSeries.X : BreuilKisinRing p k)) f) =
      WittVector.map (algebraMap R F) (j.toRingHom f) := by
  rw [ToWittTilt.away, IsLocalization.Away.lift_eq, RingHom.comp_apply]

end ToWitt

variable [Fact p.Prime] (k : Type u) [CommRing k]

/-- `φ` on `𝔖[1/u]` sends `u` to `u^p`.
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
theorem awayFrobenius_X :
    awayFrobenius p k (algebraMap _ _ (PowerSeries.X : BreuilKisinRing p k)) =
      algebraMap (BreuilKisinRing p k) (Localization.Away (PowerSeries.X : BreuilKisinRing p k))
        PowerSeries.X ^ p := by
  rw [awayFrobenius, IsLocalization.Away.lift_eq, RingHom.comp_apply, ← map_pow]
  congr 1
  simp [BreuilKisinRing.frobenius, PowerSeries.map_X, PowerSeries.expand_X]

/-- `φ_{O_E}` extends `φ` on `𝔖[1/u]` (so `φ_{O_E}(u) = u^p`).
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
theorem CohenRing.frobenius_of (a : Localization.Away (PowerSeries.X : BreuilKisinRing p k)) :
    CohenRing.frobenius p k (AdicCompletion.of _ _ a) =
      AdicCompletion.of _ _ (awayFrobenius p k a) :=
  AdicCompletion.mapRingHomOfLE_of _ _ _ _ a

/-- The residue map sends `u` to `u ∈ k((u))` and `w ∈ W(k)` to `w mod p`.
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
theorem CohenRing.residue_of (k : Type u) [Field k] [CharP k p] (w : WittVector p k) :
    CohenRing.residue p k (AdicCompletion.of _ _
      (algebraMap _ _ (PowerSeries.X : BreuilKisinRing p k))) = HahnSeries.single 1 1 ∧
    CohenRing.residue p k (AdicCompletion.of _ _
      (algebraMap _ _ (PowerSeries.C w : BreuilKisinRing p k))) =
        HahnSeries.C (WittVector.constantCoeff w) := by
  have key : ∀ f : BreuilKisinRing p k, CohenRing.residue p k (AdicCompletion.of _ _
      (algebraMap _ _ f)) =
        HahnSeries.ofPowerSeries ℤ k (PowerSeries.map WittVector.constantCoeff f) :=
    fun f => by
      simp only [CohenRing.residue, RingHom.comp_apply]
      erw [Ideal.Quotient.lift_mk, IsLocalization.Away.lift_eq]
      rfl
  rw [key, key]
  exact ⟨by simp [PowerSeries.map_X, HahnSeries.ofPowerSeries_X],
    by simp [PowerSeries.map_C, HahnSeries.ofPowerSeries_C]⟩

/-- `O_E` is not the zero ring for a field `k` of characteristic `p` (`p` is not a unit in
`𝔖[1/u]`), and it is the zero ring when `k` is.
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
theorem CohenRing.nontrivial_and_subsingleton (k : Type u) [Field k] [CharP k p]
    (k₀ : Type u) [CommRing k₀] [Subsingleton k₀] :
    Nontrivial (CohenRing p k) ∧ Subsingleton (CohenRing p k₀) := by
  refine ⟨(CohenRing.residue p k).domain_nontrivial, subsingleton_of_zero_eq_one ?_⟩
  have h : (0 : WittVector p k₀) = 1 := by
    rw [← WittVector.teichmuller_zero, ← map_one (WittVector.teichmuller p),
      Subsingleton.elim (0 : k₀) 1]
  rw [← map_zero (algebraMap (WittVector p k₀) (CohenRing p k₀)), h, map_one]

/-- `j : O_E → W(F)` extends the map `𝔖[1/u] → W(F)` of (11.1.2).
Catalogue: nt-def-the-complete-discrete-valuation-ring-oe. -/
theorem ToWittTilt.cohenRingMap_of {R F : Type*} [CommRing R] [Field F] [CharP F p]
    [PerfectRing F p] [Algebra R F] {ι : k →+* R} {x : R} (j : ToWittTilt p k ι x)
    (hx : IsUnit (algebraMap R F x)) (a : Localization.Away (PowerSeries.X : BreuilKisinRing p k)) :
    j.cohenRingMap hx (AdicCompletion.of _ _ a) = j.away hx a := by
  rw [ToWittTilt.cohenRingMap, RingHom.comp_apply, AdicCompletion.mapRingHomOfLE_of]
  exact AdicCompletion.ofAlgEquiv_symm_of (I := _) _

end BreuilKisinRing

namespace UnramifiedCohenLifts

variable {O E Es L : Type*} [CommRing O] [Field E] [Field Es] [Field L] [Algebra O E]
  [Algebra E Es] [Algebra O L] (U : UnramifiedCohenLifts p O E Es L)

/-- Each Cohen lift `O_F` (`F/E` finite separable) lies in `O_E^un`.
Catalogue: nt-def-the-maximal-unramified-extension-oeun-of-oe-and-the-fields-e. -/
theorem ring_le_intMaxUnramified (F : IntermediateField E Es) [FiniteDimensional E F]
    [Algebra.IsSeparable E F] : U.ring F ≤ U.intMaxUnramified :=
  le_iSup_of_le F (le_iSup_of_le ‹_› (le_iSup_of_le ‹_› le_rfl))

/-- `O_E^un` lies inside the lift `O_{E^sep}` of the whole of `E^sep` (it is not all of `L`).
Catalogue: nt-def-the-maximal-unramified-extension-oeun-of-oe-and-the-fields-e. -/
theorem intMaxUnramified_le_ring_top : U.intMaxUnramified ≤ U.ring ⊤ :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => U.monotone le_top

/-- If `E` has no finite separable extension in `Es` but itself, `O_E^un = O_E` (the lift of `⊥`).
Catalogue: nt-def-the-maximal-unramified-extension-oeun-of-oe-and-the-fields-e. -/
theorem intMaxUnramified_eq_ring_bot (h : ∀ F : IntermediateField E Es, FiniteDimensional E F →
    Algebra.IsSeparable E F → F = ⊥) : U.intMaxUnramified = U.ring ⊥ :=
  le_antisymm (iSup_le fun F => iSup_le fun hF => iSup_le fun hs => (h F hF hs).symm ▸ le_rfl)
    (U.ring_le_intMaxUnramified ⊥)

variable [Fact p.Prime] {F : Type*} [CommRing F] [Algebra (WittVector p F) L]
  {j : O →+* WittVector p F}
  {ιs : Es →+* F}

/-- `ĵ` is injective.
Catalogue: nt-con-the-lift-oeun-w-frac-r-of-j. -/
theorem WittEmbedding.injective (ĵ : U.WittEmbedding j ιs) : Function.Injective ĵ.toRingHom :=
  fun y y' h => Subtype.ext (by rw [← ĵ.algebraMap_toRingHom y, ← ĵ.algebraMap_toRingHom y', h])

/-- `ĵ` is unique when `W(F) → L` is injective.
Catalogue: nt-con-the-lift-oeun-w-frac-r-of-j. -/
theorem WittEmbedding.toRingHom_eq (ĵ ĵ' : U.WittEmbedding j ιs)
    (hinj : Function.Injective (algebraMap (WittVector p F) L)) : ĵ.toRingHom = ĵ'.toRingHom :=
  RingHom.ext fun y => hinj (by rw [ĵ.algebraMap_toRingHom, ĵ'.algebraMap_toRingHom])

/-- `j` reduces to `ι_s` on `O_E`: `(j a)₀ = ι_s(a mod p)` (laws (ii) and (iii) at `F' = ⊥`).
Catalogue: nt-con-the-lift-oeun-w-frac-r-of-j. -/
theorem WittEmbedding.constantCoeff_map (ĵ : U.WittEmbedding j ιs) (a : O) :
    WittVector.constantCoeff (j a) = ιs (algebraMap E Es (algebraMap O E a)) := by
  have hy : ((algebraMap O U.intMaxUnramified a : U.intMaxUnramified) : L) ∈ U.ring ⊥ :=
    (U.ring ⊥).algebraMap_mem a
  rw [← ĵ.toRingHom_algebraMap, ĵ.constantCoeff_toRingHom ⊥ _ hy, ← U.reduction_algebraMap ⊥ a]
  rfl

end UnramifiedCohenLifts

section PhiModules

variable (R : Type u) [CommRing R] (σ : R →+* R)

/-- The unit étale φ-module `(R, σ)`. -/
abbrev unitEtale : EtalePhiModuleCat.{u, u} R σ where
  carrier := R
  phi := σ.toSemilinearMap
  isEtale := fun N _ _ g => ⟨LinearMap.toSpanSingleton R N (g 1), LinearMap.ext fun r => by
      simp only [LinearMap.comp_apply, RingHom.toSemilinearMap_apply,
        LinearMap.toSpanSingleton_apply]
      conv_rhs => rw [← mul_one r, ← smul_eq_mul, LinearMap.map_smulₛₗ]
      rfl,
    fun f hf => LinearMap.ext_ring (by
      have := LinearMap.congr_fun hf 1
      simpa using this)⟩

/-- The unit φ-module `(R, σ)` is an object of `Mod^φ` (free).
Catalogue: nt-def-mod-oe-and-mod-tor-oe. -/
theorem exists_free_unitEtale :
    ∃ X : FreeEtalePhiModuleCat.{u, u} R σ, X.obj = unitEtale R σ :=
  ⟨⟨unitEtale R σ, Module.Free.self R⟩, rfl⟩

/-- The unit φ-module `(R, σ)`, `R ≠ 0`, is not an object of `Mod^{φ,tor}`.
Catalogue: nt-def-mod-oe-and-mod-tor-oe. -/
theorem not_exists_torsion_unitEtale [Nontrivial R] :
    ¬ ∃ X : TorsionEtalePhiModuleCat.{u, u} R σ, X.obj = unitEtale R σ := by
  rintro ⟨X, hX⟩
  have h := X.property
  rw [hX] at h
  obtain ⟨a, ha⟩ := @h (1 : R)
  have ha' : (a : R) * 1 = 0 := ha
  rw [mul_one] at ha'
  exact nonZeroDivisors.coe_ne_zero a ha'

/-- The zero étale φ-module over `(R, σ)`. -/
abbrev zeroEtale : EtalePhiModuleCat.{u, u} R σ where
  carrier := PUnit
  phi := 0
  isEtale := fun _ _ _ g => ⟨0, LinearMap.ext fun x => by
      obtain rfl : x = 0 := Subsingleton.elim _ _
      rw [map_zero, map_zero],
    fun f _ => LinearMap.ext fun x => by
      obtain rfl : x = 0 := Subsingleton.elim _ _
      rw [map_zero, map_zero]⟩

/-- The zero φ-module is an object of both `Mod^φ` and `Mod^{φ,tor}`.
Catalogue: nt-def-mod-oe-and-mod-tor-oe. -/
theorem exists_free_and_torsion_zeroEtale :
    (∃ X : FreeEtalePhiModuleCat.{u, u} R σ, X.obj = zeroEtale R σ) ∧
      ∃ X : TorsionEtalePhiModuleCat.{u, u} R σ, X.obj = zeroEtale R σ := by
  refine ⟨⟨⟨zeroEtale R σ, ?_⟩, rfl⟩, ⟨⟨zeroEtale R σ, ?_⟩, rfl⟩⟩
  · change Module.Free R PUnit
    infer_instance
  · exact fun _ => ⟨1, Subsingleton.elim _ _⟩

variable {R σ} {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  (hΛ : ∀ c : Λ, σ (algebraMap Λ R c) = algebraMap Λ R c) {B : Type*} [AddCommGroup B]
  [Module R B] [Module Λ B] [IsScalarTower Λ R B] (σB : B →ₛₗ[σ] B)

/-- `V*(R, σ) = Hom_φ(R, B)` is `B^{σ_B = 1}`: `f ∈ V*` iff `σ_B(f(1)) = f(1)`.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
theorem mem_homPhi_unitEtale_iff (f : R →ₗ[R] B) :
    f ∈ (unitEtale R σ).homPhi hΛ σB ↔ σB (f 1) = f 1 := by
  have e : ∀ s : R, f s = s • f 1 := fun s => by rw [← f.map_smul, smul_eq_mul, mul_one]
  constructor
  · intro h
    have h1 := h 1
    change f (σ 1) = σB (f 1) at h1
    rw [map_one] at h1
    exact h1.symm
  · intro h r
    change f (σ r) = σB (f r)
    rw [e (σ r), e r, LinearMap.map_smulₛₗ, h]

variable {G : Type*} [Monoid G] [DistribMulAction G B] [SMulCommClass G R B] [SMulCommClass G Λ B]
  (hG : ∀ (g : G) (b : B), σB (g • b) = g • σB b)

/-- On `V*(R, σ) = B^{σ_B = 1}` (via `f ↦ f(1)`) the action of `G` is the action on `B`: `g` fixes
`f` iff it fixes `f(1)`.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
theorem homPhiRep_unitEtale_eq_iff (g : G) (f : (unitEtale R σ).homPhi hΛ σB) :
    (unitEtale R σ).homPhiRep hΛ σB hG g f = f ↔ g • f.1 1 = f.1 1 := by
  constructor
  · intro h
    exact congrArg (fun f : (unitEtale R σ).homPhi hΛ σB => f.1 1) h
  · intro h
    refine Subtype.ext (LinearMap.ext fun r => ?_)
    change g • f.1 r = f.1 r
    rw [← mul_one r, ← smul_eq_mul, f.1.map_smul, smul_comm g r, h]

/-- Multiplication by a `σ`-fixed `a` is an endomorphism of the unit φ-module. -/
def unitEtaleMul (a : R) (ha : σ a = a) : unitEtale R σ ⟶ unitEtale R σ :=
  ⟨LinearMap.mulRight R a, LinearMap.ext fun x => by
    change σ x * a = σ (x * a)
    rw [map_mul, ha]⟩

/-- `V*` of multiplication by `a` on `(R, σ)` is multiplication by `a` on `B^{σ_B = 1}`.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
theorem homPhiFunctor_map_unitEtaleMul (a : R) (ha : σ a = a)
    (f : (unitEtale R σ).homPhi hΛ σB) :
    (((EtalePhiModuleCat.homPhiFunctor hΛ σB hG).map (unitEtaleMul a ha).op).hom f).1 1 =
      a • f.1 1 := by
  change f.1 (1 * a) = a • f.1 1
  rw [one_mul, ← f.1.map_smul, smul_eq_mul, mul_one]

/-- `D*` of the trivial representation `Λ` is `B^G`: `f ∈ D*` iff `f(1)` is `G`-invariant.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
theorem mem_homInv_trivial_iff (f : Λ →ₗ[Λ] B) :
    f ∈ (Representation.trivial Λ G Λ).homInv (R := R) (B := B) ↔ ∀ g : G, g • f 1 = f 1 := by
  constructor
  · intro h g
    have h1 := h g 1
    rw [Representation.trivial_apply] at h1
    exact h1.symm
  · intro h g v
    rw [Representation.trivial_apply, ← mul_one v, ← smul_eq_mul, f.map_smul, smul_comm g v, h]

omit [SMulCommClass G Λ B] in
/-- On `D*(Λ) = B^G` (via `f ↦ f(1)`) the Frobenius is `σ_B`: `φ` fixes `f` iff `σ_B` fixes `f(1)`.
Catalogue: nt-con-the-contravariant-functors-v-oe-and-d-oe. -/
theorem homInvFrobenius_trivial_eq_iff
    (f : (Representation.trivial Λ G Λ).homInv (R := R) (B := B)) :
    (Representation.trivial Λ G Λ).homInvFrobenius hΛ σB hG f = f ↔ σB (f.1 1) = f.1 1 := by
  constructor
  · intro h
    exact congrArg (fun f : (Representation.trivial Λ G Λ).homInv (R := R) (B := B) => f.1 1) h
  · intro h
    refine Subtype.ext (LinearMap.ext fun c => ?_)
    change σB (f.1 c) = f.1 c
    rw [← mul_one c, ← smul_eq_mul, f.1.map_smul, ← algebraMap_smul R c (f.1 1),
      LinearMap.map_smulₛₗ, hΛ, h]

end PhiModules

