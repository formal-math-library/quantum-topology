import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ClassicalModel
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.QuantumModel
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorBounds
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorRank
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.TraceModel
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.TwistModel
import Canon.Other.Proofs.Lemmas.Algebra.TraceSector.Words

/-!
# The sectors of the classical and of the quantum module

Let the classical and the quantum module be sums of simples of the same highest weights. Both go
into coloured sums with one more colour of a big weight `l` at the first place. There the words in
the letters have the same traces, and the idempotent of a sector is the word in the scalars of the
full twists. So a sector of the quantum module is isomorphic to that of the classical one, the
braidings of neighbours going to the braid operators of the associator at `ℏ`.

## Main results

* `Canon.FiniteType.KZ.exists_sector_equiv`
-/

noncomputable section

open CategoryTheory Module
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FiniteType.KZ

open WeightRepresentation SerreAlgebra QuantumGroup

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {V : Type} [AddCommGroup V]
  [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V] {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {ℏ : ℂ}

set_option maxHeartbeats 400000 in -- one model carries both sectors and their traces
/-- At `v = exp (ℏ / (2 M))` a sector of the quantum module is isomorphic to the sector of the
classical module of the same colours and weight, the braidings of neighbours going to the braid
operators of the associator. -/
theorem exists_sector_equiv [Algebra RegularRing ℂ]
    (hψ : algebraMap RegularRing ℂ regularVar = Complex.exp (ℏ / (2 * D.weightDenominator)))
    (hD : D.IsFiniteType) (hd : Finset.univ.gcd D.d = 1) (ht : IsStandardCasimir D t)
    (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r)
    {W : WeightRepresentation D.weightLattice
      (baseParameter ℂ (regularVar ^ D.weightDenominator))}
    (b : BraidedCategory (WeightRepresentation D.weightLattice
      (baseParameter ℂ (regularVar ^ D.weightDenominator))))
    (hb : ∀ U U', IsRMatrixBraiding (fun μ ν => baseParameter ℂ (regularVar ^ D.weightExponent μ ν))
      (b.braiding U U').hom)
    {ι : Type} [Fintype ι] [DecidableEq ι] (S₁ : Summands (ofLieModule V hD) ι) (S₂ : Summands W ι)
    (hdom : ∀ j, D.weightLattice.IsDominant (S₁.wt j)) (hwt : S₁.wt = S₂.wt)
    (h₁ : (∀ r s, r ≠ s → ∀ x, (S₁.proj r).toLinearMap ((S₁.incl s).toLinearMap x) = 0) ∧
      ∀ z, ∑ r, (S₁.incl r).toLinearMap ((S₁.proj r).toLinearMap z) = z)
    (h₂ : (∀ r s, r ≠ s → ∀ x, (S₂.proj r).toLinearMap ((S₂.incl s).toLinearMap x) = 0) ∧
      ∀ z, ∑ r, (S₂.incl r).toLinearMap ((S₂.proj r).toLinearMap z) = z)
    (hrank : ∀ r μ, finrank ℂ ((S₁.rep r).weightSpace μ) = finrank ℂ ((S₂.rep r).weightSpace μ))
    {m : ℕ} (col : Fin (m + 1) → I → ℤ) (μ : I → ℤ) (η : List I)
    (hη : μ + (η.map D.weightLattice.root).sum = ∑ j, col j) :
    ∃ Θ : S₂.colourSector col μ ≃ₗ[ℂ] S₁.colourSector col μ,
      ∀ (i : Fin m) x, ∃ hx :
        pairMap (b.braiding W W).hom.toLinearMap (Fin.castSucc_lt_succ (i := i)).ne x.1 ∈
          S₂.colourSector col μ,
        (Θ ⟨_, hx⟩).1 = assocBraid V (n := m + 1) t i ℏ (Θ x).1 := by
  classical
  have := hD.1
  let M := D.weightDenominator
  have hM : 0 < M := D.weightDenominator_pos
  have he : ∀ μ ν, (D.weightExponent μ ν : ℚ) = M * D.weightForm μ ν := D.weightExponent_cast
  have hv : baseParameter ℂ regularVar =
      Units.mk0 (Complex.exp (ℏ / (2 * M))) (Complex.exp_ne_zero _) := Units.ext hψ
  have hℏM : ∀ r : ℚ, ℏ / M ≠ Real.pi * Complex.I * r := fun r h => hℏ (r * M) (by
    rw [div_eq_iff (Nat.cast_ne_zero.2 hM.ne')] at h
    rw [h]; push_cast; ring)
  have hq : ∀ n : ℕ, 0 < n → baseParameter ℂ (regularVar ^ M) ^ n ≠ 1 := fun n hn h =>
    exp_half_pow_ne_one hℏM (M * n) (Nat.mul_pos hM hn) (by
      rw [show Units.mk0 (Complex.exp (ℏ / M / 2)) (Complex.exp_ne_zero _) =
        baseParameter ℂ regularVar from Units.ext (by
          rw [hv, Units.val_mk0, Units.val_mk0, div_div, mul_comm]), pow_mul, baseParameter,
        ← map_pow]
      exact h)
  obtain ⟨bA, hbA⟩ := exists_braidedCategory_regularVar hD hd hM D.weightExponent he
  -- families and classical simples, one for each weight
  have hdom₀ : D.weightLattice.IsDominant (0 : I → ℤ) := fun i => (map_zero _).ge
  let dom : (I → ℤ) → I → ℤ := fun w => if D.weightLattice.IsDominant w then w else 0
  have hdom' : ∀ w, D.weightLattice.IsDominant (dom w) := fun w => by
    by_cases h : D.weightLattice.IsDominant w <;> simp [dom, h, hdom₀]
  choose P hP using fun w => exists_isHighest_family hD (hdom' w) hM
  choose Q vQ φQ hQ using fun w => exists_isHighest_one (k := ℂ) hD (hdom' w)
  -- the colours
  let R := ι ⊕ I
  let wtR : R → I → ℤ := Sum.elim S₁.wt fun i => Pi.single i 1
  have hwtR : ∀ r, dom (wtR r) = wtR r := fun r => if_pos (by
    rcases r with j | i
    · exact hdom j
    · exact fun a => (Pi.single_nonneg.2 zero_le_one : (0 : I → ℤ) ≤ Pi.single i 1) a)
  let ZA := piRep fun r => P (wtR r)
  have hZ : ∀ r, ∃ v φ, IsHighest ((P (wtR r)).baseChange ℂ) (wtR r) v φ := fun r => by
    have h := hP (wtR r) ℂ (Or.inr hq)
    rwa [hwtR] at h
  let SZ := baseChangeSummands (fun r => P (wtR r)) ℂ wtR hZ
  obtain ⟨jW, pW, hjp, hpj, hjwt⟩ := S₂.exists_embedding SZ h₂.2 h₂.1
    (fun r s h x => baseChangeSummands_proj_incl_of_ne _ ℂ wtR hZ h x) Sum.inl
    Sum.inl_injective fun i => congrFun hwt i
  have hjW : Function.Injective jW.toLinearMap := Function.LeftInverse.injective
    (g := pW.toLinearMap) fun v => LinearMap.congr_fun (congrArg Hom.toLinearMap hjp) v
  -- the first factor
  set N := η.length + (m + 1) + η.length
  choose s hs using fun j => (ZA.tensorPower j).exists_weights
  obtain ⟨N₁, hN₁⟩ := exists_isDeep_isBig_baseChange ℂ hD (FractionRing RegularRing) ZA N
  obtain ⟨N₂, -, hN₂⟩ := exists_isBig_add hD ((ofLieModule V hD).tensorPower (m + 1))
  obtain ⟨l, hl, hsep⟩ := D.exists_casimirValue_sub_injective hD
    ((Finset.range (N + 1)).biUnion s ∪ {0}) (max (max N₁ N₂) 0)
  have hldom : D.weightLattice.IsDominant l := fun i => (le_max_right _ 0).trans (hl i)
  have hldom' : dom l = l := if_pos hldom
  let wC : Option R → I → ℤ := colourWeight l wtR
  let YA := piRep fun c => P (wC c)
  let τ₀ := (η.map fun i => wtR (Sum.inr i)).sum + μ + (η.map fun i => wtR (Sum.inr i)).sum
  let ν₀ := l + τ₀
  let cA := (bA.braiding YA YA).hom
  let cZA := (bA.braiding ZA ZA).hom
  let gZA : ColourPair wtR → (ZA ⟶ ZA) := colourUnit P wtR
  let f₂ : TwistLetter N (ColourPair wtR) →
      Module.End ℂ (singular (((P l).baseChange ℂ).tensor ((ZA.baseChange ℂ).tensorPower N)) ν₀) :=
    fun a => singularMap (compressedLetter
      (mapBaseChange ℂ (fixedIncl fun c => P (wC c)))
      (mapBaseChange ℂ (movingIncl fun c => P (wC c)))
      (mapBaseChange ℂ (fixedProj fun c => P (wC c)))
      (mapBaseChange ℂ (movingProj fun c => P (wC c)))
      (baseChangePair ℂ cA) (baseChangePair ℂ cZA) (fun u => mapBaseChange ℂ (gZA u)) N a) ν₀
  have hwC : ∀ c, dom (wC c) = wC c := fun c => by
    rcases c with _ | r
    exacts [hldom', hwtR r]
  have hQ' : ∀ c, ∃ v φ, IsHighest (Q (wC c)) (wC c) v φ := fun c => by
    have h := hQ (wC c)
    rw [hwC] at h
    exact ⟨_, _, h⟩
  -- the classical side
  let YQ := piRep fun c => Q (wC c)
  let := LieRingModule.compLieHom YQ.space (serreAction YQ)
  let : LieModule ℂ (D.lieAlgebra ℂ) YQ.space := LieModule.compLieHom YQ.space (serreAction YQ)
  have : FiniteDimensional ℂ YQ.space := YQ.finite
  let π₀ : Module.End ℂ YQ.space := (colourUnit Q wC ⟨(none, none), rfl⟩).toLinearMap
  let πZ : Module.End ℂ YQ.space :=
    (∑ r, colourUnit Q wC (movingPair l wtR ⟨(r, r), rfl⟩)).toLinearMap
  let γ : ColourPair wtR → Module.End ℂ YQ.space := fun u =>
    (colourUnit Q wC (movingPair l wtR u)).toLinearMap
  have hb' : baseChangePair ℂ cA = (b.braiding (YA.baseChange ℂ) (YA.baseChange ℂ)).hom := by
    refine (hbA YA YA).baseChange ℂ hD (fun _ => hq) (hb _ _)
  have hcomm : ∀ (f : YQ ⟶ YQ) x,
      Commute f.toLinearMap (LieModule.toEnd ℂ (D.lieAlgebra ℂ) YQ.space x) := fun f x =>
    LinearMap.ext fun y => map_serreAction f x y
  let θ : ∀ j, (Fin j → R) → (I → ℤ) → ℂ := fun j r ν => Complex.exp (ℏ / 2 *
    ((D.casimirValue (l + ν) - D.casimirValue l - ∑ a, D.casimirValue (wtR (r a)) : ℚ) : ℂ))
  let e := sectorWord (prefixWord s θ (FreeAlgebra.ι ℂ TwistLetter.loop)
      (TwistLetter.freePair ℂ N (ColourPair wtR))
      (fun r j => TwistLetter.freePlace ℂ N (⟨(r, r), rfl⟩ : ColourPair wtR) j))
    (fun r j => TwistLetter.freePlace ℂ N (⟨(r, r), rfl⟩ : ColourPair wtR) j)
    wtR Sum.inr η (Set.range (Sum.inl : ι → R)) col μ
  have hπγ : ∀ u, Commute πZ (γ u) := fun u => by
    have h := congrArg Hom.toLinearMap (movingProj_comp_movingIncl_comm Q l wtR u)
    rw [movingProj_comp_movingIncl] at h
    exact h.symm
  have hdY := mem_braidDomain_standardCasimir (V := YQ.space) (n := N + 1) hD ht hℏ
  let f₁ : TwistLetter N (ColourPair wtR) → Module.End ℂ (letterSpace D π₀ πZ N ν₀) := fun a =>
    (wordOperator t (letterPlace γ) (letterWord a) ℏ).restrict
      (wordOperator_letterWord_mem_letterSpace (ht.isQuasitriangularTensor hD) hdY (hcomm _)
        (hcomm _) (fun u => hcomm _) hπγ a)
  have hdeep := hN₁ l fun i => (le_max_left N₁ N₂).trans ((le_max_left _ 0).trans (hl i))
  obtain ⟨vL, φL, hL⟩ : ∃ v φ, IsHighest ((P l).baseChange ℂ) l v φ := by
    have h := hP l ℂ (Or.inr hq)
    rwa [hldom'] at h
  have hθ : ∀ i ≤ N, ∀ r, Set.InjOn (θ i r) (s i) := fun i hi r =>
    (injOn_exp_casimirValue hℏ hsep _ _).mono fun ν hν => Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hν⟩)
  have hs' : ∀ i ≤ N, ∀ ν, singular (((P l).baseChange ℂ).tensor ((ZA.baseChange ℂ).tensorPower i))
      (l + ν) ≠ ⊥ → ν ∈ s i := fun i hi ν hν =>
    mem_of_singular_baseChange_ne_bot ℂ hD hL (hs i) (hdeep.2.2.1 i hi) hν
  have hP' : ∀ c (T : Type) [Field T] [CharZero T] [Algebra RegularRing T],
      (baseParameter T (regularVar ^ M) = 1 ∨
        ∀ n : ℕ, 0 < n → baseParameter T (regularVar ^ M) ^ n ≠ 1) →
      ∃ v φ, IsHighest ((P (wC c)).baseChange T) (wC c) v φ := fun c T _ _ _ h => by
    have h' := hP (wC c) T h
    rwa [hwC] at h'
  have htw : ∀ i ≤ N, ∀ r ν, ∀ x ∈ singular
      (((P l).baseChange ℂ).tensor ((ZA.baseChange ℂ).tensorPower i)) (l + ν),
      (prefixTwist (baseChangePair ℂ cA) (i + 1) (i + 1)).toLinearMap ((prefixIncl
          (mapBaseChange ℂ (fixedIncl fun c => P (wC c)))
          (mapBaseChange ℂ (movingIncl fun c => P (wC c))) i).toLinearMap
        ((tensorLeftHom _ _ (prefixColour ((fun u => mapBaseChange ℂ (gZA u)) ∘
          fun r => (⟨(r, r), rfl⟩ : ColourPair wtR)) i r)).toLinearMap x)) =
      θ i r ν • (prefixIncl (mapBaseChange ℂ (fixedIncl fun c => P (wC c)))
          (mapBaseChange ℂ (movingIncl fun c => P (wC c))) i).toLinearMap
        ((tensorLeftHom _ _ (prefixColour ((fun u => mapBaseChange ℂ (gZA u)) ∘
          fun r => (⟨(r, r), rfl⟩ : ColourPair wtR)) i r)).toLinearMap x) := by
    obtain ⟨dd, τ, F, Rm, Ee, Φ, hdata⟩ := ht.exists_isFormalData hD
    exact prefixTwist_colourSum_eq_exp wtR l P hD hd ht hM he hψ hq bA hbA Q hP' hQ' hdata
      hdeep.2.2.1
  have htrace : ∀ w : List (TwistLetter N (ColourPair wtR)),
      LinearMap.trace ℂ _ (w.map f₁).prod = LinearMap.trace ℂ _ (w.map f₂).prod := fun w =>
    trace_prod_letter_eq_colourSum hD hd ht hℏ hψ bA hbA wtR l P Q hP' hQ' hdeep.2.2.2.2
      hdeep.2.2.2.1 τ₀ _ w
  obtain ⟨Ψ, hinj, hidem, hrange, hfull, hpair₂⟩ : ∃ Ψ : S₂.colourSector col μ →ₗ[ℂ]
      singular (((P l).baseChange ℂ).tensor ((ZA.baseChange ℂ).tensorPower N)) ν₀,
      Function.Injective Ψ ∧ IsIdempotentElem (FreeAlgebra.lift ℂ f₂ e) ∧
      LinearMap.range Ψ = LinearMap.range (FreeAlgebra.lift ℂ f₂ e) ∧
      (∀ g : Module.End ℂ (S₂.colourSector col μ), ∃ a, ∀ x,
        FreeAlgebra.lift ℂ f₂ a (Ψ x) = Ψ (g x)) ∧
      ∀ (i : Fin m) (x : S₂.colourSector col μ), ∃ hx : pairMap (b.braiding W W).hom.toLinearMap
          (Fin.castSucc_lt_succ (i := i)).ne x.1 ∈ S₂.colourSector col μ,
        FreeAlgebra.lift ℂ f₂ (TwistLetter.freePair ℂ N (ColourPair wtR) (η.length + i)) (Ψ x) =
          Ψ ⟨_, hx⟩ := by
    obtain ⟨Ψ, hinj, hidem, hrange, hfull, hp⟩ := exists_quantum_sector_colourSum wtR l P
      (Sum.inl_injective (α := ι) (β := I)) S₂ (fun a => congrFun hwt a) h₂ hD hq bA hbA b hb hZ hL
      (tok := Sum.inr) (fun i => Pi.single_eq_same i 1) hη (N := N) rfl hdeep.1
      hdeep.2.1 hθ hs' htw
    exact ⟨Ψ, hinj, hidem, hrange, hfull, fun i x => hp i _ _ _ rfl rfl x⟩
  obtain ⟨N₁', hfix, T, hT, hpair₁⟩ : ∃ (N₁' : Submodule ℂ (letterSpace D π₀ πZ N ν₀)),
      (∀ x ∈ N₁', FreeAlgebra.lift ℂ f₁ e x = x) ∧
      ∃ T : N₁' →ₗ[ℂ] S₁.colourSector col μ, Function.Surjective T ∧
        ∀ (i : Fin m) (x : N₁'),
          ∃ hx : FreeAlgebra.lift ℂ f₁ (TwistLetter.freePair ℂ N (ColourPair wtR) (η.length + i))
              (x : letterSpace D π₀ πZ N ν₀) ∈ N₁',
            (T ⟨_, hx⟩).1 = assocBraid V (n := m + 1) t i ℏ (T x).1 := by
    rcases eq_or_ne (S₁.colourSector col μ) ⊥ with h0 | h0
    · have hsub : ∀ y : S₁.colourSector col μ, y = 0 := fun y =>
        Subtype.ext ((Submodule.mem_bot ℂ).1 (h0.le y.2))
      refine ⟨⊥, fun x hx => ?_, 0, fun y => ⟨0, (hsub y).symm⟩, fun i x => ⟨?_, ?_⟩⟩
      · rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
      · rw [(Submodule.mem_bot ℂ).1 x.2, map_zero]; exact Submodule.zero_mem _
      · exact (map_zero (assocBraid V (n := m + 1) t i ℏ)).symm
    obtain ⟨hlow, hup⟩ := S₁.sectorWeights_mem h0 (η := η) (ω := fun i => wtR (Sum.inr i))
      (fun i => SZ.weightSpace_wt_ne_bot (.inr i))
      (fun r ν h => S₁.weightSpace_ne_bot_of_finrank_eq S₂ jW hjW hrank h) hs
    have hτ := hN₂ l (fun i => (le_max_right N₁ N₂).trans ((le_max_left _ 0).trans (hl i)))
      (η.map fun i => wtR (Sum.inr i)) fun ρ hρ i => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hρ
        exact (Pi.single_nonneg.2 zero_le_one : (0 : I → ℤ) ≤ Pi.single a 1) i
    exact exists_classical_sector_colourSum wtR l Q hQ' hD ht hℏ
      (Sum.inl_injective (α := ι) (β := I)) S₁ (fun i => rfl) h₁ Sum.inr η col μ rfl (θ := θ)
          (fun _ _ _ => rfl)
      (fun m hm => (injOn_casimirValue hsep).mono fun ν hν => Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le hm), hν⟩))
      hlow hup hτ.1 hτ.2 _
  have hdim := S₁.finrank_colourSector_eq S₂ h₁ h₂ hwt hrank col μ
  exact TraceSector.exists_linearEquiv_of_preserved
    (M₁ := letterSpace D π₀ πZ N ν₀) (f₁ := f₁) (f₂ := f₂) htrace hidem hinj hrange
    hfull hfix (T := T) hT hdim
    (fun i : Fin m => TwistLetter.freePair ℂ N (ColourPair wtR) (η.length + i))
    (fun i => assocBraid V (n := m + 1) t i ℏ)
    (fun i => pairMap (b.braiding W W).hom.toLinearMap (Fin.castSucc_lt_succ (i := i)).ne)
    hpair₁ hpair₂

end Canon.FiniteType.KZ

end
