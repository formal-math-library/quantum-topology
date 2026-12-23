import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ColourSumColouring
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Letters
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorFixed

/-!
# The classical sector in a coloured sum

Let simples at parameter one be given at the weights of colours, with one colour more for a fixed
first factor, and let a module be a sum of simples of some of these weights. Then some space of the
letters on the coloured sum is fixed by the value of the word of a sector and maps onto that sector
of the module, the exchanges of the middle places going to the braid operators of the associator.

## Main results

* `Canon.WeightRepresentation.exists_sector_letters`
* `Canon.WeightRepresentation.exists_classical_sector_colourSum`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

open SerreAlgebra FiniteType FiniteType.KZ

variable {I : Type} [DecidableEq I] {D : CartanDatum I}

/-- An evaluation of words at operators that preserve a subspace is the evaluation on it. -/
theorem lift_restrict_apply {M X : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}
    {F : X → Module.End ℂ M} (hF : ∀ a, ∀ v ∈ S, F a v ∈ S) (u : FreeAlgebra ℂ X) (v : S) :
    (FreeAlgebra.lift ℂ (fun a => (F a).restrict (hF a)) u v : M) = FreeAlgebra.lift ℂ F u v := by
  induction u using FreeAlgebra.induction generalizing v with
  | grade0 r => simp [Module.algebraMap_end_apply]
  | grade1 a => simp [LinearMap.restrict_apply]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

variable [Fintype I] {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V]
  {R ι : Type} [Fintype R] [Fintype ι]

section Letters

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [LieRingModule (D.lieAlgebra ℂ) Y]
  [LieModule ℂ (D.lieAlgebra ℂ) Y] [FiniteDimensional ℂ Y] {π : Option R → Module.End ℂ Y}
  {πZ : Module.End ℂ Y} {U : Type} {γ : U → Module.End ℂ Y} {d : R → U} {N : ℕ}

omit [Fintype I] [FiniteDimensional ℂ Y] in
/-- Vectors fixed by the fixed colour at the first place and the other colours at the others are
fixed by the product of these operators. -/
theorem placesMap_apply_eq (hπZ : πZ = ∑ r, π (some r)) {v : ⨂[ℂ] _ : Fin (N + 1), Y}
    (h₀ : colourAt (N + 1) (π none) 0 v = v)
    (hj : ∀ j, j + 1 < N + 1 → ∑ r, colourAt (N + 1) (π (some r)) (j + 1) v = v) :
    placesMap (π none) πZ N v = v := by
  have key : placesMap (π none) πZ N = colourAt (N + 1) (π none) 0 *
      (List.ofFn fun k : Fin N => colourAt (N + 1) πZ (1 + k)).prod := by
    rw [prod_ofFn_colourAt (fun _ => πZ) 1, colourAt, ← PiTensorProduct.map_mul, placesMap]
    congr 1
    funext a
    cases a using Fin.cases with
    | zero => simp
    | succ a => simp [show (a : ℕ) + 1 < 1 + N by omega]
  have hone : ∀ L : List (Module.End ℂ (⨂[ℂ] _ : Fin (N + 1), Y)), (∀ A ∈ L, A v = v) →
      L.prod v = v := by
    intro L
    induction L with
    | nil => simp
    | cons A L ih =>
      intro h
      rw [List.prod_cons, Module.End.mul_apply, ih fun B hB => h B (List.mem_cons_of_mem _ hB),
        h A List.mem_cons_self]
  rw [key, Module.End.mul_apply, hone _ fun A hA => ?_, h₀]
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hA
  conv_rhs => rw [← hj k (by omega)]
  rw [← LinearMap.sum_apply, hπZ]
  refine LinearMap.congr_fun ?_ v
  rw [add_comm 1 (k : ℕ)]
  simp only [show ∀ A, colourAt (N + 1) A ((k : ℕ) + 1) =
    placeEnd Y (⟨k + 1, by omega⟩ : Fin (N + 1)) A from
      fun A => colourAt_eq_placeEnd A (⟨k + 1, by omega⟩ : Fin (N + 1)), map_sum]

omit [Fintype I] in
/-- The value of the letters in the braid operators and the operators at places. -/
theorem wordOperator_letterWord_eq_value {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {ℏ : ℂ}
    {B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin (N + 1), Y)}
    (hB : ∀ (i : ℕ) (h : i < N), B i = assocBraid (n := N + 1) Y t ⟨i, h⟩ ℏ) (hB₀ : N = 0 → B 0 = 1)
    (a : TwistLetter N U) :
    wordOperator t (letterPlace γ) (letterWord a) ℏ = TwistLetter.value (B 0 * B 0)
      (fun i => B (i + 1)) (fun u k => colourAt (N + 1) (γ u) (k + 1)) a := by
  cases a with
  | loop =>
    simp only [letterWord, TwistLetter.value]
    split_ifs with h
    · simp [wordOperator, hB 0 h]
    · simp [wordOperator, hB₀ (by omega)]
  | pair i =>
    simp [letterWord, TwistLetter.value, wordOperator, hB (i + 1) (by omega)]
  | place k u =>
    simp only [letterWord, TwistLetter.value, wordOperator, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Sum.elim_inr, letterPlace]
    exact (colourAt_eq_placeEnd _ k.succ).symm.trans (by rw [Fin.val_succ])

variable {W : Type} [AddCommGroup W] [Module ℂ W] [LieRingModule (D.lieAlgebra ℂ) W]
  [LieModule ℂ (D.lieAlgebra ℂ) W] [FiniteDimensional ℂ W]

/-- Some space of the letters is fixed by the value of the word of a sector and maps onto the
tensors of its colours and weight, carrying the middle exchanges to the braid operators. -/
theorem exists_sector_letters {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} (hD : D.IsFiniteType)
    (ht : IsStandardCasimir D t) {ℏ : ℂ} (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r)
    {w : Option R → I → ℤ} {top : Option R → Y} (hY : IsColouring D t π w top)
    {coef : Option R → Module.Dual ℂ Y} (hcoef : ∀ c, coef c (top c) = 1)
    (hcoefH : ∀ c i y, coef c ⁅genH ℂ (Matrix.of D.a) i, y⁆ = (w c i : ℂ) * coef c y)
    {j : W →ₗ[ℂ] Y} {f : Y →ₗ[ℂ] W} {piV : R → Module.End ℂ W} {ιW : Type}
    (S₁ : Summands (ofLieModule W hD) ιW) {emb : ιW → R}
    (hV : IsColouredSummand D π j piV (Set.range emb))
    (hpiV : ∀ i μ, LinearMap.range (piV (emb i)) ⊓ lieWeightSpace (D := D) W μ =
      ((S₁.rep i).weightSpace μ).map (S₁.incl i).toLinearMap)
    (hwt : ∀ i, w (some (emb i)) = S₁.wt i)
    (hf : ∀ (x : D.lieAlgebra ℂ) y, f ⁅x, y⁆ = ⁅x, f y⁆) (hfj : ∀ v, f (j v) = v)
    (tok : I → R) (η : List I) {n : ℕ} (col : Fin n → I → ℤ) (μ : I → ℤ)
    (hN : N = η.length + n + η.length) (hπZ : πZ = ∑ r, π (some r))
    (hd : ∀ r, γ (d r) = π (some r)) {s : ℕ → Finset (I → ℤ)}
    {θ : ∀ m, (Fin m → R) → (I → ℤ) → ℂ}
    (hθ : ∀ m r ν, θ m r ν = Complex.exp (ℏ / 2 * ((D.casimirValue (w none + ν) -
      D.casimirValue (w none) - ∑ a, D.casimirValue (w (some (r a))) : ℚ) : ℂ)))
    (hs : ∀ m ≤ N, Set.InjOn (fun ν => D.casimirValue (w none + ν)) (s m))
    (hlow : ∀ k, 0 < k → k ≤ η.length → tokenWeight w tok η k ∈ s k)
    (hup : ∀ k ≤ η.length,
      tokenWeight w tok η η.length + μ + tokenWeight w tok η k ∈ s (η.length + n + k))
    (hdom : D.weightLattice.IsDominant (w none + (η.map fun i => w (some (tok i))).sum))
    (hbig : IsBig ((ofLieModule W hD).tensorPower n)
      (w none + (η.map fun i => w (some (tok i))).sum))
    (hmem : ∀ a : TwistLetter N U, ∀ v ∈ letterSpace D (π none) πZ N
        (w none + ((η.map fun i => w (some (tok i))).sum + μ +
          (η.map fun i => w (some (tok i))).sum)),
      wordOperator t (letterPlace γ) (letterWord a) ℏ v ∈ letterSpace D (π none) πZ N
        (w none + ((η.map fun i => w (some (tok i))).sum + μ +
          (η.map fun i => w (some (tok i))).sum))) :
    let f₁ := fun a => (wordOperator t (letterPlace γ) (letterWord a) ℏ).restrict (hmem a)
    ∃ N₁ : Submodule ℂ (letterSpace D (π none) πZ N (w none +
        ((η.map fun i => w (some (tok i))).sum + μ + (η.map fun i => w (some (tok i))).sum))),
      (∀ x ∈ N₁, FreeAlgebra.lift ℂ f₁ (sectorWord
        (prefixWord s θ (FreeAlgebra.ι ℂ TwistLetter.loop) (TwistLetter.freePair ℂ N U)
          (fun r k => TwistLetter.freePlace ℂ N (d r) k))
        (fun r k => TwistLetter.freePlace ℂ N (d r) k)
        (fun r => w (some r)) tok η (Set.range emb) col μ) x = x) ∧
      ∃ T : N₁ →ₗ[ℂ] S₁.colourSector col μ, Function.Surjective T ∧
        ∀ (i : Fin (n - 1)) (x : N₁),
          ∃ hx : FreeAlgebra.lift ℂ f₁ (TwistLetter.freePair ℂ N U (η.length + i))
              (x : letterSpace D (π none) πZ N _) ∈ N₁,
            (T ⟨_, hx⟩).1 = assocBraid W t i ℏ (T x).1 := by
  classical
  intro f₁
  let B : ℕ → Module.End ℂ (⨂[ℂ] _ : Fin (N + 1), Y) :=
    fun i => if h : i < N then assocBraid (n := N + 1) Y t ⟨i, h⟩ ℏ else 1
  have hB : ∀ (i : ℕ) (h : i < N), B i = assocBraid (n := N + 1) Y t ⟨i, h⟩ ℏ :=
    fun i h => dif_pos h
  have hθ' : ∀ m r ν, θ m r ν = Complex.exp (ℏ * (((D.casimirValue (w none + ν) -
      D.casimirValue (w none) - ∑ a, D.casimirValue (w (some (r a)))) / 2 : ℚ) : ℂ)) :=
    fun m r ν => by
      rw [hθ]
      congr 1
      push_cast
      ring
  obtain ⟨N₁, T, hsing, hfix₀, hword, hT, hpair⟩ := exists_sector_fixed hD ht
    (ht.isQuasitriangularTensor hD) hℏ hY hcoef hcoefH hV hf hfj tok η col μ (M := N + 1)
    (by omega) (mem_braidDomain_standardCasimir hD ht hℏ)
    (mem_braidDomain_standardCasimir hD ht hℏ) (B := B) hB hθ' (fun m hm => hs m (by omega))
    hlow hup hdom hbig
  have hN₁ : N₁ ≤ letterSpace D (π none) πZ N _ := fun v hv =>
    mem_letterSpace.2 ⟨mem_classicalSingular.2
      ⟨fun i => (hsing v hv i).1, fun i => (hsing v hv i).2⟩,
      placesMap_apply_eq hπZ (hfix₀ v hv).1 (hfix₀ v hv).2⟩
  have hval : (fun a : TwistLetter N U => wordOperator t (letterPlace γ) (letterWord a) ℏ) =
      TwistLetter.value (B 0 * B 0) (fun i => B (i + 1))
        (fun u k => colourAt (N + 1) (γ u) (k + 1)) :=
    funext (wordOperator_letterWord_eq_value hB fun h => dif_neg (by omega))
  have hP : ∀ i, N - 1 ≤ i → B (i + 1) = 1 := fun i hi => dif_neg (by omega)
  have hg : ∀ (u : U) k, N ≤ k → colourAt (N + 1) (γ u) (k + 1) = 1 := fun u k hk =>
    colourAt_of_le _ (by omega)
  refine ⟨N₁.comap (Submodule.subtype _), fun x hx => Subtype.ext ?_, ?_⟩
  · rw [lift_restrict_apply, hval, map_sectorWord]
    simp only [lift_prefixWord hP hg, TwistLetter.lift_freePlace hg, hd]
    exact hword _ hx
  let res : ↥(N₁.comap (Submodule.subtype (letterSpace D (π none) πZ N (w none +
      ((η.map fun i => w (some (tok i))).sum + μ +
        (η.map fun i => w (some (tok i))).sum))))) →ₗ[ℂ] N₁ :=
    ((Submodule.subtype _).comp (Submodule.subtype _)).codRestrict N₁ fun x => x.2
  have hX := S₁.labelledSpan_eq_colourSector hpiV hwt col μ
  refine ⟨((Submodule.subtype _).comp (T ∘ₗ res)).codRestrict (S₁.colourSector col μ)
    fun z => hX.le (T (res z)).2, fun y => ?_, fun i x => ?_⟩
  · obtain ⟨v, hv⟩ := hT ⟨y.1, hX.ge y.2⟩
    exact ⟨⟨⟨v, hN₁ v.2⟩, v.2⟩, Subtype.ext (congrArg Subtype.val hv :)⟩
  · obtain ⟨h, hh⟩ := (hpair i).2 ⟨η.length + 1 + i, by omega⟩ rfl (res x)
    have e' : (FreeAlgebra.lift ℂ f₁ (TwistLetter.freePair ℂ N U (η.length + i))
        (x : letterSpace D (π none) πZ N _) : ⨂[ℂ] _ : Fin (N + 1), Y) =
        assocBraid Y t ⟨η.length + 1 + i, by omega⟩ ℏ (res x) := by
      rw [lift_restrict_apply, hval, TwistLetter.lift_freePair hP, hB _ (by omega)]
      simp only [show η.length + i + 1 = η.length + 1 + i by omega]
      rfl
    refine ⟨?_, ?_⟩
    · change _ ∈ N₁
      exact (congrArg (· ∈ N₁) e').mpr h
    · change (T (res ⟨_, _⟩)).1 = _
      exact (congrArg (fun v : N₁ => (T v).1) (Subtype.ext e')).trans hh

end Letters

variable [DecidableEq R] (wt : R → I → ℤ) (l : I → ℤ)
  (Q : (I → ℤ) → WeightRepresentation D.weightLattice (1 : ℂˣ))

/-- Some space of the letters on the coloured sum is fixed by the value of the word of the sector
and maps onto the sector of the module, carrying the middle exchanges to the braid operators. -/
theorem exists_classical_sector_colourSum
    (hQ : ∀ c, ∃ v φ, IsHighest (Q (colourWeight l wt c)) (colourWeight l wt c) v φ)
    {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} (hD : D.IsFiniteType) (ht : IsStandardCasimir D t)
    {ℏ : ℂ} (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r)
    {emb : ι → R} (hemb : Function.Injective emb) (S₁ : Summands (ofLieModule V hD) ι)
    (hwt : ∀ i, wt (emb i) = S₁.wt i)
    (hsplit : (∀ r s, r ≠ s → ∀ x, (S₁.proj r).toLinearMap ((S₁.incl s).toLinearMap x) = 0) ∧
      ∀ z, ∑ r, (S₁.incl r).toLinearMap ((S₁.proj r).toLinearMap z) = z)
    (tok : I → R) (η : List I) {n : ℕ} (col : Fin n → I → ℤ) (μ : I → ℤ) {N : ℕ}
    (hN : N = η.length + n + η.length) {s : ℕ → Finset (I → ℤ)}
    {θ : ∀ m, (Fin m → R) → (I → ℤ) → ℂ}
    (hθ : ∀ m r ν, θ m r ν = Complex.exp (ℏ / 2 * ((D.casimirValue (l + ν) -
      D.casimirValue l - ∑ a, D.casimirValue (wt (r a)) : ℚ) : ℂ)))
    (hs : ∀ m ≤ N, Set.InjOn (fun ν => D.casimirValue (l + ν)) (s m))
    (hlow : ∀ k, 0 < k → k ≤ η.length → tokenWeight (colourWeight l wt) tok η k ∈ s k)
    (hup : ∀ k ≤ η.length, tokenWeight (colourWeight l wt) tok η η.length + μ +
      tokenWeight (colourWeight l wt) tok η k ∈ s (η.length + n + k))
    (hdom : D.weightLattice.IsDominant (l + (η.map fun i => wt (tok i)).sum))
    (hbig : IsBig ((ofLieModule V hD).tensorPower n) (l + (η.map fun i => wt (tok i)).sum)) :
    letI U := piRep fun c => Q (colourWeight l wt c)
    letI := LieRingModule.compLieHom U.space (serreAction U)
    letI : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
    let π₀ := (colourUnit Q (colourWeight l wt) ⟨(none, none), rfl⟩).toLinearMap
    let πZ := (∑ r, colourUnit Q (colourWeight l wt) (movingPair l wt ⟨(r, r), rfl⟩)).toLinearMap
    let γ := fun u : ColourPair wt =>
      (colourUnit Q (colourWeight l wt) (movingPair l wt u)).toLinearMap
    let ν₀ := l + ((η.map fun i => wt (tok i)).sum + μ + (η.map fun i => wt (tok i)).sum)
    let e := sectorWord (prefixWord s θ (FreeAlgebra.ι ℂ TwistLetter.loop)
        (TwistLetter.freePair ℂ N (ColourPair wt))
        (fun r j => TwistLetter.freePlace ℂ N (⟨(r, r), rfl⟩ : ColourPair wt) j))
      (fun r j => TwistLetter.freePlace ℂ N (⟨(r, r), rfl⟩ : ColourPair wt) j)
      wt tok η (Set.range emb) col μ
    ∀ hmem : ∀ a : TwistLetter N (ColourPair wt), ∀ v ∈ letterSpace D π₀ πZ N ν₀,
      wordOperator t (letterPlace γ) (letterWord a) ℏ v ∈ letterSpace D π₀ πZ N ν₀,
    let f₁ := fun a => (wordOperator t (letterPlace γ) (letterWord a) ℏ).restrict (hmem a)
    ∃ N₁ : Submodule ℂ (letterSpace D π₀ πZ N ν₀),
      (∀ x ∈ N₁, FreeAlgebra.lift ℂ f₁ e x = x) ∧
      ∃ T : N₁ →ₗ[ℂ] S₁.colourSector col μ, Function.Surjective T ∧
        ∀ (i : Fin (n - 1)) (x : N₁),
          ∃ hx : FreeAlgebra.lift ℂ f₁ (TwistLetter.freePair ℂ N (ColourPair wt) (η.length + i))
              (x : letterSpace D π₀ πZ N ν₀) ∈ N₁,
            (T ⟨_, hx⟩).1 = assocBraid V t i ℏ (T x).1 := by
  classical
  let U := piRep fun c => Q (colourWeight l wt c)
  let := LieRingModule.compLieHom U.space (serreAction U)
  let : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
  have : FiniteDimensional ℂ U.space := U.finite
  intro π₀ πZ γ ν₀ e hmem f₁
  have hcol := exists_isColouring_colourSum (Q := Q) (w := colourWeight l wt) hD ht hQ
  obtain ⟨top, coef, hY, hcoef, hcoefH⟩ := hcol
  have hsum := exists_isColouredSummand_colourSum (Q := Q) (w := colourWeight l wt) (V := V) hD
    hQ S₁ hsplit hemb hwt
  obtain ⟨j, f, piV, hV, hf, hfj, hpiV⟩ := hsum
  have hπZ : πZ = ∑ r, (colourUnit Q (colourWeight l wt) ⟨(some r, some r), rfl⟩).toLinearMap :=
    (map_sum (AddMonoidHom.mk' (fun h : (piRep fun c => Q (colourWeight l wt c)) ⟶
      piRep fun c => Q (colourWeight l wt c) => h.toLinearMap) fun _ _ => rfl) _ Finset.univ)
  exact exists_sector_letters (Y := U.space) (W := V) (γ := γ)
    (π := fun c => (colourUnit Q (colourWeight l wt) ⟨(c, c), rfl⟩).toLinearMap)
    (w := colourWeight l wt) (d := fun r => (⟨(r, r), rfl⟩ : ColourPair wt)) hD ht hℏ hY hcoef
    hcoefH S₁ hV hpiV hwt hf hfj tok η col μ hN hπZ (fun r => rfl) hθ hs hlow hup hdom hbig hmem

end Canon.WeightRepresentation

end
