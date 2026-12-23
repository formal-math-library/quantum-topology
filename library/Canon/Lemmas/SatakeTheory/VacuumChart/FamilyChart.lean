import Canon.Lemmas.SatakeTheory.VacuumChart.PicardChart
import Canon.Lemmas.SatakeTheory.VacuumChart.ReductionDegrees
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceChart
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitRows
import Canon.Lemmas.SatakeTheory.VacuumChart.SubmersiveLifting
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightLine

/-!
# The chart of the prestack of families around a family of exponentials

A torsor on two charts is induced from a torsor of a torus and twisted by the exponentials of
adjoint rows of positive weights. It lies in a smooth chart of the prestack of families: the torus
torsor moves in a smooth family, and the rows of the other weights twist too. The torus acts on this
family, so the locus where it is submersive contains the points where a function of weight zero does
not vanish that is one on the given torsors. The multiplicative group acts on the chart through any
cocharacter of the torus.

## Main results

* `SatakeTheory.CoarseFunctor.exists_chart_of_isSubmersiveAt`
* `SatakeTheory.CoarseFunctor.exists_familyChart`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode IsReductive BorelTorus)
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (FamilyAlong chartFamilies ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor

section Constant

variable {k H B : Type u} [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] {C : TwoChartCurve k}

/-- Functions of weight zero are constant where the variables of weights that are not positive
vanish. -/
theorem specialize_eq_one {ι : Type*} {c : ι → B} {z : B →ₐ[k] k}
    (hz : RingHom.ker z = Ideal.span (Set.range c)) {r s : ℕ}
    {E : TwoChartTorsor H C (MvPolynomial (Fin (r + s)) B)}
    {E₀ : TwoChartTorsor H C (MvPolynomial (Fin r) k)}
    (γ : TwoChartTorsor.Hom (MvPolynomial.specialize z r s) E E₀)
    {a : Scaling (X := chartFamilies H C) (w := ⟨.of k (MvPolynomial (Fin (r + s)) B), E⟩)}
    {ν : Fin (r + s) → ℤ} (hν : ∀ i, 0 < ν (.castAdd s i))
    (hX : ∀ i, MvPolynomial.X i ∈ a.functionWeight (ν i))
    (hC : ∀ x : B, MvPolynomial.C x ∈ a.functionWeight 0) {f : MvPolynomial (Fin (r + s)) B}
    (hf : f ∈ a.functionWeight 0)
    (hf₁ : f - 1 ∈ Ideal.span (Set.range (fun i ↦ .C (c i)) ∪ Set.range MvPolynomial.X)) :
    MvPolynomial.specialize z r s f = 1 := by
  let a₀ : ChartFamily H C := ⟨.of k (MvPolynomial (Fin r) k), E₀⟩
  let g : (⟨.of k (MvPolynomial (Fin (r + s)) B), E⟩ : ChartFamily H C) ⟶ a₀ :=
    ⟨CommAlgCat.ofHom _, γ⟩
  have h₁ := MvPolynomial.eq_C_of_forall_scale (k := k) (w := fun i ↦ ν (.castAdd s i)) hν
    (p := MvPolynomial.specialize z r s f) fun t ↦ by
      let t' : ((chartFamilies H C).p.obj a₀)ˣ :=
        (Units.map (algebraMap k (MvPolynomial (Fin r) k)) t : (MvPolynomial (Fin r) k)ˣ)
      have ht (n : ℤ) : (↑(t' ^ n) : (chartFamilies H C).p.obj a₀) =
          algebraMap k (MvPolynomial (Fin r) k) ↑(t ^ n) :=
        congrArg Units.val (map_zpow (Units.map
          (algebraMap k (MvPolynomial (Fin r) k) : k →* MvPolynomial (Fin r) k)) t n).symm
      have h₂ : ((MvPolynomial.aeval fun i ↦ (↑(t ^ ν (.castAdd s i)) : k) • MvPolynomial.X i :
          MvPolynomial (Fin r) k →ₐ[k] _).comp (MvPolynomial.specialize z r s)).toRingHom =
            (a.smul t' g).base.hom.toRingHom := by
        refine MvPolynomial.ringHom_ext (fun b ↦ ?_) fun i ↦ ?_
        · refine Eq.trans ?_ (hC b t' g).symm
          rw [zpow_zero, Units.val_one, one_mul]
          show MvPolynomial.aeval _ (MvPolynomial.specialize z r s (.C b)) =
            MvPolynomial.specialize z r s (.C b)
          rw [MvPolynomial.specialize_C, MvPolynomial.aeval_C]
          rfl
        · refine Eq.trans ?_ ((hX i t' g).trans (congrArg (· * _) (ht _))).symm
          show MvPolynomial.aeval _ (MvPolynomial.specialize z r s (.X i)) =
            algebraMap k _ ↑(t ^ ν i) * MvPolynomial.specialize z r s (.X i)
          induction i using Fin.addCases with
          | left i =>
            rw [MvPolynomial.specialize_X_castAdd, MvPolynomial.aeval_X, Algebra.smul_def]
          | right i => rw [MvPolynomial.specialize_X_natAdd, map_zero, mul_zero]
      refine (DFunLike.congr_fun h₂ f).trans ((hf t' g).trans ?_)
      rw [zpow_zero, Units.val_one, one_mul]
      rfl
  have h₂ : MvPolynomial.constantCoeff (MvPolynomial.specialize z r s f) = 1 := by
    have h₃ : Ideal.span (Set.range (fun i ↦ .C (c i)) ∪ Set.range MvPolynomial.X) ≤ RingHom.ker
        (MvPolynomial.constantCoeff.comp (MvPolynomial.specialize z r s).toRingHom) := by
      refine Ideal.span_le.2 ?_
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · have h : z (c i) = 0 := (hz ▸ Ideal.subset_span ⟨i, rfl⟩ : c i ∈ RingHom.ker z)
        show MvPolynomial.constantCoeff (MvPolynomial.specialize z r s (.C (c i))) = 0
        rw [MvPolynomial.specialize_C, h, map_zero, map_zero]
      · show MvPolynomial.constantCoeff (MvPolynomial.specialize z r s (.X i)) = 0
        induction i using Fin.addCases with
        | left i => rw [MvPolynomial.specialize_X_castAdd, MvPolynomial.constantCoeff_X]
        | right i => rw [MvPolynomial.specialize_X_natAdd, map_zero]
    have h₄ := h₃ hf₁
    rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h₄
  rw [h₁, h₂, map_one]

end Constant

section Split

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [IsAddTorsionFree Λ] [CommRing B] [Algebra k B] (hG : IsReductive k H)
  {P : BorelTorus k H Λ} {C : TwoChartCurve k}
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG in
/-- The locus where the family twisted by exponentials is submersive contains the points where a
function does not vanish that has weight zero for several actions, and is one where all parameters
vanish. -/
theorem exists_mem_smoothIdeal_twist {ι : Type*} {c : ι → B} {z : B →ₐ[k] k}
    (hz : RingHom.ker z = Ideal.span (Set.range c)) {T : TwoChartTorsor H C B}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B} (r : FamilyAlong P.torus T U)
    {T₀ : TwoChartTorsor H C k} {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
    (r₀ : FamilyAlong P.torus T₀ U₀) {p : TwoChartTorsor.Hom z T T₀} {u : TwoChartTorsor.Hom z U U₀}
    (hpu : r.Commutes r₀ p u) (hu : IsSubmersiveAt u) {m : ℕ} {χ : Fin m → Λ} (hχ : ∀ i, χ i ≠ 0)
    {v : Fin m → T.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ i, v i ∈ weightRows r.hom _ (χ i))
    (hspan : ∀ ψ : Λ, ψ ≠ 0 → ∀ w ∈ weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ,
      ∃ a : Fin m → k, w - ∑ i, a i • p.homOverlap.mapRows (v i) ∈ LinearMap.range (T₀.cech _ 0))
    {T' : TwoChartTorsor H C (MvPolynomial (Fin m) B)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin m) B)) T T')
    {η : Fin m → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r hd (hχ i) (hv i)).1 a))
    {κ : Type*} [Finite κ] {s : κ → Scaling (X := chartFamilies H C) (w := ⟨.of k (MvPolynomial
      (Fin m) B), T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩)}
    (hs : ∀ i j, (s i).Commutes (s j)) (hX : ∀ j i, ∃ n, MvPolynomial.X i ∈ (s j).functionWeight n)
    (hC : ∀ j, ∀ x : B, MvPolynomial.C x ∈ (s j).functionWeight 0) :
    ∃ f ∈ smoothIdeal (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))),
      (∀ j, f ∈ (s j).functionWeight 0) ∧
        f - 1 ∈ Ideal.span (Set.range (fun i ↦ .C (c i)) ∪ Set.range MvPolynomial.X) := by
  let ψ : MvPolynomial (Fin m) B →ₐ[k] k := MvPolynomial.aevalTower z 0
  have hψ (i) : ψ (.X i) = 0 := MvPolynomial.aevalTower_X _ _ i
  obtain ⟨q, hq, hθ⟩ := exists_hom_origin p j η
  obtain ⟨y, hy, hy₁⟩ := (isSubmersiveAt_split hG hd r r₀ hpu hu hχ hv hspan j hη hψ q hq
    hθ).exists_mem_smoothIdeal fun a ↦ ⟨algebraMap k _ a, ψ.commutes a⟩
  have h₁ : y - 1 ∈ Ideal.span (Set.range (fun i ↦ .C (c i)) ∪ Set.range MvPolynomial.X) := by
    refine MvPolynomial.ker_aevalTower_zero_le hz ?_
    rw [RingHom.mem_ker, map_sub, map_one]
    exact sub_eq_zero.2 hy₁
  exact exists_mem_smoothIdeal_functionWeight (a := ⟨.of k (MvPolynomial (Fin m) B),
    T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩) hs
      (fun j ↦ by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [⟨0, hC j _⟩, hX j i]) hy h₁

include hG in
/-- **The chart of a submersive family of torus torsors**: the rows of weights span the first
cohomology, and the first of them are those of positive weights for `l`. The multiplicative group
acts through the cocharacters `l'`. -/
theorem exists_chart_of_isSubmersiveAt [Algebra.Smooth k B] [ConnectedSpace (PrimeSpectrum B)]
    {m : ℕ} (c : CoordinateSystem k B (Fin m)) {z : B →ₐ[k] k}
    (hz : RingHom.ker z = Ideal.span (Set.range c.coord)) {T : TwoChartTorsor H C B}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B} (r : FamilyAlong P.torus T U)
    {T₀ : TwoChartTorsor H C k} {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
    (r₀ : FamilyAlong P.torus T₀ U₀) {p : TwoChartTorsor.Hom z T T₀} {u : TwoChartTorsor.Hom z U U₀}
    (hpu : r.Commutes r₀ p u) (hu : IsSubmersiveAt u) (l : Λ →+ ℤ) {ι : Type*} [Finite ι]
    (l' : ι → Λ →+ ℤ) {q : ℤ} (hq : 0 < q) {s t : ℕ} {χ : Fin (s + t) → Λ} (hχ : ∀ i, χ i ≠ 0)
    (hdvd : ∀ i, q ∣ l (χ i)) (hpos : ∀ i, 0 < l (χ (.castAdd t i)))
    (hneg : ∀ i, l (χ (.natAdd s i)) ≤ 0) {v : Fin (s + t) → T.P.rows fun i j ↦ antipode k (d j i)}
    (hv : ∀ i, v i ∈ weightRows r.hom _ (χ i))
    (hspan : ∀ ψ : Λ, ψ ≠ 0 → ∀ w ∈ weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ,
      ∃ a : Fin (s + t) → k,
        w - ∑ i, a i • p.homOverlap.mapRows (v i) ∈ LinearMap.range (T₀.cech _ 0))
    (hv₀ : ∀ i, p.homOverlap.mapRows (v i) ∉ LinearMap.range (T₀.cech _ 0))
    {δ : Fin s → nilpotentDerivations T₀.P}
    (hδ : ∀ i a, p.map ((weightDerivation r hd (hχ _) (hv (.castAdd t i))).1 a) =
      (δ i).1 (p.map a))
    {T' : TwoChartTorsor H C (MvPolynomial (Fin s) k)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k (MvPolynomial (Fin s) k)) T₀ T')
    {η : Fin s → nilpotentDerivations T'.P} (hη : ∀ i a, (η i).1 (j.map a) = j.map ((δ i).1 a)) :
    ∃ (m : ℕ) (S : AffineSpaceChart (chartFamilies H C) ⟨.of k (MvPolynomial (Fin s) k),
        T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩ m) (σ : ι → Scaling S.point)
        (κ : Fin m → T₀.P.rows fun i j ↦ antipode k (d j i)) (ω : Fin m → Λ),
      (∃ e : {i // 0 < S.weight i} ≃ Fin s, ∀ i : {i // 0 < S.weight i},
        ((chartFamilies H C).p.map S.slice).hom (S.coordinates.coord i) =
          (MvPolynomial.X (e i) : MvPolynomial (Fin s) k) ∧ ω i = χ (.castAdd t (e i)) ∧
            κ i = p.homOverlap.mapRows (v (.castAdd t (e i)))) ∧
      (∀ {z' : MvPolynomial (Fin s) k →ₐ[k] k} (_ : ∀ i, z' (.X i) = 0)
        (p' : TwoChartTorsor.Hom z' (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))) T₀),
        (∀ x, p'.map (j.map x) = x) → AreRowsAt hd S.coordinates (p'.comp S.slice.map) κ) ∧
      (∀ i, κ i ∈ weightRows r₀.hom _ (ω i)) ∧
      (∀ i, ω i ≠ 0 → κ i ∉ LinearMap.range (T₀.cech _ 0)) ∧ (∀ i, q * S.weight i = l (ω i)) ∧
      (∀ ν : Λ →+ ℤ, HasReductionDegrees P.torus ν U₀ (w := S.point)
        (Ideal.span (S.coordinates.coord '' {i | ν (ω i) ≠ 0}))) ∧
      (∀ j j', (σ j).Commutes (σ j')) ∧
      ∀ j i, S.coordinates.coord i ∈ (σ j).functionWeight (l' j (ω i)) := by
  -- the tactics below are faster without the long statement
  refine by_contra fun h₀ ↦ ?_
  have hdc := (isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hd).transpose_antipode
  obtain ⟨⟨N, cm, σ, hcm, hσ, -, htop⟩, -, ⟨μ, hμ⟩, hH⟩ := hG.exists_representation
  obtain ⟨E, ⟨i⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin (s + t)) B))
  choose ξ hξ using fun l ↦ exists_nilpotentDerivation i.homOverlap
    (weightDerivation r hd (hχ l) (hv l))
  obtain ⟨a, haX, haC, ha, -⟩ := exists_scaling_twist r hd hσ hcm hμ htop hχ hv i hξ
  obtain ⟨f, hf, hf₀, hf₁⟩ := exists_mem_smoothIdeal_twist hG hd hz r r₀ hpu hu hχ hv hspan i hξ
    (s := fun j : Option ι ↦ a (j.elim l l')) (fun _ _ ↦ ha _ _) (fun _ i ↦ ⟨_, haX _ i⟩)
    fun _ ↦ haC _
  obtain ⟨γ, hγ⟩ := exists_hom_specialize p hδ i hξ j hη
  let w : ChartFamily H C := ⟨.of k (MvPolynomial (Fin (s + t)) B),
    E.twist (paramWord (List.ofFn fun i ↦ (.X i, ξ i)))⟩
  let a₀ : ChartFamily H C := ⟨.of k (MvPolynomial (Fin s) k),
    T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩
  let g : w ⟶ a₀ := ⟨CommAlgCat.ofHom (MvPolynomial.specialize z s t), γ⟩
  obtain ⟨c', hc₀, hc₁⟩ := c.exists_mvPolynomial (s + t)
  obtain ⟨W, hW₀, hW⟩ : ∃ W : Fin (m + (s + t)) → ℤ, (∀ i, W (.castAdd (s + t) i) = 0) ∧
      ∀ i, q * W (.natAdd m i) = l (χ i) :=
    ⟨Fin.append 0 fun i ↦ l (χ i) / q, fun i ↦ Fin.append_left _ _ i, fun i ↦ by
      rw [Fin.append_right, Int.mul_ediv_cancel' (hdvd i)]⟩
  have hW₁ (i) : 0 < W (.natAdd m (.castAdd t i)) := pos_of_mul_pos_right (hW _ ▸ hpos i) hq.le
  have hW₂ (i) : W (.natAdd m (.natAdd s i)) ≤ 0 := nonpos_of_mul_nonpos_right (hW _ ▸ hneg i) hq
  obtain ⟨e, he⟩ := Fin.exists_equiv_of_pos (fun i ↦ (hW₀ i).le) hW₁ hW₂
  have hcoord (i : {i // 0 < W i}) : MvPolynomial.specialize z s t (c'.coord i) = .X (e i) := by
    rw [he, hc₁, MvPolynomial.specialize_X_castAdd]
  have hker : RingHom.ker (MvPolynomial.specialize z s t) =
      Ideal.span (c'.coord '' {i | W i ≤ 0}) := by
    refine (MvPolynomial.ker_specialize hz s t).trans (congrArg Ideal.span (Set.ext fun y ↦
      ⟨?_, ?_⟩))
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [⟨_, (hW₀ i).le, hc₀ i⟩, ⟨_, hW₂ i, hc₁ _⟩]
    · rintro ⟨i, hi, rfl⟩
      induction i using Fin.addCases with
      | left i => exact .inl ⟨i, (hc₀ i).symm⟩
      | right i =>
        induction i using Fin.addCases with
        | left i => exact absurd hi (hW₁ i).not_ge
        | right i => exact .inr ⟨i, (hc₁ _).symm⟩
  have : Algebra.Smooth B (MvPolynomial (Fin (s + t)) B) := ⟨inferInstance, inferInstance⟩
  have hR : Algebra.Smooth k (MvPolynomial (Fin (s + t)) B) := .comp k B _
  have : Algebra.FormallySmooth k w.base := hR.1
  obtain ⟨S, m', _, hS, hmS, -, hcS, hsc⟩ := AffineSpaceChart.exists_of_away
    (Y := chartFamilies H C) (w := w) (a := a₀) hR c' (weight := W) g hker (by
      refine (congrArg (fun f ↦ Function.Bijective (MvPolynomial.aeval (R := k) f))
        (funext hcoord)).mpr ?_
      have h : MvPolynomial.aeval (fun i ↦ .X (e i)) = MvPolynomial.rename (R := k) e :=
        MvPolynomial.algHom_ext fun i ↦ by simp
      exact h ▸ (MvPolynomial.renameEquiv k e).bijective)
    (specialize_eq_one hz γ hpos (haX l) (haC l) (hf₀ none) hf₁) fun w' m e hm ↦
      hasInfinitesimalLifting_of_mem_smoothIdeal (a := w) hμ hf m e hm
  subst hS
  choose τ hτ using fun j ↦ hsc (a (l' j)) (hf₀ (some j))
  obtain ⟨κ, q₀, hq₀, hκ, hκ₀, hκ₁⟩ := exists_areRowsAt hG hd hdc r r₀ hpu i hξ hc₀ hc₁
  refine h₀ ⟨_, S, τ, κ, Fin.append 0 χ, ⟨e, fun i ↦ ⟨?_, ?_, ?_⟩⟩, fun {z'} hz' p' hp' ↦ ?_,
    fun i ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_, fun ν ↦ ?_,
    fun j j' ↦ (ha _ _).of_epi m' (hτ j) (hτ j'),
    fun j i ↦ hcS i ▸ Scaling.map_mem_functionWeight (hτ j) ?_⟩
  · have h := congrArg (fun g : w ⟶ a₀ ↦ ((chartFamilies H C).p.map g).hom (c'.coord i)) hmS
    exact (congrArg _ (hcS i).symm).trans (h.trans (hcoord i))
  · rw [he, Fin.append_right]
  · rw [he, hκ₁]
  · -- the member at the origin is that of the family with all parameters
    have h₁ : z'.comp (MvPolynomial.specialize z s t) = MvPolynomial.aevalTower z 0 := by
      have hz₀ (i) : z (c.coord i) = 0 :=
        (hz ▸ Ideal.subset_span ⟨i, rfl⟩ : c.coord i ∈ RingHom.ker z)
      exact MvPolynomial.eq_aevalTower_zero hz (fun i ↦ by simp [hz₀])
        fun i ↦ by induction i using Fin.addCases with | left i => simp [hz'] | right i => simp
    have h₂ : p'.map.comp γ.map = q₀.map := i.homOverlap.algHom_ext
      (fun a ↦ (congrArg p'.map (hγ a)).trans ((hp' _).trans (hq₀ a).symm)) fun b ↦
        ((p'.comp γ).map_algebraMap b).trans ((congrArg (fun f ↦ algebraMap _ T₀.P
          (Algebra.TensorProduct.map f (AlgHom.id k C.A) b)) h₁).trans (q₀.map_algebraMap b).symm)
    exact hκ.map m'.map hcS fun a ↦
      (congrArg (fun g : w ⟶ a₀ ↦ p'.map (g.map.map a)) hmS).trans (DFunLike.congr_fun h₂ a)
  · induction i using Fin.addCases with
    | left i => simpa using hκ₀ i
    | right i => simpa [hκ₁] using map_mem_weightRows (u := u.homOverlap) hpu.comp (hv i)
  · induction i using Fin.addCases with
    | left i => simp at hi
    | right i => exact hκ₁ i ▸ hv₀ i
  · induction i using Fin.addCases with
    | left i => simp [hW₀]
    | right i => simpa using hW i
  · refine (hasReductionDegrees_twist hd r u hχ hv i hξ ν).map m' ?_
    rw [Ideal.map_span, Set.image_image, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Ideal.subset_span ⟨.natAdd m j, by simpa using hj,
      (hcS _).symm.trans (congrArg _ (hc₁ j))⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Pi.zero_apply, map_zero, hc₀]
      exact haC _ _
    | right i =>
      rw [Fin.append_right, hc₁]
      exact haX _ i

end Split

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom) [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [IsAddTorsionFree Λ] (hG : IsReductive k H) {P : BorelTorus k H Λ}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k} (r₀ : FamilyAlong P.torus T₀ U₀)

include hG in
omit [IsAddTorsionFree Λ] in
/-- A torsor induced from a torus torsor lies in a family of such torsors over a smooth domain, and
the torus torsors are submersive. -/
theorem exists_inducedFamily :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (m : ℕ)
      (c : CoordinateSystem k B (Fin m)) (z : B →ₐ[k] k) (T : TwoChartTorsor H C.toTwoChartCurve B)
      (U : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve B) (r : FamilyAlong P.torus T U)
      (p : TwoChartTorsor.Hom z T T₀) (u : TwoChartTorsor.Hom z U U₀), Algebra.Smooth k B ∧
        RingHom.ker z = Ideal.span (Set.range c.coord) ∧ IsSubmersiveAt u ∧ r.Commutes r₀ p u := by
  obtain ⟨⟨N, cm, σ, hcm, hσ, -, htop⟩, -, ⟨μ, hμ⟩, -⟩ := hG.exists_representation
  obtain ⟨B, _, _, _, m, c, z, U, u, hB, hz, hu, -⟩ := exists_injective_torusChart C U₀
  obtain ⟨T, ⟨r⟩⟩ := LanglandsSpectral.exists_familyAlong
    (P.torus : H →ₐc[k] AddMonoidAlgebra k Λ) hσ hcm hμ htop U
  obtain ⟨p, hp⟩ := r.exists_hom r₀ hσ hcm hμ htop u
  exact ⟨B, _, inferInstance, _, m, c, z, T, U, r, p, u, hB, hz, hu, hp⟩

variable {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG in
/-- **The chart around a family of exponentials**: a torsor induced from a torus torsor, twisted by
the exponentials of rows of positive weights, lies in a smooth chart of the prestack of families.
The weights are divided by a number that divides the weights of all rows, and the multiplicative
group acts through any finite number of cocharacters. At the origin, for every map of the family to
the torsor there, the classes of the coordinates are those of rows. -/
theorem exists_familyChart (l : Λ →+ ℤ) {ι : Type*} [Finite ι] (l' : ι → Λ →+ ℤ) {q : ℤ}
    (hq : 0 < q)
    (hdvd : ∀ ψ : Λ, weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ ≠ ⊥ → q ∣ l ψ) {r : ℕ}
    {χ : Fin r → Λ} (hχ : ∀ i, 0 < l (χ i)) (hdvd₀ : ∀ i, q ∣ l (χ i)) (hχ₀ : ∀ i, χ i ≠ 0)
    {v : Fin r → T₀.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ i, v i ∈ weightRows r₀.hom _ (χ i))
    (hspan : ∀ ψ : Λ, 0 < l ψ → ∀ w ∈ weightRows r₀.hom _ ψ, ∃ a : Fin r → k,
      w - ∑ i, a i • v i ∈ LinearMap.range (T₀.cech _ 0))
    (hv₀ : ∀ i, v i ∉ LinearMap.range (T₀.cech _ 0))
    {T' : TwoChartTorsor H C.toTwoChartCurve (MvPolynomial (Fin r) k)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k)) T₀ T')
    {η : Fin r → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r₀ hd (hχ₀ i) (hv i)).1 a)) :
    ∃ (m : ℕ) (S : AffineSpaceChart (chartFamilies H C.toTwoChartCurve)
        ⟨.of k (MvPolynomial (Fin r) k), T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))⟩ m)
        (σ : ι → Scaling S.point) (κ : Fin m → T₀.P.rows fun i j ↦ antipode k (d j i))
        (ω : Fin m → Λ),
      (∃ e : {i // 0 < S.weight i} ≃ Fin r, ∀ i : {i // 0 < S.weight i},
        ((chartFamilies H C.toTwoChartCurve).p.map S.slice).hom (S.coordinates.coord i) =
          (MvPolynomial.X (e i) : MvPolynomial (Fin r) k) ∧ ω i = χ (e i) ∧ κ i = v (e i)) ∧
      (∀ {z : MvPolynomial (Fin r) k →ₐ[k] k} (_ : ∀ i, z (.X i) = 0)
        (p : TwoChartTorsor.Hom z (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))) T₀),
        (∀ x, p.map (j.map x) = x) → AreRowsAt hd S.coordinates (p.comp S.slice.map) κ) ∧
      (∀ i, κ i ∈ weightRows r₀.hom _ (ω i)) ∧
      (∀ i, ω i ≠ 0 → κ i ∉ LinearMap.range (T₀.cech _ 0)) ∧ (∀ i, q * S.weight i = l (ω i)) ∧
      (∀ ν : Λ →+ ℤ, HasReductionDegrees P.torus ν U₀ (w := S.point)
        (Ideal.span (S.coordinates.coord '' {i | ν (ω i) ≠ 0}))) ∧
      (∀ j j', (σ j).Commutes (σ j')) ∧
      ∀ j i, S.coordinates.coord i ∈ (σ j).functionWeight (l' j (ω i)) := by
  -- the tactics below are faster without the long statement
  refine by_contra fun h₀ ↦ ?_
  have hdc := (isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hd).transpose_antipode
  obtain ⟨B, _, _, _, m₀, c, z, T, U, rT, p, u, hB, hz, hu, hp⟩ := exists_inducedFamily C hG r₀
  obtain ⟨s, χ', x, hχ', hx, hpx, hpx₀, hspan'⟩ := exists_rows_span hp hdc l hdvd hv hspan
  obtain ⟨m, S, σ, κ, ω, ⟨e, he⟩, hκ⟩ := exists_chart_of_isSubmersiveAt hG hd c hz rT r₀ hp hu l l'
    hq (χ := Fin.append χ χ')
    (fun i ↦ by
      induction i using Fin.addCases with
      | left i => simpa using hχ₀ i
      | right i => simpa using (hχ' i).1)
    (fun i ↦ by
      induction i using Fin.addCases with
      | left i => simpa using hdvd₀ i
      | right i => simpa using (hχ' i).2.2)
    (fun i ↦ by simpa using hχ i) (fun i ↦ by simpa using (hχ' i).2.1) hx hspan'
    (fun i ↦ by
      induction i using Fin.addCases with
      | left i => exact hpx i ▸ hv₀ i
      | right i => exact hpx₀ i)
    (δ := fun i ↦ weightDerivation r₀ hd (hχ₀ i) (hv i)) (fun i a ↦
      (apply_adjointDerivation hd p.homOverlap _ a).trans (by rw [hpx]; rfl)) j hη
  refine h₀ ⟨m, S, σ, κ, ω, ⟨e, fun i ↦ ?_⟩, hκ⟩
  obtain ⟨h₁, h₂, h₃⟩ := he i
  exact ⟨h₁, h₂.trans (Fin.append_left _ _ _), h₃.trans (hpx _)⟩

end SatakeTheory.CoarseFunctor
