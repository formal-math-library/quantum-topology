import Canon.Lemmas.MainEquivalence.Coefficients.FrameInjectives
import Canon.Lemmas.MainEquivalence.Coefficients.InjectiveCocycles
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Maps from the trivial connection

Let `K` be a complex of modules over operators with a frame, whose lifts are the derivatives
`∂₁, …, ∂ₙ` in some coordinates and one more operator `∂`. If the dimension of the cohomology of `K`
in each degree `i` is at most `i - e`, and that of the part killed by `∂` is less, then maps from
the trivial connection to `K` vanish up to the degree `e + n`.

## Main results

* `DifferentialFrame.eq_zero_of_dimension`: the vanishing.
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial DimensionBound

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  {k σ : Type*} [Field k] [CharZero k] [Fintype σ] {x : MvPolynomial σ k →+* D} {l : σ → Fin n}
  {s : Fin n} (hl : Function.Injective l) (hs : ∀ i, i = s ∨ i ∈ Set.range l) (hls : ∀ j, l j ≠ s)
  (hx : ∀ j p, Φ.op (l j) * x p = x p * Φ.op (l j) + x (pderiv j p))
  (hxs : ∀ p, Commute (Φ.op s) (x p))
  {N : ModuleCat.{u} D} {ν : N} (hgen : Function.Bijective fun r : R => Φ.coeff r • ν)
  (hop : ∀ i, Φ.op i • ν = 0) {e : ℤ} [HasDerivedCategory.{u} (ModuleCat.{u} D)]

include hl hs hls hx hxs hgen hop in
/-- The vanishing for a complex of injective modules. -/
theorem eq_zero_of_injective {I : CochainComplex (ModuleCat.{u} D) ℤ} [I.IsKInjective]
    [∀ i, Injective (I.X i)]
    (h₁ : ∀ (i : ℤ) (T : Finset σ), i < e + T.card →
      IsKilled (fun i j => (I.d i j).hom) (fun _ => ⊤) (polynomials x T) i)
    (h₂ : ∀ (i : ℤ) (T : Finset σ), i ≤ e + T.card → ∀ v : I.X i, (∀ j, (I.d i j).hom v = 0) →
      Φ.op s • v = 0 → ∃ p ∈ polynomials x T, ∃ u, (I.d (i - 1) i).hom u = p • v)
    {i : ℤ} (hi : i ≤ e + Fintype.card σ)
    (φ : (DerivedCategory.singleFunctor _ 0).obj N ⟶ (DerivedCategory.Q.obj I)⟦i⟧) : φ = 0 := by
  let d (i j : ℤ) : I.X i →ₗ[D] I.X j := (I.d i j).hom
  let N₀ : ∀ i, AddSubgroup (I.X i) := kernel (fun _ => ⊤) (Φ.op s)
  have hd₀ (i j : ℤ) (h : i + 1 ≠ j) : d i j = 0 := congrArg ModuleCat.Hom.hom (I.shape i j h)
  have hd (h i j : ℤ) (u : I.X h) : d i j (d h i u) = 0 :=
    congrArg (fun φ => φ.hom u) (I.d_comp_d h i j)
  have hsurj (U : Finset σ) (m : σ) (hm : m ∉ U) (i : ℤ) (w : I.X i)
      (hw : w ∈ kernels N₀ (fun j => Φ.op (l j)) U i) :
      ∃ w' ∈ kernels N₀ (fun j => Φ.op (l j)) U i,
        Φ.op (l m) • w' = w := by
    obtain ⟨w', h, h'⟩ := Φ.exists_op_smul_eq (J := I.X i) (U := insert s (l '' U)) (m := l m) (by
      rintro (h | ⟨j, hj, h⟩)
      · exact hls m h
      · exact hm (hl h ▸ hj)) (w := w) (by
      rintro _ (rfl | ⟨j, hj, rfl⟩)
      · exact hw.1.2
      · exact hw.2 j hj)
    exact ⟨w', ⟨⟨trivial, h s (Or.inl rfl)⟩, fun j hj => h _ (Or.inr ⟨j, hj, rfl⟩)⟩, h'⟩
  have key (i : ℤ) (T : Finset σ) (hi : i < e + 1 + T.card) :
      IsKilled d N₀ (polynomials x T) i := by
    refine IsKilled.kernel hd₀ hd (fun _ _ _ _ => trivial) ?_ (fun _ _ _ _ _ => trivial) ?_
      (fun _ _ _ => trivial) (fun i w _ => ?_) (fun v _ hv hsv => ?_) (h₁ (i - 1) T (by omega))
    · rintro _ ⟨p, hp, hpT, rfl⟩ _ ⟨q, hq, hqT, rfl⟩
      classical
      exact ⟨p * q, mul_ne_zero hp hq, (vars_mul p q).trans (Finset.union_subset hpT hqT),
        map_mul x p q⟩
    · rintro _ ⟨p, hp, hpT, rfl⟩
      exact hxs p
    · obtain ⟨w', -, h⟩ := Φ.exists_op_smul_eq (J := I.X i) (U := ∅) (m := s) (w := w)
        (Set.notMem_empty s) fun j hj => hj.elim
      exact ⟨w', trivial, h⟩
    · obtain ⟨p, hp, u, hu⟩ := h₂ i T (by omega) v hv hsv
      exact ⟨p, hp, u, trivial, hu⟩
  refine DerivedCategory.eq_zero_of_isKInjective (fun f hf => ?_) φ
  have hfν (i : Fin n) : Φ.op i • f.hom ν = 0 := by
    rw [← map_smul, hop, map_zero]
  have hdf (j : ℤ) : d i j (f.hom ν) = 0 := by
    by_cases hj : i + 1 = j
    · subst hj
      exact congrArg (fun φ => φ.hom ν) hf
    · exact congrArg (fun φ => φ (f.hom ν)) (hd₀ i j hj)
  obtain ⟨u, ⟨-, hsu⟩, hlu, hu⟩ := exists_eq_d (d := d) (N := N₀) (a := fun j => Φ.op (l j))
    (e := e + 1) hd₀ hd
    (fun i j v hv => ⟨trivial, (map_smul (d i j) _ _).symm.trans ((congrArg _ hv.2).trans
      (map_zero _))⟩)
    (fun p i v hv => ⟨trivial, by
      change Φ.op s • x p • v = 0
      rw [smul_smul, (hxs p).eq, mul_smul, (show Φ.op s • v = 0 from hv.2), smul_zero]⟩)
    (fun j i v hv => ⟨trivial, by
      change Φ.op s • Φ.op (l j) • v = 0
      rw [smul_smul, (Φ.op_commute s (l j)).eq, mul_smul, (show Φ.op s • v = 0 from hv.2),
        smul_zero]⟩)
    (fun _ _ => Φ.op_commute _ _) hx hsurj key (i := i) (by omega) (v := f.hom ν)
    ⟨trivial, hfν s⟩ hdf fun j => hfν (l j)
  obtain ⟨g, hg⟩ := Φ.exists_hom_of_op_smul_eq_zero hgen hop (u := u) fun i => by
    obtain rfl | ⟨j, rfl⟩ := hs i
    exacts [hsu, hlu j]
  refine ⟨g, ModuleCat.hom_ext (LinearMap.ext fun y => ?_)⟩
  obtain ⟨r, rfl⟩ := hgen.2 y
  change d (i - 1) i (g.hom (Φ.coeff r • ν)) = f.hom (Φ.coeff r • ν)
  rw [map_smul, map_smul, map_smul, hg, hu]

include hl hs hls hx hxs hgen hop in
/-- **The dimension bound for maps from the trivial connection.** -/
theorem eq_zero_of_dimension {K : DerivedCategory (ModuleCat.{u} D)}
    (h₁ : ∀ (i : ℤ) (T : Finset σ), i < e + T.card →
      ∀ v : (DerivedCategory.homologyFunctor (ModuleCat.{u} D) i).obj K,
        ∃ p ∈ polynomials x T, p • v = 0)
    (h₂ : ∀ (i : ℤ) (T : Finset σ), i ≤ e + T.card →
      ∀ v : (DerivedCategory.homologyFunctor (ModuleCat.{u} D) i).obj K, Φ.op s • v = 0 →
        ∃ p ∈ polynomials x T, p • v = 0)
    {i : ℤ} (hi : i ≤ e + Fintype.card σ)
    (φ : (DerivedCategory.singleFunctor _ 0).obj N ⟶ K⟦i⟧) : φ = 0 := by
  have : K.IsGE e := (K.isGE_iff e).2 fun i hi => by
    refine ModuleCat.isZero_of_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun v => ?_)
    obtain ⟨_, ⟨p, hp, hpT, rfl⟩, h⟩ := h₁ i ∅ (by simpa using hi) v
    rw [vars_eq_empty_iff_eq_C.1 (Finset.subset_empty.1 hpT)] at hp h
    have h' : x (C (MvPolynomial.coeff 0 p)⁻¹) • x (C (MvPolynomial.coeff 0 p)) • v = 0 := by
      rw [h, smul_zero]
    rwa [smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ fun h => hp (by rw [h, C_0]), C_1, map_one,
      one_smul] at h'
  obtain ⟨K', _, ⟨a⟩⟩ := K.exists_iso_Q_obj_of_isGE e
  obtain ⟨I, b, _, _, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K' e
  have := CochainComplex.isKInjective_of_injective I e
  let c : K ≅ DerivedCategory.Q.obj I := a ≪≫ asIso (DerivedCategory.Q.map b)
  let E (i : ℤ) : (DerivedCategory.homologyFunctor (ModuleCat.{u} D) i).obj K ≃ₗ[D]
      I.homology i := ((DerivedCategory.homologyFunctor _ i).mapIso c ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app I).toLinearEquiv
  have hE (i : ℤ) (h : I.homology i) (p : D) : p • (E i).symm h = 0 ↔ p • h = 0 :=
    (Iff.of_eq (congrArg (· = 0) ((E i).symm.map_smul p h).symm)).trans (E i).symm.map_eq_zero_iff
  suffices φ ≫ (shiftFunctor _ i).map c.hom = 0 by
    rwa [← cancel_mono ((shiftFunctor _ i).map c.hom), Limits.zero_comp]
  refine Φ.eq_zero_of_injective hl hs hls hx hxs hgen hop (fun i T hi v _ hv => ?_)
    (fun i T hi v hv hsv => ?_) hi _
  · obtain ⟨h, hh⟩ := I.exists_class (hv (i + 1))
    obtain ⟨p, hp, hpv⟩ := h₁ i T hi ((E i).symm h)
    obtain ⟨u, hu⟩ := (hh p).1 ((hE i h p).1 hpv)
    exact ⟨p, hp, u, trivial, hu⟩
  · obtain ⟨h, hh⟩ := I.exists_class (hv (i + 1))
    obtain ⟨p, hp, hpv⟩ := h₂ i T hi ((E i).symm h)
      ((hE i h _).2 ((hh _).2 ⟨0, by rw [map_zero, hsv]⟩))
    obtain ⟨u, hu⟩ := (hh p).1 ((hE i h p).1 hpv)
    exact ⟨p, hp, u, hu⟩

end DifferentialFrame

end
