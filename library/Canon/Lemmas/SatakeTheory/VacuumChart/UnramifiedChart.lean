import Canon.Lemmas.ClassicalLanglands.LocalFrame.Slice
import Canon.Lemmas.ClassicalLanglands.LocalFrame.SubspaceSmooth
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceChart
import Canon.Lemmas.SatakeTheory.VacuumChart.SmoothFamily
import Canon.Lemmas.SatakeTheory.VacuumChart.SubmersiveLifting
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusLifts
import Canon.Lemmas.SatakeTheory.VacuumChart.TrivialDeformation

/-!
# Unramified charts around torsors

A family of torsors with coordinates is submersive at a member if the Kodaira–Spencer classes of the
coordinate fields span the first cohomology of the adjoint bundle there, and unramified if they are
independent. So every torsor of a connected reductive group has a smooth chart around it that is
unramified, with as many coordinates as the torsor has deformations: in a submersive family the
coordinates whose classes are a basis are kept, and the others vanish.

## Main results

* `SatakeTheory.CoarseFunctor.AreRowsAt.isSubmersiveAt`
* `SatakeTheory.CoarseFunctor.AreRowsAt.isUnramifiedAt`
* `SatakeTheory.CoarseFunctor.exists_sliceChart_family`: **unramified charts**.
-/

noncomputable section

open TensorProduct CategoryTheory
open HopfAlgebra (PointDerivation adjointCoact antipode IsReductive)
open ClassicalLanglands.BunG DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (chartFamilies ChartFamily)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} {r n : ℕ} {b : Module.Basis (Fin r) k (PointDerivation k H)}
  {d : Fin r → Fin r → H} {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  {T₀ : TwoChartTorsor H C k} {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}

/-- Some of finitely many vectors that span a quotient of a space are a basis of it. -/
theorem exists_equiv_sum_basis {V : Type*} [AddCommGroup V] [Module k V] (N : Submodule k V) {m : ℕ}
    {v : Fin m → V} (hv : ∀ w, ∃ a : Fin m → k, w - ∑ i, a i • v i ∈ N) :
    ∃ (τ : Type) (_ : Finite τ) (e : Fin m ≃ Fin (Module.finrank k (V ⧸ N)) ⊕ τ),
      (∀ w, ∃ a : Fin (Module.finrank k (V ⧸ N)) → k, w - ∑ i, a i • v (e.symm (.inl i)) ∈ N) ∧
        ∀ a : Fin (Module.finrank k (V ⧸ N)) → k, ∑ i, a i • v (e.symm (.inl i)) ∈ N → a = 0 := by
  classical
  obtain ⟨ι, a, ha, hs, hli⟩ := exists_linearIndependent' k (N.mkQ ∘ v)
  have : Finite ι := .of_injective a ha
  have := Fintype.ofFinite ι
  let β := Module.Basis.mk hli (hs ▸ fun q _ ↦ by
    obtain ⟨w, rfl⟩ := N.mkQ_surjective q
    obtain ⟨a, ha⟩ := hv w
    rw [show N.mkQ w = _ from (Submodule.Quotient.eq N).2 ha, ← N.mkQ_apply, map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ N.mkQ.map_smul (a i) (v i) ▸
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let σ : ι ≃ Fin (Module.finrank k (V ⧸ N)) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis β).symm
  let e := (((σ.symm.trans (Equiv.ofInjective a ha)).sumCongr
    (.refl ((Set.range a)ᶜ : Set (Fin m)))).trans (Equiv.Set.sumCompl _)).symm
  have he (i) : N.mkQ (v (e.symm (.inl i))) = β.reindex σ i := by simp [e, β]
  have hsum (a : Fin (Module.finrank k (V ⧸ N)) → k) :
      N.mkQ (∑ i, a i • v (e.symm (.inl i))) = ∑ i, a i • β.reindex σ i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (N.mkQ.map_smul _ _).trans (congrArg _ (he i))
  refine ⟨_, inferInstance, e, fun w ↦ ⟨(β.reindex σ).repr (N.mkQ w), ?_⟩, fun a ha ↦ ?_⟩
  · exact (Submodule.Quotient.eq N).1 (((β.reindex σ).sum_repr _).symm.trans (hsum _).symm)
  · exact funext (Fintype.linearIndependent_iff.1 (β.reindex σ).linearIndependent a
      ((hsum a).symm.trans ((Submodule.Quotient.mk_eq_zero N).2 ha)))

section Submersive

variable {R : Type u} [CommRing R] [Algebra k R] {c : CoordinateSystem k R (Fin n)}
  {T : TwoChartTorsor H C R} {z : R →ₐ[k] k} {p : TwoChartTorsor.Hom z T T₀}

/-- The classes of the coordinate fields span the first cohomology if a family is submersive. -/
theorem AreRowsAt.exists_sub_sum_mem (h : AreRowsAt hd c p κ) (hp : IsSubmersiveAt p)
    (w : T₀.P.rows fun i j ↦ antipode k (d j i)) :
    ∃ a : Fin n → k, w - ∑ i, a i • κ i ∈ LinearMap.range (T₀.cech _ 0) := by
  obtain ⟨D, e₀, e₁, he, hew⟩ := hp _ (adjointDerivation T₀.P hd w).2
  obtain ⟨y, hy⟩ := he.exists_sum_add_cech p h
  have hz : Function.Surjective z := fun x ↦ ⟨algebraMap k R x, z.commutes x⟩
  have key : w = ∑ l, z (D (c.coord l)) • κ l + T₀.cech _ 0 y := by
    refine (adjointDerivation T₀.P hd).injective (Subtype.ext (LinearMap.ext fun x ↦ ?_))
    obtain ⟨a, rfl⟩ := p.homOverlap.surjective (TwoChartTorsor.surjective_map_id hz _) x
    exact (hew a).symm.trans (hy a)
  exact ⟨_, y, (sub_eq_iff_eq_add'.2 key).symm⟩

/-- **A family is submersive at a member** where the classes of the coordinate fields span the first
cohomology. -/
theorem AreRowsAt.isSubmersiveAt (h : AreRowsAt hd c p κ)
    (hκ : ∀ w, ∃ a : Fin n → k, w - ∑ i, a i • κ i ∈ LinearMap.range (T₀.cech _ 0)) :
    IsSubmersiveAt p := by
  intro η hη
  obtain ⟨w, hw⟩ := (adjointDerivation T₀.P hd).surjective ⟨η, hη⟩
  obtain ⟨a, y, hy⟩ := hκ w
  choose e₀ e₁ he hκ using h
  have hz : Function.Surjective z := fun x ↦ ⟨algebraMap k R x, z.commutes x⟩
  obtain ⟨f₀, f₁, hf, hfy⟩ := exists_extendChartLifts_cech hd hz p y
  refine ⟨_, _, _, (ExtendChartLifts.sum Finset.univ fun l ↦
    (he l).smul (algebraMap k R (a l))).add hf, fun x ↦ ?_⟩
  let L : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] T₀.P := LinearMap.applyₗ (p.map x) ∘ₗ
    (verticalDerivations T₀.P).subtype ∘ₗ (adjointDerivation T₀.P hd).toLinearMap
  have hL : η (p.map x) = L w := by
    show _ = (adjointDerivation T₀.P hd w).1 (p.map x)
    rw [hw]
  have hs (l) : p.map (paramHom T.P (algebraMap k R (a l)) * (e₀ l x - e₁ l x)) =
      a l • L (κ l) := by
    rw [map_mul, show p.map (paramHom T.P (algebraMap k R (a l))) = _ from
      p.homOverlap.apply_paramHom _, z.commutes, hκ]
    exact (congrArg (· * _) (paramHom_algebraMap T₀.P (a l))).trans (Algebra.smul_def _ _).symm
  have hfy' : p.map (f₀ x - f₁ x) = L (T₀.cech _ 0 y) := hfy x
  rw [hL, ← add_sub_cancel (∑ i, a i • κ i) w, ← hy, map_add, ← hfy', map_sum]
  simp only [map_smul, ← hs]
  rw [LinearMap.add_apply, LinearMap.add_apply, add_sub_add_comm, map_add, LinearMap.sum_apply,
    LinearMap.sum_apply, ← Finset.sum_sub_distrib, map_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun l _ ↦ congrArg p.map (mul_sub _ _ _).symm)

end Submersive

/-- **A family is unramified at a member** where the classes of the coordinate fields are
independent. -/
theorem AreRowsAt.isUnramifiedAt {w : ChartFamily H C} {c : CoordinateSystem k w.base (Fin n)}
    {g : w ⟶ (⟨.of k k, T₀⟩ : ChartFamily H C)} (h : AreRowsAt hd c g.map κ)
    (hκ : ∀ a : Fin n → k, ∑ i, a i • κ i ∈ LinearMap.range (T₀.cech _ 0) → a = 0) :
    IsUnramifiedAt (X := chartFamilies H C) g := by
  refine isUnramifiedAt_of_deformation fun E s q hqs φ F hF x ↦ ?_
  have h₀ := congrFun (hκ _ (sum_smul_mem_range_cech_of_hom c g.map h hqs F hF))
  let : Algebra w.base k := g.base.hom.toRingHom.toAlgebra
  have : IsScalarTower k w.base k := .of_algebraMap_eq fun x ↦ (g.base.hom.commutes x).symm
  have hφ (x) : (φ x).fst = g.base.hom x := DFunLike.congr_fun hF.1 x
  let D : Derivation k w.base k := .mk'
    ((TrivSqZeroExt.sndHom k k).restrictScalars k ∘ₗ φ.toLinearMap) fun x y ↦ by
      show (φ (x * y)).snd = g.base.hom x * (φ y).snd + g.base.hom y * (φ x).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hφ, hφ]
      simp [mul_comm]
  exact DFunLike.congr_fun (c.derivation_ext (d := D) (e := 0) h₀) x

/-- **Coordinate subspaces**: the classes of the other coordinate fields stay the same. -/
theorem AreRowsAt.exists_quotient {R : Type u} [CommRing R] [Algebra k R] {m : ℕ}
    {c : CoordinateSystem k R (Fin m)} {T : TwoChartTorsor H C R} {z : R →ₐ[k] k}
    {p : TwoChartTorsor.Hom z T T₀} {κ : Fin m → T₀.P.rows fun i j ↦ antipode k (d j i)}
    (h : AreRowsAt hd c p κ) (hz : RingHom.ker z = Ideal.span (Set.range c.coord)) {τ : Type*}
    (e : Fin m ≃ Fin n ⊕ τ) :
    ∃ (z' : R ⧸ (c.reindex e).subspaceIdeal →ₐ[k] k)
      (T' : TwoChartTorsor H C (R ⧸ (c.reindex e).subspaceIdeal))
      (p' : TwoChartTorsor.Hom z' T' T₀),
      RingHom.ker z' = Ideal.span (Set.range (c.reindex e).quotient.coord) ∧
        AreRowsAt hd (c.reindex e).quotient p' fun i ↦ κ (e.symm (.inl i)) := by
  have hz₀ (i) : z (c.coord i) = 0 := hz.ge (Ideal.subset_span ⟨i, rfl⟩)
  have hI : (c.reindex e).subspaceIdeal ≤ RingHom.ker z := Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact hz₀ _)
  obtain ⟨z', hz'⟩ : ∃ z' : R ⧸ (c.reindex e).subspaceIdeal →ₐ[k] k,
      ∀ x, z' (Ideal.Quotient.mk _ x) = z x :=
    ⟨Ideal.Quotient.liftₐ _ z hI, fun _ ↦ rfl⟩
  obtain ⟨T', ⟨f⟩⟩ := T.exists_hom (Ideal.Quotient.mkₐ k (c.reindex e).subspaceIdeal)
  obtain ⟨p', hp'⟩ := f.exists_agrees_factor (χ := z') (AlgHom.ext hz') p
  refine ⟨z', T', p', le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.2 ?_), fun i ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h₁ : x ∈ Ideal.span (Set.range c.coord) := hz ▸ (hz' x).symm.trans hx
    refine Ideal.span_le.2 ?_ (Ideal.map_span (Ideal.Quotient.mk (c.reindex e).subspaceIdeal) _ ▸
      Ideal.mem_map_of_mem _ h₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, rfl⟩ := e.symm.surjective i
    obtain j | j := j
    · exact Ideal.subset_span ⟨j, rfl⟩
    · exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩) :
        Ideal.Quotient.mk (c.reindex e).subspaceIdeal _ = 0) ▸ zero_mem _
  · rintro _ ⟨i, rfl⟩
    exact (hz' _).trans (hz₀ _)
  obtain ⟨e₀, e₁, he, hea⟩ := h (e.symm (.inl i))
  rw [← c.deriv_reindex] at he
  obtain ⟨e₀', e₁', he', h₀, h₁⟩ := he.exists_extend f (D' := (c.reindex e).quotient.deriv i)
    fun x ↦ (c.reindex e).deriv_quotient_mk i x
  refine ⟨e₀', e₁', he', fun a ↦ ?_⟩
  obtain ⟨a, rfl⟩ := f.homOverlap.surjective
    (TwoChartTorsor.surjective_map_id Ideal.Quotient.mk_surjective _) a
  have hpa (a) : p'.map (f.map a) = p.map a := DFunLike.congr_fun hp'.2.2.2 a
  refine (congrArg p'.map (congrArg₂ (· - ·) (h₀ a) (h₁ a))).trans ?_
  rw [← map_sub, hpa, hea]
  exact congrArg _ (hpa a).symm

/-- **The chart of a submersive family** around a member. -/
theorem AreRowsAt.exists_affineSpaceChart [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {w : ChartFamily H C} [Algebra.Smooth k w.base]
    {c : CoordinateSystem k w.base (Fin n)} {g : w ⟶ (⟨.of k k, T₀⟩ : ChartFamily H C)}
    (h : AreRowsAt hd c g.map κ) (hg : RingHom.ker g.base.hom = Ideal.span (Set.range c.coord))
    (hκ : ∀ w, ∃ a : Fin n → k, w - ∑ i, a i • κ i ∈ LinearMap.range (T₀.cech _ 0)) :
    ∃ S : AffineSpaceChart (chartFamilies H C) ⟨.of k k, T₀⟩ n, (∀ i, S.weight i = 0) ∧
      AreRowsAt hd S.coordinates S.slice.map κ := by
  obtain ⟨f, hf, hf₁⟩ := (h.isSubmersiveAt hκ).exists_mem_smoothIdeal fun a ↦
    ⟨algebraMap k w.base a, g.base.hom.commutes a⟩
  have hbij (φ : MvPolynomial {i : Fin n // (0 : ℤ) < 0} k →ₐ[k] k) : Function.Bijective φ := by
    have : IsEmpty {i : Fin n // (0 : ℤ) < 0} := ⟨fun i ↦ lt_irrefl _ i.2⟩
    rw [show φ = (MvPolynomial.isEmptyAlgEquiv k _).toAlgHom from
      MvPolynomial.algHom_ext fun i ↦ isEmptyElim i]
    exact AlgEquiv.bijective _
  obtain ⟨S, m, _, hS, hmS, -, hc, -⟩ := AffineSpaceChart.exists_of_away (Y := chartFamilies H C)
    (w := w) (a := (⟨.of k k, T₀⟩ : ChartFamily H C)) ‹_› c (weight := 0) g
    (hg.trans (congrArg Ideal.span (Set.image_univ.symm.trans (congrArg (c.coord '' ·)
      (Set.eq_univ_of_forall fun _ ↦ le_refl (0 : ℤ)).symm)))) (hbij _) hf₁ fun w' m e hm ↦
      hasInfinitesimalLifting_of_mem_smoothIdeal (a := w) hμ hf m e hm
  exact ⟨S, fun i ↦ congrFun hS i, h.map m.map hc fun a ↦
    congrArg (fun g : w ⟶ (⟨.of k k, T₀⟩ : ChartFamily H C) ↦ g.map.map a) hmS⟩

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH in
/-- **Every torsor has an unramified smooth chart around it**, with as many coordinates as
deformations. -/
theorem exists_sliceChart_family
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (T : TwoChartTorsor H C k) :
    ∃ S : AffineSpaceChart (chartFamilies H C) ⟨.of k k, T⟩ (Module.finrank k
        (T.P.rows (fun i j ↦ antipode k (d j i)) ⧸ LinearMap.range (T.cech _ 0))),
      (∀ i, S.weight i = 0) ∧ IsUnramifiedAt (X := chartFamilies H C) S.slice := by
  obtain ⟨B, _, _, m, c, z, U, p, hB, hz, hp⟩ := exists_submersiveFamily hH T
  obtain ⟨-, -, ⟨μ, hμ⟩, _⟩ := hH.exists_representation
  -- the classes of the coordinate fields
  obtain ⟨κ, hκ⟩ : ∃ κ, AreRowsAt hd c p κ := by
    choose e₀ e₁ he using fun i ↦ exists_extendChartLifts hμ U (c.deriv i)
    choose v hv using fun i ↦ (adjointDerivation U.P hd).surjective ⟨_, (he i).sub_mem⟩
    exact ⟨fun i ↦ p.homOverlap.mapRows (v i), fun i ↦ ⟨_, _, he i, fun a ↦
      (congrArg (fun η ↦ p.map (η.1 a)) (hv i)).symm.trans
        (apply_adjointDerivation hd p.homOverlap (v i) a)⟩⟩
  obtain ⟨τ, _, e, hspan, hind⟩ := exists_equiv_sum_basis _ (hκ.exists_sub_sum_mem hp)
  -- the other coordinates vanish
  obtain ⟨z', U', p', hz', hκ'⟩ := hκ.exists_quotient hz e
  have := (c.reindex e).smooth_quotient_subspaceIdeal
  obtain ⟨S, hS, hκS⟩ := AreRowsAt.exists_affineSpaceChart hμ
    (w := (⟨.of k (B ⧸ (c.reindex e).subspaceIdeal), U'⟩ : ChartFamily H C))
    (g := ⟨CommAlgCat.ofHom z', p'⟩) hκ' hz' hspan
  exact ⟨S, hS, hκS.isUnramifiedAt hind⟩

end SatakeTheory.CoarseFunctor
