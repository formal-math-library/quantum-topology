import Canon.Lemmas.LanglandsSatake.Graph.SectionChart
import Canon.Lemmas.LanglandsStatement.Satake.FrameChartPoints
import Canon.Lemmas.SatakeTheory.PointWindow.RationalLoops
import Canon.Lemmas.SatakeTheory.PointWindow.ReducedLoops

/-!
# Points of the level come from loops locally

Near the point of a loop of level `N` every point, with values in a reduced algebra, of a closed
part of a lattice ambient whose closed points are points of loops of level `N` is the point of a
loop of this level over that algebra.

## Main results

* `SatakeTheory.OneLabel.exists_chart_loops`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra MvPolynomial
open LaurentSeries (mapCoeffAlgHom coeff_mapCoeffAlgHom)
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

section Polar

variable {k : Type u} [Field k]

theorem order_nonpos_of_mem_polarSubalgebra {u : k⸨X⸩} (hu : u ∈ polarSubalgebra k) :
    u.order ≤ 0 := by
  by_contra! h
  have h0 : u ≠ 0 := by
    rintro rfl
    simp at h
  exact h0 (HahnSeries.coeff_order_eq_zero.1 (hu _ h))

/-- The invertible elements of `k[t⁻¹]` are constants. -/
theorem exists_eq_C_of_mul_eq_one {u v : k⸨X⸩} (hu : u ∈ polarSubalgebra k)
    (hv : v ∈ polarSubalgebra k) (h : u * v = 1) : ∃ c : k, c ≠ 0 ∧ u = HahnSeries.C c := by
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hv0 : v ≠ 0 := right_ne_zero_of_mul_eq_one h
  have ho := HahnSeries.order_mul hu0 hv0
  rw [h, HahnSeries.order_one] at ho
  have h1 := order_nonpos_of_mem_polarSubalgebra hu
  have h2 := order_nonpos_of_mem_polarSubalgebra hv
  have e := eq_C_coeff_zero hu fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  refine ⟨u.coeff 0, fun h0 => hu0 ?_, e⟩
  rw [e, h0, map_zero]

theorem det_mem_of_forall {A : Type*} [CommRing A] [Algebra k A] (S : Subalgebra k A) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) A} (hM : ∀ a b, M a b ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => Subalgebra.zsmul_mem _ (prod_mem fun i _ => hM _ _) _

end Polar

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N b : ℕ}

/-- Loops of a level have all higher ones. -/
theorem HasLevel.mono {R : Type u} [CommRing R] [Algebra k R] {g : LoopGroup k H R}
    (hg : HasLevel ρ N g) (h : N ≤ b) : HasLevel ρ b g :=
  ⟨fun j a c i hi => hg.1 j a c i (by omega), fun j a c i hi => hg.2 j a c i (by omega)⟩

variable [IsAlgClosed k] {μ : H →ₗ[k] k} {g : LoopGroup k H k}

/-- **Near the point of a loop the points of the level come from loops.** -/
theorem exists_chart_loops (hμ : RightComodule.IsNormalizedIntegral μ) (hg : ρ.IsBounded N g)
    (hN : N ≤ b) {T : Set (ρ.latticeAmbient b k).left} (hT : IsClosed T)
    (hTg : T ∩ closedPoints _ ⊆ ρ.loopClosedPoint b '' {g | ρ.IsBounded N g}) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A)
      (c : Spec (.of A) ⟶ (ρ.latticeAmbient b k).left), IsOpenImmersion c ∧
      c ≫ (ρ.latticeAmbient b k).hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) ∧
      ρ.loopClosedPoint b g ∈ Set.range c ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] [_root_.IsReduced R] (φ : A →ₐ[k] R),
        Set.range (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c) ⊆ T →
          ∃ (y : LoopGroup k H R) (hy : HasLevel ρ N y),
            windowPoint (hy.mono hN) = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c := by
  classical
  choose J₀ hJ₀ G hW hB using fun j =>
    exists_adaptedFrame (isCompl_window_oppositeClasses ρ (g := g) (b := b) j hg hN)
  let d : ρ.AmbientDim b := fun j => ⟨_, ρ.finrank_window_lt b g j⟩
  let J : ∀ j, Fin (d j) → ρ.Slots j b := J₀
  have hJ : ∀ j, Function.Injective (J j) := hJ₀
  have hwin0 : ∀ j, ρ.window b g j = Submodule.span k
      (Set.range (ρ.pointMatrix J 0 j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row) :=
    fun j => window_eq_span_pointMatrix_zero ρ J G j (hW j)
  let c := ρ.frameChart b k hJ G
  refine ⟨ChartRing ρ J, inferInstance, inferInstance, c, inferInstance, ρ.frameChart_hom b k hJ G,
    ⟨_, ((ρ.loopClosedPoint_eq_frameChart_iff hJ G g 0).2 hwin0).symm⟩, fun R _ _ _ φ hφ => ?_⟩
  -- the functions on the closed part
  let T' : Set (PrimeSpectrum (ChartRing ρ J)) := c ⁻¹' T
  have hT' : IsClosed T' := hT.preimage c.continuous
  let I := PrimeSpectrum.vanishingIdeal T'
  let R₀ := ChartRing ρ J ⧸ I
  have : _root_.IsReduced R₀ :=
    (Ideal.isRadical_iff_quotient_reduced I).1 (PrimeSpectrum.isRadical_vanishingIdeal T')
  let m : ChartRing ρ J →ₐ[k] R₀ := Ideal.Quotient.mkₐ k I
  have hm : Function.Surjective m := Ideal.Quotient.mkₐ_surjective k I
  have : Algebra.FiniteType k R₀ := .of_surjective m hm
  let x (ψ : R₀ →ₐ[k] k) : Grassmannian.ProductVariables J → k := fun p => ψ (m (X p))
  have hx (ψ : R₀ →ₐ[k] k) : ψ.comp m = aeval (x ψ) := aeval_unique (ψ.comp m)
  have hxe (ψ : R₀ →ₐ[k] k) (r) : eval (x ψ) r = ψ (m r) :=
    (DFunLike.congr_fun (hx ψ) r).symm
  have hmem (ψ : R₀ →ₐ[k] k) : pointToPoint (x ψ) ∈ T' := by
    rw [← hT'.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    intro r hr
    refine (MvPolynomial.mem_vanishingIdeal_singleton_iff (x ψ) r).2 ?_
    rw [← hx, AlgHom.comp_apply, show m r = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]
  have := jacobsonSpace_latticeAmbient ρ (N := b)
  have hloop (ψ : R₀ →ₐ[k] k) : ∃ γ : LoopGroup k H k, ρ.IsBounded N γ ∧
      ∀ j, ρ.window b γ j = Submodule.span k (Set.range (ρ.pointMatrix J (x ψ) j *
        (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row) := by
    have hc : pointToPoint (x ψ) ∈ c ⁻¹' closedPoints _ := by
      rw [c.isOpenEmbedding.preimage_closedPoints]
      exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
        (inferInstanceAs (vanishingIdeal k {x ψ}).IsMaximal)
    obtain ⟨γ, hγ, e⟩ := hTg ⟨hmem ψ, hc⟩
    exact ⟨γ, hγ, (ρ.loopClosedPoint_eq_frameChart_iff hJ G γ (x ψ)).1 e⟩
  choose γ hγ hγw using hloop
  choose y _ hyN hpol hyw hcol _ using fun ψ =>
    exists_loop_sectionRow ρ J G hg hN hμ hJ hB (x ψ) (hγ ψ) (hγw ψ)
  have hval (ψ : R₀ →ₐ[k] k) (j a b e) : ψ (m (columnCoefficient ρ J G j hg hN a b e)) =
      (ρ.matrix (y ψ) j a b).coeff e := (hxe ψ _).symm.trans (hcol ψ j a b e)
  have hlow {j} {a b} {e : ℤ} (he : e < -N) :
      m (columnCoefficient ρ J G j hg hN a b e) = 0 := eq_of_forall_algHom (k := k) fun ψ => by
    rw [hval, map_zero]
    exact (hyN ψ j a b e he).1
  let M (j : Fin ρ.count) : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) R₀⸨X⸩ := Matrix.of fun a b =>
    HahnSeries.ofSuppBddBelow (fun e => m (columnCoefficient ρ J G j hg hN a b e))
      ⟨-N, fun e he => not_lt.1 fun h => he (hlow h)⟩
  have hM (ψ : R₀ →ₐ[k] k) (j) : (M j).map (mapCoeffAlgHom ψ) = ρ.matrix (y ψ) j := by
    refine Matrix.ext fun a b => HahnSeries.ext (funext fun e => ?_)
    exact hval ψ j a b e
  have hu (j) : IsUnit (M j).det := by
    refine isUnit_of_forall_eq_C_mul (d := (ρ.matrix g j).det)
      (left_ne_zero_of_mul_eq_one (b := (ρ.matrix g⁻¹ j).det) ?_) fun ψ => ?_
    · rw [← Matrix.det_mul, matrix_mul_inv, Matrix.det_one]
    · obtain ⟨c, hc, e⟩ := exists_eq_C_of_mul_eq_one
        (det_mem_of_forall _ fun a b => (hpol ψ j a b).1)
        (det_mem_of_forall _ fun a b => (hpol ψ j a b).2)
        (by rw [← Matrix.det_mul, matrix_mul_inv, Matrix.det_one])
      refine ⟨c, hc, ?_⟩
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hM, ← e, mul_comm, ← Matrix.det_mul, ← matrix_mul,
        mul_inv_cancel_left]
  obtain ⟨g₀, hg₀⟩ := exists_loop_of_values hM hu
  have hlev : HasLevel ρ N g₀ := hasLevel_of_forall fun ψ => by
    rw [hg₀]
    exact hasLevel_iff_isBounded.2 (hyN ψ)
  have hwin : Spec.map (CommRingCat.ofHom m.toRingHom) ≫ c = windowPoint (hlev.mono hN) := by
    refine eq_windowPoint_of_forall (hlev.mono hN) ?_ fun ψ => ?_
    · rw [Category.assoc, ρ.frameChart_hom, ← Spec.map_comp]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) m.comp_algebraMap
    · obtain ⟨J', hJ'⟩ := ρ.exists_minor_pointMatrix_mul hJ G (x ψ)
      rw [windowPoint_eq_loopPoint ((hlev.mono hN).map ψ), hg₀,
        (ρ.loopPoint_left_eq_ambientPoint_iff hJ' (y ψ)).2 fun j => (hyw ψ j).trans (hγw ψ j),
        ← ρ.map_aeval_frameChart hJ G (x ψ) hJ', ← hx,
        ← Category.assoc, ← Spec.map_comp]
      rfl
  have hI : ∀ r ∈ I, φ r = 0 := fun r hr => IsReduced.eq_zero _ <|
    nilpotent_iff_mem_prime.2 fun q hq =>
      (PrimeSpectrum.mem_vanishingIdeal _ _).1 hr _ (hφ ⟨(⟨q, hq⟩ : PrimeSpectrum R), rfl⟩)
  let φ' : R₀ →ₐ[k] R := Ideal.Quotient.liftₐ I φ hI
  refine ⟨_, hlev.map φ', (map_windowPoint (hlev.mono hN) φ').symm.trans ?_⟩
  rw [← hwin, ← Category.assoc, ← Spec.map_comp]
  rfl

end SatakeTheory.OneLabel

end
