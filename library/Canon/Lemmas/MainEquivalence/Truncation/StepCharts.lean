import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Cover
import Canon.Lemmas.MainEquivalence.Contraction.ChartVariables
import Canon.Lemmas.MainEquivalence.Covectors.SmoothLocal
import Canon.Lemmas.MainEquivalence.Truncation.ShrunkChart
import Canon.Lemmas.Unicity.Density
import Mathlib.RingTheory.Smooth.Flat

/-!
# The charts of a contracting step

Let smooth charts of a prestack in groupoids reach all of its points. A class of charts then reaches
the points of an open part if it does so at rational points. If an open part is the union of another
one and of zero sections of contracting charts, its points are reached from charts in the smaller
part and from contracting charts with coordinates on their bases.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_smooth_of_rational`: rational points suffice.
* `DerivedGeometry.ClassicalPrestack.IsContractingStep.exists_smooth`: the charts of a step.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- Smooth maps of points are open on spectra. -/
theorem isOpenMap_comap_of_smooth {t d : X.obj} {m : t ⟶ d}
    (hm : (X.p.map m).hom.toRingHom.Smooth) :
    IsOpenMap (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) := by
  let := (X.p.map m).hom.toRingHom.toAlgebra
  have : Algebra.Smooth (X.p.obj t) (X.p.obj d) := hm
  have : Module.Flat (X.p.obj t) (X.p.obj d) := inferInstance
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

/-- Smooth maps of points have base changes. -/
theorem exists_smooth_pushout {t b d : X.obj} (n : t ⟶ b) {m : t ⟶ d}
    (hm : (X.p.map m).hom.toRingHom.Smooth) {p : PrimeSpectrum (X.p.obj b)}
    (hp : PrimeSpectrum.comap (X.p.map n).hom.toRingHom p ∈
      Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom)) :
    ∃ (b' : X.obj) (m' : b ⟶ b') (_ : d ⟶ b'), (X.p.map m').hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m').hom.toRingHom) := by
  let R := X.p.obj t
  let A := X.p.obj b
  let D := X.p.obj d
  let : Algebra R A := (X.p.map n).hom.toRingHom.toAlgebra
  let : Algebra R D := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun r => ((X.p.map n).hom.commutes r).symm
  have : IsScalarTower k R D := .of_algebraMap_eq fun r => ((X.p.map m).hom.commutes r).symm
  have : Algebra.Smooth R D := hm
  obtain ⟨q, hq⟩ := hp
  obtain ⟨z, hz, -⟩ := AlgebraicGeometry.exists_prime_tensorProduct (R := R) p q hq.symm
  obtain ⟨b', m', e, hm'⟩ := X.exists_lift_iso b
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[R] D))
  obtain ⟨g, -, -⟩ := X.exists_factor m (n ≫ m') (CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeRight : D →ₐ[R] A ⊗[R] D).restrictScalars k) ≫ e.hom) (by
      rw [Functor.map_comp, hm', ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ e.hom) (CommAlgCat.hom_ext (AlgHom.ext fun r => ?_))
      change algebraMap R A r ⊗ₜ[R] (1 : D) = (1 : A) ⊗ₜ[R] algebraMap R D r
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])
  have he : (X.p.map m').hom.toRingHom = (CommAlgCat.algEquivOfIso e).toRingEquiv.toRingHom.comp
      (algebraMap A (A ⊗[R] D)) := by
    rw [hm']
    rfl
  refine ⟨b', m', g, he ▸ (RingHom.smooth_algebraMap.2 inferInstance).comp
    (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective),
    PrimeSpectrum.comap (CommAlgCat.algEquivOfIso e).symm.toRingEquiv.toRingHom z, ?_⟩
  rw [he, ← PrimeSpectrum.comap_comp_apply, ← hz]
  exact congrArg (PrimeSpectrum.comap · z) (RingHom.ext fun a =>
    (CommAlgCat.algEquivOfIso e).symm_apply_apply _)

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

variable [IsAlgClosed k] {Q V : ObjectProperty X.obj} (hV : X.IsOpenPart V)
  (hX : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)), ∃ (t b : X.obj) (m : x ⟶ b) (_ : t ⟶ b),
    (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
        Algebra.Smooth k (X.p.obj t) ∧ X.HasInfinitesimalLifting t)

include hV hX

/-- **Charts are found at rational points.** -/
theorem exists_smooth_of_rational
    (hQ : ∀ (t v : X.obj) (f : t ⟶ v), Algebra.Smooth k (X.p.obj t) →
      X.HasInfinitesimalLifting t → Function.Bijective (algebraMap k (X.p.obj v)) → V v →
        ∃ (w d : X.obj) (m : t ⟶ d) (_ : w ⟶ d) (g : d ⟶ v),
          (X.p.map m).hom.toRingHom.Smooth ∧ m ≫ g = f ∧ Q w)
    {x : X.obj} (hx : V x) (p : PrimeSpectrum (X.p.obj x)) :
    ∃ (w b : X.obj) (m : x ⟶ b) (_ : w ⟶ b), (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧ Q w := by
  obtain ⟨t, b, m₀, n₀, hm₀, ⟨p, rfl⟩, ht, ht'⟩ := hX x p
  let G : Set (PrimeSpectrum (X.p.obj t)) := {q | ∃ (w d : X.obj) (m : t ⟶ d) (_ : w ⟶ d),
    (X.p.map m).hom.toRingHom.Smooth ∧
      q ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧ Q w}
  have hG : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun q ⟨w, d, m, n, hm, hq, hw⟩ => ?_
    exact Filter.mem_of_superset ((isOpenMap_comap_of_smooth hm).isOpen_range.mem_nhds hq)
      fun r hr => ⟨w, d, m, n, hm, hr, hw⟩
  obtain ⟨I, hI⟩ := hV.exists_ideal t
  have hVG : (PrimeSpectrum.zeroLocus (I : Set (X.p.obj t)))ᶜ ⊆ G := by
    by_contra h
    have : IsJacobsonRing (X.p.obj t) := isJacobsonRing_of_finiteType (A := k)
    obtain ⟨v, ⟨hv, hvG⟩, hv'⟩ := nonempty_inter_closedPoints (Set.not_subset.1 h)
      ((PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.isLocallyClosed.inter
        hG.isClosed_compl.isLocallyClosed)
    have : v.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal v).1 hv'
    obtain ⟨σ, hσ⟩ := Unicity.exists_algHom_ker_eq (k := k) v.asIdeal
    obtain ⟨y, f, e, hf⟩ := X.exists_lift_iso t (CommAlgCat.ofHom σ)
    have hy : Function.Bijective (algebraMap k (X.p.obj y)) :=
      (funext fun r => (CommAlgCat.algEquivOfIso e).commutes r :
        ⇑(CommAlgCat.algEquivOfIso e) = algebraMap k (X.p.obj y)) ▸
          (CommAlgCat.algEquivOfIso e).bijective
    have hVy : V y := by
      obtain ⟨s, hs, hsv⟩ := Set.not_subset.1 hv
      refine (hI y f).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs) ?_)
      rw [hf]
      exact (isUnit_iff_ne_zero.2 fun h => hsv (hσ ▸ h : s ∈ v.asIdeal)).map e.hom.hom
    obtain ⟨w, d, m, n, g, hm, rfl, hw⟩ := hQ t y f ht ht' hy hVy
    refine hvG ⟨w, d, m, n, hm, ⟨PrimeSpectrum.comap (X.p.map g ≫ e.inv).hom.toRingHom ⊥, ?_⟩, hw⟩
    have hσ' : X.p.map m ≫ X.p.map g ≫ e.inv = CommAlgCat.ofHom σ := by
      rw [← Category.assoc, ← Functor.map_comp, hf, Category.assoc, e.hom_inv_id, Category.comp_id]
    refine PrimeSpectrum.ext (Eq.trans ?_ hσ)
    exact congrArg (fun f : X.p.obj t ⟶ .of k k => RingHom.ker f.hom) hσ'
  obtain ⟨w, d, m, n, hm, hq, hw⟩ := hVG (a := PrimeSpectrum.comap (X.p.map n₀).hom.toRingHom p)
    fun h => p.2.ne_top (top_le_iff.1
      ((hI b n₀).1 (hV.of_hom m₀ hx) ▸ Ideal.map_le_iff_le_comap.2 h))
  obtain ⟨b', m', g', hm', z, rfl⟩ := exists_smooth_pushout n₀ hm hq
  refine ⟨w, b', m₀ ≫ m', n ≫ g', ?_, ⟨z, ?_⟩, hw⟩
  · rw [Functor.map_comp]
    exact hm₀.comp hm'
  · rw [Functor.map_comp]
    rfl

omit hV

/-- **The charts of a contracting step.** Its points are reached from smooth charts in the smaller
part and from contracting charts with coordinates on their bases. -/
theorem IsContractingStep.exists_smooth {U : ObjectProperty X.obj} (h : X.IsContractingStep U V)
    (hU : X.IsOpenPart U) (hV : X.IsOpenPart V)
    (hp : ∀ {a b : X.obj}, X.HasInfinitesimalLifting a → X.HasInfinitesimalLifting b →
      Algebra.Smooth k (X.p.obj a) → Algebra.Smooth k (X.p.obj b) → HaveSmoothCoproduct a b)
    {x : X.obj} (hx : V x) (p : PrimeSpectrum (X.p.obj x)) :
    ∃ (w b : X.obj) (m : x ⟶ b) (_ : w ⟶ b), (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
      Algebra.Smooth k (X.p.obj w) ∧ X.HasInfinitesimalLifting w ∧ V w ∧
      (U w ∨ ∃ (c : X.ContractingChart) (d : ℕ), Nonempty (CoordinateSystem k c.base (Fin d)) ∧
        c.point = w ∧
          ∀ (y : X.obj) (f : c.point ⟶ y), U y ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤) := by
  refine exists_smooth_of_rational hV hX (fun t v f ht ht' hv hv' => ?_) hx p
  have hv₀ : IsField (X.p.obj v) := (RingEquiv.ofBijective _ hv).symm.toMulEquiv.isField
    (Field.toIsField k)
  by_cases hUv : U v
  · obtain ⟨I, hI⟩ := hU.exists_ideal t
    obtain ⟨s, hs, hsv⟩ : ∃ s ∈ I, IsUnit ((X.p.map f).hom s) := by
      let := hv₀.toField
      by_contra! h
      have h₁ : I.map (X.p.map f).hom ≤ ⊥ := Ideal.map_le_iff_le_comap.2 fun s hs =>
        not_not.1 (mt isUnit_iff_ne_zero.2 (h s hs))
      rw [(hI v f).1 hUv] at h₁
      exact one_ne_zero (h₁ trivial : (1 : X.p.obj v) ∈ (⊥ : Ideal _))
    obtain ⟨d, m, e, hm⟩ := X.exists_lift_iso t
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj t) (Localization.Away s)))
    obtain ⟨g, -, hg⟩ := X.exists_factor m f (e.inv ≫ CommAlgCat.ofHom
      (IsLocalization.liftAlgHom (M := .powers s) (f := (X.p.map f).hom) (by
        rintro ⟨_, n, rfl⟩
        exact map_pow (X.p.map f).hom s n ▸ hsv.pow n))) (by
      rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
      ext r
      exact (IsLocalization.lift_eq _ r).symm)
    have hm' : (X.p.map m).hom.toRingHom = (CommAlgCat.algEquivOfIso e).toRingEquiv.toRingHom.comp
        (algebraMap _ (Localization.Away s)) := by
      rw [hm]
      rfl
    have hms : (X.p.map m).hom.toRingHom.Smooth :=
      hm' ▸ (RingHom.smooth_algebraMap.2 (.of_isLocalization_Away s)).comp
        (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
    have hd : U d := (hI d m).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs) (by
      rw [hm]
      exact (IsLocalization.Away.algebraMap_isUnit s).map e.hom.hom))
    exact ⟨d, d, m, 𝟙 d, g, hms, hg, smooth_of_smooth_map hms, ht'.away m s e hm, h.le _ hd,
      .inl hd⟩
  · obtain ⟨c, hc, ⟨g⟩, hcU⟩ := h.exists_chart v hv hv' hUv
    obtain ⟨c', j, g', d, hd, -, hz⟩ := c.exists_coordinates g hv₀
    obtain ⟨b, m, n, hb, hm, -⟩ := hp ht' c'.hasInfinitesimalLifting ht c'.smooth_point
    obtain ⟨u, ⟨hu, -⟩, -⟩ := hb f g'
    refine ⟨c'.point, b, m, n, u, hm, hu, c'.smooth_point, c'.hasInfinitesimalLifting,
      hV.of_hom j hc, .inr ⟨c', d, hd, rfl, fun y f => (hcU y (j ≫ f)).trans ?_⟩⟩
    rw [hz, Ideal.map_mapₐ, Functor.map_comp]
    rfl

end DerivedGeometry.ClassicalPrestack

end
