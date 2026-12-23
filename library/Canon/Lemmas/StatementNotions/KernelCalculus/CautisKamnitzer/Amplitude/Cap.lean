/-
The transform of the sheaf of a cap keeps sheaves in their degree.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.ConvolutionCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Subfamily
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Composite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingBases
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistInverse
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.Exactness
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransformAmplitude

/-!
# The transform of the sheaf of a cap keeps sheaves in their degree

The correspondence of a cap is flat over the shorter chains and a closed subscheme of the longer
ones: on an intersection of their charts the shorter chain is determined by the longer one and
lies in the charts cut out by functions of it, which cover.  So pullback from the shorter chains
followed by the tensor product with the sheaf of the cap has cohomology in degree zero alone, and
so has its pushforward.

## Main results

* `KernelCalculus.CautisKamnitzer.flat_tot_capSheaf`
* `KernelCalculus.CautisKamnitzer.exists_capCutting`,
  `KernelCalculus.CautisKamnitzer.cutsChart_capRel`
* `KernelCalculus.CautisKamnitzer.isZero_homology_fourierMukai_capSheaf`
-/

noncomputable section

open CategoryTheory CategoryTheory.Linear Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Chain

/-- An element that is invertible wherever another is divides a power of it modulo an ideal. -/
theorem exists_mul_sub_pow_mem {R : Type} [CommRing R] [Algebra ℂ R] (J : Ideal R) (x y : R)
    (h : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R →ₐ[ℂ] A), (∀ z ∈ J, φ z = 0) →
      IsUnit (φ y) → IsUnit (φ x)) :
    ∃ (p : R) (m : ℕ), x * p - y ^ m ∈ J := by
  let y' : R ⧸ J := Ideal.Quotient.mk J y
  let φ : R →ₐ[ℂ] Localization.Away y' :=
    (IsScalarTower.toAlgHom ℂ (R ⧸ J) (Localization.Away y')).comp (Ideal.Quotient.mkₐ ℂ J)
  have hu : IsUnit (algebraMap (R ⧸ J) (Localization.Away y') (Ideal.Quotient.mk J x)) :=
    h _ φ (fun z hz => by
      show algebraMap (R ⧸ J) (Localization.Away y') (Ideal.Quotient.mk J z) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hz, map_zero])
      (IsLocalization.Away.algebraMap_isUnit y')
  obtain ⟨_, ⟨m, rfl⟩, c, hc⟩ :=
    (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers y') (S := Localization.Away y')).1 hu
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨p, m, Ideal.Quotient.eq.1
    (((map_mul _ x p).trans hc.symm).trans (map_pow (Ideal.Quotient.mk J) y m).symm)⟩

section Shift

variable {P : Type} [Preorder P]

/-- A sheaf put in degree zero without a twist is that sheaf. -/
theorem nonempty_shiftedSheaf_zero_iso {X : GradedRingDiagram P} (M : X.Modules) :
    Nonempty (shiftedSheaf M 0 0 ≅ (DerivedCategory.singleFunctor X.Modules 0).obj M) :=
  ⟨((X.twist 0).mapDerivedCategorySingleFunctor 0).app M ≪≫
    (DerivedCategory.singleFunctor X.Modules 0).mapIso (twistZeroIso M)⟩

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram P}

/-- The degrees of the transform of a sheaf in degree `n` follow from those in degree zero. -/
theorem isZero_homology_fourierMukai_shiftedSheaf (K : (X.prod Y).Modules) (M : X.Modules)
    {n j : ℤ} (h : IsZero ((DerivedCategory.homologyFunctor Y.Modules (j - n)).obj
      (((fourierMukai X Y).obj ((DerivedCategory.singleFunctor _ 0).obj K)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj M)))) :
    IsZero ((DerivedCategory.homologyFunctor Y.Modules j).obj
      (((fourierMukai X Y).obj (shiftedSheaf K 0 0)).obj
        ((DerivedCategory.singleFunctor X.Modules n).obj M))) := by
  obtain ⟨e⟩ := nonempty_shiftedSheaf_zero_iso K
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor Y.Modules j).mapIso
    (((fourierMukai X Y).mapIso e).app _))
  exact isZero_homology_obj_single _ h

end Shift

variable {N a : ℕ} (ha : a ≤ N) (ha₂ : a + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (a + 1))

/-- The relation of the correspondence of a cap, the shorter chain first. -/
@[reducible]
def capFirstRel : ChainRelation N a N (a + 2) := fun _ _ M L => InCapCorrespondence i M L

/-- The ideal of the correspondence of a cap on a product of intersections of charts. -/
@[reducible] def capFirstIdeal (U : ChartSet a × ChartSet (a + 2)) :
    Ideal (((chartDiagram ha d w).prod (chartDiagram ha₂ d w)).ring U) :=
  locusIdeal ha ha₂ (capFirstRel i) U

include ha₂ in
/-- The correspondence of a cap is cut out by an ideal. -/
theorem exists_ideal_capFirstRel (A : Type) [CommRing A] (K : Chain A N a)
    (L : Chain A N (a + 2)) (s : Frame N a) (t : Frame N (a + 2)) (hK : K.IsFramedBy s)
    (hL : L.IsFramedBy t) : ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B),
      (∀ x ∈ I, φ x = 0) ↔ capFirstRel i B (K.map φ) (L.map φ) :=
  (fun _ _ => exists_ideal_capRel i ha₂ hK hL) s t

/-- The sheaf of a cap is on each open the functions on the correspondence. -/
theorem nonempty_tot_capSheaf_equiv (U : ChartSet a × ChartSet (a + 2)) :
    Nonempty (Tot (capSheaf ha d w ha₂ i) U ≃ₗ[((chartDiagram ha d w).prod
      (chartDiagram ha₂ d w)).ring U] ((chartDiagram ha d w).prod (chartDiagram ha₂ d w)).ring U ⧸
        capFirstIdeal ha ha₂ d w i U) := by
  obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis ha₂ d w i (U.2, U.2)
  have hc : HasComponents (X := (chartDiagram ha d w).prod (chartDiagram ha₂ d w))
      (locusIdeal ha ha₂ (capFirstRel i) U) := fun x hx k =>
    component_mem_locusIdeal d w (fun A B _ _ f K L h => h.map ha₂ f)
      (fun A _ u c hu M L h => ⟨fun k hk => by rw [member_scale, member_scale, h.1 k hk],
        fun k hk hk' => by
          rw [member_scale, member_scale, h.2 k hk hk', map_scaleEquiv_comap_shift hu]⟩) hx k
  exact ⟨((h.isTrivialisedBy_line.pullback (Map.snd (chartDiagram ha d w)
    (chartDiagram ha₂ d w)) (V := U)).isCyclicBy_restrictTo
      (locusIdeal ha ha₂ (capFirstRel i))
      (fun h x hx => res_mem_locusIdeal ha ha₂ _ h x hx) hc).totEquiv⟩

/-- **The sheaf of a cap is flat over the shorter chains.** -/
theorem flat_tot_capSheaf (U : ChartSet a × ChartSet (a + 2)) :
    Module.Flat ((chartDiagram ha d w).ring
        ((Map.fst (chartDiagram ha d w) (chartDiagram ha₂ d w)).base U))
      ((ModuleCat.restrictScalars ((Map.fst (chartDiagram ha d w)
        (chartDiagram ha₂ d w)).app U).toRingHom).obj
          ((totFunctor U).obj (capSheaf ha d w ha₂ i))) := by
  obtain ⟨e⟩ := nonempty_tot_capSheaf_equiv ha ha₂ d w i U
  obtain ⟨K, L, hB, hK, -⟩ :=
    exists_isLocusRing_locusIdeal (exists_ideal_capFirstRel ha₂ i) U
  let χ := (Ideal.Quotient.mkₐ ℂ (locusIdeal ha ha₂ (capFirstRel i) U)).comp
    (Algebra.TensorProduct.includeLeft :
      chartOverlap ha U.1 →ₐ[ℂ] chartOverlap ha U.1 ⊗[ℂ] chartOverlap ha₂ U.2)
  have hflat := flat_capRel_left (χ := χ) (Nat.le_of_lt_succ i.2) ha₂
    (nonempty_chartFrames ha U.1)
    (fun s hs => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨_, rfl⟩)
    (nonempty_chartFrames ha₂ U.2) (isUniversalFor_chartChain ha U.1) hB hK.symm
  let q : (chartDiagram ha d w).ring ((Map.fst (chartDiagram ha d w)
      (chartDiagram ha₂ d w)).base U) →+*
        ((chartDiagram ha d w).prod (chartDiagram ha₂ d w)).ring U ⧸
          capFirstIdeal ha ha₂ d w i U :=
    (Ideal.Quotient.mk _).comp
      ((Map.fst (chartDiagram ha d w) (chartDiagram ha₂ d w)).app U).toRingHom
  let := q.toAlgebra
  have : Module.Flat ((chartDiagram ha d w).ring ((Map.fst (chartDiagram ha d w)
      (chartDiagram ha₂ d w)).base U))
      (((chartDiagram ha d w).prod (chartDiagram ha₂ d w)).ring U ⧸
        capFirstIdeal ha ha₂ d w i U) :=
    (hflat : q.Flat)
  refine Module.Flat.of_linearEquiv
    (show _ ≃ₗ[(chartDiagram ha d w).ring ((Map.fst (chartDiagram ha d w)
      (chartDiagram ha₂ d w)).base U)] (((chartDiagram ha d w).prod (chartDiagram ha₂ d w)).ring U ⧸
        capFirstIdeal ha ha₂ d w i U) from { e.toAddEquiv with map_smul' := fun c x => ?_ })
  exact (e.map_smul _ x).trans (Algebra.smul_def _ _)

include ha₂ in
/-- **The shorter chain is read off the longer one**: on the correspondence the chart of a word of
the shorter chains is where a function of the longer chains is invertible, and these functions
cover the zeros of the equation of the cap. -/
theorem exists_capCutting (V : ChartSet (a + 2)) :
    ∃ (e : chartOverlap ha₂ V) (g : (Fin a → Fin 2) → chartOverlap ha₂ V),
      Ideal.span (Set.range g) ⊔ Ideal.span {e} = ⊤ ∧
      ∀ (U : ChartSet a) (A : Type) [CommRing A] [Algebra ℂ A]
        (φ : chartOverlap ha U ⊗[ℂ] chartOverlap ha₂ V →ₐ[ℂ] A),
        (∀ z ∈ locusIdeal ha ha₂ (capFirstRel i) (U, V), φ z = 0) →
          φ.comp Algebra.TensorProduct.includeRight e = 0 ∧
          ∀ k, ((chartChain ha U).map
              (φ.comp Algebra.TensorProduct.includeLeft).toRingHom).IsFramedBy (wordFrame ha k) ↔
            IsUnit (φ.comp Algebra.TensorProduct.includeRight (g k)) := by
  classical
  have hj : (i : ℕ) ≤ a := Nat.le_of_lt_succ i.2
  let P := chartOverlap ha₂ V
  obtain ⟨v, hv⟩ := V.2
  have hw : wordFrame ha₂ v ∈ chartFrames ha₂ V := Finset.mem_image_of_mem _ hv
  obtain ⟨e, he⟩ := exists_capDivisor ha₂ (show (i : ℕ) + 2 ≤ a + 2 by omega)
    (isUniversalFor_chartChain ha₂ V) hw
  let mk : P →ₐ[ℂ] P ⧸ Ideal.span {e} := Ideal.Quotient.mkₐ ℂ _
  let L := (chartChain ha₂ V).map mk.toRingHom
  have hle : (L.member ((i : ℕ) + 2)).map (shift _ N) ≤ L.member i :=
    (he _ mk).2 (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self e))
  obtain ⟨M₀, hM₀⟩ := CapRel.exists_left hj ha₂
    (L.member_eq_comap_of_le L (by omega) (by omega) (by omega) hle)
  obtain ⟨s₀, hs₀⟩ := hM₀.exists_frame_left ha₂
    (((isUniversalFor_chartChain ha₂ V).1 _ hw).map mk.toRingHom)
  obtain ⟨χ, hχ⟩ := exists_map_universalChain_eq hs₀
  have hframe (A : Type) [CommRing A] [Algebra ℂ A] (θ : (P ⧸ Ideal.span {e}) →ₐ[ℂ] A)
      (t : Frame N a) : (M₀.map θ.toRingHom).IsFramedBy t ↔ IsUnit (θ (χ (frameMinor s₀ t))) := by
    rw [← hχ, map_map]
    exact isFramedBy_map_universalChain_iff s₀ t (θ.comp χ)
  choose g hg using fun k : Fin a → Fin 2 =>
    Ideal.Quotient.mk_surjective (I := Ideal.span {e}) (χ (frameMinor s₀ (wordFrame ha k)))
  refine ⟨e, g, ?_, fun U A _ _ φ hφ => ?_⟩
  · have htop : Ideal.span ((fun t => χ (frameMinor s₀ t)) '' Set.range (wordFrame ha)) = ⊤ :=
      span_eq_top_of_isFramedBy_iff ha M₀ hframe fun u => ⟨_, wordFrame_restrict ha u⟩
    have hmap : (Ideal.span (Set.range g)).map (Ideal.Quotient.mk (Ideal.span {e})) = ⊤ := by
      rw [Ideal.map_span, ← htop, ← Set.range_comp, ← Set.range_comp]
      exact congrArg Ideal.span (congrArg Set.range (funext hg))
    have := congrArg (Ideal.comap (Ideal.Quotient.mk (Ideal.span {e}))) hmap
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.comap_top,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
  have hrel := (forall_mem_locusIdeal_iff (exists_ideal_capFirstRel ha₂ i) (U, V) φ).1 hφ
  let θ := φ.comp (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] chartOverlap ha U ⊗[ℂ] P)
  have hθe : θ e = 0 := (he A θ).1 (by
    rw [CapRel.mem hrel hj]
    exact Submodule.map_comap_le _ _)
  refine ⟨hθe, fun k => ?_⟩
  let θ₀ : (P ⧸ Ideal.span {e}) →ₐ[ℂ] A := Ideal.Quotient.liftₐ _ θ fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, hθe, mul_zero]
  have hL₀ : L.map θ₀.toRingHom = (chartChain ha₂ V).map θ.toRingHom :=
    (chartChain ha₂ V).map_map _ _
  have hM : M₀.map θ₀.toRingHom = (chartChain ha U).map
      (φ.comp Algebra.TensorProduct.includeLeft).toRingHom :=
    (hL₀ ▸ hM₀.map ha₂ θ₀.toRingHom :
      CapRel (i : ℕ) (M₀.map θ₀.toRingHom) ((chartChain ha₂ V).map θ.toRingHom)).left_unique
        hrel ha₂
  rw [← hM, hframe, ← hg]
  rfl

variable [LinearOrder (Fin a → Fin 2)]

/-- **The charts of the shorter chains are cut out of the correspondence by these functions.** -/
theorem cutsChart_capRel {V : ChartSet (a + 2)} (g : chartOverlap ha₂ V) (k : Fin a → Fin 2)
    (hg : ∀ (U : ChartSet a) (A : Type) [CommRing A] [Algebra ℂ A]
      (φ : chartOverlap ha U ⊗[ℂ] chartOverlap ha₂ V →ₐ[ℂ] A),
      (∀ z ∈ locusIdeal ha ha₂ (capFirstRel i) (U, V), φ z = 0) →
        (((chartChain ha U).map
            (φ.comp Algebra.TensorProduct.includeLeft).toRingHom).IsFramedBy (wordFrame ha k) ↔
          IsUnit (φ.comp Algebra.TensorProduct.includeRight g))) :
    CutsChart (X := chartDiagram ha d w) (Y := chartDiagram ha₂ d w)
      (capFirstIdeal ha ha₂ d w i) V g k := by
  intro S hS
  let : DecidableEq (Fin a → Fin 2) := LinearOrder.toDecidableEq
  obtain ⟨j, hjS⟩ := hS
  have hU : IsOverlapFamily (fun v : Fin a → Fin 2 => wordFrame (N := N) ha v)
      (fun S => chartChain ha (GradedRingDiagram.chartPos S)) := by
    refine ⟨wordFrame_injective ha, fun S hS => ?_⟩
    have h : chartFrames ha (GradedRingDiagram.chartPos S) = S.image (wordFrame ha) := by
      rw [GradedRingDiagram.chartPos_of_nonempty hS, chartFrames]
    exact h ▸ isUniversalFor_chartChain ha _
  let U₁ := GradedRingDiagram.chartPos S
  let r := overlapRatio hU S j k
  let l : chartOverlap ha U₁ →ₐ[ℂ] chartOverlap ha U₁ ⊗[ℂ] chartOverlap ha₂ V :=
    Algebra.TensorProduct.includeLeft
  have hiff (A : Type) [CommRing A] [Algebra ℂ A]
      (φ : chartOverlap ha U₁ ⊗[ℂ] chartOverlap ha₂ V →ₐ[ℂ] A)
      (hφ : ∀ z ∈ locusIdeal ha ha₂ (capFirstRel i) (U₁, V), φ z = 0) :
      IsUnit (φ.comp l r) ↔ IsUnit (φ.comp Algebra.TensorProduct.includeRight g) := by
    rw [← hg U₁ A φ hφ,
      show r = overlapHom hU hjS (frameMinor (wordFrame ha j) (wordFrame ha k)) from
        overlapRatio_of_mem hU hjS k]
    refine (isFramedBy_map_universalChain_iff (wordFrame ha j) (wordFrame ha k)
      ((φ.comp l).comp (overlapHom hU hjS))).symm.trans (iff_of_eq ?_)
    exact congrArg (fun M : Chain A N a => M.IsFramedBy (wordFrame ha k))
      (((universalChain (wordFrame ha j)).map_map (overlapHom hU hjS).toRingHom
        (φ.comp l).toRingHom).symm.trans (congrArg _ (map_overlapHom hU hjS)))
  have haway := isLocalizationAway_overlapRatio_image hU hjS (T := insert k S)
    (Finset.subset_insert k S) ({()} : Finset Unit) (fun _ => k) (by simp) (by simp)
    (map_chartRes ha (GradedRingDiagram.chartPos_mono ⟨j, hjS⟩ (Finset.subset_insert k S)))
  rw [Finset.prod_singleton] at haway
  let R := chartOverlap ha U₁ ⊗[ℂ] chartOverlap ha₂ V
  let r' : R := l r
  let g' : R := (Algebra.TensorProduct.includeRight :
    chartOverlap ha₂ V →ₐ[ℂ] chartOverlap ha U₁ ⊗[ℂ] chartOverlap ha₂ V) g
  have hp := exists_mul_sub_pow_mem (R := R) (locusIdeal ha ha₂ (capFirstRel i) (U₁, V)) r' g'
    fun A _ _ φ hφ => (hiff A φ hφ).2
  have hq := exists_mul_sub_pow_mem (R := R) (locusIdeal ha ha₂ (capFirstRel i) (U₁, V)) g' r'
    fun A _ _ φ hφ => (hiff A φ hφ).1
  exact ⟨r, haway, hp, hq⟩

/-- **The transform by the sheaf of a cap keeps a sheaf in its degree.** -/
theorem isZero_homology_fourierMukai_capSheaf (M : (chartDiagram ha d w).Modules)
    (hM : IsCoherent M) {n j : ℤ} (hj : j ≠ n) :
    IsZero ((DerivedCategory.homologyFunctor (chartDiagram ha₂ d w).Modules j).obj
      (((fourierMukai (chartDiagram ha d w) (chartDiagram ha₂ d w)).obj
        (shiftedSheaf (capSheaf ha d w ha₂ i) 0 0)).obj
          ((DerivedCategory.singleFunctor (chartDiagram ha d w).Modules n).obj M))) := by
  refine isZero_homology_fourierMukai_shiftedSheaf _ _ ?_
  refine isZero_homology_fourierMukai_of_affine (isPolynomialLocalization_chartDiagram ha d w)
    (isPolynomialLocalization_chartDiagram ha₂ d w) hM (isCoherent_capSheaf ha d w ha₂ i)
    (flat_tot_capSheaf ha ha₂ d w i) (J := capFirstIdeal ha ha₂ d w i) (fun U b hb x => ?_)
    (fun V => ?_) (sub_ne_zero.2 hj)
  · obtain ⟨e⟩ := nonempty_tot_capSheaf_equiv ha ha₂ d w i U
    refine e.injective ?_
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (e x)
    rw [map_smul, map_zero, ← hc]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right c _ hb)
  obtain ⟨e, g, hspan, hg⟩ := exists_capCutting ha ha₂ i V
  refine ⟨g, _, hspan, fun k => cutsChart_capRel ha ha₂ d w i (g k) k
    fun U A _ _ φ hφ => (hg U A φ hφ).2 k, fun S _ b hb A _ _ φ hφ => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  obtain ⟨he, -⟩ := hg _ A φ fun z hz => hz A φ hφ
  show (φ.comp Algebra.TensorProduct.includeRight) ((show chartOverlap ha₂ V from c) * e) = 0
  rw [map_mul, he, mul_zero]

end KernelCalculus.CautisKamnitzer

end
