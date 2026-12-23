import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Scaling
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Other.Proofs.Manifold.Torsion.Turaev

/-!
# Turaev torsion under translation and reversal

Translating the lifts of the cells by deck transformations, and the two laws that follow: a
translation of the Euler structure multiplies the torsion by the image of the class, and the
opposite homology orientation gives the opposite torsion.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Topology

variable {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)] {x : X}
  (P : MaximalAbelianCover X x)

namespace MaximalAbelianCover

variable {n : ℕ} {a : Cell X n}

/-- A deck transformation, as a continuous map. -/
def deckMap (g : Abelianization (FundamentalGroup X x)) : C(P.Total, P.Total) :=
  ⟨fun e => g • e, continuous_smul P g⟩

/-- A lift of a cell followed by a deck transformation. -/
def translateLift (g : Abelianization (FundamentalGroup X x)) (L : CellLift P n a) :
    CellLift P n a where
  map := (deckMap P g).comp L.map
  proj_map v := (P.isQuotientCoveringMap.map_smul g).trans (L.proj_map v)

theorem map_deckMap_cellChain (g : Abelianization (FundamentalGroup X x))
    (L : CellLift P n a) (c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    ((SingularChainsOver.map ℤ (deckMap P g)).f n).hom (P.cellChain L c)
      = P.cellChain L (MonoidAlgebra.of ℤ _ g * c) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, cellChain_zero, map_zero]
  | add a b ha hb => rw [cellChain_add, map_add, ha, hb, mul_add, cellChain_add]
  | single h m =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, cellChain_single,
      cellChain_single, map_zsmul, SingularChainsOver.map_simplexChain]
    congr 2
    ext t
    exact smul_smul g h _

theorem cellChain_translateLift (g : Abelianization (FundamentalGroup X x))
    (L : CellLift P n a) (c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    P.cellChain (translateLift P g L) c = P.cellChain L (MonoidAlgebra.of ℤ _ g * c) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, cellChain_zero, cellChain_zero]
  | add a b ha hb => rw [cellChain_add, ha, hb, mul_add, cellChain_add]
  | single h m =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, cellChain_single,
      cellChain_single]
    congr 2
    ext t
    change h • g • L.simplex t = (g * h) • L.simplex t
    rw [smul_smul, mul_comm]

omit [CWComplex (Set.univ : Set X)] in
theorem map_deckMap_mem (g : Abelianization (FundamentalGroup X x)) {A : Set X}
    {c : (singularChainsOver ℤ P.Total).X n} (hc : c ∈ chainsSupportedIn ℤ n (P.proj ⁻¹' A)) :
    ((SingularChainsOver.map ℤ (deckMap P g)).f n).hom c
      ∈ chainsSupportedIn ℤ n (P.proj ⁻¹' A) := by
  have h : chainsSupportedIn ℤ n (P.proj ⁻¹' A) ≤ (chainsSupportedIn ℤ n (P.proj ⁻¹' A)).comap
      ((SingularChainsOver.map ℤ (deckMap P g)).f n).hom := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, SingularChainsOver.map_simplexChain]
    refine SingularChainsOver.simplexChain_mem ?_
    rintro _ ⟨t, rfl⟩
    change P.proj (g • σ t) ∈ A
    rw [P.isQuotientCoveringMap.map_smul]
    exact hσ ⟨t, rfl⟩
  exact h hc

end MaximalAbelianCover

namespace CellularChainComplex

open MaximalAbelianCover

variable [T2Space X] {P}

theorem translateLifts_spec (K : CellularChainComplex P)
    (w : ∀ i, Fin (K.complex.rank i) → Abelianization (FundamentalGroup X x)) (i : ℕ)
    (j : Fin (K.complex.rank (i + 1))) :
    ∃ v ∈ chainsSupportedIn ℤ (i + 1) (P.skeletonPreimage (i + 1)),
      ((singularChainsOver ℤ P.Total).d (i + 1) i).hom
          ((K.orientation (i + 1) j : ℤ) •
            simplexChain ℤ (translateLift P (w (i + 1) j) (K.lift (i + 1) j)).simplex)
        - ∑ k, (K.orientation i k : ℤ) • P.cellChain (translateLift P (w i k) (K.lift i k))
            (MonoidAlgebra.of ℤ _ (w i k)⁻¹ * K.complex.differential i k j
              * MonoidAlgebra.of ℤ _ (w (i + 1) j))
        - ((singularChainsOver ℤ P.Total).d (i + 1) i).hom v
      ∈ chainsSupportedIn ℤ i (P.skeletonPreimage i) := by
  obtain ⟨v, hv, h⟩ := K.differential_spec i j
  refine ⟨((SingularChainsOver.map ℤ (deckMap P (w (i + 1) j))).f (i + 1)).hom v,
    map_deckMap_mem P _ hv, ?_⟩
  have h' := map_deckMap_mem P (w (i + 1) j) h
  have hd : ∀ u, ((SingularChainsOver.map ℤ (deckMap P (w (i + 1) j))).f i).hom
      (((singularChainsOver ℤ P.Total).d (i + 1) i).hom u)
      = ((singularChainsOver ℤ P.Total).d (i + 1) i).hom
        (((SingularChainsOver.map ℤ (deckMap P (w (i + 1) j))).f (i + 1)).hom u) := fun u =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((SingularChainsOver.map ℤ (deckMap P (w (i + 1) j))).comm (i + 1) i)) u).symm
  simp only [map_sub, map_sum, map_zsmul, map_deckMap_cellChain, hd] at h'
  rw [SingularChainsOver.map_simplexChain] at h'
  rw [map_zsmul]
  have key : ∀ k, P.cellChain (translateLift P (w i k) (K.lift i k))
      (MonoidAlgebra.of ℤ _ (w i k)⁻¹ * K.complex.differential i k j
        * MonoidAlgebra.of ℤ _ (w (i + 1) j))
      = P.cellChain (K.lift i k)
        (MonoidAlgebra.of ℤ _ (w (i + 1) j) * K.complex.differential i k j) := fun k => by
    rw [cellChain_translateLift]
    congr 1
    have h1 : MonoidAlgebra.of ℤ _ (w i k) * MonoidAlgebra.of ℤ _ (w i k)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    calc _ = MonoidAlgebra.of ℤ _ (w i k) * MonoidAlgebra.of ℤ _ (w i k)⁻¹ *
          (MonoidAlgebra.of ℤ _ (w (i + 1) j) * K.complex.differential i k j) := by ring
      _ = _ := by rw [h1, one_mul]
  refine Eq.mp (congrArg (· ∈ _) ?_) h'
  congr 2
  exact Finset.sum_congr rfl fun k _ => congrArg _ (key k).symm

/-- The cellular complex with every lift moved by a deck transformation. -/
def translateLifts (K : CellularChainComplex P)
    (w : ∀ i, Fin (K.complex.rank i) → Abelianization (FundamentalGroup X x)) :
    CellularChainComplex P where
  complex :=
    { length := K.complex.length
      rank := K.complex.rank
      rank_eq_zero := K.complex.rank_eq_zero
      differential := fun i => Matrix.of fun k j =>
        MonoidAlgebra.of ℤ _ (w i k)⁻¹ * K.complex.differential i k j
          * MonoidAlgebra.of ℤ _ (w (i + 1) j)
      differential_mul := fun i => by
        ext k j
        have h := congrFun (congrFun (K.complex.differential_mul i) k) j
        simp only [Matrix.mul_apply, Matrix.zero_apply] at h ⊢
        have hterm : ∀ l, MonoidAlgebra.of ℤ _ (w i k)⁻¹ * K.complex.differential i k l
              * MonoidAlgebra.of ℤ _ (w (i + 1) l) *
            (MonoidAlgebra.of ℤ _ (w (i + 1) l)⁻¹ * K.complex.differential (i + 1) l j
              * MonoidAlgebra.of ℤ _ (w (i + 2) j))
            = MonoidAlgebra.of ℤ _ (w i k)⁻¹ * MonoidAlgebra.of ℤ _ (w (i + 2) j) *
              (K.complex.differential i k l * K.complex.differential (i + 1) l j) := fun l => by
          have h1 : MonoidAlgebra.of ℤ _ (w (i + 1) l) * MonoidAlgebra.of ℤ _ (w (i + 1) l)⁻¹
              = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          calc _ = MonoidAlgebra.of ℤ _ (w i k)⁻¹ * MonoidAlgebra.of ℤ _ (w (i + 2) j) *
                (K.complex.differential i k l * K.complex.differential (i + 1) l j) *
                (MonoidAlgebra.of ℤ _ (w (i + 1) l) * MonoidAlgebra.of ℤ _ (w (i + 1) l)⁻¹) := by
                ring
            _ = _ := by rw [h1, mul_one]
        simp only [Matrix.of_apply, hterm, ← Finset.mul_sum, h, mul_zero] }
  order := K.order
  orientation := K.orientation
  lift i j := translateLift P (w i j) (K.lift i j)
  differential_spec i j := translateLifts_spec K w i j

end CellularChainComplex

variable [T2Space X] [RelCWComplex.Finite (Set.univ : Set X)] {P}

namespace CellularChainComplex

/-- The cells of a finite complex, listed degree by degree up to the length. -/
theorem prod_cells (K : CellularChainComplex P) {M : Type*} [CommMonoid M]
    (f : (Σ n, Cell X n) → M) :
    ∏ᶠ a, f a = ∏ i ∈ Finset.range (K.complex.length + 1), ∏ j, f ⟨i, K.order i j⟩ := by
  have : Finite (Σ n, Cell X n) := RelCWComplex.finite_iff_finite_cells.mp ‹_›
  have := Fintype.ofFinite (Σ n, Cell X n)
  let e : (Σ i : Fin (K.complex.length + 1), Fin (K.complex.rank i)) → Σ n, Cell X n :=
    fun p => ⟨p.1, K.order p.1 p.2⟩
  have he : Function.Bijective e := by
    refine ⟨fun ⟨i, j⟩ ⟨i', j'⟩ h => ?_, fun ⟨n, a⟩ => ?_⟩
    · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
      obtain rfl := Fin.ext h1
      exact congrArg _ ((K.order i).injective (eq_of_heq h2))
    · have hn : n ≤ K.complex.length := by
        by_contra hc
        exact (Fin.cast (K.complex.rank_eq_zero n (not_le.mp hc)) ((K.order n).symm a)).elim0
      exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, (K.order n).symm a⟩, by simp [e]⟩
  rw [finprod_eq_prod_of_fintype, ← Fintype.prod_bijective e he (fun p => f (e p)) f fun _ => rfl,
    Fintype.prod_sigma,
    ← Fin.prod_univ_eq_prod_range (fun i => ∏ j, f ⟨i, K.order i j⟩)]

omit [RelCWComplex.Finite (Set.univ : Set X)] in
theorem exists_positive_translateLifts (K : CellularChainComplex P)
    (w : ∀ i, Fin (K.complex.rank i) → Abelianization (FundamentalGroup X x))
    {ω : HomologyOrientation X} {hb : K.realComplex.HomologyBasis}
    (hp : K.IsPositiveBasis ω hb) :
    ∃ hb' : (K.translateLifts w).realComplex.HomologyBasis,
      (K.translateLifts w).IsPositiveBasis ω hb' ∧
      (K.translateLifts w).realComplex.signRefinedTorsion hb'
        = K.realComplex.signRefinedTorsion hb := by
  have hd : (K.translateLifts w).realComplex.differential = K.realComplex.differential := by
    funext i
    ext k j
    change MonoidAlgebra.lift ℤ ℝ _ 1 (MonoidAlgebra.of ℤ _ (w i k)⁻¹ *
      K.complex.differential i k j * MonoidAlgebra.of ℤ _ (w (i + 1) j)) = _
    rw [map_mul, map_mul, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of]
    simp [CellularChainComplex.realComplex, BasedChainComplex.baseChange]
    rfl
  suffices key : ∀ d (hm : ∀ i, d i * d (i + 1) = 0), d = K.realComplex.differential →
      let D : BasedChainComplex ℝ :=
        ⟨K.complex.length, K.complex.rank, K.complex.rank_eq_zero, d, hm⟩
      ∃ hb' : D.HomologyBasis,
        (∃ (hN : ∑ i : Fin (D.length + 1), D.betti i = Module.finrank ℝ (TotalRealHomology X))
          (b : Module.Basis (Fin (Module.finrank ℝ (TotalRealHomology X))) ℝ (TotalRealHomology X)),
          b.orientation = ω ∧ ∀ (i : Fin (D.length + 1)) (j : Fin (D.betti i)),
            ∃ (z : D.cycles i)
              (c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj
                (TopCat.of X)),
              D.homologyMk i z = hb' i j ∧ K.Represents i (z : D.Chains i) c ∧
              b (finCongr hN (finSigmaFinEquiv ⟨i, j⟩)) = DirectSum.of
                (fun n => (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
                  (ModuleCat.of ℝ ℝ)).obj (TopCat.of X))) i c) ∧
        D.signRefinedTorsion hb' = K.realComplex.signRefinedTorsion hb by
    exact key _ (K.translateLifts w).realComplex.differential_mul hd
  rintro d hm rfl
  exact ⟨hb, hp, rfl⟩

end CellularChainComplex

open CellularChainComplex in
/-- Complexes for one spider give complexes for every other: the lifts are translated by the
loops formed by the two spiders, and the value is multiplied by the image of their quotient. -/
theorem exists_translate_spider {F : Type*} [Field F]
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F}
    {ω : HomologyOrientation X} {x₀ : P.proj ⁻¹' {x}} {K : CellularChainComplex P}
    (s s' : EulerSpider X x)
    (hc : ∀ i j, (K.lift i j).center
      = P.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc ⟨i, K.order i j⟩) x₀) {t : F}
    (hval : (¬ (K.complex.baseChange φ).IsAcyclic ∧ t = 0) ∨
      ∃ (h : (K.complex.baseChange φ).IsAcyclic) (hb : K.realComplex.HomologyBasis),
        K.IsPositiveBasis ω hb ∧
        t = ((SignType.sign (K.realComplex.signRefinedTorsion hb) : ℤ) : F) * h.torsion) :
    ∃ K' : CellularChainComplex P,
      (∀ i j, (K'.lift i j).center
        = P.isQuotientCoveringMap.isCoveringMap.monodromy (s'.arc ⟨i, K'.order i j⟩) x₀) ∧
      ((¬ (K'.complex.baseChange φ).IsAcyclic ∧
          φ (MonoidAlgebra.of ℤ _ (EulerSpider.loopProduct s' s)) * t = 0) ∨
        ∃ (h : (K'.complex.baseChange φ).IsAcyclic) (hb : K'.realComplex.HomologyBasis),
          K'.IsPositiveBasis ω hb ∧
          φ (MonoidAlgebra.of ℤ _ (EulerSpider.loopProduct s' s)) * t
            = ((SignType.sign (K'.realComplex.signRefinedTorsion hb) : ℤ) : F) * h.torsion) := by
  set h := EulerSpider.loopProduct s' s with hq
  let w : ∀ i, Fin (K.complex.rank i) → Abelianization (FundamentalGroup X x) :=
    fun i j => EulerSpider.loopClass s' s ⟨i, K.order i j⟩
  refine ⟨K.translateLifts w, fun i j => ?_, ?_⟩
  · change w i j • (K.lift i j).center = _
    refine (congrArg (w i j • ·) (hc i j)).trans ?_
    erw [MaximalAbelianCover.monodromy_eq_monodromy_smul P (s'.arc _) (s.arc _) x₀]
    exact (congrArg Subtype.val (P.isQuotientCoveringMap.monodromy_toPermFiber
      (γ := s.arc ⟨i, K.order i j⟩) (e := x₀) (g := w i j))).symm
  let χ : Abelianization (FundamentalGroup X x) →* Fˣ :=
    (φ.toMonoidHom.comp (MonoidAlgebra.of ℤ _)).toHomUnits
  have hχ : ∀ g, (χ g : F) = φ (MonoidAlgebra.of ℤ _ g) := fun g => rfl
  have hD : (K.translateLifts w).complex.baseChange φ
      = (K.complex.baseChange φ).scale (fun i j => χ (w i j)) := by
    unfold BasedChainComplex.baseChange BasedChainComplex.scale translateLifts
    congr
    funext i
    ext k j
    simp [← map_inv, hχ]
  rcases hval with ⟨hn, rfl⟩ | ⟨hac, hb, hp, rfl⟩
  · refine Or.inl ⟨?_, mul_zero _⟩
    rw [hD, BasedChainComplex.isAcyclic_scale_iff]
    exact hn
  · obtain ⟨hb', hp', hsign⟩ := exists_positive_translateLifts K w hp
    have hac' : ((K.translateLifts w).complex.baseChange φ).IsAcyclic := by
      rw [hD, BasedChainComplex.isAcyclic_scale_iff]
      exact hac
    refine Or.inr ⟨hac', hb', hp', ?_⟩
    have key : ∀ (D : BasedChainComplex F) (hDa : D.IsAcyclic),
        D = (K.complex.baseChange φ).scale (fun i j => χ (w i j)) →
        hDa.torsion = φ (MonoidAlgebra.of ℤ _ h) * hac.torsion := by
      rintro D hDa rfl
      refine (BasedChainComplex.torsion_scale hac hDa).trans ?_
      congr 1
      rw [← hχ, hq, EulerSpider.loopProduct, prod_cells K]
      simp only [map_prod, Units.coe_prod, map_zpow, Units.val_zpow_eq_zpow_val]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Finset.prod_zpow _ _ _).symm
    rw [key _ hac' hD, hsign]
    ring

open CellularChainComplex in
/-- The torsion of a translated Euler structure is multiplied by the image of the class. -/
theorem IsTuraevTorsion.smul [ConnectedSpace X] {F : Type*} [Field F]
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F}
    {e : EulerStructure X} {ω : HomologyOrientation X} {t : F}
    (ht : IsTuraevTorsion φ e ω t) (h : Abelianization (FundamentalGroup X x)) :
    IsTuraevTorsion φ (h • e) ω (φ (MonoidAlgebra.of ℤ _ h) * t) := by
  obtain ⟨P, x₀, s, K, hse, hc, hval⟩ := ht
  obtain ⟨s', hq, hs'⟩ := EulerSpider.exists_eulerStructure_eq_smul h s
  rw [hse] at hs'
  obtain ⟨K', hc', hval'⟩ := exists_translate_spider s s' hc hval
  rw [hq] at hval'
  exact ⟨P, x₀, s', K', hs', hc', hval'⟩

end Canon

end
