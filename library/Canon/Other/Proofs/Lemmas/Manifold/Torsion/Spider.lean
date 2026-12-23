import Canon.Other.Proofs.Manifold.Torsion.EulerStructure

/-!
# Spiders and Euler structures

The quotient of the Euler structures of two spiders is the Hurewicz image of the product of their
loops, every Euler structure of a path-connected complex comes from a spider, and there are Euler
structures exactly when the count of cells vanishes on every component.
-/

noncomputable section

namespace Canon

open CategoryTheory Topology Set EulerStructure

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {x : X}

namespace EulerSpider

/-- The class of the loop formed by the arc of `s'` followed by the reverse arc of `s`. -/
def loopClass (s' s : EulerSpider X x) (a : Σ n, Cell X n) :
    Abelianization (FundamentalGroup X x) :=
  Abelianization.of (FundamentalGroup.fromPath ((s'.arc a).trans (s.arc a).symm))

theorem loopClass_self (s : EulerSpider X x) (a : Σ n, Cell X n) : loopClass s s a = 1 := by
  rw [loopClass, Path.Homotopic.Quotient.trans_symm]
  exact map_one Abelianization.of

/-- The product of the loop classes, with the signs of the cells. -/
def loopProduct (s' s : EulerSpider X x) : Abelianization (FundamentalGroup X x) :=
  ∏ᶠ a : Σ n, Cell X n, loopClass s' s a ^ ((-1 : ℤ) ^ a.1)

omit [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] in
theorem homologyClassHom_hurewiczHom (g : AbelianizedFundamentalGroup X x) :
    EulerChain.homologyClassHom (hurewiczHom x g) = Hurewicz.toOpcycles x g := by
  rw [hurewiczHom_eq_toHomology]
  exact congrArg (fun f => f.hom g) (Hurewicz.toHomology_ι x)

omit [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] in
/-- On a path-connected space the Hurewicz map is bijective. -/
theorem bijective_hurewiczHom [PathConnectedSpace X] : Function.Bijective (hurewiczHom x) := by
  rw [hurewiczHom_eq_toHomology]
  exact (Hurewicz.hurewiczIso x).toLinearEquiv.bijective

theorem chainClass_toEulerChain (s : EulerSpider X x) :
    EulerChain.chainClass s.toEulerChain.chain
      = ∑ᶠ a : Σ n, Cell X n, cellSign a • Hurewicz.quotientClass (s.arc a) := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  simp only [toEulerChain, finsum_eq_sum_of_fintype, map_sum, map_zsmul,
    EulerChain.chainClass_pathSimplex]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  conv_rhs => rw [← Quotient.out_eq (s.arc a)]
  rfl

/-- The quotient of the structures of two spiders is the class of the product of their loops. -/
theorem quotient_eulerStructure (s' s : EulerSpider X x) :
    EulerStructure.quotient s'.eulerStructure s.eulerStructure
      = hurewiczHom x (Additive.ofMul (loopProduct s' s)) := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  refine EulerChain.homologyClassHom_injective ?_
  rw [eulerStructure, eulerStructure, EulerStructure.quotient_mk,
    EulerChain.homologyClassHom_quotient, homologyClassHom_hurewiczHom, chainClass_toEulerChain,
    chainClass_toEulerChain]
  refine ((congrArg₂ (· + ·) rfl (finsum_eq_zero_of_forall_eq_zero fun a => (congrArg _
        (EulerChain.pathClass_cellSegment_self (cellCenter_mem_openCell a))).trans
          (zsmul_zero _))).trans (add_zero _)).trans ?_
  rw [loopProduct, finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ofMul_prod, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ofMul_zpow, map_zsmul, ← zsmul_sub]
  congr 1
  refine Eq.trans ?_ (Hurewicz.toOpcycles_abelianizedClass x _).symm
  change _ = Hurewicz.quotientClass ((s'.arc a).trans (s.arc a).symm)
  rw [Hurewicz.quotientClass_trans, Hurewicz.quotientClass_symm, sub_eq_add_neg]

theorem exists_loopProduct_eq (h : Abelianization (FundamentalGroup X x)) (s : EulerSpider X x) :
    ∃ s', loopProduct s' s = h := by
  classical
  have hx : x ∈ (univ : Set X) := Set.mem_univ x
  rw [← CWComplex.union (C := (univ : Set X))] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨n, a, -⟩ := hx
  obtain ⟨γ, hγ⟩ : ∃ γ : FundamentalGroup X x, Abelianization.of γ = h ^ ((-1 : ℤ) ^ n) :=
    QuotientGroup.mk_surjective _
  let s' : EulerSpider X x :=
    ⟨Function.update s.arc ⟨n, a⟩ ((FundamentalGroup.toPath γ).trans (s.arc ⟨n, a⟩)),
      s.sum_neg_one_pow⟩
  refine ⟨s', ?_⟩
  rw [loopProduct, finprod_eq_single _ ⟨n, a⟩ fun b hb => by
    rw [show loopClass s' s b = loopClass s s b by
      simp [loopClass, s', Function.update_of_ne hb], loopClass_self, one_zpow]]
  have hl : loopClass s' s ⟨n, a⟩ = Abelianization.of γ := by
    simp only [loopClass, s', Function.update_self]
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  rw [hl, hγ, ← zpow_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, zpow_one]

theorem eulerStructure_eq_smul {s' s : EulerSpider X x} :
    s'.eulerStructure = loopProduct s' s • s.eulerStructure :=
  EulerStructure.ext (e := s.eulerStructure) (by
    rw [quotient_eulerStructure, EulerStructure.smul_def, quotient_vadd])

theorem exists_eulerStructure_eq_smul (h : Abelianization (FundamentalGroup X x))
    (s : EulerSpider X x) : ∃ s' : EulerSpider X x,
      loopProduct s' s = h ∧ s'.eulerStructure = h • s.eulerStructure :=
  (exists_loopProduct_eq h s).imp fun _ hs' => ⟨hs', hs' ▸ eulerStructure_eq_smul⟩

/-- On a path-connected complex two spiders give one structure only if their loops cancel. -/
theorem loopProduct_eq_one [PathConnectedSpace X] {s' s : EulerSpider X x}
    (h : s'.eulerStructure = s.eulerStructure) : loopProduct s' s = 1 := by
  have h' := quotient_eulerStructure s' s
  rw [h, EulerStructure.quotient_self] at h'
  exact Additive.ofMul.injective (bijective_hurewiczHom.1 (h'.symm.trans (map_zero _).symm))

end EulerSpider

namespace EulerStructure

open scoped Classical in
/-- The components of the chosen points cancel with the signs of the cells. -/
theorem sum_component (ξ : EulerChain X) (c : ZerothHomotopy X) :
    ∑ᶠ a : Σ n, Cell X n,
      (if (Quotient.mk (pathSetoid X) (ξ.point a) : ZerothHomotopy X) = c then cellSign a
        else 0) = 0 := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  let φ : singularChains X 0 →+ ℤ := evalChain fun σ =>
    if (Quotient.mk (pathSetoid X) (σ (stdSimplex.vertex 0)) : ZerothHomotopy X) = c then 1 else 0
  have hbd : ∀ w, φ (singularBoundary X 0 w) = 0 := DFunLike.congr_fun
    (singularChains_addHom_ext (f := φ.comp (singularBoundary X 0)) (g := 0) fun τ => by
      rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum]
      simp only [map_zsmul, φ, evalChain_toChain, AddMonoidHom.zero_apply]
      rw [Fin.sum_univ_two]
      have hj : (Quotient.mk (pathSetoid X) (τ.face 1 (stdSimplex.vertex 0)) : ZerothHomotopy X)
          = Quotient.mk (pathSetoid X) (τ.face 0 (stdSimplex.vertex 0)) :=
        Quotient.sound ((PathConnectedSpace.joined _ _).map τ.continuous)
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, hj]
      split_ifs <;> simp)
  have h := hbd ξ.chain
  rw [ξ.boundary_eq] at h
  simp only [finsum_eq_sum_of_fintype, map_sum, map_zsmul] at h ⊢
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
  change _ = _ • φ (SingularSimplex.toChain (ContinuousMap.const _ (ξ.point a)))
  by_cases hc : (Quotient.mk (pathSetoid X) (ξ.point a) : ZerothHomotopy X) = c <;> simp [φ, hc]

open scoped Classical in
theorem sum_neg_one_pow_of_eulerChain (ξ : EulerChain X) [PathConnectedSpace X] :
    ∑ᶠ a : Σ n, Cell X n, cellSign a = 0 := by
  obtain ⟨y⟩ := PathConnectedSpace.nonempty (X := X)
  refine Eq.trans (finsum_congr fun a => ?_) (sum_component ξ (Quotient.mk (pathSetoid X) y))
  rw [if_pos (Quotient.sound (PathConnectedSpace.joined _ _))]

/-- Every Euler structure of a path-connected complex is the structure of a spider. -/
theorem exists_spider [PathConnectedSpace X] (x : X) (e : EulerStructure X) :
    ∃ s : EulerSpider X x, s.eulerStructure = e := by
  induction e using Quotient.inductionOn with
  | h ξ =>
    let s₀ : EulerSpider X x :=
      ⟨fun a => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x (cellCenter a.1 a.2)),
        sum_neg_one_pow_of_eulerChain ξ⟩
    set q := quotient (mk ξ) s₀.eulerStructure
    obtain ⟨g, hg⟩ := (EulerSpider.bijective_hurewiczHom (x := x)).2 q
    obtain ⟨s, -, hs⟩ := EulerSpider.exists_eulerStructure_eq_smul g.toMul s₀
    refine ⟨s, EulerStructure.ext (e := s₀.eulerStructure) ?_⟩
    rw [hs, smul_def, quotient_vadd]
    exact hg

open scoped Classical in
/-- There are Euler structures exactly when on every path component the cells of even and of odd
dimension are equal in number. -/
theorem nonempty_iff_components :
    Nonempty (EulerStructure X) ↔ ∀ c : ZerothHomotopy X,
      ∑ᶠ a : Σ n, Cell X n,
        (if (Quotient.mk (pathSetoid X) (cellCenter a.1 a.2) : ZerothHomotopy X) = c
          then cellSign a else 0) = 0 := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  constructor
  · rintro ⟨e⟩ c
    induction e using Quotient.inductionOn with
    | h ξ =>
      refine Eq.trans (finsum_congr fun a => ?_) (sum_component ξ c)
      have : (Quotient.mk (pathSetoid X) (cellCenter a.1 a.2) : ZerothHomotopy X)
          = Quotient.mk (pathSetoid X) (ξ.point a) :=
        Quotient.sound ⟨cellSegment (cellCenter_mem_openCell a) (ξ.point_mem a)⟩
      rw [this]
  · intro h
    let hd : (Σ n, Cell X n) → X := fun a =>
      (Quotient.mk (pathSetoid X) (cellCenter a.1 a.2) : ZerothHomotopy X).out
    have hj : ∀ a, Joined (hd a) (cellCenter a.1 a.2) := fun a =>
      Quotient.exact (s := pathSetoid X) (Quotient.out_eq (s := pathSetoid X)
        (Quotient.mk _ (cellCenter a.1 a.2)))
    refine ⟨mk
      { chain := ∑ᶠ a : Σ n, Cell X n,
          cellSign a • Hurewicz.chain (Hurewicz.pathSimplex (hj a).somePath)
        point := fun a => cellCenter a.1 a.2
        point_mem := cellCenter_mem_openCell
        boundary_eq := ?_ }⟩
    simp only [finsum_eq_sum_of_fintype, map_sum, map_zsmul,
      EulerChain.singularBoundary_pathSimplex, zsmul_sub, Finset.sum_sub_distrib]
    let g : (Σ n, Cell X n) → ZerothHomotopy X := fun a =>
      Quotient.mk (pathSetoid X) (cellCenter a.1 a.2)
    rw [sub_eq_self, ← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ.image g)
      fun a _ => Finset.mem_image_of_mem g (Finset.mem_univ a)]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc : ∑ a with g a = c, cellSign a = 0 := by
      rw [Finset.sum_filter]
      exact (finsum_eq_sum_of_fintype _).symm.trans (h c)
    refine Eq.trans (Finset.sum_congr rfl fun a ha => ?_)
      (((map_sum ((zmultiplesHom _) (Hurewicz.pointChain c.out))
        cellSign _).symm.trans
        (congrArg _ hc)).trans (map_zero _))
    rw [show hd a = c.out from congrArg Quotient.out (Finset.mem_filter.1 ha).2]
    rfl

/-- On a path-connected complex the loop classes act transitively on Euler structures. -/
theorem exists_smul_eq [PathConnectedSpace X] {x : X} (e e' : EulerStructure X) :
    ∃ h : Abelianization (FundamentalGroup X x), h • e = e' := by
  obtain ⟨g, hg⟩ := (EulerSpider.bijective_hurewiczHom (x := x)).2 (quotient e' e)
  refine ⟨Additive.toMul g, EulerStructure.ext (e := e) ?_⟩
  rw [smul_def, quotient_vadd]
  exact hg

/-- On a path-connected complex the loop classes act freely on Euler structures. -/
theorem smul_left_injective [PathConnectedSpace X] {x : X} (e : EulerStructure X) :
    Function.Injective fun h : Abelianization (FundamentalGroup X x) => h • e := fun h h' hh => by
  have h1 := congrArg (fun e' => quotient e' e) hh
  simp only [smul_def, quotient_vadd] at h1
  exact Additive.ofMul.injective ((EulerSpider.bijective_hurewiczHom (x := x)).1 h1)

end EulerStructure

end Canon
