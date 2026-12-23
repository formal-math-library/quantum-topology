/-
The pairing of two homomorphisms of a surface group on a fundamental chain.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.CupPairing
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Duality.Oriented.ProperDegree
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain

/-!
# The pairing on a fundamental chain

On a fundamental chain of a closed surface the cup product of two homomorphisms of the fundamental
group to the integers is the intersection form of their classes.  So it does not depend on the
chosen paths, each non-trivial homomorphism has a partner with non-zero value, and a
homeomorphism of degree `d` multiplies it by `d`.

## Main definitions and results

* `LowDimensionalTopology.BoundarySign.cyclePairing`, `cast_cyclePairing`.
* `LowDimensionalTopology.BoundarySign.exists_cyclePairing_ne_zero`: nondegeneracy.
* `LowDimensionalTopology.BoundarySign.cyclePairing_comp_map`: naturality.
-/

open AlgebraicTopology CategoryTheory Simplicial Goldman MulOpposite Set

noncomputable section

namespace LowDimensionalTopology.BoundarySign

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

/-- The cup product of two homomorphisms on the loops of a singular chain. -/
def cyclePairing (q : ∀ y, Path x y) (c e : FundamentalGroup X x →* Multiplicative ℤ)
    (z : singularChain X 2) : ℤ :=
  Finsupp.linearCombination ℤ
    (fun τ => cup c e (edgePair q τ).1.unop (edgePair q τ).2.unop) z

/-- A homomorphism to the integers as one to the rationals. -/
def ratHom (c : FundamentalGroup X x →* Multiplicative ℤ) :
    Additive (FundamentalGroup X x) →+ ℚ where
  toFun a := ((c a.toMul).toAdd : ℚ)
  map_zero' := by
    show ((c 1).toAdd : ℚ) = 0
    rw [map_one, toAdd_one, Int.cast_zero]
  map_add' a b := by
    show ((c (a.toMul * b.toMul)).toAdd : ℚ) = _
    rw [map_mul, toAdd_mul, Int.cast_add]

theorem ratHom_apply (c : FundamentalGroup X x →* Multiplicative ℤ) (g : FundamentalGroup X x) :
    ratHom c (Additive.ofMul g) = ((c g).toAdd : ℚ) := rfl

/-- The cochain of a homomorphism through chosen paths. -/
def loopCochain (q : ∀ y, Path x y) (l : Additive (FundamentalGroup X x) →+ ℚ) :
    singularCochain X ℚ 1 :=
  fun σ => l (Additive.ofMul (edgeLoop q σ).unop)

variable [PathConnectedSpace X] (q : ∀ y, Path x y)

theorem loopCochain_mem_cocycles (l : Additive (FundamentalGroup X x) →+ ℚ) :
    loopCochain q l ∈ singularCocyclesB ℚ X ℚ 1 := by
  rw [singularCocycles_one_eq, SingularCochain.mem_oneCocyclesSubmodule,
    SingularCochain.mem_oneCocycles]
  intro τ
  simp only [loopCochain, edgeLoop_triangle, unop_mul, ofMul_mul, map_add]
  abel

/-- The class of the cochain is the class of the homomorphism. -/
theorem cocycleClass_loopCochain (l : Additive (FundamentalGroup X x) →+ ℚ) :
    cocycleClass (loopCochain_mem_cocycles q l) =
      (singularCohomologyOneEquivHom ℚ X ℚ x).symm l := by
  rw [LinearEquiv.eq_symm_apply]
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a.toMul)
  have ha : a = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := by
    rw [hp]
    rfl
  rw [ha, cocycleClass, singularCohomologyOneEquivHom_mk]
  exact apply_edgeLoop_ofPath q l p

omit [PathConnectedSpace X] in
/-- The pairing is the cup product of the two cochains on the chain. -/
theorem cast_cyclePairing_eq (c e : FundamentalGroup X x →* Multiplicative ℤ)
    (z : singularChain X 2) : (cyclePairing q c e z : ℚ) = Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 (loopCochain q (ratHom c))
        (loopCochain q (ratHom e))) z := by
  have hf : frontFace 1 2 = SimplexCategory.δ (n := 1) 2 := simplexHom_ext_val _ _ fun i => by
    rw [frontFace_val, simplexδ_val_of_lt _ _ (by have := i.isLt; simp; omega)]
    have := i.isLt
    omega
  have hb : backFace 1 2 = SimplexCategory.δ (n := 1) 0 := simplexHom_ext_val _ _ fun i => by
    rw [backFace_val, simplexδ_val_of_le _ _ (by simp)]
    have := i.isLt
    omega
  simp only [cyclePairing, Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [cochainCupAux_apply, hf, hb, LinearMap.mul_apply', zsmul_eq_mul]
  push_cast [cup]
  rfl

variable [CompactSpace X] [T2Space X] {O : singularChain X 2 → X → Prop} {z : singularChain X 2}

/-- **The pairing on a fundamental chain is the intersection form.** -/
theorem cast_cyclePairing (hO : IsOrientation O) (hz : IsOrientedFundamentalChain O univ z)
    (c e : FundamentalGroup X x →* Multiplicative ℤ) :
    (cyclePairing q c e z : ℚ) = Oriented.selfPairing hO (k := 1) rfl
      ((singularCohomologyOneEquivHom ℚ X ℚ x).symm (ratHom c))
      ((singularCohomologyOneEquivHom ℚ X ℚ x).symm (ratHom e)) := by
  rw [← cocycleClass_loopCochain q, ← cocycleClass_loopCochain q, cast_cyclePairing_eq,
    Oriented.selfPairing_mk_eq _ _ _ _ isCompact_univ ?_ hz]
  rw [compl_univ]
  exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim

/-- On a fundamental chain the chosen paths do not matter. -/
theorem cyclePairing_congr (hO : IsOrientation O) (hz : IsOrientedFundamentalChain O univ z)
    (q' : ∀ y, Path x y) (c e : FundamentalGroup X x →* Multiplicative ℤ) :
    cyclePairing q' c e z = cyclePairing q c e z :=
  Int.cast_injective (α := ℚ)
    ((cast_cyclePairing q' hO hz c e).trans (cast_cyclePairing q hO hz c e).symm)

/-- A homomorphism of a finitely generated group to the rationals becomes integral on scaling. -/
theorem exists_integral_multiple {G : Type*} [Group G] [hG : Group.FG G] (k : Additive G →+ ℚ) :
    ∃ (N : ℕ) (e : G →* Multiplicative ℤ), 0 < N ∧
      ∀ g, ((e g).toAdd : ℚ) = N * k (Additive.ofMul g) := by
  classical
  obtain ⟨S, hS⟩ := Group.fg_def.1 hG
  let N : ℕ := ∏ s ∈ S, (k (Additive.ofMul s)).den
  have hN : 0 < N := Finset.prod_pos fun s _ => Rat.pos _
  have hint : ∀ g, ∃ m : ℤ, (m : ℚ) = N * k (Additive.ofMul g) := fun g => by
    have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨m, hm⟩ : (k (Additive.ofMul s)).den ∣ N := Finset.dvd_prod_of_mem _ hs
      refine ⟨(k (Additive.ofMul s)).num * m, ?_⟩
      rw [hm]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    | one => exact ⟨0, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ := ha, hb
      exact ⟨m + m', by simp [hm, hm', mul_add]⟩
    | inv a _ ha => exact ha.elim fun m hm => ⟨-m, by simp [hm]⟩
  choose f hf using hint
  refine ⟨N, MonoidHom.mk' (fun g => Multiplicative.ofAdd (f g)) fun a b => ?_, hN, hf⟩
  rw [← ofAdd_add]
  congr 1
  exact Int.cast_injective (α := ℚ) (by simp [hf, mul_add])

/-- **Nondegeneracy**: a non-trivial homomorphism has a partner of non-zero pairing. -/
theorem exists_cyclePairing_ne_zero (hO : IsOrientation O)
    (hz : IsOrientedFundamentalChain O univ z) [Group.FG (FundamentalGroup X x)]
    {c : FundamentalGroup X x →* Multiplicative ℤ} (hc : c ≠ 1) :
    ∃ e, cyclePairing q c e z ≠ 0 := by
  by_contra! hcon
  set E := singularCohomologyOneEquivHom ℚ X ℚ x
  have h0 : E.symm (ratHom c) = 0 := by
    refine Oriented.eq_zero_of_selfPairing hO two_ne_zero rfl fun y => ?_
    obtain ⟨N, e, hN, he⟩ := exists_integral_multiple (E y)
    have hy : E.symm (ratHom e) = (N : ℚ) • y := by
      rw [LinearEquiv.symm_apply_eq, map_smul]
      exact AddMonoidHom.ext fun a => by simpa [ratHom] using he a.toMul
    have h := cast_cyclePairing q hO hz c e
    rw [hcon e, hy, map_smul, Int.cast_zero, smul_eq_mul, eq_comm, mul_eq_zero] at h
    exact h.resolve_left (by exact_mod_cast hN.ne')
  refine hc (MonoidHom.ext fun g => ?_)
  have h1 := DFunLike.congr_fun (E.symm.map_eq_zero_iff.1 h0) (Additive.ofMul g)
  rw [ratHom_apply, AddMonoidHom.zero_apply, Int.cast_eq_zero] at h1
  exact Multiplicative.toAdd.injective (h1.trans toAdd_one.symm)

variable [PathConnectedSpace Y] [CompactSpace Y] [T2Space Y]
  {O' : singularChain Y 2 → Y → Prop} {z' : singularChain Y 2}

omit [PathConnectedSpace X] [CompactSpace X] [T2Space X] [PathConnectedSpace Y] [CompactSpace Y]
  [T2Space Y] in
/-- The loops of image simplices through image paths are the images of the loops. -/
theorem closedUp_map (h : X ≃ₜ Y) (q' : ∀ y, Path (h x) y)
    (hq' : ∀ (a : X) (t : unitInterval), q' (h a) t = h (q a t))
    {a b : X} {a' b' : Y} (p : Path a b) (p' : Path a' b') (hp : ∀ t, p' t = h (p t)) :
    closedUp q' p' = FundamentalGroup.map (h : C(X, Y)) x (closedUp q p) := by
  obtain rfl : a' = h a := by rw [← p'.source, hp, p.source]
  obtain rfl : b' = h b := by rw [← p'.target, hp, p.target]
  obtain rfl : p' = p.map h.continuous := Path.ext (funext hp)
  have hqa : ∀ a, q' (h a) = (q a).map h.continuous := fun a => Path.ext (funext (hq' a))
  rw [closedUp, closedUp, hqa, hqa]
  show _ = FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (((q a).trans (p.trans (q b).symm)).map h.continuous))
  simp only [Path.map_trans]
  rfl

omit [PathConnectedSpace X] [CompactSpace X] [T2Space X] in
/-- **Naturality**: a homeomorphism of degree `d` multiplies the pairing by `d`. -/
theorem cyclePairing_comp_map (hO' : IsOrientation O')
    (hz' : IsOrientedFundamentalChain O' univ z') (h : X ≃ₜ Y) {d : ℤ}
    (hd : HomologousRel (∅ : Set Y) (singularChainPush 2 (h : C(X, Y)) z) (d • z'))
    (q' : ∀ y, Path (h x) y) (c e : FundamentalGroup Y (h x) →* Multiplicative ℤ) :
    cyclePairing q (c.comp (FundamentalGroup.map (h : C(X, Y)) x))
      (e.comp (FundamentalGroup.map (h : C(X, Y)) x)) z = d * cyclePairing q' c e z' := by
  let p : ∀ y, Path (h x) y := fun y =>
    ((q (h.symm y)).map h.continuous).cast rfl (h.apply_symm_apply y).symm
  have hp : ∀ (a : X) (t : unitInterval), p (h a) t = h (q a t) := fun a t => by
    show h (q (h.symm (h a)) t) = _
    rw [h.symm_apply_apply]
  have hpair : cyclePairing q (c.comp (FundamentalGroup.map (h : C(X, Y)) x))
      (e.comp (FundamentalGroup.map (h : C(X, Y)) x)) z =
        cyclePairing p c e (singularChainPush 2 (h : C(X, Y)) z) := by
    rw [cyclePairing, cyclePairing, singularChainPush, Finsupp.lmapDomain_apply,
      Finsupp.linearCombination_mapDomain]
    refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination ℤ) (funext fun τ => ?_)) z
    have hedge : ∀ i : Fin 3, (edgeLoop p ((TopCat.toSSet.obj (TopCat.of Y)).δ i
        (singularSimplexMap 2 (h : C(X, Y)) τ))).unop = FundamentalGroup.map (h : C(X, Y)) x
          (edgeLoop q ((TopCat.toSSet.obj (TopCat.of X)).δ i τ)).unop := fun i =>
      closedUp_map q h p hp _ _ fun t => rfl
    simp only [Function.comp_apply, cup, edgePair, MonoidHom.comp_apply, hedge]
  rw [hpair, cyclePairing_congr p hO' hz' q' c e]
  refine Int.cast_injective (α := ℚ) ?_
  have hloc : ∀ l, loopCochain p l ∈ singularCocyclesB ℚ Y ℚ 1 := loopCochain_mem_cocycles p
  rw [Int.cast_mul, cast_cyclePairing_eq, cast_cyclePairing_eq,
    StableMappingClass.Moduli.linearCombination_cup_eq_of_homologousRel isOpen_univ
      (show 1 + 1 = 2 from rfl) (by rw [cocyclesOn_univ]; exact hloc _) (hloc _) isCompact_univ
      (subset_univ _) (by rw [compl_univ]; exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim)
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) (by rwa [compl_univ]),
    map_smul, zsmul_eq_mul]

end LowDimensionalTopology.BoundarySign
