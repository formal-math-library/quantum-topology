/-
The torus part of a point of the Borel subgroup near a point of the torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalFlagField
import Canon.Lemmas.StatementNotions.GenusOne.FlagBundle
import Canon.Lemmas.StatementNotions.GenusOne.InvariantRoots

/-!
# The torus part of a point of the Borel subgroup

Lemmas only.  Near a point `s` of the torus, let a point of the Borel subgroup with values in a
local domain have the class functions of a point `t` of the torus.  Then its torus part is a
conjugate of `t` under the stabiliser of `s` in the Weyl group, and it is `t` if both agree at one
weight that is regular for the centraliser of `s`.

## Main results

* `StatementNotions.GenusOne.apply_borelPt_of_mem_classFunctions`: class functions see the torus part.
* `StatementNotions.GenusOne.eq_of_borelPt_of_mem_classFunctions`
-/

noncomputable section

open ChainFactorization HopfAlgebra IsLocalRing QuantumGroup SatakeCategory
open FurtherNotions.QuantumGroup.ReductiveDatum
open Multiplicative (ofAdd)

universe u

namespace StatementNotions.GenusOne

section Points

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {T : Type*} [CommRing T] [Algebra k T]

/-- Only the positive coordinates of a point of the Borel subgroup matter. -/
private theorem exists_lowerPt_eq_one (t : Multiplicative X →* T) (a : ι → T) :
    ∃ a', D.lowerPt a' = 1 ∧ D.borelPt t a' = D.borelPt t a := by
  classical
  refine ⟨fun i => if i ∈ D.lpos then a i else 0, List.prod_eq_one fun g hg => ?_,
    congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun i hi =>
      congrArg (D.x i) (if_pos hi)))⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
  exact (congrArg (D.x i) (if_neg ((D.mem_lneg_iff i).1 hi))).trans (D.x_zero i)

/-- The torus part of a point of the Borel subgroup is unique. -/
theorem eq_of_borelPt_eq_tor {t s : Multiplicative X →* T} {a : ι → T}
    (h : D.borelPt t a = D.tor s) : t = s := by
  obtain ⟨a', h1, h2⟩ := exists_lowerPt_eq_one D t a
  obtain ⟨b', h3, h4⟩ := exists_lowerPt_eq_one D s (0 : ι → T)
  refine (D.cellPoint_inj (a := a') (a' := b') ?_).1
  rw [← D.lowerPt_mul_borelPt, ← D.lowerPt_mul_borelPt, h1, h2, h3, h4, one_mul, one_mul, h,
    CellDatum.borelPt, List.prod_eq_one fun g hg => ?_, mul_one]
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
  exact D.x_zero i

/-- **Class functions see the torus part** of a point of the Borel subgroup only. -/
theorem apply_borelPt_of_mem_classFunctions [IsAlgClosed k] [CharZero k] [Finite ι]
    [Module.Free ℤ X] [Module.Finite ℤ X] {b : D.P.Base} (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {r : Y}
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {f : H} (hf : f ∈ classFunctions k H)
    (t : Multiplicative X →* T) (a : ι → T) :
    (D.borelPt t a).toAlgHom f = (D.tor t).toAlgHom f := by
  obtain ⟨a', h1, h2⟩ := exists_lowerPt_eq_one D t a
  rw [← apply_flagPt_of_mem_classFunctions D hb hr hf t a', CellDatum.flagPt, h1, h2, one_mul,
    inv_one, mul_one]

/-- The diagonal entries of a point of the Borel subgroup are the weights of its torus part. -/
theorem apply_borelPt_self {T : Type u} [CommRing T] [Algebra k T] [CharZero k]
    [Algebra.FiniteType k H] {b : D.P.Base} (hb : ∀ i ∈ D.lpos, b.IsPos i) {r : Y}
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {N : ℕ} {c : Fin N → Fin N → H}
    (hc : FDComod.IsComatrix (k := k) c) {χ : Fin N → X}
    (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
    (t : Multiplicative X →* T) (a : ι → T) (i : Fin N) :
    (D.borelPt t a).toAlgHom (c i i) = t (ofAdd (χ i)) := by
  obtain ⟨n, V, σ, -, -, hVc, hVχ, -⟩ := exists_weightRep_of_comatrix hc hχ
  rw [← hVc, ← hVχ]
  exact (isFlagged_borelPt hb hr V t a).2 (σ i)

end Points

/-- **The torus part near a point of the torus**: a point of the Borel subgroup near `s` has the
torus part `t` if it has the class functions of `t` and both agree at one weight that is regular for
the roots with the value `1` at `s`. -/
theorem eq_of_borelPt_of_mem_classFunctions {I : Type} [Fintype I] [DecidableEq I] {X : Type}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {G : ReductiveDatum I X}
    [Finite G.cartan.roots] [Algebra.FiniteType ℂ (ClassicalFunctions G)]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G))]
    (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = μ i)
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ X} (F : RootDecomposition φ (rootDatum G))
    {s : Multiplicative X →* ℂˣ} {l : ℕ}
    -- a point over a local domain
    {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra ℂ A] {τ : Multiplicative X →* A}
    {b : G.cartan.roots → A} {u : torusGerm ℂ X →+* A}
    (hu : ∀ z, u (algebraMap ℂ _ z) = algebraMap ℂ A z) [IsLocalHom u]
    (hcl : ∀ f ∈ classFunctions ℂ (ClassicalFunctions G),
      ((F.cellDatum (base G)).borelPt τ b).toAlgHom f = u (torusGerm.expand s l (φ f)))
    (hs : ∀ f, ((F.cellDatum (base G)).borelPt τ b).toAlgHom f -
      algebraMap ℂ A (torusValue s (φ f)) ∈ maximalIdeal A)
    (hτ : ∀ x ≠ 0, Transcendental ℂ (τ (ofAdd x)))
    -- a representation in a basis of weight vectors, and a regular weight
    {N : ℕ} {c : Fin N → Fin N → ClassicalFunctions G} (hc : FDComod.IsComatrix (k := ℂ) c)
    {χ : Fin N → X}
    (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {i₀ : Fin N}
    (hμ : ((F.cellDatum (base G)).borelPt τ b).toAlgHom (c i₀ i₀) =
      u (torusGerm.point s l (ofAdd (χ i₀))))
    (hμs : ∀ β, s (ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β (χ i₀) ≠ 0) :
    τ = (u : torusGerm ℂ X →* A).comp (torusGerm.point s l) := by
  let D := F.cellDatum (base G)
  have : D.P.IsReduced := inferInstanceAs (rootDatum G).IsReduced
  have := finite_closure_reflection (P := rootDatum G)
  obtain ⟨r, hr⟩ := (base G).exists_forall_root'_pos
  have hb (i) : i ∈ D.lpos ↔ (base G).IsPos i := mem_lpos_cellDatum F (base G)
  let t : Multiplicative X →* A := (u : torusGerm ℂ X →* A).comp (torusGerm.point s l)
  -- the invariants have the same values
  have ht (f : AddMonoidAlgebra ℂ X) :
      AddMonoidAlgebra.lift ℂ A X t f = u (torusGerm.expand s l f) := by
    let u' : torusGerm ℂ X →ₐ[ℂ] A := { u with commutes' := hu }
    exact AlgHom.congr_fun
      ((AddMonoidAlgebra.lift ℂ A X).apply_symm_apply (u'.comp (torusGerm.expand s l))) f
  let e (c : Multiplicative X →* A) : Multiplicative X →* (FractionRing A)ˣ :=
    ((algebraMap A (FractionRing A) : A →* _).comp c).toHomUnits
  have he (c : Multiplicative X →* A) (f : AddMonoidAlgebra ℂ X) :
      AddMonoidAlgebra.lift ℂ (FractionRing A) X ((Units.coeHom _).comp (e c)) f =
        algebraMap A (FractionRing A) (AddMonoidAlgebra.lift ℂ A X c f) := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | single x a => simp [e, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  obtain ⟨w, hw, h1⟩ := exists_movePoint_eq_of_lift (k := ℂ)
    (W := Subgroup.closure (Set.range (rootDatum G).reflection)) (c := e τ) (d := e t)
    fun f hf => by
      obtain ⟨a, ha, rfl⟩ := (map_classFunctions D F (base G) rfl).ge hf
      rw [he, he, ht]
      exact congrArg _ ((apply_borelPt_of_mem_classFunctions D hb hr ha τ b).symm.trans (hcl a ha))
  have h2 (x : X) : τ (ofAdd (w.symm x)) = t (ofAdd x) :=
    IsFractionRing.injective A (FractionRing A)
      (congrArg Units.val (DFunLike.congr_fun h1 (ofAdd x)))
  -- the element of the Weyl group fixes `s`
  let π := IsScalarTower.toAlgHom ℂ A (ResidueField A)
  have hπ {x y : A} (h : x - y ∈ maximalIdeal A) : π x = π y := Ideal.Quotient.eq.2 h
  have h3 (x : X) : π (t (ofAdd x)) = algebraMap ℂ (ResidueField A) (s (ofAdd x)) := by
    have h := map_nonunit u _
      (torusGerm.expand_sub_algebraMap_mem s l (AddMonoidAlgebra.single x 1))
    rw [map_sub, hu, torusValue_single, one_mul] at h
    exact (hπ h).trans (π.commutes _)
  have h4 (x : X) : π (τ (ofAdd x)) = algebraMap ℂ (ResidueField A) (s (ofAdd x)) := by
    have h : pointsMap ℂ _ π (D.borelPt τ b) =
        pointsMap ℂ _ (Algebra.ofId ℂ _) (D.tor ((Units.coeHom ℂ).comp s)) :=
      Points.toAlgHom_injective (AlgHom.ext fun f => (hπ (hs f)).trans (π.commutes _))
    rw [D.map_borelPt, D.map_tor] at h
    exact DFunLike.congr_fun (eq_of_borelPt_eq_tor D h) (ofAdd x)
  have h5 : w ∈ pointWeylGroup G s := by
    rw [← pointStabiliser_eq_pointWeylGroup hG]
    refine ⟨hw, MonoidHom.ext fun x => Units.ext ((algebraMap ℂ (ResidueField A)).injective ?_)⟩
    exact (h4 _).symm.trans ((congrArg π (h2 _)).trans (h3 _))
  -- it fixes the regular weight
  have h6 : (D.borelPt τ b).toAlgHom (c i₀ i₀) = τ (ofAdd (χ i₀)) :=
    apply_borelPt_self D (fun i hi => (hb i).1 hi) hr hc hχ τ b i₀
  have h7 : τ (ofAdd (w.symm (χ i₀))) = τ (ofAdd (χ i₀)) := (h2 _).trans (hμ.symm.trans h6)
  have h8 : w.symm (χ i₀) = χ i₀ := by
    by_contra h
    have h9 : τ (ofAdd (w.symm (χ i₀) - χ i₀)) = 1 :=
      ((Group.isUnit (ofAdd (χ i₀))).map τ).mul_right_cancel
        (by rw [← map_mul, ← ofAdd_add, sub_add_cancel, h7, one_mul])
    exact hτ _ (sub_ne_zero.2 h) (h9 ▸ isAlgebraic_one)
  obtain rfl := eq_one_of_mem_pointWeylGroup h5 (w.symm_apply_eq.1 h8).symm hμs
  exact MonoidHom.ext fun x => h2 x.toAdd

end StatementNotions.GenusOne
