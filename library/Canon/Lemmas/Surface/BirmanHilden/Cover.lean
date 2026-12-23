/-
The groups of a double covering of the sphere branched at the standard marked points.
-/
import Canon.Lemmas.BranchedCover.Group
import Canon.Lemmas.Braid.SphereOrbifold
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.BirmanHilden.Loops

/-!
# The groups of a double covering of the marked sphere

Let `q : S → OnePoint ℂ` be such that `q × id` is a double covering of the sphere times the line
branched along the marked points times the line.  The group of `S` is then the even part of the
orbifold group of the sphere, and the group of `S` minus the point over `∞` is the even part of
the free product of `n` groups of order two.

## Main definitions

* `Surface.BirmanHilden.IsBranchedOver n q`: `q × id` is such a covering.
* `Surface.BirmanHilden.IsFreeBasis φ`: the meridians go to generators and the inverse of their
  product, up to conjugation.

## Main results

* `Surface.BirmanHilden.exists_orbifoldHom`, `Surface.BirmanHilden.exists_involutionHom`.
-/

open OnePoint Set Topology unitInterval
open BranchedCover InvolutionProduct

noncomputable section

namespace Subgroup

/-- Pointwise conjugate families generate one normal subgroup. -/
theorem normalClosure_range_eq_of_isConj {G J : Type*} [Group G] (a b : J → G)
    (h : ∀ j, IsConj (a j) (b j)) :
    normalClosure (Set.range a) = normalClosure (Set.range b) := by
  have key : ∀ a b : J → G, (∀ j, IsConj (a j) (b j)) →
      normalClosure (Set.range a) ≤ normalClosure (Set.range b) := fun a b h =>
    normalClosure_le_normal (by
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := isConj_iff.1 (h j).symm
      rw [← hc]
      exact normalClosure_normal.conj_mem _ (subset_normalClosure (Set.mem_range_self j)) c)
  exact le_antisymm (key a b h) (key b a fun j => (h j).symm)

end Subgroup

namespace MonoidHom

/-- A homomorphism `r ∘ f` factors injectively through a surjection `i` that has the same
kernel, with range the kernel of `π` when `f` has range the kernel of `π ∘ r`. -/
theorem exists_injective_factor {E W G Q Z : Type*} [Group E] [Group W] [Group G] [Group Q]
    [Group Z] (i : E →* W) (hi : Function.Surjective i) (f : E →* G) (hf : Function.Injective f)
    (r : G →* Q) (hr : Function.Surjective r) (π : Q →* Z) (hfr : f.range = (π.comp r).ker)
    (hk : i.ker.map f = r.ker) :
    ∃ Θ : W →* Q, Function.Injective Θ ∧ Θ.range = π.ker ∧ ∀ e, Θ (i e) = r (f e) := by
  have hle : i.ker ≤ (r.comp f).ker := fun e he => by
    have h1 : f e ∈ i.ker.map f := Subgroup.mem_map_of_mem f he
    rw [hk] at h1
    exact mem_ker.2 (mem_ker.1 h1)
  refine ⟨i.liftOfSurjective hi ⟨r.comp f, hle⟩, ?_, ?_, fun e => ?_⟩
  · rw [injective_iff_map_eq_one]
    intro w hw
    obtain ⟨e, rfl⟩ := hi w
    rw [liftOfRightInverse_comp_apply] at hw
    have h1 : f e ∈ i.ker.map f := by rw [hk]; exact mem_ker.2 hw
    obtain ⟨e', he', hee⟩ := h1
    exact mem_ker.1 (hf hee ▸ he')
  · ext x
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨e, rfl⟩ := hi w
      rw [liftOfRightInverse_comp_apply, mem_ker]
      exact mem_ker.1 (hfr ▸ ⟨e, rfl⟩ : f e ∈ (π.comp r).ker)
    · intro hx
      obtain ⟨g, rfl⟩ := hr x
      obtain ⟨e, rfl⟩ := (hfr.symm ▸ mem_ker.2 (mem_ker.1 hx) : g ∈ f.range)
      exact ⟨i e, by rw [liftOfRightInverse_comp_apply]; rfl⟩
  · rw [liftOfRightInverse_comp_apply]
    rfl

end MonoidHom

namespace Surface.BirmanHilden

/-! ### The product with the line -/

variable {S : Type*} [TopologicalSpace S]

/-- The level zero of a set of the form `U × ℝ`. -/
def levelZero {U : Set S} {W : Set (S × ℝ)} (h : ∀ y, y ∈ W ↔ y.1 ∈ U) : C(↥U, ↥W) :=
  ⟨fun x => ⟨(x, 0), (h _).2 x.2⟩, by fun_prop⟩

/-- The projection of a set of the form `U × ℝ`. -/
def lineProj {U : Set S} {W : Set (S × ℝ)} (h : ∀ y, y ∈ W ↔ y.1 ∈ U) : C(↥W, ↥U) :=
  ⟨fun y => ⟨y.1.1, (h _).1 y.2⟩, by fun_prop⟩

/-- The level zero induces a bijection of fundamental groups, and so does the projection. -/
theorem bijective_map_levelZero {U : Set S} {W : Set (S × ℝ)} (h : ∀ y, y ∈ W ↔ y.1 ∈ U)
    (x : U) :
    Function.Bijective (FundamentalGroup.map (levelZero h) x) ∧
      Function.Bijective (FundamentalGroup.map (lineProj h) (levelZero h x)) := by
  have h1 : (lineProj h).comp (levelZero h) = ContinuousMap.id _ := by ext; rfl
  have h2 : ((levelZero h).comp (lineProj h)).HomotopicRel (ContinuousMap.id ↥W)
      {levelZero h x} := ⟨{
    toFun := fun y => ⟨(y.2.1.1, (y.1 : ℝ) * y.2.1.2), (h _).2 ((h y.2.1).1 y.2.2)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun y => Subtype.ext (by simp [levelZero, lineProj])
    map_one_left := fun y => Subtype.ext (by simp)
    prop' := fun t y hy => by
      rw [mem_singleton_iff.1 hy]
      exact Subtype.ext (by simp [levelZero, lineProj]) }⟩
  have h3 : ((lineProj h).comp (levelZero h)).HomotopicRel (ContinuousMap.id ↥U) {x} :=
    h1 ▸ ContinuousMap.HomotopicRel.refl _
  constructor
  · have := FundamentalGroup.bijective_mapOfEq_of_homotopicRel (levelZero h) (lineProj h)
      (x := x) rfl rfl h3 h2
    rwa [show ⇑(FundamentalGroup.mapOfEq (levelZero h) (rfl : levelZero h x = _)) =
      ⇑(FundamentalGroup.map (levelZero h) x) from
        funext (FundamentalGroup.mapOfEq_rfl_apply _)] at this
  · have := FundamentalGroup.bijective_mapOfEq_of_homotopicRel (lineProj h) (levelZero h)
      (x := levelZero h x) (y := lineProj h (levelZero h x)) rfl rfl h2 h3
    rwa [show ⇑(FundamentalGroup.mapOfEq (lineProj h)
        (rfl : lineProj h (levelZero h x) = _)) =
      ⇑(FundamentalGroup.map (lineProj h) (levelZero h x)) from
        funext (FundamentalGroup.mapOfEq_rfl_apply _)] at this

variable {n : ℕ} {q : S → OnePoint ℂ}

/-- The product of `q` with the line is a double covering branched along the marked points
times the line. -/
def IsBranchedOver (n : ℕ) (q : S → OnePoint ℂ) : Prop :=
  Manifold3.IsDoubleBranchedCover (Prod.map q (id : ℝ → ℝ)) (branchSet n ×ˢ (univ : Set ℝ))

/-- The meridians go to the generators and to the inverse of their product, up to
conjugation. -/
def IsFreeBasis {x : Compl n} (φ : FundamentalGroup (Compl n) x ≃* FreeGroup (Fin n)) : Prop :=
  (∀ (k : Fin n) {q : Compl n} (μ : Path q q) (γ : Path q x),
    (∀ t, (μ t : OnePoint ℂ) = ((Braid.Straighten.slotCircle k.val (1 / 8) t : ℂ) : OnePoint ℂ)) →
      IsConj (φ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)))) (FreeGroup.of k)) ∧
  ∀ {q : Compl n} (μ : Path q q) (γ : Path q x),
    (∀ t, (μ t : OnePoint ℂ) = (((Braid.Straighten.rimCircle n).symm t : ℂ) : OnePoint ℂ)) →
      IsConj (φ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))))
        (List.ofFn FreeGroup.of).prod⁻¹

/-- The generator of a finite marked point, and the inverse of the product for `∞`. -/
def meridianValue (n : ℕ) : Option (Fin n) → FreeGroup (Fin n)
  | Option.some k => FreeGroup.of k
  | none => (List.ofFn FreeGroup.of).prod⁻¹

/-- The complement of the marked points is path connected. -/
theorem pathConnectedSpace_compl (n : ℕ) : PathConnectedSpace (Compl n) :=
  have : PathConnectedSpace ↥(Braid.Straighten.page n) :=
    isPathConnected_iff_pathConnectedSpace.1 (Braid.Straighten.isPathConnected_page n)
  (planePage n).symm.surjective.pathConnectedSpace (planePage n).symm.continuous

/-- The inclusion of the preimage of the complement of the marked points. -/
def preimageIncl (q : S → OnePoint ℂ) {U : Set S} (hU : q ⁻¹' (branchSet n)ᶜ ⊆ U) :
    C(↥(q ⁻¹' (branchSet n)ᶜ), ↥U) :=
  ContinuousMap.inclusion hU

/-- The map over the complement of the marked points. -/
theorem IsBranchedOver.continuous (hq : IsBranchedOver n q) :
    Continuous ((branchSet n)ᶜ.restrictPreimage q) := by
  have hB : (branchSet n ×ˢ (univ : Set ℝ))ᶜ = (branchSet n)ᶜ ×ˢ univ := by ext; simp
  have h := (isCoveringMap_restrictPreimage hq).continuous
  exact (continuous_fst.comp ((continuous_subtype_val.comp h).comp
    (Continuous.subtype_mk (continuous_subtype_val.prodMk (continuous_const (y := (0 : ℝ))))
      fun x : ↥(q ⁻¹' (branchSet n)ᶜ) =>
        fun hm : (q x, (0 : ℝ)) ∈ branchSet n ×ˢ (univ : Set ℝ) => x.2 hm.1))).subtype_mk _

/-- **The groups of the partly filled covering.**  Let `T` be a set of marked points and `U` the
part of `S` over the unmarked points and over `T`, as read in charts.  A surjection `r` of the
free group whose kernel is generated by the squares of the meridians at `T` induces an injection
of the group of `U`. -/
theorem exists_partialHom (hn : 1 ≤ n) (hq : IsBranchedOver n q)
    (a : ↥(q ⁻¹' (branchSet n)ᶜ))
    {φ : FundamentalGroup (Compl n) ((branchSet n)ᶜ.restrictPreimage q a) ≃* FreeGroup (Fin n)}
    (hφ : IsFreeBasis φ) (T : Finset (Option (Fin n))) {U : Set S}
    (hEU : q ⁻¹' (branchSet n)ᶜ ⊆ U)
    (hU : ∀ (c : Option (Fin n) → FlatChart (OnePoint ℂ × ℝ) (branchSet n ×ˢ (univ : Set ℝ))),
      (∀ k s, (((k.val : ℂ) : OnePoint ℂ), s) ∈ (c (Option.some k)).source) →
      (∀ s, ((∞ : OnePoint ℂ), s) ∈ (c none).source) →
      (∀ k, ∀ y ∈ (c (Option.some k)).source, y.1 ≠ ∞) →
      ∀ y : S × ℝ, y ∈ (Prod.map q (id : ℝ → ℝ) ⁻¹' (branchSet n ×ˢ univ))ᶜ ∪
        ⋃ j ∈ T, Prod.map q id ⁻¹' (c j).source ↔ y.1 ∈ U)
    {Q : Type*} [Group Q] (r : FreeGroup (Fin n) →* Q) (hr : Function.Surjective r)
    (π : Q →* Multiplicative (ZMod 2)) (hπ : ∀ k, π (r (FreeGroup.of k)) = Multiplicative.ofAdd 1)
    (hker : r.ker = Subgroup.normalClosure ((fun j => meridianValue n j ^ 2) '' (T : Set _))) :
    ∃ Θ : FundamentalGroup ↥U (preimageIncl q hEU a) →* Q,
      Function.Injective Θ ∧ Θ.range = π.ker ∧
        Function.Surjective (FundamentalGroup.map (preimageIncl q hEU) a) ∧
        (FundamentalGroup.map (⟨_, hq.continuous⟩ : C(_, Compl n)) a).range =
          ((π.comp r).comp φ.toMonoidHom).ker ∧
        Function.Injective (FundamentalGroup.map (⟨_, hq.continuous⟩ : C(_, Compl n)) a) ∧
        ∀ g, Θ (FundamentalGroup.map (preimageIncl q hEU) a g) =
          r (φ (FundamentalGroup.map (⟨_, hq.continuous⟩ : C(_, Compl n)) a g)) := by
  classical
  set B : Set (OnePoint ℂ × ℝ) := branchSet n ×ˢ (univ : Set ℝ) with hBdef
  set p : S × ℝ → OnePoint ℂ × ℝ := Prod.map q id
  have hB : B.Nonempty := ⟨(∞, 0), mem_insert _ _, mem_univ _⟩
  have hmemB : ∀ y : OnePoint ℂ × ℝ, y ∈ Bᶜ ↔ y.1 ∈ (branchSet n)ᶜ := fun y => by simp [hBdef]
  have hmemE : ∀ y : S × ℝ, y ∈ p ⁻¹' Bᶜ ↔ y.1 ∈ q ⁻¹' (branchSet n)ᶜ := fun y => by
    simp [hBdef, p]
  have hbase := pathConnectedSpace_compl n
  have hBc : PathConnectedSpace ↥Bᶜ := by
    have : Bᶜ = (branchSet n)ᶜ ×ˢ (univ : Set ℝ) := by ext; simp [hBdef]
    rw [this]
    exact isPathConnected_iff_pathConnectedSpace.1
      ((isPathConnected_iff_pathConnectedSpace.2 hbase).prod
        (convex_univ.isPathConnected univ_nonempty))
  set a' : ↥(p ⁻¹' Bᶜ) := levelZero hmemE a
  -- the charts
  choose cS hS using fun k : Fin n => exists_flatChart_slot k
  obtain ⟨c₀, h₀⟩ := exists_flatChart_infty hn
  let c : Option (Fin n) → FlatChart (OnePoint ℂ × ℝ) B := fun j => j.elim c₀ cS
  let γ : ∀ j, Path (c j).base (Bᶜ.restrictPreimage p a') := fun j =>
    PathConnectedSpace.somePath _ _
  obtain ⟨χ, hinj, hrange, hχ⟩ := exists_monoidHom_range_map_eq_ker hq hB a'
  have hpath := pathConnectedSpace_preimage_compl hq hB
  choose c' hs hcomm using fun j => FlatChart.exists_lift hq (c j)
  let γ' : ∀ j, Path (c' j).base (a' : ↥(p ⁻¹' B)ᶜ) := fun j =>
    @PathConnectedSpace.somePath _ _ hpath _ _
  -- the projection of the complement
  obtain ⟨-, hprj⟩ := bijective_map_levelZero hmemB ((branchSet n)ᶜ.restrictPreimage q a)
  let pr : FundamentalGroup ↥Bᶜ (Bᶜ.restrictPreimage p a') ≃* FreeGroup (Fin n) :=
    (MulEquiv.ofBijective (FundamentalGroup.map (lineProj hmemB)
      (levelZero hmemB ((branchSet n)ᶜ.restrictPreimage q a))) hprj).trans φ
  have hval : ∀ j, IsConj (pr (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ j)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c j).meridian))))
      (meridianValue n j) := fun j => by
    have hm := FundamentalGroup.map_fundamentalGroupMulEquivOfPath (lineProj hmemB) (γ j)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c j).meridian))
    refine (congrArg (fun z => IsConj (φ z) (meridianValue n j)) hm).mpr ?_
    cases j with
    | some k => exact hφ.1 k _ _ fun t => congrArg Prod.fst ((hS k).2.2 t)
    | none => exact hφ.2 _ _ fun t => congrArg Prod.fst (h₀.2 t)
  -- the parity is the character of the covering
  have hχπ : χ = ((π.comp r).comp pr.toMonoidHom) := by
    have key : χ.comp pr.symm.toMonoidHom = π.comp r := FreeGroup.ext_hom _ _ fun k => by
      obtain ⟨u, hu⟩ := isConj_iff.1 (hval (Option.some k))
      have h1 : π (r (FreeGroup.of k)) = Multiplicative.ofAdd 1 := hπ k
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h1, show FreeGroup.of k = _ from hu.symm]
      simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, MulEquiv.symm_apply_apply]
      rw [hχ (c (Option.some k)) (γ (Option.some k)), mul_comm, inv_mul_cancel_left]
    ext g
    simpa using DFunLike.congr_fun key (pr g)
  -- the filled part
  have hC : IsClosed (p ⁻¹' B) := isOpen_compl_iff.1 (isOpen_preimage_compl (p := p) (B := B) hq)
  set W : Set (S × ℝ) := (p ⁻¹' B)ᶜ ∪ ⋃ j ∈ T, (c' j).source with hWdef
  have hW : ∀ y, y ∈ W ↔ y.1 ∈ U := fun y => by
    rw [← hU c (fun k => (hS k).1) h₀.1 (fun k => (hS k).2.1) y, hWdef]
    simp only [hs]
    rfl
  have : PathConnectedSpace ↥(p ⁻¹' B)ᶜ := hpath
  obtain ⟨-, hsurj, hkerW⟩ := FlatChart.surjective_map_union_and_ker hC c' (a' : ↥(p ⁻¹' B)ᶜ) γ' T W
    rfl
    subset_union_left
  let pE : C(↥(p ⁻¹' Bᶜ), ↥Bᶜ) :=
    ⟨Bᶜ.restrictPreimage p, (isCoveringMap_restrictPreimage hq).continuous⟩
  obtain ⟨hzero, -⟩ := bijective_map_levelZero hmemE a
  obtain ⟨-, hWproj⟩ := bijective_map_levelZero hW (preimageIncl q hEU a)
  set qE : C(↥(q ⁻¹' (branchSet n)ᶜ), Compl n) := ⟨_, hq.continuous⟩
  set e₀ := FundamentalGroup.map (levelZero hmemE) a
  have hf : ∀ g, φ (FundamentalGroup.map qE a g) = pr (FundamentalGroup.map pE a' (e₀ g)) :=
    fun g => congrArg φ <| (FundamentalGroup.map_comp_apply
      ((lineProj hmemB).comp pE) (levelZero hmemE) a g).trans
      (FundamentalGroup.map_comp_apply (lineProj hmemB) pE a' (e₀ g))
  let iW := FundamentalGroup.map (ContinuousMap.inclusion (subset_union_left (s := (p ⁻¹' B)ᶜ)
    (t := ⋃ j ∈ T, (c' j).source))) (a' : ↥(p ⁻¹' B)ᶜ)
  have hi : ∀ g, FundamentalGroup.map (preimageIncl q hEU) a g =
      FundamentalGroup.map (lineProj hW) (levelZero hW (preimageIncl q hEU a)) (iW (e₀ g)) :=
    fun g => (FundamentalGroup.map_comp_apply
      ((lineProj hW).comp (ContinuousMap.inclusion subset_union_left)) (levelZero hmemE) a g).trans
      (FundamentalGroup.map_comp_apply (lineProj hW)
        (ContinuousMap.inclusion subset_union_left) a' (e₀ g))
  have hisurj : Function.Surjective (FundamentalGroup.map (preimageIncl q hEU) a) := fun y => by
    obtain ⟨w, rfl⟩ := hWproj.2 y
    obtain ⟨e, rfl⟩ := hsurj w
    obtain ⟨g, rfl⟩ := hzero.2 e
    exact ⟨g, hi g⟩
  have hfinj : Function.Injective (φ.toMonoidHom.comp (FundamentalGroup.map qE a)) := fun g g' h =>
    hzero.1 (hinj (pr.injective ((hf g).symm.trans (h.trans (hf g')))))
  have hfrange : (φ.toMonoidHom.comp (FundamentalGroup.map qE a)).range = (π.comp r).ker := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      have : FundamentalGroup.map pE a' (e₀ g) ∈ χ.ker := hrange ▸ ⟨_, rfl⟩
      rw [hχπ, MonoidHom.mem_ker] at this
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply]
      show π (r (φ _)) = 1
      rw [hf]
      exact this
    · intro hx
      obtain ⟨y, rfl⟩ := pr.surjective x
      obtain ⟨e, rfl⟩ : y ∈ (FundamentalGroup.map pE a').range := by
        rw [hrange, hχπ]
        exact hx
      obtain ⟨g, rfl⟩ := hzero.2 e
      exact ⟨g, hf g⟩
  have hk : (FundamentalGroup.map (preimageIncl q hEU) a).ker.map
      (φ.toMonoidHom.comp (FundamentalGroup.map qE a)) = r.ker := by
    have hN := Subgroup.map_normalClosure_eq_of_isConj_sq (FundamentalGroup.map pE a') χ hrange
      (fun j : T => FundamentalGroup.fundamentalGroupMulEquivOfPath (γ' j)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c' j).meridian)))
      (fun j : T => FundamentalGroup.fundamentalGroupMulEquivOfPath (γ j)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c j).meridian)))
      (fun j => by rw [hχ (c j) (γ j)]; decide)
      fun j => FlatChart.isConj_map_meridian hq (c j) (c' j) (hs j) (hcomm j) a' (γ' j) (γ j)
    have h2 : Subgroup.normalClosure ((fun j => meridianValue n j ^ 2) '' (T : Set _)) =
        ((Subgroup.normalClosure (Set.range fun j : T =>
          FundamentalGroup.fundamentalGroupMulEquivOfPath (γ' j)
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c' j).meridian)))).map
          (FundamentalGroup.map pE a')).map pr.toMonoidHom := by
      rw [hN, Subgroup.map_normalClosure _ _ pr.surjective, ← Set.range_comp, Set.image_eq_range]
      refine Subgroup.normalClosure_range_eq_of_isConj _ _ fun j => ?_
      obtain ⟨u, hu⟩ := isConj_iff.1 (hval j).symm
      refine isConj_iff.2 ⟨u, ?_⟩
      simp only [Function.comp_apply, MulEquiv.coe_toMonoidHom, map_pow]
      rw [← hu, conj_pow]
    have hkerW' : iW.ker = Subgroup.normalClosure (Set.range fun j : T =>
        FundamentalGroup.fundamentalGroupMulEquivOfPath (γ' j)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c' j).meridian))) :=
      hkerW.trans (congrArg _ (Set.image_eq_range _ _))
    rw [hker, h2]
    ext x
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨_, ⟨e₀ g, ?_, rfl⟩, (hf g).symm⟩
      rw [← hkerW', MonoidHom.mem_ker]
      exact hWproj.1 (((hi g).symm.trans hg).trans (map_one _).symm)
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      obtain ⟨g, rfl⟩ := hzero.2 e
      refine ⟨g, ?_, hf g⟩
      rw [← hkerW', MonoidHom.mem_ker] at he
      rw [MonoidHom.mem_ker, hi]
      exact (congrArg _ he).trans (map_one _)
  obtain ⟨Θ, hΘ1, hΘ2, hΘ3⟩ := MonoidHom.exists_injective_factor _ hisurj _ hfinj r hr π hfrange hk
  refine ⟨Θ, hΘ1, hΘ2, hisurj, ?_, fun g g' h => hfinj (congrArg φ h), hΘ3⟩
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    have h1 : φ (FundamentalGroup.map qE a g) ∈
        (φ.toMonoidHom.comp (FundamentalGroup.map qE a)).range := ⟨g, rfl⟩
    rw [hfrange] at h1
    exact h1
  · intro hy
    obtain ⟨g, hg⟩ : φ y ∈ (φ.toMonoidHom.comp (FundamentalGroup.map qE a)).range := by
      rw [hfrange]
      exact hy
    exact ⟨g, φ.injective hg⟩

/-- The projection of the free group to the free product of groups of order two. -/
theorem ker_fold (n : ℕ) :
    (fold : FreeGroup (Fin n) →* InvolutionProduct (Fin n)).ker =
      Subgroup.normalClosure (Set.range fun k => FreeGroup.of k ^ 2) :=
  QuotientGroup.ker_mk' _

/-- **The group of `S` minus the point over infinity.** -/
theorem exists_involutionHom (hn : 1 ≤ n) (hq : IsBranchedOver n q)
    (a : ↥(q ⁻¹' (branchSet n)ᶜ))
    {φ : FundamentalGroup (Compl n) ((branchSet n)ᶜ.restrictPreimage q a) ≃* FreeGroup (Fin n)}
    (hφ : IsFreeBasis φ) (hEU : q ⁻¹' (branchSet n)ᶜ ⊆ q ⁻¹' {∞}ᶜ) :
    ∃ Θ : FundamentalGroup ↥(q ⁻¹' ({∞}ᶜ : Set (OnePoint ℂ))) (preimageIncl q hEU a) →*
        InvolutionProduct (Fin n),
      Function.Injective Θ ∧ Θ.range = InvolutionProduct.parity.ker ∧
        Function.Surjective (FundamentalGroup.map (preimageIncl q hEU) a) ∧
        ∀ g, Θ (FundamentalGroup.map (preimageIncl q hEU) a g) =
          fold (φ (FundamentalGroup.map (⟨_, hq.continuous⟩ : C(_, Compl n)) a g)) := by
  classical
  obtain ⟨Θ, h1, h2, h3, -, -, h4⟩ := exists_partialHom hn hq a hφ
    (Finset.univ.image Option.some) hEU (fun c hk _ hne y => by
      constructor
      · rintro (hy | hy)
        · intro h
          refine hy ?_
          show (q y.1, y.2) ∈ branchSet n ×ˢ (univ : Set ℝ)
          rw [mem_singleton_iff.1 h]
          exact ⟨mem_insert _ _, mem_univ _⟩
        · obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
          exact hne k _ hy
      · intro hy
        by_cases h : q y.1 ∈ branchSet n
        · obtain h | ⟨z, ⟨k, rfl⟩, hz⟩ := h
          · exact absurd h hy
          · refine Or.inr (mem_iUnion₂.2
              ⟨Option.some k, Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩)
            rw [mem_preimage, show Prod.map q id y = (q y.1, y.2) from rfl, ← hz]
            exact hk k y.2
        · exact Or.inl fun hm => h hm.1)
    fold fold_surjective
    InvolutionProduct.parity (fun k => by simp) (by
      rw [ker_fold, Finset.coe_image, Set.image_image, Finset.coe_univ, Set.image_univ]
      rfl)
  exact ⟨Θ, h1, h2, h3, h4⟩

/-- The kernel of the projection of the free group to the orbifold group. -/
theorem ker_freeToOrbifold (n : ℕ) :
    (SphereOrbifold.mk.comp (fold : FreeGroup (Fin n) →* InvolutionProduct (Fin n))).ker =
      Subgroup.normalClosure (insert (meridianValue n none ^ 2)
        (Set.range fun k : Fin n => meridianValue n (Option.some k) ^ 2)) := by
  refine (MonoidHom.surjective_comp_and_ker_comp_eq_normalClosure _ _ fold_surjective (ker_fold n)
    SphereOrbifold.mk_surjective ?_).2
  rw [show fold (meridianValue n none ^ 2) = (allProd n * allProd n)⁻¹ by
    show fold ((List.ofFn FreeGroup.of).prod⁻¹ ^ 2) = _
    rw [map_pow, map_inv, map_list_prod, List.map_ofFn, pow_two, mul_inv_rev]
    rfl]
  refine (QuotientGroup.ker_mk' _).trans (le_antisymm ?_ ?_) <;>
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
  · exact inv_mem_iff.1 (Subgroup.subset_normalClosure (Set.mem_singleton _))
  · exact inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton _))

/-- **The group of the covering surface.** -/
theorem exists_orbifoldHom (hn : 1 ≤ n) (hq : IsBranchedOver n q)
    (a : ↥(q ⁻¹' (branchSet n)ᶜ))
    {φ : FundamentalGroup (Compl n) ((branchSet n)ᶜ.restrictPreimage q a) ≃* FreeGroup (Fin n)}
    (hφ : IsFreeBasis φ) :
    ∃ Θ : FundamentalGroup S (a : S) →* SphereOrbifold n,
      Function.Injective Θ ∧ Θ.range = SphereOrbifold.parity.ker ∧
        Function.Surjective
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, S)) a) ∧
        (FundamentalGroup.map (⟨_, hq.continuous⟩ : C(_, Compl n)) a).range =
          ((InvolutionProduct.parity.comp fold).comp φ.toMonoidHom).ker ∧
        Function.Injective (FundamentalGroup.map (⟨_, hq.continuous⟩ : C(_, Compl n)) a) ∧
        ∀ g, Θ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, S)) a g) =
          SphereOrbifold.mk
            (fold (φ (FundamentalGroup.map (⟨_, hq.continuous⟩ : C(_, Compl n)) a g))) := by
  classical
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6⟩ := exists_partialHom hn hq a hφ Finset.univ
    (U := univ) (subset_univ _) (fun c hk h0 _ y => by
      refine iff_of_true ?_ (mem_univ _)
      by_cases h : q y.1 ∈ branchSet n
      · obtain h | ⟨z, ⟨k, rfl⟩, hz⟩ := h
        · refine Or.inr (mem_iUnion₂.2 ⟨none, Finset.mem_univ _, ?_⟩)
          rw [mem_preimage, show Prod.map q id y = (q y.1, y.2) from rfl, h]
          exact h0 y.2
        · refine Or.inr (mem_iUnion₂.2 ⟨Option.some k, Finset.mem_univ _, ?_⟩)
          rw [mem_preimage, show Prod.map q id y = (q y.1, y.2) from rfl, ← hz]
          exact hk k y.2
      · exact Or.inl fun hm => h hm.1) (SphereOrbifold.mk.comp fold)
    (SphereOrbifold.mk_surjective.comp fold_surjective) SphereOrbifold.parity
    (fun k => by simp) (by
      rw [ker_freeToOrbifold, Finset.coe_univ, Set.image_univ]
      refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
      · rintro (rfl | ⟨k, rfl⟩)
        exacts [⟨none, rfl⟩, ⟨Option.some k, rfl⟩]
      · rintro ⟨_ | k, rfl⟩
        exacts [Or.inl rfl, Or.inr ⟨k, rfl⟩])
  let e : ↥(univ : Set S) ≃ₜ S := Homeomorph.Set.univ S
  have he := FundamentalGroup.map_homeomorph_bijective e (preimageIncl q (subset_univ _) a)
  let E := MulEquiv.ofBijective (FundamentalGroup.map (e : C(↥(univ : Set S), S))
    (preimageIncl q (subset_univ _) a)) he
  have hcomp : ∀ g, FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(q ⁻¹' (branchSet n)ᶜ), S)) a g =
        E (FundamentalGroup.map (preimageIncl q (subset_univ _)) a g) := fun g =>
    FundamentalGroup.map_comp_apply (e : C(↥(univ : Set S), S))
      (preimageIncl q (subset_univ _)) a g
  refine ⟨Θ.comp E.symm.toMonoidHom, h1.comp E.symm.injective, ?_, ?_, h4, h5, fun g => ?_⟩
  · rw [← h2]
    ext x
    exact ⟨fun ⟨w, hw⟩ => ⟨_, hw⟩, fun ⟨w, hw⟩ =>
      ⟨E w, (congrArg Θ (E.symm_apply_apply w)).trans hw⟩⟩
  · intro y
    obtain ⟨g, hg⟩ := h3 (E.symm y)
    exact ⟨g, by rw [hcomp, hg]; exact E.apply_symm_apply y⟩
  · rw [hcomp]
    exact (congrArg Θ (E.symm_apply_apply _)).trans (h6 g)

end Surface.BirmanHilden
