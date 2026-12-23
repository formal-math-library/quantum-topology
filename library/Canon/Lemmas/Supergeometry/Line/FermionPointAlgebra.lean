import Canon.Lemmas.CliffordAlgebra.Products
import Canon.Lemmas.Supergeometry.Line.CliffordAlgebra
import Canon.Lemmas.Supergeometry.Line.FermionLaws
import Canon.Lemmas.Supergeometry.Line.SpinorCoordinates

/-!
# The Clifford algebras of the free fermions

Over a point the twist of degree `-1` takes an object to the Clifford algebra of the spinors on its
core, and that of degree `1` to the one of the opposite form.

## Main results

* `Supermanifold.LineObject.exists_isCliffordAlgebra`: an algebra with a basis of products of
  elements that belong to the points of the core.
* `Supermanifold.FreeFermions.exists_isCliffordAlgebra`,
  `Supermanifold.FreeFermions.exists_isCliffordAlgebra_reverse`: the sections of the twists.
-/

open TopologicalSpace Set Module FurtherTheory
open scoped Manifold

noncomputable section

namespace Fock

variable {X X' I I' : Type*} [InvolutiveNeg X] [InvolutiveNeg X']

/-- Elements of a set with an involution, one of each pair, are a basis of the odd chains. -/
theorem Chain.exists_basis {x : I → X} (h : Function.Bijective (Sum.elim x fun i => -x i)) :
    ∃ b : Basis I ℝ (Chain X), (∀ i, b i = .of (x i)) ∧ ∀ c i, b.repr c i = coeff (x i) c := by
  classical
  have hc (i j) : coeff (x i) (of (x j)) = if i = j then 1 else 0 := by
    split_ifs with hij
    · exact hij ▸ coeff_of_self fun e => Sum.inl_ne_inr (h.1 (a₁ := .inl i) (a₂ := .inr i) e)
    · exact coeff_of_ne (fun e => hij (Sum.inl_injective (h.1 (a₁ := .inl i) (a₂ := .inl j) e)))
        fun e => Sum.inl_ne_inr (h.1 (a₁ := .inl i) (a₂ := .inr j) e)
  have hx i : of (x i) ∈ Submodule.span ℝ (range fun i => of (x i)) :=
    Submodule.subset_span ⟨i, rfl⟩
  let b : Basis I ℝ (Chain X) := .mk (v := fun i => of (x i))
    (linearIndependent_iff'.2 fun s g hg i hi => by
      simpa [hc, hi] using congrArg (coeff (x i)) hg) fun c _ => apply_mem LinearMap.id (fun z => by
        obtain ⟨i | i, rfl⟩ := h.2 z
        exacts [hx i, (of_neg (x i)).symm ▸ neg_mem (hx i)]) c
  have hb i : b i = of (x i) := Basis.mk_apply _ _ i
  refine ⟨b, hb, fun c i => LinearMap.congr_fun (b.ext fun j => ?_ : b.coord i = coeff (x i)) c⟩
  rw [b.coord_apply, b.repr_self, Finsupp.single_apply, hb, hc]
  exact if_congr eq_comm rfl rfl

/-- The same with copies of the set, of which there is at most one. -/
theorem bijective_sigma {m : ℕ} [Subsingleton (Fin m)] {x : I → X}
    (h : Function.Bijective (Sum.elim x fun i => -x i)) (k : I → Fin m) : Function.Bijective
      (Sum.elim (fun i => ⟨k i, x i⟩) fun i => (⟨k i, -x i⟩ : Σ _ : Fin m, X)) := by
  have e : (Sigma.snd : (Σ _ : Fin m, X) → X) ∘ Sum.elim (fun i => ⟨k i, x i⟩)
      (fun i => ⟨k i, -x i⟩) = Sum.elim x fun i => -x i := by
    funext i
    rcases i with i | i <;> rfl
  have hs : Function.Injective (Sigma.snd : (Σ _ : Fin m, X) → X) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ rfl
    exact congrArg (Sigma.mk · x) (Subsingleton.elim i j)
  exact (e.symm ▸ h).of_comp_left hs

attribute [local instance] sumNeg in
/-- The same for a disjoint union. -/
theorem bijective_sumMap {x : I → X} {x' : I' → X'}
    (h : Function.Bijective (Sum.elim x fun i => -x i))
    (h' : Function.Bijective (Sum.elim x' fun i => -x' i)) :
    Function.Bijective (Sum.elim (Sum.map x x') fun i => -Sum.map x x' i) := by
  refine (congrArg Function.Bijective (funext ?_)).mp
    ((h.sumMap h').comp (Equiv.sumSumSumComm I I' I I').bijective)
  rintro ((i | i) | i | i) <;> rfl

end Fock

namespace Supermanifold

open LineFamily LineBordism LineBordism.Over

variable {S : Supermanifold.{0}}

/-- A basis of the sections over a point is a basis over the real numbers. -/
theorem ModuleSheaf.IsBasis.bijective_real (hS : S.IsPoint) {V : ModuleSheaf S} {ι : Type}
    [Fintype ι] {e : ι → V.sections ⊤} (he : V.IsBasis e) :
    Function.Bijective (Fintype.linearCombination ℝ e) := by
  obtain ⟨-, hS, ⟨hu⟩⟩ := hS
  have key (c : ι → ℝ) : Fintype.linearCombination ℝ e c = ∑ i,
      algebraMap ℝ (S.functions ⊤) (c i) • V.restrict le_rfl (e i) := by
    simp [Fintype.linearCombination_apply, V.restrict_refl]
  refine ⟨fun c d h => funext fun i => ?_, fun x => ?_⟩
  · have h := congrFun (he.eq_of_sum_eq le_rfl ((key c).symm.trans (h.trans (key d)))) i
    have h := congrArg (S.evalAt (⟨default, trivial⟩ : (⊤ : Opens S.space))) h
    rwa [AlgHom.commutes, AlgHom.commutes] at h
  · obtain ⟨a, rfl⟩ := he.exists_eq_sum le_rfl x
    choose c hc using fun i => exists_eq_algebraMap hS (a i)
    exact ⟨c, (key c).trans (Finset.sum_congr rfl fun i _ => by rw [hc])⟩

namespace LineBordism.MovingFrame

variable {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {n : ℤ} {U : Opens S.space} {s : U}
  {I : Type} {p : I → B.MovingFrame n.natAbs U}

/-- Frames in all components, one in each pair, give a basis of the coefficients. -/
theorem exists_basis_coeff
    (h : Function.Bijective (Sum.elim (fun i => (p i).piece s) fun i => -(p i).piece s)) :
    ∃ b : Basis I ℝ (Dual ℝ (B.fibreSpinors n.natAbs s.1)), ∀ i, b i = (p i).coeff s := by
  obtain ⟨b, hb, -⟩ := Fock.Chain.exists_basis h
  exact ⟨b.map chainEquiv, fun i => (b.map_apply _ i).trans
    ((congrArg _ (hb i)).trans ((p i).chainEquiv_piece s))⟩

theorem linearIndependent_map
    (h : ∃ b : Basis I ℝ (Dual ℝ (B.fibreSpinors n.natAbs s.1)), ∀ i, b i = (p i).coeff s)
    {l : List I} (hl : l.Nodup) : LinearIndependent ℝ fun i => ((l.map p).get i).coeff s := by
  obtain ⟨b, hb⟩ := h
  have e : (fun i => ((l.map p).get i).coeff s) = b ∘ fun i => l.get (i.cast (List.length_map p)) :=
    funext fun i => by simp [hb]
  rw [e]
  exact b.linearIndependent.comp _ (hl.injective_get.comp (Fin.cast_injective _))

/-- If the harmonic spinors are determined by their values at the ends, the products of the
coefficients that form a basis are a basis of the Fock space. -/
theorem exists_basis_product [LinearOrder I] (hB : ∀ f : B.fibreSpinors n.natAbs s.1,
      (∀ i a, a.1.point.1 ∈ frontier B.core → f.1 (i, a) = 0) → f = 0)
    (h : ∃ b : Basis I ℝ (Dual ℝ (B.fibreSpinors n.natAbs s.1)), ∀ i, b i = (p i).coeff s) :
    ∃ b : Basis (Finset I) ℝ (B.FockSpace n.natAbs s.1), ∀ t, b t = product (t.sort.map p) s := by
  obtain ⟨b, hb⟩ := h
  have h : Submodule.span ℝ {x : ExteriorAlgebra ℝ (Dual ℝ (B.fibreSpinors n.natAbs s.1)) |
      ∃ f : B.fibreSpinors n.natAbs s.1, (∀ i a, a.1.point.1 ∈ frontier B.core → f.1 (i, a) = 0) ∧
        ∃ z, CliffordAlgebra.contractLeft (Dual.eval ℝ _ f) z = x} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨f, hf, z, rfl⟩
    rw [hB f hf, map_zero, map_zero, LinearMap.zero_apply]
  have e (t : Finset I) : (t.sort.map fun i => ExteriorAlgebra.ι ℝ (b i)) =
      (t.sort.map p).map fun p => ExteriorAlgebra.ι ℝ (p.coeff s) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => congrArg _ (hb i)
  exact ⟨b.ExteriorAlgebra.map (Submodule.quotEquivOfEqBot _ h).symm, fun t =>
    (Basis.map_apply _ _ _).trans (congrArg Submodule.Quotient.mk
      ((b.exteriorAlgebra_eq_prod t).trans (congrArg List.prod (e t))))⟩

end LineBordism.MovingFrame

namespace LineFamily

variable {Y : LineFamily S} {A : Set Y.total.space} [Finite A] {s : S.space}

/-- The spin double cover of a finite set is discrete. -/
theorem eq_of_mk_eq {a b : Y.spinProj A ⁻¹' {s}}
    (h : ConnectedComponents.mk a = ConnectedComponents.mk b) : a = b := by
  have : Finite (Y.Spin A) := .of_surjective
    (fun p : A × Bool => bif p.2 then (Spin.surjective_point p.1).choose else
      -(Spin.surjective_point p.1).choose) fun a => by
    rcases Spin.point_eq_iff.1 (Spin.surjective_point a.point).choose_spec with e | e
    · exact ⟨(a.point, true), e⟩
    · exact ⟨(a.point, false), neg_eq_iff_eq_neg.2 e⟩
  rwa [ConnectedComponents.coe_eq_coe, connectedComponent_eq_singleton,
    connectedComponent_eq_singleton, singleton_eq_singleton_iff] at h

/-- Points of the spin double cover of a finite set, one above each point, belong to all its
components, one in each pair. -/
theorem bijective_mk {I : Type*} {b : I → Y.spinProj A ⁻¹' {s}}
    (hb : Function.Bijective fun i => (b i).1.point) : Function.Bijective
      (Sum.elim (fun i => (.mk (b i) : Y.SpinComponents A s)) fun i => -.mk (b i)) := by
  refine ⟨.sumElim (fun i j e => ?_) (fun i j e => ?_) fun i j e => ?_, fun c => ?_⟩
  · exact hb.1 (congrArg (fun a => a.1.point) (eq_of_mk_eq e))
  · exact hb.1 (congrArg (fun a => a.1.point) (eq_of_mk_eq (neg_injective e)))
  · have e : (b i).1 = -(b j).1 := congrArg Subtype.val (eq_of_mk_eq e)
    obtain rfl := hb.1 ((congrArg Spin.point e).trans (Spin.point_neg _))
    exact Spin.neg_ne_self _ e.symm
  · obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq c
    obtain ⟨i, hi⟩ := hb.2 a.point
    rcases Spin.point_eq_iff.1 hi with e | e
    · exact ⟨.inl i, congrArg ConnectedComponents.mk (Subtype.ext e)⟩
    · exact ⟨.inr i, congrArg ConnectedComponents.mk (Subtype.ext (neg_eq_iff_eq_neg.2 e))⟩

end LineFamily

namespace LineObject

variable {Y : LineObject S}

/-- The core of an object over a point has frames, one at each point. -/
theorem exists_frames (hS : S.IsPoint) (Y : LineObject S) {k : ℕ} (i : Fin k) :
    ∃ p : Y.core.space → Y.refl.MovingFrame k ⊤, ∀ y s, ((p y).2.1 s).point.1 = Y.incl y := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  choose c hc hy using fun y => Y.exists_chart (Y.incl y)
  let a (y : Y.core.space) : Y.refl.family.Frame Y.refl.core :=
    (1, ⟨⟨c y, hc y⟩, ⟨⟨Y.incl y, (core_refl Y).superset ⟨y, rfl⟩⟩, hy y⟩⟩)
  exact ⟨fun y => (i, ⟨.const _ (a y), fun _ => Subsingleton.elim _ _⟩), fun _ _ => rfl⟩

/-- Frames at the points of the core, one at each, belong to all components of the spin double cover,
one in each pair. -/
theorem bijective_piece (hS : S.IsPoint) {n : ℤ} [Subsingleton (Fin n.natAbs)]
    {p : Y.core.space → Y.refl.MovingFrame n.natAbs ⊤}
    (hp : ∀ y s, ((p y).2.1 s).point.1 = Y.incl y) (s : (⊤ : Opens S.space)) :
    Function.Bijective (Sum.elim (fun y => (p y).piece s) fun y => -(p y).piece s) := by
  have := Y.finite_core hS
  have : Finite Y.refl.core := .of_surjective (fun y => ⟨Y.incl y, (core_refl Y).superset ⟨y, rfl⟩⟩)
    fun x => ((core_refl Y).subset x.2).imp fun _ => Subtype.ext
  have hy y : ((p y).2.1 s).toSpin.point.1 = Y.incl y :=
    (congrArg Subtype.val ((p y).2.1 s).point_toSpin).trans (hp y s)
  refine Fock.bijective_sigma (LineFamily.bijective_mk
    (b := fun y => ⟨((p y).2.1 s).toSpin, Frame.proj_toSpin ((p y).2.2 s)⟩) ⟨fun y z e => ?_,
      fun x => ?_⟩) fun y => (p y).1
  · exact Y.isEmbedding_incl.1.injective ((hy y).symm.trans ((congrArg Subtype.val e).trans (hy z)))
  · exact ((core_refl Y).subset x.2).imp fun y e => Subtype.ext ((hy y).trans e)

/-- The coefficients in these frames are a basis of the functionals on the spinors. -/
theorem exists_basis_coeff (hS : S.IsPoint) {n : ℤ} [Subsingleton (Fin n.natAbs)]
    {p : Y.core.space → Y.refl.MovingFrame n.natAbs ⊤}
    (hp : ∀ y s, ((p y).2.1 s).point.1 = Y.incl y) (s : (⊤ : Opens S.space)) :
    ∃ b : Basis Y.core.space ℝ (Dual ℝ (Y.refl.fibreSpinors n.natAbs s.1)),
      ∀ y, b y = (p y).coeff s :=
  MovingFrame.exists_basis_coeff (bijective_piece hS hp s)

/-- An algebra with a basis of products of anticommuting elements `x [y]`, one for each point `y` of
the core of an object over a point, is the Clifford algebra of the spinors on the core if their
squares are the signs of the time on the positive side. -/
theorem exists_isCliffordAlgebra (hS : S.IsPoint) (Y : LineObject S) [Fintype Y.core.space]
    [LinearOrder Y.core.space] {V : Type} [AddCommGroup V] [Module ℝ V] {m : V →ₗ[ℝ] V →ₗ[ℝ] V}
    {e : V} (he : ∀ x, m x e = x) (ha : ∀ x y z, m (m x y) z = m x (m y z))
    {x : List Y.core.space → V}
    (hx : Function.Bijective (Fintype.linearCombination ℝ fun t : Finset Y.core.space => x t.sort))
    (hm : ∀ l l' : List Y.core.space, (l ++ l').Nodup → m (x l) (x l') = x (l ++ l'))
    (hε : ∀ y, m (x [y]) (x [y]) = (Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) • x [])
    (h : ∀ y z, x [y, z] + x [z, y] = 0) {c : Y.core.space → LineChart Y.total}
    (hc : ∀ y, c y ∈ Y.atlas) (hy : ∀ y, Y.incl y ∈ (c y).domain) (σ : Y.core.space → ℤˣ) :
    ∃ j, Y.IsCliffordAlgebra m e j ∧ ∀ a (r : Y.core.space → ℝ), (∀ y, IsMultipleAt a.1
      (Y.incl.pullback (c y).domain (c y).coords.odd) y ((σ y : ℤ) * r y)) →
        j a = ∑ y, ((Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) * r y : ℝ) • x [y] := by
  obtain ⟨i, hi, hi'⟩ := Y.exists_coordinates hS hc hy
  obtain ⟨Q, hQ, -⟩ := Y.existsUnique_isGreenForm hS
  let ε (y) : ℤˣ := Y.direction ⟨Y.incl y, y, rfl⟩
  have hu (u : ℤˣ) : ((u : ℤ) : ℝ) * (u : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hu' (u : ℤˣ) (x : ℝ) : ((u : ℤ) * x) ^ 2 = x ^ 2 := by rw [mul_pow, sq, hu, one_mul]
  let E := i.trans (.piCongrRight fun y => DistribMulAction.toLinearEquiv ℝ ℝ (ε y * σ y))
  have hE (a y) : E a y = (ε y : ℤ) * ((σ y : ℤ) * i a y) :=
    (zsmul_eq_mul _ _).trans ((congrArg (· * i a y) (Int.cast_mul _ _)).trans (mul_assoc _ _ _))
  obtain ⟨φ, h, h', hφ⟩ := CliffordAlgebra.exists_linearEquiv_of_lists (Q := Q) he ha hx hm
    (ε := fun y => (ε y : ℤ)) (fun y => (hε y).trans (Int.cast_smul_eq_zsmul ℝ _ _).symm)
    (fun y z _ => h y z) E fun a => (hi' Q hQ a).trans ((finsum_eq_sum_of_fintype _).trans
      (Finset.sum_congr rfl fun y _ => congrArg _ (by rw [hE, hu', hu'])))
  refine ⟨Fintype.linearCombination ℝ (fun y => x [y]) ∘ₗ E.toLinearMap, ⟨Q, φ, hQ, h, h', hφ⟩,
    fun a r hr => Finset.sum_congr rfl fun y _ => congrArg (· • x [y]) ((hE a y).trans ?_)⟩
  rw [(Y.existsUnique_isMultipleAt hS (hc y) (hy y) a).unique (hi a y) (hr y), ← mul_assoc
    ((σ y : ℤ) : ℝ), hu, one_mul]

theorem direction_reverse (Y : LineObject S) (y : range Y.incl) :
    Y.reverse.direction y = -Y.direction y := by
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y.1
  refine Y.reverse.direction_eq hc hy ((Y.eventually_mem_side_iff hc y hy).mono fun x h => ?_)
  rw [Units.val_neg, Int.cast_neg, neg_mul, neg_pos]
  exact h.2

end LineObject

namespace FreeFermions

variable {n : ℤ} {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : FreeFermions n T)
  {A : LineObject.ToPoint S}

section

variable {p : A.1.core.space → (refl A).MovingFrame n.natAbs ⊤} (hS : S.IsPoint)
  [Subsingleton (Fin n.natAbs)] (hp : ∀ y s, ((p y).2.1 s).point.1 = A.1.incl y)
include hS hp

/-- Over a point the products of the insertions at the points of the core are a basis. -/
theorem isBasis_insert_sort [Fintype A.1.core.space] [LinearOrder A.1.core.space] :
    (T.obj (refl A)).IsBasis fun t : Finset A.1.core.space => F.insert _ (t.sort.map p) :=
  F.isBasis_insert (refl A) _ fun s => MovingFrame.exists_basis_product (fun _ hf => Subtype.ext
    (funext fun a => hf a.1 a.2 (mem_frontier_core_iff.2 (.inr (surjective_outgoing_refl A.1 _)))))
      (LineObject.exists_basis_coeff hS hp s)

theorem glue_insert_map {l l' : List A.1.core.space} (h : (l ++ l').Nodup) :
    (T.glue (.reflRight (refl A))).app ⊤ (F.insert _ (l.map p)) (F.insert _ (l'.map p)) =
      F.insert _ ((l ++ l').map p) := by
  have e : (l ++ l').map p = l.map p ++ l'.map p := List.map_append
  exact (F.glue_insert_left (refl A) (List.forall₂_same.2 fun q _ =>
    q.isImage_self (outgoing_refl_comp A.1)) _ fun s => e ▸ MovingFrame.linearIndependent_map
      (LineObject.exists_basis_coeff hS hp s) h).trans (congrArg (F.insert _) e.symm)

end

theorem glue_insert_self_point {q : (refl A).MovingFrame n.natAbs ⊤} {y : A.1.core.space}
    (hq : ∀ s, (q.2.1 s).point.1 = A.1.incl y) :
    (T.glue (.reflRight (refl A))).app ⊤ (F.insert _ [q]) (F.insert _ [q]) =
      -(n.sign * A.1.direction ⟨A.1.incl y, y, rfl⟩ : ℤ) • F.insert (refl A) [] :=
  F.glue_insert_self A (.reflRight (refl A)) rfl q (A.1.direction ⟨A.1.incl y, y, rfl⟩) fun s => by
    rw [← show (⟨_, (core_refl A.1).subset (q.2.1 s).point.2⟩ : range A.1.incl) =
      ⟨A.1.incl y, y, rfl⟩ from Subtype.ext (hq s)]
    exact LineObject.eventually_isSquare (q.2.1 s).2.1.2 (q.2.1 s).2.2.2

theorem insert_pair_add_swap {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁)
    {U : Opens S.space} (q r : B.MovingFrame n.natAbs U) :
    F.insert B [q, r] + F.insert B [r, q] = 0 := by
  have h := F.insert_append B [q] r
  rw [List.length_singleton, pow_one, neg_one_smul] at h
  exact add_eq_zero_iff_eq_neg.2 h

/-- Over a point the twist of degree `-1` takes an object to the Clifford algebra of the spinors on
its core.  A spinor with the coefficients `r y` in frames `p y` at the points of the core is the sum
of the insertions `± r y` in these frames, with the signs of the time on the positive side. -/
theorem exists_isCliffordAlgebra (hS : S.IsPoint) (F : FreeFermions (-1) T)
    {m : Gluing (refl A) (refl A) (refl A)} (hm : m.first = .id _)
    {p : A.1.core.space → (refl A).MovingFrame 1 ⊤}
    (hp : ∀ y s, ((p y).2.1 s).point.1 = A.1.incl y) :
    ∃ j, A.1.IsCliffordAlgebra ((T.glue m).app ⊤) (T.one A) j ∧ ∀ a (r : A.1.core.space → ℝ),
      (∀ y s, IsMultipleAt a.1 (A.1.incl.pullback _ ((p y).2.1 s).2.1.1.coords.odd) y
        ((((p y).2.1 s).1 : ℤ) * r y)) → j a = ∑ᶠ y,
          ((A.1.direction ⟨A.1.incl y, y, rfl⟩ : ℤ) * r y) • F.insert (refl A) [p y] := by
  classical
  obtain rfl := Gluing.eq_reflRight hm
  have := A.1.finite_core hS
  have := Fintype.ofFinite A.1.core.space
  let : LinearOrder A.1.core.space := linearOrderOfSTO WellOrderingRel
  have : Subsingleton (Fin (-1 : ℤ).natAbs) := inferInstanceAs (Subsingleton (Fin 1))
  let s₀ : (⊤ : Opens S.space) := ⟨hS.2.2.some.default, trivial⟩
  have h₁ (x) : (T.glue (.reflRight (refl A))).app ⊤ x (T.one A) = x :=
    (congrArg _ ((T.obj (refl A)).restrict_refl _ _).symm).trans
      (T.glue_one (.reflRight (refl A)) (outgoing_refl_comp A.1) ⊤ x)
  have h := A.1.exists_isCliffordAlgebra hS h₁
    (fun a b x => (T.glue_reflRight_assoc (refl A) a b x).symm)
    (x := fun l => F.insert (refl A) (l.map p)) ((F.isBasis_insert_sort hS hp).bijective_real hS)
    (fun l l' => F.glue_insert_map hS hp) (fun y => (F.glue_insert_self_point (hp y)).trans
      (congrArg (· • F.insert (refl A) []) (by simp)))
    (fun y z => F.insert_pair_add_swap (refl A) (p y) (p z)) (fun y => ((p y).2.1 s₀).2.1.2)
    (fun y => hp y s₀ ▸ ((p y).2.1 s₀).2.2.2) fun y => ((p y).2.1 s₀).1
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj, fun a r hr => (h a r fun y => hr y s₀).trans (finsum_eq_sum_of_fintype _).symm⟩

/-- Over a point the twist of degree one takes an object to the Clifford algebra of the object with
the sides exchanged, that is, of the opposite form. -/
theorem exists_isCliffordAlgebra_reverse (hS : S.IsPoint) (F : FreeFermions 1 T)
    {m : Gluing (refl A) (refl A) (refl A)} (hm : m.first = .id _) :
    ∃ j, A.1.reverse.IsCliffordAlgebra ((T.glue m).app ⊤) (T.one A) j := by
  classical
  obtain rfl := Gluing.eq_reflRight hm
  obtain ⟨p, hp⟩ := LineObject.exists_frames hS A.1 (0 : Fin 1)
  have := A.1.finite_core hS
  have := Fintype.ofFinite A.1.core.space
  let : LinearOrder A.1.core.space := linearOrderOfSTO WellOrderingRel
  let : Fintype A.1.reverse.core.space := ‹Fintype A.1.core.space›
  let : LinearOrder A.1.reverse.core.space := ‹LinearOrder A.1.core.space›
  have : Subsingleton (Fin (1 : ℤ).natAbs) := inferInstanceAs (Subsingleton (Fin 1))
  let s₀ : (⊤ : Opens S.space) := ⟨hS.2.2.some.default, trivial⟩
  have h₁ (x) : (T.glue (.reflRight (refl A))).app ⊤ x (T.one A) = x :=
    (congrArg _ ((T.obj (refl A)).restrict_refl _ _).symm).trans
      (T.glue_one (.reflRight (refl A)) (outgoing_refl_comp A.1) ⊤ x)
  have h₂ (y : A.1.core.space) : -(Int.sign 1 * (A.1.direction ⟨A.1.incl y, y, rfl⟩ : ℤ)) =
      A.1.reverse.direction ⟨A.1.incl y, y, rfl⟩ :=
    (by simp : _ = ((-A.1.direction ⟨A.1.incl y, y, rfl⟩ : ℤˣ) : ℤ)).trans
      (congrArg Units.val (A.1.direction_reverse ⟨A.1.incl y, y, rfl⟩).symm)
  have h := A.1.reverse.exists_isCliffordAlgebra hS h₁
    (fun a b x => (T.glue_reflRight_assoc (refl A) a b x).symm)
    (x := fun l => F.insert (refl A) (l.map p)) ((F.isBasis_insert_sort hS hp).bijective_real hS)
    (fun l l' => F.glue_insert_map hS hp) (fun y => (F.glue_insert_self_point (hp y)).trans
      (congrArg (· • F.insert (refl A) []) (h₂ y)))
    (fun y z => F.insert_pair_add_swap (refl A) (p y) (p z)) (fun y => ((p y).2.1 s₀).2.1.2)
    (fun y => hp y s₀ ▸ ((p y).2.1 s₀).2.2.2) fun y => ((p y).2.1 s₀).1
  exact h.imp fun _ h => h.1

end FreeFermions

end Supermanifold

end
