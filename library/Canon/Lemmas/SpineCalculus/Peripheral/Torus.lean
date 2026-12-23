/-
The singular class of a peripheral class is injective when the surface is a union of tori.
-/
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.SpineCalculus.Peripheral.CycleLaws
import Canon.Lemmas.SpineCalculus.Peripheral.FluxClass
import Canon.Lemmas.SpineCalculus.Peripheral.Surjective
import Canon.Lemmas.ThreeDIndex.PeripheralBasis
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.OrzechProperty

/-!
# Peripheral homology of torus cusps is singular homology

When the truncation surface is a disjoint union of `r` embedded tori, the windings of their
coordinates map the singular cycles onto `ℤ ^ (2 r)`.  There are at most `r` cusps, since each
meets a torus and no torus meets two, and the peripheral homology has rank twice their number.
As it maps onto the cycles modulo boundaries, that map is bijective.

## Main results

* `SpineCalculus.fluxClass_injective`: no class but zero bounds on the surface.
* `SpineCalculus.existsUnique_isImageClass_refl`: each class of one triangulation is one class of
  another of the same surface.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology
open CategoryTheory Simplicial Opposite Finset Topology

universe u

namespace SpineCalculus

variable {M : Type u} [TopologicalSpace M] {S : Set M}

open Classical in
/-- The winding of a map of `S` to the circle along the simplices that lie in `S`. -/
def windingAlong (S : Set M) (ℓ : C(S, Circle)) : singularChain M 1 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun e =>
    if h : ∀ z, SingularSimplex.toMap e z ∈ S then
      circleCochain ℤ 1 (SingularSimplex.ofMap (ℓ.comp ⟨fun z => ⟨SingularSimplex.toMap e z, h z⟩,
        (SingularSimplex.toMap e).continuous.subtype_mk h⟩))
    else 0

/-- The winding along one simplex in `S`. -/
theorem windingAlong_single (ℓ : C(S, Circle)) (e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌)
    (h : ∀ z, SingularSimplex.toMap e z ∈ S) :
    windingAlong S ℓ (Finsupp.single e 1) =
      circleCochain ℤ 1 (SingularSimplex.ofMap (ℓ.comp ⟨fun z => ⟨SingularSimplex.toMap e z, h z⟩,
        (SingularSimplex.toMap e).continuous.subtype_mk h⟩)) := by
  simp [windingAlong, h]

/-- The winding kills the boundaries in `S`. -/
theorem windingAlong_boundariesIn (ℓ : C(S, Circle)) :
    boundariesIn S ≤ LinearMap.ker (windingAlong S ℓ) := by
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, mem_singularChainsIn_iff] at hc
  rw [LinearMap.mem_ker, ← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum]
  refine sum_eq_zero fun e he => ?_
  rw [← Finsupp.smul_single_one e (c e), map_smul, map_smul]
  refine smul_eq_zero_of_right _ ?_
  have hS := hc e he
  rw [singularChainBoundary_single_succ, Fin.sum_univ_three]
  have hface : ∀ i : Fin 3, ∀ z,
      SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of M)).δ i e) z ∈ S := fun i z => by
    conv in SingularSimplex.toMap _ => rw [← SingularSimplex.ofMap_toMap e,
      SingularSimplex.δ_ofMap, SingularSimplex.toMap_ofMap]
    exact hS _
  simp only [map_add, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    even_two.neg_one_pow, one_smul, neg_smul, map_neg]
  rw [windingAlong_single ℓ _ (hface 0), windingAlong_single ℓ _ (hface 1),
    windingAlong_single ℓ _ (hface 2), ← sub_eq_add_neg]
  have hcoc := circleCochain_mem_oneCocycles (A := ℤ) 1
  rw [SingularCochain.mem_oneCocycles] at hcoc
  exact hcoc (SingularSimplex.ofMap (ℓ.comp ⟨fun z => ⟨SingularSimplex.toMap e z, hS z⟩,
    (SingularSimplex.toMap e).continuous.subtype_mk hS⟩))

/-- The winding on classes. -/
def windingClassOn (ℓ : C(S, Circle)) : singularChain M 1 ⧸ boundariesIn S →ₗ[ℤ] ℤ :=
  (boundariesIn S).liftQ (windingAlong S ℓ) (windingAlong_boundariesIn ℓ)

variable [T2Space M] {r : ℕ} {e : Fin r → Circle × Circle → M}

/-- A coordinate of the `i`-th torus, and `1` on the others, is continuous on the union. -/
theorem exists_coordinate (he : ∀ i, IsEmbedding (e i))
    (hd : Pairwise (Function.onFun Disjoint fun i => Set.range (e i)))
    (hu : ⋃ i, Set.range (e i) = S) (i : Fin r) (π : C(Circle × Circle, Circle)) :
    ∃ ℓ : C(S, Circle), (∀ w (h : e i w ∈ S), ℓ ⟨e i w, h⟩ = π w) ∧
      ∀ j, j ≠ i → ∀ w (h : e j w ∈ S), ℓ ⟨e j w, h⟩ = 1 := by
  classical
  let A : Set S := Subtype.val ⁻¹' Set.range (e i)
  have hclosed : ∀ j, IsClosed (Set.range (e j)) := fun j =>
    (isCompact_range (he j).continuous).isClosed
  have hAopen : IsOpen A := by
    have hc : A = (Subtype.val ⁻¹' ⋃ j : {j // j ≠ i}, Set.range (e j.1))ᶜ := by
      refine Set.ext fun y => ⟨fun hy hy' => ?_, fun hy => ?_⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy'
        exact Set.disjoint_left.1 (hd j.2) hj hy
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hu.ge y.2)
        rcases eq_or_ne j i with rfl | hji
        · exact hj
        · exact absurd (Set.mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩) hy
    rw [hc]
    exact ((isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hclosed j.1).preimage
      continuous_subtype_val).isOpen_compl
  let inv := (he i).toHomeomorph.symm
  let f : S → Circle := fun y => if h : (y : M) ∈ Set.range (e i) then π (inv ⟨y, h⟩) else 1
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ A
    · refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hAopen.mem_nhds hy)
      refine (π.continuous.comp (inv.continuous.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) fun w : A => w.2))).congr fun w => ?_
      show _ = dite _ _ _
      rw [dif_pos (show (w.1 : M) ∈ Set.range (e i) from w.2)]
      rfl
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [((hclosed i).preimage continuous_subtype_val).isOpen_compl.mem_nhds hy]
        with w hw
      show _ = dite _ _ _
      rw [dif_neg (show (w : M) ∉ Set.range (e i) from hw)]
  refine ⟨⟨f, hf⟩, fun w h => ?_, fun j hj w h => ?_⟩
  · have hm : e i w ∈ Set.range (e i) := ⟨w, rfl⟩
    show f ⟨e i w, h⟩ = π w
    rw [show f ⟨e i w, h⟩ = π (inv ⟨e i w, hm⟩) from dif_pos hm]
    exact congrArg π ((he i).toHomeomorph.symm_apply_apply w)
  · exact dif_neg fun hm => Set.disjoint_left.1 (hd hj) ⟨w, rfl⟩ hm

omit [T2Space M] in
/-- The winding along a loop of the `i`-th torus. -/
theorem windingAlong_ofPath (ℓ : C(S, Circle)) {P : M} (γ : Path P P) (hγ : ∀ t, γ t ∈ S)
    {z : Circle} (ζ : Path z z) (hζ : ∀ t, ℓ ⟨γ t, hγ t⟩ = ζ t) :
    windingAlong S ℓ (Finsupp.single (SingularSimplex.ofPath γ) 1) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv z
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ζ))) := by
  have hmem : ∀ s, SingularSimplex.toMap (SingularSimplex.ofPath γ) s ∈ S := fun s => by
    rw [SingularSimplex.toMap_ofPath]
    exact hγ _
  rw [windingAlong_single ℓ _ hmem]
  refine Eq.trans (congrArg (circleCochain ℤ 1) ?_)
    ((circleCochain_ofPath ℤ (1 : ℤ) ζ).trans (by simp))
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofPath]
  show ℓ ⟨SingularSimplex.toMap (SingularSimplex.ofPath γ) s, _⟩ = _
  simp only [SingularSimplex.toMap_ofPath]
  exact hζ _

/-- The coordinates of the tori map the cycles in `S` onto `ℤ ^ (2 r)`. -/
theorem exists_windings (he : ∀ i, IsEmbedding (e i))
    (hd : Pairwise (Function.onFun Disjoint fun i => Set.range (e i)))
    (hu : ⋃ i, Set.range (e i) = S) :
    ∃ W : singularChain M 1 ⧸ boundariesIn S →ₗ[ℤ] (Fin r × Bool → ℤ),
      ∀ k, ∃ c ∈ singularChainsIn M S 1, singularChainBoundary M 1 c = 0 ∧
        W (chainClass S c) = Pi.single k 1 := by
  classical
  let π : Bool → C(Circle × Circle, Circle) := fun b =>
    if b then ⟨Prod.snd, continuous_snd⟩ else ⟨Prod.fst, continuous_fst⟩
  choose ℓ hℓ hℓ' using fun k : Fin r × Bool => exists_coordinate he hd hu k.1 (π k.2)
  refine ⟨LinearMap.pi fun k => windingClassOn (ℓ k), fun k => ?_⟩
  let inc : Bool → C(Circle, Circle × Circle) := fun b =>
    if b then (ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)
    else (ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)
  let γ : Path (e k.1 (inc k.2 (Circle.exp 0))) (e k.1 (inc k.2 (Circle.exp 0))) :=
    (Circle.loop 0 1).map ((he k.1).continuous.comp (inc k.2).continuous)
  have hγ : ∀ t, γ t ∈ S := fun t => hu.le (Set.mem_iUnion.2 ⟨k.1, _, rfl⟩)
  refine ⟨Finsupp.single (SingularSimplex.ofPath γ) 1,
    single_mem_singularChainsIn_of_forall_mem _ (fun s => ?_) 1, ?_, ?_⟩
  · rw [SingularSimplex.toMap_ofPath]
    exact hγ _
  · rw [singularChainBoundary_single_one, SingularSimplex.toMap_ofPath,
      SingularSimplex.toMap_ofPath]
    have h1 : (⟨(stdSimplex.vertex (1 : Fin 2) : stdSimplex ℝ (Fin 2)) 1,
        SingularSimplex.coord_one_mem _⟩ : unitInterval) = 1 := Subtype.ext (by simp)
    have h0 : (⟨(stdSimplex.vertex (0 : Fin 2) : stdSimplex ℝ (Fin 2)) 1,
        SingularSimplex.coord_one_mem _⟩ : unitInterval) = 0 := Subtype.ext (by simp)
    rw [h1, h0, γ.target, γ.source, sub_self]
  funext l
  rw [LinearMap.pi_apply]
  show windingAlong S (ℓ l) (Finsupp.single (SingularSimplex.ofPath γ) 1) = _
  rcases eq_or_ne l k with rfl | hlk
  · rw [Pi.single_eq_same, windingAlong_ofPath (ℓ l) γ hγ (Circle.loop 0 1) fun t => ?_]
    · rw [Circle.fundamentalGroupEquiv_loop]
      rfl
    · show ℓ l ⟨e l.1 (inc l.2 (Circle.loop 0 1 t)), _⟩ = _
      refine (hℓ l _ _).trans ?_
      obtain ⟨i, b⟩ := l
      cases b <;> rfl
  · rw [Pi.single_eq_of_ne hlk, windingAlong_ofPath (ℓ l) γ hγ (Path.refl 1) fun t => ?_]
    · rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (1 : Circle))) =
        1 from rfl, map_one]
      rfl
    · show ℓ l ⟨e k.1 (inc k.2 (Circle.loop 0 1 t)), _⟩ = _
      rcases eq_or_ne k.1 l.1 with h1 | h1
      · have h2 : l.2 ≠ k.2 := fun e' => hlk (Prod.ext h1.symm e')
        have key : ∀ (i : Fin r) (w : Circle × Circle) (h : e i w ∈ S), i = l.1 →
            ℓ l ⟨e i w, h⟩ = π l.2 w := by
          rintro _ w h rfl
          exact hℓ l w h
        refine (key _ _ _ h1).trans ?_
        obtain ⟨i, b⟩ := l
        obtain ⟨i', b'⟩ := k
        cases b <;> cases b' <;> first
          | exact absurd rfl h2
          | rfl
      · exact hℓ' l k.1 h1 _ _

/-- A surface made of `r` tori has at most `r` cusps. -/
theorem card_cusp_le {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
    (he : ∀ i, IsEmbedding (e i)) (hu : ⋃ i, Set.range (e i) = T.truncationSurface) :
    Fintype.card T.Cusp ≤ r := by
  classical
  let C : T.Cusp → Set M := fun h => surfaceMap T '' {p | T.cuspAt p.1.1 p.1.2 = h}
  have hC : ∀ h, IsClosed (C h) := fun h =>
    isClosedMap_surfaceMap _ (isClosed_sigma_iff.2 fun z => by
      by_cases hz : T.cuspAt z.1 z.2 = h
      · convert isClosed_univ using 1
        exact Set.eq_univ_of_forall fun _ => hz
      · convert isClosed_empty using 1
        exact Set.eq_empty_of_forall_notMem fun _ e => hz e)
  have hdis : ∀ {p q : SurfacePoint T}, surfaceMap T p = surfaceMap T q →
      T.cuspAt p.1.1 p.1.2 = T.cuspAt q.1.1 q.1.2 :=
    fun h => eq_of_surfaceMap_eq (fun p => T.cuspAt p.1.1 p.1.2)
      (fun f a x y ha _ _ => Quot.sound ⟨f, rfl, ha, rfl⟩) h
  have hone : ∀ i, ∃ h : T.Cusp, Set.range (e i) ⊆ C h := by
    intro i
    obtain ⟨p, hp⟩ := (range_surfaceMap hI).ge
      (hu.le (Set.mem_iUnion.2 ⟨i, (1, 1), rfl⟩))
    refine ⟨T.cuspAt p.1.1 p.1.2, ?_⟩
    have hcover : Set.range (e i) ⊆ C (T.cuspAt p.1.1 p.1.2) ∪
        ⋃ h : {h // h ≠ T.cuspAt p.1.1 p.1.2}, C h.1 := fun y hy => by
      obtain ⟨q, rfl⟩ := (range_surfaceMap hI).ge (hu.le (Set.mem_iUnion.2 ⟨i, hy⟩))
      by_cases hq : T.cuspAt q.1.1 q.1.2 = T.cuspAt p.1.1 p.1.2
      · exact Or.inl ⟨q, hq, rfl⟩
      · exact Or.inr (Set.mem_iUnion.2 ⟨⟨_, hq⟩, q, rfl, rfl⟩)
    intro y hy
    refine (hcover hy).resolve_right fun hy' => ?_
    have hpc : IsPreconnected (Set.range (e i)) := isPreconnected_range (he i).continuous
    obtain ⟨z, -, ⟨q, hq, rfl⟩, hz⟩ := isPreconnected_closed_iff.1 hpc _ _ (hC _)
      (isClosed_iUnion_of_finite fun h : {h // h ≠ T.cuspAt p.1.1 p.1.2} => hC h.1) hcover
      ⟨_, ⟨(1, 1), rfl⟩, p, rfl, hp⟩ ⟨y, hy, hy'⟩
    obtain ⟨⟨h, hne⟩, q', hq', hqq⟩ := Set.mem_iUnion.1 hz
    exact hne (hq'.symm.trans ((hdis hqq).trans hq))
  choose c hc using hone
  have hsurj : Function.Surjective c := by
    intro h
    obtain ⟨⟨t, a⟩, rfl⟩ := Quot.mk_surjective h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1
      (hu.ge (surfaceMap_mem ⟨(t, a), centreDot a⟩ (hI t a)))
    obtain ⟨q, hq, hqe⟩ := hc i hi
    exact ⟨i, hq.symm.trans (hdis hqe)⟩
  simpa using Fintype.card_le_of_surjective c hsurj

/-- **No class but zero bounds on the surface**, when it is a union of tori. -/
theorem fluxClass_injective {T : GluedTetrahedra M} (hT : T.IsTorusCusped)
    (hS : T.truncationSurface = S) (he : ∀ i, IsEmbedding (e i))
    (hd : Pairwise (Function.onFun Disjoint fun i => Set.range (e i)))
    (hu : ⋃ i, Set.range (e i) = S) : Function.Injective (fluxClass hT.1 hS) := by
  classical
  subst hS
  obtain ⟨μ, lam, -, hbij⟩ := hT.exists_isPeripheralBasis
  obtain ⟨W, hW⟩ := exists_windings he hd hu
  let B : (T.Cusp → ℤ × ℤ) →ₗ[ℤ] T.PeripheralHomology :=
    (AddMonoidHom.mk'
      (fun c => ∑ h, ((c h).1 • (μ h).homologyClass + (c h).2 • (lam h).homologyClass))
      fun c c' => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_zsmul, ← sum_add_distrib]
        exact sum_congr rfl fun h _ => by abel).toIntLinearMap
  let g : T.PeripheralHomology →ₗ[ℤ] (Fin r × Bool → ℤ) :=
    W.comp (fluxClass hT.1 rfl).toIntLinearMap
  have hg : Function.Surjective (g.comp B) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℤ (Fin r × Bool)).span_eq,
      Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨c, hc, hc0, hck⟩ := hW k
    obtain ⟨φ, hφ⟩ := exists_peripheralCycle_chainClass_eq hT.1.1 hc hc0
    obtain ⟨w, hw⟩ := hbij.2 (QuotientAddGroup.mk φ)
    refine ⟨w, ?_⟩
    show W (fluxClass hT.1 rfl (B w)) = _
    rw [show B w = QuotientAddGroup.mk φ from hw, fluxClass_mk, hφ, hck, Pi.basisFun_apply]
  have hrank : Module.finrank ℤ (T.Cusp → ℤ × ℤ) ≤ Module.finrank ℤ (Fin r × Bool → ℤ) := by
    simp only [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self, sum_const,
      card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    have := card_cusp_le hT.1.1 he hu
    omega
  have heq : Module.finrank ℤ (Fin r × Bool → ℤ) = Module.finrank ℤ (T.Cusp → ℤ × ℤ) := by
    refine le_antisymm ?_ hrank
    have h1 := LinearMap.finrank_range_le (g.comp B)
    rw [LinearMap.range_eq_top.2 hg, finrank_top] at h1
    exact h1
  let E := LinearEquiv.ofFinrankEq (Fin r × Bool → ℤ) (T.Cusp → ℤ × ℤ) heq
  have hinj : Function.Injective (E.toLinearMap.comp (g.comp B)) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (E.surjective.comp hg)
  intro x y hxy
  obtain ⟨u, rfl⟩ := hbij.2 x
  obtain ⟨w, rfl⟩ := hbij.2 y
  obtain rfl : u = w := hinj (congrArg (fun z => E (W z)) hxy)
  rfl

omit [T2Space M] in
/-- The ends of the spokes of a cycle of fluxes cancel. -/
theorem boundary_spokes_eq_zero {T : GluedTetrahedra M} (φ : T.peripheralCycles) :
    ∑ t, ∑ a, ∑ b, φ.1 t a b •
      (Finsupp.single (SingularSimplex.vertexAt (surfaceMap T ⟨(t, a), midDot a b⟩)) (1 : ℤ) -
        Finsupp.single (SingularSimplex.vertexAt (surfaceMap T ⟨(t, a), centreDot a⟩)) 1) = 0 := by
  obtain ⟨φ, hφ⟩ := φ
  have hdiag := peripheralCycle_self hφ
  have hsum := peripheralCycle_sum hφ
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, hsum, zero_smul, sub_zero]
  rw [sum_congr rfl fun t _ => sum_comm, ← Fintype.sum_prod_type' (f := fun t b => ∑ a, φ t a b •
    Finsupp.single (SingularSimplex.vertexAt (surfaceMap T ⟨(t, a), midDot a b⟩)) (1 : ℤ)),
    ← T.side.sum_comp,
    Fintype.sum_prod_type]
  refine sum_eq_zero fun f _ => ?_
  rw [Fintype.sum_bool, ← Equiv.sum_comp (T.perm f), ← sum_add_distrib]
  refine sum_eq_zero fun a _ => ?_
  by_cases ha : a = (T.side (f, false)).2
  · rw [ha, T.perm_apex, hdiag, hdiag, zero_smul, zero_smul, add_zero]
  · have hy : (midDot (T.perm f a) (T.side (f, true)).2).1 =
        (midDot a (T.side (f, false)).2).1 ∘ (T.perm f).symm := by
      rw [← T.perm_apex f, midDot_map]
    rw [peripheralCycle_glue hφ f ha, ← surfaceMap_glue f a (midDot a (T.side (f, false)).2) _
      (midDot_apply_apex (Ne.symm ha)) hy, neg_smul, neg_add_cancel]

/-- **Each class of one triangulation is one class of another** of the same surface of tori. -/
theorem existsUnique_isImageClass_refl {T T' : GluedTetrahedra M} (h : T.IsOrientedIdeal)
    (h' : T'.IsTorusCusped) (hS : T.truncationSurface = S) (hS' : T'.truncationSurface = S)
    (he : ∀ i, IsEmbedding (e i))
    (hd : Pairwise (Function.onFun Disjoint fun i => Set.range (e i)))
    (hu : ⋃ i, Set.range (e i) = S) (x : T.PeripheralHomology) :
    ∃! x', T.IsImageClass (Homeomorph.refl M) T' x x' := by
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hmem : T.peripheralChain (ContinuousMap.id M) φ.1 ∈ singularChainsIn M S 1 := by
    subst hS
    refine Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun a _ =>
      Submodule.sum_mem _ fun b _ => ?_
    split_ifs with hab
    · exact zero_mem _
    · refine single_mem_singularChainsIn_of_forall_mem _ (fun z => ?_) _
      exact ⟨t, a, ⟨centreToSide a b (stdSimplexHomeomorphUnitInterval z),
        centreToSide_mem _ a b hab _⟩, h.1 t a, by simp [centreToSide], rfl⟩
  have hclosed : singularChainBoundary M 1 (T.peripheralChain (ContinuousMap.id M) φ.1) = 0 := by
    subst hS
    rw [← classBoundary_chainClass T.truncationSurface, chainClass_peripheralChain h.1]
    simp only [map_sum, map_smul, spoke, classBoundary_segmentClass]
    exact boundary_spokes_eq_zero φ
  obtain ⟨φ', hφ'⟩ := exists_peripheralCycle_chainClass_eq h'.1.1 (hS'.symm ▸ hmem) hclosed
  refine ⟨QuotientAddGroup.mk φ', ?_, fun y hy => ?_⟩ <;> dsimp only at *
  · rw [isImageClass_iff h hS h'.1 hS', fluxClass_mk, fluxClass_mk]
    subst hS'
    exact hφ'
  · rw [isImageClass_iff h hS h'.1 hS'] at hy
    refine fluxClass_injective h' hS' he hd hu (hy.trans ?_)
    rw [fluxClass_mk, fluxClass_mk]
    subst hS'
    exact hφ'.symm

end SpineCalculus

end
