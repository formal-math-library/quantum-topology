/-
Integral bases of the chains of the dual cells of torus cusps.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.ChainFlux
import Canon.Lemmas.ThreeDIndex.PeripheralBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.OrzechProperty

/-!
# Bases of the chains of torus cusps

The points of the dual cells have the integral basis of the boundaries of some chains of segments
and one point on each cusp.  The segments have that of the same chains, the circles around all
vertices but one on each cusp, and two cycles on each cusp.  Both remain bases over every ring.

## Main results

* `SpineCalculus.OneLoop.exists_boundary_chains`: the basis of the points.
* `SpineCalculus.OneLoop.exists_cusp_cycles`: the basis of the segments.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {R : Type*} [CommRing R]

/-- An integral family of vectors, as many as the coordinates, that spans over `ℤ` is a basis over
every ring. -/
theorem bijective_linearCombination_intCast {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : ι → κ → ℤ} (hv : Function.Surjective (Fintype.linearCombination ℤ v))
    (hcard : Fintype.card ι = Fintype.card κ) :
    Function.Bijective (Fintype.linearCombination R fun i j => (v i j : R)) := by
  classical
  set Φ := Fintype.linearCombination R fun i j => (v i j : R) with hΦ
  have hs : Function.Surjective Φ := fun y => by
    choose q hq using fun j : κ => hv (Pi.single j 1)
    refine ⟨∑ j, y j • fun i => (q j i : R), ?_⟩
    have hone : ∀ j, Φ (fun i => (q j i : R)) = Pi.single j 1 := fun j => by
      funext k
      have := congrArg (Int.cast : ℤ → R) (congrFun (hq j) k)
      simpa [hΦ, Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply,
        apply_ite (Int.cast : ℤ → R)] using this
    funext k
    simp [map_sum, map_smul, hone, Finset.sum_apply, Pi.single_apply]
  have hinj : Function.Injective
      (Φ.comp (LinearEquiv.funCongrLeft R R (Fintype.equivOfCardEq hcard)).toLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism _
      (hs.comp (LinearEquiv.surjective _))
  refine ⟨fun a b hab => ?_, hs⟩
  obtain ⟨a, rfl⟩ := (LinearEquiv.funCongrLeft R R (Fintype.equivOfCardEq hcard)).surjective a
  obtain ⟨b, rfl⟩ := (LinearEquiv.funCongrLeft R R (Fintype.equivOfCardEq hcard)).surjective b
  exact congrArg _ (hinj hab)

open Classical in
/-- The total of the coefficients on one cusp. -/
def cuspTotal (k : T.Cusp) : (T.Tet × Fin 4 → R) →ₗ[R] R :=
  ∑ y with T.cuspAt y.1 y.2 = k, LinearMap.proj y

open Classical in
/-- A point counts on its cusp. -/
theorem cuspTotal_single (k : T.Cusp) (y : T.Tet × Fin 4) :
    cuspTotal k (Pi.single y (1 : R)) = if T.cuspAt y.1 y.2 = k then 1 else 0 := by
  simp [cuspTotal, Pi.single_apply]

/-- Boundaries have total zero on every cusp. -/
theorem cuspTotal_cornerBoundary (k : T.Cusp) (c : FaceCorner T → R) :
    cuspTotal k (cornerBoundary T R c) = 0 := by
  classical
  rw [cornerBoundary, Fintype.linearCombination_apply, map_sum]
  refine sum_eq_zero fun x _ => ?_
  rw [map_smul, map_sub, cuspTotal_single, cuspTotal_single]
  simp [cuspAt_perm x.2]

open Classical in
/-- Every chain of points is a boundary up to points chosen on the cusps. -/
theorem exists_eq_cornerBoundary_add {p : T.Cusp → T.Tet × Fin 4}
    (hp : ∀ k, T.cuspAt (p k).1 (p k).2 = k) (y : T.Tet × Fin 4 → R) :
    ∃ (c : FaceCorner T → R) (a : T.Cusp → R),
      y = cornerBoundary T R c + ∑ k, a k • Pi.single (p k) 1 := by
  let S : Submodule R (T.Tet × Fin 4 → R) := LinearMap.range (cornerBoundary T R) ⊔
    LinearMap.range (Fintype.linearCombination R fun k => (Pi.single (p k) 1 : T.Tet × Fin 4 → R))
  have hS : ∀ z, (Pi.single z 1 : T.Tet × Fin 4 → R) ∈ S := fun z => by
    refine forall_cuspTriangle_of_step
      (P := fun z => (Pi.single z 1 : T.Tet × Fin 4 → R) ∈ S) (fun f a ha _ => ?_)
      ⟨p (T.cuspAt z.1 z.2), hp _⟩ ?_ ⟨z, rfl⟩
    · have h : (Pi.single ((T.side (f, true)).1, T.perm f a) 1 -
          Pi.single ((T.side (f, false)).1, a) 1 : T.Tet × Fin 4 → R) ∈ S := by
        refine Submodule.mem_sup_left ⟨Pi.single ⟨(f, a), ha⟩ 1, ?_⟩
        rw [cornerBoundary, Fintype.linearCombination_apply_single, one_smul]
      exact ⟨fun hm => by simpa using add_mem h hm, fun hm => by simpa using sub_mem hm h⟩
    · refine Submodule.mem_sup_right ⟨Pi.single (T.cuspAt z.1 z.2) 1, ?_⟩
      rw [Fintype.linearCombination_apply_single, one_smul]
  have hy : y ∈ S := by
    rw [pi_eq_sum_univ' y]
    exact sum_mem fun z _ => S.smul_mem _ (hS z)
  obtain ⟨_, ⟨c, rfl⟩, _, ⟨a, rfl⟩, h⟩ := Submodule.mem_sup.1 hy
  exact ⟨c, a, h.symm⟩

open Classical in
/-- The family of points: the boundaries of some chains and one point on each cusp. -/
def pointFamily {n : ℕ} (s : Fin n → FaceCorner T → ℤ) (p : T.Cusp → T.Tet × Fin 4) :
    Fin n ⊕ T.Cusp → T.Tet × Fin 4 → ℤ :=
  Sum.elim (fun i => cornerBoundary T ℤ (s i)) fun k => Pi.single (p k) 1

/-- **The basis of the points.** -/
theorem exists_boundary_chains {p : T.Cusp → T.Tet × Fin 4}
    (hp : ∀ k, T.cuspAt (p k).1 (p k).2 = k) :
    ∃ (n : ℕ) (s : Fin n → FaceCorner T → ℤ),
      n + Fintype.card T.Cusp = Fintype.card (T.Tet × Fin 4) ∧
        Function.Bijective (Fintype.linearCombination ℤ (pointFamily s p)) := by
  classical
  let B := LinearMap.range (cornerBoundary T ℤ)
  let b := Module.finBasis ℤ B
  choose s hs using fun i => (b i).2
  have htot : ∀ c k, cuspTotal k (Fintype.linearCombination ℤ (pointFamily s p) c) =
      c (Sum.inr k) := fun c k => by
    simp [Fintype.linearCombination_apply, pointFamily, Fintype.sum_sum_type, map_smul,
      cuspTotal_cornerBoundary, cuspTotal_single, hp, -zsmul_eq_mul]
  have hbij : Function.Bijective (Fintype.linearCombination ℤ (pointFamily s p)) := by
    refine ⟨?_, fun y => ?_⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      have h2 : ∀ k, c (Sum.inr k) = 0 := fun k => by rw [← htot c k, hc, map_zero]
      have h1 : ∑ i, c (Sum.inl i) • b i = 0 := by
        refine Subtype.ext ?_
        simpa [Fintype.linearCombination_apply, pointFamily, Fintype.sum_sum_type, h2, hs,
          Submodule.coe_sum, -zsmul_eq_mul] using hc
      funext i
      rcases i with i | k
      · exact Fintype.linearIndependent_iff.1 b.linearIndependent _ h1 i
      · exact h2 k
    · obtain ⟨c, a, rfl⟩ := exists_eq_cornerBoundary_add hp y
      refine ⟨Sum.elim (b.repr ⟨_, LinearMap.mem_range_self _ c⟩) a, ?_⟩
      have := congrArg Subtype.val (b.sum_repr ⟨_, LinearMap.mem_range_self _ c⟩)
      simp only [Fintype.linearCombination_apply, pointFamily, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, hs]
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      rw [this]
  refine ⟨_, s, ?_, hbij⟩
  have := (LinearEquiv.ofBijective _ hbij).finrank_eq
  simpa using this

/-- The vertices of the cusp triangulations other than one chosen on each cusp. -/
abbrev OtherVertex (v₀ : T.Cusp → T.CuspVertex) : Type :=
  {v : T.CuspVertex // v ≠ v₀ (CuspVertex.cusp T v)}

/-- The family of segments: circles, two cycles on each cusp and some further chains. -/
def segmentFamily (v₀ : T.Cusp → T.CuspVertex) (m l : T.Cusp → FaceCorner T → ℤ) {n : ℕ}
    (s : Fin n → FaceCorner T → ℤ) :
    (OtherVertex v₀ ⊕ (T.Cusp ⊕ T.Cusp)) ⊕ Fin n → FaceCorner T → ℤ :=
  Sum.elim (Sum.elim (fun v => cuspCircle T ℤ v.1) (Sum.elim m l)) s

/-- On torus cusps there are twice as many segments as points on the cusps, less the vertices. -/
theorem card_segmentFamily (hT : T.IsTorusCusped) {v₀ : T.Cusp → T.CuspVertex}
    (hv₀ : ∀ k, CuspVertex.cusp T (v₀ k) = k) {n : ℕ}
    (hn : n + Fintype.card T.Cusp = Fintype.card (T.Tet × Fin 4))
    [Fintype (OtherVertex v₀)] :
    Fintype.card ((OtherVertex v₀ ⊕ (T.Cusp ⊕ T.Cusp)) ⊕ Fin n) =
      Fintype.card (FaceCorner T) := by
  classical
  have h1 : Fintype.card (OtherVertex v₀) + Fintype.card T.Cusp = Fintype.card T.CuspVertex := by
    let e : T.Cusp ≃ {v : T.CuspVertex // ¬v ≠ v₀ (CuspVertex.cusp T v)} :=
      { toFun := fun k => ⟨v₀ k, by simp [hv₀]⟩
        invFun := fun v => CuspVertex.cusp T v.1
        left_inv := fun k => hv₀ k
        right_inv := fun v => Subtype.ext (not_not.1 v.2).symm }
    rw [Fintype.card_congr e, ← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _)]
  have h2 : 2 * Fintype.card T.CuspVertex = Fintype.card (T.Tet × Fin 4) := by
    rw [← Finset.card_univ, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := CuspVertex.cusp T) (t := univ) fun x _ => by simp,
      Finset.card_eq_sum_card_fiberwise (f := fun x : T.Tet × Fin 4 => T.cuspAt x.1 x.2)
        (t := univ) fun x _ => by simp, Finset.mul_sum]
    exact sum_congr rfl fun k _ => by convert hT.2 k
  have h3 : Fintype.card (FaceCorner T) = 3 * Fintype.card T.Face := by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      fun f (a : Fin 4) => a ≠ (T.side (f, false)).2), Fintype.card_sigma]
    simp [Fintype.card_subtype_compl, mul_comm]
  have h4 : 2 * Fintype.card T.Face = Fintype.card (T.Tet × Fin 4) := by
    rw [← Fintype.card_congr T.side, Fintype.card_prod, Fintype.card_bool, mul_comm]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

open Classical in
/-- The circle at the chosen vertex of a cusp is minus the sum of the others there. -/
theorem cuspCircle_eq_neg_sum (h : T.IsOrientedIdeal) {v₀ : T.Cusp → T.CuspVertex}
    (hv₀ : ∀ k, CuspVertex.cusp T (v₀ k) = k) (k : T.Cusp) :
    cuspCircle T R (v₀ k) =
      -∑ v : OtherVertex v₀ with CuspVertex.cusp T v.1 = k, cuspCircle T R v.1 := by
  have := sum_cuspCircle_eq_zero (R := R) h k
  rw [← Finset.add_sum_erase _ _ (show v₀ k ∈ ({v | CuspVertex.cusp T v = k} : Finset T.CuspVertex)
    by simp [hv₀]), add_eq_zero_iff_eq_neg] at this
  rw [this]
  refine congrArg Neg.neg (Finset.sum_bij (fun v hv => ⟨v, ?_⟩) (fun v hv => ?_)
    (fun v _ w _ e => by simpa using e) (fun v hv => ⟨v.1, ?_, rfl⟩) fun v _ => rfl)
  · simp only [mem_erase, mem_filter] at hv
    rw [hv.2.2]
    exact hv.1
  · simp only [mem_erase, mem_filter] at hv
    simp [hv.2.2]
  · simp only [mem_filter, mem_univ, true_and] at hv
    simp only [mem_erase, mem_filter, mem_univ, true_and]
    exact ⟨hv ▸ v.2, hv⟩

/-- **The basis of the segments**: on torus cusps some cycles on the cusps complete the circles
and the chains with a basis of boundaries to a basis. -/
theorem exists_cusp_cycles (hT : T.IsTorusCusped) {v₀ : T.Cusp → T.CuspVertex}
    (hv₀ : ∀ k, CuspVertex.cusp T (v₀ k) = k) {p : T.Cusp → T.Tet × Fin 4}
    (hp : ∀ k, T.cuspAt (p k).1 (p k).2 = k) {n : ℕ} {s : Fin n → FaceCorner T → ℤ}
    (hn : n + Fintype.card T.Cusp = Fintype.card (T.Tet × Fin 4))
    (hs : Function.Bijective (Fintype.linearCombination ℤ (pointFamily s p)))
    [Fintype (OtherVertex v₀)] :
    ∃ m l : T.Cusp → FaceCorner T → ℤ,
      (∀ k, cornerBoundary T ℤ (m k) = 0 ∧ ∀ x, cornerCusp x ≠ k → m k x = 0) ∧
      (∀ k, cornerBoundary T ℤ (l k) = 0 ∧ ∀ x, cornerCusp x ≠ k → l k x = 0) ∧
      Function.Bijective (Fintype.linearCombination ℤ (segmentFamily v₀ m l s)) := by
  classical
  choose φ₁ φ₂ h₁ h₂ hdec _ using fun k => hT.exists_cusp_basis k
  have hcyc {k φ} (hφ : φ ∈ T.cuspCycles k) := (mem_cuspCycles_iff hT.1.1).1 hφ
  refine ⟨fun k => chainOfFlux (φ₁ k), fun k => chainOfFlux (φ₂ k),
    fun k => ⟨cornerBoundary_chainOfFlux (hcyc (h₁ k)).1,
      fun x hx => (hcyc (h₁ k)).2 _ _ hx _⟩,
    fun k => ⟨cornerBoundary_chainOfFlux (hcyc (h₂ k)).1,
      fun x hx => (hcyc (h₂ k)).2 _ _ hx _⟩, ?_⟩
  set F := segmentFamily v₀ (fun k => chainOfFlux (φ₁ k)) (fun k => chainOfFlux (φ₂ k)) s
  have hsurj : Function.Surjective (Fintype.linearCombination ℤ F) := by
    intro c
    let S := LinearMap.range (Fintype.linearCombination ℤ F)
    have hF : ∀ i, F i ∈ S := fun i => ⟨Pi.single i 1, by
      rw [Fintype.linearCombination_apply_single, one_smul]⟩
    have hcirc : ∀ v, cuspCircle T ℤ v ∈ S := fun v => by
      by_cases hv : v = v₀ (CuspVertex.cusp T v)
      · rw [hv, cuspCircle_eq_neg_sum hT.1 hv₀]
        exact neg_mem (sum_mem fun w _ => hF (Sum.inl (Sum.inl w)))
      · exact hF (Sum.inl (Sum.inl ⟨v, hv⟩))
    obtain ⟨a, ha⟩ := hs.2 (cornerBoundary T ℤ c)
    have h0 : ∀ k, a (Sum.inr k) = 0 := fun k => by
      have := congrArg (cuspTotal k) ha
      simpa [Fintype.linearCombination_apply, pointFamily, Fintype.sum_sum_type, map_smul,
        cuspTotal_cornerBoundary, cuspTotal_single, hp, -zsmul_eq_mul] using this
    set z := c - ∑ i, a (Sum.inl i) • s i with hz
    have hz0 : cornerBoundary T ℤ z = 0 := by
      rw [hz, map_sub, ← ha]
      simp [Fintype.linearCombination_apply, pointFamily, Fintype.sum_sum_type, h0,
        -zsmul_eq_mul]
    choose q r hqr using fun k =>
      hdec k _ (onCusp_mem_cuspCycles hT.1.1 (chainFlux_mem_peripheralCycles hT.1.1 hz0) k)
    obtain ⟨u, hu⟩ : chainFlux z - ∑ k, (q k • φ₁ k + r k • φ₂ k) ∈ T.peripheralBoundaries := by
      rw [← sum_onCusp (chainFlux z), ← sum_sub_distrib]
      exact sum_mem fun k _ => range_boundaryMap_le (hqr k)
    have hzeq : z = ∑ k, (q k • chainOfFlux (φ₁ k) + r k • chainOfFlux (φ₂ k)) +
        ∑ v, (-u v) • cuspCircle T ℤ v := by
      refine chainFlux_injective ?_
      have e := chainFlux_sum_smul_cuspCircle_eq_sideFlux hT.1 (-u)
      simp only [neg_neg, Pi.neg_apply] at e
      have hu' : T.sideFlux (T.vertexWeight u) =
          chainFlux z - ∑ k, (q k • φ₁ k + r k • φ₂ k) := hu
      rw [map_add, e, hu']
      simp [map_sum, map_add, map_smul, chainFlux_chainOfFlux, (hcyc (h₁ _)).1, (hcyc (h₂ _)).1,
        -zsmul_eq_mul]
    have hc : c = z + ∑ i, a (Sum.inl i) • s i := by simp [hz]
    show c ∈ S
    rw [hc, hzeq]
    refine add_mem (add_mem (sum_mem fun k _ => add_mem (S.smul_mem _ (hF (Sum.inl (Sum.inr
      (Sum.inl k))))) (S.smul_mem _ (hF (Sum.inl (Sum.inr (Sum.inr k))))))
      (sum_mem fun v _ => S.smul_mem _ (hcirc v)))
      (sum_mem fun i _ => S.smul_mem _ (hF (Sum.inr i)))
  simpa using bijective_linearCombination_intCast (R := ℤ) hsurj (card_segmentFamily hT hv₀ hn)

end SpineCalculus.OneLoop

end
