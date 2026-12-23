/-
Strict certificates of lattices have exact ones nearby, over one algebraic number.
-/
import Canon.Lemmas.LowDimensionalTopology.Algebraic.Points
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.CuspVector
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.Specialise
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.Stability
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LatticeCode

/-!
# Exact certificates near given ones

The entries of the matrices of the generators, of the vectors and the three numbers of finitely
many strict certificates of one representation form a point of real space.  Its specialisations
keep all the equations, and those near it all the inequalities.  Since such a specialisation may
be taken over one real algebraic number, certificates with exact numbers exist as near as wished.

## Main results

* `LowDimensionalTopology.exists_exact_near`.
-/

open Filter Topology Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord
open NormalSurfaces.Conjugacy LowDimensionalTopology.Exact

noncomputable section

namespace LowDimensionalTopology

/-- Every value of a rational polynomial is the value of an exact number. -/
theorem exists_numVal_eq (θ : ℝ) (Q : Polynomial ℚ) :
    ∃ x : Num, numVal θ x = Polynomial.aeval θ Q := by
  obtain ⟨m, p, hm, hp⟩ := exists_list_of_ratPoly Q
  refine ⟨(p, m - 1), ?_⟩
  have h := congrArg (Polynomial.aeval θ) hp
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_mul, Polynomial.aeval_C,
    map_natCast] at h
  rw [numVal, polyVal_eq_aeval, h, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hm.ne'), Nat.cast_one,
    sub_add_cancel, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hm.ne')]

namespace LatticeData

variable {G J J' : Type*} [Group G]

/-- The data with the cusps renamed. -/
def reindex (D : LatticeData G J) (e : J' → J) : LatticeData G J' :=
  { D with
    cuspList := fun j => D.cuspList (e j)
    coverCusps := fun j => D.coverCusps (e j)
    null := fun j => D.null (e j)
    fstVec := fun j => D.fstVec (e j)
    sndVec := fun j => D.sndVec (e j)
    fstGen := fun j => D.fstGen (e j)
    sndGen := fun j => D.sndGen (e j)
    stabList := fun j => D.stabList (e j)
    bound := fun j => D.bound (e j) }

/-- Renaming the cusps keeps a strict certificate. -/
theorem IsStrictCertificate.reindex {D : LatticeData G J}
    {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G}
    {m N : ℕ} (h : D.IsStrictCertificate ρ K m N) (e : J' ≃ J) :
    (D.reindex e).IsStrictCertificate ρ K m N where
  one_lt_bigRadius := h.one_lt_bigRadius
  one_lt_room := h.one_lt_room
  room_lt := h.room_lt
  ball_lt := h.ball_lt
  isFutureNull j := h.isFutureNull (e j)
  fstVec_perp j := h.fstVec_perp (e j)
  sndVec_perp j := h.sndVec_perp (e j)
  gram_pos j := h.gram_pos (e j)
  isTranslation_fst j := h.isTranslation_fst (e j)
  isTranslation_snd j := h.isTranslation_snd (e j)
  fstGen_mem j := h.fstGen_mem (e j)
  stabList_fix j := h.stabList_fix (e j)
  stab_eq j := h.stab_eq (e j)
  one_mem := h.one_mem
  inv_mem := h.inv_mem
  mul_mem := h.mul_mem
  mul_coset_mem j := h.mul_coset_mem (e j)
  mul_inv_mem j := h.mul_inv_mem (e j)
  bound_lt j := h.bound_lt (e j)
  eq_or_apart i j f hf f' hf' :=
    (h.eq_or_apart (e i) (e j) f hf f' hf').imp_right fun h' => ⟨e.injective h'.1, h'.2⟩
  grid_large := h.grid_large
  cubes k hk := (h.cubes k hk).imp_right (Or.imp_right fun ⟨j, f, hf, hc⟩ =>
    ⟨e.symm j, f, by simpa [LatticeData.reindex] using hf,
      by simpa [LatticeData.reindex, nullAt] using hc⟩)
  band_lt j := h.band_lt (e j)
  coverList_ball := h.coverList_ball
  coverList_cusp w hw j := h.coverList_cusp w hw (e j)
  coverCusps_ball i := h.coverCusps_ball (e i)
  coverCusps_cusp i f hf j := h.coverCusps_cusp (e i) f hf (e j)
  exists_coset j := h.exists_coset (e j)
  closure_eq_top := h.closure_eq_top
  eq_one_of_map_eq_one := h.eq_one_of_map_eq_one

end LatticeData

/-- The four coordinates of a vector. -/
def coordVector (u : ℝ × EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  ![u.1, u.2 0, u.2 1, u.2 2]

theorem vectorAt_coordVector {ι : Type*} (e : Fin 4 → ι) (z : ι → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3)) (h : ∀ c, z (e c) = coordVector u c) :
    vectorAt e z = u := by
  rw [vectorAt, h, h, h, h]
  exact (eq_point u).symm

/-- **Finitely many strict certificates of one representation at the base point have exact
certificates as near as wished, over one real algebraic number.** -/
theorem exists_exact_near {P : Presentation} {K : Subgroup (listedGroup P)}
    (ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) {s : ℕ} (k : Fin s → ℕ)
    (D : ∀ i, LatticeData (listedGroup P) (Fin (k i)))
    (hcenter : ∀ i, (D i).center = (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
    (m N : Fin s → ℕ) (hD : ∀ i, (D i).IsStrictCertificate ρ K (m i) (N i))
    (T : Finset (listedGroup P)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, IsAlgebraic ℚ θ ∧ ∃ Ms : List Mat, Ms.length = P.1 ∧ ∃ ρ', Realizes θ P Ms ρ' ∧
      (∀ u ∈ T, |cosh (dist (ρ' u (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) (mk' (0 :
      EuclideanSpace ℝ (Fin 2)) 1 one_pos)) - cosh
          (dist (ρ u (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
          (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))| < δ) ∧
      ∀ i, ∃ (L : LatticeCode) (e : Fin L.cusps.length ≃ Fin (k i)),
        (L.data θ P).IsStrictCertificate ρ' K L.gridSide L.gridSize ∧
        (L.data θ P).nearList = (D i).nearList ∧
        |(L.data θ P).bigRadius - (D i).bigRadius| < δ ∧
        |(L.data θ P).twiceCosh - (D i).twiceCosh| < δ ∧
        ∀ j, |lorentzProd ((L.data θ P).fstVec j) ((L.data θ P).fstVec j) -
          lorentzProd ((D i).fstVec (e j)) ((D i).fstVec (e j))| < δ := by
  classical
  let ι := (Fin P.1 × Fin 4 × Fin 4) ⊕ (Σ i : Fin s, Fin 3 ⊕ Fin (k i) × Fin 3 × Fin 4)
  let z : ι → ℝ := Sum.elim
    (fun x => coordVector (linearRep (ρ (listedVal P [(x.1.1, true)])) (unitVector x.2.1)) x.2.2)
    fun x => Sum.elim (![(D x.1).bigRadius, (D x.1).room, (D x.1).coverCosh])
      (fun y => coordVector
        (![(D x.1).null y.1, (D x.1).fstVec y.1, (D x.1).sndVec y.1] y.2.1) y.2.2) x.2
  let eGen : Fin P.1 → Fin 4 → Fin 4 → ι := fun l a c => .inl (l, a, c)
  let eVec : ∀ i, Fin (k i) → Fin 3 → Fin 4 → ι := fun i j a c => .inr ⟨i, .inr (j, a, c)⟩
  let num : ∀ _ : Fin s, Fin 3 → ι := fun i a => .inr ⟨i, .inl a⟩
  have hvec : ∀ i j a, vectorAt (eVec i j a) z =
      ![(D i).null j, (D i).fstVec j, (D i).sndVec j] a := fun i j a =>
    vectorAt_coordVector _ _ _ fun _ => rfl
  obtain ⟨ρ', hρ', hlim⟩ := exists_specialised_rep ρ z eGen fun l a =>
    (vectorAt_coordVector _ _ _ fun _ => rfl).symm
  set F := comap (Subtype.val : {w : ι → ℝ // Specialises z w} → ι → ℝ) (𝓝 z)
  have happ : ∀ x : ι, Tendsto (fun w : {w : ι → ℝ // Specialises z w} => w.1 x) F (𝓝 (z x)) :=
    fun x => ((continuous_apply x).tendsto z).comp tendsto_comap
  have hvlim : ∀ i j a,
      Tendsto (fun w : {w : ι → ℝ // Specialises z w} => vectorAt (eVec i j a) w.1)
      F (𝓝 (![(D i).null j, (D i).fstVec j, (D i).sndVec j] a)) := fun i j a => by
    rw [← hvec]
    refine Tendsto.comp (g := vectorAt (eVec i j a)) (Continuous.tendsto ?_ z) tendsto_comap
    unfold vectorAt Exact.point
    fun_prop
  let D' : ∀ i, {w : ι → ℝ // Specialises z w} → LatticeData (listedGroup P) (Fin (k i)) :=
    fun i w => (D i).withNumbers (w.1 (num i 0)) (w.1 (num i 1)) (w.1 (num i 2))
      (fun j => vectorAt (eVec i j 0) w.1) (fun j => vectorAt (eVec i j 1) w.1)
      fun j => vectorAt (eVec i j 2) w.1
  have hdist : ∀ u, Tendsto (fun w => cosh (dist (ρ' w u (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1
      one_pos)) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))) F
      (𝓝 (cosh (dist (ρ u (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
      (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)))) := fun u => by
    simp only [← lorentzProd_hyperboloid, ← linearRep_hyperboloid, hyperboloid_base,
      lorentzProd_apply]
    simpa using (hlim u _).fst_nhds
  have hgood : ∀ᶠ w in F, (∀ l a, linearRep (ρ' w (listedVal P [(l.1, true)])) (unitVector a) =
        vectorAt (eGen l a) w.1) ∧
      (∀ u ∈ T, |cosh (dist (ρ' w u (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) (mk' (0 :
      EuclideanSpace ℝ (Fin 2)) 1 one_pos)) - cosh
          (dist (ρ u (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))
          (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))| < δ) ∧
      ∀ i, (D' i w).IsStrictCertificate (ρ' w) K (m i) (N i) ∧
        |(D' i w).bigRadius - (D i).bigRadius| < δ ∧
        |(D' i w).twiceCosh - (D i).twiceCosh| < δ ∧
        ∀ j, |lorentzProd ((D' i w).fstVec j) ((D' i w).fstVec j) -
          lorentzProd ((D i).fstVec j) ((D i).fstVec j)| < δ := by
    have hsmall : ∀ {f : {w : ι → ℝ // Specialises z w} → ℝ} {a : ℝ}, Tendsto f F (𝓝 a) →
        ∀ᶠ w in F, |f w - a| < δ := fun hf =>
      (Metric.tendsto_nhds.1 hf δ hδ).mono fun w hw => by rwa [Real.dist_eq] at hw
    refine (hρ'.mono fun w hw => hw.1).and (((eventually_all_finset T).2 fun u _ =>
      hsmall (hdist u)).and (eventually_all.2 fun i => .and ?_ ?_))
    · have heq : ∀ᶠ w in F, (D' i w).HasEquations (ρ' w) := by
        refine hρ'.mono fun w hw => ?_
        have hp : ∀ j a, PairVec z w.1 (![(D i).null j, (D i).fstVec j, (D i).sndVec j] a)
            (vectorAt (eVec i j a) w.1) := fun j a => hvec i j a ▸ pairVec_vectorAt _
        have hscal : ∀ {u v u' v' : (ℝ × EuclideanSpace ℝ (Fin 3))}, PairVec z w.1 u v → PairVec z
            w.1 u' v' →
            lorentzProd u u' = 0 → lorentzProd v v' = 0 := fun h h' he => by
          simpa using (h.lorentz h').eq_of_eq w.2 (pairScalar_ratCast 0) (by simpa using he)
        have htr : ∀ j a g, IsTranslation ((D i).null j)
              (![(D i).null j, (D i).fstVec j, (D i).sndVec j] a) (ρ g) →
            IsTranslation (vectorAt (eVec i j 0) w.1) (vectorAt (eVec i j a) w.1) (ρ' w g) := by
          intro j a g hg u
          obtain ⟨L, hL⟩ := translate_linearMap (vectorAt (eVec i j 0) w.1)
            (vectorAt (eVec i j a) w.1)
          have hu : ∀ b, linearRep (ρ' w g) (unitVector b) = L (unitVector b) := fun b => by
            rw [hL]
            exact (hw.2 g _ _ (pairVec_unitVector b)).eq_of_eq w.2
              ((hp j 0).translate (hp j a) (pairVec_unitVector b)) (hg _)
          rw [← hL, eq_sum_unitVector u]
          simp only [map_add, map_smul, hu]
        exact
          { null_self := fun j => hscal (hp j 0) (hp j 0) ((hD i).isFutureNull j).1
            fstVec_perp := fun j => hscal (hp j 1) (hp j 0) ((hD i).fstVec_perp j)
            sndVec_perp := fun j => hscal (hp j 2) (hp j 0) ((hD i).sndVec_perp j)
            isTranslation_fst := fun j => htr j 1 _ ((hD i).isTranslation_fst j)
            isTranslation_snd := fun j => htr j 2 _ ((hD i).isTranslation_snd j)
            stabList_fix := fun j t ht => (hw.2 t _ _ (hp j 0)).eq_of_eq w.2 (hp j 0)
              ((hD i).stabList_fix j t ht) }
      have hst := (hD i).eventually (ρ' := ρ') hlim (happ (num i 0)) (happ (num i 1))
        (happ (num i 2)) (fun j => hvlim i j 0) (fun j => hvlim i j 1) (fun j => hvlim i j 2)
      exact (hst.and heq).mono fun w hw => hw.1 hw.2
    · have hQ : Tendsto (fun w : {w : ι → ℝ // Specialises z w} => w.1 (num i 0)) F
          (𝓝 (D i).bigRadius) := happ (num i 0)
      have hQ0 : (D i).bigRadius ^ 2 ≠ 0 :=
        pow_ne_zero 2 (zero_lt_one.trans (hD i).one_lt_bigRadius).ne'
      refine (hsmall hQ).and ((hsmall (((hQ.pow 2).add ((hQ.pow 2).inv₀ hQ0)).div_const 2)).and
        (eventually_all.2 fun j => hsmall ?_))
      have hcont : Continuous fun u : (ℝ × EuclideanSpace ℝ (Fin 3)) => lorentzProd u u := by
        simp only [lorentzProd_apply]
        fun_prop
      exact (hcont.tendsto _).comp (hvlim i j 1)
  obtain ⟨U, hU, hsub⟩ := mem_comap.1 hgood
  obtain ⟨p, θ, Q, hθ, hθ', hQU, hQS⟩ :=
    exists_zero_near_aeval_root {f | MvPolynomial.aeval z f = 0} z (fun f hf => hf) hU
  choose x hx using fun v : ι => exists_numVal_eq θ (Q v)
  let w : {w : ι → ℝ // Specialises z w} := ⟨fun v => numVal θ (x v), by
    simp only [hx]
    exact hQS⟩
  have hwU : w.1 ∈ U := by
    simpa only [w, hx] using hQU
  obtain ⟨hgen, hT, hcert⟩ := hsub hwU
  have halg : IsAlgebraic ℚ θ := ⟨p, fun hp => hθ' (by simp [hp]), hθ⟩
  let vec : (Fin 4 → ι) → Vec := fun e => (x (e 0), x (e 1), x (e 2), x (e 3))
  have hval : ∀ e, vecVal θ (vec e) = vectorAt e w.1 := fun e => rfl
  let Ms : List Mat := List.ofFn fun l : Fin P.1 =>
    (vec (eGen l 0), vec (eGen l 1), vec (eGen l 2), vec (eGen l 3))
  refine ⟨θ, halg, Ms, List.length_ofFn, ρ' w, fun l hl => ?_, hT, fun i => ?_⟩
  · have hget : Ms.getD l unitMat =
        (vec (eGen ⟨l, hl⟩ 0), vec (eGen ⟨l, hl⟩ 1), vec (eGen ⟨l, hl⟩ 2),
            vec (eGen ⟨l, hl⟩ 3)) := by
      rw [List.getD_eq_getElem _ _ (by simpa [Ms] using hl)]
      simp [Ms]
    rw [hget]
    refine ext_unit ?_ ?_ ?_ ?_
    · simpa [unitVector, matVal_apply, Exact.point, hval] using hgen ⟨l, hl⟩ 0
    · simpa [unitVector, matVal_apply, Exact.point, hval] using hgen ⟨l, hl⟩ 1
    · simpa [unitVector, matVal_apply, Exact.point, hval] using hgen ⟨l, hl⟩ 2
    · simpa [unitVector, matVal_apply, Exact.point, hval] using hgen ⟨l, hl⟩ 3
  choose wd hwd using fun g : listedGroup P => exists_listedVal_eq g
  have hset : ∀ S : Finset (listedGroup P), valueSet P (S.toList.map wd) = S := fun S => by
    ext g
    simp [hwd]
  let cusp : Fin (k i) → CuspCode := fun j =>
    { null := vec (eVec i j 0)
      fstVec := vec (eVec i j 1)
      sndVec := vec (eVec i j 2)
      fstGen := wd ((D i).fstGen j)
      sndGen := wd ((D i).sndGen j)
      cuspList := ((D i).cuspList j).toList.map wd
      coverCusps := ((D i).coverCusps j).toList.map wd
      stabList := ((D i).stabList j).toList.map wd
      bound := (D i).bound j }
  let L : LatticeCode :=
    { bigRadius := x (num i 0)
      room := x (num i 1)
      coverCosh := x (num i 2)
      nearList := (D i).nearList.toList.map wd
      coverList := (D i).coverList.toList.map wd
      cusps := List.ofFn cusp
      gridSide := m i
      gridSize := N i
      shortList := [] }
  let e : Fin L.cusps.length ≃ Fin (k i) := finCongr List.length_ofFn
  have hj : ∀ j : Fin L.cusps.length, L.cusps[j] = cusp (e j) := fun j => by
    simp [L, e]
    rfl
  have hdata : L.data θ P = (D' i w).reindex e := by
    simp only [LatticeCode.data, LatticeData.reindex, D', LatticeData.withNumbers, hcenter i,
      LatticeData.mk.injEq]
    refine ⟨trivial, rfl, rfl, rfl, hset _, hset _, ?_⟩
    refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_, funext fun j => ?_,
      funext fun j => ?_, funext fun j => ?_, funext fun j => ?_, funext fun j => ?_,
      funext fun j => ?_⟩ <;> simp only [hj] <;>
      first | exact hset _ | exact hval _ | exact hwd _ | rfl
  refine ⟨L, e, ?_⟩
  rw [hdata]
  exact ⟨(hcert i).1.reindex e, rfl, (hcert i).2.1, (hcert i).2.2.1,
    fun j => (hcert i).2.2.2 (e j)⟩

end LowDimensionalTopology
