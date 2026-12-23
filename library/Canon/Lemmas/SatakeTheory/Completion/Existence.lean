import Canon.Lemmas.DerivedGeometry.DGModule.SurjectiveBaseChange
import Canon.Lemmas.SatakeTheory.Completion.StrictSums
import Canon.Lemmas.SatakeTheory.Completion.TorsionSeries

/-!
# Completions of commutative dg algebras along functions

Every connective commutative dg algebra `R` over a `ℚ`-algebra has, for finitely many functions, a
cell extension that is complete along them and does not change the modules that are torsion at all
of them.

## Main results

* `SatakeTheory.exists_completion`.
-/

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat
open DerivedGeometry.SemifreeModule DerivedGeometry.DGModule

noncomputable section

namespace SatakeTheory

section Comp

variable {k : Type u} [CommRing k] {A B C : DGAlgCat.{u} k} (φ : A ⟶ B) (ψ : B ⟶ C)
  {M : SemifreeModule A}

omit ψ in
theorem mem_cycles_baseChange {n : ℤ} {y : M.basis →₀ B.carrier} :
    y ∈ ((M.baseChange φ).toDGModule.restrictScalars φ).cycles n ↔
      (∀ i, y i ∈ B.deg (n - M.degree i)) ∧ extendD B (M.baseChange φ).differential y = 0 :=
  Iff.rfl

omit ψ in
theorem mem_boundaries_baseChange {n : ℤ} {y : M.basis →₀ B.carrier} :
    y ∈ ((M.baseChange φ).toDGModule.restrictScalars φ).boundaries n ↔
      ∃ z : M.basis →₀ B.carrier, (∀ i, z i ∈ B.deg (n + 1 - M.degree i)) ∧
        extendD B (M.baseChange φ).differential z = y :=
  Iff.rfl

/-- The differential of a base change in two steps. -/
theorem extendD_baseChange_comp (y : M.basis →₀ C.carrier) :
    extendD C ((M.baseChange φ).baseChange ψ).differential y =
      extendD C (M.baseChange (φ ≫ ψ)).differential y :=
  congrArg (fun δ => extendD C δ y) (funext fun _ => Finsupp.ext fun _ => rfl)

/-- The cycles of a base change in two steps. -/
theorem mem_cycles_baseChange_comp {n : ℤ} {y : M.basis →₀ C.carrier} :
    y ∈ (((M.baseChange φ).baseChange ψ).toDGModule.restrictScalars ψ).cycles n ↔
      y ∈ ((M.baseChange (φ ≫ ψ)).toDGModule.restrictScalars (φ ≫ ψ)).cycles n :=
  (mem_cycles_baseChange (M := M.baseChange φ) ψ).trans
    ((and_congr_right fun _ => Eq.congr_left (extendD_baseChange_comp φ ψ y)).trans
      (mem_cycles_baseChange (φ ≫ ψ)).symm)

/-- The boundaries of a base change in two steps. -/
theorem mem_boundaries_baseChange_comp {n : ℤ} {y : M.basis →₀ C.carrier} :
    y ∈ (((M.baseChange φ).baseChange ψ).toDGModule.restrictScalars ψ).boundaries n ↔
      y ∈ ((M.baseChange (φ ≫ ψ)).toDGModule.restrictScalars (φ ≫ ψ)).boundaries n :=
  (mem_boundaries_baseChange (M := M.baseChange φ) ψ).trans ((exists_congr fun z =>
    and_congr_right fun _ => Eq.congr_left (extendD_baseChange_comp φ ψ z)).trans
      (mem_boundaries_baseChange (φ ≫ ψ)).symm)

/-- When the base change of a module does not change along a second map, the module changes along
the composite exactly when it changes along the first map. -/
theorem quasiIsomorphisms_toBaseChangeHom_comp_iff
    (h : quasiIsomorphisms B (toBaseChangeHom ψ (M.baseChange φ))) :
    quasiIsomorphisms A (toBaseChangeHom (φ ≫ ψ) M) ↔
      quasiIsomorphisms A (toBaseChangeHom φ M) := by
  have hc {n : ℤ} {y : M.basis →₀ C.carrier} := mem_cycles_baseChange_comp (n := n) (y := y) φ ψ
  have hb {n : ℤ} {y : M.basis →₀ C.carrier} := mem_boundaries_baseChange_comp (n := n) (y := y) φ ψ
  have hcomp (x : M.basis →₀ A.carrier) : M.toBaseChange (φ ≫ ψ) x =
      (M.baseChange φ).toBaseChange ψ (M.toBaseChange φ x) := Finsupp.ext fun _ => rfl
  have hsub (x y : M.basis →₀ B.carrier) : (M.baseChange φ).toBaseChange ψ (x - y) =
      (M.baseChange φ).toBaseChange ψ x - (M.baseChange φ).toBaseChange ψ y := map_sub _ x y
  refine ⟨fun hφψ n => ⟨fun y hy => ?_, fun x hx hxb => ?_⟩, fun hφ n =>
    ⟨fun y hy => ?_, fun x hx hxb => ?_⟩⟩
  · obtain ⟨x, hx, hxy⟩ := (hφψ n).1 _ (hc.1
      (DGModule.map_mem_cycles (toBaseChangeHom ψ (M.baseChange φ)) hy))
    refine ⟨x, hx, (h n).2 _ (sub_mem (DGModule.map_mem_cycles (toBaseChangeHom φ M) hx) hy)
      (hb.2 ?_)⟩
    exact Set.mem_of_eq_of_mem ((hsub _ y).trans (congrArg (· - _) (hcomp x).symm)) hxy
  · exact (hφψ n).2 x hx (hb.1 (Set.mem_of_eq_of_mem (hcomp x)
      (DGModule.map_mem_boundaries (toBaseChangeHom ψ (M.baseChange φ)) hxb)))
  · obtain ⟨z, hz, hzy⟩ := (h n).1 y (hc.2 hy)
    obtain ⟨x, hx, hxz⟩ := (hφ n).1 z hz
    refine ⟨x, hx, hb.1 (Set.mem_of_eq_of_mem ?_ (add_mem
      (DGModule.map_mem_boundaries (toBaseChangeHom ψ (M.baseChange φ)) hxz) hzy))⟩
    exact (congrArg (· - y) (hcomp x)).trans ((sub_add_sub_cancel _ _ _).symm.trans
      (congrArg (· + _) (hsub _ z).symm))
  · exact (hφ n).2 x hx ((h n).2 _ (DGModule.map_mem_cycles (toBaseChangeHom φ M) hx)
      (hb.2 (Set.mem_of_eq_of_mem (hcomp x).symm hxb)))

end Comp

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- Power series over a connective algebra are connective. -/
theorem eq_zero_of_neg_seriesAlgebra (hR : ∀ m : ℤ, m < 0 → ∀ a ∈ R.obj.deg m, a = 0) (m : ℤ)
    (hm : m < 0) (p : (seriesAlgebra R).obj.carrier) (hp : p ∈ (seriesAlgebra R).obj.deg m) :
    p = 0 := seriesEntry_ext fun l => by
  rw [map_zero]
  exact hR m hm _ (mem_deg_seriesAlgebra.1 hp l)

variable [Algebra ℚ k]

/-- Iterated power series, with strict sums for functions homotopic to the given ones. -/
theorem exists_seriesCompletion (hR : ∀ m : ℤ, m < 0 → ∀ a ∈ R.obj.deg m, a = 0) :
    ∀ {r : ℕ} (f : Fin r → zeroCycles R), ∃ (B : CommDGAlgCat.{u} k) (φ : R ⟶ B),
      (∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0) ∧
      (∀ a, ∃ T : zeroCycles B, SumsStrictly B T ∧
        ∃ e ∈ B.obj.deg 1, B.obj.d e = T.1 - (zeroCyclesMap φ (f a)).1) ∧
      ∀ M : SemifreeModule R.obj, (∀ a, M.toDGModule.IsTorsionAt (f a).1) →
        quasiIsomorphisms R.obj (toBaseChangeHom φ.hom M)
  | 0, f => ⟨R, 𝟙 R, hR, fun a => a.elim0, fun M _ => IsAcyclicSurjection.quasiIsomorphisms
      (isAcyclicSurjection_toBaseChangeHom_of_kernel _ (fun _ b hb => ⟨b, hb, rfl⟩)
        (fun _ _ _ h _ => ⟨0, zero_mem _, map_zero _, (map_zero _).trans h.symm⟩) M)⟩
  | r + 1, f => by
    obtain ⟨B, φ, hB, hT, hM⟩ := exists_seriesCompletion hR (Fin.init f)
    let g := zeroCyclesMap φ (f (Fin.last r))
    have hc := oneCell_isOddCell (seriesEquation g).2.1 (seriesEquation g).2.2
    refine ⟨(seriesCell g).total, φ ≫ toSeriesCell g, (seriesCell g).eq_zero_of_neg
      (eq_zero_of_neg_seriesAlgebra hB), fun a => ?_, fun M h => ?_⟩
    · refine Fin.lastCases ?_ (fun a => ?_) a
      · refine ⟨_, (sumsStrictly_seriesVar B).oddCell hc, _,
          oneCellGen_mem (seriesEquation g).2.1 (seriesEquation g).2.2, ?_⟩
        exact (d_oneCellGen (seriesEquation g).2.1 (seriesEquation g).2.2).trans (map_sub _ _ _)
      · obtain ⟨T, hs, e, he, hd⟩ := hT a
        refine ⟨_, hs.series.oddCell hc, _, (toSeriesCell g).hom.map_mem he, ?_⟩
        exact ((toSeriesCell g).hom.map_d e).symm.trans ((congrArg _ hd).trans (map_sub _ _ _))
    · exact (quasiIsomorphisms_toBaseChangeHom_comp_iff φ.hom (toSeriesCell g).hom
        (quasiIsomorphisms_toSeriesCell (isTorsionAt_baseChange φ _ (h (Fin.last r))))).2
          (hM M fun a => h a.castSucc)

omit [Algebra ℚ k] in
/-- Sums of series in homology pass along a surjection with acyclic kernel to its source. -/
theorem SumsCycles.of_surjective {A B : CommDGAlgCat.{u} k} (q : A ⟶ B)
    (hs : ∀ m, ∀ b ∈ B.obj.deg m, ∃ a ∈ A.obj.deg m, q.hom.toAlgHom a = b)
    (hk : ∀ m, ∀ a ∈ A.obj.deg m, q.hom.toAlgHom a = 0 → A.obj.d a = 0 →
      ∃ w ∈ A.obj.deg (m + 1), q.hom.toAlgHom w = 0 ∧ A.obj.d w = a)
    {f : zeroCycles A} {n : ℤ} (h : SumsCycles B (zeroCyclesMap q f) n) : SumsCycles A f n := by
  have hlift (y : homogeneousCycles B n) :
      ∃ x : homogeneousCycles A n, q.hom.toAlgHom x.1 = y.1 := by
    obtain ⟨x, hx, hxy⟩ := hs n y.1 y.2.1
    obtain ⟨w, hw, hw₀, hdw⟩ := hk (n - 1) (A.obj.d x) (A.obj.d_mem hx)
      (by rw [q.hom.map_d, hxy]; exact y.2.2) (A.obj.d_d x)
    rw [sub_add_cancel] at hw
    exact ⟨⟨x - w, sub_mem hx hw, by
      show A.obj.d (x - w) = 0
      rw [map_sub, hdw, sub_self]⟩, by rw [map_sub, hxy, hw₀, sub_zero]⟩
  have hbound {x : A.obj.carrier} (hx : x ∈ homogeneousCycles A n)
      (hb : q.hom.toAlgHom x ∈ homogeneousBoundaries B n) : x ∈ homogeneousBoundaries A n := by
    obtain ⟨_, hz', hdz⟩ := hb
    obtain ⟨z, hz, rfl⟩ := hs _ _ hz'
    obtain ⟨w, hw, -, hdw⟩ := hk n (x - A.obj.d z)
      (sub_mem hx.1 (by simpa only [add_sub_cancel_right] using A.obj.d_mem hz))
      (by rw [map_sub, q.hom.map_d, hdz, sub_self])
      (by rw [map_sub, A.obj.d_d, show A.obj.d x = 0 from hx.2, sub_zero])
    exact ⟨w + z, add_mem hw hz, by rw [map_add, hdw, sub_add_cancel]⟩
  have himage (x : homogeneousCycles A n) : q.hom.toAlgHom x.1 ∈ homogeneousCycles B n :=
    ⟨q.hom.map_mem x.2.1, by
      show B.obj.d (q.hom.toAlgHom x.1) = 0
      rw [← q.hom.map_d, show A.obj.d x.1 = 0 from x.2.2, map_zero]⟩
  refine ⟨fun b => ?_, fun c hc m => hbound (c m).2
    (h.mem_boundaries (fun m => ⟨_, himage (c m)⟩) (fun m => ?_) m)⟩
  · obtain ⟨c, hc⟩ := h.exists_sum fun m => ⟨_, himage (b m)⟩
    choose x hx using fun m => hlift (c m)
    refine ⟨x, fun m => hbound (sub_mem (x m).2
      (add_mem (b m).2 (mul_zeroCycle_mem_cycles (x (m + 1)).2 f))) ?_⟩
    have := hc m
    rw [← hx, ← hx] at this
    rw [map_sub, map_add, map_mul]
    exact this
  · have := CommDGAlgCat.map_mem_boundaries q (hc m)
    rw [map_sub, map_mul] at this
    exact this

/-- **Completions exist.** -/
theorem exists_completion (hR : ∀ m : ℤ, m < 0 → ∀ a ∈ R.obj.deg m, a = 0) {r : ℕ}
    (f : Fin r → zeroCycles R) : ∃ E : CellExtension R,
      (∀ a n, SumsCycles E.total (zeroCyclesMap E.incl (f a)) n) ∧
      ∀ M : SemifreeModule R.obj, (∀ a, M.toDGModule.IsTorsionAt (f a).1) →
        quasiIsomorphisms R.obj (toBaseChangeHom E.incl.hom M) := by
  obtain ⟨B, φ, hB, hT, hM⟩ := exists_seriesCompletion hR f
  obtain ⟨E, q, rfl, hs, hk⟩ := CellExtension.exists_factorization φ hR hB
  refine ⟨E, fun a n => ?_, fun M h => ?_⟩
  · obtain ⟨T, hs', e, he, hd⟩ := hT a
    exact .of_surjective q hs hk (hs'.sumsCycles he hd n)
  · refine (quasiIsomorphisms_toBaseChangeHom_comp_iff E.incl.hom q.hom
      (IsAcyclicSurjection.quasiIsomorphisms (isAcyclicSurjection_toBaseChangeHom_of_kernel q.hom hs
        (fun m a ha h₀ hd => ?_) _))).1 (hM M h)
    obtain ⟨w, hw, h⟩ := hk (m - 1) a ha h₀ hd
    rw [sub_add_cancel] at hw
    exact ⟨w, hw, h⟩

end SatakeTheory

end
