import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentObjects
import Canon.Lemmas.MainEquivalence.SingularSupport.ClosedPoints
import Canon.Lemmas.MainEquivalence.SingularSupport.CoherentDevissage
import Canon.Lemmas.MainEquivalence.SingularSupport.ConeMaps

/-!
# Singular support and residue fields

Over a quasi-smooth affine derived scheme of finite type, a point of the singular support of a
coherent module over a closed point `x` of the scheme lies in the support of the maps from the
module to the residue field of `x`.  So the singular support may be computed from these maps.

## Main results

* `SatakeTheory.MainEquivalence.mem_support_residue`: the points of the singular support;
* `SatakeTheory.MainEquivalence.mapSupport_subset_of_residue`: closed sets that contain it.
-/

universe u

open DirectSum DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.DG
  DerivedGeometry.SemifreeModule CommDGAlgCat

noncomputable section

namespace SatakeTheory.MainEquivalence

section Maps

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {F M N : SemifreeModule R.obj}

/-- Maps to a module without homology are trivial. -/
theorem eq_zero_of_homologyVanishes {N : DGModule R.obj} (hN : ∀ n, N.HomologyVanishes n)
    (x : ⨁ n, homHomology F.toDGModule N n) : x = 0 := by
  refine DFinsupp.ext fun n => ?_
  obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (x n)
  obtain ⟨h, hh, hhg⟩ := exists_homD_eqOn g.2 Set.univ (fun _ _ _ _ => trivial) (fun _ _ => True)
    fun i _ h _ _ hc => by
      obtain ⟨w, hw, hwd⟩ := hN _ hc
      exact ⟨w, add_assoc (F.degree i) n 1 ▸ hw, trivial, hwd⟩
  rw [← hg]
  exact (homClass_eq_zero_iff g).2 ⟨h, hh, AddMonoidHom.ext fun x =>
    apply_congr (by simpa using homD_mem _ _ hh) g.2.1 x fun i _ => (hhg i trivial).2⟩

/-- Composition acts on the components. -/
theorem postcomp_apply (g : homHomology M.toDGModule N.toDGModule 0) (x : TotalHom F M) (n : ℤ) :
    TotalHom.postcomp g x n = homComp (add_zero n) g (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb]
  | of m z =>
    rw [TotalHom.postcomp_of]
    obtain rfl | hne := eq_or_ne m n
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero]

/-- Maps that die in the cone of `f` come from the source. -/
theorem exists_postcomp_eq (f : M.toDGModule ⟶ N.toDGModule) {x : TotalHom F N}
    (hx : TotalHom.postcomp (mapClass (coneIncl f)) x = 0) :
    ∃ y : TotalHom F M, TotalHom.postcomp (mapClass f) y = x := by
  classical
  choose y hy using fun n => exists_homComp_mapClass_eq f (u := x n)
    (by rw [← postcomp_apply, hx, DirectSum.zero_apply])
  refine ⟨∑ n ∈ DFinsupp.support x, DirectSum.of _ n (y n), ?_⟩
  simp only [map_sum, TotalHom.postcomp_of, hy]
  exact DirectSum.sum_support_of x

variable [Fact (IsSemifree R)] {P : PrimeSpectrum (SingularityRing R)}

/-- The support of the maps to `N`, for a map to `N` and its cone. -/
theorem notMem_support_of_cone (f : M.toDGModule ⟶ N.toDGModule)
    (hM : P ∉ Module.support (SingularityRing R) (TotalHom F M))
    (hC : P ∉ Module.support (SingularityRing R) (TotalHom F (cone f))) :
    P ∉ Module.support (SingularityRing R) (TotalHom F N) := by
  rw [Module.notMem_support_iff'] at hM hC ⊢
  intro x
  obtain ⟨s, hs, hsx⟩ := hC (TotalHom.postcomp (mapClass (coneIncl f)) x)
  rw [← TotalHom.postcomp_smul] at hsx
  obtain ⟨y, hy⟩ := exists_postcomp_eq f hsx
  obtain ⟨t, ht, hty⟩ := hM y
  exact ⟨t * s, fun h => (P.isPrime.mem_or_mem h).elim ht hs,
    by rw [mul_smul, ← hy, ← TotalHom.postcomp_smul, hty, map_zero]⟩

/-- The support of the maps to a shift. -/
theorem notMem_support_shift (n : ℤ)
    (hM : P ∉ Module.support (SingularityRing R) (TotalHom F M)) :
    P ∉ Module.support (SingularityRing R) (TotalHom F (M.shift n)) := by
  rw [Module.notMem_support_iff'] at hM ⊢
  obtain ⟨i, r, hri, -⟩ := exists_shiftCycles M n
  have hri' : homComp (neg_add_cancel n) (homClass r) (homClass i) = homId (M.shift n).toDGModule :=
    (homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext (AddMonoidHom.ext hri)))
  obtain ⟨Ψ, hof, hΨ⟩ := exists_postcompose (F := F) (homClass r)
  have hsurj : Function.Surjective Ψ := fun x => by
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero Ψ⟩
    | add x y hx hy =>
      obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro hx hy
      exact ⟨x + y, map_add Ψ x y⟩
    | of m y =>
      refine ⟨DirectSum.of _ (m + -n) (homComp rfl (homClass i) y), ?_⟩
      rw [hof _ m (neg_add_cancel_right m n), homComp_assoc (hbc := neg_add_cancel n)
        (h' := add_zero m), hri', homComp_homId_left]
  intro x
  obtain ⟨z, rfl⟩ := hsurj x
  obtain ⟨s, hs, hsz⟩ := hM z
  exact ⟨s, hs, by rw [← hΨ, hsz, map_zero]⟩

/-- Composition after a scalar is the action of the scalar. -/
theorem postcomp_scalarCycle (a : zeroCycles R) (y : TotalHom F M) :
    TotalHom.postcomp (homClass (scalarCycle M.toDGModule a)) y =
      algebraMap _ (SingularityRing R) (toZeroHomology R a) • y := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y z hy hz => rw [map_add, hy, hz, smul_add]
  | of n y => rw [TotalHom.postcomp_of, algebraMap_smul_of, smul_homHomology]

/-- The support of the maps to a module, and to the cone of a scalar. -/
theorem notMem_support_of_scalar [Module.Finite (SingularityRing R) (TotalHom F M)]
    {a : zeroCycles R} {f : M.toDGModule ⟶ M.toDGModule}
    (hf : mapClass f = homClass (scalarCycle M.toDGModule a))
    (ha : algebraMap _ (SingularityRing R) (toZeroHomology R a) ∈ P.asIdeal)
    (hC : P ∉ Module.support (SingularityRing R) (TotalHom F (cone f))) :
    P ∉ Module.support (SingularityRing R) (TotalHom F M) := by
  intro hM
  generalize hb : algebraMap _ (SingularityRing R) (toZeroHomology R a) = b at ha
  have hP : P ∈ Module.support (SingularityRing R) (QuotSMulTop b (TotalHom F M)) := by
    rw [Module.support_quotSMulTop]
    exact ⟨hM, by simpa using ha⟩
  refine Module.notMem_support_iff'.2 (fun m => ?_) hP
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ m
  obtain ⟨s, hs, hsx⟩ := Module.notMem_support_iff'.1 hC
    (TotalHom.postcomp (mapClass (coneIncl f)) x)
  rw [← TotalHom.postcomp_smul] at hsx
  obtain ⟨y, hy⟩ := exists_postcomp_eq f hsx
  rw [hf, postcomp_scalarCycle, hb] at hy
  refine ⟨s, hs, (Submodule.Quotient.mk_eq_zero _).2 ?_⟩
  show s • x ∈ _
  exact hy ▸ Submodule.smul_mem_pointwise_smul y b ⊤ Submodule.mem_top

end Maps

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [Algebra.FiniteType k (zeroHomology R.1)]

/-- **The singular support is seen by the residue fields.** -/
theorem mem_support_residue (hR : (differentials R.1).IsPerfectOfTorAmplitude 0 1)
    {F : SemifreeModule R.1.obj} (hF : F.toDGModule.IsCoherent)
    {P : PrimeSpectrum (SingularityRing R.1)} (hP : P ∈ mapSupport F)
    (hp : (P.asIdeal.comap (algebraMap (zeroHomology R.1) _)).IsMaximal) :
    P ∈ Module.support (SingularityRing R.1) (TotalHom F (heartModule R
      (.of _ (zeroHomology R.1 ⧸ P.asIdeal.comap (algebraMap (zeroHomology R.1) _))))) := by
  by_contra h
  have : IsNoetherianRing (zeroHomology R.1) := Algebra.FiniteType.isNoetherianRing k _
  refine prop_of_isCoherent (p := P.asIdeal.comap (algebraMap (zeroHomology R.1) _))
    (T := fun W => P ∉ Module.support (SingularityRing R.1) (TotalHom F W))
    notMem_support_of_cone (fun M hM => ?_) (fun M hM a ha hC => ?_) h
    (fun M n => notMem_support_shift n) hF (mapSupport_subset_support hP)
  · exact Module.notMem_support_iff'.2 fun x => ⟨1, P.1.ne_top_iff_one.1 P.2.ne_top,
      by rw [eq_zero_of_homologyVanishes hM x, smul_zero]⟩
  · have := finite_totalHom_of_isCoherent R.2 hR hF hM
    exact notMem_support_of_scalar rfl ha hC

/-- A closed set contains the singular support of a coherent module if it contains the supports of
its maps to the residue fields of the closed points. -/
theorem mapSupport_subset_of_residue (hR : (differentials R.1).IsPerfectOfTorAmplitude 0 1)
    {F : SemifreeModule R.1.obj} (hF : F.toDGModule.IsCoherent)
    {Z : Set (PrimeSpectrum (SingularityRing R.1))} (hZ : IsClosed Z)
    (h : ∀ p : Ideal (zeroHomology R.1), p.IsMaximal → Module.support (SingularityRing R.1)
      (TotalHom F (heartModule R (.of _ (zeroHomology R.1 ⧸ p)))) ⊆ Z) :
    mapSupport F ⊆ Z :=
  mapSupport_subset_of_isMaximal hR hF hZ fun _ hP _ hp =>
    h _ hp (mem_support_residue hR hF hP hp)

end SatakeTheory.MainEquivalence
